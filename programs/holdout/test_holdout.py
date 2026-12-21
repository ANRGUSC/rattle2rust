"""Synthetic-only holdout tests. Never enumerate external repositories."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

import holdout as h


def commit(path):
    subprocess.run(["git","init","-q",path],check=True)
    h.git(path,"add",".")
    h.git(path,"-c","user.name=Fixture","-c","user.email=test@example.invalid",
          "-c","commit.gpgSign=false","commit","-qm","Manufactured data")
    return h.git(path,"rev-parse","HEAD").decode().strip()


def synthetic(i):
    return dict(repo=f"test/fixture{i}",origin=f"test/fixture{i}",family=f"MadeUp{i}",
                path=f"examples/Manufactured{i}.ino",revision="a"*40,license="test",
                blob=f"{i:040x}",sha256=f"{i:064x}",review_sha256="b"*64)


class TestHoldout(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.base = Path(temporary.name)
        self.workspace = self.base/"private"
        self.snapshots = self.base/"snapshots"
        self.seed = self.base/"seed"
        self.seed.write_bytes(bytes(range(32)))
        self.environment = self.base/"lock"
        self.environment.write_text("test tools")
        self.plan = dict(curator="Fixture A", reviewer="Fixture B", frame_rule="Manufactured",
                         criterion="Synthetic tests only", command="test", timeout_s=30,
                         prior_exposure_check="Fixture", environment_sha256=h.sha(self.environment.read_bytes()),
                         seed_sha256=h.sha(self.seed.read_bytes()))

    def register(self):
        original = h.ROOT
        self.addCleanup(setattr,h,"ROOT",original)
        root = self.base/"pipeline"
        for rel in (*h.BASELINES,"programs/holdout/holdout.py","programs/holdout/PROTOCOL.md"):
            (root/rel).parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(original/rel,root/rel)
        commit(root)
        h.ROOT = root
        return h.register(self.workspace,self.plan,self.environment)

    def candidate_pool(self):
        base = self.base/"manufactured"
        (base/"examples").mkdir(parents=True)
        rows = [synthetic(i) for i in range(21)]
        for i,row in enumerate(rows):
            (base/row["path"]).write_text(f"void setup() {{ fixture_{i}(); }}\nvoid loop() {{}}\n")
        rev = commit(base)
        (self.snapshots/"reviews").mkdir(parents=True)
        for row in rows:
            shutil.copytree(base,self.snapshots/row["repo"])
            row["revision"] = rev
            row["blob"] = h.git(base,"rev-parse",rev+":"+row["path"]).decode().strip()
            row["sha256"] = h.sha((base/row["path"]).read_bytes())
            review = dict(subject={k:v for k,v in row.items() if k != "review_sha256"},
                          reviewer="Fixture B",substantive=True,permitted=True,unseen=True,
                          no_known_clones=True,family_checked=True)
            row["review_sha256"] = h.sha(h.encode(review))
            h.save(self.snapshots/"reviews"/(row["review_sha256"]+".json"),review)
        return rows

    def test_duplicate_name_and_frozen_families(self):
        old, second = h.baselines().values()
        self.assertIn("name",h.collisions(dict(synthetic(1),path="fresh/ANALOG_read.ino"),old))
        self.assertIn("family",h.collisions(dict(synthetic(1),family="ESP32/AnalogRead"),old))
        self.assertIn("name",h.collisions(
            dict(synthetic(1),path="other/RMT-EndOfTransmissionState.ino"),second))
        self.assertIn("family",h.collisions(dict(synthetic(1),family="r_m_t"),second))
        renamed = dict(synthetic(1),path="libraries/ESP32/examples/RMT/Another/Another.ino")
        self.assertIn("family",h.collisions(renamed,second))
        for seen in (old,second):
            for reason in ("blob","origin","path"):
                row = dict(synthetic(1), **{reason:next(iter(seen[reason]))})
                self.assertIn(reason,h.collisions(row,seen))

    def test_order_blindness_and_disjointness(self):
        rows = [synthetic(i) for i in range(25)]
        seed = self.seed.read_bytes()
        for field in ("sha256","blob","family","origin","repo"):
            rows.append(dict(synthetic(len(rows)),**{field:rows[0][field]}))
        chosen, slots = h.sample(rows,seed)
        self.assertEqual((chosen,slots),h.sample(reversed(rows),seed))
        self.assertEqual(len(set(slots)),20)
        for i,row in enumerate(chosen):
            self.assertEqual(h.collisions(row,h.index(chosen[:i])),[])
        with self.assertRaisesRegex(ValueError,"cannot fill"):
            h.sample([dict(r,family="same") for r in rows],seed)

    def test_gate_before_candidate_access(self):
        receipt = self.register()
        missing = self.base/"catalog-must-not-open"
        with self.assertRaisesRegex(ValueError,"receipt"):
            h.screen(self.workspace,"0"*64,missing,self.snapshots)
        (h.ROOT/"uncommitted").touch()
        with self.assertRaisesRegex(ValueError,"dirty"):
            h.screen(self.workspace,receipt,missing,self.snapshots)

    def test_pinned_inputs(self):
        self.register()
        self.environment.write_text("different tools")
        with self.assertRaisesRegex(ValueError,"environment"):
            h.register(self.base/"new",self.plan,self.environment)
        for name in h.BASELINES:
            path = h.ROOT/name
            body = path.read_bytes()
            path.write_bytes(body+b" ")
            with self.assertRaisesRegex(ValueError,"receipt"):
                h.baselines()
            path.write_bytes(body)

    def test_source_and_review(self):
        receipt = self.register()
        rows = self.candidate_pool()
        for key in ("sha256","blob"):
            with self.assertRaisesRegex(ValueError,"mismatch"):
                h.verify_source(self.snapshots,dict(rows[0],**{key:"0"*len(rows[0][key])}))
        with self.assertRaises(ValueError):
            h.valid(dict(rows[0],path="../outside.ino"))
        review = self.snapshots/"reviews"/(rows[0]["review_sha256"]+".json")
        review.write_text('{"unseen":true}')
        path = self.base/"catalog"
        h.save(path,rows)
        with self.assertRaisesRegex(ValueError,"receipt"):
            h.screen(self.workspace,receipt,path,self.snapshots)

    def test_register_screen_draw_begin_finish(self):
        work = self.workspace
        receipt = self.register()
        rows = self.candidate_pool()
        rows.append(dict(synthetic(30),family="ESP32/RMT"))
        catalog = self.base/"catalog"
        h.save(catalog,rows)
        screen = h.screen(work,receipt,catalog,self.snapshots)
        self.assertEqual(h.read(work/"screen.json")["rejected"],1)
        wrong = self.base/"wrong"
        wrong.write_bytes(b"x"*32)
        with self.assertRaisesRegex(ValueError,"seed"):
            h.draw(work,screen,wrong)
        chosen,selection = h.draw(work,screen,self.seed)
        self.assertNotIn("Manufactured",json.dumps(selection))
        self.assertNotIn("outcome",selection)
        receipt = h.save(work/"selection.json",selection)
        self.assertEqual(list(work.glob("*.start.json")),[])
        start = h.begin(work,receipt,self.seed,self.snapshots,1)
        self.assertEqual(h.read(work/"01.reveal.json")["source"],chosen[0])
        with self.assertRaises(FileExistsError):
            h.begin(work,receipt,self.seed,self.snapshots,1)
        evidence = self.base/"log"
        evidence.write_text("synthetic timeout")
        self.assertEqual(h.audit(work,receipt)[0]["state"],"started")
        with self.assertRaisesRegex(ValueError,"budget"):
            h.finish(work,start,1,"pass",evidence,31)
        result = h.finish(work,start,1,"timeout",evidence,30)
        with self.assertRaises(FileExistsError):
            h.finish(work,start,1,"pass",evidence,1)
        first = h.read(work/"01.first.json",result)
        self.assertEqual(first["outcome"],"timeout")
        self.assertEqual(first["evidence_sha256"],h.sha(evidence.read_bytes()))
        rows = h.audit(work,receipt)
        self.assertEqual(len(rows),20)
        self.assertEqual(rows[0]["first"],result)
        self.assertEqual(sum(x["state"]=="unopened" for x in rows),19)
        (work/"01.start.json").write_bytes((work/"01.start.json").read_bytes()+b" ")
        with self.assertRaisesRegex(ValueError,"invalid first"):
            h.audit(work,receipt)


if __name__ == "__main__":
    unittest.main()
