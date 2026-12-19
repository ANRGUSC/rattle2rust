// Host for the pinned compiler's description builders and unmodified antt-facade.
// Each input is a grammar-certified scalar declaration without generics or ghosts.
use antt_facade::{self as a, Files, Module, NO_LOCATION, Project};
use std::{env, fs};

fn path(name: &str) -> a::Path {
    let mut p = a::Path::default();
    for part in name.split('.') {
        p.push(part);
    }
    p
}
pub struct Term(a::Term);
impl Term {
    fn lambda(x: &str, body: Self) -> Self {
        Self(a::Term::lambda(x, body.0))
    }
    fn apply(self, x: Self) -> Self {
        Self(a::Term::apply(self.0, x.0))
    }
    #[allow(non_snake_case)]
    fn RecordType(f: a::Fields) -> Self {
        Self(a::Term::RecordType(f))
    }
    #[allow(non_snake_case)]
    fn Telescope(f: a::Fields) -> Self {
        Self(a::Term::Telescope(f))
    }
}
fn word(x: &str) -> Term {
    Term(a::Term::global(path("RattleGenerated.Source"), x))
}
fn variable(x: &str) -> Term {
    Term(a::Term::variable(x))
}
fn fields(entries: Vec<(&str, Term)>) -> a::Fields {
    let mut f = a::Fields::default();
    for (k, v) in entries {
        f.push(k, v.0);
    }
    f
}
fn record(entries: Vec<(&str, Term)>) -> Term {
    Term(a::Term::Record(fields(entries)))
}
struct Written {
    total: bool,
    no_panic: bool,
}
impl Written {
    fn is_total(&self) -> bool {
        self.total
    }
    fn never_panics(&self) -> bool {
        self.total || self.no_panic
    }
}
struct Clauses<'a> {
    written: Written,
    parameters: Vec<&'a str>,
    all: Vec<(String, &'a str)>,
}
impl<'a> Clauses<'a> {
    fn is_async(&self) -> bool {
        false
    }
    fn with_ghosts(&self, body: Term) -> Term {
        assert!(!self.has(&["ghost"]));
        body
    }
    fn texts(&self, wanted: &str) -> Vec<(&'a str, Term)> {
        self.all
            .iter()
            .filter(|(k, _)| k == wanted)
            .map(|(_, t)| ("", Term(a::Term::snippet(t, 0, NO_LOCATION, ""))))
            .collect()
    }
    // @methods
}
// @helpers
mod beside {
    use super::*;
    // @marks
}
fn ty(s: &str) -> Term {
    match s {
        "nat" => word("unsigned").apply(word("u32")),
        "bool" => word("bool"),
        _ => panic!(),
    }
}
fn header(row: &[&str]) -> Term {
    let [_, mode, names, types, ret, pre, post] = *row else {
        panic!()
    };
    let parameters: Vec<_> = names.split(',').collect();
    assert_eq!(parameters.len(), types.split(',').count());
    assert!(matches!(mode, "partial" | "total" | "noPanic"));
    let mut all = vec![];
    if !pre.is_empty() {
        all.push(("requires".into(), pre));
    }
    all.push(("ensures".into(), post));
    let c = Clauses {
        written: Written {
            total: mode == "total",
            no_panic: mode == "noPanic",
        },
        parameters,
        all,
    };
    let signature = word("a_signature").apply(record(vec![
        ("receiver", word("as_a_value")),
        ("lifetime_count", Term(a::Term::number(0, 0))),
        ("outlives", word("nil")),
        ("parameters", list(types.split(',').map(ty).collect())),
        ("result", ty(ret)),
    ]));
    let values = || {
        word("values_of").apply(Term(a::Term::project(
            variable("this-signature").0,
            "parameters",
        )))
    };
    let function = word("function").apply(record(vec![
        ("signature", variable("this-signature")),
        ("triple", c.triple()),
        ("starred", word("none")),
        ("total_if", c.by_marks("total_if", &c.parameters, values())),
        ("allows", c.by_marks("allows", &c.parameters, values())),
        ("rows", word("none")),
        ("io", word("none")),
        ("spec", word("none")),
        ("promises", word("none")),
    ]));
    Term(a::Term::let_in("this-signature", signature.0, function.0))
}

fn main() {
    let mut p = Project::default();
    for line in fs::read_to_string("folders.tsv").unwrap().lines() {
        let (name, dir) = line.split_once('\t').unwrap();
        p.add_folder(name, dir);
    }
    let mut module = Module::default();
    module.take_level();
    module.open(path("RattleGenerated.Prelude"));
    let mut count = 0;
    for line in fs::read_to_string("headers.tsv").unwrap().lines() {
        let row: Vec<_> = line.split('\t').collect();
        module.define(row[0], word("Header").0, header(&row).0, false, count);
        count += 1;
    }
    let name = path("Bindings");
    p.add_module(&name, module);
    p.export(&name);
    let mut files = Files::default();
    files.add(
        "Lib.antt",
        &fs::read_to_string("Elaborated.antt").unwrap(),
        NO_LOCATION,
    );
    p.add_files(&path("Results"), files);
    p.export(&path("Results"));
    let report = a::check(p, &env::args().nth(1).unwrap(), 1);
    if !report.is_accepted() {
        for i in 0..report.error_count().min(5) {
            let e = report.error(i);
            eprintln!("{}: {}", e.location_id(), e.message());
        }
        std::process::exit(1);
    }
    assert_eq!(report.axioms().count(), 0);
    println!("Accepted {count} headers and projection proofs");
}
