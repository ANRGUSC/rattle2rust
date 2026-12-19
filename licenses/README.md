# Attribution

The top-level BSD 3-Clause license covers new Rattle2Rust code. The small Rattle source excerpts in the upstream benchmark JSON come from the Rattle source tree pinned in pins.env. Each family field identifies its original relative path and starting line. These are isolated source excerpts, not entire upstream packages. The derived ELFs are built from translations of those excerpts and from original generated programs.

LICENSE is the upstream Apache 2.0 text. NOTICE-Rattle carries Rattle's project notice. COPYRIGHT, NOTICE, LICENSE-APACHE and LICENSE-MIT preserve additional notices for the vendored Rust library material. RV2Lean-BSD covers proof templates from the pinned RV2Lean project. Generated proof files combine those templates with local bridge statements and machine-image data. Original upstream projects, compilers, model weights and Python packages are not bundled.

The byte lists in `evidence/contracts/Extraction.antt` encode those same pinned Rattle declarations. The same excerpts supply the clause text in `headers.tsv` and `Elaborated.antt`. At replay time the host compiles selected routines from Rattle’s pinned `compiler/proving/descriptions/src` and the unmodified `compiler/antt-facade` from the sibling checkout. Source locations and digests are in `evidence/contracts/contracts.json`.
