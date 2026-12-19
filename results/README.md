# Reading the measurements

The primary source-level observations are development.json, challenge.json, external.json, held.json and expanded.json. The first four retain the original comparison. Expanded reruns all 60 compiler inputs after inspecting the failures. refined.json updates the proof levels of four expanded ELFs with the same hashes. followup.json reports a separate experiment on unchanged original binaries and the deterministic promotion check. Treat the union by source and architecture, taking the strongest checked level for that exact ELF. The proof index and evidence.json implement this convention.

The dev-proof, dev-state and challenge-state files contain subsequent machine-level batches. Compute coverage from completed rows, not the requested limit. Offsets count source functions. Each completed pair normally yields two ELF rows. These are overlapping experiments and their counts cannot be summed directly.

ablation.json and replay.json are the original study. The current proof fallback changes two feedback paths. ablation-current.json includes the rerun with four additional responses in replay-additions.json. Model responses are indexed by SHA-256 of the prompt. The replay driver consults both maps. Token totals in the arm comparison include cache hits, while unique totals count a digest only once per study.

compare.json, examples.json and mutations.json are separate paired measurements, demo results and negative controls. The CLI writes new benchmark data into build/ by default. Historical commits identify the checkout when a measurement was recorded. Application proofs on the external sample were improved iteratively after compilation and likewise retain their initial build identifier.
