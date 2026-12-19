# Held-family protocol

The unit is a pinned sketch. Evaluate all 20 held sketches exactly once after development. This measures whether the fixed backend can run newly authored Rattle programs from previously withheld families. Human or agent porting effort and device modeling are allowed. The score cannot measure automatic C++ translation.

1. Publish the shared code hashes in frozen.json before fetching any held source. Keep the compiler, grammar check, replay driver, event interface, state size and comparison rules unchanged. Use only simulated devices.
2. Run `python espbench/evaluate.py fetch`. Author one Rattle port per sketch and separate C++ fixture headers and event schedules under held. Fixtures may implement missing SDK calls, callback dispatch, deterministic inputs and observable output projections. Never supply a computed application decision or a trace of expected calls as the port. Include setup, loop and meaningful callbacks, and represent failures where feasible. Record abstraction limits.
3. Use `reference` to build and check C++ fixtures independently. No port compilation or replay before committing all inputs with `lock`. Do not change the original sources. Keep unsupported references in the denominator.
4. Run `score` once over the locked inputs. A pass requires a successful reference run, grammar acceptance, compilation and matching ordered traces on both RV32IM and RV32IMC. Missing, failed or timed-out results score zero. Report port or fixture mistakes as failures too. Reproduction uses a fresh checkout with the archived held/results.json moved aside. Any fixes after scoring belong to development, never to the original score.

The same agent authors ports and fixtures. This creates risk of correlated assumptions. A held pass establishes finite interaction agreement under that fixture. A subsequent study should use a different source repository and independently authored fixtures.
