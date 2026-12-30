# v0.1.0 verification

The release library source was copied into a separate package working tree with no project build artifacts. The nine dependency checkouts matched the revisions in the lockfile; only those dependencies and their existing build caches were reused. They were not rebuilt or vendored.

The following completed successfully with Lean 4.37.1 on Windows:

- Lake verified that all imported dependency targets were up to date in no-build mode (5081 jobs).
- `lake --no-cache build ClosedForm:elabArts` built the five library modules and root from empty package output (5098 jobs including dependencies).
- In a separate process, `lake env lean -j1 -M2048 Audit.lean` imported the public root, type-checked the consumer example, and reported axioms for all 71 named structures, definitions and theorems.

The build reports non-blocking warnings about unused section variables in five theorems. Proof statements and original hypotheses are preserved, including possibly redundant completeness assumptions. No admitted proofs or project axioms were found. The union of the reported axioms was: Classical.choice, Quot.sound, propext. These checks verify the encoded mathematics, not the applicability of its hypotheses to any specific physical system. The dependency cache was reused, not fetched anew over the network.
