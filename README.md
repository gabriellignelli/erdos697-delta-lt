# Erdos697DeltaLt

Lean proofs of Erdős Problem 697's `density_exists` and `delta_lt` bound
(`δ(m, α) < (m^α + 1)/m` for `m > 0`), prepared for Palomar registration.

- `Challenge.lean` — trusted statement surface (`sorry` bodies), Mathlib-only imports.
- `Solution.lean` — the full proofs (with the periodic-density lemma vendored
  from formal-conjectures' `FormalConjecturesForMathlib/Data/Set/Density.lean`).
- `comparator.json` — Comparator configuration comparing the two modules.

Build: `lake build` (Lean v4.33.1, Mathlib v4.33.1 pinned in `lakefile.toml`).

Upstream context: google-deepmind/formal-conjectures#9161 carries the short
`density_exists` proof and the shared-library periodicity lemma inline; this
repository hosts the long `delta_lt` proof per that repo's guidance that
proofs over ~25–50 lines live externally and are linked via `formal_proof`.
