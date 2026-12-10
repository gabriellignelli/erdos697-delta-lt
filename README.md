# Erdős Problem 697: density foundation and the `delta_lt` bound

This repository contains a Palomar-ready Lean formalization of two
foundational results for Erdős Problem 697:

1. **`density_exists`** — for every positive integer modulus parameter `m`
   and real `α`, the set of positive integers divisible by at least one
   integer `d ≡ 1 (mod m)` satisfying `1 < d < exp(m ^ α)` has a natural
   density.
2. **`delta_lt`** — writing `δ(m, α)` for that density, for every `m > 0`,
   `δ(m, α) < (m ^ α + 1) / m`.

## Why the existence theorem is foundational

Upstream, `δ(m, α)` is defined by applying `Exists.choose` to
`density_exists`. Thus, before `density_exists` is proved, the definition
of `δ` itself relies on `sorryAx`. Every subsequent statement about `δ`—the
quantitative `delta_lt` bound and the remaining limit assertions in
Erdős Problem 697—then inherits that hidden axiom dependency, even if its
own proof is complete.

Proving `density_exists` therefore has a structural consequence beyond the
existence sentence itself: it turns `δ(m, α)` into a genuinely defined real
density and removes the hidden sorry dependency from the downstream
formalized Erdős 697 problem. This is the sense in which the snapshot
supplies the foundation on which the rest of the formal problem rests.

## Mathematical outline

For fixed `m` and `α`, there are only finitely many eligible divisors `d`.
Each divides the factorial period `⌈exp(m ^ α)⌉!`, so membership in the set
is periodic with that period. A periodic subset of `ℕ` has natural density
equal to its count in one period divided by the period; this reusable
periodic-density lemma is proved in the library-development module and is
also carried upstream in formal-conjectures' shared density library.

For `delta_lt`, the count in one period is bounded by a union bound,
`∑_{d ∈ D} period / d`, for the finite admissible-divisor set `D`. Every
`d ∈ D` can be written uniquely as `d = 1 + κm`, with `κ` injecting `D`
into a finite interval. Summing `1/d < 1/(κm)` and applying the standard
harmonic-number estimate gives the explicit bound
`(m ^ α + 1) / m`, including the strictness needed when `D` is nonempty.

## Audience and relevance

The natural audience is analytic number theory and multiplicative number
theory: natural densities of sieve-like sets, sets defined by restricted
divisor conditions, and formalizations of Erdős problems. The result is
especially relevant to researchers and formalizers working on Erdős
Problem 697 itself, because it discharges the existence theorem defining
`δ(m, α)` and proves the quantitative estimate controlling that density.

## Repository layout

- `Challenge.lean` — the trusted, self-contained statement surface. Its
  bodies are deliberately `sorry`; only Mathlib is imported transitively.
- `Erdos697DeltaLt/Basic.lean` — supporting development: density
  definitions shared with the Challenge, the periodic-density lemma, and
  the proof of `density_exists`.
- `Solution.lean` — imports the supporting library (not `Challenge.lean`)
  and proves `delta_lt` there.
- `comparator.json` — Palomar/Comparator configuration comparing
  `Challenge` and `Solution` declarations by name and type and restricting
  axioms to `propext`, `Classical.choice`, and `Quot.sound`.
- `formalization.yaml` — structured Palomar metadata.

Build with `lake build`. The project is pinned to Lean/Mathlib
`v4.35.0-rc2` in `lean-toolchain` and `lakefile.toml`, as required by the
current Palomar submission pipeline.

## Relation to upstream formal-conjectures

The corresponding upstream development is
google-deepmind/formal-conjectures#9161. Upstream guidance asks for the
short `density_exists` proof and reusable shared-library lemma to remain in
that repository, while the long `delta_lt` proof is hosted externally and
linked, once Palomar registration completes, with an unconditional
`formal_proof` annotation. This snapshot is self-contained for Palomar
checking and vendors the periodic-density lemma rather than importing the
upstream development.
