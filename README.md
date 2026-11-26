# Littlewood's theorem modulo 4, in Lean 4 (no hypothesis)

Author: Sky ([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Standalone package, 2026-11-26.

> **AI disclosure.** The Lean proofs and this package were written with AI assistance (Claude, by Anthropic), under
> the author's direction. The result is listed only because the Lean kernel checks it here and `#print axioms`
> shows nothing beyond Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## The theorem

Littlewood (1914): the prime race modulo 4 changes leader infinitely often. With
π(n; 4, a) the number of primes p ≤ n with p ≡ a (mod 4):

* `LeanClassics.ChebyshevMod4.littlewood_mod_four_sign_changes`: π(n; 4, 3) > π(n; 4, 1) for infinitely many n,
  **and** π(n; 4, 1) > π(n; 4, 3) for infinitely many n. This is google-deepmind/formal-conjectures'
  `littlewood_mod_four_sign_changes` (`FormalConjectures/Wikipedia/ChebyshevBias.lean`, commit `9097e2f9`), whose
  definitions `primeCountingMod` and `chebyshevModFourLeadSet` are copied verbatim, but **without** its `hGRH`
  hypothesis.
* `LeanClassics.ChebyshevMod4.frequently_race_gt` / `frequently_race_lt`: the stronger Ω± form. For every K,
  π(n; 4, 1) − π(n; 4, 3) exceeds K√n / log n infinitely often and falls below −K√n / log n infinitely often.

Proof route (no hypothesis anywhere): split on GRH for L(s, χ₄). If it holds, Ingham's explicit-formula argument
(`ChebyshevMod4Ingham`) gives the oscillation. If it fails, a zero with real part > 1/2 contradicts a Landau-type
theorem for L(s, χ₄) (`ChebyshevMod4Landau.LFunction_chi4_ne_zero_of_bound`), using Re L(σ, χ₄) > 0 for σ > 0
(`ChebyshevMod4Real`). Nothing here assumes RH or GRH, and nothing uses any external proof of RH or GRH.

## Other Lean proofs we know of (searched 2026-11-26)

| where | what it has |
|---|---|
| google-deepmind/formal-conjectures `ChebyshevBias.lean` | the statement, with hypothesis `hGRH`, proof `sorry` |
| senamakel/conjectures-lean `docs/rh-lemmas/targets-analytic.md` | listed as a target, no proof |
| this package | the statement with no hypothesis, proved |

Searched by GitHub code search (default branches only) for `littlewood_mod_four_sign_changes` and
`chebyshevModFourLeadSet`. "None found" is a search result with those limits, not proof that nothing exists.

## What is in the package

This is the import closure of the result, cut out of a larger private development so it builds on its own:
256 modules (93664 lines of Lean) under their original module names, so the declaration names match
the larger development. `LeanClassics/` is our code; `Zeta23/` is a subset of Anthropic's zeta-23-lean
(Apache-2.0, `LICENSE.zeta23`, `NOTICE.zeta23`), ported to Lean v4.35.0. Only Mathlib (pinned at
`56a005855ea17e0b0958f73ec801ae140b0a1679`) is fetched at build time. Source commit: `3ecffd6901db051987c1da367a9b3b01b20fdff9`.

## Verify it

```
python3 check.py
```

It runs `lake exe cache get` and `lake build` (every module, not only those the root reaches), then:

* `AxiomAudit.lean`: 167 `#print axioms` lines, one per declaration of the mod-4 development. PASS needs
  every one to report only standard axioms, and the set of reported names to equal the set listed.
* `PlantedSorry.lean`: a planted `sorry` that the audit must report as `sorryAx`, so the audit is shown able to fail.
  (Lean exits 0 on a theorem that uses `sorry`; the check reads the axioms, not the exit code.)
* `controls/*.lean`: false variants of the statements (wrong sign, swapped race direction, a finite lead set, a
  zero from the Landau bound) that must fail at exactly the lines in `controls/EXPECT.json`, beside the true
  statements, which must be accepted.
* `MANIFEST.sha256`: every checked file hashes to the shipped bytes.

It writes `CHECK_RESULT.json` and exits 0 only on PASS.

On Windows, clone with `git clone -c core.autocrlf=false ...` when checking a pinned older commit; `main` carries a .gitattributes that keeps exact bytes.
