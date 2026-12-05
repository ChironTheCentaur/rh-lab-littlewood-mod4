# Littlewood's theorem modulo 4 (no hypothesis) and Kaczorowski's Knapowski–Turán refutation (under GRH for L(s, χ₄)), in Lean 4

Author: Sky ([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Standalone package, 2026-11-26; v0.2.0 2026-11-28.

> **AI disclosure.** The Lean proofs and this package were written with AI assistance (Claude, by Anthropic), under
> the author's direction. The result is listed only because the Lean kernel checks it here and `#print axioms`
> shows nothing beyond Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## The theorem

Littlewood (1914): the prime race modulo 4 changes leader infinitely often. With
π(n; 4, a) the number of primes p ≤ n with p ≡ a (mod 4):

* `LeanClassics.ChebyshevMod4.littlewood_mod_four_sign_changes`: π(n; 4, 3) > π(n; 4, 1) for infinitely many n,
  **and** π(n; 4, 1) > π(n; 4, 3) for infinitely many n. This is google-deepmind/formal-conjectures'
  `littlewood_mod_four_sign_changes` (`FormalConjectures/Wikipedia/ChebyshevBias.lean`, commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`), whose
  definitions `primeCountingMod` and `chebyshevModFourLeadSet` and unconditional statement (already stated without
  `hGRH` at that commit) are copied verbatim.
* `LeanClassics.ChebyshevMod4.frequently_race_gt` / `frequently_race_lt`: the stronger Ω± form. For every K,
  π(n; 4, 1) − π(n; 4, 3) exceeds K√n / log n infinitely often and falls below −K√n / log n infinitely often.

Proof route (no hypothesis anywhere): split on GRH for L(s, χ₄). If it holds, Ingham's explicit-formula argument
(`ChebyshevMod4Ingham`) gives the oscillation. If it fails, a zero with real part > 1/2 contradicts a Landau-type
theorem for L(s, χ₄) (`ChebyshevMod4Landau.LFunction_chi4_ne_zero_of_bound`), using Re L(σ, χ₄) > 0 for σ > 0
(`ChebyshevMod4Real`). Nothing here assumes RH or GRH, and nothing uses any external proof of RH or GRH.

## New in v0.2.0: Knapowski–Turán modulo 4 under GRH(χ₄) (Kaczorowski 1995)

```lean
theorem LeanClassics.ChebyshevMod4.knapowski_turan_natural_density_false
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s = 0 → s.re = 1 / 2) :
    ¬ HasDensity chebyshevModFourLeadSet 1
```

Assuming GRH for L(s, χ₄) **as a hypothesis** (`hGRH`, nothing here proves it, and no external proof of RH or GRH
is used), the set of n with π(n; 4, 1) < π(n; 4, 3) does not have natural density 1. This is
formal-conjectures' `knapowski_turan_natural_density_false` (`Wikipedia/ChebyshevBias.lean`, commit `9097e2f9`,
proof `sorry` there) with the same hypothesis; `HasDensity` is formal-conjectures' `Set.HasDensity` specialised
to ℕ with its default `A = Set.univ`, body verbatim (see the file header of `LeanClassics/ChebyshevMod4Density.lean`).

On the way, also under `hGRH`: Cramér's local mean value ∫_X^{2X} ψ(x, χ₄)² dx ≤ K X²
(`integral_sq_psiChi4_le`) and its short-difference form (`integral_sq_psiChi4_shift_sub_le`).

Other Lean work (GitHub code search, 2026-11-28): lefttosolve2/open-math-agents has reduction files for this
statement (`reductions/ChebyshevBias.knapowski_turan_natural_density_false.R1*.lean`) that split it into stated
analytic inputs; we found no proof of the statement itself.

## Other Lean proofs we know of (searched 2026-11-26)

| where | what it has |
|---|---|
| google-deepmind/formal-conjectures `ChebyshevBias.lean` (commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`) | unconditional `littlewood_mod_four_sign_changes` (proof `sorry`) and conditional `knapowski_turan_natural_density_false` with `hGRH` (proof `sorry`) |
| senamakel/conjectures-lean `docs/rh-lemmas/targets-analytic.md` | listed as a target, no proof |
| this package | the statement with no hypothesis, proved |

Searched by GitHub code search (default branches only) for `littlewood_mod_four_sign_changes` and
`chebyshevModFourLeadSet`. "None found" is a search result with those limits, not proof that nothing exists.

## What is in the package

This is the import closure of the result, cut out of a larger private development so it builds on its own:
263 modules (99005 lines of Lean) under their original module names, so the declaration names match
the larger development. `LeanClassics/` is our code; `Zeta23/` is a subset of Anthropic's zeta-23-lean
(Apache-2.0, `LICENSE.zeta23`, `NOTICE.zeta23`), ported to Lean v4.35.0. Only Mathlib (pinned at
`56a005855ea17e0b0958f73ec801ae140b0a1679`) is fetched at build time. Source commit: `b12367333a93441c73f357147939afc7a541964b`: the commit whose checks passed.

## Verify it

```
python3 check.py
```

It runs `lake exe cache get` and `lake build` (every module, not only those the root reaches), then:

* `AxiomAudit.lean`: 225 `#print axioms` lines, one per declaration of the mod-4 development. PASS needs
  every one to report only standard axioms, and the set of reported names to equal the set listed.
* `PlantedSorry.lean`: a planted `sorry` that the audit must report as `sorryAx`, so the audit is shown able to fail.
  (Lean exits 0 on a theorem that uses `sorry`; the check reads the axioms, not the exit code.)
* `controls/*.lean`: false variants of the statements (wrong sign, swapped race direction, a finite lead set, a
  zero from the Landau bound) that must fail at exactly the lines in `controls/EXPECT.json`, beside the true
  statements, which must be accepted.
* `MANIFEST.sha256`: every checked file hashes to the shipped bytes.

It writes `CHECK_RESULT.json` and exits 0 only on PASS.
