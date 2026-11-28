import LeanClassics.ChebyshevMod4Density
open LeanClassics.ChebyshevMod4
-- Planted: lines 8, 10, 12, 14 are FALSE as stated and must fail; lines 16-30 are TRUE and must be accepted.
-- Line 8: the GRH hypothesis cannot be dropped; 10: under GRH the lead set does NOT have density 1;
-- 12: the Abel-remainder constant cannot be negative; 14: Abel's formula divides by log x, not multiplies.
-- Lines 16-30: rung R3 in formal-conjectures' wording and its inputs, and the copied definitions unfolded.

example : ¬ HasDensity chebyshevModFourLeadSet 1 := knapowski_turan_natural_density_false

example (h : GRHchi4) : HasDensity chebyshevModFourLeadSet 1 := knapowski_turan_natural_density_false h

example (h : GRHchi4) : ∃ C : ℝ, C < 0 ∧ ∀ x : ℝ, 8 ≤ x → |Hchi x| ≤ C * √x / Real.log x := exists_abs_Hchi_le h

example {x : ℝ} (hx : 2 ≤ x) : Achi x = psiChi4 x * Real.log x + Hchi x := Achi_eq_abel hx

example (h : ∀ s : ℂ, 0 < s.re → s.re < 1 →
    DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s = 0 → s.re = 1 / 2) :
    ¬ HasDensity chebyshevModFourLeadSet 1 := knapowski_turan_natural_density_false h

example (S : Set ℕ) (α : ℝ) :
    HasDensity S α = Filter.Tendsto (fun b : ℕ => partialDensity S b) Filter.atTop (nhds α) := rfl

example (S : Set ℕ) (b : ℕ) :
    partialDensity S b = ((S ∩ Set.univ) ∩ Set.Iio b).ncard / (Set.univ ∩ Set.Iio b).ncard := rfl

example : chebyshevModFourLeadSet = {n : ℕ | primeCountingMod n 4 1 < primeCountingMod n 4 3} := rfl

example (h : GRHchi4) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 8 ≤ x → |Hchi x| ≤ C * √x / Real.log x := exists_abs_Hchi_le h

example {x : ℝ} (hx : 2 ≤ x) : Achi x = psiChi4 x / Real.log x + Hchi x := Achi_eq_abel hx
