/-
Copyright (c) 2026 Skyler Niedzielski.
Upstream GRH formalization: Copyright (c) 2026 OpenAI (`openai/math` @ `0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache-2.0).

Licensed under the Apache License, Version 2.0 (see `LICENSE`).
-/
import LittlewoodMod4
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
# Unconditional Knapowski–Turán Mod-4 Refutation (Kaczorowski 1995) via `openai/math` GRH

Specializes `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` to the primitive Dirichlet
character `χ₄` mod `4` to discharge the `GRH(χ₄)` hypothesis in
`LeanClassics.ChebyshevMod4.knapowski_turan_natural_density_false`.
-/

namespace LeanClassics.ChebyshevMod4

/-- Any `s : ℂ` with `0 < s.re` is not a trivial zero of `L(s, χ₄)` (all trivial zeros are `≤ 0`). -/
private lemma not_mem_trivialZeros_chi4 {s : ℂ} (h0 : 0 < s.re) :
    s ∉ Int.cast '' OAI.NumberTheory.GRH.trivialZeros chi4 := by
  rintro ⟨m, hm, rfl⟩
  simp only [OAI.NumberTheory.GRH.trivialZeros, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] at hm
  have hm_le : m ≤ 0 := by
    split_ifs at hm
    · rcases hm with ⟨n, rfl⟩; omega
    · rcases hm with ⟨n, rfl⟩; omega
  have hre : ((m : ℂ)).re ≤ 0 := by
    simpa using (Int.cast_le (R := ℝ).mpr hm_le)
  linarith

/-- GRH for `L(s, χ₄)` directly from `openai/math`'s `GRH.generalized_riemann_hypothesis`. -/
theorem grh_chi4_via_oai_grh :
    ∀ s : ℂ, 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s = 0 →
      s.re = 1 / 2 := fun s h0 _ hs =>
  OAI.NumberTheory.GRH.generalized_riemann_hypothesis 4 chi4 chi4_isPrimitive s hs
    (not_mem_trivialZeros_chi4 h0)

/-- **Kaczorowski's (1995) refutation of Knapowski–Turán modulo 4** (`chebyshevModFourLeadSet`
does not have natural density `1`), discharged via `openai/math` GRH. -/
theorem knapowski_turan_natural_density_false_via_oai_grh :
    ¬ HasDensity chebyshevModFourLeadSet 1 :=
  knapowski_turan_natural_density_false grh_chi4_via_oai_grh

end LeanClassics.ChebyshevMod4
