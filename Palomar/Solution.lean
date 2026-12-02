/-
Copyright 2025-2026 The Formal Conjectures Authors.
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib
public import LeanClassics.ChebyshevMod4Landau
public import LeanClassics.ChebyshevMod4Density

/-!
# Solution: Chebyshev's Bias Modulo 4 (Littlewood 1914 and Kaczorowski 1995)
-/

@[expose] public section

open Filter
open scoped Topology

namespace Nat

/-- `π(x; q, a)`: the number of primes `p ≤ x` satisfying `p ≡ a (mod q)`. -/
def primeCountingMod (x q : ℕ) (a : ZMod q) : ℕ :=
  ((Finset.range (x + 1)).filter fun p : ℕ => p.Prime ∧ (p : ZMod q) = a).card

end Nat

namespace Set

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace ChebyshevBias

/-- Integers `n ∈ ℕ` where `π(n; 4, 3) > π(n; 4, 1)`. -/
def chebyshevModFourLeadSet : Set ℕ :=
  {n : ℕ | n.primeCountingMod 4 1 < n.primeCountingMod 4 3}

theorem littlewood_mod_four_sign_changes :
    chebyshevModFourLeadSet.Infinite ∧
      {n : ℕ | n.primeCountingMod 4 3 < n.primeCountingMod 4 1}.Infinite :=
  LeanClassics.ChebyshevMod4.littlewood_mod_four_sign_changes

theorem knapowski_turan_natural_density_false
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s = 0 →
      s.re = 1 / 2) :
    ¬ chebyshevModFourLeadSet.HasDensity 1 :=
  LeanClassics.ChebyshevMod4.knapowski_turan_natural_density_false hGRH

end ChebyshevBias
