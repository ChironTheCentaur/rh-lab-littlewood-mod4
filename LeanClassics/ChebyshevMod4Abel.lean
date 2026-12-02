/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/ChebyshevMod4Abel.lean in ChironTheCentaur/rh-lab (a private research repository) at commit b12367333a93441c73f357147939afc7a541964b.
-/
module

public import LeanClassics.ChebyshevMod4MeanSquare
public import LeanClassics.ChebyshevMod4Prime



/-!
# From `ψ(x, χ₄)` to `Σ χ₄(k) Λ(k)/log k`: the Abel remainder under GRH(χ₄)

Rung R3a of the mod-4 Chebyshev-bias ladder (Kaczorowski; `chebyshev-bias-mod4-2026-11-26/).

* `Achi_eq_abel` (no hypothesis): for `x ≥ 2`,
  `Achi x = ψ(x, χ₄)/log x + Hchi x`, `Hchi x = ∫_2^x ψ(t, χ₄)/(t log² t) dt` (Abel summation; `χ₄(2) = 0`).
* `integral_sq_psiChi4_div_sq_le` (GRH(χ₄)): `∫_1^{2^m} ψ(t, χ₄)²/t² dt ≤ m K` (dyadic sum of R2's
  `integral_sq_psiChi4_le`).
* `exists_abs_Hchi_le` (GRH(χ₄)): `|Hchi x| ≤ C √x / log x` for `x ≥ 8`.

Proof of the last: split `[2, x]` at `y = x^{1/3}`. Below `y` the trivial bound `|ψ(t, χ₄)| ≤ t log t` gives
`≤ 2y ≤ 12 √x / log x` (`log x ≤ 6 x^{1/6}`). Above `y`, `log t ≥ (log x)/3` and the pointwise AM-GM
`|ψ|/t ≤ (μ/2) ψ²/t² + 1/(2μ)` with `μ = √x / log x` against the dyadic bound `≤ 3 K log x`.

So the pointwise GRH bound (which loses `log³`) is never used: only R2's mean square.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Interval

noncomputable section

namespace LeanClassics.ChebyshevMod4

open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

/-- The Abel remainder `Hchi x = ∫_2^x ψ(t, χ₄)/(t log² t) dt`. -/
def Hchi (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, psiChi4 t / (t * Real.log t ^ 2)

lemma psiChi4_eq_Icc (t : ℝ) : psiChi4 t = ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c4 k * vonMangoldt k := by
  unfold psiChi4
  rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  simp

lemma hasDerivAt_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun y => (Real.log y)⁻¹) (-(t⁻¹) / Real.log t ^ 2) t :=
  (Real.hasDerivAt_log (by linarith)).inv (Real.log_pos ht).ne'

/-- **Abel summation.** `Achi x = ψ(x, χ₄)/log x + ∫_2^x ψ(t, χ₄)/(t log² t) dt` for `x ≥ 2`. -/
theorem Achi_eq_abel {x : ℝ} (hx : 2 ≤ x) : Achi x = psiChi4 x / Real.log x + Hchi x := by
  have hd : ∀ t ∈ Set.Icc (2 : ℝ) x, deriv (fun y => (Real.log y)⁻¹) t = -(t⁻¹) / Real.log t ^ 2 :=
    fun t ht => (hasDerivAt_inv_log (by linarith [ht.1])).deriv
  have hcont : ContinuousOn (fun t : ℝ => -(t⁻¹) / Real.log t ^ 2) (Set.Icc 2 x) := by
    refine ContinuousOn.div (ContinuousOn.neg (continuousOn_inv₀.mono fun t ht => ?_))
      ((Real.continuousOn_log.mono fun t ht => ?_).pow 2) fun t ht => ?_
    · exact (show (0 : ℝ) < t by linarith [ht.1]).ne'
    · exact (show (0 : ℝ) < t by linarith [ht.1]).ne'
    · exact pow_ne_zero _ (Real.log_pos (by linarith [ht.1])).ne'
  have key := sum_mul_eq_sub_integral_mul₁ (𝕜 := ℝ) (fun k : ℕ => c4 k * vonMangoldt k)
    (f := fun y => (Real.log y)⁻¹) (by simp) (by simp) x
    (fun t ht => (hasDerivAt_inv_log (by linarith [ht.1])).differentiableAt)
    ((hcont.integrableOn_Icc).congr_fun (fun t ht => (hd t ht).symm) measurableSet_Icc)
  have hA : Achi x = ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log k)⁻¹ * (c4 k * vonMangoldt k) := by
    unfold Achi
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_eq_inv_mul, mul_comm]
  rw [hA, key, ← psiChi4_eq_Icc, Hchi, intervalIntegral.integral_of_le hx, sub_eq_add_neg,
    ← integral_neg, inv_mul_eq_div]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [hd t (Ioc_subset_Icc_self ht), ← psiChi4_eq_Icc]
  have ht0 : t ≠ 0 := (show (0 : ℝ) < t by linarith [ht.1]).ne'
  field_simp

/-! ### The integrand of `Hchi` -/

lemma measurable_Hchi_integrand : Measurable fun t : ℝ => psiChi4 t / (t * Real.log t ^ 2) :=
  measurable_psiChi4.div (measurable_id.mul (Real.measurable_log.pow_const 2))

/-- `|ψ(t, χ₄)/(t log² t)| ≤ 2` for `t ≥ 2` (from `|ψ(t, χ₄)| ≤ t log t`). -/
lemma abs_Hchi_integrand_le {t : ℝ} (ht : 2 ≤ t) : |psiChi4 t / (t * Real.log t ^ 2)| ≤ 2 := by
  have ht0 : 0 < t := by linarith
  have hl2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
  have hl0 : 1 / 2 < Real.log t := by linarith [Real.log_two_gt_d9]
  have hψ : |psiChi4 t| ≤ t * Real.log t :=
    (abs_psiChi4_le_psi t).trans (psi_le_mul_log (by linarith))
  rw [abs_div, abs_of_pos (by positivity : 0 < t * Real.log t ^ 2), div_le_iff₀ (by positivity)]
  calc |psiChi4 t| ≤ t * Real.log t := hψ
    _ ≤ 2 * (t * Real.log t ^ 2) := by
        have : Real.log t ≤ 2 * Real.log t ^ 2 := by nlinarith
        nlinarith

lemma intervalIntegrable_Hchi_integrand {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => |psiChi4 t / (t * Real.log t ^ 2)|) volume a b :=
  intervalIntegrable_of_bound measurable_Hchi_integrand.abs (M := 2) fun t ht => by
    rw [uIoc_of_le hab] at ht
    rw [abs_abs]; exact abs_Hchi_integrand_le (ha.trans ht.1.le)

/-! ### The dyadic mean square of `ψ(t, χ₄)/t` -/

lemma measurable_sq_div_sq : Measurable fun t : ℝ => psiChi4 t ^ 2 / t ^ 2 :=
  (measurable_psiChi4.pow_const 2).div (measurable_id.pow_const 2)

lemma intervalIntegrable_sq_div_sq {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => psiChi4 t ^ 2 / t ^ 2) volume a b :=
  intervalIntegrable_of_bound measurable_sq_div_sq (M := Chebyshev.psi b ^ 2) fun t ht => by
    rw [uIoc_of_le hab] at ht
    have ht1 : 1 ≤ t := ha.trans ht.1.le
    have h1 := abs_psiChi4_le_of_le ht.2
    rw [abs_div, abs_pow, abs_pow, abs_of_pos (by linarith : (0 : ℝ) < t)]
    calc |psiChi4 t| ^ 2 / t ^ 2 ≤ |psiChi4 t| ^ 2 / 1 :=
          div_le_div_of_nonneg_left (by positivity) one_pos (by nlinarith)
      _ ≤ Chebyshev.psi b ^ 2 := by rw [div_one]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2

lemma intervalIntegrable_sq_psiChi4 {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun x => psiChi4 x ^ 2) volume a b := by
  simpa using intervalIntegrable_sq_psiChi4_comp (c := 1) hab one_pos

/-- **Dyadic sum of R2.** Under GRH(χ₄), `∫_1^{2^m} ψ(t, χ₄)²/t² dt ≤ m K`. -/
theorem integral_sq_psiChi4_div_sq_le (hGRH : GRHchi4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, ∫ t in (1 : ℝ)..2 ^ m, psiChi4 t ^ 2 / t ^ 2 ≤ m * K := by
  obtain ⟨K, hK0, hK⟩ := integral_sq_psiChi4_le hGRH
  refine ⟨K, hK0, fun m => ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
    have hY : (0 : ℝ) < 2 ^ m := by positivity
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (2 : ℝ) ^ m)
      (intervalIntegrable_sq_div_sq le_rfl h1)
      (intervalIntegrable_sq_div_sq h1 (by rw [h2]; linarith))]
    have hstep : ∫ t in (2 : ℝ) ^ m..2 ^ (m + 1), psiChi4 t ^ 2 / t ^ 2 ≤ K := by
      rw [h2]
      calc ∫ t in (2 : ℝ) ^ m..2 * 2 ^ m, psiChi4 t ^ 2 / t ^ 2
          ≤ ∫ t in (2 : ℝ) ^ m..2 * 2 ^ m, psiChi4 t ^ 2 / (2 ^ m) ^ 2 := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (intervalIntegrable_sq_div_sq h1 (by linarith))
              ((intervalIntegrable_sq_psiChi4 (by linarith)).div_const _) fun t ht => ?_
            exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
              (pow_le_pow_left₀ hY.le ht.1 2)
        _ = (∫ t in (2 : ℝ) ^ m..2 * 2 ^ m, psiChi4 t ^ 2) / (2 ^ m) ^ 2 :=
            intervalIntegral.integral_div _ _
        _ ≤ K * (2 ^ m) ^ 2 / (2 ^ m) ^ 2 := by
            gcongr; exact hK _ h1
        _ = K := by field_simp
    push_cast
    linarith

/-! ### The bound on `Hchi` -/

lemma rpow_third_mul_log_le {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 3 : ℝ) * Real.log x ≤ 6 * √x := by
  have hl := Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1 / 6)
  have e : x ^ (1 / 3 : ℝ) * x ^ (1 / 6 : ℝ) = √x := by
    rw [← Real.rpow_add hx, Real.sqrt_eq_rpow]; norm_num
  have hy : 0 ≤ x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx.le _
  calc x ^ (1 / 3 : ℝ) * Real.log x ≤ x ^ (1 / 3 : ℝ) * (x ^ (1 / 6 : ℝ) / (1 / 6)) :=
        mul_le_mul_of_nonneg_left hl hy
    _ = 6 * √x := by rw [← e]; ring

lemma two_le_rpow_third {x : ℝ} (hx : 8 ≤ x) : 2 ≤ x ^ (1 / 3 : ℝ) := by
  have e : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [← e]; exact Real.rpow_le_rpow (by norm_num) hx (by norm_num)

lemma rpow_third_le {x : ℝ} (hx : 1 ≤ x) : x ^ (1 / 3 : ℝ) ≤ x := by
  calc x ^ (1 / 3 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ = x := Real.rpow_one x

lemma log_rpow_third {x : ℝ} (hx : 0 < x) : Real.log (x ^ (1 / 3 : ℝ)) = Real.log x / 3 := by
  rw [Real.log_rpow hx]; ring

/-- `∫_y^x ψ(t, χ₄)²/t² ≤ 3 K log x` for `1 ≤ y ≤ x`, `x ≥ e`. -/
lemma integral_sq_div_sq_le_log (hGRH : GRHchi4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y x : ℝ, 1 ≤ y → y ≤ x → 1 ≤ Real.log x →
      ∫ t in y..x, psiChi4 t ^ 2 / t ^ 2 ≤ 3 * K * Real.log x := by
  obtain ⟨K, hK0, hK⟩ := integral_sq_psiChi4_div_sq_le hGRH
  refine ⟨K, hK0, fun y x hy hyx hl => ?_⟩
  have hx0 : 0 < x := by linarith
  have hl2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set m : ℕ := ⌈Real.log x / Real.log 2⌉₊ with hm
  have hmx : x ≤ 2 ^ m := by
    have h1 : Real.log x / Real.log 2 ≤ m := Nat.le_ceil _
    have h2 : Real.log x ≤ m * Real.log 2 := by rwa [div_le_iff₀ (by linarith)] at h1
    calc x = Real.exp (Real.log x) := (Real.exp_log hx0).symm
      _ ≤ Real.exp (m * Real.log 2) := Real.exp_le_exp.mpr h2
      _ = 2 ^ m := by rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have hm3 : (m : ℝ) ≤ 3 * Real.log x := by
    have h1 : (m : ℝ) < Real.log x / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : Real.log x / Real.log 2 ≤ 2 * Real.log x := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hint : ∀ a b : ℝ, 1 ≤ a → a ≤ b → 0 ≤ ∫ t in a..b, psiChi4 t ^ 2 / t ^ 2 := fun a b _ hab =>
    intervalIntegral.integral_nonneg hab fun t _ => by positivity
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sq_div_sq le_rfl hy) (intervalIntegrable_sq_div_sq hy (hyx.trans hmx))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sq_div_sq hy hyx) (intervalIntegrable_sq_div_sq (hy.trans hyx) hmx)
  have := hK m
  have h1 := hint 1 y le_rfl hy
  have h3 := hint x (2 ^ m) (hy.trans hyx) hmx
  nlinarith

/-- **The Abel remainder is of the race's size.** Under GRH(χ₄), `|Hchi x| ≤ C √x / log x` for `x ≥ 8`. -/
theorem exists_abs_Hchi_le (hGRH : GRHchi4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 8 ≤ x → |Hchi x| ≤ C * √x / Real.log x := by
  obtain ⟨K, hK0, hK⟩ := integral_sq_div_sq_le_log hGRH
  refine ⟨12 + 27 * K / 2 + 9 / 2, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set ℓ := Real.log x with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hℓ0 : 0 < ℓ := by linarith
  set y := x ^ (1 / 3 : ℝ) with hy
  have hy2 : 2 ≤ y := two_le_rpow_third hx
  have hyx : y ≤ x := rpow_third_le (by linarith)
  have hyℓ : y * ℓ ≤ 6 * √x := rpow_third_mul_log_le hx0
  have hsx : 0 < √x := Real.sqrt_pos.mpr hx0
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
  -- `|Hchi x| ≤ ∫_2^x |f|`
  have habs : |Hchi x| ≤ ∫ t in (2 : ℝ)..x, |psiChi4 t / (t * Real.log t ^ 2)| :=
    intervalIntegral.abs_integral_le_integral_abs (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := y)
    (intervalIntegrable_Hchi_integrand le_rfl hy2) (intervalIntegrable_Hchi_integrand hy2 hyx)] at habs
  -- piece 1: `[2, y]`
  have hp1 : ∫ t in (2 : ℝ)..y, |psiChi4 t / (t * Real.log t ^ 2)| ≤ 2 * y := by
    calc ∫ t in (2 : ℝ)..y, |psiChi4 t / (t * Real.log t ^ 2)| ≤ ∫ t in (2 : ℝ)..y, (2 : ℝ) :=
          intervalIntegral.integral_mono_on hy2 (intervalIntegrable_Hchi_integrand le_rfl hy2)
            intervalIntegrable_const fun t ht => abs_Hchi_integrand_le ht.1
      _ = 2 * (y - 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ 2 * y := by linarith
  -- piece 2: `[y, x]`, AM-GM with `μ = √x / ℓ`
  set μ := √x / ℓ with hμ
  have hμ0 : 0 < μ := by positivity
  have hp2 : ∫ t in y..x, |psiChi4 t / (t * Real.log t ^ 2)| ≤
      ∫ t in y..x, (9 / ℓ ^ 2) * ((μ / 2) * (psiChi4 t ^ 2 / t ^ 2) + 1 / (2 * μ)) := by
    refine intervalIntegral.integral_mono_on hyx (intervalIntegrable_Hchi_integrand hy2 hyx)
      (((intervalIntegrable_sq_div_sq (by linarith) hyx).const_mul (μ / 2)).add
        intervalIntegrable_const |>.const_mul _) fun t ht => ?_
    have ht0 : 0 < t := by linarith [ht.1]
    have hlt : ℓ / 3 ≤ Real.log t := by
      rw [← log_rpow_third hx0]; exact Real.log_le_log (by positivity) ht.1
    have hlt0 : 0 < Real.log t := by linarith
    have hamgm : |psiChi4 t| / t ≤ (μ / 2) * (psiChi4 t ^ 2 / t ^ 2) + 1 / (2 * μ) := by
      have e : psiChi4 t ^ 2 / t ^ 2 = (|psiChi4 t| / t) ^ 2 := by rw [div_pow, sq_abs]
      rw [e]
      set a := |psiChi4 t| / t
      have h : μ / 2 * a ^ 2 + 1 / (2 * μ) - a = (μ * a - 1) ^ 2 / (2 * μ) := by field_simp; ring
      have : 0 ≤ (μ * a - 1) ^ 2 / (2 * μ) := by positivity
      linarith
    rw [abs_div, abs_of_pos (by positivity : 0 < t * Real.log t ^ 2)]
    have hle : |psiChi4 t| / (t * Real.log t ^ 2) ≤ (9 / ℓ ^ 2) * (|psiChi4 t| / t) := by
      have h9 : ℓ ^ 2 ≤ 9 * Real.log t ^ 2 := by nlinarith
      have hinv : 1 / Real.log t ^ 2 ≤ 9 / ℓ ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc |psiChi4 t| / (t * Real.log t ^ 2) = (|psiChi4 t| / t) * (1 / Real.log t ^ 2) := by
            rw [div_mul_div_comm, mul_one]
        _ ≤ (|psiChi4 t| / t) * (9 / ℓ ^ 2) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = _ := by ring
    exact hle.trans (mul_le_mul_of_nonneg_left hamgm (by positivity))
  have hp2' : ∫ t in y..x, (9 / ℓ ^ 2) * ((μ / 2) * (psiChi4 t ^ 2 / t ^ 2) + 1 / (2 * μ)) ≤
      (9 / ℓ ^ 2) * ((μ / 2) * (3 * K * ℓ) + x / (2 * μ)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((intervalIntegrable_sq_div_sq (by linarith) hyx).const_mul (μ / 2)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have hI := hK y x (by linarith) hyx hℓ1
    have h2 : (x - y) * (1 / (2 * μ)) ≤ x / (2 * μ) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    gcongr
  -- assemble
  have e1 : (9 / ℓ ^ 2) * ((μ / 2) * (3 * K * ℓ) + x / (2 * μ)) =
      (27 * K / 2) * (√x / ℓ ^ 2) + (9 / 2) * (√x / ℓ) := by
    rw [hμ]; field_simp
    rw [Real.sq_sqrt hx0.le]; ring
  have hsl : √x / ℓ ^ 2 ≤ √x / ℓ := div_le_div_of_nonneg_left hsx.le hℓ0 (by nlinarith)
  have hy' : 2 * y ≤ 12 * (√x / ℓ) := by
    rw [mul_div_assoc', le_div_iff₀ hℓ0]; linarith
  have hfin : |Hchi x| ≤ (12 + 27 * K / 2 + 9 / 2) * (√x / ℓ) := by
    have := mul_le_mul_of_nonneg_left hsl (by positivity : (0 : ℝ) ≤ 27 * K / 2)
    nlinarith
  rw [mul_div_assoc]; exact hfin

end LeanClassics.ChebyshevMod4
