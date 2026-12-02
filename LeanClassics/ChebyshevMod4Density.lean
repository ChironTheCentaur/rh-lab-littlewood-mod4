/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/ChebyshevMod4Density.lean in ChironTheCentaur/rh-lab (a private research repository) at commit b12367333a93441c73f357147939afc7a541964b.
The definitions partialDensity and HasDensity in this file are formal-conjectures' Set.partialDensity and Set.HasDensity
(FormalConjecturesForMathlib/Data/Set/Density.lean at commit 9097e2f9; Copyright The Formal Conjectures Authors,
Apache License, Version 2.0), specialised to ℕ with A = Set.univ, bodies verbatim.
-/
module

public import LeanClassics.ChebyshevMod4Abel
public import LeanClassics.ChebyshevMod4Ingham



/-!
# Knapowski–Turán modulo 4 under GRH(χ₄): the lead set does not have natural density 1

Rung R3 of the mod-4 Chebyshev-bias ladder (Kaczorowski; `chebyshev-bias-mod4-2026-11-26/).

Target: formal-conjectures `knapowski_turan_natural_density_false` (ChebyshevBias.lean, `9097e2f9`):
under GRH for `L(s, χ₄)` alone, the set `{n | π(n; 4, 1) < π(n; 4, 3)}` does not have natural density `1`
(`Set.HasDensity`, copied below for `β = ℕ`, `A = Set.univ`).

Proof. Suppose it had. Its complement `E` then has density `0` (`card_compl_le_of_hasDensity_one`). In the
prime side of Ingham's method (`ChebyshevMod4Prime`), `P_χ = ∫ w(t) Achi(t) dt` with `w ≥ 0`, `∫ w = 1`,
support `[e^v, e^{v+δ}]` and `w ≤ c/(δ e^v)`. Off `E` the race is negative, so `Achi ≤ 2C s`,
`s = e^{(v+1)/2}/v` (R1a). On `E`, `Achi = ψ(x, χ₄)/log x + Hchi x` (R3a) with `|Hchi x| ≤ C_H s`, and the
pointwise AM-GM `|ψ|/v ≤ μ s + ψ²/(4 μ e^{(v+1)/2} v)` leaves `∫_{e^v}^{e^{v+1}} ψ² ≤ 5 K e^{2v}` (R2) and the
measure of the `E`-part of `[e^v, e^{v+1}]`, which is `≤ ε (e^{v+1} + 1)`. Hence
`c_v P_χ ≤ 2 C e^{1/2} + 4 e^{1/2} (C_H + μ)(c/δ) ε + 5 c K /(4 μ δ e^{1/2})`; choosing `μ`, then `ε`, gives
`c_v P_χ ≤ 2 C e^{1/2} + 2` for each `δ` and all large `v` (`prime_side_chi_le_of_density`). The rest is R1b
unchanged: `Re Z_χ(v) ≥ −B` eventually, for every `δ` with `B` independent of `δ`
(`eventually_re_Zchi_ge_of_density`), which `false_of_eventually_s_re_Zchi_ge` (`s = 1`) refutes.

No Fejér change is needed: the exceptional set is absorbed inside the width-`δ` average that `w` already takes.
The pointwise GRH bound for `ψ(x, χ₄)` (which loses `log³`) is never used.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Interval

noncomputable section

namespace LeanClassics.ChebyshevMod4

open LeanClassics.PiLiTest
open LeanClassics.PiLiPrime (w w_nonneg w_ne_zero continuousOn_w intervalIntegrable_w integral_w
  two_le_exp cv_nonneg)
open LeanClassics.PiLiEF (L₁)
open Zeta23 Zeta23.ThmE
open ArithmeticFunction (vonMangoldt)

local notation "sT" => Real.smoothTransition

variable {δ : ℝ}

/-! ### Natural density (formal-conjectures' definitions) -/

/-- formal-conjectures' `Set.partialDensity` (`FormalConjecturesForMathlib/Data/Set/Density.lean` at `9097e2f9`),
specialised to `β = ℕ` with its default `A = Set.univ`; body verbatim. -/
def partialDensity (S : Set ℕ) (b : ℕ) : ℝ :=
  ((S ∩ Set.univ) ∩ Set.Iio b).ncard / (Set.univ ∩ Set.Iio b).ncard

/-- formal-conjectures' `Set.HasDensity` (same file), specialised to `β = ℕ`, `A = Set.univ`. -/
def HasDensity (S : Set ℕ) (α : ℝ) : Prop :=
  Tendsto (fun b : ℕ => partialDensity S b) atTop (𝓝 α)

open Classical in
lemma partialDensity_eq (S : Set ℕ) (b : ℕ) :
    partialDensity S b = (((Finset.range b).filter (· ∈ S)).card : ℝ) / b := by
  unfold partialDensity
  have h1 : (S ∩ Set.univ) ∩ Set.Iio b = ↑((Finset.range b).filter (· ∈ S)) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_Iio, Finset.coe_filter,
      Finset.mem_range, Set.mem_ofPred_eq]
    exact and_comm
  have h2 : Set.univ ∩ Set.Iio b = ↑(Finset.range b) := by
    ext n; simp
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]

open Classical in
/-- Density `1` for `S` means density `0` for its complement. -/
lemma card_compl_le_of_hasDensity_one {S : Set ℕ} (h : HasDensity S 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (((Finset.range N).filter (· ∈ Sᶜ)).card : ℝ) ≤ ε * N := by
  filter_upwards [h.eventually (lt_mem_nhds (show 1 - ε < 1 by linarith)), eventually_ge_atTop 1]
    with N hN hN1
  rw [partialDensity_eq] at hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range N) (fun n => n ∈ S)
  rw [Finset.card_range] at hsum
  have hsum' : (((Finset.range N).filter (· ∈ S)).card : ℝ) +
      ((Finset.range N).filter (· ∈ Sᶜ)).card = N := by exact_mod_cast hsum
  rw [lt_div_iff₀ hNpos] at hN
  nlinarith

/-! ### The weight `w` against a nonnegative function -/

lemma w_le (hδ : 0 < δ) {v c : ℝ} (hc : ∀ u, |deriv sT u| ≤ c) {x : ℝ} (hx : 0 < x) :
    w δ v x ≤ c / δ / x := by
  unfold w
  have h := (le_abs_self _).trans (hc ((Real.log x - v) / δ))
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h hδ.le) hx.le

/-- `∫_2^{e^{v+1}} w g ≤ (c/δ)/e^v · ∫_{e^v}^{e^{v+1}} g` for `g ≥ 0`. -/
lemma integral_w_mul_le (hδ : 0 < δ) {v : ℝ} (hv : 2 ≤ v) {c : ℝ} (hc : ∀ u, |deriv sT u| ≤ c)
    {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hgi : IntervalIntegrable g volume 2 (Real.exp (v + 1))) :
    ∫ x in (2 : ℝ)..Real.exp (v + 1), w δ v x * g x ≤
      c / δ / Real.exp v * ∫ x in Real.exp v..Real.exp (v + 1), g x := by
  set X := Real.exp v with hXdef
  set X' := Real.exp (v + 1) with hX'def
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hX2 : 2 ≤ X := two_le_exp (by linarith)
  have hXX' : X ≤ X' := Real.exp_le_exp.mpr (by linarith)
  have hwc : ContinuousOn (w δ v) [[2, X']] := continuousOn_w.mono fun x hx => by
    rw [uIcc_of_le (hX2.trans hXX')] at hx; simp only [mem_Ioi]; linarith [hx.1]
  have hint : IntervalIntegrable (fun x => w δ v x * g x) volume 2 X' := hgi.continuousOn_mul hwc
  have hint1 : IntervalIntegrable (fun x => w δ v x * g x) volume 2 X :=
    hint.mono_set (by rw [uIcc_of_le (hX2.trans hXX'), uIcc_of_le hX2]; exact Icc_subset_Icc_right hXX')
  have hint2 : IntervalIntegrable (fun x => w δ v x * g x) volume X X' :=
    hint.mono_set (by rw [uIcc_of_le (hX2.trans hXX'), uIcc_of_le hXX']; exact Icc_subset_Icc_left hX2)
  have hgi2 : IntervalIntegrable g volume X X' :=
    hgi.mono_set (by rw [uIcc_of_le (hX2.trans hXX'), uIcc_of_le hXX']; exact Icc_subset_Icc_left hX2)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h0 : ∫ x in (2 : ℝ)..X, w δ v x * g x = 0 := by
    have : ∫ x in (2 : ℝ)..X, w δ v x * g x = ∫ x in (2 : ℝ)..X, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ X := by
        rw [ae_iff]; simp
      filter_upwards [hne] with x hx hxI
      rw [uIoc_of_le hX2] at hxI
      have hxX : x < X := lt_of_le_of_ne hxI.2 hx
      by_contra hne'
      have hw : w δ v x ≠ 0 := fun h => hne' (by rw [h, zero_mul])
      have := (w_ne_zero hδ (by linarith [hxI.1]) hw).1
      linarith
    rw [this, intervalIntegral.integral_zero]
  rw [h0, zero_add, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hXX' hint2 (hgi2.const_mul _) fun x hx => ?_
  have hx0 : 0 < x := by linarith [hx.1]
  have hwx : w δ v x ≤ c / δ / X :=
    (w_le hδ hc hx0).trans (div_le_div_of_nonneg_left (by positivity) (by linarith) hx.1)
  exact mul_le_mul_of_nonneg_right hwx (hg0 x)

/-! ### The exceptional part of a window -/

/-- `1_E(⌊x⌋)`. -/
def gE (E : Set ℕ) (x : ℝ) : ℝ := (Nat.floor ⁻¹' E : Set ℝ).indicator (fun _ => (1 : ℝ)) x

lemma measurableSet_floor_preimage (E : Set ℕ) : MeasurableSet (Nat.floor ⁻¹' E : Set ℝ) :=
  Nat.measurable_floor MeasurableSet.of_discrete

lemma gE_nonneg (E : Set ℕ) (x : ℝ) : 0 ≤ gE E x := by
  unfold gE; exact indicator_nonneg (fun _ _ => zero_le_one) x

lemma gE_le_one (E : Set ℕ) (x : ℝ) : gE E x ≤ 1 := by
  unfold gE; exact indicator_le_self' (fun _ _ => zero_le_one) x |>.trans le_rfl

lemma intervalIntegrable_gE (E : Set ℕ) (a b : ℝ) : IntervalIntegrable (gE E) volume a b :=
  intervalIntegrable_of_bound (measurable_const.indicator (measurableSet_floor_preimage E)) (M := 1)
    fun x _ => by
      show |gE E x| ≤ 1
      rw [abs_of_nonneg (gE_nonneg E x)]; exact gE_le_one E x

open Classical in
/-- `∫_a^b 1_E(⌊x⌋) dx ≤ #{n ≤ ⌊b⌋ : n ∈ E}`. -/
lemma integral_gE_le (E : Set ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, gE E x ≤ (((Finset.range (⌊b⌋₊ + 1)).filter (· ∈ E)).card : ℝ) := by
  have hS := measurableSet_floor_preimage E
  unfold gE
  rw [intervalIntegral.integral_of_le hab, setIntegral_indicator hS, setIntegral_const, smul_eq_mul,
    mul_one]
  set F := (Finset.range (⌊b⌋₊ + 1)).filter (· ∈ E)
  have hfin : volume (⋃ n ∈ F, Ico (n : ℝ) (n + 1)) ≠ ⊤ :=
    ((measure_biUnion_finset_le F _).trans_lt (ENNReal.sum_lt_top.mpr fun n _ => measure_Ico_lt_top)).ne
  calc volume.real (Ioc a b ∩ (Nat.floor ⁻¹' E : Set ℝ)) ≤ volume.real (⋃ n ∈ F, Ico (n : ℝ) (n + 1)) := by
        refine measureReal_mono ?_ hfin
        intro x ⟨hx, hxE⟩
        have hx0 : 0 ≤ x := ha.trans hx.1.le
        refine mem_iUnion₂.mpr ⟨⌊x⌋₊, ?_, Nat.floor_le hx0, Nat.lt_floor_add_one x⟩
        simp only [F, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (Nat.floor_le_floor hx.2), hxE⟩
    _ ≤ ∑ n ∈ F, volume.real (Ico (n : ℝ) (n + 1)) := measureReal_biUnion_finset_le _ _
    _ = F.card := by simp [Real.volume_real_Ico]

/-! ### The mean square of `ψ(x, χ₄)` on `[e^v, e^{v+1}]` -/

lemma integral_sq_psiChi4_window_le (hGRH : GRHchi4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : ℝ, 0 ≤ v →
      ∫ x in Real.exp v..Real.exp (v + 1), psiChi4 x ^ 2 ≤ 5 * K * Real.exp v ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := integral_sq_psiChi4_le hGRH
  refine ⟨K, hK0, fun v hv => ?_⟩
  set X := Real.exp v
  have hX1 : 1 ≤ X := Real.one_le_exp hv
  have hX' : Real.exp (v + 1) = X * Real.exp 1 := by rw [Real.exp_add]
  have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h1 : X ≤ Real.exp (v + 1) := by rw [hX']; nlinarith
  have h2 : Real.exp (v + 1) ≤ 4 * X := by rw [hX']; nlinarith
  have hnn : 0 ≤ ∫ x in Real.exp (v + 1)..4 * X, psiChi4 x ^ 2 :=
    intervalIntegral.integral_nonneg h2 fun x _ => sq_nonneg _
  have hs1 := intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_sq_psiChi4 h1)
    (intervalIntegrable_sq_psiChi4 h2)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sq_psiChi4 (show X ≤ 2 * X by linarith))
    (intervalIntegrable_sq_psiChi4 (show 2 * X ≤ 2 * (2 * X) by linarith))
  rw [show 2 * (2 * X) = 4 * X by ring] at hs2
  have hA := hK X hX1
  have hB := hK (2 * X) (by linarith)
  rw [show 2 * (2 * X) = 4 * X by ring] at hB
  nlinarith

/-! ### The prime side with an exceptional set of density `0` -/

/-- The scale `s = e^{(v+1)/2}/v` and the AM-GM weight `κ = 1/(4 μ e^{(v+1)/2} v)`. -/
def sc (v : ℝ) : ℝ := Real.exp ((v + 1) / 2) / v

def κw (μ v : ℝ) : ℝ := 1 / (4 * μ * Real.exp ((v + 1) / 2) * v)

/-- **Pointwise bound on a window.** For `x ∈ [e^v, e^{v+1}]`: off the exceptional set `E` the race is
negative and `Achi ≤ 2 C s`; on `E`, `Achi = ψ/log x + Hchi ≤ (C_H + μ) s + κ ψ²`. -/
lemma Achi_le_window {C CH μ v x : ℝ} {N₀ : ℕ} (hC0 : 0 ≤ C)
    (hN₀ : ∀ b : ℕ, N₀ ≤ b → |race b - PiChi b| ≤ C * √(b : ℝ) / Real.log b) (hCH0 : 0 ≤ CH)
    (hCH : ∀ x : ℝ, 8 ≤ x → |Hchi x| ≤ CH * √x / Real.log x) (hμ0 : 0 < μ) (hv7 : 7 ≤ v)
    (hXN : (N₀ : ℝ) + 1 ≤ Real.exp v) (hx1 : Real.exp v ≤ x) (hx2 : x ≤ Real.exp (v + 1)) :
    Achi x ≤ 2 * C * sc v + (CH + μ) * sc v * gE chebyshevModFourLeadSetᶜ x +
      κw μ v * psiChi4 x ^ 2 := by
  have hv2 : 2 ≤ v := by linarith
  have hv0 : 0 < v := by linarith
  have hx0 : 0 < x := (Real.exp_pos v).trans_le hx1
  have hX8 : 8 ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
  set E2 := Real.exp ((v + 1) / 2) with hE2def
  have hE20 : 0 < E2 := Real.exp_pos _
  have hs0 : 0 ≤ sc v := by unfold sc; positivity
  have hκ0 : 0 ≤ κw μ v := by unfold κw; positivity
  obtain ⟨-, hn2, hsc⟩ := scale_le hv2 hx1 hx2
  have hsc' : √(⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊ ≤ 2 * sc v := by
    rw [sc, mul_div_assoc']; exact hsc
  have hgE0 := gE_nonneg chebyshevModFourLeadSetᶜ x
  have hq0 : 0 ≤ κw μ v * psiChi4 x ^ 2 := by positivity
  by_cases hxL : ⌊x⌋₊ ∈ chebyshevModFourLeadSet
  · have hr : race ⌊x⌋₊ < 0 := (mem_chebyshevModFourLeadSet_iff _).mp hxL
    have hNn : N₀ ≤ ⌊x⌋₊ := Nat.le_floor (by linarith)
    have h1 := (abs_le.mp (hN₀ _ hNn)).1
    rw [Achi_eq]
    have h3 : C * √(⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊ ≤ C * (2 * sc v) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hsc' hC0
    have h4 : 0 ≤ (CH + μ) * sc v * gE chebyshevModFourLeadSetᶜ x := by positivity
    linarith
  · have hg1 : gE chebyshevModFourLeadSetᶜ x = 1 := by
      unfold gE; rw [indicator_of_mem]; exact hxL
    rw [hg1, Achi_eq_abel (by linarith)]
    have hlx : v ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0]; exact hx1
    have hψ : psiChi4 x / Real.log x ≤ |psiChi4 x| / v := by
      calc psiChi4 x / Real.log x ≤ |psiChi4 x| / Real.log x :=
            div_le_div_of_nonneg_right (le_abs_self _) (by linarith)
        _ ≤ |psiChi4 x| / v := div_le_div_of_nonneg_left (abs_nonneg _) hv0 hlx
    have hH : Hchi x ≤ CH * sc v := by
      have h := (le_abs_self _).trans (hCH x (by linarith))
      have hsx : √x ≤ E2 := by
        rw [hE2def, Real.exp_half]; exact Real.sqrt_le_sqrt hx2
      calc Hchi x ≤ CH * √x / Real.log x := h
        _ ≤ CH * E2 / v := by
            rw [mul_div_assoc, mul_div_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hCH0
            calc √x / Real.log x ≤ E2 / Real.log x :=
                  div_le_div_of_nonneg_right hsx (by linarith)
              _ ≤ E2 / v := div_le_div_of_nonneg_left hE20.le hv0 hlx
        _ = CH * sc v := by rw [sc, mul_div_assoc]
    have hamgm : |psiChi4 x| / v ≤ μ * sc v + κw μ v * psiChi4 x ^ 2 := by
      have key : |psiChi4 x| ≤ μ * E2 + psiChi4 x ^ 2 / (4 * μ * E2) := by
        have hL : 0 < 4 * μ * E2 := by positivity
        have e : μ * E2 + psiChi4 x ^ 2 / (4 * μ * E2) =
            (4 * μ * E2 * (μ * E2) + psiChi4 x ^ 2) / (4 * μ * E2) := by
          rw [add_div, mul_div_cancel_left₀ _ hL.ne']
        rw [e, le_div_iff₀ hL]
        nlinarith [sq_nonneg (|psiChi4 x| - 2 * μ * E2), sq_abs (psiChi4 x)]
      have e2 : (μ * E2 + psiChi4 x ^ 2 / (4 * μ * E2)) / v = μ * sc v + κw μ v * psiChi4 x ^ 2 := by
        rw [sc, κw, ← hE2def]; field_simp
      rw [← e2]; exact div_le_div_of_nonneg_right key hv0.le
    have h2C : 0 ≤ 2 * C * sc v := by positivity
    linarith

lemma alg_t1 {v E1 e C : ℝ} (hv : 0 < v) (hE1 : 0 < E1) :
    v / E1 * (2 * C * (E1 * e / v)) = 2 * C * e := by
  field_simp

lemma alg_t2 {v E1 e CH μ c δ ε : ℝ} (hv : 0 < v) (hE1 : 0 < E1) (hδ : 0 < δ) :
    v / E1 * ((CH + μ) * (E1 * e / v) * (c / δ / (E1 * E1) * (ε * (E1 * E1 * (e * e) + 1)))) =
      e * (CH + μ) * (c / δ) * ε * (e * e + 1 / (E1 * E1)) := by
  field_simp

lemma alg_t3 {v E1 e μ c δ K : ℝ} (hv : 0 < v) (hE1 : 0 < E1) (he : 0 < e) (hμ : 0 < μ) (hδ : 0 < δ) :
    v / E1 * (1 / (4 * μ * (E1 * e) * v) * (c / δ / (E1 * E1) * (5 * K * (E1 * E1) ^ 2))) =
      (5 * c * K / (4 * δ)) / μ / e := by
  field_simp

open Classical in
/-- **The integrated bound.** With the pointwise bound of `Achi_le_window` on `[e^v, e^{v+1}]`,
`P_χ ≤ 2 C s + (C_H + μ) s · (c/δ)/e^v · ε (e^{v+1} + 1) + κ · (c/δ)/e^v · 5 K e^{2v}`. -/
lemma integral_w_Achi_le_window {C CH μ K c ε v : ℝ} {Nε : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv7 : 7 ≤ v)
    (hC0 : 0 ≤ C) (hCH0 : 0 ≤ CH) (hμ0 : 0 < μ) (hε0 : 0 < ε) (hc : ∀ u, |deriv sT u| ≤ c)
    (hpt : ∀ x, Real.exp v ≤ x → x ≤ Real.exp (v + 1) →
      Achi x ≤ 2 * C * sc v + (CH + μ) * sc v * gE chebyshevModFourLeadSetᶜ x + κw μ v * psiChi4 x ^ 2)
    (hK : ∫ x in Real.exp v..Real.exp (v + 1), psiChi4 x ^ 2 ≤ 5 * K * Real.exp v ^ 2)
    (hNε : ∀ b : ℕ, Nε ≤ b →
      (((Finset.range b).filter (· ∈ chebyshevModFourLeadSetᶜ)).card : ℝ) ≤ ε * b)
    (hXN : (Nε : ℝ) ≤ Real.exp v) :
    ∫ t in Ioc 2 (Real.exp (v + 1)), w δ v t * Achi t ≤
      2 * C * sc v + (CH + μ) * sc v * (c / δ / Real.exp v * (ε * (Real.exp (v + 1) + 1))) +
        κw μ v * (c / δ / Real.exp v * (5 * K * Real.exp v ^ 2)) := by
  have hv2 : 2 ≤ v := by linarith
  have hv0 : 0 < v := by linarith
  set L := chebyshevModFourLeadSet
  set X := Real.exp v with hXdef
  set X' := Real.exp (v + 1) with hX'def
  have hX2 : (2 : ℝ) ≤ X := two_le_exp (by linarith)
  have hXX' : X ≤ X' := Real.exp_le_exp.mpr (by linarith)
  have hX'2 : (2 : ℝ) ≤ X' := hX2.trans hXX'
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hs0 : 0 ≤ sc v := by unfold sc; positivity
  have hκ0 : 0 ≤ κw μ v := by unfold κw; positivity
  rw [← intervalIntegral.integral_of_le hX'2]
  have hwc : ContinuousOn (w δ v) [[2, X']] := continuousOn_w.mono fun x hx => by
    rw [uIcc_of_le hX'2] at hx; simp only [mem_Ioi]; linarith [hx.1]
  have hi1 : IntervalIntegrable (w δ v) volume 2 X' := intervalIntegrable_w two_pos (by positivity)
  have hi2 : IntervalIntegrable (fun x => w δ v x * gE Lᶜ x) volume 2 X' :=
    (intervalIntegrable_gE Lᶜ 2 X').continuousOn_mul hwc
  have hi3 : IntervalIntegrable (fun x => w δ v x * psiChi4 x ^ 2) volume 2 X' :=
    (intervalIntegrable_sq_psiChi4 hX'2).continuousOn_mul hwc
  have hmono : ∫ x in (2 : ℝ)..X', w δ v x * Achi x ≤
      ∫ x in (2 : ℝ)..X', (w δ v x * (2 * C * sc v) + (CH + μ) * sc v * (w δ v x * gE Lᶜ x) +
        κw μ v * (w δ v x * psiChi4 x ^ 2)) := by
    refine intervalIntegral.integral_mono_on hX'2 (intervalIntegrable_w_mul_Achi hv2)
      (((hi1.mul_const _).add (hi2.const_mul _)).add (hi3.const_mul _)) fun x hx => ?_
    have hx0 : 0 < x := by linarith [hx.1]
    by_cases hw : w δ v x = 0
    · simp [hw]
    · obtain ⟨h1, h2⟩ := w_ne_zero hδ hx0 hw
      have h2' : x ≤ X' := h2.trans (Real.exp_le_exp.mpr (by linarith))
      have := mul_le_mul_of_nonneg_left (hpt x h1 h2') (w_nonneg (v := v) hδ hx0)
      linarith
  have hsplit : ∫ x in (2 : ℝ)..X', (w δ v x * (2 * C * sc v) + (CH + μ) * sc v * (w δ v x * gE Lᶜ x) +
        κw μ v * (w δ v x * psiChi4 x ^ 2)) =
      2 * C * sc v + (CH + μ) * sc v * (∫ x in (2 : ℝ)..X', w δ v x * gE Lᶜ x) +
        κw μ v * ∫ x in (2 : ℝ)..X', w δ v x * psiChi4 x ^ 2 := by
    rw [intervalIntegral.integral_add ((hi1.mul_const _).add (hi2.const_mul _)) (hi3.const_mul _),
      intervalIntegral.integral_add (hi1.mul_const _) (hi2.const_mul _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hX'def, integral_w hδ hδ1 hv2, one_mul]
  have hIE : ∫ x in (2 : ℝ)..X', w δ v x * gE Lᶜ x ≤ c / δ / X * (ε * (X' + 1)) := by
    refine (integral_w_mul_le hδ hv2 hc (gE_nonneg Lᶜ) (intervalIntegrable_gE Lᶜ 2 X')).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (integral_gE_le Lᶜ (by positivity) hXX').trans ?_
    have hNle : Nε ≤ ⌊X'⌋₊ + 1 := (Nat.le_floor (by linarith)).trans (Nat.le_succ _)
    refine le_trans (le_of_eq (by congr 2; ext n; simp)) ((hNε _ hNle).trans ?_)
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ X')]) hε0.le
  have hIψ : ∫ x in (2 : ℝ)..X', w δ v x * psiChi4 x ^ 2 ≤ c / δ / X * (5 * K * X ^ 2) :=
    (integral_w_mul_le hδ hv2 hc (fun x => sq_nonneg _) (intervalIntegrable_sq_psiChi4 hX'2)).trans
      (mul_le_mul_of_nonneg_left hK (by positivity))
  rw [hsplit] at hmono
  have h1 := mul_le_mul_of_nonneg_left hIE (by positivity : (0 : ℝ) ≤ (CH + μ) * sc v)
  have h2 := mul_le_mul_of_nonneg_left hIψ hκ0
  linarith

open Classical in
/-- **Prime side, upper, with an exceptional set.** Under GRH(χ₄), if the complement of the lead set has
density `0`, then for every `δ ∈ (0, 1]`, `c_v P_χ ≤ C₀` for all large `v`, with `C₀` independent of `δ`. -/
theorem prime_side_chi_le_of_density (hGRH : GRHchi4)
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (((Finset.range N).filter (· ∈ chebyshevModFourLeadSetᶜ)).card : ℝ) ≤ ε * N) :
    ∃ C₀ : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ v in atTop,
      cv v * ∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, c4 k * vonMangoldt k * φ δ v (Real.log k) ≤ C₀ := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_race_sub_PiChi_le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC
  obtain ⟨CH, hCH0, hCH⟩ := exists_abs_Hchi_le hGRH
  obtain ⟨K, hK0, hK⟩ := integral_sq_psiChi4_window_le hGRH
  obtain ⟨c, hc1, hc⟩ := LeanClassics.VonKoch.exists_ramp_bound
  have hc' : ∀ u, |deriv sT u| ≤ c := fun u => (hc u).1
  set e := Real.exp (1 / 2) with he
  have he0 : 0 < e := Real.exp_pos _
  have hee : e * e = Real.exp 1 := by rw [he, ← Real.exp_add]; norm_num
  have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  refine ⟨2 * C * e + 2, fun δ hδ hδ1 => ?_⟩
  set μ := 5 * c * K / (4 * δ) + 1 with hμ
  have hμ0 : 0 < μ := by positivity
  set A := 4 * e * (CH + μ) * (c / δ) with hA
  have hA0 : 0 ≤ A := by positivity
  set ε := 1 / (A + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hεA : ε * A ≤ 1 := by
    rw [hε, div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
  obtain ⟨Nε, hNε⟩ := eventually_atTop.mp (hE ε hε0)
  filter_upwards [eventually_ge_atTop 7, Real.tendsto_exp_atTop.eventually_ge_atTop ((N₀ : ℝ) + 1 + Nε)]
    with v hv7 hvN
  have hv0 : 0 < v := by linarith
  have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have hNe0 : (0 : ℝ) ≤ Nε := Nat.cast_nonneg _
  have hP := integral_w_Achi_le_window (C := C) (CH := CH) (μ := μ) (K := K) (c := c) (ε := ε) (Nε := Nε)
    hδ hδ1 hv7 hC0 hCH0 hμ0 hε0 hc'
    (fun x hx1 hx2 => Achi_le_window hC0 hN₀ hCH0 hCH hμ0 hv7 (by linarith) hx1 hx2)
    (hK v hv0.le) hNε (by linarith)
  rw [sum_chi_eq_integral hδ hδ1 (by linarith)]
  set E1 := Real.exp (v / 2) with hE1
  have hE10 : 0 < E1 := Real.exp_pos _
  have hE11 : 1 ≤ E1 := Real.one_le_exp (by linarith)
  have hX : Real.exp v = E1 * E1 := by rw [hE1, ← Real.exp_add]; ring_nf
  have hX' : Real.exp (v + 1) = E1 * E1 * (e * e) := by
    rw [hE1, hee, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hE2 : Real.exp ((v + 1) / 2) = E1 * e := by rw [hE1, he, ← Real.exp_add]; ring_nf
  have hcv : cv v = v / E1 := by
    simp only [cv, hE1]; rw [Real.exp_neg, ← div_eq_mul_inv]
  have hcv0 : 0 ≤ cv v := cv_nonneg hv0.le
  have hscv : sc v = E1 * e / v := by rw [sc, hE2]
  have hκv : κw μ v = 1 / (4 * μ * (E1 * e) * v) := by rw [κw, hE2]
  have t1 : cv v * (2 * C * sc v) = 2 * C * e := by
    rw [hcv, hscv]; exact alg_t1 hv0 hE10
  have t2 : cv v * ((CH + μ) * sc v * (c / δ / Real.exp v * (ε * (Real.exp (v + 1) + 1)))) ≤ 1 := by
    rw [hcv, hscv, hX, hX', alg_t2 hv0 hE10 hδ]
    have hb : e * e + 1 / (E1 * E1) ≤ 4 := by
      have : 1 / (E1 * E1) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
    have hpos : 0 ≤ e * (CH + μ) * (c / δ) * ε := by
      have hc0 : 0 ≤ c := by linarith
      positivity
    calc e * (CH + μ) * (c / δ) * ε * (e * e + 1 / (E1 * E1))
        ≤ e * (CH + μ) * (c / δ) * ε * 4 := mul_le_mul_of_nonneg_left hb hpos
      _ = ε * A := by rw [hA]; ring
      _ ≤ 1 := hεA
  have t3 : cv v * (κw μ v * (c / δ / Real.exp v * (5 * K * Real.exp v ^ 2))) ≤ 1 := by
    rw [hcv, hκv, hX, alg_t3 hv0 hE10 he0 hμ0 hδ, div_div, div_le_one (by positivity)]
    have h5 : 5 * c * K / (4 * δ) ≤ μ := by rw [hμ]; linarith
    have he1 : 1 ≤ e := Real.one_le_exp (by norm_num)
    nlinarith
  calc cv v * ∫ t in Ioc 2 (Real.exp (v + 1)), w δ v t * Achi t
      ≤ cv v * (2 * C * sc v + (CH + μ) * sc v * (c / δ / Real.exp v * (ε * (Real.exp (v + 1) + 1))) +
          κw μ v * (c / δ / Real.exp v * (5 * K * Real.exp v ^ 2))) := mul_le_mul_of_nonneg_left hP hcv0
    _ = cv v * (2 * C * sc v) +
          cv v * ((CH + μ) * sc v * (c / δ / Real.exp v * (ε * (Real.exp (v + 1) + 1)))) +
          cv v * (κw μ v * (c / δ / Real.exp v * (5 * K * Real.exp v ^ 2))) := by ring
    _ ≤ 2 * C * e + 2 := by linarith

open Classical in
/-- **Under GRH(χ₄), lead-set density `1` forces `Re Z_χ(v) ≥ −B` for all large `v`**, with `B` independent of
`δ ∈ (0, 1]`. -/
theorem eventually_re_Zchi_ge_of_density (hGRH : GRHchi4)
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (((Finset.range N).filter (· ∈ chebyshevModFourLeadSetᶜ)).card : ℝ) ≤ ε * N) :
    ∃ B : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ v in atTop, -B ≤ (Zchi δ v).re := by
  obtain ⟨C₀, hP⟩ := prime_side_chi_le_of_density hGRH hE
  obtain ⟨Cσ, hC, -, hσC⟩ := exists_σ_bound
  obtain ⟨c, hc1, hc⟩ := LeanClassics.VonKoch.exists_ramp_bound
  obtain ⟨Cd, hCd, hG⟩ := Gchi_bound
  refine ⟨C₀ + 1, fun δ hδ hδ1 => ?_⟩
  filter_upwards [eventually_ge_atTop 2, hP δ hδ hδ1,
    (tendsto_errors Cσ c Cd δ).eventually (ge_mem_nhds zero_lt_one)] with v hv2 hP' hUv
  have h := abs_re_Zchi_add_le hGRH hC hσC hc1 hc hδ hδ1 hv2
  have hΓ := cv_norm_Gvchi_le hC hσC hc1 hc hCd hG hδ hδ1 hv2
  linarith [neg_abs_le ((Zchi δ v).re + cv v * ∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊,
    c4 k * vonMangoldt k * φ δ v (Real.log k))]

/-- **Knapowski–Turán modulo 4 (Kaczorowski 1995, the half formal-conjectures states), under GRH for
`L(s, χ₄)`**, in formal-conjectures' wording (`knapowski_turan_natural_density_false`, ChebyshevBias.lean
`9097e2f9`): the set of `n` with `π(n; 4, 1) < π(n; 4, 3)` does not have natural density `1`. -/
theorem knapowski_turan_natural_density_false
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s = 0 → s.re = 1 / 2) :
    ¬ HasDensity chebyshevModFourLeadSet 1 := by
  intro hD
  obtain ⟨B, hB⟩ := eventually_re_Zchi_ge_of_density hGRH
    (fun ε hε => card_compl_le_of_hasDensity_one hD ε hε)
  exact false_of_eventually_s_re_Zchi_ge (Or.inl rfl) hGRH
    ⟨B, fun δ hδ hδ1 => (hB δ hδ hδ1).mono fun v hv => by rw [one_mul]; exact hv⟩

end LeanClassics.ChebyshevMod4
