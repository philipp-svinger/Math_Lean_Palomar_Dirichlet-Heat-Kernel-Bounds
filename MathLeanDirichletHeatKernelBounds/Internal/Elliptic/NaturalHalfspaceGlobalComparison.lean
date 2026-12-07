/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalWeakBoundaryComparison
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NaturalStationaryDilation
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedTailNormalization
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.NaturalLocalEnergyLinearity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual global halfspace comparison from rescaled normalized homogeneous
weak boundary comparison. No proportionality or viscosity assertion is made. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal InnerProductSpace

private theorem halfspaceComparison_cross_multiply
    (a b alpha beta m n c : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hbeta : 0 ≤ beta)
    (h1 : a / m ≤ c * (b / n)) (h2 : beta / n ≤ c * (alpha / m)) :
    a * beta ≤ c * c * alpha * b := by
  have h1d : a / m ≤ (c * b) / n := by simpa only [mul_div_assoc] using h1
  have h2d : beta / n ≤ (c * alpha) / m := by simpa only [mul_div_assoc] using h2
  have h1c := (div_le_div_iff₀ hm hn).mp h1d
  have h2c := (div_le_div_iff₀ hn hm).mp h2d
  apply (mul_le_mul_iff_of_pos_right hn).mp
  calc
    (a * beta) * n = (a * n) * beta := by ring
    _ ≤ ((c * b) * m) * beta := mul_le_mul_of_nonneg_right h1c hbeta
    _ = (beta * m) * (c * b) := by ring
    _ ≤ ((c * alpha) * n) * (c * b) :=
      mul_le_mul_of_nonneg_right h2c (mul_nonneg hc hb)
    _ = (c * c * alpha * b) * n := by ring

private theorem halfspaceComparison_divide_identity (a N : ℝ) :
    (1 / N) * a = a / N := by
  rw [one_div, div_eq_mul_inv, mul_comm]

private theorem halfspaceComparison_zero_linear_value (c a : ℝ) (ha : a = 0) :
    c * a + 0 * a = 0 := by
  simp only [ha, mul_zero, add_zero]

private theorem halfspaceComparison_scalar_carrier
    {d : ℕ} {s : ℝ} (f : Space d → ℝ) (hc : Continuous f)
    (hl : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) f)
    (ht : weightedTailNorm s f < ⊤) (c : ℝ) :
    Continuous (fun x => c * f x) ∧
      (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L)
        (fun x => c * f x)) ∧
      weightedTailNorm s (fun x => c * f x) < ⊤ := by
  have hcont : Continuous (fun x => c * f x) := continuous_const.mul hc
  refine ⟨hcont, ?_, ?_⟩
  · intro L hL
    have hf := hl L hL
    refine ⟨hcont.measurable.aemeasurable.restrict, hf.2.1.const_smul c, ?_⟩
    rw [fractionalEnergy_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2.2
  · rw [weightedTailNorm_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht

private theorem halfspaceComparison_divide_carrier
    {d : ℕ} {s : ℝ} (f : Space d → ℝ) (hc : Continuous f)
    (hl : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) f)
    (ht : weightedTailNorm s f < ⊤) (N : ℝ) :
    Continuous (fun x => f x / N) ∧
      (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L)
        (fun x => f x / N)) ∧
      weightedTailNorm s (fun x => f x / N) < ⊤ := by
  let g : Space d → ℝ := fun x => f x / N
  change Continuous g ∧
    (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) g) ∧
    weightedTailNorm s g < ⊤
  have hfun : (fun x => (1 / N) * f x) = g := by
    funext x
    exact halfspaceComparison_divide_identity (f x) N
  clear_value g
  obtain ⟨hcS, hlS, htS⟩ := halfspaceComparison_scalar_carrier f hc hl ht (1 / N)
  have hcN : Continuous g :=
    Eq.mp (congrArg (fun w : Space d → ℝ => Continuous w) hfun) hcS
  have hlN : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) g := by
    intro L hL
    exact Eq.mp (congrArg (fun w : Space d → ℝ =>
      MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) w) hfun) (hlS L hL)
  have htN : weightedTailNorm s g < ⊤ :=
    Eq.mp (congrArg (fun w : Space d → ℝ => weightedTailNorm s w < ⊤) hfun) htS
  exact ⟨hcN, hlN, htN⟩

private theorem halfspaceComparison_divide_equation
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs0 : 0 < s)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (f : Space d → ℝ) (hc : Continuous f)
    (hl : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) f)
    (ht : weightedTailNorm s f < ⊤)
    (D : Set (Space d)) (hbD : Bornology.IsBounded D) (hmD : MeasurableSet D)
    (he : ∀ p : HsZero d s D, energyForm K 0 f (Hs.toL2 s (p : Hs d s)) = 0)
    (N : ℝ) :
    ∀ p : HsZero d s D,
      energyForm K 0 (fun x => f x / N) (Hs.toL2 s (p : Hs d s)) = 0 := by
  let g : Space d → ℝ := fun x => f x / N
  have hfun : (fun x => (1 / N) * f x + 0 * f x) = g := by
    funext x
    simpa only [zero_mul, add_zero] using halfspaceComparison_divide_identity (f x) N
  change ∀ p : HsZero d s D, energyForm K 0 g (Hs.toL2 s (p : Hs d s)) = 0
  clear_value g
  intro p
  let E : (Space d → ℝ) → ℝ := fun w => energyForm K 0 w (Hs.toL2 s (p : Hs d s))
  change E g = 0
  have hlinear : E (fun x => (1 / N) * f x + 0 * f x) = (1 / N) * E f + 0 * E f :=
    natural_energyForm_linear_combination hd hs0 hK hlower hupper 0 f f
      hc hc hl hl ht ht D hbD hmD p (1 / N) 0
  have hzero : E f = 0 := he p
  have hvalue : E (fun x => (1 / N) * f x + 0 * f x) = E g := congrArg E hfun
  clear_value E
  exact hvalue.symm.trans (hlinear.trans (halfspaceComparison_zero_linear_value (1 / N) (E f)
    hzero))

private theorem halfspaceComparison_divide_carrier_equation
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs0 : 0 < s)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (f : Space d → ℝ) (hc : Continuous f)
    (hl : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) f)
    (ht : weightedTailNorm s f < ⊤)
    (D : Set (Space d)) (hbD : Bornology.IsBounded D) (hmD : MeasurableSet D)
    (he : ∀ p : HsZero d s D, energyForm K 0 f (Hs.toL2 s (p : Hs d s)) = 0)
    (N : ℝ) :
    Continuous (fun x => f x / N) ∧
      (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L)
        (fun x => f x / N)) ∧
      weightedTailNorm s (fun x => f x / N) < ⊤ ∧
      ∀ p : HsZero d s D,
        energyForm K 0 (fun x => f x / N) (Hs.toL2 s (p : Hs d s)) = 0 := by
  obtain ⟨hcN, hlN, htN⟩ := halfspaceComparison_divide_carrier f hc hl ht N
  have hEq := halfspaceComparison_divide_equation hd hs0 hK hlower hupper
    f hc hl ht D hbD hmD he N
  exact ⟨hcN, hlN, htN, hEq⟩

/-- Global point-normalized comparison of nonnegative natural-carrier weak
solutions in a halfspace. No positivity of u at the reference point is
assumed, and no lower growth bound for either profile is required. -/
theorem natural_halfspace_global_point_normalized_comparison_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (nu : Space d), ‖nu‖ = 1 →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
      (∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y) →
      ∀ (u v : Space d → ℝ), Continuous u → Continuous v →
      (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) →
      (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u) →
      (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) v) →
      weightedTailNorm s u < ⊤ → weightedTailNorm s v < ⊤ →
      (∀ x, ⟪x, nu⟫_ℝ ≤ 0 → u x = 0) →
      (∀ x, ⟪x, nu⟫_ℝ ≤ 0 → v x = 0) →
      (∀ L : ℝ, 0 < L → ∀ p : HsZero d s ({x | 0 < ⟪x, nu⟫_ℝ} ∩ ball 0 L),
        energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      (∀ L : ℝ, 0 < L → ∀ p : HsZero d s ({x | 0 < ⟪x, nu⟫_ℝ} ∩ ball 0 L),
        energyForm (fun _ : ℝ => K0) 0 v (Hs.toL2 s (p : Hs d s)) = 0) →
      0 < v nu → ∀ x : Space d, u x * v nu ≤ A * u nu * v x := by
  classical
  obtain ⟨C, hC, hBHP⟩ := natural_stationary_weighted_normalized_boundary_comparison_exists
    hd hs0 hs1 hlower hupper (1 / 16) (by norm_num) (by norm_num)
  let A : ℝ := max 1 (C * C)
  refine ⟨A, le_max_left _ _, ?_⟩
  intro nu hnu K0 hK htrans u v huc hvc hun hvn hul hvl hut hvt huz hvz hue hve hvpos
  by_cases hu0 : u = (0 : Space d → ℝ)
  · intro x
    simp only [hu0, Pi.zero_apply, zero_mul, mul_zero, le_refl]
  obtain ⟨y, hy⟩ : ∃ y : Space d, 0 < u y := by
    by_contra hpos
    apply hu0
    funext y
    exact le_antisymm (le_of_not_gt (fun hy => hpos ⟨y, hy⟩)) (hun y)
  let H : Set (Space d) := {x | 0 < ⟪x, nu⟫_ℝ}
  have hHopen : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  let center : Space d := (1 / 4 : ℝ) • nu
  have hcenternorm : ‖center‖ = (1 / 4 : ℝ) := by
    simp only [center, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      hnu, mul_one]
  have hcenterInner : ⟪center, nu⟫_ℝ = (1 / 4 : ℝ) := by
    simp only [center, real_inner_smul_left, real_inner_self_eq_norm_sq, hnu, one_pow, mul_one]
  have hInterior : ball center (2 * (1 / 16 : ℝ)) ⊆ H ∩ ball (0 : Space d) (1 / 2) := by
    intro z hz
    have hdist : dist z center < (1 / 8 : ℝ) := by
      simpa only [show (2 : ℝ) * (1 / 16) = 1 / 8 by norm_num] using mem_ball.mp hz
    have habs := abs_real_inner_le_norm (z - center) nu
    rw [hnu, mul_one, inner_sub_left, hcenterInner] at habs
    have hlow := neg_le_of_abs_le habs
    have hdistNorm : ‖z - center‖ < (1 / 8 : ℝ) := by simpa only [dist_eq_norm] using hdist
    have ht := dist_triangle z center (0 : Space d)
    simp only [dist_zero_right, hcenternorm] at ht
    refine ⟨?_, mem_ball.mpr ?_⟩
    · change 0 < ⟪z, nu⟫_ℝ
      linarith only [hlow, hdistNorm]
    · rw [dist_zero_right]
      linarith only [ht, hdist]
  intro x
  let R : ℝ := 4 * (‖x‖ + 2)
  have hR : 0 < R := by dsimp only [R]; linarith only [norm_nonneg x]
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let S := spatialAffine (0 : Space d) R hR O
  let KR : Space d → Space d → ℝ≥0∞ := fun a b =>
    ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K0 (S a) (S b)
  let U : Space d → ℝ := fun a => u (S a)
  let V : Space d → ℝ := fun a => v (S a)
  have hUapply (a : Space d) : U a = u (S a) := rfl
  have hVapply (a : Space d) : V a = v (S a) := rfl
  obtain ⟨hKR, hUc, hUl, hUt, hUtransport⟩ :=
    natural_stationary_dilation_data hd hs0 hlower hupper K0 hK u huc hul hut R hR
  obtain ⟨_hKRv, hVc, hVl, hVt, hVtransport⟩ :=
    natural_stationary_dilation_data hd hs0 hlower hupper K0 hK v hvc hvl hvt R hR
  change IsEllipticKernel s lower upper (fun _ : ℝ => KR) at hKR
  change Continuous U at hUc
  change Continuous V at hVc
  change (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) U) at hUl
  change (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) V) at hVl
  change weightedTailNorm s U < ⊤ at hUt
  change weightedTailNorm s V < ⊤ at hVt
  have hKRtrans : ∀ a b h : Space d, KR (a + h) (b + h) = KR a b :=
    natural_stationary_dilation_kernel_translation_invariant s K0 htrans R hR
  have hSapply (a : Space d) : S a = R • a := by
    change (0 : Space d) + R • a = R • a
    exact zero_add _
  have hpreH : S ⁻¹' H = H := by
    ext a
    change (0 < ⟪S a, nu⟫_ℝ) ↔ (0 < ⟪a, nu⟫_ℝ)
    rw [hSapply, real_inner_smul_left]
    exact mul_pos_iff_of_pos_left hR
  have hSzero : S (0 : Space d) = 0 := by rw [hSapply, smul_zero]
  have hpreBall : S ⁻¹' ball (0 : Space d) R = ball (0 : Space d) 1 := by
    have hh := spatialAffine_preimage_ball (0 : Space d) R hR O (0 : Space d) 1
    change S ⁻¹' ball (S (0 : Space d)) (R * 1) = ball (0 : Space d) 1 at hh
    simpa only [hSzero, mul_one] using hh
  have hpreD : S ⁻¹' (H ∩ ball (0 : Space d) R) = H ∩ ball (0 : Space d) 1 := by
    rw [preimage_inter, hpreH, hpreBall]
  have hDb : Bornology.IsBounded (H ∩ ball (0 : Space d) R) :=
    isBounded_ball.subset inter_subset_right
  have hDm : MeasurableSet (H ∩ ball (0 : Space d) R) :=
    hHopen.measurableSet.inter measurableSet_ball
  have hUeq : ∀ p : HsZero d s (H ∩ ball (0 : Space d) 1),
      energyForm (fun _ : ℝ => KR) 0 U (Hs.toL2 s (p : Hs d s)) = 0 := by
    have hh := hUtransport (H ∩ ball (0 : Space d) R) hDb hDm (hue R hR)
    change ∀ p : HsZero d s (S ⁻¹' (H ∩ ball (0 : Space d) R)),
      energyForm (fun _ : ℝ => KR) 0 U (Hs.toL2 s (p : Hs d s)) = 0 at hh
    rw [hpreD] at hh
    exact hh
  have hVeq : ∀ p : HsZero d s (H ∩ ball (0 : Space d) 1),
      energyForm (fun _ : ℝ => KR) 0 V (Hs.toL2 s (p : Hs d s)) = 0 := by
    have hh := hVtransport (H ∩ ball (0 : Space d) R) hDb hDm (hve R hR)
    change ∀ p : HsZero d s (S ⁻¹' (H ∩ ball (0 : Space d) R)),
      energyForm (fun _ : ℝ => KR) 0 V (Hs.toL2 s (p : Hs d s)) = 0 at hh
    rw [hpreD] at hh
    exact hh
  clear_value U V KR
  have hUnonneg (a : Space d) : 0 ≤ U a := by rw [hUapply]; exact hun _
  have hVnonneg (a : Space d) : 0 ≤ V a := by rw [hVapply]; exact hvn _
  have hUzero (a : Space d) (ha : ⟪a, nu⟫_ℝ ≤ 0) : U a = 0 := by
    rw [hUapply]
    apply huz
    rw [hSapply, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hR.le ha
  have hVzero (a : Space d) (ha : ⟪a, nu⟫_ℝ ≤ 0) : V a = 0 := by
    rw [hVapply]
    apply hvz
    rw [hSapply, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hR.le ha
  have hUpos : 0 < U (S.symm y) := by rw [hUapply, S.apply_symm_apply]; exact hy
  have hVpos : 0 < V (S.symm nu) := by rw [hVapply, S.apply_symm_apply]; exact hvpos
  let Nu : ℝ := (weightedTailNorm s U).toReal
  let Nv : ℝ := (weightedTailNorm s V).toReal
  have hNu : 0 < Nu := weightedTailNorm_toReal_pos_of_continuous_pos s U hUc hUt (S.symm y) hUpos
  have hNv : 0 < Nv := weightedTailNorm_toReal_pos_of_continuous_pos s V hVc hVt (S.symm nu) hVpos
  obtain ⟨_hUNfinite, hUNnorm⟩ := weightedTailNorm_normalize_toReal_eq_one s U
    hUc.measurable.aemeasurable hUt hNu
  obtain ⟨_hVNfinite, hVNnorm⟩ := weightedTailNorm_normalize_toReal_eq_one s V
    hVc.measurable.aemeasurable hVt hNv
  have hunitDb : Bornology.IsBounded (H ∩ ball (0 : Space d) 1) :=
    isBounded_ball.subset inter_subset_right
  have hunitDm : MeasurableSet (H ∩ ball (0 : Space d) 1) :=
    hHopen.measurableSet.inter measurableSet_ball
  let UN : Space d → ℝ := fun a => U a / Nu
  let VN : Space d → ℝ := fun a => V a / Nv
  have hUNapply (a : Space d) : UN a = U a / Nu := rfl
  have hVNapply (a : Space d) : VN a = V a / Nv := rfl
  obtain ⟨hUNc, hUNl, hUNt, hUNeq⟩ := halfspaceComparison_divide_carrier_equation
    hd hs0 hKR hlower hupper U hUc hUl hUt (H ∩ ball 0 1) hunitDb hunitDm hUeq Nu
  obtain ⟨hVNc, hVNl, hVNt, hVNeq⟩ := halfspaceComparison_divide_carrier_equation
    hd hs0 hKR hlower hupper V hVc hVl hVt (H ∩ ball 0 1) hunitDb hunitDm hVeq Nv
  change Continuous UN at hUNc
  change Continuous VN at hVNc
  change (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) UN) at hUNl
  change (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) VN) at hVNl
  change weightedTailNorm s UN < ⊤ at hUNt
  change weightedTailNorm s VN < ⊤ at hVNt
  change (∀ p : HsZero d s (H ∩ ball (0 : Space d) 1),
    energyForm (fun _ : ℝ => KR) 0 UN (Hs.toL2 s (p : Hs d s)) = 0) at hUNeq
  change (∀ p : HsZero d s (H ∩ ball (0 : Space d) 1),
    energyForm (fun _ : ℝ => KR) 0 VN (Hs.toL2 s (p : Hs d s)) = 0) at hVNeq
  change (weightedTailNorm s UN).toReal = 1 at hUNnorm
  change (weightedTailNorm s VN).toReal = 1 at hVNnorm
  clear_value Nu Nv
  clear_value UN VN
  have hUNnonneg (a : Space d) : 0 ≤ UN a := by rw [hUNapply]; exact div_nonneg (hUnonneg a) hNu.le
  have hVNnonneg (a : Space d) : 0 ≤ VN a := by rw [hVNapply]; exact div_nonneg (hVnonneg a) hNv.le
  have hUNzero : UN =ᵐ[volume.restrict (ball (0 : Space d) 1 \ H)] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff hHopen.measurableSet)] with a ha
    change UN a = 0
    rw [hUNapply, hUzero a (le_of_not_gt ha.2), zero_div]
  have hVNzero : VN =ᵐ[volume.restrict (ball (0 : Space d) 1 \ H)] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff hHopen.measurableSet)] with a ha
    change VN a = 0
    rw [hVNapply, hVzero a (le_of_not_gt ha.2), zero_div]
  have hcenterBound : ‖center‖ ≤ (1 / 2 : ℝ) := by rw [hcenternorm]; norm_num
  have hUV := hBHP H hHopen center hcenterBound hInterior KR hKR hKRtrans UN VN
    hUNc hVNc hUNnonneg hVNnonneg hUNl hVNl hUNt hVNt hUNeq hVNeq hUNzero hVNzero hUNnorm hVNnorm
  have hVU := hBHP H hHopen center hcenterBound hInterior KR hKR hKRtrans VN UN
    hVNc hUNc hVNnonneg hUNnonneg hVNl hUNl hVNt hUNt hVNeq hUNeq hVNzero hUNzero hVNnorm hUNnorm
  have hSinverse (a : Space d) : S.symm a = R⁻¹ • a := by
    apply S.injective
    rw [S.apply_symm_apply, hSapply, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hsmall (a : Space d) (ha : ‖a‖ < R / 2) : S.symm a ∈ ball (0 : Space d) (1 / 2) := by
    rw [mem_ball, dist_zero_right, hSinverse, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    have hh : ‖a‖ / R < (1 / 2 : ℝ) := (div_lt_iff₀ hR).mpr (by linarith only [ha])
    simpa only [div_eq_mul_inv, mul_comm] using hh
  have hxsmall : S.symm x ∈ ball (0 : Space d) (1 / 2) := hsmall x
    (by dsimp only [R]; linarith only [norm_nonneg x])
  have hnusmall : S.symm nu ∈ ball (0 : Space d) (1 / 2) := hsmall nu
    (by rw [hnu]; dsimp only [R]; linarith only [norm_nonneg x])
  have hxcomp := hUV (S.symm x) hxsmall
  have hnucomp := hVU (S.symm nu) hnusmall
  simp only [hUNapply, hVNapply, hUapply, hVapply, S.apply_symm_apply] at hxcomp hnucomp
  have hcross := halfspaceComparison_cross_multiply (u x) (v x) (u nu) (v nu) Nu Nv C
    hNu hNv hC.le (hvn x) hvpos.le hxcomp hnucomp
  have hcoeff : (C * C) * u nu * v x ≤ A * u nu * v x :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 (C * C)) (hun nu)) (hvn x)
  exact hcross.trans hcoeff

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
