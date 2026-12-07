/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NaturalStationaryDilation
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceHomogeneousHolder
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalForcedSignedDirichletWeightedBound
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryForcedBoundaryDistanceHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.FlatHalfspaceDistance
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ForcedEquationRestriction
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ForcedStationaryDilation

/-! The sharp spatial Hölder bound for signed forced stationary half-space solutions. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

/-- A positive dilation sends the unit half-ball to the half-ball of radius `R`. -/
theorem forced_halfspace_cap_preimage
    {d : ℕ} (ν : Space d) (R : ℝ) (hR : 0 < R) :
    let H := {x : Space d | 0 < inner ℝ x ν}
    let S := spatialAffine (0 : Space d) R hR (LinearIsometryEquiv.refl ℝ (Space d))
    S ⁻¹' (ball (0 : Space d) R ∩ H) = ball (0 : Space d) 1 ∩ H := by
  intro H S
  have hS (z : Space d) : S z = R • z := by
    change (0 : Space d) + R • z = R • z
    exact zero_add _
  have hPreH : S ⁻¹' H = H := by
    ext z
    change 0 < inner ℝ (S z) ν ↔ 0 < inner ℝ z ν
    rw [hS, real_inner_smul_left]
    exact mul_pos_iff_of_pos_left hR
  have hPreBall : S ⁻¹' ball (0 : Space d) R = ball (0 : Space d) 1 := by
    have h := spatialAffine_preimage_ball (0 : Space d) R hR
      (LinearIsometryEquiv.refl ℝ (Space d)) (0 : Space d) 1
    change S ⁻¹' ball (S (0 : Space d)) (R * 1) = ball (0 : Space d) 1 at h
    simpa only [hS, smul_zero, mul_one] using h
  rw [preimage_inter, hPreBall, hPreH]

private theorem forced_source_memLp_two_on_subset
    {d : ℕ} {U D : Set (Space d)} (hDU : D ⊆ U) (hDb : Bornology.IsBounded D)
    {f : Space d → ℝ} (hf : MemLp f ⊤ (volume.restrict U)) :
    MemLp f 2 (volume.restrict D) := by
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  exact (hf.mono_measure (Measure.restrict_mono_set volume hDU)).mono_exponent le_top

private theorem forced_dilated_source_bound
    {d : ℕ} (s R : ℝ) (hR : 0 < R) {U Dᵣ D : Set (Space d)}
    (hDᵣ : MeasurableSet Dᵣ) (hDᵣU : Dᵣ ⊆ U)
    (f : Space d → ℝ) (hf : MemLp f ⊤ (volume.restrict U)) :
    let S := spatialAffine (0 : Space d) R hR (LinearIsometryEquiv.refl ℝ (Space d))
    let fᵣ : Space d → ℝ := fun x => R ^ (2 * s) * f (S x)
    S ⁻¹' Dᵣ = D →
    MemLp fᵣ ⊤ (volume.restrict D) ∧
      (eLpNorm fᵣ ⊤ (volume.restrict D)).toReal ≤
        R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict U)).toReal := by
  intro S fᵣ hPre
  subst D
  have hMeasure := Measure.restrict_mono_set (volume : Measure (Space d)) hDᵣU
  obtain ⟨hfᵣ, hNormᵣ⟩ :=
    natural_stationary_dilation_source_memLp_top s R hR Dᵣ hDᵣ f (hf.mono_measure hMeasure)
  refine ⟨hfᵣ, ?_⟩
  change (eLpNorm fᵣ ⊤ (volume.restrict (S ⁻¹' Dᵣ))).toReal =
    R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict Dᵣ)).toReal at hNormᵣ
  rw [hNormᵣ]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hf.eLpNorm_lt_top.ne (eLpNorm_mono_measure f hMeasure))
    (Real.rpow_nonneg hR.le _)

private theorem forced_dilated_energyForm_eq_source
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (u : Space d → ℝ) (hu : Continuous u)
    (huLocal : ∀ r : ℝ, 0 < r →
      MemLocalEnergy s (ball (0 : Space d) r) (ball 0 r) u)
    (huTail : weightedTailNorm s u < ⊤) (R : ℝ) (hR : 0 < R)
    {Dᵣ D : Set (Space d)} (hDᵣb : Bornology.IsBounded Dᵣ) (hDᵣ : MeasurableSet Dᵣ)
    (f : Space d → ℝ) (hf : MemLp f 2 (volume.restrict Dᵣ))
    (hForm : ∀ p : HsZero d s Dᵣ,
      energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) =
        ∫ z in Dᵣ, f z * (Hs.toL2 s (p : Hs d s)) z) :
    let S := spatialAffine (0 : Space d) R hR (LinearIsometryEquiv.refl ℝ (Space d))
    let V : Space d → ℝ := fun x => u (S x)
    let Kᵣ : Space d → Space d → ℝ≥0∞ := fun x y =>
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (S x) (S y)
    let fᵣ : Space d → ℝ := fun x => R ^ (2 * s) * f (S x)
    S ⁻¹' Dᵣ = D →
    ∀ q : HsZero d s D,
      energyForm (fun _ : ℝ => Kᵣ) 0 V (Hs.toL2 s (q : Hs d s)) =
        ∫ z in D, fᵣ z * (Hs.toL2 s (q : Hs d s)) z := by
  intro S V Kᵣ fᵣ hPre
  subst D
  intro q
  exact (natural_stationary_dilation_forced_equation hd hs hlower hupper K₀ hK u hu
    huLocal huTail R hR Dᵣ hDᵣb hDᵣ f hf hForm q).2

private theorem forced_halfspace_gluing_inputs
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a, K₀ (x + a) (y + a) = K₀ x y)
    (ν : Space d) (R : ℝ) (hR : 0 < R) (hRle : R ≤ 1)
    (u f : Space d → ℝ) (hu : Continuous u)
    (huLocal : ∀ r : ℝ, 0 < r →
      MemLocalEnergy s (ball (0 : Space d) r) (ball 0 r) u)
    (huTail : weightedTailNorm s u < ⊤) :
    let H := {x : Space d | 0 < inner ℝ x ν}
    let U := H ∩ ball (0 : Space d) 1
    let D := ball (0 : Space d) 1 ∩ H
    let S := spatialAffine (0 : Space d) R hR (LinearIsometryEquiv.refl ℝ (Space d))
    let V : Space d → ℝ := fun x => u (S x)
    let Kᵣ : Space d → Space d → ℝ≥0∞ := fun x y =>
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (S x) (S y)
    let fᵣ : Space d → ℝ := fun x => R ^ (2 * s) * f (S x)
    MemLp f ⊤ (volume.restrict U) →
    (∀ p : HsZero d s U, energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) =
      ∫ z in U, f z * (Hs.toL2 s (p : Hs d s)) z) →
    IsEllipticKernel s lower upper (fun _ : ℝ => Kᵣ) ∧
      (∀ x y a, Kᵣ (x + a) (y + a) = Kᵣ x y) ∧
      Continuous V ∧ MemLp fᵣ ⊤ (volume.restrict D) ∧
      ((eLpNorm fᵣ ⊤ (volume.restrict D)).toReal ≤
        R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict U)).toReal) ∧
      (∀ a b : ℝ, a < b → IsWeakSolution s (fun _ : ℝ => Kᵣ) (Ioo a b) D
        (fun z => V z.2) (fun z => fᵣ z.2)) := by
  intro H U D S V Kᵣ fᵣ hf hForm
  have hH : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  let Dᵣ := ball (0 : Space d) R ∩ H
  have hD : IsOpen D := isOpen_ball.inter hH
  have hDᵣ : IsOpen Dᵣ := isOpen_ball.inter hH
  have hDᵣb : Bornology.IsBounded Dᵣ := isBounded_ball.subset inter_subset_left
  have hShr : ball (0 : Space d) R ⊆ ball 0 1 := ball_subset_ball hRle
  have hDᵣU : Dᵣ ⊆ U := fun _ hz => ⟨hz.2, hShr hz.1⟩
  have hPreD : S ⁻¹' Dᵣ = D := forced_halfspace_cap_preimage ν R hR
  have hFormᵣ := forced_energyForm_eq_source_on_subset
    (hH.measurableSet.inter measurableSet_ball) hDᵣ.measurableSet hDᵣU K₀ u f hForm
  have hf₂ := forced_source_memLp_two_on_subset hDᵣU hDᵣb hf
  obtain ⟨hfᵣ, hNormᵣ⟩ := forced_dilated_source_bound s R hR hDᵣ.measurableSet hDᵣU f hf hPreD
  have hPull := forced_dilated_energyForm_eq_source hd hs hlower hupper K₀ hK u hu
    huLocal huTail R hR hDᵣb hDᵣ.measurableSet f hf₂ hFormᵣ hPreD
  obtain ⟨hKᵣ,hV,hVLocal,hVTail,_⟩ :=
    natural_stationary_dilation_data hd hs hlower hupper K₀ hK u hu huLocal huTail R hR
  have hTransᵣ := natural_stationary_dilation_kernel_translation_invariant s K₀ htrans R hR
  have hWeak := natural_stationary_isWeakSolution_of_energyForm_eq_source
    hd hs hs₁ hlower hupper Kᵣ hKᵣ V hV hVLocal hVTail D hD
    (isBounded_ball.subset inter_subset_left) fᵣ hfᵣ hPull
  exact ⟨hKᵣ,hTransᵣ,hV,hfᵣ,hNormᵣ,hWeak⟩

private theorem flat_halfspace_dilated_depth_bound
    {d : ℕ} {s R P L : ℝ} (hR : 0 < R) (hRle : R ≤ 1)
    (hP : 0 ≤ P) (hL : 0 ≤ L) (ν : Space d) (hν : ‖ν‖ = 1)
    (u : Space d → ℝ) :
    let H := {x : Space d | 0 < inner ℝ x ν}
    (∀ x ∈ ball (0 : Space d) 1 \ H, u x = 0) →
    (∀ x ∈ ball (0 : Space d) R, x ∈ H → |u x| ≤ P * L * (inner ℝ x ν) ^ s) →
    ∀ z ∈ ball (0 : Space d) (3 / 4),
      |u (R • z)| ≤ (P * R ^ s * L) * boundaryDistance H z ^ s := by
  intro H huZero hPower z hz
  have hn : ‖z‖ < 3 / 4 := by simpa only [mem_ball, dist_zero_right] using hz
  have hzR : R • z ∈ ball (0 : Space d) R := by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact (mul_lt_mul_of_pos_left (hn.trans (by norm_num)) hR).trans_eq (mul_one R)
  by_cases hPos : 0 < inner ℝ z ν
  · have hzH : R • z ∈ H := by
      change 0 < inner ℝ (R • z) ν
      rw [real_inner_smul_left]
      exact mul_pos hR hPos
    have h := hPower (R • z) hzR hzH
    rw [real_inner_smul_left, Real.mul_rpow hR.le hPos.le] at h
    rw [boundaryDistance_open_halfspace ν hν, max_eq_left hPos.le]
    exact h.trans_eq (by ring)
  · have hzH : R • z ∉ H := by
      change ¬ 0 < inner ℝ (R • z) ν
      rw [real_inner_smul_left, mul_pos_iff_of_pos_left hR]
      exact hPos
    rw [huZero _ ⟨(ball_subset_ball hRle) hzR, hzH⟩, abs_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (boundaryDistance_nonneg _ _) _)

/-- The forced boundary power and the interior estimate give the order-(s)
Hölder seminorm on the fixed small ball. The weak equation is the actual
supported-test equation in the unit half-ball. -/
theorem flat_halfspace_forced_holder_exists {d : ℕ} (hd : 0 < d)
    {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      let H := {x : Space d | 0 < inner ℝ x ν}
      let U := H ∩ ball (0 : Space d) 1
      ∀ (u : Space d → ℝ), Continuous u →
        (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) u) →
        weightedTailNorm s u < ⊤ →
        (∀ x ∈ ball (0 : Space d) 1 \ H, u x = 0) →
      ∀ (f : Space d → ℝ), MemLp f ⊤ (volume.restrict U) →
        (∀ p : HsZero d s U, energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) =
          ∫ z in U, f z * (Hs.toL2 s (p : Hs d s)) z) →
      ∀ x ∈ ball (0 : Space d) (3 / 40), ∀ y ∈ ball (0 : Space d) (3 / 40),
        |u x - u y| ≤ C * ((weightedTailNorm s u).toReal +
          (eLpNorm f ⊤ (volume.restrict U)).toReal) * ‖x - y‖ ^ s := by
  obtain ⟨P,hP,hPower⟩ := natural_stationary_forced_flat_halfspace_boundary_power_exists
    hd hs hs₁ hlower hupper
  obtain ⟨G,hG,hGlue⟩ := stationary_forced_boundary_holder_of_distance_power_exists
    hd hs hs₁ hlower hupper s hs (lt_min (by linarith) hs₁)
  let R : ℝ := 1 / 8
  have hR : 0 < R := by norm_num [R]
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let S := spatialAffine (0 : Space d) R hR O
  have hS (z : Space d) : S z = R • z := by
    change (0 : Space d) + R • z = R • z
    exact zero_add _
  let W := (R ^ d)⁻¹ * (1 + R) ^ ((d : ℝ) + 2 * s)
  let C := G * (P * R ^ s + W + R ^ (2 * s)) * (R⁻¹) ^ s
  have hW : 0 < W := by dsimp only [W]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro K₀ hK htrans ν hν H U u hu huLocal huTail huZero f hf hForm x hx y hy
  have hH : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hH₀ : (0 : Space d) ∈ Hᶜ := by simp [H]
  let D := ball (0 : Space d) 1 ∩ H
  let V (z : Space d) := u (S z)
  let Kᵣ (z w : Space d) := ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (S z) (S w)
  let fᵣ (z : Space d) := R ^ (2 * s) * f (S z)
  have hRle : R ≤ 1 := by norm_num [R]
  obtain ⟨hKᵣ,hTransᵣ,hV,hfᵣ,hNormᵣ,hWeak⟩ := forced_halfspace_gluing_inputs
    hd hs hs₁ hlower hupper K₀ hK htrans ν R hR hRle u f hu huLocal huTail hf hForm
  let L := (weightedTailNorm s u).toReal + (eLpNorm f ⊤ (volume.restrict U)).toReal
  have hL : 0 ≤ L := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hDepth (z : Space d) (hz : z ∈ ball (0 : Space d) (3 / 4)) :
      |V z| ≤ (P * R ^ s * L) * boundaryDistance H z ^ s := by
    change |u (S z)| ≤ _
    rw [hS]
    exact flat_halfspace_dilated_depth_bound hR hRle hP.le hL ν hν u huZero
      (hPower K₀ hK htrans ν hν u hu huLocal huTail huZero f hf hForm) z hz
  have hTailBound : (weightedTailNorm s V).toReal ≤ W * L := by
    have h := weightedTailNorm_spatialAffine_le hd s hs u hu.measurable 0 R hR O
    simp only [norm_zero, add_zero] at h
    have hFin : ENNReal.ofReal ((R ^ d)⁻¹) * ENNReal.ofReal ((1 + R) ^ ((d : ℝ) + 2 * s)) *
        weightedTailNorm s u ≠ ⊤ :=
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        huTail).ne
    have hReal := ENNReal.toReal_mono hFin h
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hReal
    exact hReal.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right ENNReal.toReal_nonneg) hW.le)
  have hForcingBound : (eLpNorm fᵣ ⊤ (volume.restrict D)).toReal ≤ R ^ (2 * s) * L :=
    hNormᵣ.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ENNReal.toReal_nonneg)
      (Real.rpow_nonneg hR.le _))
  have hLift (z : Space d) (hz : z ∈ ball (0 : Space d) (3 / 40)) :
      R⁻¹ • z ∈ ball (0 : Space d) (3 / 5) := by
    have hzn : ‖z‖ < 3 / 40 := by simpa only [mem_ball, dist_zero_right] using hz
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    dsimp only [R]
    norm_num at ⊢
    linarith
  have hPair := hGlue Kᵣ hKᵣ hTransᵣ H hH hH₀ V fᵣ hV hfᵣ hWeak
    (P * R ^ s * L) (by positivity) hDepth (R⁻¹ • x) (hLift x hx) (R⁻¹ • y) (hLift y hy)
  have hVal (z : Space d) : V (R⁻¹ • z) = u z := by
    change u (S (R⁻¹ • z)) = u z
    rw [hS, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hNorm : ‖R⁻¹ • x - R⁻¹ • y‖ ^ s = (R⁻¹) ^ s * ‖x - y‖ ^ s := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      Real.mul_rpow (inv_nonneg.mpr hR.le) (norm_nonneg _)]
  rw [hVal, hVal, hNorm] at hPair
  calc
    _ ≤ G * (P * R ^ s * L + (weightedTailNorm s V).toReal +
        (eLpNorm fᵣ ⊤ (volume.restrict D)).toReal) * ((R⁻¹) ^ s * ‖x - y‖ ^ s) := hPair
    _ ≤ G * (P * R ^ s * L + W * L + R ^ (2 * s) * L) * ((R⁻¹) ^ s * ‖x - y‖ ^ s) := by gcongr
    _ = _ := by change _ = C * L * ‖x - y‖ ^ s; dsimp only [C]; ring


end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
