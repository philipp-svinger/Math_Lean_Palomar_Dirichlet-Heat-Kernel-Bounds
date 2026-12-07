/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfTerminalUnitPositivity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.OrdinaryTailAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.InteriorContinuousTrace
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData

/-! The terminal positivity estimate in the original coordinates. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational.Applications Interior
open scoped ENNReal

private theorem terminal_affine_mixed_source_finite {d : ℕ} {s t₀ : ℝ}
    (q r : ℝ≥0∞) (I : Set ℝ) (D : Set (Space d)) (hI : MeasurableSet I)
    (hD : MeasurableSet D) (f : SpaceTime d → ℝ)
    (hfm : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)))
    (hF : mixedLpNorm q r I D f < ∞)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    let I₁ := timeAffine t₀ R s hR ⁻¹' I
    let D₁ := spatialAffine x₀ R hR O ⁻¹' D
    let P := spacetimeAffine t₀ x₀ R s hR O
    mixedLpNorm q r I₁ D₁ (fun z => R ^ (2 * s) * f (P z)) < ∞ := by
  intro I₁ D₁ P
  let g := hfm.mk f
  have hg : Measurable g := hfm.measurable_mk
  have he : f =ᵐ[volume.restrict (I ×ˢ D)] g := hfm.ae_eq_mk
  have hfg : (fun z => R ^ (2 * s) * f (P z)) =ᵐ[volume.restrict (I₁ ×ˢ D₁)]
      fun z => R ^ (2 * s) * g (P z) := by
    filter_upwards [spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ D) he] with z hz
    exact congrArg (R ^ (2 * s) * ·) hz
  have hNorm := mixedLpNorm_rescaled_forcing_rpow q r I D hI hD g hg t₀ x₀ R s 1 hR one_pos O
  rw [mixedLpNorm_congr_ae q r I₁ D₁ hfg]
  simp only [div_one] at hNorm
  change mixedLpNorm q r I₁ D₁ (fun z => R ^ (2 * s) * g (P z)) = _ at hNorm
  rw [hNorm, ← mixedLpNorm_congr_ae q r I D he]
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)) hF

/-- A known lower bound at a fixed relative time on the physical closed
ball gives a structural multiple of that bound through the terminal time. -/
theorem nonnegative_solution_lower_to_physical_terminal_time_exists
    {d : ℕ} {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧
    ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
    ∀ (t₀ : ℝ) (x₀ : Space d) {R : ℝ}, 0 < R →
    ∀ (u f U : SpaceTime d → ℝ),
    let I := backwardInterval s t₀ R
    let D := ball x₀ (4 * R)
    IsWeakSolution s K I D u f →
    mixedLpNorm q r I D f < ∞ →
    (∀ᵐ z ∂volume.restrict (I ×ˢ D), 0 ≤ f z) →
    (∀ᵐ z ∂volume.restrict (I ×ˢ univ), 0 ≤ u z) →
    tailTimeNorm p I s R x₀ u < ∞ →
    tailTimeNorm p I s (2 * R) x₀ u < ∞ →
    IsContinuousRepresentativeOn (I ×ˢ D) u U →
    ∀ m : ℝ, 0 < m →
      (∀ x ∈ closedBall x₀ R, m ≤ U (t₀ - δ * R ^ (2 * s), x)) →
      ∀ z ∈ Ioo (t₀ - δ * R ^ (2 * s) / 2) t₀ ×ˢ ball x₀ (R / 2), C * m ≤ U z := by
  have hd : 0 < d := by exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  have hGap' : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s := by
    linarith only [hGap, hs]
  obtain ⟨δ₀, β, C, hδ₀, hδ₁, _, hC, hPositive⟩ :=
    nonnegative_solution_lower_to_unit_terminal_time_exists hd hs hs₁ hlower hupper
  let δ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hδle : δ ≤ δ₀ := (half_lt_self hδ₀).le
  have hδsmall : δ < 1 := hδle.trans_lt hδ₁
  refine ⟨δ, C * δ ^ β, hδ, hδsmall, mul_pos hC (Real.rpow_pos_of_pos hδ _), ?_⟩
  intro K hK t₀ x₀ R hR u f U I D hu hF hf₀ hu₀ hT hT₂ hU m hm hPos
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let A := timeAffine t₀ R s hR
  let X := spatialAffine x₀ R hR O
  let P := spacetimeAffine t₀ x₀ R s hR O
  let J := Ioo (-1 : ℝ) 0
  let B₄ := ball (0 : Space d) 4
  let B₂ := ball (0 : Space d) 2
  let K₁ := rescaleKernel K s t₀ x₀ R hR O
  let u₁ : SpaceTime d → ℝ := fun z => u (P z)
  let f₁ : SpaceTime d → ℝ := fun z => R ^ (2 * s) * f (P z)
  let U₁ : SpaceTime d → ℝ := fun z => U (P z)
  let k := R ^ (2 * s)
  have hk : 0 < k := Real.rpow_pos_of_pos hR _
  have hA : A ⁻¹' I = J := timeAffine_preimage_backwardInterval t₀ R s hR
  have hX₀ : X 0 = x₀ := by simp only [X, spatialAffine_apply, map_zero, smul_zero, add_zero]
  have hBall (m : ℝ) : X ⁻¹' ball x₀ (R * m) = ball (0 : Space d) m := by
    have h := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) m
    change X ⁻¹' ball (X 0) (R * m) = _ at h
    rwa [hX₀] at h
  have hX : X ⁻¹' D = B₄ := by
    change X ⁻¹' ball x₀ (4 * R) = _
    rw [mul_comm (4 : ℝ), hBall]
  have hProd : P ⁻¹' (I ×ˢ D) = J ×ˢ B₄ := by
    change (A ⁻¹' I) ×ˢ (X ⁻¹' D) = _
    rw [hA, hX]
  have hAll : P ⁻¹' (I ×ˢ (univ : Set (Space d))) = J ×ˢ univ := by
    change (A ⁻¹' I) ×ˢ (X ⁻¹' univ) = _
    rw [hA, preimage_univ]
  have hK₁ : IsEllipticKernel s lower upper K₁ := IsEllipticKernel.rescale hK t₀ x₀ R hR O
  have hu₁ : IsWeakSolution s K₁ J B₄ u₁ f₁ := by
    have h := IsWeakSolution.rescale hd s hs K I D u f hu t₀ x₀ R 1 hR one_pos O
    change IsWeakSolution s K₁ (A ⁻¹' I) (X ⁻¹' D)
      (fun z => (1 : ℝ)⁻¹ * u (P z)) (fun z => (R ^ (2 * s) / 1) * f (P z)) at h
    simpa only [hA, hX, inv_one, one_mul, div_one] using h
  have hF₁ : mixedLpNorm q r J B₄ f₁ < ∞ := by
    have h := terminal_affine_mixed_source_finite (t₀ := t₀) (s := s) q r I D
      measurableSet_Ioo measurableSet_ball f hu.2.2.2.2.1 hF x₀ hR O
    change mixedLpNorm q r (A ⁻¹' I) (X ⁻¹' D) f₁ < ∞ at h
    rwa [hA, hX] at h
  have hF₁₀ : ∀ᵐ z ∂volume.restrict (J ×ˢ B₄), 0 ≤ f₁ z := by
    rw [← hProd]
    exact (spacetimeAffine_ae_pull t₀ x₀ R s hR O _ hf₀).mono
      fun _ hz => mul_nonneg hk.le hz
  have hu₁₀ : ∀ᵐ z ∂volume.restrict (J ×ˢ univ), 0 ≤ u₁ z := by
    rw [← hAll]
    exact spacetimeAffine_ae_pull t₀ x₀ R s hR O _ hu₀
  have hTailOne : tailTimeNorm p J s 1 (0 : Space d) u₁ < ∞ := by
    rw [ordinary_tail_time_norm_affine hd hs p t₀ x₀ hR O zero_lt_one u hu.2.2.2.1, mul_one]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT
  have hTailTwo : tailTimeNorm p J s 2 (0 : Space d) u₁ < ∞ := by
    rw [ordinary_tail_time_norm_affine hd hs p t₀ x₀ hR O (by norm_num : (0 : ℝ) < 2)
      u hu.2.2.2.1, mul_comm R 2]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT₂
  have hPmap : MapsTo P (J ×ˢ B₄) (I ×ˢ D) := by
    intro z hz
    change z ∈ P ⁻¹' (I ×ˢ D)
    rwa [hProd]
  have hU₁ : IsContinuousRepresentativeOn (J ×ˢ B₄) u₁ U₁ := by
    refine ⟨hU.1.comp P.continuous.continuousOn hPmap, ?_⟩
    rw [← hProd]
    exact spacetimeAffine_ae_pull t₀ x₀ R s hR O _ hU.2
  have ha : -δ < (0 : ℝ) := neg_neg_of_pos hδ
  let J₀ := Ioo (-δ) 0
  have hJJ : J₀ ⊆ J := Ioo_subset_Ioo_left (by linarith only [hδsmall])
  have h24 : B₂ ⊆ B₄ := ball_subset_ball (by norm_num)
  have hu₄ := IsWeakSolution.restrict_time s K₁ J J₀ B₄ u₁ f₁ hu₁ isOpen_Ioo hJJ
  have hu₂ := IsWeakSolution.restrict_space s K₁ J₀ B₄ B₂ u₁ f₁ hu₄ isOpen_ball h24
  have hf₄ := (frozen_mixed_source_norm_mono q r hJJ (Subset.rfl : B₄ ⊆ B₄)
    hu₁.2.2.2.2.1).trans_lt hF₁
  have hf₂ := (frozen_mixed_source_norm_mono q r hJJ h24 hu₁.2.2.2.2.1).trans_lt hF₁
  have hq₂hr₂ := two_le_mixed_exponents_of_subcritical_gap hs hds hq hr hGap
  have hSource₂ := memLp_two_of_finite_mixedLpNorm q r hq₂hr₂.1 hq₂hr₂.2 J₀ measure_Ioo_lt_top
    B₂ measure_ball_lt_top f₁ hu₂.2.2.2.2.1 hf₂
  have hTail₂ : tailTimeNorm p J₀ s 2 (0 : Space d) u₁ < ∞ :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hJJ le_rfl)).trans_lt hTailTwo
  have hTail₂Mem : MemLp (fun t => (tail s 2 (0 : Space d) u₁ t).toReal) p
      (volume.restrict J₀) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (((by norm_num : (0 : ℝ≥0∞) < 2).trans_le hp).ne')]
    rw [eLpNorm_toReal_of_lt_top _ p ((by norm_num : (0 : ℝ≥0∞) < 2).trans_le hp).ne' _ hTail₂]
    exact hTail₂
  have hTailTrace : MemLp (fun t => (tail s ((4 : ℝ) / 2) (0 : Space d) u₁ t).toReal)
      2 (volume.restrict J₀) := by
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict J₀) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    rw [show (4 : ℝ) / 2 = 2 by norm_num]
    exact hTail₂Mem.mono_exponent hp
  obtain ⟨H, hH, hRep, _⟩ := publicWeak_interior_continuous_trace_exists_unique
    hd hs hs₁ hds q r hq hr hGap' (0 : Space d) 4 2 (by norm_num) (by norm_num) (by norm_num)
    (-δ) 0 ha lower upper K₁ hK₁ hlower hupper u₁ f₁ hu₄ hTailTrace hf₄
  have hStart (x : Space d) (hx : x ∈ closedBall (0 : Space d) 1) : m ≤ U₁ (-δ, x) := by
    have hBallX : X x ∈ closedBall x₀ R := by
      apply mem_closedBall.mpr
      rw [← hX₀]
      change dist (spatialAffine x₀ R hR O x) (spatialAffine x₀ R hR O 0) ≤ R
      rw [spatialAffine_dist]
      exact mul_le_of_le_one_right hR.le (mem_closedBall.mp hx)
    have hTimeEq : P (-δ, x) = (t₀ - δ * R ^ (2 * s), X x) := by
      apply Prod.ext
      · change t₀ + R ^ (2 * s) * (-δ) = _
        ring
      · rfl
    change m ≤ U (P (-δ, x))
    rw [hTimeEq]
    exact hPos _ hBallX
  have hLower := hPositive hδ hδle (by linarith only [hδsmall] : (-1 : ℝ) < -δ)
    K₁ hK₁ u₁ f₁ U₁ p hp hu₂ hSource₂
    (ae_restrict_of_ae_restrict_of_subset (prod_mono hJJ h24) hF₁₀)
    (ae_restrict_of_ae_restrict_of_subset (prod_mono hJJ Subset.rfl) hu₁₀)
    ((eLpNorm_mono_measure _ (Measure.restrict_mono hJJ le_rfl)).trans_lt hTailOne)
    ⟨hU₁.1.mono (prod_mono Subset.rfl h24),
      ae_restrict_of_ae_restrict_of_subset (prod_mono Subset.rfl h24) hU₁.2⟩
    m hm hStart H hH hRep
  let η := δ * k / 2
  have hPullTime : A ⁻¹' Ioo (t₀ - η) t₀ = Ioo (-δ / 2) 0 := by
    ext t
    simp only [mem_preimage, mem_Ioo, A, timeAffine_apply]
    constructor
    · rintro ⟨ht, ht'⟩
      constructor
      · apply lt_of_mul_lt_mul_left (a := k) _ hk.le
        dsimp only [η, k] at ht ⊢
        linarith only [ht]
      · have h : R ^ (2 * s) * t < 0 := by linarith only [ht']
        exact neg_of_mul_neg_right h hk.le
    · rintro ⟨ht, ht'⟩
      constructor
      · have h := mul_lt_mul_of_pos_left ht hk
        dsimp only [η, k] at h ⊢
        linarith only [h]
      · have h := mul_neg_of_pos_of_neg hk ht'
        dsimp only [k] at h
        linarith only [h]
  have hPullSpace : X ⁻¹' ball x₀ (R / 2) = ball (0 : Space d) (1 / 2) := by
    rw [div_eq_mul_one_div, hBall]
  intro z hz
  obtain ⟨ζ, rfl⟩ := P.surjective z
  change ζ ∈ (A ⁻¹' Ioo (t₀ - η) t₀) ×ˢ (X ⁻¹' ball x₀ (R / 2)) at hz
  rw [hPullTime, hPullSpace] at hz
  exact hLower ζ hz

/-- Strict positivity on a fixed interior cylinder supplies a positive
lower bound through the final open time interval. -/
theorem nonnegative_solution_positive_to_physical_terminal_time_exists
    {d : ℕ} {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (t₀ : ℝ) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (u f U : SpaceTime d → ℝ) :
    let I := backwardInterval s t₀ R
    let D := ball x₀ (4 * R)
    IsWeakSolution s K I D u f →
    mixedLpNorm q r I D f < ∞ →
    (∀ᵐ z ∂volume.restrict (I ×ˢ D), 0 ≤ f z) →
    (∀ᵐ z ∂volume.restrict (I ×ˢ univ), 0 ≤ u z) →
    tailTimeNorm p I s R x₀ u < ∞ →
    tailTimeNorm p I s (2 * R) x₀ u < ∞ →
    IsContinuousRepresentativeOn (I ×ˢ D) u U →
    (∀ z ∈ I ×ˢ D, 0 < U z) →
    ∃ η L : ℝ, 0 < η ∧ 0 < L ∧
      Ioo (t₀ - η) t₀ ⊆ I ∧
      ∀ z ∈ Ioo (t₀ - η) t₀ ×ˢ ball x₀ (R / 2), L ≤ U z := by
  intro I D hu hF hf₀ hu₀ hT hT₂ hU hPos
  obtain ⟨δ, C, hδ, hδ₁, hC, hLower⟩ :=
    nonnegative_solution_lower_to_physical_terminal_time_exists (d := d)
      hs hs₁ hds hlower hupper hp hq hr hGap
  let k := R ^ (2 * s)
  have hk : 0 < k := Real.rpow_pos_of_pos hR _
  let a := t₀ - δ * k
  have ha : a ∈ I :=
    ⟨sub_lt_sub_left (mul_lt_of_lt_one_left hk hδ₁) _, sub_lt_self _ (mul_pos hδ hk)⟩
  have hSpace : closedBall x₀ R ⊆ D := closedBall_subset_ball (by linarith only [hR])
  have hCont : ContinuousOn (fun x => U (a, x)) (closedBall x₀ R) :=
    hU.1.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ha, hSpace hx⟩)
  obtain ⟨x, hx, hMin⟩ := (isCompact_closedBall x₀ R).exists_isMinOn
    ⟨x₀, mem_closedBall_self hR.le⟩ hCont
  have hm : 0 < U (a, x) := hPos _ ⟨ha, hSpace hx⟩
  let η := δ * k / 2
  have hη : 0 < η := half_pos (mul_pos hδ hk)
  have hηk : η ≤ k := (half_lt_self (mul_pos hδ hk)).le.trans
    (mul_le_of_le_one_left hk.le hδ₁.le)
  exact ⟨η, C * U (a, x), hη, mul_pos hC hm,
    Ioo_subset_Ioo_left (sub_le_sub_left hηk _),
    hLower K hK t₀ x₀ hR u f U hu hF hf₀ hu₀ hT hT₂ hU _ hm hMin⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
