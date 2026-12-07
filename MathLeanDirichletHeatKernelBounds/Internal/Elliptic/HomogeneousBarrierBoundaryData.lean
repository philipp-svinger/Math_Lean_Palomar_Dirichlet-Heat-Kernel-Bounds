/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierInteriorData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailRadiusComparison
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData

/-! The exact quotient-centered cutoff budget near the boundary. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Subtract the literal parent quotient mean times the same stationary
barrier. The mass budget scales with the chosen positive barrier length. -/
theorem homogeneous_barrier_shift_domain_data
    {d : ℕ} (hd : 0 < d) {s t₀ R ℓ J T : ℝ}
    (hR : 0 < R) (hℓ : 0 < ℓ) (hJ : 0 < J) (hT : 0 ≤ T)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (K : Kernel d)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) :
    let I := backwardInterval s t₀ R
    let B := ball x₀ R
    let Q := I ×ˢ B
    let QΩ := I ×ˢ (Ω ∩ B)
    let q (z : SpaceTime d) := u z / ψ z.2
    let c := ⨍ z in QΩ, q z ∂volume
    let U (z : SpaceTime d) := u z - c * ψ z.2
    let p := (d : ℝ) + 2 * s
    let X := (∫ z in QΩ, |q z - c|) + ℓ ^ (-s) * R ^ p * T
    IsWeakSolution s K I (Ω ∩ B) u 0 →
    IsWeakSolution s K I (Ω ∩ B) (fun z => ψ z.2) 0 →
    u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
    IntegrableOn q QΩ volume →
    (∀ x ∈ Ω ∩ B, 0 < ψ x ∧ ψ x ≤ J * ℓ ^ s) →
    (∀ x ∈ B \ Ω, ψ x = 0) →
    (∀ᵐ t ∂(volume : Measure ℝ).restrict I, tail s (R / 4) x₀ U t ≤ ENNReal.ofReal T) →
    IsWeakSolution s K I (Ω ∩ B) U 0 ∧
      U =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 ∧ IntegrableOn U Q volume ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        tail s (R / 2) x₀ U t ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * s) * T)) ∧
      R ^ (-p) * (∫ z in Q, |U z|) + (2 : ℝ) ^ (2 * s) * T ≤
        (J + (2 : ℝ) ^ (2 * s)) * (ℓ ^ s * R ^ (-p) * X) := by
  intro I B Q QΩ q c U p X hu hψ huZero hq hψB hψZero hTail
  have hWeak : IsWeakSolution s K I (Ω ∩ B) U 0 := by
    have hh := Variational.publicWeakSolution_sub_sources hu
      (Variational.publicWeakSolution_const_mul_sources hψ c)
    simpa only [U, Pi.zero_apply, mul_zero, sub_zero,
      show (fun _ : SpaceTime d => (0 : ℝ)) = 0 from rfl] using hh
  have hExt : U =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 := by
    have hMeas : MeasurableSet (I ×ˢ (B \ Ω)) :=
      measurableSet_Ioo.prod (measurableSet_ball.diff hΩ.measurableSet)
    filter_upwards [huZero, ae_restrict_mem hMeas] with z hz hzo
    change u z - c * ψ z.2 = 0
    rw [show u z = 0 from hz, hψZero z.2 hzo.2, mul_zero, sub_zero]
  have hTail' : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s (R / 2) x₀ U t ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * s) * T) := by
    filter_upwards [hTail] with t ht
    have h := tail_le_scaled_tail_of_radius_le s (R / 4) (R / 2) (by positivity)
      (by linarith) x₀ U t
    have hRatio : (R / 2) / (R / 4) = 2 := by field_simp [hR.ne']; norm_num
    rw [hRatio] at h
    rw [ENNReal.ofReal_mul (by positivity)]
    exact h.trans (mul_le_mul_of_nonneg_left ht bot_le)
  let A := ∫ z in QΩ, |q z - c|
  let μ := (volume : Measure (SpaceTime d)).restrict QΩ
  have hQΩQ : QΩ ⊆ Q := prod_mono_right inter_subset_right
  have hQΩMeas : MeasurableSet QΩ :=
    measurableSet_Ioo.prod (hΩ.measurableSet.inter measurableSet_ball)
  have hQFin : (volume : Measure (SpaceTime d)) Q ≠ ⊤ := by
    rw [show Q = backwardInterval s t₀ R ×ˢ ball x₀ R from rfl,
      Variational.Applications.interior_cylinder_volume_eq hd s t₀ x₀ hR]
    exact ENNReal.ofReal_ne_top
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono hQΩQ).trans_lt hQFin.lt_top).ne
  have hUMeas : AEStronglyMeasurable U μ := hWeak.2.2.2.1.mono_measure
    (Measure.restrict_mono_set _ (prod_mono_right (subset_univ (Ω ∩ B))))
  have hqAbs : Integrable (fun z => |q z - c|) μ := (hq.sub (integrable_const c)).abs
  have hDom : ∀ᵐ z ∂μ, |U z| ≤ (J * ℓ ^ s) * |q z - c| := by
    filter_upwards [ae_restrict_mem hQΩMeas] with z hz
    obtain ⟨hp, hpBound⟩ := hψB z.2 hz.2
    have hEq : U z = ψ z.2 * (q z - c) := by
      dsimp only [U, q]
      field_simp [hp.ne']
    rw [hEq, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right hpBound (abs_nonneg _)
  have hDomInt := hqAbs.const_mul (J * ℓ ^ s)
  have hUInt : IntegrableOn U QΩ volume :=
    hDomInt.mono' hUMeas (by simpa only [Real.norm_eq_abs] using hDom)
  have hMassΩ : (∫ z in QΩ, |U z|) ≤ J * ℓ ^ s * A :=
    (integral_mono_ae hUInt.abs hDomInt hDom).trans_eq (integral_const_mul _ _)
  let E := I ×ˢ (B \ Ω)
  have hE : MeasurableSet E := measurableSet_Ioo.prod (measurableSet_ball.diff hΩ.measurableSet)
  have hDisj : Disjoint QΩ E := by
    rw [Set.disjoint_left]
    exact fun _ hx hxE => hxE.2.2 hx.2.1
  have hUnion : QΩ ∪ E = Q := by
    ext z
    constructor
    · exact fun hz => hz.elim (fun h => hQΩQ h) (fun h => ⟨h.1, h.2.1⟩)
    · intro hz
      by_cases hx : z.2 ∈ Ω
      · exact Or.inl ⟨hz.1, hx, hz.2⟩
      · exact Or.inr ⟨hz.1, hz.2, hx⟩
  have hEInt : IntegrableOn U E volume := (integrable_zero _ _ _).congr hExt.symm
  have hFull : IntegrableOn U Q volume := hUnion ▸ hUInt.union hEInt
  have hMass : (∫ z in Q, |U z|) ≤ J * ℓ ^ s * A := by
    have heq : (fun z => |U z|) =ᵐ[volume.restrict E] 0 := by
      filter_upwards [hExt] with z hz
      simp only [show U z = 0 from hz, abs_zero, Pi.zero_apply]
    rw [← hUnion, setIntegral_union hDisj hE hUInt.abs hEInt.abs, integral_congr_ae heq]
    simpa only [Pi.zero_apply, integral_zero, add_zero] using hMassΩ
  refine ⟨hWeak, hExt, hFull, hTail', ?_⟩
  have hFactor : ℓ ^ s * R ^ (-p) * X = ℓ ^ s * R ^ (-p) * A + T := by
    have hℓCancel : ℓ ^ s * ℓ ^ (-s) = 1 := by
      rw [← Real.rpow_add hℓ, add_neg_cancel, Real.rpow_zero]
    have hRCancel : R ^ (-p) * R ^ p = 1 := by
      rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
    change ℓ ^ s * R ^ (-p) * (A + ℓ ^ (-s) * R ^ p * T) = _
    calc
      _ = ℓ ^ s * R ^ (-p) * A +
          (ℓ ^ s * ℓ ^ (-s)) * (R ^ (-p) * R ^ p) * T := by ring
      _ = _ := by rw [hℓCancel, hRCancel]; ring
  have hCoeff : R ^ (-p) * (J * ℓ ^ s * A) = J * (ℓ ^ s * R ^ (-p) * A) := by ring
  have hScaled := mul_le_mul_of_nonneg_left hMass (Real.rpow_nonneg hR.le (-p))
  rw [hCoeff] at hScaled
  rw [hFactor]
  have hA : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  linarith only [hScaled, mul_nonneg hJ.le hT,
    show 0 ≤ (2 : ℝ) ^ (2 * s) * (ℓ ^ s * R ^ (-p) * A) from
      mul_nonneg (by positivity) (mul_nonneg (by positivity) hA)]

/-- Near the boundary, subtracting the actual parent quotient mean times
the stationary barrier preserves the zero condition. The parent mass
and widened ordinary tail cost the original quotient excess with scale
`R^(s-d-2s)`. -/
theorem homogeneous_barrier_shift_boundary_data
    {d : ℕ} (hd : 0 < d) {s t₀ R J T : ℝ}
    (hR : 0 < R) (hJ : 0 < J) (hT : 0 ≤ T)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (K : Kernel d)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) :
    let I := backwardInterval s t₀ R
    let B := ball x₀ R
    let Q := I ×ˢ B
    let QΩ := I ×ˢ (Ω ∩ B)
    let q (z : SpaceTime d) := u z / ψ z.2
    let c := ⨍ z in QΩ, q z ∂volume
    let U (z : SpaceTime d) := u z - c * ψ z.2
    let p := (d : ℝ) + 2 * s
    let X := (∫ z in QΩ, |q z - c|) + R ^ (-s) * R ^ p * T
    IsWeakSolution s K I (Ω ∩ B) u 0 →
    IsWeakSolution s K I (Ω ∩ B) (fun z => ψ z.2) 0 →
    u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
    IntegrableOn q QΩ volume →
    (∀ x ∈ Ω ∩ B, 0 < ψ x ∧ ψ x ≤ J * R ^ s) →
    (∀ x ∈ B \ Ω, ψ x = 0) →
    (∀ᵐ t ∂(volume : Measure ℝ).restrict I, tail s (R / 4) x₀ U t ≤ ENNReal.ofReal T) →
    IsWeakSolution s K I (Ω ∩ B) U 0 ∧
      U =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 ∧ IntegrableOn U Q volume ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        tail s (R / 2) x₀ U t ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * s) * T)) ∧
      R ^ (-p) * (∫ z in Q, |U z|) + (2 : ℝ) ^ (2 * s) * T ≤
        (J + (2 : ℝ) ^ (2 * s)) * (R ^ (s - p) * X) := by
  intro I B Q QΩ q c U p X hu hψ huZero hq hψB hψZero hTail
  obtain ⟨hWeak, hZero, hInt, hWidened, hBudget⟩ :=
    homogeneous_barrier_shift_domain_data hd hR hR hJ hT Ω hΩ K x₀ u ψ
      hu hψ huZero hq hψB hψZero hTail
  have hScale : R ^ s * R ^ (-p) = R ^ (s - p) := by
    rw [← Real.rpow_add hR, sub_eq_add_neg]
  refine ⟨hWeak, hZero, hInt, hWidened, ?_⟩
  have hBudget' :
      R ^ (-p) * (∫ z in Q, |U z|) + (2 : ℝ) ^ (2 * s) * T ≤
        (J + (2 : ℝ) ^ (2 * s)) * (R ^ s * R ^ (-p) * X) := hBudget
  rwa [hScale] at hBudget'

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
