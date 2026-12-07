/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEnergyEvolution
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ConcreteLogarithmicEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential

/-! The actual Dirichlet energy test and initial indicator loading for a ball. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

private theorem dirichletBall_restrictedVolume_eq
    (Ω : Set (Space d)) (z : Space d) (R : ℝ)
    (hball : Metric.ball z R ⊆ Ω) :
    ((volume : Measure (Space d)).restrict Ω) (Metric.ball z R) =
      (volume : Measure (Space d)) (Metric.ball z R) := by
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    Set.inter_eq_left.mpr hball]

private theorem dirichletBall_restrictedVolume_lt_top
    (Ω : Set (Space d)) (z : Space d) (R : ℝ) :
    ((volume : Measure (Space d)).restrict Ω) (Metric.ball z R) < ⊤ := by
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
  exact (measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top

/-- The literal indicator of `B_R(z)` is an L² function on every restricted
domain. -/
theorem dirichletBallIndicator_memLp
    (Ω : Set (Space d)) (z : Space d) (R : ℝ) (_hR : 0 < R) :
    MemLp ((Metric.ball z R).indicator (fun _ : Space d => (1 : ℝ))) 2
      ((volume : Measure (Space d)).restrict Ω) := by
  exact memLp_indicator_const 2 Metric.isOpen_ball.measurableSet.nullMeasurableSet (1 : ℝ)
    (Or.inr (dirichletBall_restrictedVolume_lt_top Ω z R).ne)

/-- The actual L² loading `1_{B_R(z)}` in `L²(Ω)`. -/
noncomputable def dirichletBallIndicatorLoading
    (Ω : Set (Space d)) (z : Space d) (R : ℝ) (hR : 0 < R) :
    Lp ℝ 2 ((volume : Measure (Space d)).restrict Ω) :=
  (dirichletBallIndicator_memLp Ω z R hR).toLp
    ((Metric.ball z R).indicator (fun _ : Space d => (1 : ℝ)))

/-- The chosen representative of the loading is exactly the ball indicator. -/
theorem dirichletBallIndicatorLoading_ae_eq
    (Ω : Set (Space d)) (z : Space d) (R : ℝ) (hR : 0 < R) :
    (dirichletBallIndicatorLoading Ω z R hR : Space d → ℝ) =ᵐ[
      (volume : Measure (Space d)).restrict Ω]
      (Metric.ball z R).indicator (fun _ : Space d => (1 : ℝ)) :=
  (dirichletBallIndicator_memLp Ω z R hR).coeFn_toLp

/-- The indicator loading is nonnegative in the actual restricted L² space. -/
theorem dirichletBallIndicatorLoading_nonneg
    (Ω : Set (Space d)) (z : Space d) (R : ℝ) (hR : 0 < R) :
    0 ≤ᵐ[(volume : Measure (Space d)).restrict Ω]
      (dirichletBallIndicatorLoading Ω z R hR : Space d → ℝ) := by
  filter_upwards [dirichletBallIndicatorLoading_ae_eq Ω z R hR] with x hx
  rw [hx]
  by_cases h : x ∈ Metric.ball z R
  · simp only [Set.indicator_of_mem h]
    norm_num
  · simp only [Set.indicator_of_notMem h]
    exact le_rfl

/-- The exact L² mass of the ball indicator, provided the ball lies in `Ω`. -/
theorem dirichletBallIndicatorLoading_norm_sq
    (Ω : Set (Space d)) (z : Space d) (R : ℝ) (hR : 0 < R)
    (hball : Metric.ball z R ⊆ Ω) :
    ‖dirichletBallIndicatorLoading Ω z R hR‖ ^ 2 =
      ((volume : Measure (Space d)) (Metric.ball z R)).toReal := by
  let μ := (volume : Measure (Space d)).restrict Ω
  let χ : Space d → ℝ := (Metric.ball z R).indicator (fun _ => (1 : ℝ))
  have hrep : (dirichletBallIndicatorLoading Ω z R hR : Space d → ℝ) =ᵐ[μ] χ :=
    dirichletBallIndicatorLoading_ae_eq Ω z R hR
  rw [Variational.l2_norm_sq_eq_integral_sq]
  calc
    (∫ x, (dirichletBallIndicatorLoading Ω z R hR x) ^ 2 ∂μ) =
        ∫ x, χ x ^ 2 ∂μ := by
          apply integral_congr_ae
          filter_upwards [hrep] with x hx
          rw [hx]
    _ = ∫ x, χ x ∂μ := by
          apply integral_congr_ae
          filter_upwards with x
          by_cases hx : x ∈ Metric.ball z R <;> simp [χ, hx]
    _ = (μ (Metric.ball z R)).toReal := by
          dsimp only [χ]
          exact integral_indicator_one Metric.isOpen_ball.measurableSet
    _ = ((volume : Measure (Space d)) (Metric.ball z R)).toReal := by
          rw [dirichletBall_restrictedVolume_eq Ω z R hball]

/-- The actual Dirichlet energy test obtained by placing the existing cutoff
at scale `2R`; its support is contained in `B_{2R}(z)`. -/
noncomputable def dirichletBallCutoffTest
    (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (z : Space d) (R : ℝ) (hR : 0 < R)
    (hball : Metric.ball z (2 * R) ⊆ Ω) : HsZero d s Ω :=
  HsZero.ofMemHs_support s Ω hΩ.measurableSet (ballCutoff z (2 * R) (by positivity))
    (ballCutoff_memHs hd s hs0 hs1 z (2 * R) (by positivity)) (by
      rw [ballCutoff_support]
      exact (ball_subset_ball (by linarith only [hR])).trans hball)

/-- The ambient representative of the Dirichlet test is the actual smooth
cutoff at scale `2R`. -/
theorem dirichletBallCutoffTest_ae_eq
    (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (z : Space d) (R : ℝ) (hR : 0 < R)
    (hball : Metric.ball z (2 * R) ⊆ Ω) :
    (Hs.toL2 s (dirichletBallCutoffTest hd s hs0 hs1 Ω hΩ z R hR hball : Hs d s) :
      Space d → ℝ) =ᵐ[volume] ballCutoff z (2 * R) (by positivity) := by
  exact Hs.ofMemHs_ae s (ballCutoff z (2 * R) (by positivity))
    (ballCutoff_memHs hd s hs0 hs1 z (2 * R) (by positivity))

/-- The actual restricted-L² representative of the inclusion of the test is
the cutoff itself. -/
theorem dirichletBallCutoffTest_inclusion_ae_eq
    (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (z : Space d) (R : ℝ) (hR : 0 < R)
    (hball : Metric.ball z (2 * R) ⊆ Ω) :
    ((energyTriple hd s hs0 hs1 Ω hΩ).inclusion
      (dirichletBallCutoffTest hd s hs0 hs1 Ω hΩ z R hR hball) : Space d → ℝ) =ᵐ[
        (volume : Measure (Space d)).restrict Ω]
      ballCutoff z (2 * R) (by positivity) := by
  rw [energyTriple_inclusion_apply hd s hs0 hs1 Ω hΩ
    (dirichletBallCutoffTest hd s hs0 hs1 Ω hΩ z R hR hball)]
  change (HsZero.toL2Domain s Ω
      (dirichletBallCutoffTest hd s hs0 hs1 Ω hΩ z R hR hball) : Space d → ℝ) =ᵐ[
        (volume : Measure (Space d)).restrict Ω]
      ballCutoff z (2 * R) (by positivity)
  have hrestrict := LpToLpRestrictCLM_coeFn ℝ Ω
    (Hs.toL2 s (dirichletBallCutoffTest hd s hs0 hs1 Ω hΩ z R hR hball : Hs d s))
  exact hrestrict.trans (ae_restrict_of_ae
    (dirichletBallCutoffTest_ae_eq hd s hs0 hs1 Ω hΩ z R hR hball))

/-- Pairing the initial ball indicator with the Dirichlet cutoff gives exactly
the volume of the initial ball. -/
theorem dirichletBallCutoffTest_initial_moment
    (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (z : Space d) (R : ℝ) (hR : 0 < R)
    (hball : Metric.ball z (2 * R) ⊆ Ω) :
    let T := energyTriple hd s hs0 hs1 Ω hΩ
    ⟪dirichletBallIndicatorLoading Ω z R hR,
      T.inclusion (dirichletBallCutoffTest hd s hs0 hs1 Ω hΩ z R hR hball)⟫_ℝ =
      ((volume : Measure (Space d)) (Metric.ball z R)).toReal := by
  dsimp only
  let μ := (volume : Measure (Space d)).restrict Ω
  let χ : Space d → ℝ := (Metric.ball z R).indicator (fun _ => (1 : ℝ))
  let τ := ballCutoff z (2 * R) (by positivity)
  have hloading :
      (dirichletBallIndicatorLoading Ω z R hR : Space d → ℝ) =ᵐ[μ] χ :=
    dirichletBallIndicatorLoading_ae_eq Ω z R hR
  have htest := dirichletBallCutoffTest_inclusion_ae_eq
    hd s hs0 hs1 Ω hΩ z R hR hball
  have hpair :
      ⟪dirichletBallIndicatorLoading Ω z R hR,
        (energyTriple hd s hs0 hs1 Ω hΩ).inclusion
          (dirichletBallCutoffTest hd s hs0 hs1 Ω hΩ z R hR hball)⟫_ℝ =
        ∫ x, χ x * τ x ∂μ := by
    rw [Variational.l2_inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [hloading, htest] with x hx htestx
    rw [hx, htestx]
  have hproduct : (fun x => χ x * τ x) = χ := by
    funext x
    by_cases hx : x ∈ Metric.ball z R
    · have hxClosed : x ∈ Metric.closedBall z ((2 * R) / 2) := by
        change dist x z ≤ (2 * R) / 2
        change dist x z < R at hx
        rw [show (2 * R) / 2 = R by ring]
        exact hx.le
      change (Metric.ball z R).indicator (fun _ : Space d => (1 : ℝ)) x * τ x =
        (Metric.ball z R).indicator (fun _ : Space d => (1 : ℝ)) x
      have hτ : τ x = 1 := ballCutoff_one z (2 * R) (by positivity) hxClosed
      rw [Set.indicator_of_mem hx, hτ, mul_one]
    · simp only [χ, Set.indicator_of_notMem hx, zero_mul]
  have hmass :
      μ (Metric.ball z R) = (volume : Measure (Space d)) (Metric.ball z R) :=
    dirichletBall_restrictedVolume_eq Ω z R
      ((ball_subset_ball (by linarith only [hR] : R ≤ 2 * R)).trans hball)
  calc
    _ = ∫ x, χ x * τ x ∂μ := hpair
    _ = ∫ x, χ x ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => congrFun hproduct x)
    _ = (μ (Metric.ball z R)).toReal := by
      dsimp only [χ]
      exact integral_indicator_one Metric.isOpen_ball.measurableSet
    _ = ((volume : Measure (Space d)) (Metric.ball z R)).toReal := by
      rw [hmass]

/-- The structural constant for the energy of the cutoff at scale `2R`. -/
def dirichletBallCutoffEnergyConstant (s upper : ℝ) : ℝ :=
  (upper / 2) * ((2 : ℝ) ^ ((d : ℝ) - 2 * s) *
    (fractionalEnergy s Set.univ Set.univ
      (ballCutoff (0 : Space d) 1 zero_lt_one)).toReal)

/-- The actual Dirichlet form energy of this test is uniformly bounded by the
correct ball scale, for every time and every admissible elliptic kernel. -/
theorem dirichletBallCutoffTest_energy_bound
    (hd : 0 < d) {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hΩbounded : Bornology.IsBounded Ω)
    (z : Space d) (R : ℝ) (hR : 0 < R)
    (hball : Metric.ball z (2 * R) ⊆ Ω) (t : ℝ) :
    let A := kernelEnergyForm hd hs0 hs1 Ω hΩ hΩbounded hK hlower hupper
    A.form t (dirichletBallCutoffTest hd s hs0 hs1 Ω hΩ z R hR hball)
      (dirichletBallCutoffTest hd s hs0 hs1 Ω hΩ z R hR hball) ≤
        dirichletBallCutoffEnergyConstant (d := d) s upper *
          R ^ ((d : ℝ) - 2 * s) := by
  dsimp only
  let τ := ballCutoff z (2 * R) (by positivity)
  have htest := dirichletBallCutoffTest_ae_eq hd s hs0 hs1 Ω hΩ z R hR hball
  have hform :
      (kernelEnergyForm hd hs0 hs1 Ω hΩ hΩbounded hK hlower hupper).form t
          (dirichletBallCutoffTest hd s hs0 hs1 Ω hΩ z R hR hball)
          (dirichletBallCutoffTest hd s hs0 hs1 Ω hΩ z R hR hball) =
        energyForm K t τ τ := by
    let v := dirichletBallCutoffTest hd s hs0 hs1 Ω hΩ z R hR hball
    have hRaw : (kernelEnergyForm hd hs0 hs1 Ω hΩ hΩbounded hK hlower hupper).form t v v =
        energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (v : Hs d s)) :=
      kernelEnergyForm_apply hd hs0 hs1 Ω hΩ hΩbounded hK hlower hupper t v v
    exact hRaw.trans (energyForm_congr_ae K t htest htest)
  have h2R : 0 < 2 * R := by positivity
  have hcut := Interior.ballCutoff_energyForm_le hd hs0 hs1 hK hlower hupper t z (2 * R) h2R
  calc
    (kernelEnergyForm hd hs0 hs1 Ω hΩ hΩbounded hK hlower hupper).form t
        (dirichletBallCutoffTest hd s hs0 hs1 Ω hΩ z R hR hball)
        (dirichletBallCutoffTest hd s hs0 hs1 Ω hΩ z R hR hball) =
        energyForm K t τ τ := hform
    _ ≤ (upper / 2) * ((2 * R) ^ ((d : ℝ) - 2 * s) *
        (fractionalEnergy s Set.univ Set.univ
          (ballCutoff (0 : Space d) 1 zero_lt_one)).toReal) := hcut
    _ = dirichletBallCutoffEnergyConstant (d := d) s upper *
        R ^ ((d : ℝ) - 2 * s) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le]
      dsimp [dirichletBallCutoffEnergyConstant]
      ring

/-- Every nonnegative actual L² datum pairs with the cutoff by at most its
mass on the enclosing doubled ball. -/
theorem dirichletBallCutoffTest_pairing_le_ballIntegral
    (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hΩbounded : Bornology.IsBounded Ω)
    (z : Space d) (R : ℝ) (hR : 0 < R)
    (hball : Metric.ball z (2 * R) ⊆ Ω)
    (f' : Lp ℝ 2 ((volume : Measure (Space d)).restrict Ω))
    (hf'nonneg : 0 ≤ᵐ[(volume : Measure (Space d)).restrict Ω]
      (f' : Space d → ℝ)) :
    let T := energyTriple hd s hs0 hs1 Ω hΩ
    ⟪f', T.inclusion (dirichletBallCutoffTest hd s hs0 hs1 Ω hΩ z R hR hball)⟫_ℝ ≤
      ∫ x in Metric.ball z (2 * R), (f' : Space d → ℝ) x ∂volume := by
  dsimp only
  let μ := (volume : Measure (Space d)).restrict Ω
  let B := Metric.ball z (2 * R)
  let τ := ballCutoff z (2 * R) (by positivity)
  have htest := dirichletBallCutoffTest_inclusion_ae_eq
    hd s hs0 hs1 Ω hΩ z R hR hball
  have hμfinite : μ Set.univ < ⊤ := by
    simpa only [μ, Measure.restrict_apply_univ] using
      (hΩbounded.measure_lt_top : (volume : Measure (Space d)) Ω < ⊤)
  let : IsFiniteMeasure μ := ⟨hμfinite⟩
  have hf'int : Integrable (f' : Space d → ℝ) μ :=
    MemLp.integrable (by norm_num) (Lp.memLp f')
  have hprodInt : Integrable
      (fun x : Space d => (f' : Space d → ℝ) x *
        ((energyTriple hd s hs0 hs1 Ω hΩ).inclusion
          (dirichletBallCutoffTest hd s hs0 hs1 Ω hΩ z R hR hball)) x) μ :=
    Variational.l2_integrable_mul f'
      ((energyTriple hd s hs0 hs1 Ω hΩ).inclusion
        (dirichletBallCutoffTest hd s hs0 hs1 Ω hΩ z R hR hball))
  have hprodτ : Integrable (fun x : Space d => (f' : Space d → ℝ) x * τ x) μ := by
    apply hprodInt.congr
    filter_upwards [htest] with x hx
    rw [hx]
  have hindicatorInt : Integrable (B.indicator (f' : Space d → ℝ)) μ :=
    hf'int.indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)
  have hpoint : ∀ᵐ x ∂μ,
      (f' : Space d → ℝ) x * τ x ≤ B.indicator (f' : Space d → ℝ) x := by
    filter_upwards [hf'nonneg] with x hfx
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      calc
        (f' : Space d → ℝ) x * τ x ≤ (f' : Space d → ℝ) x * 1 :=
          mul_le_mul_of_nonneg_left
            (ballCutoff_mem_Icc z (2 * R) (by positivity) x).2 hfx
        _ = (f' : Space d → ℝ) x := by ring
    · have hτzero : τ x = 0 := by
        apply Function.notMem_support.mp
        rw [ballCutoff_support]
        change ¬ dist x z < 3 * (2 * R) / 4
        change ¬ dist x z < 2 * R at hx
        intro hsmall
        exact hx (lt_trans hsmall (by nlinarith [hR]))
      rw [hτzero, mul_zero, Set.indicator_of_notMem hx]
  have hsetIntegral :
      (∫ x, B.indicator (f' : Space d → ℝ) x ∂μ) =
        ∫ x in B, (f' : Space d → ℝ) x ∂volume := by
    rw [integral_indicator Metric.isOpen_ball.measurableSet,
      Measure.restrict_restrict_of_subset hball]
  calc
    ⟪f', (energyTriple hd s hs0 hs1 Ω hΩ).inclusion
        (dirichletBallCutoffTest hd s hs0 hs1 Ω hΩ z R hR hball)⟫_ℝ =
        ∫ x, (f' : Space d → ℝ) x * τ x ∂μ := by
          rw [Variational.l2_inner_eq_integral_mul]
          apply integral_congr_ae
          filter_upwards [htest] with x hx
          rw [hx]
    _ ≤ ∫ x, B.indicator (f' : Space d → ℝ) x ∂μ :=
      integral_mono_ae hprodτ hindicatorInt hpoint
    _ = ∫ x in B, (f' : Space d → ℝ) x ∂volume := hsetIntegral

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end

