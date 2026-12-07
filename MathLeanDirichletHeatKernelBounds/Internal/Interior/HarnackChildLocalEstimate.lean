/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalL1TailLocalBound
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.HarnackPastFiniteness
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.BufferedTailTimeSplit
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailNormComparison
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The given-center local estimate used in the interior Harnack argument. See Step 3 in
`Kassmann2024-v2-main.tex`, lines 1150–1191. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior
open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal

private theorem child_nonneg_norm_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (v : α → ℝ) (hv : Integrable v μ)
    (hn : ∀ᵐ z ∂μ, 0 ≤ v z) :
    eLpNorm v 1 μ = ENNReal.ofReal (∫ z, v z ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hv.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hv hn]
  apply lintegral_congr_ae
  filter_upwards [hn] with z hz
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hz]

private theorem child_outer_buffers {d : ℕ} {sigma : ℝ} (hsigma : sigma ≤ 1) :
    (Ioo (-(1 / 2 : ℝ) - sigma / 16) (-(1 / 2 : ℝ) + sigma / 16) ×ˢ
      ball (0 : Space d) (sigma / 4)) ⊆
      (Ioo (-(19 / 20 : ℝ)) (-(1 / 20 : ℝ)) ×ˢ ball (0 : Space d) (9 / 20 : ℝ)) ∧
    Ioo (-(1 / 2 : ℝ) - sigma / 16) (-(1 / 2 : ℝ) + sigma / 16) ⊆
      Ioo (-(11 / 16 : ℝ)) (-(5 / 16 : ℝ)) := by
  constructor
  · intro z hz
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linarith only [hz.1.1, hsigma]
    · linarith only [hz.1.2, hsigma]
    · exact ball_subset_ball (by linarith only [hsigma]) hz.2
  · intro t ht
    exact ⟨by linarith only [ht.1, hsigma], by linarith only [ht.2, hsigma]⟩

private theorem child_tail_scale_far (R s : ℝ) (hR : 0 < R) :
    R ^ (-2 * s) * (R / 2) ^ (2 * s) = (1 / 2 : ℝ) ^ (2 * s) := by
  rw [show R / 2 = R * (1 / 2 : ℝ) by ring,
    Real.mul_rpow hR.le (by norm_num), ← mul_assoc,
    ← Real.rpow_add hR]
  have he : -2 * s + 2 * s = 0 := by ring
  rw [he, Real.rpow_zero, one_mul]

private theorem child_tail_scale_near (d : ℕ) (R s : ℝ) (hR : 0 < R) :
    R ^ (-2 * s) * (R / 2) ^ (-(d : ℝ)) =
      (1 / 2 : ℝ) ^ (-(d : ℝ)) * R ^ (-((d : ℝ) + 2 * s)) := by
  rw [show R / 2 = R * (1 / 2 : ℝ) by ring,
    Real.mul_rpow hR.le (by norm_num), ← mul_assoc,
    ← Real.rpow_add hR]
  have he : -2 * s + -(d : ℝ) = -((d : ℝ) + 2 * s) := by ring
  rw [he, mul_comm]

private theorem child_past_budget_data
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) {K : Kernel d} {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo (-1 : ℝ) 1) (ball (0 : Space d) (16 / 7)) u 0)
    (hn : ∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set (Space d))), 0 ≤ u z)
    {pTail : ℝ≥0∞} (hpTail : 2 ≤ pTail)
    (htail : tailTimeNorm pTail (Ioo (-1 : ℝ) 1) s (8 / 7) (0 : Space d) u < ∞) :
    let I0 : Set ℝ := Ioo (-1 : ℝ) 1
    let Ip : Set ℝ := Ioo (-(19 / 20 : ℝ)) (-(1 / 20 : ℝ))
    let Bp : Set (Space d) := ball (0 : Space d) (9 / 20)
    let Qp : Set (SpaceTime d) := Ip ×ˢ Bp
    let J : Set ℝ := Ioo (-(11 / 16 : ℝ)) (-(5 / 16 : ℝ))
    let L : ℝ := ∫ z in Qp, u z
    let tailFixed : ℝ → ℝ := fun t => (tail s (1 / 8) (0 : Space d) u t).toReal
    let T : ℝ := ∫ t in J, tailFixed t
    J ⊆ I0 ∧ Integrable u (volume.restrict Qp) ∧ (∀ᵐ z ∂volume.restrict Qp, 0 ≤ u z) ∧ 0 ≤ L ∧
    eLpNorm u 1 (volume.restrict Qp) = ENNReal.ofReal L ∧
    (∀ᵐ t ∂volume.restrict J, tail s (1 / 8) (0 : Space d) u t < ∞) ∧
    MemLp tailFixed 2 (volume.restrict J) ∧ Integrable tailFixed (volume.restrict J) ∧ 0 ≤ T ∧
    tailTimeNorm 1 J s (1 / 8) (0 : Space d) u = ENNReal.ofReal T := by
  intro I0 Ip Bp Qp J L tailFixed T
  let B0 : Set (Space d) := ball (0 : Space d) (16 / 7)
  have hIp : Ip ⊆ I0 := by
    intro t ht
    exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hJ : J ⊆ I0 := by
    intro t ht
    exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hBp : Bp ⊆ B0 := ball_subset_ball (by norm_num)
  have hQp0 : Qp ⊆ I0 ×ˢ B0 := Set.prod_mono hIp hBp
  have hum : AEStronglyMeasurable u (volume.restrict (I0 ×ˢ (univ : Set (Space d)))) :=
    hu.2.2.2.1
  have hum0 : AEStronglyMeasurable u (volume.restrict (I0 ×ˢ B0)) :=
    hum.mono_measure (Measure.restrict_mono
      (Set.prod_mono (Set.Subset.refl I0) (Set.subset_univ B0)) le_rfl)
  have hu20 : MemLp u 2 (volume.restrict (I0 ×ˢ B0)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl I0 measure_Ioo_lt_top
      B0 measure_ball_lt_top u hum0 hu.2.2.2.2.2.2.1
  have hu2p : MemLp u 2 (volume.restrict Qp) :=
    hu20.mono_measure (Measure.restrict_mono hQp0 le_rfl)
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict Ip) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict Bp) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict Qp) := by
    dsimp only [Qp]
    rw [spacetime_restrict_eq_prod]
    infer_instance
  have hLint : Integrable u (volume.restrict Qp) :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hu2p
  have hnp : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Qp, 0 ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hIp (Set.subset_univ Bp)) hn
  have hL : 0 ≤ L := integral_nonneg_of_ae hnp
  have hLnorm : eLpNorm u 1 (volume.restrict Qp) = ENNReal.ofReal L :=
    child_nonneg_norm_one _ u hLint hnp
  -- Extended finiteness is obtained from the weak equation before using toReal.
  have htailOriginal : tailTimeNorm pTail I0 s ((16 / 7 : ℝ) / 2)
      (0 : Space d) u < ⊤ := by
    simpa only [I0, show (16 / 7 : ℝ) / 2 = 8 / 7 by norm_num] using htail
  obtain ⟨hfixedAE0, hfixedMem0⟩ := publicWeak_physical_ordinaryTail_memLp_two
    hd hs0 (-1) 1 (0 : Space d) (16 / 7) (by norm_num)
    K u 0 hu pTail hpTail htailOriginal (0 : Space d) (1 / 8) (by norm_num)
  have hfixedAE : ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
      tail s (1 / 8) (0 : Space d) u t < ⊤ :=
    ae_restrict_of_ae_restrict_of_subset hJ hfixedAE0
  have hfixedMem : MemLp tailFixed 2 (volume.restrict J) :=
    hfixedMem0.mono_measure (Measure.restrict_mono hJ le_rfl)
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict J) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hTint : Integrable tailFixed (volume.restrict J) :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hfixedMem
  have htailNonneg : ∀ᵐ t ∂(volume : Measure ℝ).restrict J, 0 ≤ tailFixed t :=
    Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have hT : 0 ≤ T := integral_nonneg_of_ae htailNonneg
  have hTnorm : tailTimeNorm 1 J s (1 / 8) (0 : Space d) u = ENNReal.ofReal T := by
    rw [← tailTimeNorm_toReal_eq_of_ae_ne_top 1 J s (1 / 8) (0 : Space d) u
      (hfixedAE.mono fun _ ht => ht.ne)]
    exact child_nonneg_norm_one _ tailFixed hTint htailNonneg
  exact ⟨hJ, hLint, hnp, hL, hLnorm, hfixedAE, hfixedMem, hTint, hT, hTnorm⟩

private theorem child_square_integral_le {d : ℕ} {Qparent Qp : Set (SpaceTime d)}
    {u : SpaceTime d → ℝ} {F : ℝ} (hQparentP : Qparent ⊆ Qp)
    (hAint : Integrable (fun z => u z ^ 2) (volume.restrict Qparent))
    (hLint : Integrable u (volume.restrict Qp))
    (hnp : ∀ᵐ z ∂volume.restrict Qp, 0 ≤ u z) (hF : 0 ≤ F)
    (habsParent : ∀ᵐ z ∂volume.restrict Qparent, |u z| ≤ F) :
    (∫ z in Qparent, u z ^ 2) ≤ F * ∫ z in Qp, u z := by
  have huIntParent : Integrable u (volume.restrict Qparent) :=
    hLint.mono_measure (Measure.restrict_mono hQparentP le_rfl)
  have hnParent : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Qparent, 0 ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset hQparentP hnp
  have hpoint : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Qparent,
      u z ^ 2 ≤ F * u z := by
    filter_upwards [hnParent, habsParent] with z hz hb
    rw [abs_of_nonneg hz] at hb
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hb hz
  calc
    _ ≤ ∫ z in Qparent, F * u z :=
      integral_mono_ae hAint (huIntParent.const_mul F) hpoint
    _ = F * ∫ z in Qparent, u z := integral_const_mul F _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (integral_mono_measure (Measure.restrict_mono hQparentP le_rfl) hnp hLint) hF

private theorem child_scaled_tail_le (d : ℕ) {s R delta T L Tc : ℝ} (hR : 0 < R) :
    let af : ℝ := (R / 2) ^ (2 * s) * delta ^ (-((d : ℝ) + 2 * s)) * (1 / 8 : ℝ) ^ (-2 * s)
    let an : ℝ := (R / 2) ^ (-(d : ℝ))
    let cf : ℝ := (1 / 2 : ℝ) ^ (2 * s) * (1 / 8 : ℝ) ^ (-2 * s)
    let cn : ℝ := (1 / 2 : ℝ) ^ (-(d : ℝ))
    Tc ≤ af * T + an * L →
    R ^ (-2 * s) * Tc ≤ cf * (delta ^ (-((d : ℝ) + 2 * s)) * T) +
      cn * (R ^ (-((d : ℝ) + 2 * s)) * L) := by
  intro af an cf cn hTcBound
  calc
    _ ≤ R ^ (-2 * s) * (af * T + an * L) :=
      mul_le_mul_of_nonneg_left hTcBound (Real.rpow_nonneg hR.le _)
    _ = _ := by
      dsimp only [af, an, cf, cn]
      rw [mul_add]
      have hf := child_tail_scale_far R s hR
      have hn := child_tail_scale_near d R s hR
      calc
        _ = (R ^ (-2 * s) * (R / 2) ^ (2 * s)) *
              (delta ^ (-((d : ℝ) + 2 * s)) * (1 / 8 : ℝ) ^ (-2 * s) * T) +
            (R ^ (-2 * s) * (R / 2) ^ (-(d : ℝ))) * L := by ring
        _ = _ := by rw [hf, hn]; ring

private theorem child_local_budget_le {C cn cf a t X Y Z : ℝ}
    (hC : 0 ≤ C) (hcn : 0 ≤ cn) (hcf : 0 ≤ cf)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (ha : a ≤ X) (ht : t ≤ cf * Z + cn * Y) :
    C * (a + t) ≤ (C * (1 + cn + cf)) * (X + Y + Z) := by
  let D := 1 + cn + cf
  have hD1 : 1 ≤ D := by dsimp only [D]; linarith only [hcn, hcf]
  have hDn : cn ≤ D := by dsimp only [D]; linarith only [hcf]
  have hDf : cf ≤ D := by dsimp only [D]; linarith only [hcn]
  calc
    _ ≤ C * (X + (cf * Z + cn * Y)) := mul_le_mul_of_nonneg_left (add_le_add ha ht) hC
    _ ≤ C * (D * X + (D * Z + D * Y)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact add_le_add
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hD1 hX)
        (add_le_add (mul_le_mul_of_nonneg_right hDf hZ) (mul_le_mul_of_nonneg_right hDn hY))
    _ = _ := by ring

/-- Given-center child estimate from the original natural unforced symmetric
quadratic class. The constant is chosen before the kernel, solution, tail
exponent, and all geometry. Only explicit geometric containments are required
at the child. Qualitative boundedness and every integrability/finiteness fact
are conclusions, never supplied response data. -/
theorem publicWeak_harnack_child_local_estimate_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-1) 1) (ball (0 : Space d) (16 / 7)) u 0 →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1) 1 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
        ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
          tailTimeNorm pTail (Ioo (-1) 1) s (8 / 7) (0 : Space d) u < ⊤ →
          let Qpast : Set (SpaceTime d) :=
            Ioo (-(19 / 20 : ℝ)) (-(1 / 20 : ℝ)) ×ˢ ball (0 : Space d) (9 / 20)
          let J : Set ℝ := Ioo (-(11 / 16 : ℝ)) (-(5 / 16 : ℝ))
          let L : ℝ := ∫ z in Qpast, u z
          let T : ℝ := ∫ t in J, (tail s (1 / 8) (0 : Space d) u t).toReal
          Integrable u (volume.restrict Qpast) ∧ 0 ≤ L ∧
          (∀ᵐ t ∂(volume : Measure ℝ).restrict J,
            tail s (1 / 8) (0 : Space d) u t < ⊤) ∧
          MemLp (fun t => (tail s (1 / 8) (0 : Space d) u t).toReal)
            2 (volume.restrict J) ∧
          Integrable (fun t => (tail s (1 / 8) (0 : Space d) u t).toReal)
            (volume.restrict J) ∧ 0 ≤ T ∧
          ∀ sigma : ℝ, 1 / 2 ≤ sigma → sigma ≤ 1 →
            let Isigma : Set ℝ := Ioo (-(1 / 2 : ℝ) - sigma / 16)
              (-(1 / 2 : ℝ) + sigma / 16)
            let Ssigma : Set (SpaceTime d) := Isigma ×ˢ ball (0 : Space d) (sigma / 4)
            let Fsigma : ℝ := (eLpNorm u ∞ (volume.restrict Ssigma)).toReal
            eLpNorm u ∞ (volume.restrict Ssigma) < ⊤ ∧
            ∀ rho : ℝ, 1 / 2 ≤ rho → rho < sigma →
              ∀ (t₀ : ℝ) (x : Space d) (R : ℝ), 0 < R →
                ‖x‖ ≤ rho / 4 →
                backwardInterval s t₀ R ⊆ Isigma →
                ball x (16 * R / 7) ⊆ ball (0 : Space d) (sigma / 4) →
                let IR : Set ℝ := backwardInterval s t₀ R
                let Qparent : Set (SpaceTime d) := IR ×ˢ ball x R
                let Aparent : ℝ := ∫ z in Qparent, u z ^ 2
                let Tchild : ℝ := ∫ t in IR, (tail s (R / 2) x u t).toReal
                let delta : ℝ := (sigma - rho) / sigma
                let Qinner : Set (SpaceTime d) :=
                  backwardInterval s t₀ (R / 4) ×ˢ ball x (R / 4)
                Integrable (fun z : SpaceTime d => u z ^ 2)
                  (volume.restrict Qparent) ∧
                (∀ᵐ t ∂(volume : Measure ℝ).restrict IR,
                  tail s (R / 2) x u t < ⊤) ∧
                MemLp (fun t => (tail s (R / 2) x u t).toReal)
                  2 (volume.restrict IR) ∧
                Integrable (fun t => (tail s (R / 2) x u t).toReal)
                  (volume.restrict IR) ∧
                0 ≤ Aparent ∧ 0 ≤ Tchild ∧ Aparent ≤ Fsigma * L ∧
                Tchild ≤ (R / 2) ^ (2 * s) * delta ^ (-((d : ℝ) + 2 * s)) *
                  (1 / 8 : ℝ) ^ (-2 * s) * T + (R / 2) ^ (-(d : ℝ)) * L ∧
                eLpNorm u ∞ (volume.restrict Qinner) ≤ ENNReal.ofReal
                  (C * (R ^ (-((d : ℝ) + 2 * s) / 2) * Real.sqrt (Fsigma * L) +
                    R ^ (-((d : ℝ) + 2 * s)) * L +
                    delta ^ (-((d : ℝ) + 2 * s)) * T)) ∧
                eLpNorm u ∞ (volume.restrict Qinner) < ⊤ := by
  obtain ⟨Cphysical, hCphysical, hphysical⟩ :=
    publicWeak_physical_l1_tail_local_bound_exists hd hs0 hs1 hds
      lambda Lambda hlambda hLambda
  let cn : ℝ := (1 / 2 : ℝ) ^ (-(d : ℝ))
  let cf : ℝ := (1 / 2 : ℝ) ^ (2 * s) * (1 / 8 : ℝ) ^ (-2 * s)
  let D : ℝ := 1 + cn + cf
  have hcn : 0 ≤ cn := by dsimp only [cn]; positivity
  have hcf : 0 ≤ cf := by dsimp only [cf]; positivity
  have hD : 0 < D := by dsimp only [D]; linarith only [hcn, hcf]
  refine ⟨Cphysical * D, mul_pos hCphysical hD, ?_⟩
  intro K hK u hu hn pTail hpTail htail
  dsimp only
  let I0 : Set ℝ := Ioo (-1 : ℝ) 1
  let B0 : Set (Space d) := ball (0 : Space d) (16 / 7)
  let Ip : Set ℝ := Ioo (-(19 / 20 : ℝ)) (-(1 / 20 : ℝ))
  let Bp : Set (Space d) := ball (0 : Space d) (9 / 20)
  let Qp : Set (SpaceTime d) := Ip ×ˢ Bp
  let J : Set ℝ := Ioo (-(11 / 16 : ℝ)) (-(5 / 16 : ℝ))
  let L : ℝ := ∫ z in Qp, u z
  let tailFixed : ℝ → ℝ := fun t => (tail s (1 / 8) (0 : Space d) u t).toReal
  let T : ℝ := ∫ t in J, tailFixed t
  have hum : AEStronglyMeasurable u (volume.restrict (I0 ×ˢ univ)) := hu.2.2.2.1
  obtain ⟨hJ, hLint, hnp, hL, hLnorm, hfixedAE, hfixedMem, hTint, hT, hTnorm⟩ :=
    child_past_budget_data hd hs0 hu hn hpTail htail
  have hpastFinite := publicWeak_unit_buffered_past_infty_finite hd hs0 hs1 hds
    hlambda hLambda K hK u hu pTail hpTail htail
  refine ⟨hLint, hL, hfixedAE, hfixedMem, hTint, hT, ?_⟩
  intro sigma hsigma0 hsigma1
  let Isigma : Set ℝ := Ioo (-(1 / 2 : ℝ) - sigma / 16)
    (-(1 / 2 : ℝ) + sigma / 16)
  let Bsigma : Set (Space d) := ball (0 : Space d) (sigma / 4)
  let Ssigma : Set (SpaceTime d) := Isigma ×ˢ Bsigma
  let F : ℝ := (eLpNorm u ∞ (volume.restrict Ssigma)).toReal
  have hSbuffer : Ssigma ⊆ Ioo (-3 / 4 : ℝ) (-1 / 4) ×ˢ
      ball (0 : Space d) (1 / 2) := by
    intro z hz
    refine ⟨⟨?_, ?_⟩, ball_subset_ball (by linarith only [hsigma1]) hz.2⟩
    · linarith only [hz.1.1, hsigma1]
    · linarith only [hz.1.2, hsigma1]
  have hFfinite : eLpNorm u ∞ (volume.restrict Ssigma) < ⊤ :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hSbuffer le_rfl)).trans_lt hpastFinite
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have habs : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Ssigma, |u z| ≤ F :=
    ae_abs_le_eLpNorm_top_toReal _ u hFfinite
  obtain ⟨hSp, hIsigmaJ⟩ := child_outer_buffers (d := d) hsigma1
  have hIsigma0 : Isigma ⊆ I0 := hIsigmaJ.trans hJ
  have hBsigma0 : Bsigma ⊆ B0 := ball_subset_ball (by linarith only [hsigma1])
  refine ⟨hFfinite, ?_⟩
  intro rho hrho hrs t₀ x R hR hx hIR hBR
  let IR : Set ℝ := backwardInterval s t₀ R
  let Qparent : Set (SpaceTime d) := IR ×ˢ ball x R
  let A : ℝ := ∫ z in Qparent, u z ^ 2
  let tailChild : ℝ → ℝ := fun t => (tail s (R / 2) x u t).toReal
  let Tc : ℝ := ∫ t in IR, tailChild t
  let delta : ℝ := (sigma - rho) / sigma
  let Qinner : Set (SpaceTime d) := backwardInterval s t₀ (R / 4) ×ˢ ball x (R / 4)
  have hIR0 : IR ⊆ I0 := hIR.trans hIsigma0
  have hIRJ : IR ⊆ J := hIR.trans hIsigmaJ
  have hRball : ball x R ⊆ ball x (16 * R / 7) :=
    ball_subset_ball (by linarith only [hR])
  have hQparentS : Qparent ⊆ Ssigma := Set.prod_mono hIR (hRball.trans hBR)
  have hQparentP : Qparent ⊆ Qp := hQparentS.trans hSp
  have hmassP : IR ×ˢ Bsigma ⊆ Qp := (Set.prod_mono hIR (Set.Subset.refl Bsigma)).trans hSp
  have hweakChild : IsWeakSolution s K IR (ball x (16 * R / 7)) u 0 :=
    IsWeakSolution.restrict s K _ _ _ _ u 0 hu isOpen_Ioo hIR0
      Metric.isOpen_ball (hBR.trans hBsigma0)
  have hnChild : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (IR ×ˢ (univ : Set (Space d))), 0 ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hIR0 (Set.Subset.refl _)) hn
  have htailChildOriginal : tailTimeNorm 2 I0 s (8 * R / 7) x u < ⊤ :=
    publicWeak_physical_tailTimeNorm_two_lt_top hd hs0 (-1) 1 (0 : Space d)
      (16 / 7) (by norm_num) K u 0 hu pTail hpTail
      (by simpa only [I0, show (16 / 7 : ℝ) / 2 = 8 / 7 by norm_num] using htail)
      x (8 * R / 7) (by positivity)
  have htailChild : tailTimeNorm 2 IR s (8 * R / 7) x u < ⊤ := by
    unfold tailTimeNorm at htailChildOriginal ⊢
    exact (eLpNorm_mono_measure _
      (Measure.restrict_mono hIR0 le_rfl)).trans_lt htailChildOriginal
  obtain ⟨hAint, hChildAE, hChildMem, hTcInt, hA, hTc, hlocal, hinnerFinite⟩ :=
    hphysical t₀ x R hR K hK u hweakChild hnChild 2 le_rfl htailChild
  have hAFL := child_square_integral_le hQparentP hAint hLint hnp hF
    (ae_restrict_of_ae_restrict_of_subset hQparentS habs)
  -- The mass in the buffered split stays inside Ssigma, hence inside Qp.
  have hmassNorm : eLpNorm u 1 (volume.restrict (IR ×ˢ Bsigma)) ≤ ENNReal.ofReal L := by
    rw [← hLnorm]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hmassP le_rfl)
  have hfixedNormIR : tailTimeNorm 1 IR s (1 / 8) (0 : Space d) u ≤ ENNReal.ofReal T := by
    rw [← hTnorm]
    unfold tailTimeNorm
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hIRJ le_rfl)
  have humIR : AEStronglyMeasurable u (volume.restrict (IR ×ˢ (univ : Set (Space d)))) :=
    hum.mono_measure (Measure.restrict_mono
      (Set.prod_mono hIR0 (Set.Subset.refl _)) le_rfl)
  have hsigmaPos : 0 < sigma := lt_of_lt_of_le (by norm_num) hsigma0
  have hdelta : 0 < delta := div_pos (sub_pos.mpr hrs) hsigmaPos
  have hdeltaEq : (sigma / 4 - rho / 4) / (sigma / 4) = delta := by
    dsimp only [delta]
    field_simp [hsigmaPos.ne']
  have hx0 : ‖x - (0 : Space d)‖ ≤ rho / 4 := by simpa only [sub_zero] using hx
  have hsplit := tailTimeNorm_one_le_buffered_center_split_add_jointL1
    s (R / 2) (1 / 8) (rho / 4) (sigma / 4)
    hs0 (by positivity) (by norm_num) (by linarith only [hrho])
    (by positivity) (by linarith only [hrs]) (by linarith only [hsigma0])
    IR measurableSet_Ioo (0 : Space d) x hx0 u humIR
  rw [hdeltaEq] at hsplit
  let af : ℝ := (R / 2) ^ (2 * s) * delta ^ (-((d : ℝ) + 2 * s)) * (1 / 8 : ℝ) ^ (-2 * s)
  let an : ℝ := (R / 2) ^ (-(d : ℝ))
  have haf : 0 ≤ af := by dsimp only [af]; positivity
  have han : 0 ≤ an := by dsimp only [an]; positivity
  have hsplitBound : tailTimeNorm 1 IR s (R / 2) x u ≤ ENNReal.ofReal (af * T + an * L) := by
    calc
      _ ≤ ENNReal.ofReal af * tailTimeNorm 1 IR s (1 / 8) (0 : Space d) u +
          ENNReal.ofReal an * eLpNorm u 1 (volume.restrict (IR ×ˢ Bsigma)) := hsplit
      _ ≤ ENNReal.ofReal af * ENNReal.ofReal T + ENNReal.ofReal an * ENNReal.ofReal L :=
        add_le_add (mul_le_mul_of_nonneg_left hfixedNormIR (by simp)) (mul_le_mul_of_nonneg_left
          hmassNorm (by simp))
      _ = _ := by rw [← ENNReal.ofReal_mul haf, ← ENNReal.ofReal_mul han,
        ← ENNReal.ofReal_add (mul_nonneg haf hT) (mul_nonneg han hL)]
  -- Only after actual extended AE finiteness AND real integrability from 757.
  have hTcNorm : tailTimeNorm 1 IR s (R / 2) x u = ENNReal.ofReal Tc := by
    rw [← tailTimeNorm_toReal_eq_of_ae_ne_top 1 IR s (R / 2) x u
      (hChildAE.mono fun _ ht => ht.ne)]
    exact child_nonneg_norm_one _ tailChild hTcInt
      (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have hTcBound : Tc ≤ af * T + an * L := by
    rw [hTcNorm] at hsplitBound
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ af * T + an * L)).mp hsplitBound
  have hscaledTail := child_scaled_tail_le d hR hTcBound
  let X : ℝ := R ^ (-((d : ℝ) + 2 * s) / 2) * Real.sqrt (F * L)
  let Y : ℝ := R ^ (-((d : ℝ) + 2 * s)) * L
  let Z : ℝ := delta ^ (-((d : ℝ) + 2 * s)) * T
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hroot : R ^ (-((d : ℝ) + 2 * s) / 2) * Real.sqrt A ≤ X :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAFL) (Real.rpow_nonneg hR.le _)
  have hbudget := child_local_budget_le hCphysical.le hcn hcf hX hY hZ hroot hscaledTail
  exact ⟨hAint, hChildAE, hChildMem, hTcInt, hA, hTc, hAFL, hTcBound,
    hlocal.trans (ENNReal.ofReal_le_ofReal hbudget), hinnerFinite⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
