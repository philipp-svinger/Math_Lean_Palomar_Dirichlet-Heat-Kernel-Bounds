/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceCutoffLevelBalance
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ShortJumpCutoffCoercivity
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ShortJumpLevelFar
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.PositiveLevelTimeBudget
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundedLipschitzMultiplier
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.SliceMassNorms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms

/-! Local cutoff energy for the actual finite-range evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal NNReal

private theorem cutoff_energy_aemeasurable {d : ℕ} (s : ℝ) (I : Set ℝ)
    (q : SpaceTime d → ℝ) (hq : AEStronglyMeasurable q (volume.restrict (I ×ˢ univ))) :
    AEMeasurable (fun t => fractionalEnergy s univ univ (fun x => q (t, x)))
      (volume.restrict I) := by
  let v := hq.mk q
  have hv : Measurable v := hq.measurable_mk
  have hSections : ∀ᵐ t ∂volume.restrict I,
      (fun x => q (t, x)) =ᵐ[volume] (fun x => v (t, x)) := by
    simpa only [Measure.restrict_univ, EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hq.ae_eq_mk
  have hvE : Measurable (fun t => fractionalEnergy s univ univ (fun x => v (t, x))) := by
    unfold fractionalEnergy
    have hMeas : Measurable (fun z : ℝ × Space d × Space d =>
        ENNReal.ofReal ((v (z.1, z.2.1) - v (z.1, z.2.2)) ^ 2 /
          ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by fun_prop
    exact hMeas.lintegral_prod_right
  apply hvE.aemeasurable.congr
  filter_upwards [hSections] with t ht
  exact fractionalEnergy_congr_ae s univ univ ht.symm

private theorem cutoff_mixed_norm_sq_le
    {d : ℕ} {I : Set ℝ} {q : SpaceTime d → ℝ}
    (hq : AEStronglyMeasurable q (volume.restrict (I ×ˢ univ)))
    (hLp : ∀ᵐ t ∂volume.restrict I, MemLp (fun x => q (t, x)) 2 volume)
    {B : ℝ} (hB : 0 ≤ B)
    (hSq : ∀ᵐ t ∂volume.restrict I, (∫ x, q (t, x) ^ 2) ≤ B) :
    mixedLpNorm ∞ 2 I univ q ^ 2 ≤ ENNReal.ofReal B := by
  let qₘ := hq.mk q
  have hEq : ∀ᵐ t ∂volume.restrict I,
      (fun x => q (t, x)) =ᵐ[volume] fun x => qₘ (t, x) := by
    simpa only [Measure.restrict_univ, EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hq.ae_eq_mk
  have hLpₘ : ∀ᵐ t ∂volume.restrict I, MemLp (fun x => qₘ (t, x)) 2 volume := by
    filter_upwards [hLp, hEq] with t ht heq
    exact ht.ae_eq heq
  have hSqₘ : ∀ᵐ t ∂volume.restrict I, (∫ x, qₘ (t, x) ^ 2) ≤ B := by
    filter_upwards [hSq, hEq] with t ht heq
    exact (integral_congr_ae (heq.symm.fun_comp fun v : ℝ => v ^ 2)).trans_le ht
  rw [mixedLpNorm_congr_ae ∞ 2 I univ hq.ae_eq_mk]
  exact (Interior.mixedLpNorm_top_two_sq_le_of_ae_slice_mass_le I qₘ hq.measurable_mk
    hLpₘ hB hSqₘ).2

private theorem cutoff_lintegral_le_of_integral_toReal_le
    {μ : Measure ℝ} {G : ℝ → ℝ≥0∞} {B : ℝ}
    (hG : ∀ᵐ t ∂μ, G t < ∞) (hInt : Integrable (fun t => (G t).toReal) μ)
    (hBound : (∫ t, (G t).toReal ∂μ) ≤ B) : (∫⁻ t, G t ∂μ) ≤ ENNReal.ofReal B := by
  have hEq : G =ᵐ[μ] fun t => ENNReal.ofReal (G t).toReal :=
    hG.mono fun t ht => (ENNReal.ofReal_toReal ht.ne).symm
  rw [lintegral_congr_ae hEq, ← ofReal_integral_eq_lintegral_ofReal hInt
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  exact ENNReal.ofReal_le_ofReal hBound

private theorem cutoff_potential_eq_square_mass
    {d : ℕ} {E : Set (Space d)} {v : Space d → ℝ} {H : Lp ℝ 2 (volume.restrict E)}
    (hOutside : ∀ x ∉ E, v x = 0)
    (hH : (positivePartL2 H : Space d → ℝ) =ᵐ[volume.restrict E] v) :
    (∫ x, v x ^ 2) = 2 * positivePartPotential H := by
  calc
    _ = ∫ x in E, v x ^ 2 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by simp only [hOutside x hx, zero_pow (by decide : 2 ≠ 0)])).symm
    _ = ∫ x in E, (positivePartL2 H x) ^ 2 :=
      integral_congr_ae (hH.symm.fun_comp fun v : ℝ => v ^ 2)
    _ = _ := by rw [← l2_norm_sq_eq_integral_sq]; unfold positivePartPotential; ring

/-- The canonical short-jump evolution has a cutoff Caccioppoli estimate
on every nested physical cylinder of radius at most half the truncation.
The only distant input is the actual local L² mass in the doubled
truncation ball. -/
theorem shortJump_local_cutoff_energy_evolution_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C Cfar : ℝ, 0 < C ∧ 0 < Cfar ∧
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
        (ρ : ℝ) (hρ : 0 < ρ) (a b : ℝ), a < b →
      ∀ f : Lp ℝ 2 (volume : Measure (Space d)),
      let T := wholeSpaceEnergyTriple hd s hs hs₁
      let A := jumpTruncatedForm hd hs hs₁ hK hlower hupper hρ
      let Kρ := jumpTruncatedKernel K ρ
      ∃ (u : SpaceTime d → ℝ) (H : ℝ → Lp ℝ 2 (volume : Measure (Space d))),
        (∀ D : Set (Space d), IsOpen D → Bornology.IsBounded D →
          IsWeakSolution s Kρ (Ioo a b) D u 0) ∧
        ContinuousOn H (Icc a b) ∧
        (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 volume,
          hm.toLp (fun x => u (t, x)) = H t) ∧
        (∀ t, ∀ ht : t ∈ Icc a b, H t = evolution T A a t ht.1 f) ∧
        ∀ (x₀ : Space d) (r R : ℝ), 0 < r → r < R → R ≤ ρ / 2 →
          let aR := b - R ^ (2 * s)
          let ar := b - r ^ (2 * s)
          let I := Ioo aR b
          let J := Ioo ar b
          let N := ball x₀ R
          a ≤ aR →
          ∀ M : ℝ, 0 ≤ M →
          (∀ᵐ t ∂volume.restrict I,
            Real.sqrt (∫ x in ball x₀ (2 * ρ), u (t, x) ^ 2) ≤ M) →
          ∀ k : ℝ, 0 ≤ k →
          let w (z : SpaceTime d) := levelPositivePart k (u z)
          let B := (1 / (2 * (ar - aR)) + C * (R - r) ^ (-2 * s)) *
              (∫ z in I ×ˢ N, w z ^ 2) +
            Cfar * (R - r) ^ (-((d : ℝ) + 2 * s)) * ρ ^ ((d : ℝ) / 2) * M *
              ∫ z in I ×ˢ N, w z
          ∃ ξ : Space d → ℝ,
            (∀ x ∈ ball x₀ r, ξ x = 1) ∧
            let q (z : SpaceTime d) := ξ z.2 * w z
            AEStronglyMeasurable q (volume.restrict (J ×ˢ univ)) ∧
            0 ≤ B ∧
            mixedLpNorm ∞ 2 J univ q ^ 2 +
                (∫⁻ t in J, fractionalEnergy s univ univ (fun x => q (t, x))) ≤
              ENNReal.ofReal ((2 + (lower / 2)⁻¹) * B) := by
  obtain ⟨C₀, hC₀, hCutoffs⟩ := exists_nested_ball_cutoff (d := d)
  let Cχ := 2 * C₀
  have hCχ : 0 < Cχ := mul_pos zero_lt_two hC₀
  obtain ⟨C, hC, hCoercive⟩ :=
    shortJump_positiveLevel_cutoff_coercivity_of_far_exists hd hs hs₁ hlower hupper Cχ hCχ.le
  let p : ℝ := (d : ℝ) + 2 * s
  let Cfar := shortJumpLocalTailConstant d * upper * (1 / 2 : ℝ) ^ (-p)
  have hUpper : 0 < upper := hlower.trans_le hupper
  have hCfar : 0 < Cfar := mul_pos
    (mul_pos (shortJumpLocalTailConstant_pos hd) hUpper)
      (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨C, Cfar, hC, hCfar, ?_⟩
  intro K hK ρ hρ a b hab f T A Kρ
  obtain ⟨u, H, hWeak, hH, hSec, hEvo, hMem, hCut⟩ :=
    wholeSpace_evolution_cutoff_level_balances_exist hd hs hs₁ hab Kρ hUpper.le
      (jumpTruncatedKernel_measurable hK ρ)
      (fun t _ _ hxy => jumpTruncatedKernel_upper hK ρ t hxy)
      A (jumpTruncatedForm_apply hd hs hs₁ hK hlower hupper hρ) f
  refine ⟨u, H, hWeak, hH, hSec, hEvo, ?_⟩
  intro x₀ r R hr hrR hRρ aR ar I J N haR M hM hMass k hk w B
  have hR : 0 < R := hr.trans hrR
  have hgap : 0 < R - r := sub_pos.mpr hrR
  let m₀ := (r + R) / 2
  let m₁ := (m₀ + R) / 2
  let g := (R - r) / 2
  have hg : 0 < g := half_pos hgap
  have hmEq : R - g = m₀ := by dsimp only [g, m₀]; ring
  have hm₀ : r < m₀ := by dsimp only [m₀]; linarith only [hrR]
  have hm₁ : m₀ < m₁ := by dsimp only [m₁, m₀]; linarith only [hrR]
  have hMR : m₁ < R := by dsimp only [m₁, m₀]; linarith only [hrR]
  obtain ⟨ξ, hSmooth, hRange, hOne, _, hSupport, hLip⟩ :=
    hCutoffs x₀ r m₀ hr.le hm₀
  have hLipEq : C₀ / (m₀ - r) = Cχ / (R - r) := by
    rw [show m₀ - r = (R - r) / 2 by dsimp only [m₀]; ring, div_div_eq_mul_div]
    dsimp only [Cχ]
    rw [mul_comm C₀ 2]
  have hLip' : LipschitzWith (Real.toNNReal (Cχ / (R - r))) ξ := hLipEq ▸ hLip
  let E := ball x₀ m₁
  let q (z : SpaceTime d) := ξ z.2 * w z
  let F (t : ℝ) := energyForm Kρ t (fun x => u (t, x)) (fun x => ξ x ^ 2 * w (t, x))
  let G (t : ℝ) := (fractionalEnergy s univ univ (fun x => q (t, x))).toReal
  let A₁ := C * (R - r) ^ (-2 * s)
  let B₁ := Cfar * (R - r) ^ (-p) * ρ ^ ((d : ℝ) / 2) * M
  have hA₁ : 0 ≤ A₁ := mul_nonneg hC.le (Real.rpow_nonneg hgap.le _)
  have hB₁ : 0 ≤ B₁ := mul_nonneg (mul_nonneg (mul_nonneg hCfar.le
    (Real.rpow_nonneg hgap.le _)) (Real.rpow_nonneg hρ.le _)) hM
  obtain ⟨h, P, hh, _, hPositive, hP, hF, hBalance⟩ :=
    hCut x₀ m₀ m₁ R (hr.trans hm₀) hm₁ hMR ξ hSmooth hRange hSupport _ hLip' k hk
  have hTimes : aR < ar :=
    sub_lt_sub_left (Real.rpow_lt_rpow hr.le hrR (by positivity : 0 < 2 * s)) _
  have harb : ar < b := sub_lt_self _ (Real.rpow_pos_of_pos hr _)
  have hI : I ⊆ Ioo a b := Ioo_subset_Ioo haR le_rfl
  have hJI : J ⊆ I := Ioo_subset_Ioo hTimes.le le_rfl
  have hClosed : Icc aR b ⊆ Icc a b := Icc_subset_Icc haR le_rfl
  have hEN : E ⊆ N := ball_subset_ball hMR.le
  have hU := hWeak N isOpen_ball isBounded_ball
  have hZero : u =ᵐ[volume.restrict (Ioo a b ×ˢ (N \ N))] 0 := by
    simp only [Set.sdiff_self, prod_empty, Measure.restrict_empty, ae_zero]
    exact eventually_bot
  have hL2 : MemLp u 2 (volume.restrict (I ×ˢ N)) :=
    (publicWeak_localZero_regionalData hd hs a b Kρ N N u 0 hU
      measurableSet_ball hZero).1.mono_measure
      (Measure.restrict_mono_set _ (Set.prod_mono hI Subset.rfl))
  have hξBound (x : Space d) : |ξ x| ≤ 1 := by
    rw [abs_of_nonneg (hRange x).1]
    exact (hRange x).2
  have hAE : ∀ᵐ t ∂volume.restrict I, MemHs s (fun x => u (t, x)) :=
    ae_restrict_of_ae_restrict_of_subset hI hMem
  have hCutoffHs : ∀ᵐ t ∂volume.restrict I, MemHs s (fun x => q (t, x)) :=
    hAE.mono fun t ht =>
      (MemHs.mul_boundedLipschitz hd hs hs₁ hξBound hLip' (ht.levelPositivePart s hk)).1
  have hCoef : g ^ (-p) = (1 / 2 : ℝ) ^ (-p) * (R - r) ^ (-p) := by
    change ((R - r) / 2) ^ (-p) = _
    rw [show (R - r) / 2 = (1 / 2 : ℝ) * (R - r) by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hgap.le]
  have hPoint : ∀ᵐ t ∂volume.restrict I, (lower / 2) * G t ≤
      F t + A₁ * (∫ x in N, w (t, x) ^ 2) + B₁ * ∫ x in N, w (t, x) := by
    filter_upwards [hAE, hMass, hCutoffHs] with t ht hp hq
    have hTest : MemHs s (fun x => ξ x ^ 2 * w (t, x)) := by
      simpa only [q, pow_two, mul_assoc] using
        (MemHs.mul_boundedLipschitz hd hs hs₁ hξBound hLip' hq).1
    have hForm := shortJump_integrand_integrable_of_memHs hd hK hlower hupper ρ t ht hTest
    have hS : Function.support ξ ⊆ ball x₀ (R - g) := by
      rw [hmEq]
      exact (subset_tsupport ξ).trans hSupport
    have hFar := shortJump_positiveLevel_far_cutoff_integral_bound
      hd hs hK hlower hupper x₀ hρ hg (hmEq.symm ▸ (hr.trans hm₀)) hRρ
      (fun x => u (t, x)) ht.1 k hk ξ hRange hS t hForm
    have hFar' : -(B₁ * ∫ x in N, w (t, x)) ≤
        ∫ z in N ×ˢ Nᶜ, energyIntegrand Kρ t (fun x => u (t, x))
          (fun x => ξ x ^ 2 * w (t, x)) z := by
      refine le_trans ?_ hFar
      have hP : 0 ≤ shortJumpLocalTailConstant d * upper * g ^ (-p) * ρ ^ ((d : ℝ) / 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (shortJumpLocalTailConstant_pos hd).le hUpper.le)
          (Real.rpow_nonneg hg.le _)) (Real.rpow_nonneg hρ.le _)
      have hL : 0 ≤ ∫ x in N, w (t, x) :=
        integral_nonneg fun _ => le_max_right _ _
      have hScale :
          shortJumpLocalTailConstant d * upper * g ^ (-p) * ρ ^ ((d : ℝ) / 2) * M = B₁ := by
        rw [hCoef]
        dsimp only [B₁, Cfar]
        ring
      have h := mul_le_mul_of_nonneg_left hp hP
      rw [hScale] at h
      simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right h hL)
    exact hCoercive x₀ r R ρ hrR hRρ K hK t (fun x => u (t, x)) ht k hk ξ
      hRange hSupport hLip' B₁ hFar'
  have hQmeas : AEStronglyMeasurable q (volume.restrict (I ×ˢ univ)) :=
    hP.1.mono_measure (Measure.restrict_mono_set _ (Set.prod_mono hI Subset.rfl))
  have hQE := cutoff_energy_aemeasurable s I q hQmeas
  obtain ⟨hGInt, hBudget⟩ := positive_level_time_budget hTimes harb.le x₀ R E hEN
    u k hk hL2 ξ hRange h (hh.mono hClosed)
    (ae_restrict_of_ae_restrict_of_subset hI hPositive)
    F (hF.mono_measure (Measure.restrict_mono_set _ hI)) (half_pos hlower) hA₁ hB₁
    hQE.ennreal_toReal hPoint
    (fun a' b' ha' hab' hb' => hBalance a' b' (haR.trans ha') hab' hb')
  have hLate (t : ℝ) (ht : t ∈ Icc ar b) :
      positivePartPotential (h t) + (lower / 2) * (∫ z in Ioo ar t, G z) ≤ B :=
    hBudget t ht
  have hGReal : (∫ t in J, G t) ≤ B / (lower / 2) := by
    apply (le_div_iff₀ (half_pos hlower)).mpr
    have ht := hLate b ⟨harb.le, le_rfl⟩
    have hP0 : 0 ≤ positivePartPotential (h b) := by unfold positivePartPotential; positivity
    linarith only [ht, hP0]
  have hGlobal : (∫⁻ t in J, fractionalEnergy s univ univ (fun x => q (t, x))) ≤
      ENNReal.ofReal (B / (lower / 2)) := by
    have hFin := (ae_restrict_of_ae_restrict_of_subset hJI hCutoffHs).mono fun _ ht => ht.2
    exact cutoff_lintegral_le_of_integral_toReal_le hFin
      (hGInt.mono_measure (Measure.restrict_mono_set (volume : Measure ℝ) hJI)) hGReal
  have hOutside (z : SpaceTime d) (hz : z.2 ∉ E) : q z = 0 := by
    have hx : ξ z.2 = 0 := by
      apply Function.notMem_support.mp
      intro hp
      exact hz (ball_subset_ball hm₁.le (hSupport (subset_tsupport ξ hp)))
    simp only [q, hx, zero_mul]
  have hSquareBudget : ∀ᵐ t ∂volume.restrict J, (∫ x, q (t, x) ^ 2) ≤ 2 * B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset (hJI.trans hI) hPositive] with t ht hPos
    have hSquare := cutoff_potential_eq_square_mass (fun x hx => hOutside (t, x) hx) hPos
    have htBound := hLate t (Ioo_subset_Icc_self ht)
    have hNonneg : 0 ≤ ∫ z in Ioo ar t, G z := integral_nonneg fun _ => ENNReal.toReal_nonneg
    rw [hSquare]
    linarith only [htBound, mul_nonneg (half_pos hlower).le hNonneg]
  have hB : 0 ≤ B := by
    have hG₀ : 0 ≤ ∫ t in J, G t := integral_nonneg fun _ => ENNReal.toReal_nonneg
    simpa only [zero_mul] using (le_div_iff₀ (half_pos hlower)).mp (hG₀.trans hGReal)
  have hMeasJ : AEStronglyMeasurable q (volume.restrict (J ×ˢ univ)) :=
    hQmeas.mono_measure (Measure.restrict_mono_set _ (prod_mono_left hJI))
  have hNormSq := cutoff_mixed_norm_sq_le hMeasJ
    ((ae_restrict_of_ae_restrict_of_subset hJI hCutoffHs).mono fun _ ht => ht.1)
    (mul_nonneg zero_le_two hB) hSquareBudget
  refine ⟨ξ, fun x hx => hOne x (ball_subset_closedBall hx), hMeasJ, hB, ?_⟩
  calc
    _ ≤ ENNReal.ofReal (2 * B) + ENNReal.ofReal (B / (lower / 2)) :=
      add_le_add hNormSq hGlobal
    _ = ENNReal.ofReal ((2 + (lower / 2)⁻¹) * B) := by
      rw [← ENNReal.ofReal_add (mul_nonneg zero_le_two hB) (div_nonneg hB (half_pos hlower).le)]
      congr 1
      ring

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
