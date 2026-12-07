/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalLevelData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalEnergyTailSections
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalCommutator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Shifted ball cutoffs and their physical energy identities on time subintervals. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped ENNReal Interval

theorem regional_level_cutoff_data
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set (Space d)} (hΩ : MeasurableSet Ω) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    {K : Kernel d} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f)
    (hzero : u =ᵐ[volume.restrict (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    let I := Ioo a b
    let N := Metric.ball x₀ R
    let E := Ω ∩ Metric.ball x₀ (7 * R / 8)
    let ξ := ballCutoff x₀ R hR
    let w : SpaceTime d → ℝ := fun z => ξ z.2 * (u z - κ)
    AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) ∧
    MemLp w 2 (volume.restrict (I ×ˢ E)) ∧
    (∫⁻ t in I, fractionalEnergy s E univ (fun x => w (t, x))) < ∞ ∧
    (∫⁻ t in I, weightedTailNorm s (fun x => w (t, x))) < ∞ ∧
    w ≤ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 ∧
    (∀ z, positivePart (w z) = ξ z.2 * levelPositivePart κ (u z)) ∧
    ∀ᵐ t ∂volume.restrict I, MemLocalEnergy s N N (fun x => u (t, x)) ∧
      AEMeasurable (fun x => u (t, x)) (volume.restrict Nᶜ) ∧
      weightedTailNorm s (fun x => u (t, x)) < ∞ := by
  intro I N E ξ w
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hsets : N \ (Ω ∩ N) = N \ Ω := by
    ext x
    simp only [Set.mem_sdiff, mem_inter_iff]
    tauto
  have hzeroRegional : u =ᵐ[volume.restrict (I ×ˢ (N \ (Ω ∩ N)))] 0 := by
    rwa [hsets]
  have regional := publicWeak_localZero_regionalData hd hs0 a b K (Ω ∩ N) N u f
    hu hN hzeroRegional
  have hum := hu.2.2.2.1
  have htail := hu.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hwMeas, hwL2, hwEnergy, hwTail, hwExterior, hpos⟩ :=
    ballCutoff_level_physicalData_exactRadius hd hs0 hs1 a b Ω hΩ x₀ R hR u hum
      regional.1 regional.2.1 htail hzero κ hκ
  have hwL2E := hwL2.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ E)) le_rfl)
  refine ⟨hwMeas, hwL2E, ?_, hwTail, hwExterior, hpos, ?_⟩
  · exact (lintegral_mono fun t => fractionalEnergy_mono s (fun x => w (t, x))
      (subset_univ E) Subset.rfl).trans_lt hwEnergy
  · exact localZero_regionalEnergy_tail_ae s I N N N Ω hN hN Subset.rfl inter_subset_right
      u hum regional.1 regional.2.1 htail hzero

theorem regional_level_form_at
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    {E : Set (Space d)} (hE : MeasurableSet E) (hEB : E ⊆ Metric.ball x₀ (7 * R / 8))
    (u : SpaceTime d → ℝ) (κ : ℝ) (v : HsZero d s E)
    (hLocal : MemLocalEnergy s (Metric.ball x₀ R) (Metric.ball x₀ R) (fun x => u (t, x)))
    (hExt : AEMeasurable (fun x => u (t, x)) (volume.restrict (Metric.ball x₀ R)ᶜ))
    (hTail : weightedTailNorm s (fun x => u (t, x)) < ∞) {near far constant : ℝ} :
    let N := Metric.ball x₀ R
    let ξ := ballCutoff x₀ R hR
    let w : Space d → ℝ := fun x => ξ x * (u (t, x) - κ)
    let g : Space d → ℝ := fun x => ξ x * (0 - κ)
    (energyTestRep v =ᵐ[volume] fun x => positivePart (w x)) →
    (∀ x, positivePart (w x) = ξ x * levelPositivePart κ (u (t, x))) →
    near = localInteractionPair K t N N (fun x => ξ x * u (t, x)) (energyTestRep v) -
      localInteractionPair K t N N (fun x => u (t, x)) (fun x => ξ x * energyTestRep v x) →
    far = (∫ x in E, separatedTailSource K N ξ u t x * energyTestRep v x) →
    constant = energyForm K t g (Hs.toL2 s (v : Hs d s)) →
    energyForm K t w (fun x => positivePart (w x)) =
      ((energyForm K t (fun x => u (t, x)) (fun x => ξ x ^ 2 * levelPositivePart κ (u (t, x))) +
        near) + constant) + far := by
  intro N ξ w g hTest hPos hNear hFar hConstant
  obtain ⟨hRep, hHs, _⟩ := energyTestRep_spec hE v
  have hξu : MemHs s (fun x => ξ x * u (t, x)) :=
    MemLocalEnergy.mul_cutoff_memHs_exactRadius hd hs0 hs1 x₀ R hR hLocal
  have hg : MemHs s g := by
    have hgEq : g = (0 - κ) • ξ := by
      funext x
      exact mul_comm (ξ x) (0 - κ)
    rw [hgEq]
    exact (ballCutoff_memHs hd s hs0 hs1 x₀ R hR).smul s (0 - κ)
  have hsum : w =ᵐ[volume] (fun x => ξ x * u (t, x) + g x) :=
    Eventually.of_forall fun x => by dsimp [w, g]; ring
  have hform := energyForm_congr_ae K t hsum hTest.symm
  have hadd := energyForm_add_left hd hK hlambda hLambda t
    (fun x => ξ x * u (t, x)) g (energyTestRep v) hξu hg hHs
  have hcomm := (ballCutoff_energy_commutator_exactRadius hd hs0 hs1 hK
    hlambda hLambda t x₀ R hR E hE hEB (fun x => u (t, x)) hLocal hExt hTail v).2.2.2
  have hWeighted : (fun x => ξ x * energyTestRep v x) =ᵐ[volume]
      (fun x => ξ x ^ 2 * levelPositivePart κ (u (t, x))) := by
    filter_upwards [hTest] with x hx
    rw [hx, hPos]
    ring
  have hRaw : energyForm K t (fun x => u (t, x)) (fun x => ξ x * energyTestRep v x) =
      energyForm K t (fun x => u (t, x)) (fun x => ξ x ^ 2 * levelPositivePart κ (u (t, x))) :=
    energyForm_congr_ae K t Filter.EventuallyEq.rfl hWeighted
  have hG : energyForm K t g (energyTestRep v) = energyForm K t g (Hs.toL2 s (v : Hs d s)) :=
    energyForm_congr_ae K t Filter.EventuallyEq.rfl hRep
  change far = ∫ x in E, ξ x * (∫ y in Nᶜ, u (t, y) * (K t x y).toReal) * energyTestRep v x at hFar
  change energyForm K t (fun x => ξ x * u (t, x) + g x) (energyTestRep v) =
    energyForm K t (fun x => ξ x * u (t, x)) (energyTestRep v) +
      energyForm K t g (energyTestRep v) at hadd
  change energyForm K t (fun x => ξ x * u (t, x)) (energyTestRep v) -
    energyForm K t (fun x => u (t, x)) (fun x => ξ x * energyTestRep v x) =
      (localInteractionPair K t N N (fun x => ξ x * u (t, x)) (energyTestRep v) -
        localInteractionPair K t N N (fun x => u (t, x)) (fun x => ξ x * energyTestRep v x)) +
      ∫ x in E, ξ x * (∫ y in Nᶜ, u (t, y) * (K t x y).toReal) * energyTestRep v x at hcomm
  rw [← hNear, ← hFar] at hcomm
  linarith only [hform, hadd, hcomm, hRaw, hG, hConstant]

theorem regional_level_raw_integrable {a b : ℝ} {raw form near shift far : ℝ → ℝ}
    (hForm : Integrable form (volume.restrict (Ioo a b)))
    (hNear : Integrable near (volume.restrict (Ioo a b)))
    (hShift : Integrable shift (volume.restrict (Ioo a b)))
    (hFar : Integrable far (volume.restrict (Ioo a b)))
    (hAE : form =ᵐ[volume.restrict (Ioo a b)] fun t => ((raw t + near t) + shift t) + far t) :
    Integrable raw (volume.restrict (Ioo a b)) := by
  apply (((hForm.sub hNear).sub hShift).sub hFar).congr
  filter_upwards [hAE] with t ht
  change ((form t - near t) - shift t) - far t = raw t
  linarith only [ht]

theorem regional_level_cancel_interval {a b c e potential source : ℝ}
    (hc : a ≤ c) (he : e ≤ b) (hce : c ≤ e) {raw form near shift far dual farDual : ℝ → ℝ}
    (hRaw : Integrable raw (volume.restrict (Ioo a b)))
    (hNear : Integrable near (volume.restrict (Ioo a b)))
    (hShift : Integrable shift (volume.restrict (Ioo a b)))
    (hFar : Integrable far (volume.restrict (Ioo a b)))
    (hForm : form =ᵐ[volume.restrict (Ioo a b)] fun t => ((raw t + near t) + shift t) + far t)
    (hDual : dual =ᵐ[volume.restrict (Ioo a b)] fun t => near t + shift t)
    (hFarDual : farDual =ᵐ[volume.restrict (Ioo a b)] far)
    (hBalance : potential + (∫ t in c..e, form t) =
      (∫ t in c..e, dual t) + (∫ t in c..e, farDual t) + source) :
    potential + (∫ t in c..e, raw t) = source := by
  have hSub : Ioo c e ⊆ Ioo a b := Ioo_subset_Ioo hc he
  have hμ := Measure.restrict_mono (μ := (volume : Measure ℝ)) hSub le_rfl
  have intOn {f : ℝ → ℝ} (hf : Integrable f (volume.restrict (Ioo a b))) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).mpr (hf.mono_measure hμ)
  have intEq {f g : ℝ → ℝ} (h : f =ᵐ[volume.restrict (Ioo a b)] g) :
      (∫ t in c..e, f t) = ∫ t in c..e, g t := by
    simp only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (ae_mono hμ h)
  have hform := intEq hForm
  have hdual := intEq hDual
  rw [intervalIntegral.integral_add (((intOn hRaw).add (intOn hNear)).add (intOn hShift))
    (intOn hFar), intervalIntegral.integral_add ((intOn hRaw).add (intOn hNear)) (intOn hShift),
    intervalIntegral.integral_add (intOn hRaw) (intOn hNear)] at hform
  rw [intervalIntegral.integral_add (intOn hNear) (intOn hShift)] at hdual
  linarith only [hBalance, hform, hdual, intEq hFarDual]

theorem regional_level_time_parent {a b R s : ℝ} (hab : a < b) (hs : 0 < s) :
    ∃ S : ℝ, 0 < S ∧ R ≤ S ∧ Ioo a b ⊆ Ioo (b - S ^ (2 * s)) b := by
  let ρ := (b - a) ^ ((2 * s)⁻¹)
  let S := max R ρ
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (sub_pos.mpr hab) _
  have hExp : 2 * s ≠ 0 := (mul_pos zero_lt_two hs).ne'
  have hLength : b - a ≤ S ^ (2 * s) := by
    calc
      _ = ρ ^ (2 * s) := by
        dsimp [ρ]
        rw [← Real.rpow_mul (sub_nonneg.mpr hab.le), inv_mul_cancel₀ hExp, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow hρ.le (le_max_right _ _) (by positivity)
  exact ⟨S, hρ.trans_le (le_max_right _ _), le_max_left _ _,
    Ioo_subset_Ioo (by linarith only [hLength]) le_rfl⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
