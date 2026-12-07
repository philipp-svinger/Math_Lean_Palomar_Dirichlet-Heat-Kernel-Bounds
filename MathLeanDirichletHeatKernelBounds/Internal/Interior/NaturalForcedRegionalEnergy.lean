/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffCaccioppoli
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.LocalOrdinaryTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormRestriction
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ForcedRegionalEnergySupport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local boundedness and the original extended infinity tail give actual
regional energy on a physical child cylinder, retaining its radius powers. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
open scoped ENNReal

private theorem naturalForced_parent_tail
    {d : ℕ} (hd : 0 < d) {s t₀ R M : ℝ} (hs0 : 0 < s) (hR : 0 < R) (hRsmall : R ≤ 1 / 8)
    {x₀ : Space d} (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 4))
    (hM : 0 ≤ M) (u : SpaceTime d → ℝ) :
    let I₀ := Ioo (-1 : ℝ) 0
    let I₄ := Ioo (t₀ - (4 * R) ^ (2 * s)) t₀
    let B₀ := ball (0 : Space d) 1
    let Sorig := tailTimeNorm ∞ I₀ s 1 (0 : Space d) u
    let H := M + Sorig.toReal
    let Crad := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
    let Ktail := (2 : ℝ) ^ ((d : ℝ) + 2 * s)
    let Ct := Crad + Ktail
    I₄ ⊆ I₀ → Sorig < ∞ →
    AEStronglyMeasurable u (volume.restrict (I₄ ×ˢ univ)) →
    (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I₄ ×ˢ B₀), |u z| ≤ M) →
    MemLp (fun t => (tail s (2 * R) x₀ u t).toReal) 2 (volume.restrict I₄) ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I₄,
        |(tail s (2 * R) x₀ u t).toReal| ≤ Ct * H) := by
  intro I₀ I₄ B₀ Sorig H Crad Ktail Ct hI₄sub hSorig huMeas₄ hlocal₄
  let μI₄ := (volume : Measure ℝ).restrict I₄
  have hCrad : 0 ≤ Crad := (tail_radial_coefficient_pos hd hs0).le
  have hKtail : 0 < Ktail := Real.rpow_pos_of_pos (by norm_num) _
  have hSnonneg : 0 ≤ Sorig.toReal := ENNReal.toReal_nonneg
  have hS₄le : tailTimeNorm ∞ I₄ s 1 (0 : Space d) u ≤ Sorig := by
    change eLpNorm (fun t => tail s 1 (0 : Space d) u t) ∞ (volume.restrict I₄) ≤
      eLpNorm (fun t => tail s 1 (0 : Space d) u t) ∞ (volume.restrict I₀)
    exact eLpNorm_mono_measure (fun t => tail s 1 (0 : Space d) u t)
      (Measure.restrict_mono_set _ hI₄sub)
  have hS₄finite : tailTimeNorm ∞ I₄ s 1 (0 : Space d) u < ∞ :=
    lt_of_le_of_lt hS₄le hSorig
  have hS₄real : (tailTimeNorm ∞ I₄ s 1 (0 : Space d) u).toReal ≤
      Sorig.toReal := ENNReal.toReal_mono hSorig.ne hS₄le
  have hx₀half : x₀ ∈ Metric.ball (0 : Space d) (1 / 2) := by
    exact Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hx₀) (by norm_num))
  obtain ⟨hTailBound, hTailFinite, hTailLp⟩ :=
    local_ordinaryTail_time_bound_memLp_two_of_original_infinityTail hd hs0
      (t₀ - (4 * R) ^ (2 * s)) t₀ x₀ hx₀half
      (2 * R) (by linarith only [hR]) (by linarith only [hRsmall]) M hM
      u huMeas₄ hlocal₄ hS₄finite
  have hTailHeight :
      Crad * M + Ktail * (tailTimeNorm ∞ I₄ s 1 (0 : Space d) u).toReal ≤
        Ct * H := by
    calc
      _ ≤ Crad * M + Ktail * Sorig.toReal :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hS₄real hKtail.le)
      _ ≤ Ct * H := by
        dsimp [Ct, H]
        nlinarith only [mul_nonneg hCrad hSnonneg,
          mul_nonneg hKtail.le hM]
  have hTailReal : ∀ᵐ t ∂μI₄,
      |(tail s (2 * R) x₀ u t).toReal| ≤ Ct * H := by
    filter_upwards [hTailBound, hTailFinite] with t ht _htfin
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    have hheightNonneg : 0 ≤ Crad * M +
        Ktail * (tailTimeNorm ∞ I₄ s 1 (0 : Space d) u).toReal :=
      add_nonneg (mul_nonneg hCrad hM) (mul_nonneg hKtail.le ENNReal.toReal_nonneg)
    have ht' := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    have htReal : (tail s (2 * R) x₀ u t).toReal ≤
        Crad * M + Ktail * (tailTimeNorm ∞ I₄ s 1 (0 : Space d) u).toReal := by
      change (tail s (2 * R) x₀ u t).toReal ≤
        (ENNReal.ofReal (Crad * M + Ktail *
          (tailTimeNorm ∞ I₄ s 1 (0 : Space d) u).toReal)).toReal at ht'
      simpa only [ENNReal.toReal_ofReal hheightNonneg] using ht'
    exact htReal.trans hTailHeight
  exact ⟨hTailLp, hTailReal⟩

/-- Local boundedness on the original unit cylinder, its original finite
extended infinity-tail, and the original finite mixed source norm give an
actual physical-scale regional-energy estimate. All response estimates are
derived inside the proof, on the parent cylinder of radius `4 * R`. -/
theorem publicWeak_actual_natural_forced_regional_energy
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ),
        t₀ ∈ Ioo (-(1 / 2 : ℝ)) 0 →
        x₀ ∈ Metric.ball (0 : Space d) (1 / 4) →
        0 < R → R ≤ 1 / 8 → (4 * R) ^ (2 * s) ≤ 1 / 2 →
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo (-1 : ℝ) 0) (Metric.ball (0 : Space d) 1) u f →
        mixedLpNorm q r (Ioo (-1 : ℝ) 0) (Metric.ball (0 : Space d) 1) f < ∞ →
      ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1), |u z| ≤ M) →
        tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u < ∞ →
        (∫⁻ t in Ioo (t₀ - R ^ (2 * s)) t₀,
          fractionalEnergy s (Metric.ball x₀ (2 * R))
            (Metric.ball x₀ (2 * R)) (fun x => u (t, x))) ≤
        ENNReal.ofReal (C * (R ^ (d : ℝ) * (M +
          (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u).toReal) ^ 2 +
          R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
            4 * s * invExponent q) *
            (mixedLpNorm q r (Ioo (-1 : ℝ) 0)
              (Metric.ball (0 : Space d) 1) f).toReal ^ 2)) := by
  obtain ⟨Cc, hCc, hcacc⟩ :=
    publicWeak_mixed_ballCutoff_caccioppoli_sq_finiteTail hd hs0 hs1
      hds lambda Lambda hlambda hLambda hq hr hgap
  let Crad : ℝ := (d : ℝ) *
    (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) / (2 * s)
  let Ktail : ℝ := (2 : ℝ) ^ ((d : ℝ) + 2 * s)
  let Ct : ℝ := Crad + Ktail
  have hCrad : 0 ≤ Crad := (tail_radial_coefficient_pos hd hs0).le
  have hKtail : 0 < Ktail := Real.rpow_pos_of_pos (by norm_num) _
  have hCt : 0 < Ct := add_pos_of_nonneg_of_pos hCrad hKtail
  let beta : ℝ := (d : ℝ) + 4 * s -
    2 * (d : ℝ) * invExponent r - 4 * s * invExponent q
  have hbeta : 0 < beta := by
    dsimp [beta]
    nlinarith only [hgap, (Nat.cast_pos.mpr hd : (0 : ℝ) < (d : ℝ))]
  let V : ℝ := (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1)
  let A : ℝ := (4 : ℝ) ^ (d : ℝ) * (V + Ct ^ 2)
  let B : ℝ := (4 : ℝ) ^ beta
  let C : ℝ := Cc * (A + B + 1)
  have hV : 0 ≤ V := by
    dsimp [V]
    exact ENNReal.toReal_nonneg
  have hAouter : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (by positivity) (add_nonneg hV (sq_nonneg Ct))
  have hBouter : 0 < B := by
    dsimp [B]
    exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) beta
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hCc (by linarith)
  refine ⟨C, hC, ?_⟩
  intro t₀ x₀ R ht₀ hx₀ hR hRsmall hparent K hK u f hu hf M hM hbound hSorig
  let I₀ : Set ℝ := Ioo (-1 : ℝ) 0
  let B₀ : Set (Space d) := Metric.ball (0 : Space d) 1
  let Sorig : ℝ≥0∞ := tailTimeNorm ∞ I₀ s 1 (0 : Space d) u
  let H : ℝ := M + Sorig.toReal
  have hSnonneg : 0 ≤ Sorig.toReal := ENNReal.toReal_nonneg
  have hH : 0 ≤ H := add_nonneg hM hSnonneg
  have hMH : M ≤ H := le_add_of_nonneg_right hSnonneg
  let I₄ : Set ℝ := Ioo (t₀ - (4 * R) ^ (2 * s)) t₀
  let B₄ : Set (Space d) := Metric.ball x₀ (4 * R)
  let I₂ : Set ℝ := Ioo (t₀ - (2 * R) ^ (2 * s)) t₀
  let B₂ : Set (Space d) := Metric.ball x₀ (2 * R)
  let Q₄ : Set (SpaceTime d) := I₄ ×ˢ B₄
  let μ₄ : Measure (SpaceTime d) := volume.restrict Q₄
  let μI₄ : Measure ℝ := volume.restrict I₄
  have h4R : 0 < 4 * R := by positivity
  obtain ⟨hI₄sub, hB₄sub⟩ := forcedRegional_parent_subsets ht₀ hx₀ hRsmall hparent
  have hI₄open : IsOpen I₄ := isOpen_Ioo
  have hB₄open : IsOpen B₄ := Metric.isOpen_ball
  have hu₄ : IsWeakSolution s K I₄ B₄ u f :=
    IsWeakSolution.restrict s K I₀ I₄ B₀ B₄ u f hu
      hI₄open hI₄sub hB₄open hB₄sub
  have huMeas : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I₀ ×ˢ (Set.univ : Set (Space d)))) := hu.2.2.2.1
  have hfMeas : AEStronglyMeasurable f
      ((volume : Measure (SpaceTime d)).restrict (I₀ ×ˢ B₀)) :=
    hu.2.2.2.2.1
  have hQ₄sub : I₄ ×ˢ B₄ ⊆ I₀ ×ˢ B₀ := Set.prod_mono hI₄sub hB₄sub
  have hQ₄inGlobal : I₄ ×ˢ B₄ ⊆ I₀ ×ˢ (Set.univ : Set (Space d)) :=
    Set.prod_mono hI₄sub (Set.subset_univ _)
  have hN₄le : mixedLpNorm q r I₄ B₄ f ≤ mixedLpNorm q r I₀ B₀ f :=
    mixedLpNorm_mono_of_aestronglyMeasurable q r hI₄sub hB₄sub hfMeas
  have hf₄ : mixedLpNorm q r I₄ B₄ f < ∞ := lt_of_le_of_lt hN₄le hf
  have hI₄inGlobal : I₄ ×ˢ (Set.univ : Set (Space d)) ⊆
      I₀ ×ˢ (Set.univ : Set (Space d)) :=
    Set.prod_mono hI₄sub (Set.subset_univ _)
  have huMeas₄ : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I₄ ×ˢ (Set.univ : Set (Space d)))) :=
    huMeas.mono_measure (Measure.restrict_mono_set _ hI₄inGlobal)
  have hlocal₄ : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I₄ ×ˢ Metric.ball (0 : Space d) 1), |u z| ≤ M :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hI₄sub (Set.Subset.refl B₀)) hbound
  obtain ⟨hTailLp, hTailReal⟩ :=
    naturalForced_parent_tail hd hs0 hR hRsmall hx₀ hM u hI₄sub hSorig huMeas₄ hlocal₄
  have huMeas₄loc : AEStronglyMeasurable u μ₄ :=
    huMeas.mono_measure (Measure.restrict_mono_set _ hQ₄inGlobal)
  have hbound₄loc : ∀ᵐ z ∂μ₄, |u z| ≤ H := by
    have hb : ∀ᵐ z ∂μ₄, |u z| ≤ M :=
      ae_restrict_of_ae_restrict_of_subset hQ₄sub hbound
    exact hb.mono fun z hz => hz.trans hMH
  obtain ⟨hQ₄real, huNorm₄, hTailNorm⟩ :=
    forcedRegional_parent_norms hd h4R hCt hH u huMeas₄loc hbound₄loc hTailLp hTailReal
  have hN : mixedLpNorm q r I₀ B₀ f < ∞ := hf
  have hNsquare : (mixedLpNorm q r I₀ B₀ f) ^ 2 =
      ENNReal.ofReal ((mixedLpNorm q r I₀ B₀ f).toReal ^ 2) := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hN.ne]
  have hN₄square : (mixedLpNorm q r I₄ B₄ f) ^ 2 ≤
      (mixedLpNorm q r I₀ B₀ f) ^ 2 := by
    gcongr
  have hparentWeakZero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I₄ ×ˢ (B₄ \ (Set.univ : Set (Space d))))] 0 := by
    simp only [sdiff_univ, prod_empty, Measure.restrict_empty,
      Filter.EventuallyEq, ae_zero, Filter.eventually_bot]
  have hu₄Cacc : IsWeakSolution s K I₄ (Set.univ ∩ B₄) u f := by
    simpa only [univ_inter] using hu₄
  have hf₄Cacc : mixedLpNorm q r I₄ (Set.univ ∩ B₄) f < ∞ := by
    simpa only [univ_inter] using hf₄
  have hhalf : (4 * R) / 2 = 2 * R := by ring
  have hTailLpCacc : MemLp (fun t => (tail s ((4 * R) / 2) x₀ u t).toReal)
      2 μI₄ := by
    simpa only [hhalf] using hTailLp
  have hparent := hcacc t₀ x₀ (4 * R) h4R Set.univ isOpen_univ K hK u f
    hu₄Cacc hparentWeakZero hf₄Cacc hTailLpCacc
  rw [hhalf] at hparent
  have hparent' :
      (mixedLpNorm ∞ 2 I₂ B₂ u) ^ 2 +
        (∫⁻ t in I₂, fractionalEnergy s B₂ B₂ (fun x => u (t, x))) ≤
      ENNReal.ofReal Cc *
        (((ENNReal.ofReal ((4 * R) ^ (-2 * s)) *
              (eLpNorm u 2 μ₄) ^ 2 +
            ENNReal.ofReal ((4 * R) ^ ((d : ℝ) - 2 * s)) *
              (eLpNorm (fun t => (tail s (2 * R) x₀ u t).toReal) 2 μI₄) ^ 2) +
          ENNReal.ofReal ((4 * R) ^ beta) *
            (mixedLpNorm q r I₄ B₄ f) ^ 2)) := by
    simpa only [I₄, B₄, I₂, B₂, Q₄, μ₄, μI₄, univ_inter, beta] using hparent
  have hScaled := forcedRegional_scaled_energy_budget d hR hCc hV hQ₄real huNorm₄
    hTailNorm hN₄square hNsquare hparent'
  have hI_R_sub : Ioo (t₀ - R ^ (2 * s)) t₀ ⊆ I₂ := by
    have hpow : R ^ (2 * s) ≤ (2 * R) ^ (2 * s) :=
      Real.rpow_le_rpow hR.le (by linarith) (by positivity)
    intro t ht
    simp only [I₂, mem_Ioo] at ht ⊢
    exact ⟨lt_of_le_of_lt (sub_le_sub_left hpow t₀) ht.1, ht.2⟩
  have henergyR :
      (∫⁻ t in Ioo (t₀ - R ^ (2 * s)) t₀,
        fractionalEnergy s B₂ B₂ (fun x => u (t, x))) ≤
        (∫⁻ t in I₂, fractionalEnergy s B₂ B₂ (fun x => u (t, x))) :=
    lintegral_mono_set hI_R_sub
  exact henergyR.trans hScaled

end MathLeanDirichletHeatKernelBounds.Internal.Interior
