/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedExterior

import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.NormDominatedConvergence

/-! Strong graph convergence of actual ordered-exterior positive-part tests.
The original functions need only have interior L² and interaction energy; the
proof never promotes them to global Hˢ elements. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

private theorem gagliardo_positivePart_norm_le {d : ℕ} (s : ℝ)
    (v : Space d → ℝ) (z : Space d × Space d) :
    ‖gagliardoDifference s (positivePart ∘ v) z‖ ≤
      ‖gagliardoDifference s v z‖ := by
  have hden : 0 ≤ ‖z.1 - z.2‖ ^ (((d : ℝ) / 2) + s) :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hnum : |positivePart (v z.1) - positivePart (v z.2)| ≤
      |v z.1 - v z.2| := by
    simpa [Real.dist_eq] using positivePart_lipschitz.dist_le_mul (v z.1) (v z.2)
  simp only [gagliardoDifference, norm_div, Real.norm_eq_abs,
    abs_of_nonneg hden]
  exact div_le_div_of_nonneg_right hnum hden

private theorem positivePart_interactionGradient_tendsto {d : ℕ} {s : ℝ}
    (D : Set (Space d)) (u : ℕ → Space d → ℝ) (u₀ : Space d → ℝ)
    (hu : ∀ n, MemLocalEnergy s D univ (u n)) (hu₀ : MemLocalEnergy s D univ u₀)
    (horder : ∀ n, ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, u n x ≤ 0)
    (horder₀ : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, u₀ x ≤ 0)
    (hPmem : ∀ n, MemHs s (fun x => positivePart (u n x)))
    (hPmem₀ : MemHs s (fun x => positivePart (u₀ x)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x => u n x - u₀ x) 2
      ((volume : Measure (Space d)).restrict D)) atTop (𝓝 0))
    (hG : Tendsto (fun n => eLpNorm
      (gagliardoDifference s (fun x => u n x - u₀ x)) 2
      (volume.restrict (energyInteraction D univ))) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (gagliardoDifference s (fun x => positivePart (u n x)) -
        gagliardoDifference s (fun x => positivePart (u₀ x))) 2
      (volume.restrict (energyInteraction D univ))) atTop (𝓝 0) := by
  classical
  let p : ℕ → Space d → ℝ := fun n x => positivePart (u n x)
  let p₀ : Space d → ℝ := fun x => positivePart (u₀ x)
  let E : Set (Space d × Space d) := energyInteraction D univ
  let μE : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict E
  let νD : Measure (Space d) := (volume : Measure (Space d)).restrict D
  let I : ℕ → Lp ℝ 2 νD := fun n => ((hu n).2.1).toLp (u n)
  let I₀ : Lp ℝ 2 νD := (hu₀.2.1).toLp u₀
  have hI : Tendsto I atTop (𝓝 I₀) := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => u n)
      (fun n => (hu n).2.1) u₀ hu₀.2.1).2 hL2
  have hDiffLocal n :
      MemLocalEnergy s D univ (fun x => u n x - u₀ x) := by
    refine ⟨(hu n).1.sub hu₀.1, (hu n).2.1.sub hu₀.2.1, ?_⟩
    have henergy := localEnergy_difference_energy_le s D (u n) u₀ (hu n) hu₀
    exact henergy.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) (hu n).2.2,
        ENNReal.mul_lt_top (by norm_num) hu₀.2.2⟩)
  let gradP : ℕ → Space d × Space d → ℝ := fun n =>
    gagliardoDifference s (p n)
  let gradP₀ : Space d × Space d → ℝ := gagliardoDifference s p₀
  let gradU : ℕ → Space d × Space d → ℝ := fun n =>
    gagliardoDifference s (u n)
  let gradU₀ : Space d × Space d → ℝ := gagliardoDifference s u₀
  let gradDiff : ℕ → Space d × Space d → ℝ := fun n =>
    gagliardoDifference s (fun x => u n x - u₀ x)
  let f : ℕ → Space d × Space d → ℝ := fun n => gradP n - gradP₀
  let majorant : ℕ → Space d × Space d → ℝ := fun n z =>
    ‖gradDiff n z‖ + 2 * ‖gradU₀ z‖
  let majorant₀ : Space d × Space d → ℝ := fun z => 2 * ‖gradU₀ z‖
  have hGradU n : MemLp (gradU n) 2 μE := by
    simpa only [gradU, μE, E] using
      memLp_gagliardo_localInteraction s D univ (hu n).1 (hu n).2.2
  have hGradU₀ : MemLp gradU₀ 2 μE := by
    simpa only [gradU₀, μE, E] using
      memLp_gagliardo_localInteraction s D univ hu₀.1 hu₀.2.2
  have hGradDiff n : MemLp (gradDiff n) 2 μE := by
    simpa only [gradDiff, μE, E] using
      memLp_gagliardo_localInteraction s D univ (hDiffLocal n).1 (hDiffLocal n).2.2
  have hGradP n : MemLp (gradP n) 2 μE := by
    have hfull : MemLp (gagliardoDifference s (p n)) 2
        (volume : Measure (Space d × Space d)) :=
      ((memHs_iff_memLp_gagliardo s (p n)).1 (hPmem n)).2
    simpa only [gradP, μE, E] using hfull.mono_measure Measure.restrict_le_self
  have hGradP₀ : MemLp gradP₀ 2 μE := by
    have hfull : MemLp (gagliardoDifference s p₀) 2
        (volume : Measure (Space d × Space d)) :=
      ((memHs_iff_memLp_gagliardo s p₀).1 hPmem₀).2
    simpa only [gradP₀, μE, E] using hfull.mono_measure Measure.restrict_le_self
  have hFmem n : MemLp (f n) 2 μE := by
    exact (hGradP n).sub hGradP₀
  have hMajorantMem n : MemLp (majorant n) 2 μE := by
    dsimp [majorant]
    exact (hGradDiff n).norm.add ((hGradU₀.norm).const_smul (2 : ℝ))
  have hMajorantMem₀ : MemLp majorant₀ 2 μE := by
    dsimp [majorant₀]
    exact (hGradU₀.norm).const_smul (2 : ℝ)
  have hDeltaFormula n (z : Space d × Space d) :
      gradDiff n z = gradU n z - gradU₀ z := by
    simp only [gradDiff, gradU, gradU₀, gagliardoDifference]
    ring
  have hBound n (z : Space d × Space d) : ‖f n z‖ ≤ ‖majorant n z‖ := by
    have hTriangle : ‖gradU n z‖ ≤ ‖gradDiff n z‖ + ‖gradU₀ z‖ := by
      calc
        ‖gradU n z‖ = ‖(gradU n z - gradU₀ z) + gradU₀ z‖ := by
          congr 1
          ring
        _ ≤ ‖gradU n z - gradU₀ z‖ + ‖gradU₀ z‖ := norm_add_le _ _
        _ = ‖gradDiff n z‖ + ‖gradU₀ z‖ :=
          congrArg (fun x : ℝ => ‖x‖ + ‖gradU₀ z‖) (hDeltaFormula n z).symm
    have hmajorNonneg : 0 ≤ majorant n z := by
      dsimp [majorant]
      positivity
    calc
      ‖f n z‖ ≤ ‖gradP n z‖ + ‖gradP₀ z‖ := norm_sub_le _ _
      _ ≤ ‖gradU n z‖ + ‖gradU₀ z‖ :=
        add_le_add (gagliardo_positivePart_norm_le s (u n) z)
          (gagliardo_positivePart_norm_le s u₀ z)
      _ ≤ ‖gradDiff n z‖ + 2 * ‖gradU₀ z‖ := by linarith
      _ = ‖majorant n z‖ := (Real.norm_of_nonneg hmajorNonneg).symm
  have hMajorantDifference n :
      eLpNorm (majorant n - majorant₀) 2 μE =
        eLpNorm (gradDiff n) 2 μE := by
    calc
      eLpNorm (majorant n - majorant₀) 2 μE =
          eLpNorm (fun z => ‖gradDiff n z‖) 2 μE := by
        apply eLpNorm_congr_ae
        filter_upwards with z
        simp [majorant, majorant₀]
      _ = eLpNorm (gradDiff n) 2 μE :=
        eLpNorm_norm (gradDiff n) (hGradDiff n).aestronglyMeasurable
  have hGradPositive : Tendsto (fun n => eLpNorm (f n) 2 μE) atTop (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    have hIseq : Tendsto (fun n => I (ns n)) atTop (𝓝 I₀) := hI.comp hns
    obtain ⟨ms, hms, haeI⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hIseq).exists_seq_tendsto_ae
    let seq : ℕ → ℕ := fun k => ns (ms k)
    have hseqTop : Tendsto seq atTop atTop := hns.comp hms.tendsto_atTop
    have hIreps : ∀ᵐ x ∂νD, ∀ k, (I (seq k) : Space d → ℝ) x = u (seq k) x := by
      rw [ae_all_iff]
      intro k
      exact (hu (seq k)).2.1.coeFn_toLp
    have hI₀rep : ∀ᵐ x ∂νD, (I₀ : Space d → ℝ) x = u₀ x :=
      hu₀.2.1.coeFn_toLp
    have hInputAE : ∀ᵐ x ∂νD,
        Tendsto (fun k => u (seq k) x) atTop (𝓝 (u₀ x)) := by
      filter_upwards [haeI, hIreps, hI₀rep] with x hx hrep hrep₀
      have hrepSeq :
          (fun k => (I (seq k) : Space d → ℝ) x) =ᶠ[atTop]
            (fun k => u (seq k) x) :=
        Filter.Eventually.of_forall hrep
      simpa only [hrep₀] using hx.congr' hrepSeq
    have hPositiveIn : ∀ᵐ x ∂νD,
        Tendsto (fun k => p (seq k) x) atTop (𝓝 (p₀ x)) := by
      filter_upwards [hInputAE] with x hx
      exact (positivePart_lipschitz.continuous.tendsto (u₀ x)).comp hx
    have hOrderSeq : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
        ∀ k, u (seq k) x ≤ 0 := by
      rw [ae_all_iff]
      intro k
      exact horder (seq k)
    have hPositiveOut : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
        Tendsto (fun k => p (seq k) x) atTop (𝓝 (p₀ x)) := by
      filter_upwards [hOrderSeq, horder₀] with x hx hx₀
      have hseqZero : ∀ k, p (seq k) x = 0 := by
        intro k
        change positivePart (u (seq k) x) = 0
        exact max_eq_right (hx k)
      have hzero : p₀ x = 0 := by
        change positivePart (u₀ x) = 0
        exact max_eq_right hx₀
      simpa only [hseqZero, hzero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    have hPositiveAE : ∀ᵐ x ∂(volume : Measure (Space d)),
        Tendsto (fun k => p (seq k) x) atTop (𝓝 (p₀ x)) :=
      ae_of_ae_restrict_of_ae_restrict_compl D hPositiveIn hPositiveOut
    have hpair : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
        Tendsto (fun k => p (seq k) z.1) atTop (𝓝 (p₀ z.1)) ∧
        Tendsto (fun k => p (seq k) z.2) atTop (𝓝 (p₀ z.2)) := by
      rw [space_pair_volume_eq_prod]
      exact (Measure.quasiMeasurePreserving_fst.ae hPositiveAE).and
        (Measure.quasiMeasurePreserving_snd.ae hPositiveAE)
    have hpairE : ∀ᵐ z ∂μE,
        Tendsto (fun k => p (seq k) z.1) atTop (𝓝 (p₀ z.1)) ∧
        Tendsto (fun k => p (seq k) z.2) atTop (𝓝 (p₀ z.2)) :=
      ae_restrict_of_ae hpair
    have hpoint : ∀ᵐ z ∂μE,
        Tendsto (fun k => f (seq k) z) atTop (𝓝 0) := by
      filter_upwards [hpairE] with z hz
      have hgrad : Tendsto (fun k => gradP (seq k) z) atTop (𝓝 (gradP₀ z)) := by
        simpa only [gradP, gradP₀, gagliardoDifference] using
          (hz.1.sub hz.2).div_const
            (‖z.1 - z.2‖ ^ (((d : ℝ) / 2) + s))
      change Tendsto (fun k => gradP (seq k) z - gradP₀ z) atTop (𝓝 0)
      simpa only [sub_self] using hgrad.sub_const (gradP₀ z)
    have hmajorantLimit : Tendsto
        (fun k => eLpNorm (majorant (seq k) - majorant₀) 2 μE) atTop (𝓝 0) := by
      have heq :
          (fun k => eLpNorm (majorant (seq k) - majorant₀) 2 μE) =
            (fun k => eLpNorm (gradDiff (seq k)) 2 μE) :=
        funext (fun k => hMajorantDifference (seq k))
      rw [heq]
      exact hG.comp hseqTop
    have hdominated : Tendsto (fun k => eLpNorm (f (seq k)) 2 μE)
        atTop (𝓝 0) := by
      simpa only [sub_zero] using
        (tendsto_eLpNorm_of_ae_of_convergent_majorant
        (f := fun k => f (seq k)) (f₀ := (0 : Space d × Space d → ℝ))
        (by norm_num) (by norm_num)
        (fun k => (hFmem (seq k)).aestronglyMeasurable)
        (MemLp.zero)
        (fun k => hMajorantMem (seq k)) hMajorantMem₀
        (fun k => Eventually.of_forall (hBound (seq k)))
        hpoint hmajorantLimit)
    exact ⟨ms, hdominated⟩
  exact hGradPositive

/-- The positive parts of a genuinely linearly convergent ordered-exterior
sequence converge strongly in the full zero-exterior Hˢ graph. Each returned
graph vector represents the actual positive part of its original function.
Neither original function is assumed to lie in global Hˢ. -/
theorem orderedExterior_positivePart_graph_tendsto {d : ℕ} {s : ℝ}
    (D : Set (Space d)) (hD : MeasurableSet D)
    (u : ℕ → Space d → ℝ) (u₀ : Space d → ℝ)
    (hu : ∀ n, MemLocalEnergy s D univ (u n))
    (hu₀ : MemLocalEnergy s D univ u₀)
    (horder : ∀ n, ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, u n x ≤ 0)
    (horder₀ : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, u₀ x ≤ 0)
    (hL2 : Tendsto (fun n => eLpNorm (fun x => u n x - u₀ x) 2
      ((volume : Measure (Space d)).restrict D)) atTop (𝓝 0))
    (hG : Tendsto (fun n => eLpNorm
      (gagliardoDifference s (fun x => u n x - u₀ x)) 2
      ((volume : Measure (Space d × Space d)).restrict
        (energyInteraction D univ))) atTop (𝓝 0)) :
    ∃ P : ℕ → HsZero d s D, ∃ P₀ : HsZero d s D,
      (∀ n, (Hs.toL2 s (P n : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => positivePart (u n x))) ∧
      (Hs.toL2 s (P₀ : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => positivePart (u₀ x)) ∧
      Tendsto P atTop (𝓝 P₀) := by
  classical
  let p : ℕ → Space d → ℝ := fun n x => positivePart (u n x)
  let p₀ : Space d → ℝ := fun x => positivePart (u₀ x)
  let E : Set (Space d × Space d) := energyInteraction D univ
  let μE : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict E
  have hE : MeasurableSet E := by
    dsimp [E, energyInteraction]
    exact (MeasurableSet.prod MeasurableSet.univ MeasurableSet.univ).diff
      (hD.compl.prod hD.compl)
  have hZeroLocal : MemLocalEnergy s D univ (fun _ : Space d => (0 : ℝ)) := by
    refine ⟨aemeasurable_const, MemLp.zero, ?_⟩
    simp [fractionalEnergy]
  have hExists : ∀ n, ∃ w : HsZero d s D,
      (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume] p n := by
    intro n
    simpa [p] using orderedExterior_positivePart_memHsZero s D hD (u n)
      (fun _ : Space d => 0) (hu n) hZeroLocal (horder n)
  have hExists₀ : ∃ w : HsZero d s D,
      (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume] p₀ := by
    simpa [p₀] using orderedExterior_positivePart_memHsZero s D hD u₀
      (fun _ : Space d => 0) hu₀ hZeroLocal horder₀
  let P : ℕ → HsZero d s D := fun n => Classical.choose (hExists n)
  let P₀ : HsZero d s D := Classical.choose hExists₀
  have hPrep n :
      (Hs.toL2 s (P n : Hs d s) : Space d → ℝ) =ᵐ[volume] p n :=
    Classical.choose_spec (hExists n)
  have hPrep₀ :
      (Hs.toL2 s (P₀ : Hs d s) : Space d → ℝ) =ᵐ[volume] p₀ :=
    Classical.choose_spec hExists₀
  have hPmem n : MemHs s (p n) := by
    simpa [p] using (orderedExterior_positivePart_memHs s D hD (u n)
      (fun _ : Space d => 0) (hu n) hZeroLocal (horder n)).1
  have hPmem₀ : MemHs s p₀ := by
    simpa [p₀] using (orderedExterior_positivePart_memHs s D hD u₀
      (fun _ : Space d => 0) hu₀ hZeroLocal horder₀).1
  let νD : Measure (Space d) := (volume : Measure (Space d)).restrict D
  let I : ℕ → Lp ℝ 2 νD := fun n => ((hu n).2.1).toLp (u n)
  let I₀ : Lp ℝ 2 νD := (hu₀.2.1).toLp u₀
  have hI : Tendsto I atTop (𝓝 I₀) := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => u n)
      (fun n => (hu n).2.1) u₀ hu₀.2.1).2 hL2
  have hPositiveAtZero : positivePart 0 = 0 := by simp [positivePart]
  let positiveLp : Lp ℝ 2 νD → Lp ℝ 2 νD :=
    positivePart_lipschitz.compLp hPositiveAtZero
  have hPositiveLpContinuous : Continuous positiveLp :=
    positivePart_lipschitz.continuous_compLp hPositiveAtZero
  have hPositiveLp : Tendsto (fun n => positiveLp (I n)) atTop
      (𝓝 (positiveLp I₀)) :=
    (hPositiveLpContinuous.tendsto I₀).comp hI
  have hPositiveNormEq n :
      eLpNorm ((positiveLp (I n) : Space d → ℝ) -
        (positiveLp I₀ : Space d → ℝ)) 2 νD =
        eLpNorm (p n - p₀) 2 νD := by
    apply eLpNorm_congr_ae
    filter_upwards [positivePart_lipschitz.coeFn_compLp hPositiveAtZero (I n),
      positivePart_lipschitz.coeFn_compLp hPositiveAtZero I₀,
      (hu n).2.1.coeFn_toLp, hu₀.2.1.coeFn_toLp] with x hn h₀ hi hi₀
    change positiveLp (I n) x - positiveLp I₀ x = p n x - p₀ x
    exact congrArg₂ (fun a b : ℝ => a - b)
      (hn.trans (congrArg positivePart hi))
      (h₀.trans (congrArg positivePart hi₀))
  have hLocalPositive : Tendsto (fun n => eLpNorm (p n - p₀) 2 νD)
      atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hPositiveLp
    have heq :
        (fun n => eLpNorm ((positiveLp (I n) : Space d → ℝ) -
          (positiveLp I₀ : Space d → ℝ)) 2 νD) =
          (fun n => eLpNorm (p n - p₀) 2 νD) := funext hPositiveNormEq
    rw [heq] at h
    exact h
  have hpExterior n : p n =ᵐ[volume.restrict Dᶜ] (0 : Space d → ℝ) := by
    filter_upwards [horder n] with x hx
    change positivePart (u n x) = 0
    exact max_eq_right hx
  have hpExterior₀ : p₀ =ᵐ[volume.restrict Dᶜ] (0 : Space d → ℝ) := by
    filter_upwards [horder₀] with x hx
    change positivePart (u₀ x) = 0
    exact max_eq_right hx
  have hpDifferenceExterior n : p n - p₀ =ᵐ[volume.restrict Dᶜ]
      (0 : Space d → ℝ) := by
    filter_upwards [hpExterior n, hpExterior₀] with x hx hx₀
    change p n x - p₀ x = 0
    exact sub_eq_zero.mpr (hx.trans hx₀.symm)
  have hFullPositiveNormEq n :
      eLpNorm (p n - p₀) 2 (volume : Measure (Space d)) =
        eLpNorm (p n - p₀) 2 νD := by
    calc
      eLpNorm (p n - p₀) 2 (volume : Measure (Space d)) =
          eLpNorm (D.indicator (p n - p₀)) 2 (volume : Measure (Space d)) :=
        eLpNorm_congr_ae
          (indicator_ae_eq_of_restrict_compl_ae_eq_zero hD (hpDifferenceExterior n)).symm
      _ = eLpNorm (p n - p₀) 2 νD := eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet
  have hFullPositive : Tendsto
      (fun n => eLpNorm (p n - p₀) 2 (volume : Measure (Space d)))
      atTop (𝓝 0) := by
    have heq :
        (fun n => eLpNorm (p n - p₀) 2 (volume : Measure (Space d))) =
          (fun n => eLpNorm (p n - p₀) 2 νD) := funext hFullPositiveNormEq
    rw [heq]
    exact hLocalPositive
  have hGraphPositiveNormEq n :
      eLpNorm ((Hs.toL2 s (P n : Hs d s) : Space d → ℝ) -
        (Hs.toL2 s (P₀ : Hs d s) : Space d → ℝ)) 2
          (volume : Measure (Space d)) =
        eLpNorm (p n - p₀) 2 (volume : Measure (Space d)) := by
    apply eLpNorm_congr_ae
    exact (hPrep n).sub hPrep₀
  have hFirst : Tendsto (fun n => Hs.toL2 s (P n : Hs d s)) atTop
      (𝓝 (Hs.toL2 s (P₀ : Hs d s))) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
    simpa only [hGraphPositiveNormEq] using hFullPositive
  let gradP : ℕ → Space d × Space d → ℝ := fun n => gagliardoDifference s (p n)
  let gradP₀ : Space d × Space d → ℝ := gagliardoDifference s p₀
  let f : ℕ → Space d × Space d → ℝ := fun n => gradP n - gradP₀
  have hGradPositive := positivePart_interactionGradient_tendsto
    D u u₀ hu hu₀ horder horder₀ hPmem hPmem₀ hL2 hG
  have hpPairExterior n :
      gradP n - gradP₀ =ᵐ[volume.restrict Eᶜ] (0 : Space d × Space d → ℝ) := by
    have hpairs := ae_pair_of_ae_restrict (hpExterior n) (hpExterior n)
    have hpairs₀ := ae_pair_of_ae_restrict hpExterior₀ hpExterior₀
    have hsubset : Eᶜ ⊆ Dᶜ ×ˢ Dᶜ := by
      intro z hz
      simpa [E, energyInteraction] using hz
    have hpairsE := ae_restrict_of_ae_restrict_of_subset hsubset hpairs
    have hpairsE₀ := ae_restrict_of_ae_restrict_of_subset hsubset hpairs₀
    filter_upwards [hpairsE, hpairsE₀] with z hz hz₀
    change gradP n z - gradP₀ z = 0
    simp only [gradP, gradP₀, gagliardoDifference]
    rw [hz.1, hz.2, hz₀.1, hz₀.2]
    simp
  have hGradFullNormEq n :
      eLpNorm (f n) 2 (volume : Measure (Space d × Space d)) =
        eLpNorm (f n) 2 μE := by
    calc
      eLpNorm (f n) 2 (volume : Measure (Space d × Space d)) =
          eLpNorm (E.indicator (f n)) 2 (volume : Measure (Space d × Space d)) :=
        eLpNorm_congr_ae
          (indicator_ae_eq_of_restrict_compl_ae_eq_zero hE (hpPairExterior n)).symm
      _ = eLpNorm (f n) 2 μE := eLpNorm_indicator_eq_eLpNorm_restrict hE.nullMeasurableSet
  have hGradFull : Tendsto
      (fun n => eLpNorm (f n) 2 (volume : Measure (Space d × Space d)))
      atTop (𝓝 0) := by
    simpa only [hGradFullNormEq] using hGradPositive
  have hGraphGradRep n :
      (P n : Hs d s).val.snd =ᵐ[volume] gradP n := by
    have hgraph := Hs.graph s (P n : Hs d s)
    change (P n : Hs d s).val.snd =ᵐ[volume]
      gagliardoDifference s (Hs.toL2 s (P n : Hs d s) : Space d → ℝ) at hgraph
    exact hgraph.trans (gagliardoDifference_congr_ae s (hPrep n))
  have hGraphGradRep₀ : (P₀ : Hs d s).val.snd =ᵐ[volume] gradP₀ := by
    have hgraph := Hs.graph s (P₀ : Hs d s)
    change (P₀ : Hs d s).val.snd =ᵐ[volume]
      gagliardoDifference s (Hs.toL2 s (P₀ : Hs d s) : Space d → ℝ) at hgraph
    exact hgraph.trans (gagliardoDifference_congr_ae s hPrep₀)
  have hGraphGradNormEq n :
      eLpNorm (((P n : Hs d s).val.snd : Space d × Space d → ℝ) -
        ((P₀ : Hs d s).val.snd : Space d × Space d → ℝ)) 2
        (volume : Measure (Space d × Space d)) =
        eLpNorm (f n) 2 (volume : Measure (Space d × Space d)) := by
    apply eLpNorm_congr_ae
    exact (hGraphGradRep n).sub hGraphGradRep₀
  have hSecond : Tendsto (fun n => (P n : Hs d s).val.snd) atTop
      (𝓝 (P₀ : Hs d s).val.snd) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
    simpa only [hGraphGradNormEq] using hGradFull
  have hHs : Tendsto (fun n => (P n : Hs d s)) atTop (𝓝 (P₀ : Hs d s)) := by
    apply tendsto_subtype_rng.mpr
    exact ((WithLp.prod_continuous_toLp 2
      (Lp ℝ 2 (volume : Measure (Space d)))
      (Lp ℝ 2 (volume : Measure (Space d × Space d)))).tendsto _).comp
        (hFirst.prodMk_nhds hSecond)
  have hZero : Tendsto P atTop (𝓝 P₀) := by
    apply tendsto_subtype_rng.mpr
    exact hHs
  exact ⟨P, P₀, hPrep, hPrep₀, hZero⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
