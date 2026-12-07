/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.FixedBallCutoffTensor
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicSubcriticalStripBudgets
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.InteractionPublicPairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge

/-! A separated spatial cutoff of a bounded local weak solution retains
the public weak equation with the literal nonlocal exterior forcing. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Truncating the solution outside a strictly larger ball gives a bounded
weak solution with the original data plus the separated exterior term.
The estimate uses only the local height and the original weighted tail. -/
theorem publicWeak_fixed_ball_cutoff_exists
    {d : ℕ} (hd : 0 < d) {s lower upper r R : ℝ} (hs : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hrR : r < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ) (D : Set (Space d)), D ⊆ ball (0 : Space d) r →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (u f : SpaceTime d → ℝ), IsWeakSolution s K (Ioo a b) D u f →
      ∀ (M T L : ℝ), 0 ≤ M → 0 ≤ T → 0 ≤ L →
      (∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ ball (0 : Space d) R), |u z| ≤ M) →
      (∀ᵐ t ∂volume.restrict (Ioo a b), weightedTailNorm s (fun y => u (t, y)) ≤ ENNReal.ofReal T) →
      (∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ D), |f z| ≤ L) →
      let U := ball (0 : Space d) R
      let w := ((univ : Set ℝ) ×ˢ U).indicator u
      let g (z : SpaceTime d) := f z + ∫ y in Uᶜ, u (z.1, y) * (K z.1 z.2 y).toReal
      IsWeakSolution s K (Ioo a b) D w g ∧
      (∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ univ), |w z| ≤ M) ∧
      (∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ D), |g z| ≤ L + C * T) := by
  obtain ⟨C, hC, hCutoff⟩ := publicWeak_fixed_ball_cutoff_tensor_exists hd hs hlower hupper hrR
  refine ⟨C, hC, ?_⟩
  intro a b D hDr K hK u f hu M T L hM hT hL huBound hTail hfBound U w g
  let I := Ioo a b
  let μ : Measure ℝ := volume.restrict I
  let ν : Measure (Space d) := volume.restrict D
  let μD : Measure (SpaceTime d) := volume.restrict (I ×ˢ D)
  let F (z : SpaceTime d) := ∫ y in Uᶜ, u (z.1, y) * (K z.1 z.2 y).toReal
  have hD : IsOpen D := hu.2.1
  have hDb : Bornology.IsBounded D := isBounded_ball.subset hDr
  have hDU : D ⊆ U := hDr.trans (ball_subset_ball hrR.le)
  have hμD : μD = μ.prod ν := spacetime_restrict_eq_prod I D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure μD := by rw [hμD]; infer_instance
  obtain ⟨hw, hwL2, hwBound, hwE, hwTail, hF, hFar, _, _, _, _⟩ :=
    hCutoff a b D hDr K hK u f hu M T hM hT huBound hTail
  have hFm : AEMeasurable F μD := hF
  have hFarBound : ∀ᵐ z ∂μD, |F z| ≤ C * T := by
    let G := hFm.mk F
    have hEq : F =ᵐ[μD] G := hFm.ae_eq_mk
    have hSlice := ae_slices_of_ae_spacetime_restrict hEq
    have hB : ∀ᵐ z ∂μD, |G z| ≤ C * T := by
      rw [hμD]
      apply (Measure.ae_prod_iff_ae_ae
        (measurableSet_le (continuous_abs.measurable.comp hFm.measurable_mk) measurable_const)).2
      filter_upwards [hFar, hSlice] with t ht hEqT
      filter_upwards [hEqT, ae_restrict_mem hD.measurableSet] with x hx hxD
      change |G (t, x)| ≤ C * T
      rw [← hx]
      exact ht x hxD
    filter_upwards [hEq, hB] with z hz hb
    rwa [hz]
  have hfMeas : AEStronglyMeasurable f μD := hu.2.2.2.2.1
  have hfLp : MemLp f 2 μD := MemLp.of_bound hfMeas L (by
    simpa only [Real.norm_eq_abs] using hfBound)
  have hFLp : MemLp F 2 μD := MemLp.of_bound hFm.aestronglyMeasurable (C * T) (by
    simpa only [Real.norm_eq_abs] using hFarBound)
  have hgLp : MemLp g 2 μD := hfLp.add hFLp
  have hgBound : ∀ᵐ z ∂μD, |g z| ≤ L + C * T := by
    filter_upwards [hfBound, hFarBound] with z hz hfar
    exact (abs_add_le _ _).trans (add_le_add hz hfar)
  have hMixed (p : ℝ≥0∞) : mixedLpNorm p 2 I D w < ∞ := by
    have hInner : eLpNorm (fun _ : Space d => M) 2 ν < ∞ := (memLp_const M).eLpNorm_lt_top
    have hConst : mixedLpNorm p 2 I D (fun _ => M) < ∞ := by
      change eLpNorm (fun _ : ℝ => eLpNorm (fun _ : Space d => M) 2 ν) p μ < ∞
      exact (memLp_const_eNorm (by simpa only [eNorm_eq_self] using hInner.ne)).eLpNorm_lt_top
    have hSub : I ×ˢ D ⊆ I ×ˢ (univ : Set (Space d)) := prod_mono_right (subset_univ _)
    exact (mixedLpNorm_le_const_of_ae_bound p 2 I D
      (hw.mono_measure (Measure.restrict_mono_set _ hSub)) M
      (ae_restrict_of_ae_restrict_of_subset hSub hwBound)).trans_lt hConst
  have hwEq (t : ℝ) (x : Space d) (hx : x ∈ D) : w (t, x) = u (t, x) := by
    have h : (t, x) ∈ (univ : Set ℝ) ×ˢ U := ⟨mem_univ _, hDU hx⟩
    exact indicator_of_mem h u
  have hwSlice (t : ℝ) : (fun x => w (t, x)) = U.indicator (fun x => u (t, x)) := by
    funext x
    by_cases hx : x ∈ U <;> simp [w, hx]
  refine ⟨?_, hwBound, hgBound⟩
  refine ⟨isOpen_Ioo, hD, hDb, hw, hgLp.aestronglyMeasurable, hMixed ∞, hMixed 2,
    ⟨univ, isOpen_univ, subset_univ _, hwE⟩, hwTail, ?_⟩
  intro φ φt hφ
  obtain ⟨huTime, huSource, huPair, hOriginal⟩ := hu.2.2.2.2.2.2.2.2.2 φ φt hφ
  have hUpper t x y (hxy : x ≠ y) :=
    (hK.2.2 t x y hxy).2
  have hwPair := publicTest_interactionFullPair_integrable hD.measurableSet
    (hlower.le.trans hupper) hK.1 hUpper hw hwE hφ
  have hProducts := publicTest_l2Pair_integrable hwL2 hgLp hφ
  refine ⟨hProducts.1, hProducts.2, hwPair, ?_⟩
  have hphiLp : MemLp φ 2 μD := hφ.1.1.mono_measure
    (Measure.restrict_mono_set _ (prod_mono_right (subset_univ _)))
  have hFProduct : Integrable (fun z => F z * φ z) μD := hFLp.integrable_mul hphiLp
  have hFprod : Integrable (fun z => F z * φ z) (μ.prod ν) := hμD ▸ hFProduct
  have hfprod : Integrable (fun z => f z * φ z) (μ.prod ν) := hμD ▸ huSource
  have hExt : ∀ᵐ t ∂μ, (fun x => φ (t, x)) =ᵐ[volume.restrict Dᶜ] 0 :=
    ae_slices_of_ae_spacetime_restrict hφ.2.1
  have hDiff : ∀ᵐ t ∂μ,
      energyForm K t (fun x => w (t, x)) (fun x => φ (t, x)) -
        energyForm K t (fun x => u (t, x)) (fun x => φ (t, x)) =
          ∫ x in D, F (t, x) * φ (t, x) := by
    have hu' := huPair
    have hw' := hwPair
    have hTrip : (volume : Measure (ℝ × Space d × Space d)).restrict (Ioo a b ×ˢ univ) =
        μ.prod (volume : Measure (Space d × Space d)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hTrip] at hu' hw'
    filter_upwards [hu'.prod_right_ae, hw'.prod_right_ae, hExt] with t hut hwt ht
    let ψ := D.indicator (fun x => φ (t, x))
    have hψ : (fun x => φ (t, x)) =ᵐ[volume] ψ := by
      have ht' := (ae_restrict_iff' hD.measurableSet.compl).mp ht
      filter_upwards [ht'] with x hx
      change φ (t, x) = D.indicator (fun y => φ (t, y)) x
      by_cases hxD : x ∈ D
      · exact (indicator_of_mem hxD (fun y : Space d => φ (t, y))).symm
      · exact (hx hxD).trans (indicator_of_notMem hxD _).symm
    have hPairEq (z : Space d → ℝ) : energyIntegrand K t z (fun x => φ (t, x))
        =ᵐ[volume] energyIntegrand K t z ψ := by
      have hp : ∀ᵐ y ∂(volume : Measure (Space d × Space d)),
          φ (t, y.1) = ψ y.1 ∧ φ (t, y.2) = ψ y.2 := by
        rw [space_pair_volume_eq_prod]
        exact ae_pair_of_ae hψ hψ
      filter_upwards [hp] with y hy
      simp only [energyIntegrand, hy.1, hy.2]
    have hRaw : Integrable (energyIntegrand K t (fun x => u (t, x)) ψ) volume :=
      (show Integrable (energyIntegrand K t (fun x => u (t, x)) (fun x => φ (t, x))) volume
        from hut).congr (hPairEq _)
    have hCut : Integrable (energyIntegrand K t (U.indicator (fun x => u (t, x))) ψ) volume := by
      rw [← hwSlice t]
      exact (show Integrable (energyIntegrand K t (fun x => w (t, x)) (fun x => φ (t, x))) volume
        from hwt).congr (hPairEq _)
    have hh := (energyForm_buffer_cutoff_identity_of_integrable_pairings hK t D U
      hD.measurableSet measurableSet_ball hDU (fun x => u (t, x)) ψ
      (fun _ hx => indicator_of_notMem hx _) hCut hRaw).2
    rw [← hwSlice t] at hh
    rw [energyForm_congr_ae K t EventuallyEq.rfl hψ,
      energyForm_congr_ae K t EventuallyEq.rfl hψ]
    refine hh.trans (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    rw [show ψ x = φ (t, x) from indicator_of_mem hx _]
  have hFarIntegral : (∫ t in I, energyForm K t (fun x => w (t, x)) (fun x => φ (t, x))) =
      (∫ t in I, energyForm K t (fun x => u (t, x)) (fun x => φ (t, x))) +
        ∫ t in I, ∫ x in D, F (t, x) * φ (t, x) := by
    calc
      _ = ∫ t in I, (energyForm K t (fun x => u (t, x)) (fun x => φ (t, x)) +
          ∫ x in D, F (t, x) * φ (t, x)) := by
        apply integral_congr_ae
        exact hDiff.mono fun _ ht => by linarith only [ht]
      _ = _ := integral_add (energyForm_integrable_of_fullPair (K := K) (I := I)
        (u := u) (v := φ) huPair).1 hFprod.integral_prod_left
  have hSrcIntegral : (∫ t in I, ∫ x in D, g (t, x) * φ (t, x)) =
      (∫ t in I, ∫ x in D, f (t, x) * φ (t, x)) +
        ∫ t in I, ∫ x in D, F (t, x) * φ (t, x) := by
    rw [← integral_add hfprod.integral_prod_left hFprod.integral_prod_left]
    apply integral_congr_ae
    filter_upwards [hfprod.prod_right_ae, hFprod.prod_right_ae] with t ht hf
    rw [← integral_add ht hf]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => add_mul (f (t, x)) (F (t, x)) (φ (t, x))
  have hTimeIntegral : (∫ t in I, ∫ x in D, w (t, x) * φt (t, x)) =
      ∫ t in I, ∫ x in D, u (t, x) * φt (t, x) := by
    apply integral_congr_ae
    filter_upwards [] with t
    apply setIntegral_congr_fun hD.measurableSet
    intro x hx
    exact congrArg (fun y : ℝ => y * φt (t, x)) (hwEq t x hx)
  rw [hTimeIntegral, hFarIntegral, hSrcIntegral]
  linarith only [hOriginal]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
