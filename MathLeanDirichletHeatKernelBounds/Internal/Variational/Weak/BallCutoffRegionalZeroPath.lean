/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalPath
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData

/-! Actual zero-exterior Bochner paths for the exact-radius ball cutoff. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem zeroPath_restrict_spatial_set {d : ℕ}
    (I : Set ℝ) (D : Set (Space d)) (hD : MeasurableSet D) :
    ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)).restrict
        (univ ×ˢ D) = volume.restrict (I ×ˢ D) := by
  rw [Measure.restrict_restrict (MeasurableSet.univ.prod hD)]
  congr 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, true_and]
  exact and_comm

/-- The exact-radius cutoff of a locally zero-exterior function has an actual
Bochner path in `HsZero` on the smaller domain selected by the local zero
condition. -/
theorem ballCutoff_zeroEnergyPath_of_exactRegional
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (I : Set ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (Ω : Set (Space d)) (hΩ : MeasurableSet Ω)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hL2 : MemLp u 2 (volume.restrict
      (I ×ˢ Metric.ball x₀ R)))
    (hE : (∫⁻ t in I, fractionalEnergy s (Metric.ball x₀ R)
      (Metric.ball x₀ R) (fun x => u (t, x))) < ∞)
    (hzero : u =ᵐ[volume.restrict
      (I ×ˢ (Metric.ball x₀ R \ Ω))] 0) :
    letI : NormedAddCommGroup
      (HsZero d s (Ω ∩ Metric.ball x₀ (7 * R / 8))) := inferInstance
    letI : InnerProductSpace ℝ
      (HsZero d s (Ω ∩ Metric.ball x₀ (7 * R / 8))) := inferInstance
    ∃ W : Lp (HsZero d s (Ω ∩ Metric.ball x₀ (7 * R / 8))) 2
        (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s (W t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => ballCutoff x₀ R hR x * u (t, x)) := by
  classical
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
  let N : Set (Space d) := Metric.ball x₀ R
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hEset : MeasurableSet E := hΩ.inter Metric.isOpen_ball.measurableSet
  let V : SpaceTime d → ℝ := hu.mk u
  have hV : Measurable V := hu.measurable_mk
  have heq : u =ᵐ[μ] V := hu.ae_eq_mk
  have hle (A : Set (Space d)) : volume.restrict (I ×ˢ A) ≤ μ :=
    Measure.restrict_mono (prod_mono_right (subset_univ A)) le_rfl
  have hVL2 : MemLp V 2 (volume.restrict (I ×ˢ N)) :=
    hL2.ae_eq (heq.filter_mono (ae_mono (hle N)))
  have hVzero : V =ᵐ[volume.restrict (I ×ˢ (N \ Ω))] 0 :=
    (heq.filter_mono (ae_mono (hle (N \ Ω)))).symm.trans hzero
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict heq
  have hVNE : (∫⁻ t in I, fractionalEnergy s N N
      (fun x => V (t, x))) < ∞ := by
    have hEq : (∫⁻ t in I, fractionalEnergy s N N
        (fun x => V (t, x))) =
        ∫⁻ t in I, fractionalEnergy s N N (fun x => u (t, x)) := by
      apply lintegral_congr_ae
      filter_upwards [hslices] with t ht
      exact fractionalEnergy_congr_ae s N N ht.symm
    rw [hEq]
    exact hE
  have hpath := ballCutoff_energyPath_of_exactRegional
    hd hs0 hs1 I x₀ R hR V hV.aestronglyMeasurable hVL2 hVNE
  let Wg : Lp (Hs d s) 2 (volume.restrict I) := Classical.choose hpath
  have hWgrep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (Wg t) : Space d → ℝ) =ᵐ[volume]
        (fun x => ballCutoff x₀ R hR x * V (t, x)) := Classical.choose_spec hpath
  let Q : SpaceTime d → ℝ := fun z => ballCutoff x₀ R hR z.2 * V z
  have hQ : Measurable Q :=
    ((ballCutoff_contDiff x₀ R hR).continuous.measurable.comp measurable_snd).mul hV
  have hWg : MemLp (fun t : ℝ => (Wg t : Hs d s)) 2
      (volume.restrict I) := Lp.memLp Wg
  have hQglobal := product_L2_and_energy_of_memLp_hs_section s I Q hQ
    (fun t : ℝ => (Wg t : Hs d s)) (Lp.stronglyMeasurable Wg) hWg hWgrep
  have hzcond : ∀ᵐ z ∂μ, z.2 ∈ N \ Ω → V z = 0 := by
    have hz' : V =ᵐ[μ.restrict (univ ×ˢ (N \ Ω))] 0 := by
      rw [zeroPath_restrict_spatial_set I (N \ Ω) (hN.diff hΩ)]
      exact hVzero
    simpa only [Set.mem_prod, Set.mem_univ, true_and, Pi.zero_apply] using
      (ae_restrict_iff' (MeasurableSet.univ.prod (hN.diff hΩ))).1 hz'
  have hQzero : Q =ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 := by
    rw [← zeroPath_restrict_spatial_set I Eᶜ hEset.compl]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hEset.compl),
      hzcond.filter_mono (ae_mono Measure.restrict_le_self)] with z hz hcond
    by_cases hη : ballCutoff x₀ R hR z.2 = 0
    · simp only [Q, hη, zero_mul, Pi.zero_apply]
    · have hxB : z.2 ∈ Metric.ball x₀ (3 * R / 4) := by
        rw [← ballCutoff_support x₀ R hR]
        exact Function.mem_support.mpr hη
      have hxN : z.2 ∈ N := by
        change dist z.2 x₀ < R
        have hxB' : dist z.2 x₀ < 3 * R / 4 := hxB
        linarith
      have hxEball : z.2 ∈ Metric.ball x₀ (7 * R / 8) := by
        change dist z.2 x₀ < 7 * R / 8
        have hxB' : dist z.2 x₀ < 3 * R / 4 := hxB
        linarith
      have hxΩ : z.2 ∉ Ω := by
        intro hx
        exact hz.2 ⟨hx, hxEball⟩
      have hVz := hcond ⟨hxN, hxΩ⟩
      simp only [Q, hVz, mul_zero, Pi.zero_apply]
  let G : ℝ → HsZero d s E := fun t =>
    zeroExteriorEnergyGraphSection s E Q t
  have hG : MemLp G 2 (volume.restrict I) :=
    memLp_zeroExteriorEnergyGraphSection_of_product_L2_and_energy
      s I E Q hQ hQglobal.1 hQglobal.2 hQzero
  have hGrep :=
    (measurable_zeroExteriorEnergyGraphSection_of_product_L2_and_energy
      s I E Q hQ hQglobal.1 hQglobal.2 hQzero).2
  refine ⟨hG.toLp G, ?_⟩
  filter_upwards [hG.coeFn_toLp, hGrep, hslices] with t htW htG htVU
  rw [htW]
  apply htG.trans
  filter_upwards [htVU] with x hx
  change ballCutoff x₀ R hR x * V (t, x) =
    ballCutoff x₀ R hR x * u (t, x)
  rw [hx]

/-- Public local-zero data on `B(x₀,R)` yields the actual zero-exterior path
for the cutoff, without a larger-buffer hypothesis. -/
theorem publicWeak_ballCutoff_zeroEnergyPath_exactRadius
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (a b : ℝ) (K : Kernel d) (Ω : Set (Space d))
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (hΩ : MeasurableSet Ω)
    (u f : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b)
      (Ω ∩ Metric.ball x₀ R) u f)
    (hzero : u =ᵐ[volume.restrict
      (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0) :
    letI : NormedAddCommGroup
      (HsZero d s (Ω ∩ Metric.ball x₀ (7 * R / 8))) := inferInstance
    letI : InnerProductSpace ℝ
      (HsZero d s (Ω ∩ Metric.ball x₀ (7 * R / 8))) := inferInstance
    ∃ W : Lp (HsZero d s (Ω ∩ Metric.ball x₀ (7 * R / 8))) 2
        (volume.restrict (Ioo a b)),
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        (Hs.toL2 s (W t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => ballCutoff x₀ R hR x * u (t, x)) := by
  let I : Set ℝ := Ioo a b
  let N : Set (Space d) := Metric.ball x₀ R
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hND : N \ (Ω ∩ N) = N \ Ω := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hzeroD : u =ᵐ[volume.restrict (I ×ˢ (N \ (Ω ∩ N)))] 0 := by
    rw [hND]
    exact hzero
  have hdata :=
    publicWeak_localZero_regionalData hd hs0 a b K (Ω ∩ N) N u f hu hN hzeroD
  exact ballCutoff_zeroEnergyPath_of_exactRegional hd hs0 hs1 I x₀ R hR
    Ω hΩ u hu.2.2.2.1 hdata.1 hdata.2.1 hzero

end MathLeanDirichletHeatKernelBounds.Internal.Variational
