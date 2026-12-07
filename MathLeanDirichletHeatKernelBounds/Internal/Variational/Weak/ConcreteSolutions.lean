/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.ExtendedForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedSolver
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicUniqueness
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.ConcreteSolutions

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped InnerProductSpace ENNReal

/-- Construct a concrete zero-exterior path from the Gårding solver with an
actual domain L² pivot. Every section is the continuous H trace, including
the prescribed initial datum and the final trace. -/
theorem dirichlet_parabolic_spacetime_representative
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (D : Set (Space d)) (hD : MeasurableSet D)
    (T : HilbertTriple V (Lp ℝ 2 ((volume : Measure (Space d)).restrict D)))
    (A : MeasurableEnergyForm T)
    {a b : ℝ} (hab : a < b)
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (h₀ : Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) :
    ∃ (w : Lp V 2 (timeAverageMeasure a b))
      (g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
      (h : ℝ → Lp ℝ 2 ((volume : Measure (Space d)).restrict D))
      (U u : SpaceTime d → ℝ),
      IsParabolicSolution T A a b F h₀ w g h ∧
      StronglyMeasurable U ∧
      u =ᵐ[volume.restrict (Ioo a b ×ˢ univ)] U ∧
      AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)) ∧
      (∀ t x, x ∉ D → u (t, x) = 0) ∧
      (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = h t) ∧
      (∃ hm : MemLp (fun x => u (a, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (a, x)) = h₀) ∧
      (∃ hm : MemLp (fun x => u (b, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (b, x)) = h b) := by
  obtain ⟨w, ⟨g, h, hsol⟩, _⟩ := parabolic_dirichlet_exists_unique T A hab F h₀
  obtain ⟨U, u, hU, hueq, hum, hu0, hus⟩ :=
    continuousL2_zeroExterior_spacetime_representative volume D hD h hsol.2.2.1
  have hmeasure : (volume.restrict (Ioo a b)).prod (volume : Measure (Space d)) =
      volume.restrict (Ioo a b ×ˢ univ) := by
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using
      (Measure.prod_restrict (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (Space d))) (Ioo a b) univ)
  rw [hmeasure] at hueq hum
  refine ⟨w, g, h, U, u, hsol, hU, hueq, hum, hu0,
    fun t _ => hus t, ?_, hus b⟩
  obtain ⟨hm, hmt⟩ := hus a
  exact ⟨hm, hmt.trans hsol.2.2.2.2⟩

/-- Apply the representative construction to a continuous H trace of an
actual zero-exterior energy path. The concrete sections have finite energy
at a.e. time; no energy regularity is asserted at the exceptional times. -/
theorem energy_path_spacetime_representative
    {d : ℕ} {s : ℝ} (D : Set (Space d)) (hD : MeasurableSet D)
    {a b : ℝ} (w : ℝ → HsZero d s D)
    (_hw : MemLp w 2 (volume.restrict (Ioo a b)))
    (h : ℝ → Lp ℝ 2 ((volume : Measure (Space d)).restrict D))
    (hh : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[volume.restrict (Ioo a b)] (fun t => HsZero.toL2Domain s D (w t))) :
    ∃ u : SpaceTime d → ℝ,
      AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)) ∧
      (∀ t x, x ∉ D → u (t, x) = 0) ∧
      (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = h t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        fractionalEnergy s univ univ (fun x => u (t, x)) < ∞) := by
  obtain ⟨U, u, _, _, hum, hu0, hus⟩ :=
    continuousL2_zeroExterior_spacetime_representative volume D hD h hh
  have hmeasure : (volume.restrict (Ioo a b)).prod (volume : Measure (Space d)) =
      volume.restrict (Ioo a b ×ˢ univ) := by
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using
      (Measure.prod_restrict (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (Space d))) (Ioo a b) univ)
  rw [hmeasure] at hum
  refine ⟨u, hum, hu0, hus, ?_⟩
  filter_upwards [hae] with t ht
  obtain ⟨hm, hmt⟩ := hus t
  have he : (fun x => u (t, x)) =ᵐ[volume.restrict D]
      (Hs.toL2 s (w t : Hs d s) : Space d → ℝ) := by
    have hsec := hm.coeFn_toLp
    rw [hmt, ht] at hsec
    exact hsec.symm.trans (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (w t : Hs d s)))
  have hglobal : (fun x => u (t, x)) =ᵐ[volume]
      (Hs.toL2 s (w t : Hs d s) : Space d → ℝ) := by
    apply ae_of_ae_restrict_of_ae_restrict_compl D he
    have hzero : (fun x => u (t, x)) =ᵐ[volume.restrict Dᶜ] 0 := by
      filter_upwards [ae_restrict_mem hD.compl] with x hx
      exact hu0 t x hx
    exact hzero.trans (HsZero.exterior_ae_zero s D (w t)).symm
  rw [fractionalEnergy_congr_ae s univ univ hglobal]
  exact (Hs.memHs_rep s (w t : Hs d s)).2

/-- Solve with arbitrary domain L² initial data and construct the concrete
zero-exterior representative attaining the public all-time initial trace. -/
theorem dirichlet_parabolic_zeroExterior_initialTrace
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (D : Set (Space d)) (hD : MeasurableSet D)
    (T : HilbertTriple V (Lp ℝ 2 ((volume : Measure (Space d)).restrict D)))
    (A : MeasurableEnergyForm T) {b : ℝ} (hb : 0 < b)
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure 0 b))
    (h₀ : Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) :
    ∃ (w : Lp V 2 (timeAverageMeasure 0 b))
      (g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure 0 b))
      (h : ℝ → Lp ℝ 2 ((volume : Measure (Space d)).restrict D))
      (u : SpaceTime d → ℝ),
      IsParabolicSolution T A 0 b F h₀ w g h ∧
      AEStronglyMeasurable u (volume.restrict (Ioo 0 b ×ˢ univ)) ∧
      (∀ t x, x ∉ D → u (t, x) = 0) ∧
      (∀ t ∈ Icc 0 b, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = h t) ∧
      HasInitialTrace D u h₀ := by
  obtain ⟨w, g, h, U, u, hsol, _, _, hum, hu0, hus, _, _⟩ :=
    dirichlet_parabolic_spacetime_representative D hD T A hb F h₀
  refine ⟨w, g, h, u, hsol, hum, hu0, hus, ?_⟩
  apply energyRepresentative_hasInitialTrace D hb u h hsol.2.2.1 hus h₀ (Lp.memLp h₀)
  exact (Lp.toLp_coeFn h₀ (Lp.memLp h₀)).trans hsol.2.2.2.2.symm

/-- A zero-exterior L² energy path and its continuous trace determine a concrete representative,
including the initial section for an arbitrary L² datum. -/
theorem energy_path_zeroExterior_initialTrace
    {d : ℕ} {s : ℝ} (hs : 0 < s)
    (D : Set (Space d)) (hD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    {b : ℝ} (hb : 0 < b)
    (w : ℝ → HsZero d s D) (hw : MemLp w 2 (volume.restrict (Ioo 0 b)))
    (h : ℝ → Lp ℝ 2 ((volume : Measure (Space d)).restrict D))
    (hh : ContinuousOn h (Icc 0 b))
    (hae : h =ᵐ[volume.restrict (Ioo 0 b)] (fun t => HsZero.toL2Domain s D (w t)))
    (g₀ : Space d → ℝ) (hg₀ : MemLp g₀ 2 (volume.restrict D))
    (hinit : hg₀.toLp g₀ = h 0) :
    ∃ u : SpaceTime d → ℝ,
      AEStronglyMeasurable u (volume.restrict (Ioo 0 b ×ˢ univ)) ∧
      (∀ t x, x ∉ D → u (t, x) = 0) ∧
      (∀ t ∈ Icc 0 b, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = h t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 b),
        (fun x => u (t, x)) =ᵐ[volume] ⇑(Hs.toL2 s (w t : Hs d s))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 b), MemHs s (fun x => u (t, x))) ∧
      (∫⁻ t in Ioo 0 b, fractionalEnergy s univ univ (fun x => u (t, x))) < ∞ ∧
      mixedLpNorm ∞ 2 (Ioo 0 b) D u < ∞ ∧
      mixedLpNorm 2 2 (Ioo 0 b) D u < ∞ ∧
      (∫⁻ t in Ioo 0 b, weightedTailNorm s (fun x => u (t, x))) ≤
        mixedLpNorm 2 2 (Ioo 0 b) D u *
          (volume (Ioo 0 b)) ^ (1 / 2 : ℝ) * (volume D) ^ (1 / 2 : ℝ) ∧
      (∫⁻ t in Ioo 0 b, weightedTailNorm s (fun x => u (t, x))) < ∞ ∧
      HasInitialTrace D u g₀ := by
  obtain ⟨u, hum, hu0, hus, hrep, hV, hE, hInf, hTwo, htail, htailfin⟩ :=
    energyRepresentative_zeroExterior (by positivity) D hD hbD w hw h hh hae
  exact ⟨u, hum, hu0, hus, hrep, hV, hE, hInf, hTwo, htail, htailfin,
    energyRepresentative_hasInitialTrace D hb u h hh hus g₀ hg₀ hinit⟩

/-- Specialize the constructed public initial trace to the actual bounded-open
kernel form and arbitrary L²(D) initial datum. -/
theorem boundedOpen_kernel_zeroExterior_initialTrace
    {d : ℕ} (hd : 0 < d) {s «λ» Λ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) {b : ℝ} (hb : 0 < b)
    (F : Lp ((HsZero d s D) →L[ℝ] ℝ) 2 (timeAverageMeasure 0 b))
    (h₀ : Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    let T := energyTriple hd s hs0 hs1 D hD
    let A := kernelEnergyForm hd hs0 hs1 D hD hbD hK hlambda hΛ
    ∃ (w : Lp (HsZero d s D) 2 (timeAverageMeasure 0 b))
      (g : Lp ((HsZero d s D) →L[ℝ] ℝ) 2 (timeAverageMeasure 0 b))
      (h : ℝ → Lp ℝ 2 ((volume : Measure (Space d)).restrict D))
      (u : SpaceTime d → ℝ),
      IsParabolicSolution T A 0 b F h₀ w g h ∧
      AEStronglyMeasurable u (volume.restrict (Ioo 0 b ×ˢ univ)) ∧
      (∀ t x, x ∉ D → u (t, x) = 0) ∧
      (∀ t ∈ Icc 0 b, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = h t) ∧
      HasInitialTrace D u h₀ := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  exact dirichlet_parabolic_zeroExterior_initialTrace D hD.measurableSet
    (energyTriple hd s hs0 hs1 D hD)
    (kernelEnergyForm hd hs0 hs1 D hD hbD hK hlambda hΛ) hb F h₀

/-- Apply the shifted trace theorem to the representative selected from an
actual energy path, with an arbitrary starting time and only L² initial data. -/
theorem energy_path_shiftedInitialTrace
    {d : ℕ} {s : ℝ} (hs : 0 < s)
    (D : Set (Space d)) (hD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b)
    (w : ℝ → HsZero d s D) (hw : MemLp w 2 (volume.restrict (Ioo a b)))
    (h : ℝ → Lp ℝ 2 ((volume : Measure (Space d)).restrict D))
    (hh : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[volume.restrict (Ioo a b)] (fun t => HsZero.toL2Domain s D (w t)))
    (g₀ : Space d → ℝ) (hg₀ : MemLp g₀ 2 (volume.restrict D))
    (hinit : hg₀.toLp g₀ = h a) :
    ∃ u : SpaceTime d → ℝ,
      AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)) ∧
      (∀ t x, x ∉ D → u (t, x) = 0) ∧
      ∀ B : Set (Space d), B ⊆ D →
        Filter.Tendsto (fun t => eLpNorm (fun x => u (t, x) - g₀ x) 2 (volume.restrict B))
          (nhdsWithin a (Ioi a)) (nhds 0) := by
  obtain ⟨u, hum, hu0, hus, _⟩ :=
    energyRepresentative_zeroExterior (by positivity) D hD hbD w hw h hh hae
  exact ⟨u, hum, hu0, fun B hBD =>
    energyRepresentative_shiftedInitialTrace D hab u h hh hus g₀ hg₀ hinit B hBD⟩

open scoped ContDiff in
/-- An actual public solution accepts every energy vector, via its pointwise
zero extension, and satisfies the scalar distributional variational equation. -/
theorem public_solution_arbitrary_energy_tensor
    {d : ℕ} {s : ℝ} {I : Set ℝ} {D : Set (Space d)} {K : Kernel d}
    {u f : SpaceTime d → ℝ} (hu : IsWeakSolution s K I D u f)
    (v : HsZero d s D) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hI : tsupport η ⊆ I) :
    (energyTestRep v =ᵐ[volume] (Hs.toL2 s (v : Hs d s) : Space d → ℝ)) ∧
    MemHs s (energyTestRep v) ∧
    IsWeakTestFunction s I D (fun z => η z.1 * energyTestRep v z.2)
      (fun z => deriv η z.1 * energyTestRep v z.2) ∧
    Integrable (fun z => u z * (deriv η z.1 * energyTestRep v z.2))
      (volume.restrict (I ×ˢ D)) ∧
    Integrable (fun z => f z * (η z.1 * energyTestRep v z.2))
      (volume.restrict (I ×ˢ D)) ∧
    -(∫ t in I, deriv η t * ∫ x in D, u (t, x) * energyTestRep v x) +
      (∫ t in I, η t * energyForm K t (fun x => u (t, x)) (energyTestRep v)) =
      ∫ t in I, η t * ∫ x in D, f (t, x) * energyTestRep v x := by
  have hv := energyTestRep_spec hu.2.1.measurableSet v
  have ht := energyTensor_isWeakTestFunction hu.2.1.measurableSet hu.2.2.1
    I v η hη hc hI
  have hw := hu.2.2.2.2.2.2.2.2.2 _ _ ht
  exact ⟨hv.1, hv.2.1, ht, hw.1, hw.2.1,
    publicWeak_tensor_identity hu v η hη hc hI⟩

/-- Construct the zero-exterior representative from a genuine L² energy path
and its continuous H trace, then prove all three public absolute-integrability
clauses for every public test and a concrete L² source. -/
theorem energy_path_publicTest_integrability
    {d : ℕ} {s Λ : ℝ} (hs : 0 ≤ (d : ℝ) + 2 * s)
    (D : Set (Space d)) (hD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    {a b : ℝ} (w : ℝ → HsZero d s D)
    (hw : MemLp w 2 (volume.restrict (Ioo a b)))
    (h : ℝ → Lp ℝ 2 (volume.restrict D)) (hh : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[volume.restrict (Ioo a b)] (fun t => HsZero.toL2Domain s D (w t)))
    (f : SpaceTime d → ℝ) (hf : MemLp f 2 (volume.restrict (Ioo a b ×ˢ D)))
    (K : Kernel d) (hΛ : 0 ≤ Λ)
    (hKm : Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) :
    ∃ u : SpaceTime d → ℝ,
      AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)) ∧
      (∀ t x, x ∉ D → u (t, x) = 0) ∧
      (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = h t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (fun x => u (t, x)) =ᵐ[volume] ⇑(Hs.toL2 s (w t : Hs d s))) ∧
      ∀ φ φt, IsWeakTestFunction s (Ioo a b) D φ φt →
        Integrable (fun z => u z * φt z) (volume.restrict (Ioo a b ×ˢ D)) ∧
        Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
        Integrable (fun z : ℝ × Space d × Space d =>
          (u (z.1, z.2.1) - u (z.1, z.2.2)) *
            (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal)
          (volume.restrict (Ioo a b ×ˢ univ)) ∧
        Integrable (fun t => energyForm K t (fun x => u (t, x)) (fun x => φ (t, x)))
          (volume.restrict (Ioo a b)) := by
  obtain ⟨u, hum, hu0, hsec, hrep, _, huE, _⟩ :=
    energyRepresentative_zeroExterior hs D hD hbD w hw h hh hae
  have hwHs : MemLp (fun t => (w t : Hs d s)) 2 (volume.restrict (Ioo a b)) :=
    hw.of_le (continuous_subtypeVal.comp_aestronglyMeasurable hw.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ => le_rfl)
  have hL2 : MemLp u 2 (volume.restrict (Ioo a b ×ˢ univ)) :=
    (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2
      (energyRepresentative_integratedEnergy (fun t => (w t : Hs d s))
        hwHs u hum hrep).1
  have hLD : MemLp u 2 (volume.restrict (Ioo a b ×ˢ D)) :=
    hL2.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)
  refine ⟨u, hum, hu0, hsec, hrep, ?_⟩
  intro φ φt hφ
  have hp := publicTest_l2Pair_integrable hLD hf hφ
  have hfull := publicTest_fullPair_integrable hΛ hKm hK hum huE hφ
  exact ⟨hp.1, hp.2, hfull, (energyForm_integrable_of_fullPair hfull).1⟩

/-- The derivative lifted from an arbitrary public test supplies an actual
continuous variational trace, with both compact-support endpoint values zero. -/
theorem public_test_energyTimeTrace
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) {D : Set (Space d)} (hD : IsOpen D)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s (Ioo a b) D φ φt) :
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict D),
      ContinuousOn h (Icc a b) ∧ h a = 0 ∧ h b = 0 ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φ (t, x))) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let T := energyTriple hd s hs0 hs1 D hD
  let Q := (Hs.toL2CLM (d := d) s).comp (HsZero d s D).subtypeL
  obtain ⟨v, hv⟩ := publicTest_energyPath hφ
  obtain ⟨k, g, _, _, hdv⟩ := publicTest_energyTimeDerivative T Q rfl hφ v hv
  obtain ⟨h, hc, he⟩ := energy_timeTrace_ae T a b hab v g hdv
  have hrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φ (t, x)) := by
    filter_upwards [he, hv] with t ht hv
    rw [ht]
    exact (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v t : Hs d s))).trans
      (hv.filter_mono (ae_mono Measure.restrict_le_self))
  obtain ⟨ha, hb⟩ := publicTest_zero_endpointTrace hab hφ h hc hrep
  exact ⟨h, hc, ha, hb, hrep⟩

/-- Applying full-test integration by parts to the constructed energy path of
the public test itself gives the zero time pairing forced by compact support. -/
theorem public_test_timePair_zero
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) {D : Set (Space d)} (hD : IsOpen D)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s (Ioo a b) D φ φt) :
    (∫ t in Ioo a b, ∫ x in D, φ (t, x) * φt (t, x)) = 0 := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  generalize hTeq : energyTriple hd s hs0 hs1 D hD = T
  let Q := (Hs.toL2CLM (d := d) s).comp (HsZero d s D).subtypeL
  have hT : T.inclusion =
      (LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D).comp Q := by
    rw [← hTeq]
    rfl
  obtain ⟨v, hv⟩ := publicTest_energyPath hφ
  obtain ⟨k, g, hk, hg, hw⟩ := publicTest_energyTimeDerivative T Q hT hφ v hv
  have hvD : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (T.inclusion (v t) : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => φ (t, x)) := by
    filter_upwards [hv] with t ht
    have hIv : T.inclusion (v t) = HsZero.toL2Domain s D (v t) := by
      rw [← hTeq]
      rfl
    rw [hIv]
    exact (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v t : Hs d s))).trans
      (ht.filter_mono (ae_mono Measure.restrict_le_self))
  have hi := publicTest_energy_ibp hab T Q hT hφ v hv ⟨(v, g), hw⟩ φ hvD
  have heq : (∫ t in Ioo a b, g t (v t)) =
      ∫ t in Ioo a b, ∫ x in D, φ (t, x) * φt (t, x) := by
    apply integral_congr_ae
    filter_upwards [hg, hk, hvD] with t hg hk hvD
    have hp := congrArg (fun L : HsZero d s D →L[ℝ] ℝ => L (v t)) hg
    change g t (v t) = inner ℝ (k t) (T.inclusion (v t)) at hp
    rw [hp, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hk, hvD] with x hk hvD
    simp only [RCLike.inner_apply, conj_trivial, hk, hvD]
  change -(∫ t in Ioo a b, ∫ x in D, φ (t, x) * φt (t, x)) =
    ∫ t in Ioo a b, g t (v t) at hi
  rw [heq] at hi
  linarith only [hi]

/-- Actual function data produce a zero-exterior solution for every public
test and the all-time public initial trace. No variational solution or forcing
representation is assumed by this consumer. -/
theorem boundedOpen_l2Source_publicSolution
    {d : ℕ} (hd : 0 < d) {s «λ» Λ b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hb : 0 < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (f : SpaceTime d → ℝ) (hf : MemLp f 2 (volume.restrict (Ioo 0 b ×ˢ D)))
    (g₀ : Space d → ℝ) (hg₀ : MemLp g₀ 2 (volume.restrict D)) :
    ∃ u : SpaceTime d → ℝ, IsWeakSolution s K (Ioo 0 b) D u f ∧
      (∀ t x, x ∉ D → u (t, x) = 0) ∧ HasInitialTrace D u g₀ := by
  obtain ⟨u, h, hu, hu0, hh, hi, hsec⟩ := l2Source_weakSolution_exists
    hd hs0 hs1 hb D hD hbD hK hlambda hΛ f hf (hg₀.toLp g₀)
  exact ⟨u, hu, hu0,
    energyRepresentative_hasInitialTrace D hb u h hh hsec g₀ hg₀ hi.symm⟩

/-- A genuine strict mixed source, possibly outside L² in spacetime, gives
bounded-source public solutions. The SAME source sequence converges against
every public test; no limiting solution or its time derivative is assumed. -/
theorem boundedOpen_mixedSource_approximatingSolutions
    {d : ℕ} {s «λ» Λ : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (D : Set (Space d)) (hD : IsOpen D) (hDB : D ⊆ Metric.ball x₀ R)
    {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (f : SpaceTime d → ℝ) (hf : Measurable f)
    (hfN : mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀) D f < ∞)
    (h₀ : Lp ℝ 2 (volume.restrict D)) :
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    (∀ n, ∃ (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume.restrict D)),
      IsWeakSolution s K I D u (boundedSourceApprox f n) ∧
      (∀ t x, x ∉ D → u (t, x) = 0) ∧
      ContinuousOn h (Icc (t₀ - R ^ (2 * s)) t₀) ∧
      h (t₀ - R ^ (2 * s)) = h₀ ∧
      (∀ t ∈ Icc (t₀ - R ^ (2 * s)) t₀,
        ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
          hm.toLp (fun x => u (t, x)) = h t)) ∧
    ∀ φ φt, IsWeakTestFunction s I D φ φt →
      Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
      (∀ n, Integrable (fun z => boundedSourceApprox f n z * φ z)
        (volume.restrict (I ×ˢ D))) ∧
      Filter.Tendsto (fun n => ∫ z in I ×ˢ D, boundedSourceApprox f n z * φ z)
        Filter.atTop (nhds (∫ z in I ×ˢ D, f z * φ z)) := by
  intro I
  obtain ⟨happrox, hpair⟩ := publicTest_mixedSource_approximation hs hd
    q q' r r' hforcing R hR t₀ x₀ D hD hDB f hf hfN
  refine ⟨?_, hpair⟩
  intro n
  have hd0 : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith [hs.1])
  exact l2Source_weakSolution_exists hd0 hs.1 hs.2
    (sub_lt_self _ (Real.rpow_pos_of_pos hR _)) D hD
    (Metric.isBounded_ball.subset hDB) hK hlambda hΛ
    (boundedSourceApprox f n) (happrox n).2.2 h₀

/-- An arbitrary public test is the H-valued primitive of its represented
public derivative, and compact time support forces that derivative to have
zero Bochner integral. No H-valued derivative is assumed for a solution. -/
theorem public_test_H1_primitive
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) {D : Set (Space d)} (hD : IsOpen D)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s (Ioo a b) D φ φt) :
    ∃ k : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)),
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φt (t, x))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (((∫ τ in a..t, k τ) : Lp ℝ 2 (volume.restrict D)) : Space d → ℝ)
          =ᵐ[volume.restrict D]
          (fun x => φ (t, x))) ∧
      (∫ τ in a..b, k τ) = 0 := by
  obtain ⟨h, k, _, _, ha, _, hrep, hk, hinc, hzero⟩ :=
    publicTest_H1_trace hd hs0 hs1 hab hD hφ
  refine ⟨k, hk, ?_, hzero⟩
  filter_upwards [hrep, ae_restrict_mem measurableSet_Ioo] with t ht htI
  have heq := hinc a (left_mem_Icc.mpr hab.le) t (Ioo_subset_Icc_self htI)
  rw [ha, sub_zero] at heq
  rw [← heq]
  exact ht

-- The concrete graph-space instances occur in the four existential binders
-- and in both smoothing norms, requiring extra elaboration heartbeats.
set_option maxHeartbeats 800000 in
-- The proof elaborates concrete energy instances and their test pairings.
open scoped ContDiff in
/-- Starting only with a public test, construct smooth energy paths and
H-valued derivatives with simultaneous mean-square convergence. On each
interior closed interval these are actual derivatives for all sufficiently
large indices, rather than unrelated approximations of the two inputs. -/
theorem public_test_local_H1_smoothing
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) {D : Set (Space d)} (hD : IsOpen D)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s (Ioo a b) D φ φt) :
    ∃ (v : ℝ → HsZero d s D)
      (k : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)))
      (U : ℕ → ℝ → HsZero d s D) (K : ℕ → ℝ → Lp ℝ 2 (volume.restrict D)),
      MemLp v 2 (volume.restrict (Ioo a b)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => φ (t, x))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φt (t, x))) ∧
      (∀ n, ContDiff ℝ ∞ (U n) ∧ ContDiff ℝ ∞ (K n) ∧
        MemLp (U n) 2 (volume.restrict (Ioo a b)) ∧
        MemLp (K n) 2 (volume.restrict (Ioo a b))) ∧
      (∀ c e : ℝ, a < c → e < b →
        ∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Icc c e,
          HasDerivAt (fun τ => HsZero.toL2Domain s D (U n τ)) (K n t) t) ∧
      Filter.Tendsto (fun n =>
        (∫ t in Ioo a b, ‖U n t - v t‖ ^ 2) +
          ∫ t in Ioo a b, ‖K n t - k t‖ ^ 2)
        Filter.atTop (nhds (0 : ℝ)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let T := energyTriple hd s hs0 hs1 D hD
  let Q := (Hs.toL2CLM (d := d) s).comp (HsZero d s D).subtypeL
  have hT : T.inclusion =
      (LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D).comp Q := by
    rfl
  obtain ⟨v, hv⟩ := publicTest_energyPath hφ
  obtain ⟨k, g, hk, hg, hw⟩ := publicTest_energyTimeDerivative (d := d) (s := s) (I := Ioo a b)
    (D := D) T Q hT hφ v hv
  obtain ⟨U, K, hsm, hder, hlim⟩ :=
    energyTime_pivotDerivative_mollification T hab v g k hw hg
  refine ⟨(v : ℝ → HsZero d s D), k, U, K, Lp.memLp v, hv, hk, hsm, ?_, hlim⟩
  exact hder

-- Dependent finite families and repeated concrete graph-space instances
-- require additional elaboration heartbeats in this combined application.
set_option maxHeartbeats 1600000 in
-- The proof elaborates concrete energy instances and their test pairings.
open scoped ContDiff in
/-- From an arbitrary public test, construct its simultaneous V/H time
regularizations and finite tensor approximations of each compact-time
localized regularization. The latter converge on the whole time axis,
including their actual H-valued derivatives, and every coefficient remains
smooth with compact support inside the original interval. -/
theorem public_test_localized_finiteTensor
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) {D : Set (Space d)} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s (Ioo a b) D φ φt)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Ioo a b) :
    ∃ (v : ℝ → HsZero d s D)
      (k : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)))
      (U : ℕ → ℝ → HsZero d s D) (K : ℕ → ℝ → Lp ℝ 2 (volume.restrict D)),
      MemLp v 2 (volume.restrict (Ioo a b)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => φ (t, x))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φt (t, x))) ∧
      (∀ c e : ℝ, a < c → e < b →
        ∀ᶠ m : ℕ in Filter.atTop, ∀ t ∈ Icc c e,
          HasDerivAt (fun τ => HsZero.toL2Domain s D (U m τ)) (K m t) t) ∧
      Filter.Tendsto (fun m =>
        (∫ t in Ioo a b, ‖U m t - v t‖ ^ 2) +
          ∫ t in Ioo a b, ‖K m t - k t‖ ^ 2)
        Filter.atTop (nhds (0 : ℝ)) ∧
      ∀ m, ∃ (N : ℕ → ℕ) (w : (n : ℕ) → Fin (N n) → HsZero d s D)
        (η : (n : ℕ) → Fin (N n) → ℝ → ℝ),
        (∀ n i, ContDiff ℝ ∞ (η n i) ∧ HasCompactSupport (η n i) ∧
          tsupport (η n i) ⊆ Ioo a b ∧
          IsWeakTestFunction s (Ioo a b) D
            (fun z => η n i z.1 * energyTestRep (w n i) z.2)
            (fun z => deriv (η n i) z.1 * energyTestRep (w n i) z.2)) ∧
        (∀ n t, HasDerivAt
          (fun τ => HsZero.toL2Domain s D (∑ i, η n i τ • w n i))
          (HsZero.toL2Domain s D (∑ i, deriv (η n i) t • w n i)) t) ∧
        Filter.Tendsto (fun n =>
          (∫ t, ‖(∑ i, η n i t • w n i) - χ t • U m t‖ ^ 2) +
          ∫ t, ‖HsZero.toL2Domain s D (∑ i, deriv (η n i) t • w n i) -
            HsZero.toL2Domain s D (deriv (fun τ => χ τ • U m τ) t)‖ ^ 2)
          Filter.atTop (nhds (0 : ℝ)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  obtain ⟨v, k, U, K, hv, hrep, hk, hsm, hder, hlim⟩ :=
    public_test_local_H1_smoothing hd hs0 hs1 hab hD hφ
  refine ⟨v, k, U, K, hv, hrep, hk, hder, hlim, ?_⟩
  intro m
  have hsupp : tsupport (fun t => χ t • U m t) ⊆ tsupport χ :=
    tsupport_smul_subset_left χ (U m)
  have hcompact : HasCompactSupport (fun t => χ t • U m t) :=
    hχc.mono' ((subset_tsupport _).trans hsupp)
  obtain ⟨N, w, η, hη, hdη, happrox⟩ :=
    compactSmoothPath_finiteTensor_approximation (HsZero.toL2DomainCLM s D)
      (hχ.smul (hsm m).1) hcompact (hsupp.trans hχs)
  refine ⟨N, w, η, ?_, ?_, happrox⟩
  · intro n i
    have hs := ((hη n i).2.2.trans hsupp).trans hχs
    exact ⟨(hη n i).1, (hη n i).2.1, hs,
      energyTensor_isWeakTestFunction hD.measurableSet hbD (Ioo a b)
        (w n i) (η n i) (hη n i).1 (hη n i).2.1 hs⟩
  · intro n t
    exact (HsZero.toL2DomainCLM s D).hasFDerivAt.comp_hasDerivAt t (hdη n t)

-- The concrete graph-space coercions and repeated Lp instances need extra
-- elaboration heartbeats when specializing the abstract approximation theorem.
set_option maxHeartbeats 1600000 in
-- The proof elaborates concrete energy instances and their test pairings.
open scoped ContDiff in
/-- Arbitrary public tests, with no additional regularity, admit compact-time
smooth energy paths converging globally together with their actual H derivatives.
The construction chooses its own support-preserving cutoff. -/
theorem public_test_compact_H1_approximation
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) {D : Set (Space d)} (hD : IsOpen D)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s (Ioo a b) D φ φt) :
    ∃ (v : ℝ → HsZero d s D)
      (k : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)))
      (W : ℕ → ℝ → HsZero d s D),
      MemLp v 2 (volume.restrict (Ioo a b)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => φ (t, x))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φt (t, x))) ∧
      (∀ n, ContDiff ℝ ∞ (W n) ∧ HasCompactSupport (W n) ∧
        tsupport (W n) ⊆ Ioo a b) ∧
      (∀ n t, HasDerivAt (fun τ => HsZero.toL2Domain s D (W n τ))
        (HsZero.toL2Domain s D (deriv (W n) t)) t) ∧
      Filter.Tendsto (fun n =>
        (∫ t, ‖W n t - (Ioo a b).indicator v t‖ ^ 2) +
        ∫ t, ‖HsZero.toL2Domain s D (deriv (W n) t) -
          (Ioo a b).indicator (k : ℝ → Lp ℝ 2 (volume.restrict D)) t‖ ^ 2)
        Filter.atTop (nhds (0 : ℝ)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let T := energyTriple hd s hs0 hs1 D hD
  let Q := (Hs.toL2CLM (d := d) s).comp (HsZero d s D).subtypeL
  obtain ⟨v, hv⟩ := publicTest_energyPath hφ
  obtain ⟨k, W, hk, hW, hdW, hlim⟩ :=
    publicTest_compact_H1_approximation hab T Q rfl hφ v hv
  exact ⟨v, k, W, Lp.memLp v, hv, hk, hW, hdW, hlim⟩

-- The dependent finite families and concrete graph-space instances require
-- additional elaboration heartbeats in this application.
set_option maxHeartbeats 1600000 in
-- The proof elaborates concrete energy instances and their test pairings.
open scoped ContDiff in
/-- Construct one finite-tensor sequence from an arbitrary public test on the
actual zero-exterior triple. Its V paths and H derivatives converge globally
to the original zero extensions, and every tensor factor is admissible. -/
theorem public_test_finiteTensor_approximation
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) {D : Set (Space d)} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s (Ioo a b) D φ φt) :
    ∃ (v : ℝ → HsZero d s D)
      (k : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)))
      (N : ℕ → ℕ) (w : (n : ℕ) → Fin (N n) → HsZero d s D)
      (η : (n : ℕ) → Fin (N n) → ℝ → ℝ),
      MemLp v 2 (volume.restrict (Ioo a b)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => φ (t, x))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φt (t, x))) ∧
      (∀ n i, ContDiff ℝ ∞ (η n i) ∧ HasCompactSupport (η n i) ∧
        tsupport (η n i) ⊆ Ioo a b ∧
        IsWeakTestFunction s (Ioo a b) D
          (fun z => η n i z.1 * energyTestRep (w n i) z.2)
          (fun z => deriv (η n i) z.1 * energyTestRep (w n i) z.2)) ∧
      (∀ n, IsWeakTestFunction s (Ioo a b) D
        (fun z => ∑ i, η n i z.1 * energyTestRep (w n i) z.2)
        (fun z => ∑ i, deriv (η n i) z.1 * energyTestRep (w n i) z.2)) ∧
      (∀ n t, HasDerivAt
        (fun τ => HsZero.toL2Domain s D (∑ i, η n i τ • w n i))
        (HsZero.toL2Domain s D (∑ i, deriv (η n i) t • w n i)) t) ∧
      Filter.Tendsto (fun n =>
        (∫ t, ‖(∑ i, η n i t • w n i) - (Ioo a b).indicator v t‖ ^ 2) +
        ∫ t, ‖HsZero.toL2Domain s D (∑ i, deriv (η n i) t • w n i) -
          (Ioo a b).indicator (k : ℝ → Lp ℝ 2 (volume.restrict D)) t‖ ^ 2)
        Filter.atTop (nhds (0 : ℝ)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let T := energyTriple hd s hs0 hs1 D hD
  let Q := (Hs.toL2CLM (d := d) s).comp (HsZero d s D).subtypeL
  obtain ⟨v, hv⟩ := publicTest_energyPath hφ
  obtain ⟨k, N, w, η, hk, hη, hdη, hlim⟩ :=
    publicTest_finiteTensor_approximation hab T Q rfl hφ v hv
  refine ⟨v, k, N, w, η, Lp.memLp v, hv, hk, ?_, ?_, hdη, hlim⟩
  · intro n i
    exact ⟨(hη n i).1, (hη n i).2.1, (hη n i).2.2,
      energyTensor_isWeakTestFunction hD.measurableSet hbD (Ioo a b)
        (w n i) (η n i) (hη n i).1 (hη n i).2.1 (hη n i).2.2⟩
  · intro n
    exact energyFiniteTensor_isWeakTestFunction hD.measurableSet hbD (Ioo a b)
      (w n) (η n) (hη n)

-- Dependent finite families and concrete graph norms need extra elaboration heartbeats.
set_option maxHeartbeats 1600000 in
-- The proof elaborates concrete energy instances and their test pairings.
open scoped ContDiff in
/-- Starting from an arbitrary public test, construct admissible finite tensors
whose full integrated fractional-energy error is finite and tends to zero. -/
theorem public_test_finiteTensor_energy_convergence
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) {D : Set (Space d)} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s (Ioo a b) D φ φt) :
    ∃ (N : ℕ → ℕ) (w : (n : ℕ) → Fin (N n) → HsZero d s D)
      (η : (n : ℕ) → Fin (N n) → ℝ → ℝ),
      (∀ n i, ContDiff ℝ ∞ (η n i) ∧ HasCompactSupport (η n i) ∧
        tsupport (η n i) ⊆ Ioo a b) ∧
      (∀ n, IsWeakTestFunction s (Ioo a b) D
        (fun z => ∑ i, η n i z.1 * energyTestRep (w n i) z.2)
        (fun z => ∑ i, deriv (η n i) z.1 * energyTestRep (w n i) z.2)) ∧
      (∀ n, (∫⁻ t in Ioo a b, fractionalEnergy s univ univ
        (fun x => (∑ i, η n i t * energyTestRep (w n i) x) - φ (t, x))) < (∞ : ℝ≥0∞)) ∧
      Filter.Tendsto (fun n => ∫⁻ t in Ioo a b, fractionalEnergy s univ univ
        (fun x => (∑ i, η n i t * energyTestRep (w n i) x) - φ (t, x)))
        Filter.atTop (nhds (0 : ℝ≥0∞)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let T := energyTriple hd s hs0 hs1 D hD
  let Q := (Hs.toL2CLM (d := d) s).comp (HsZero d s D).subtypeL
  obtain ⟨v, hv⟩ := publicTest_energyPath hφ
  obtain ⟨k, N, w, η, _, hη, _, hlim⟩ :=
    publicTest_finiteTensor_approximation hab T Q rfl hφ v hv
  refine ⟨N, w, η, hη, fun n => energyFiniteTensor_isWeakTestFunction
    hD.measurableSet hbD (Ioo a b) (w n) (η n) (hη n), ?_⟩
  have hU (n) : MemLp (fun t => ∑ i, η n i t • w n i) 2 volume := by
    apply memLp_finsetSum
    intro i _
    exact ((hη n i).1.continuous.smul continuous_const).memLp_of_hasCompactSupport
      ((hη n i).2.1.comp_left (g := fun r : ℝ => r • w n i) (zero_smul ℝ _))
  have hlimV : Filter.Tendsto (fun n =>
      ∫ t, ‖(∑ i, η n i t • w n i) - (Ioo a b).indicator (v : ℝ → HsZero d s D) t‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ)) := by
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) _ hlim
    intro n
    exact le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))
  exact energyPath_L2_energy_convergence measurableSet_Ioo v (Lp.memLp v)
    (fun n t => ∑ i, η n i t • w n i) hU φ
    (fun n z => ∑ i, η n i z.1 * energyTestRep (w n i) z.2) hv
    (fun n => Filter.Eventually.of_forall fun t =>
      energyFiniteTensor_rep hD.measurableSet (w n) (fun i => η n i t)) hlimV

-- Concrete graph norms and dependent finite families need extra heartbeats.
set_option maxHeartbeats 1600000 in
-- The proof elaborates concrete energy instances and their test pairings.
open scoped ContDiff in
/-- From an arbitrary public test construct admissible finite tensors with
both vanishing full energy error and uniform convergence to its actual L² trace. -/
theorem public_test_finiteTensor_uniform_energy_convergence
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) {D : Set (Space d)} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s (Ioo a b) D φ φt) :
    ∃ (h : ℝ → Lp ℝ 2 (volume.restrict D))
      (N : ℕ → ℕ) (w : (n : ℕ) → Fin (N n) → HsZero d s D)
      (η : (n : ℕ) → Fin (N n) → ℝ → ℝ),
      ContinuousOn h (Icc a b) ∧ h a = 0 ∧ h b = 0 ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φ (t, x))) ∧
      (∀ n i, ContDiff ℝ ∞ (η n i) ∧ HasCompactSupport (η n i) ∧
        tsupport (η n i) ⊆ Ioo a b) ∧
      (∀ n, IsWeakTestFunction s (Ioo a b) D
        (fun z => ∑ i, η n i z.1 * energyTestRep (w n i) z.2)
        (fun z => ∑ i, deriv (η n i) z.1 * energyTestRep (w n i) z.2)) ∧
      (∀ n, (∫⁻ t in Ioo a b, fractionalEnergy s univ univ
        (fun x => (∑ i, η n i t * energyTestRep (w n i) x) - φ (t, x))) < (∞ : ℝ≥0∞)) ∧
      Filter.Tendsto (fun n => ∫⁻ t in Ioo a b, fractionalEnergy s univ univ
        (fun x => (∑ i, η n i t * energyTestRep (w n i) x) - φ (t, x)))
        Filter.atTop (nhds (0 : ℝ≥0∞)) ∧
      TendstoUniformlyOn
        (fun n t => HsZero.toL2Domain s D (∑ i, η n i t • w n i))
        h Filter.atTop (Icc a b) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  obtain ⟨v, h, k, N, w, η, hvL, hv, hc, ha, hb, hrep, _, hη, hlim, hu⟩ :=
    publicTest_finiteTensor_uniform_approximation hd hs0 hs1 hab hD hφ
  refine ⟨h, N, w, η, hc, ha, hb, hrep, hη,
    fun n => energyFiniteTensor_isWeakTestFunction hD.measurableSet hbD
      (Ioo a b) (w n) (η n) (hη n), ?_⟩
  have hU (n) : MemLp (fun t => ∑ i, η n i t • w n i) 2 volume := by
    apply memLp_finsetSum
    intro i _
    exact ((hη n i).1.continuous.smul continuous_const).memLp_of_hasCompactSupport
      ((hη n i).2.1.comp_left (g := fun r : ℝ => r • w n i) (zero_smul ℝ _))
  have hlimV : Filter.Tendsto (fun n =>
      ∫ t, ‖(∑ i, η n i t • w n i) - (Ioo a b).indicator
        (v : ℝ → HsZero d s D) t‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ)) := by
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) _ hlim
    intro n
    exact le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))
  have henergy := energyPath_L2_energy_convergence measurableSet_Ioo v hvL
    (fun n t => ∑ i, η n i t • w n i) hU φ
    (fun n z => ∑ i, η n i z.1 * energyTestRep (w n i) z.2) hv
    (fun n => Filter.Eventually.of_forall fun t =>
      energyFiniteTensor_rep hD.measurableSet (w n) (fun i => η n i t)) hlimV
  exact ⟨henergy.1, henergy.2, hu⟩

set_option maxHeartbeats 1600000 in
-- The proof elaborates concrete energy instances and their test pairings.
open scoped ContDiff in
/-- For an actual strict mixed source and an arbitrary public test, construct
admissible finite tensors with vanishing energy errors and convergent source
pairings. Both infinite source exponents and the full strict gap are allowed. -/
theorem public_test_finiteTensor_mixedSource_convergence
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (D : Set (Space d)) (hD : IsOpen D) (hDB : D ⊆ Metric.ball x₀ R)
    (f : SpaceTime d → ℝ) (hf : Measurable f)
    (hfN : mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀) D f < (∞ : ℝ≥0∞))
    (φ φt : SpaceTime d → ℝ)
    (hφ : IsWeakTestFunction s (Ioo (t₀ - R ^ (2 * s)) t₀) D φ φt) :
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    ∃ (N : ℕ → ℕ) (w : (n : ℕ) → Fin (N n) → HsZero d s D)
      (η : (n : ℕ) → Fin (N n) → ℝ → ℝ),
      (∀ n i, ContDiff ℝ ∞ (η n i) ∧ HasCompactSupport (η n i) ∧ tsupport (η n i) ⊆ I) ∧
      (∀ n, IsWeakTestFunction s I D
        (fun z => ∑ i, η n i z.1 * energyTestRep (w n i) z.2)
        (fun z => ∑ i, deriv (η n i) z.1 * energyTestRep (w n i) z.2)) ∧
      (∀ n, Integrable (fun z => f z * (∑ i, η n i z.1 * energyTestRep (w n i) z.2))
        (volume.restrict (I ×ˢ D))) ∧
      Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
      Filter.Tendsto (fun n => mixedLpNorm ∞ 2 I univ
        (fun z => (∑ i, η n i z.1 * energyTestRep (w n i) z.2) - φ z))
        Filter.atTop (nhds (0 : ℝ≥0∞)) ∧
      Filter.Tendsto (fun n => ∫⁻ t in I, fractionalEnergy s univ univ
        (fun x => (∑ i, η n i t * energyTestRep (w n i) x) - φ (t, x)))
        Filter.atTop (nhds (0 : ℝ≥0∞)) ∧
      Filter.Tendsto (fun n => ∫ z in I ×ˢ D,
        f z * (∑ i, η n i z.1 * energyTestRep (w n i) z.2))
        Filter.atTop (nhds (∫ z in I ×ˢ D, f z * φ z)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro I
  have hd0 : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith [hs.1])
  have hab : t₀ - R ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  obtain ⟨N, w, η, hη, ht, he, hE, hA⟩ :=
    publicTest_finiteTensor_energyNorm_approximation hd0 hs.1 hs.2 hab hD
      (Metric.isBounded_ball.subset hDB) hφ
  let ψ : ℕ → SpaceTime d → ℝ := fun n z => ∑ i, η n i z.1 * energyTestRep (w n i) z.2
  let ψt : ℕ → SpaceTime d → ℝ := fun n z => ∑ i, deriv (η n i) z.1 * energyTestRep (w n i) z.2
  obtain ⟨_, hlim⟩ := publicTest_mixedSource_testing_continuity hs hd q q' r r' hforcing
    R hR t₀ x₀ D hD hDB f hf hfN (fun n z => ψ n z - φ z)
      (fun n z => ψt n z - φt z) he hA hE
  obtain ⟨C, _, hbound⟩ := publicTest_mixedPair_bound hs hd q q' r r' hforcing 1 zero_lt_one
  have hi n := (hbound R hR t₀ x₀ D hD hDB f (ψ n) (ψt n) hf hfN (ht n)).1
  have hiφ := (hbound R hR t₀ x₀ D hD hDB f φ φt hf hfN hφ).1
  refine ⟨N, w, η, hη, ht, hi, hiφ, hA, hE, ?_⟩
  have heq n : (∫ z in I ×ˢ D, f z * (ψ n z - φ z)) =
      (∫ z in I ×ˢ D, f z * ψ n z) - ∫ z in I ×ˢ D, f z * φ z := by
    simp_rw [mul_sub]
    exact integral_sub (hi n) hiφ
  have hz : Filter.Tendsto (fun n => (∫ z in I ×ˢ D, f z * ψ n z) -
      ∫ z in I ×ˢ D, f z * φ z) Filter.atTop (nhds (0 : ℝ)) := by
    exact hlim.congr' (Filter.Eventually.of_forall heq)
  simpa only [sub_add_cancel, zero_add] using
    hz.add_const (∫ z in I ×ˢ D, f z * φ z)

section PublicEnergyRecovery
set_option maxHeartbeats 800000 in
-- The proof elaborates concrete energy instances and their test pairings.
set_option synthInstance.maxHeartbeats 200000 in

-- Align the concrete HsZero instances with the recovered Lp path.
-- Instantiate the fractional graph-space dual and the actual kernel form.
/-- Actual kernel and source data recover both the distribution derivative
and the closed-interval H trace of any public zero-exterior solution. The
source is assumed represented in L²(V*), without assuming a derivative. -/
theorem public_dualSource_zeroExterior_energyTrace {d : ℕ} (hd : 0 < d)
    {s «λ» Λ a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    {D : Set (Space d)} {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    {u f : SpaceTime d → ℝ} (hu : IsWeakSolution s K (Ioo a b) D u f)
    (hz : u =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (_hF : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
        F t v = ∫ x in D, f (t, x) * energyTestRep v x),
      ∃ T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)),
        T.inclusion = HsZero.toL2DomainCLM s D ∧
        ∃ (w : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
        (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
        (h : ℝ → Lp ℝ 2 (volume.restrict D)),
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (Hs.toL2 s (w t : Hs d s) : Space d → ℝ) =ᵐ[volume] (fun x => u (t, x))) ∧
        HasEnergyTimeDerivative T (Ioo a b) w g ∧
        ContinuousOn h (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x))) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro F hF
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hd s hs0 hs1 D hu.2.1
  have hT : T.inclusion = HsZero.toL2DomainCLM s D := rfl
  let A : MeasurableEnergyForm T :=
    kernelEnergyForm hd hs0 hs1 D hu.2.1 hu.2.2.1 hK hlambda hΛ
  have hA : ∀ t v z, A.formOperator t v z =
      energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (z : Hs d s)) := by
    exact kernelEnergyForm_apply hd hs0 hs1 D hu.2.1 hu.2.2.1 hK hlambda hΛ
  have hRec : ∃ (w : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))),
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (Hs.toL2 s (w t : Hs d s) : Space d → ℝ) =ᵐ[volume] (fun x => u (t, x))) ∧
      HasEnergyTimeDerivative T (Ioo a b) w g ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
        g t v + energyForm K t (fun x => u (t, x)) (energyTestRep v) = F t v) :=
    publicZeroExterior_energyTimeDerivative hd hs0 hu hz T hT A hA F hF
  obtain ⟨w, g, hw, hg, _⟩ := hRec
  have hTrace : ∃ h : ℝ → Lp ℝ 2 (volume.restrict D),
      ContinuousOn h (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x))) :=
    publicZeroExterior_energyTrace hd hs0 hab hu hz T hT A hA F hF
  obtain ⟨h, hc, hr⟩ := hTrace
  exact ⟨T, hT, w, g, h, hw, hg, hc, hr⟩

/-- Recover the energy trace of an arbitrary public competitor and identify its
initial value from the public compact-set trace, without a variational origin. -/
theorem public_initialTrace_identifies_energyTrace {d : ℕ} (hd : 0 < d)
    {s «λ» Λ b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hb : 0 < b)
    {D : Set (Space d)} {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    {g : Space d → ℝ} (hg : MemLp g 2 (volume.restrict D))
    {u : SpaceTime d → ℝ} (hu : IsWeakSolution s K (Ioo 0 b) D u 0)
    (hz : u =ᵐ[volume.restrict (Ioo 0 b ×ˢ Dᶜ)] 0) (hi : HasInitialTrace D u g) :
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict D),
      ContinuousOn h (Icc 0 b) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 b),
        (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x))) ∧
      h 0 = hg.toLp g := by
  obtain ⟨h, hc, hr⟩ := publicHomogeneous_energyTrace hd hs0 hs1 hb hK hlambda hΛ hu hz
  exact ⟨h, hc, hr, publicInitialTrace_eq_energyTrace hb hu.2.1 hg hi h hc hr⟩

end PublicEnergyRecovery

set_option maxHeartbeats 800000 in
-- The proof elaborates concrete energy instances and their test pairings.
set_option maxSynthPendingDepth 5 in
/-- A genuine strict mixed source absorbs against an arbitrary public test
after constructing its actual energy path. No L²-time dual source hypothesis
is supplied, including when either mixed exponent is infinite. -/
theorem public_test_mixedForcing_energy_absorption
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), IsOpen D → D ⊆ Metric.ball x₀ R →
      ∀ f φ φt : SpaceTime d → ℝ,
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      letI : NormedAddCommGroup (HsZero d s D) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
      AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) →
      mixedLpNorm q r I D f < ∞ → IsWeakTestFunction s I D φ φt →
      ∃ v : ℝ → HsZero d s D, MemLp v 2 (volume.restrict I) ∧
        (∀ᵐ t ∂volume.restrict I,
          (Hs.toL2 s ((v : ℝ → HsZero d s D) t : Hs d s) : Space d → ℝ) =ᵐ[volume]
            (fun x => φ (t, x))) ∧
        Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
        |∫ z in I ×ˢ D, f z * φ z| ≤
          ε * ((mixedLpNorm ∞ 2 I univ φ).toReal ^ 2 + ∫ t in I, ‖(v : ℝ → HsZero d s D) t‖ ^ 2) +
          C * R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
            4 * s * invExponent q) * (mixedLpNorm q r I D f).toReal ^ 2 := by
  obtain ⟨C, hC, hb⟩ := mixedForcing_scaled_bound hs hd q q' r r' hforcing ε hε
  refine ⟨C, hC, ?_⟩
  intro R hR t₀ x₀ D hD hDB f φ φt I hf hfN hφ
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  obtain ⟨v, hv⟩ := publicTest_energyPath hφ
  have hd0 : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith [hs.1])
  have hab : t₀ - R ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  exact ⟨v, Lp.memLp v, hv, hb R hR t₀ x₀ D hDB f φ v hf hφ.1.1.aestronglyMeasurable hfN
    (publicTest_mixedNorms hd0 hs.1 hs.2 hab hD hφ).1 (Lp.memLp v) hv⟩

set_option maxHeartbeats 800000 in
-- The proof elaborates concrete energy instances and their test pairings.
set_option maxSynthPendingDepth 5 in
/-- The linear energy pairing for a genuine mixed source and the energy
path constructed from an arbitrary public test. -/
theorem public_test_mixedForcing_linear
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), IsOpen D → D ⊆ Metric.ball x₀ R →
      ∀ f φ φt : SpaceTime d → ℝ,
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      letI : NormedAddCommGroup (HsZero d s D) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
      AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) →
      mixedLpNorm q r I D f < ∞ → IsWeakTestFunction s I D φ φt →
      ∃ v : ℝ → HsZero d s D, MemLp v 2 (volume.restrict I) ∧
        (∀ᵐ t ∂volume.restrict I,
          (Hs.toL2 s ((v : ℝ → HsZero d s D) t : Hs d s) : Space d → ℝ) =ᵐ[volume]
            (fun x => φ (t, x))) ∧
        Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
        ‖∫ z in I ×ˢ D, f z * φ z‖ₑ ≤
          (mixedLpNorm q r I D f * ENNReal.ofReal
            (C * R ^ ((d : ℝ) / 2 + 2 * s -
              (d : ℝ) * invExponent r - 2 * s * invExponent q))) *
            (mixedLpNorm ∞ 2 I univ φ +
              ENNReal.ofReal (∫ t in I, ‖(v : ℝ → HsZero d s D) t‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := mixedForcing_energyPairing hs hd q q' r r' hforcing
  refine ⟨C, hC, ?_⟩
  intro R hR t₀ x₀ D hD hDB f φ φt I hf hfN hφ
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  obtain ⟨v, hv⟩ := publicTest_energyPath hφ
  have hd0 : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith [hs.1])
  have hab : t₀ - R ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  exact ⟨v, Lp.memLp v, hv, hb R hR t₀ x₀ D hDB f φ v hf hφ.1.1.aestronglyMeasurable hfN
    (publicTest_mixedNorms hd0 hs.1 hs.2 hab hD hφ).1 (Lp.memLp v) hv⟩

set_option maxHeartbeats 2000000 in
-- The proof elaborates concrete energy instances and their test pairings.
set_option maxSynthPendingDepth 5 in
/-- The bounded approximations of an actual mixed source give L²(V*) paths
on the actual zero-exterior triple, with their spatial pairings and explicit
measure bounds. This constructs the stronger dual paths for the truncations;
it makes no L²(V*) assertion about the untruncated source. -/
theorem mixedSource_boundedApprox_dual
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {D : Set (Space d)} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (f : SpaceTime d → ℝ) (hf : Measurable f) (n : ℕ) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∃ F : ℝ → (HsZero d s D →L[ℝ] ℝ), MemLp F 2 (volume.restrict (Ioo a b)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        ‖F t‖ₑ ≤ ENNReal.ofReal ‖HsZero.toL2DomainCLM s D‖ *
          (volume D ^ (1 / 2 : ℝ) * ENNReal.ofReal (n : ℝ)) ∧
        ∀ v : HsZero d s D, F t v =
          ∫ x in D, boundedSourceApprox f n (t, x) * (HsZero.toL2Domain s D v) x) ∧
      eLpNorm F 2 (volume.restrict (Ioo a b)) ≤
        (ENNReal.ofReal ‖HsZero.toL2DomainCLM s D‖ *
          (volume D ^ (1 / 2 : ℝ) * ENNReal.ofReal (n : ℝ))) *
          volume (Ioo a b) ^ (1 / 2 : ℝ) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let T := energyTriple hd s hs0 hs1 D hD
  obtain ⟨hm, hb, _⟩ := boundedSourceApprox_memLp (a := a) (b := b) hbD f hf n
  obtain ⟨F, hF, hN⟩ := boundedSource_dual_memLp T hD.measurableSet hbD
    (boundedSourceApprox f n) hm.aestronglyMeasurable n (Filter.Eventually.of_forall hb)
  exact ⟨F, Lp.memLp F, hF, hN⟩

set_option maxHeartbeats 800000 in
-- The proof elaborates concrete energy instances and their test pairings.
/-- A genuine mixed source pairs with an arbitrary public test. The exact
fractional-energy absorption retains the original source norm, including
infinite exponents; no L²-time dual source hypothesis is imposed. -/
theorem public_test_mixedForcing_absorption
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R →
      ∀ (t₀ : ℝ) (x₀ : Space d) (D : Set (Space d)),
      IsOpen D → D ⊆ Metric.ball x₀ R → ∀ f φ φt : SpaceTime d → ℝ,
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) →
      mixedLpNorm q r I D f < ∞ → IsWeakTestFunction s I D φ φt →
      Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
      |∫ z in I ×ˢ D, f z * φ z| ≤
        ε * ((mixedLpNorm ∞ 2 I univ φ).toReal ^ 2 +
          (∫⁻ t in I, fractionalEnergy s univ univ (fun x => φ (t, x))).toReal) +
        C * R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) * (mixedLpNorm q r I D f).toReal ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := mixedForcing_representative_scaled_bound
    hs hd q q' r r' hforcing ε hε
  refine ⟨C, hC, ?_⟩
  intro R hR t₀ x₀ D hD hDB f φ φt I hf hfN hφ
  have hd0 : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith [hs.1])
  have hab : t₀ - R ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  exact hbound R hR t₀ x₀ D hDB f φ hf hφ.1.1.aestronglyMeasurable
    hfN (publicTest_mixedNorms hd0 hs.1 hs.2 hab hD hφ).1 hφ.2.2.2.2

set_option maxHeartbeats 800000 in
-- The proof elaborates concrete energy instances and their test pairings.
set_option maxSynthPendingDepth 5 in
/-- A genuine strict mixed source has spatial energy duals at almost every
time, with one source-independent operator bound. This uses the full gap to
derive the Sobolev exponent condition; no L²-time dual membership is assumed. -/
theorem mixedSource_spatialDual
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (D : Set (Space d)) (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ) (f : SpaceTime d → ℝ),
      mixedLpNorm q r I D f < ∞ →
      ∀ᵐ t ∂volume.restrict I, ∃ F : HsZero d s D →L[ℝ] ℝ,
        ‖F‖ ≤ C * (eLpNorm (fun x => f (t, x)) r (volume.restrict D)).toReal ∧
        ∀ v : HsZero d s D,
          Integrable (fun x => f (t, x) * Hs.toL2 s (v : Hs d s) x) (volume.restrict D) ∧
          F v = ∫ x in D, f (t, x) * Hs.toL2 s (v : Hs d s) x := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  obtain ⟨Q, P, _, _, _, hrP, hPc, _⟩ :=
    parabolic_forcing_conjugate_exponents hs.1 hd q q' r r' hforcing
  let : Fact (1 ≤ r) := ⟨ENNReal.HolderConjugate.one_le r r'⟩
  obtain ⟨B, hB⟩ := mixedForcing_spatialDual hs hd D hbD.measure_lt_top r r' (hrP.trans hPc)
  refine ⟨‖B‖ + 1, by positivity, ?_⟩
  intro I f hf
  have hq : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le q q'))
  have hsections := ae_lt_top_of_ennreal_eLpNorm_lt_top (volume.restrict I) q hq
    (fun t => eLpNorm (fun x => f (t, x)) r (volume.restrict D)) hf
  filter_upwards [hsections] with t ht
  have hr : r ≠ 0 := (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le r r')).ne'
  have hft : MemLp (fun x => f (t, x)) r (volume.restrict D) :=
    (memLp_iff_eLpNorm_of_ne_zero hr).2 ht
  refine ⟨B (hft.toLp _), ?_, hB _ hft⟩
  calc
    _ ≤ ‖B‖ * ‖hft.toLp _‖ := B.le_opNorm _
    _ = ‖B‖ * (eLpNorm (fun x => f (t, x)) r (volume.restrict D)).toReal := by
      rw [Lp.norm_toLp]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg

set_option maxHeartbeats 800000 in
-- The proof elaborates concrete energy instances and their test pairings.
set_option maxSynthPendingDepth 5 in
/-- The absorption estimate for a genuine strict mixed source is expressed in
 the actual L² energy-path norm, using the proved time-norm identity. The exact
 radius exponent and the original source norm, including infinity, are retained. -/
theorem public_test_mixedForcing_energy_norm
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), IsOpen D → D ⊆ Metric.ball x₀ R →
      ∀ f φ φt : SpaceTime d → ℝ,
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) →
      mixedLpNorm q r I D f < ∞ → IsWeakTestFunction s I D φ φt →
      ∃ v : Lp (HsZero d s D) 2 (volume.restrict I),
        (∀ᵐ t ∂volume.restrict I,
          (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume]
            (fun x => φ (t, x))) ∧
        Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
        |∫ z in I ×ˢ D, f z * φ z| ≤
          ε * ((mixedLpNorm ∞ 2 I univ φ).toReal ^ 2 + ‖v‖ ^ 2) +
          C * R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
            4 * s * invExponent q) * (mixedLpNorm q r I D f).toReal ^ 2 := by
  have estimate := mixedForcing_scaled_bound (d := d) (s := s) hs hd q q' r r' hforcing ε hε
  obtain ⟨C, hC, hb⟩ := estimate
  refine ⟨C, hC, ?_⟩
  intro R hR t₀ x₀ D hD hDB f φ φt I hf hfN hφ
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have path := publicTest_energyPath (d := d) (s := s) (I := I) (D := D) hφ
  obtain ⟨v, hv⟩ := path
  let vp : ℝ → HsZero d s D := v
  have hvm : MemLp vp 2 (volume.restrict I) := by
    simpa only [vp] using (Lp.memLp v)
  have hrep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (vp t : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => φ (t, x)) := by
    simpa only [vp] using hv
  have hd0 : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith [hs.1])
  have hab : t₀ - R ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have hwm : AEStronglyMeasurable φ (volume.restrict (I ×ˢ univ)) :=
    hφ.1.1.aestronglyMeasurable
  have hA : mixedLpNorm ∞ 2 I univ φ < ∞ :=
    (publicTest_mixedNorms (d := d) (s := s)
      (a := t₀ - R ^ (2 * s)) (b := t₀) hd0 hs.1 hs.2 hab hD hφ).1
  have pair := hb R hR t₀ x₀ D hDB f φ vp
  have pair1 := pair hf hwm hfN hA
  have pair2 := pair1 hvm hrep
  obtain ⟨hi, hbound⟩ := pair2
  simp only [vp] at hbound
  rw [energyLp_integral_norm_sq (V := HsZero d s D) (I := I) v] at hbound
  exact ⟨v, hv, hi, hbound⟩

set_option maxHeartbeats 800000 in
-- The proof elaborates concrete energy instances and their test pairings.
set_option maxSynthPendingDepth 5 in
/-- Starting with the actual strict mixed source, construct its continuous
energy functional and represent every arbitrary public test in its domain.
The functional evaluates to the absolutely integrable source/test pairing. -/
theorem public_test_mixedForcing_functional
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), IsOpen D → D ⊆ Metric.ball x₀ R → ∀ f : SpaceTime d → ℝ,
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) →
      mixedLpNorm q r I D f < ∞ →
      ∃ F : ParabolicEnergy d s D I →L[ℝ] ℝ,
        ‖F‖ ≤ C * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q) *
            (mixedLpNorm q r I D f).toReal ∧
        ∀ φ φt : SpaceTime d → ℝ, IsWeakTestFunction s I D φ φt →
          ∃ u : ParabolicEnergy d s D I,
            ParabolicEnergy.Represents u φ ∧
            Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
            F u = ∫ z in I ×ˢ D, f z * φ z := by
  obtain ⟨C, hC, hb⟩ := mixedForcing_energyFunctional hs hd q q' r r' hforcing
  refine ⟨C, hC, ?_⟩
  intro R hR t₀ x₀ D hD hDB f I hf hfN
  let Q := parabolicEnergyInclusion d s D
  obtain ⟨F, hF, hval⟩ := hb R hR t₀ x₀ D hDB f hf hfN
  refine ⟨F, hF, ?_⟩
  intro φ φt hφ
  obtain ⟨v, hv⟩ := publicTest_energyPath hφ
  have hd0 : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith [hs.1])
  have hab : t₀ - R ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  obtain ⟨u, _, hu⟩ := EnergyIntersection.of_representative
    (d := d) (V := HsZero d s D) (I := I) Q v φ hφ.1.1.aestronglyMeasurable hv
    (publicTest_mixedNorms hd0 hs.1 hs.2 hab hD hφ).1
  exact ⟨u, hu, hval u φ hu⟩

set_option maxHeartbeats 800000 in
-- The proof elaborates concrete energy instances and their test pairings.
/-- Explicit spatial-infinity application: an actual Lᵠ(L∞) source has
bounded approximations with the original uniform norm and convergence in
finite admissible lower exponents. -/
theorem mixedSource_Lq_Linfty_approximation
    {d : ℕ} {s : ℝ} (hs : 0 < s) (hd : 2 * s < (d : ℝ))
    (q : ℝ≥0∞) (hq : 1 ≤ q) (_hqfinite : q < ∞)
    (hgap : 2 * s * invExponent q < 2 * s)
    (a b : ℝ) (D : Set (Space d)) (hD : Bornology.IsBounded D)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q ∞ (Ioo a b) D f < ∞) :
    ∃ Q P : ℝ≥0∞, 1 ≤ Q ∧ Q ≤ q ∧ Q < ∞ ∧ 1 ≤ P ∧ P < ∞ ∧
      2 * s * invExponent Q + (d : ℝ) * invExponent P < 2 * s ∧
      (∀ n, Measurable (boundedSourceApprox (hf.mk f) n) ∧
        MemLp (boundedSourceApprox (hf.mk f) n) 2 (volume.restrict (Ioo a b ×ˢ D)) ∧
        mixedLpNorm q ∞ (Ioo a b) D (boundedSourceApprox (hf.mk f) n) ≤
          mixedLpNorm q ∞ (Ioo a b) D f) ∧
      Filter.Tendsto (fun n => mixedLpNorm Q P (Ioo a b) D
        (fun z => boundedSourceApprox (hf.mk f) n z - f z)) Filter.atTop (nhds 0) := by
  have hgap' : 2 * s * invExponent q + (d : ℝ) * invExponent ∞ < 2 * s := by
    simpa only [invExponent, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, add_zero] using hgap
  obtain ⟨Q, P, hQ1, hQq, hQ, hP1, _, hP, hQP, ha, ht, _⟩ :=
    mixedSource_ae_bounded_approximation hs hd q ∞ hq (by simp) hgap' a b D hD f hf hN
  exact ⟨Q, P, hQ1, hQq, hQ, hP1, hP, hQP,
    fun n => ⟨(ha n).1, (ha n).2.2.1, (ha n).2.2.2⟩, ht⟩

set_option maxHeartbeats 800000 in
-- The proof elaborates concrete energy instances and their test pairings.
set_option maxSynthPendingDepth 5 in
/-- Construct the public test's actual energy path and apply the new
two-index energy Cauchy theorem to an arbitrary strict mixed source. -/
theorem public_test_mixedSource_energyPairing_cauchy
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (D : Set (Space d)) (hD : IsOpen D) (hDB : D ⊆ Metric.ball x₀ R)
    (f φ φt : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀) D f < ∞)
    (hφ : IsWeakTestFunction s (Ioo (t₀ - R ^ (2 * s)) t₀) D φ φt) :
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    (∀ k : ℕ × ℕ, Integrable (fun z =>
      (boundedSourceApprox (hf.mk f) k.1 z - boundedSourceApprox (hf.mk f) k.2 z) * φ z)
        (volume.restrict (I ×ˢ D))) ∧
    Filter.Tendsto (fun k : ℕ × ℕ => ∫ z in I ×ˢ D,
      (boundedSourceApprox (hf.mk f) k.1 z - boundedSourceApprox (hf.mk f) k.2 z) * φ z)
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
  intro I
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  obtain ⟨v, hv⟩ := publicTest_energyPath hφ
  have hd0 : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith [hs.1])
  have hab : t₀ - R ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have hA := (publicTest_mixedNorms hd0 hs.1 hs.2 hab hD hφ).1
  let B := mixedLpNorm ∞ 2 I univ φ +
    ENNReal.ofReal (∫ t in I, ‖(v : ℝ → HsZero d s D) t‖ ^ 2) ^ (1 / 2 : ℝ)
  have hB : B ≠ ∞ := (ENNReal.add_lt_top.mpr ⟨hA,
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top⟩).ne
  exact mixedSource_energyPairing_cauchy hs hd q r hq hr hgap R hR t₀ x₀ D hDB f hf hN
    (fun _ => φ) (fun _ => (v : ℝ → HsZero d s D)) B hB
    (fun _ => hφ.1.1.aestronglyMeasurable) (fun _ => hA)
    (fun _ => Lp.memLp v) (fun _ => hv) (fun _ => le_rfl)

set_option maxHeartbeats 800000 in
-- The proof elaborates concrete energy instances and their test pairings.
/-- Construct the bounded mixed-source solves on a spatial Hilbert triple,
with common dual/Hilbert data. Their differences have zero initial trace and
the all-endpoint energy identity; no solutions are supplied as hypotheses. -/
theorem hilbertTriple_mixedSource_approximating_solutions
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D))) (A : MeasurableEnergyForm T)
    (hs0 : 0 < s) (hd : 2 * s < (d : ℝ)) (hab : a < b)
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞)
    (F₀ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (h₀ : Lp ℝ 2 (volume.restrict D)) :
    ∃ (G : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (u : ℕ → Lp V 2 (volume.restrict (Ioo a b)))
      (g : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (h : ℕ → ℝ → Lp ℝ 2 (volume.restrict D)),
      (∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀ (u n) (g n) (h n) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : V,
          G n t v = ∫ x in D, boundedSourceApprox (hf.mk f) n (t, x) *
            (T.inclusion v) x) ∧
        mixedLpNorm q r (Ioo a b) D (boundedSourceApprox (hf.mk f) n) ≤
          mixedLpNorm q r (Ioo a b) D f) ∧
      (∀ n m, (h n - h m) a = 0 ∧
        ∀ c ∈ Icc a b, ∀ t ∈ Icc a b, c ≤ t →
          (∫ τ in c..t, (g n - g m) τ ((u n - u m) τ)) =
            (1 / 2 : ℝ) * ‖(h n - h m) t‖ ^ 2 -
            (1 / 2 : ℝ) * ‖(h n - h m) c‖ ^ 2) := by
  obtain ⟨Q, P, G, u, g, h, _, _, _, _, _, _, _, hsol, _, _, hdiff⟩ :=
    mixedSource_approximating_solutions T A hab hD hbD hs0 hd
      q r hq hr hgap f hf hN F₀ k hk h₀
  refine ⟨G, u, g, h, hsol, ?_⟩
  intro n m
  refine ⟨(hdiff n m).2.2.2.2.2, ?_⟩
  intro c hc t ht hct
  simpa only [Pi.zero_apply, inner_zero_left, add_zero] using
    (hdiff n m).energy_identity hab c t hc ht hct

set_option maxHeartbeats 800000 in
-- The proof elaborates concrete energy instances and their test pairings.
set_option maxSynthPendingDepth 5 in
/-- Construct the bounded mixed-source solves on the actual kernel triple,
with common dual/Hilbert data. Their differences have zero initial trace and
the all-endpoint energy identity; no solutions are supplied as hypotheses. -/
theorem kernel_mixedSource_approximating_solutions
    {d : ℕ} (hd0 : 0 < d) {s «λ» Λ a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hd : 2 * s < (d : ℝ)) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞)
    (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (h₀ : Lp ℝ 2 (volume.restrict D)) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    let T := energyTriple hd0 s hs0 hs1 D hD
    let A := kernelEnergyForm hd0 hs0 hs1 D hD hbD hK hlambda hΛ
    ∃ (G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (u : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (g : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (h : ℕ → ℝ → Lp ℝ 2 (volume.restrict D)),
      (∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀ (u n) (g n) (h n) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
          G n t v = ∫ x in D, boundedSourceApprox (hf.mk f) n (t, x) *
            (T.inclusion v) x) ∧
        mixedLpNorm q r (Ioo a b) D (boundedSourceApprox (hf.mk f) n) ≤
          mixedLpNorm q r (Ioo a b) D f) ∧
      (∀ n m, (h n - h m) a = 0 ∧
        ∀ c ∈ Icc a b, ∀ t ∈ Icc a b, c ≤ t →
          (∫ τ in c..t, (g n - g m) τ ((u n - u m) τ)) =
            (1 / 2 : ℝ) * ‖(h n - h m) t‖ ^ 2 -
            (1 / 2 : ℝ) * ‖(h n - h m) c‖ ^ 2) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  exact hilbertTriple_mixedSource_approximating_solutions
    (energyTriple hd0 s hs0 hs1 D hD)
    (kernelEnergyForm hd0 hs0 hs1 D hD hbD hK hlambda hΛ)
    hs0 hd hab hD.measurableSet hbD q r hq hr hgap f hf hN F₀ k hk h₀

set_option maxHeartbeats 800000 in
-- The proof elaborates concrete energy instances and their test pairings.
/-- Construct a zero-data solution for every q ≥ 1, r ≥ 2 mixed source.
The resulting bounds retain the original source norm, and the energy identity
holds at all ordered endpoints. No derivative or solution is an input. -/
theorem hilbertTriple_hilbert_mixed_zeroData_solution
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {a b : ℝ} {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D))) (A : MeasurableEnergyForm T)
    (hab : a < b) (hbD : Bornology.IsBounded D)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 2 ≤ r)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞) :
    let M := (volume D ^ (1 / 2 - 1 / r.toReal) *
      mixedLpNorm q r (Ioo a b) D f *
      volume (Ioo a b) ^ (1 - 1 / q.toReal)).toReal
    let R := Real.exp (2 * A.ω * (b - a))
    let C := 1 + 2 * R + 4 * A.ω * (b - a) * R
    ∃ (k : ℝ → Lp ℝ 2 (volume.restrict D))
      (u : Lp V 2 (volume.restrict (Ioo a b)))
      (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (h : ℝ → Lp ℝ 2 (volume.restrict D)),
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => f (t, x))) ∧
      IsParabolicSolutionL1H T A a b 0 k 0 u g h ∧
      A.α ^ 2 * ‖u‖ ^ 2 ≤ 2 * A.α * R * C * M ^ 2 ∧
      (∀ t ∈ Icc a b, A.α * ‖h t‖ ^ 2 ≤
        2 * R * (2 * A.α * R * C * M ^ 2) + 4 * A.α * R ^ 2 * M ^ 2) ∧
      (∀ c ∈ Icc a b, ∀ t ∈ Icc a b, c ≤ t →
        (∫ τ in c..t, g τ (u τ) + ⟪k τ, h τ⟫_ℝ) =
          (1 / 2 : ℝ) * ‖h t‖ ^ 2 - (1 / 2 : ℝ) * ‖h c‖ ^ 2) := by
  intro M R C
  obtain ⟨k, _, hrep, hbound, _, u, ⟨g, h, hu⟩, _⟩ :=
    parabolic_exists_unique_hilbert_mixed_source T A hab hbD q r hq hr f hf hN
      0 0 (integrable_zero _ _ _) 0
  have hu' : IsParabolicSolutionL1H T A a b 0 k 0 u g h := by
    simpa only [zero_add] using hu
  have henergy := parabolic_l1H_energy_bound_of_integral_norm_le hab hu' M hbound
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, add_zero]
    at henergy
  exact ⟨k, u, g, h, hrep, hu', henergy.1, henergy.2,
    fun c hc t ht hct => hu'.energy_identity hab c t hc ht hct⟩

set_option maxHeartbeats 800000 in
-- The proof elaborates concrete energy instances and their test pairings.
set_option maxSynthPendingDepth 5 in
/-- Actual kernel solve for arbitrary Lᵖ-time L∞-space forcing, p > 1,
including p < 2. Initial and other forcing data are zero. The source is
identified spatially and the original mixed norm controls the solution. -/
theorem kernel_Lp_Linfty_zeroData_solution
    {d : ℕ} (hd0 : 0 < d) {s «λ» Λ a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (p : ℝ≥0∞) (hp : 1 < p)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm p ∞ (Ioo a b) D f < ∞) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    let T := energyTriple hd0 s hs0 hs1 D hD
    let A := kernelEnergyForm hd0 hs0 hs1 D hD hbD hK hlambda hΛ
    let M := (volume D ^ (1 / 2 : ℝ) * mixedLpNorm p ∞ (Ioo a b) D f *
      volume (Ioo a b) ^ (1 - 1 / p.toReal)).toReal
    let R := Real.exp (2 * A.ω * (b - a))
    let C := 1 + 2 * R + 4 * A.ω * (b - a) * R
    ∃ (k : ℝ → Lp ℝ 2 (volume.restrict D))
      (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (h : ℝ → Lp ℝ 2 (volume.restrict D)),
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => f (t, x))) ∧
      IsParabolicSolutionL1H T A a b 0 k 0 u g h ∧
      A.α ^ 2 * ‖u‖ ^ 2 ≤ 2 * A.α * R * C * M ^ 2 ∧
      (∀ t ∈ Icc a b, A.α * ‖h t‖ ^ 2 ≤
        2 * R * (2 * A.α * R * C * M ^ 2) + 4 * A.α * R ^ 2 * M ^ 2) ∧
      (∀ c ∈ Icc a b, ∀ t ∈ Icc a b, c ≤ t →
        (∫ τ in c..t, g τ (u τ) + ⟪k τ, h τ⟫_ℝ) =
          (1 / 2 : ℝ) * ‖h t‖ ^ 2 - (1 / 2 : ℝ) * ‖h c‖ ^ 2) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  simpa only [ENNReal.toReal_top, div_zero, sub_zero] using
    hilbertTriple_hilbert_mixed_zeroData_solution
      (energyTriple hd0 s hs0 hs1 D hD)
      (kernelEnergyForm hd0 hs0 hs1 D hD hbD hK hlambda hΛ)
      hab hbD p ∞ hp.le le_top f hf hN

set_option maxHeartbeats 800000 in
-- The proof elaborates concrete energy instances and their test pairings.
set_option maxSynthPendingDepth 5 in
/-- Construct the energy path of every public test and absorb the two-index
source error, uniformly in that test and without a derivative hypothesis on
any solution. Both source exponents may be infinite. -/
theorem public_test_mixedSource_cauchy_absorption
    {d : ℕ} (hd0 : 0 < d) {s : ℝ} (hs : 0 < s ∧ s < 1)
    (hd : 2 * s < (d : ℝ)) (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (D : Set (Space d)) (hD : IsOpen D) (hDB : D ⊆ Metric.ball x₀ R)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀) D f < ∞)
    (ε : ℝ) (hε : 0 < ε) :
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    ∃ e : ℕ × ℕ → ℝ, (∀ k, 0 ≤ e k) ∧
      Filter.Tendsto e (Filter.atTop ×ˢ Filter.atTop) (nhds 0) ∧
      ∀ φ φt, IsWeakTestFunction s I D φ φt →
        ∃ U : ParabolicEnergy d s D I, ParabolicEnergy.Represents U φ ∧
          ∀ n m, |∫ z in I ×ˢ D,
            (boundedSourceApprox (hf.mk f) n z - boundedSourceApprox (hf.mk f) m z) * φ z| ≤
            ε * ‖U‖ ^ 2 + e (n, m) := by
  intro I
  obtain ⟨e, he, ht, hb⟩ := mixedSource_energyFunctional_cauchy_absorption
    hs hd q r hq hr hgap R hR t₀ x₀ D hDB f hf hN ε hε
  refine ⟨e, he, ht, ?_⟩
  intro φ φt hφ
  have hab : t₀ - R ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  obtain ⟨v, hv⟩ := publicTest_energyPath hφ
  obtain ⟨U, _, hU⟩ := EnergyIntersection.of_representative
    (parabolicEnergyInclusion d s D) v φ hφ.1.1.aestronglyMeasurable hv
    (publicTest_mixedNorms hd0 hs.1 hs.2 hab hD hφ).1
  exact ⟨U, hU, fun n m => (hb n m U φ hU).2⟩

set_option maxHeartbeats 800000 in
-- The proof elaborates concrete energy instances and their test pairings.
set_option maxSynthPendingDepth 5 in
/-- Apply the representative and pairing adapters to an actual solved path.
The source hypothesis is the simultaneous spatial pairing supplied by the
bounded-approximation solver. The constructed energy representative, its
all-time trace sections, and the spacetime pairing are conclusions. -/
theorem l1H_solution_energyIntersection_pairing
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    (hs : 0 ≤ (d : ℝ) + 2 * s) (hD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    {T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D))}
    {A : MeasurableEnergyForm T} (hT : T.inclusion = HsZero.toL2DomainCLM s D)
    {F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    {k : ℝ → Lp ℝ 2 (volume.restrict D)} {h₀ : Lp ℝ 2 (volume.restrict D)}
    {u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b))}
    {g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    {h : ℝ → Lp ℝ 2 (volume.restrict D)}
    (hu : IsParabolicSolutionL1H T A a b F k h₀ u g h) :
    ∃ (U : ParabolicEnergy d s D (Ioo a b)) (w : SpaceTime d → ℝ),
      U.val.1 = u ∧ ParabolicEnergy.Represents U w ∧
      (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => w (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => w (t, x)) = h t) ∧
      ∀ (G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
        (f : SpaceTime d → ℝ),
        (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
          G t v = ∫ x in D, f (t, x) * (T.inclusion v) x) →
        Integrable (fun z => f z * w z) (volume.restrict (Ioo a b ×ˢ D)) →
        (∫ t in Ioo a b, G t (u t)) = ∫ z in Ioo a b ×ˢ D, f z * w z := by
  have hp0 := IsParabolicSolutionL1H.energyIntersection
    (d := d) (s := s) (a := a) (b := b) hs hD hbD (T := T) (A := A)
  have hp1 := hp0 hT (F := F) (k := k) (h₀ := h₀) (u := u) (g := g) (h := h)
  have hp2 := hp1 hu
  obtain ⟨U, w, hU, hw, _, hsec⟩ := hp2
  refine ⟨U, w, hU, hw, hsec, ?_⟩
  intro G f hG hi
  have hG' : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
      G t v = ∫ x in D, f (t, x) * (HsZero.toL2Domain s D v) x := by
    simpa only [hT, HsZero.toL2DomainCLM_apply] using hG
  rw [← hU]
  exact parabolicEnergy_dualPair_eq_spacetime G f hG' U w hw hi

end MathLeanDirichletHeatKernelBounds.Internal.Variational.ConcreteSolutions
