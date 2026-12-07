/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionOperator
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Local
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEnergyEvolution
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.CanonicalWholeSpaceEvolution
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceEvolutionL1
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicHomogeneousComparison
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ZeroExteriorEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! Comparison of the Dirichlet evolution with the whole-space Cauchy evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal.Variational

/-- Extend a nonnegative restricted L² datum by zero. The final equality is
the exact Lp restriction map used to identify the whole-space initial trace
with the original datum on the domain. -/
theorem dirichlet_zeroExtension_L2_data
    {d : ℕ} (Ω : Set (Space d)) (hΩ : MeasurableSet Ω)
    (g : Lp ℝ 2 (volume.restrict Ω))
    (hgpos : 0 ≤ᵐ[volume.restrict Ω] (g : Space d → ℝ)) :
    ∃ f : Space d → ℝ, ∃ hf : MemLp f 2 volume,
      0 ≤ᵐ[volume] f ∧
      f =ᵐ[volume.restrict Ωᶜ] 0 ∧
      (LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 Ω (hf.toLp f) = g) := by
  let f : Space d → ℝ := Ω.indicator (g : Space d → ℝ)
  have hf : MemLp f 2 volume := by
    simpa only [f] using
      (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 (Lp.memLp g)
  have hgpos' : ∀ᵐ x ∂volume, x ∈ Ω → 0 ≤ (g : Space d → ℝ) x :=
    (ae_restrict_iff' hΩ).mp hgpos
  have hfpos : 0 ≤ᵐ[volume] f := by
    filter_upwards [hgpos'] with x hx
    by_cases hmem : x ∈ Ω
    · simpa [f, hmem] using hx hmem
    · simp [f, hmem]
  have hfzero : f =ᵐ[volume.restrict Ωᶜ] 0 := by
    filter_upwards [ae_restrict_mem hΩ.compl] with x hx
    exact Set.indicator_of_notMem hx _
  have hrestrict : LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 Ω (hf.toLp f) = g := by
    apply Lp.ext
    have hCLM := LpToLpRestrictCLM_coeFn ℝ Ω (hf.toLp f)
    have hfcoe := hf.coeFn_toLp
    filter_upwards [hCLM, ae_restrict_of_ae hfcoe, ae_restrict_mem hΩ] with x hCLM hcoe hx
    have hfg : f x = (g : Space d → ℝ) x := by
      simp [f, hx]
    exact hCLM.trans (hcoe.trans hfg)
  exact ⟨f, hf, hfpos, hfzero, hrestrict⟩

/-- For nonnegative L² data, the domain evolution is dominated at every
closed time by the whole-space Cauchy solution of the zero extension. -/
theorem dirichlet_canonical_cauchy_comparison_exists
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (g : Lp ℝ 2 (volume.restrict Ω)) (hg : 0 ≤ᵐ[volume.restrict Ω] (g : Space d → ℝ)) :
    ∃ (f : Space d → ℝ) (hf : MemLp f 2 volume)
      (v : SpaceTime d → ℝ) (k : ℝ → Lp ℝ 2 (volume : Measure (Space d))),
      0 ≤ᵐ[volume] f ∧ f =ᵐ[volume.restrict Ωᶜ] 0 ∧
      LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 Ω (hf.toLp f) = g ∧ k a = hf.toLp f ∧
      ContinuousOn k (Icc a b) ∧
      (∀ t, ∃ hm : MemLp (fun x => v (t, x)) 2 volume,
        hm.toLp (fun x => v (t, x)) = k t) ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s univ univ (fun x => v (t, x))) < ∞ ∧
      IsLocalWeakSolution s K (Ioo a b) univ v 0 ∧
      (∀ t, ∀ ht : t ∈ Icc a b, k t =
        evolution (wholeSpaceEnergyTriple hd s hs hs₁)
          (wholeSpaceKernelForm hd hs hs₁ hK hlower hupper) a t ht.1 (hf.toLp f)) ∧
      ∀ t, ∀ ht : t ∈ Icc a b,
        (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          a t ht.1 g : Space d → ℝ) ≤ᵐ[volume.restrict Ω] (k t : Space d → ℝ) := by
  obtain ⟨f, hf, hfPos, hfZero, hfEq⟩ := dirichlet_zeroExtension_L2_data Ω hΩ.measurableSet g hg
  let A := wholeSpaceKernelForm hd hs hs₁ hK hlower hupper
  let f₀ := hf.toLp f
  have hA (t : ℝ) (v w : Hs d s) :
      A.form t v w = energyForm K t (Hs.toL2 s v) (Hs.toL2 s w) := by
    exact hsKernelBilin_apply hd hK hlower hupper t v w
  obtain ⟨v, k, hvA, hvE, hvPieces, hkCont, hkInit, hvSec, hkEvo, _, _⟩ :=
    canonical_wholeSpace_evolution_exists hd hs hs₁ hab K (hlower.le.trans hupper)
      hK.1 (fun t x y hxy => (hK.2.2 t x y hxy).2) A hA f₀
  have hf₀Pos : 0 ≤ᵐ[volume] (f₀ : Space d → ℝ) := by
    filter_upwards [hf.coeFn_toLp, hfPos] with x heq hx
    exact heq.symm ▸ hx
  have hkPos (t : ℝ) (ht : t ∈ Icc a b) :
      0 ≤ᵐ[volume] (k t : Space d → ℝ) := by
    rw [hkEvo t ht]
    exact wholeSpace_evolution_nonnegative hd hs hs₁ ht.1 A K hA f₀ hf₀Pos
  have hvLocal : IsLocalWeakSolution s K (Ioo a b) univ v 0 := by
    refine ⟨isOpen_Ioo, isOpen_univ, ?_⟩
    intro c e hce hI D hD hBoundedD _
    exact IsWeakSolution.restrict_time s K (Ioo a b) (Ioo c e) D v 0
      (hvPieces D hD hBoundedD) isOpen_Ioo (Ioo_subset_Icc_self.trans hI)
  have hgMem := Lp.memLp g
  obtain ⟨u, h, hu, huZero, hCont, hInit, huSec, huEvo, _, _⟩ :=
    dirichlet_energy_evolution_exists hd hs hs₁ hab Ω hΩ hBounded hK hlower hupper
      (g : Space d → ℝ) hgMem
  rw [Lp.toLp_coeFn g hgMem] at hInit huEvo
  let I := Ioo a b
  let μ := (volume : Measure (Space d)).restrict Ω
  let ν := (volume : Measure (Space d))
  let R := LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 Ω
  let j (t : ℝ) := R (k t)
  have hjCont : ContinuousOn j (Icc a b) := R.continuous.comp_continuousOn hkCont
  have hjInit : j a = g := by
    change R (k a) = g
    rw [hkInit]
    exact hfEq
  have huZeroAE : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Ωᶜ)] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hΩ.measurableSet.compl)] with z hz
    exact huZero z.1 z.2 hz.2
  have huE := (publicZeroExterior_fullEnergy hd hs hu huZeroAE).2
  have hvPos : ∀ᵐ z ∂volume.restrict (I ×ˢ (univ : Set (Space d))), 0 ≤ v z := by
    let w := hvA.mk v
    have hw : Measurable w := hvA.measurable_mk
    have hAE : v =ᵐ[volume.restrict (I ×ˢ (univ : Set (Space d)))] w := hvA.ae_eq_mk
    suffices hwPos : ∀ᵐ z ∂volume.restrict (I ×ˢ (univ : Set (Space d))), 0 ≤ w z by
      filter_upwards [hwPos, hAE] with z hz hzw
      exact hz.trans_eq hzw.symm
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hw)).mpr
    filter_upwards [ae_slices_of_ae_spacetime_restrict hAE, ae_restrict_mem measurableSet_Ioo]
      with t htEq ht
    obtain ⟨hm, heq⟩ := hvSec t
    have hSec := hm.coeFn_toLp
    rw [heq] at hSec
    have htPos := hkPos t (Ioo_subset_Icc_self ht)
    have htEq' : ∀ᵐ x ∂ν, v (t, x) = w (t, x) := by
      simpa only [Measure.restrict_univ] using htEq
    filter_upwards [htEq', hSec, htPos] with x hx hX hPos
    exact hPos.trans_eq (hX.trans hx)
  have hExterior : u ≤ᵐ[volume.restrict (I ×ˢ Ωᶜ)] v := by
    have hPos := ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono Subset.rfl (subset_univ Ωᶜ)) hvPos
    filter_upwards [hPos, huZeroAE] with z hz hzu
    simpa only [hzu, Pi.zero_apply] using hz
  have huLocalE : (∫⁻ t in I, fractionalEnergy s Ω univ (fun x => u (t, x))) < ∞ :=
    (lintegral_mono (fun t => fractionalEnergy_mono s _ (subset_univ Ω) Subset.rfl)).trans_lt huE
  have hvLocalE : (∫⁻ t in I, fractionalEnergy s Ω univ (fun x => v (t, x))) < ∞ :=
    (lintegral_mono (fun t => fractionalEnergy_mono s _ (subset_univ Ω) Subset.rfl)).trans_lt hvE
  have huTrace : ∀ᵐ t ∂volume.restrict I, (h t : Space d → ℝ) =ᵐ[μ] (fun x => u (t, x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    obtain ⟨hm, heq⟩ := huSec t (Ioo_subset_Icc_self ht)
    exact heq ▸ hm.coeFn_toLp
  have hvTrace : ∀ᵐ t ∂volume.restrict I, (j t : Space d → ℝ) =ᵐ[μ] (fun x => v (t, x)) := by
    filter_upwards [] with t
    obtain ⟨hm, heq⟩ := hvSec t
    have hh := hm.coeFn_toLp
    rw [heq] at hh
    exact (LpToLpRestrictCLM_coeFn ℝ Ω (k t)).trans (ae_restrict_of_ae hh)
  have hInitial : (h a : Space d → ℝ) ≤ᵐ[μ] (j a : Space d → ℝ) := by
    rw [hInit, hjInit]
  have hOrder := weakSolution_zero_comparison_of_fullInteraction hd s a b hs hs₁ hab Ω u v
    hu (hvPieces Ω hΩ hBounded) huLocalE hvLocalE hExterior h j hInitial hCont hjCont
    huTrace hvTrace (hlower.le.trans hupper) hK.1 (fun t x y hxy => (hK.2.2 t x y hxy).2)
  refine ⟨f, hf, v, k, hfPos, hfZero, hfEq, hkInit, hkCont, hvSec, hvE, hvLocal, hkEvo, ?_⟩
  intro t ht
  have he : h t =
      dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper a t ht.1 g :=
    huEvo t ht
  have hCmp := hOrder.1 t ht
  rw [he] at hCmp
  exact hCmp.trans (LpToLpRestrictCLM_coeFn ℝ Ω (k t)).le

/-- The Cauchy comparison with the physical representatives and their traces. -/
theorem dirichlet_cauchy_comparison_exists
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (g : Lp ℝ 2 (volume.restrict Ω)) (hg : 0 ≤ᵐ[volume.restrict Ω] (g : Space d → ℝ)) :
    ∃ (f : Space d → ℝ) (hf : MemLp f 2 volume)
      (v : SpaceTime d → ℝ) (k : ℝ → Lp ℝ 2 (volume : Measure (Space d))),
      0 ≤ᵐ[volume] f ∧ f =ᵐ[volume.restrict Ωᶜ] 0 ∧
      LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 Ω (hf.toLp f) = g ∧ k a = hf.toLp f ∧
      ContinuousOn k (Icc a b) ∧
      (∀ t, ∃ hm : MemLp (fun x => v (t, x)) 2 volume,
        hm.toLp (fun x => v (t, x)) = k t) ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s univ univ (fun x => v (t, x))) < ∞ ∧
      IsLocalWeakSolution s K (Ioo a b) univ v 0 ∧
      ∀ t, ∀ ht : t ∈ Icc a b,
        (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          a t ht.1 g : Space d → ℝ) ≤ᵐ[volume.restrict Ω] (k t : Space d → ℝ) := by
  obtain ⟨f, hf, v, k, hfpos, hfzero, hrestrict, hkInit, hkCont,
      hvSec, hvE, hvLocal, _, hOrder⟩ :=
    dirichlet_canonical_cauchy_comparison_exists hd hs hs₁ hab Ω hΩ hBounded
      hK hlower hupper g hg
  exact ⟨f, hf, v, k, hfpos, hfzero, hrestrict, hkInit, hkCont,
    hvSec, hvE, hvLocal, hOrder⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
