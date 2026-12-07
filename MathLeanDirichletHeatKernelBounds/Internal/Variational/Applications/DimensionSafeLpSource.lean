/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ShiftedPublicUniqueness
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicHomogeneousBounds
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding

/-! Dimension-safe bounded-open Dirichlet solutions for finite
`Lᵖ_t L∞_x` sources. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

/-- A finite `Lᵖ_t L∞_x` norm on a finite time interval and a finite-volume
spatial region gives an actual product-space `L²` source. The source is kept
as its original representative, with its measurability hypothesis explicit.
This includes `p = ∞`. -/
theorem finiteLpTimeSup_memLp_two
    {d : ℕ} (p : ℝ≥0∞) (hp : 2 ≤ p)
    (I : Set ℝ) (hI : volume I < ∞)
    (D : Set (Space d)) (hD : volume D < ∞)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)))
    (hfinite : mixedLpNorm p ∞ I D f < ∞) :
    MemLp f 2 (volume.restrict (I ×ˢ D)) := by
  exact memLp_two_of_finite_mixedLpNorm p ∞ hp (by norm_num)
    I hI D hD f hf hfinite

/-- Turn an everywhere pointwise zero-exterior condition into the exact
almost-everywhere exterior premise used by the public energy recovery API. -/
private theorem pointwise_zeroExterior_ae
    {d : ℕ} {a b : ℝ} {D : Set (Space d)}
    (hD : IsOpen D) (u : SpaceTime d → ℝ)
    (hu : ∀ t x, x ∉ D → u (t, x) = 0) :
    u =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0 := by
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet.compl)]
    with z hz
  exact hu z.1 z.2 hz.2

/-- A selected `L²` section of an all-time spacetime representative agrees
almost everywhere with that representative on the domain. -/
theorem domainL2Sections_eq_ae
    {d : ℕ} {a b : ℝ} {D : Set (Space d)}
    (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hsections : ∀ t ∈ Icc a b,
      ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = h t) :
    ∀ t ∈ Icc a b,
      (h t : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => u (t, x)) := by
  intro t ht
  obtain ⟨hm, hmt⟩ := hsections t ht
  have hp : (hm.toLp (fun x => u (t, x)) : Space d → ℝ) =
      (h t : Space d → ℝ) := congrArg
        (fun q : Lp ℝ 2 (volume.restrict D) => (q : Space d → ℝ)) hmt
  exact (EventuallyEq.of_eq hp.symm).trans hm.coeFn_toLp

/-- Every finite `Lᵖ_t L∞_x` source with `p ≥ 2` has an actual bounded-open
Dirichlet weak solution in every positive dimension and for every `0 < s < 1`.
The source is converted to product `L²` internally, and the actual public
solver supplies the equation, pointwise exterior condition, continuous
domain-`L²` path, prescribed initial section, and every-time sections. The
returned right trace holds on every subset of the domain, not only compact
subsets. -/
theorem finiteLpTimeSup_publicSolution_exists
    {d : ℕ} (hd : 0 < d)
    {s lambda Lambda a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {p : ℝ≥0∞} (hp : 2 ≤ p)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hfinite : mixedLpNorm p ∞ (Ioo a b) D f < ∞)
    (g : Space d → ℝ) (hg : MemLp g 2 (volume.restrict D)) :
    ∃ u : SpaceTime d → ℝ,
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict D),
      IsWeakSolution s K (Ioo a b) D u f ∧
      (∀ t x, x ∉ D → u (t, x) = 0) ∧
      ContinuousOn h (Icc a b) ∧
      h a = hg.toLp g ∧
      (∀ t ∈ Icc a b,
        ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
          hm.toLp (fun x => u (t, x)) = h t) ∧
      (∀ t ∈ Icc a b,
        (h t : Space d → ℝ) =ᵐ[volume.restrict D]
          (fun x => u (t, x))) ∧
      (∀ A : Set (Space d), A ⊆ D →
        Tendsto (fun t => eLpNorm (fun x => u (t, x) - g x) 2
          (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0)) ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s univ univ
        (fun x => u (t, x))) < ∞ := by
  have hsource : MemLp f 2 (volume.restrict (Ioo a b ×ˢ D)) :=
    finiteLpTimeSup_memLp_two p hp (Ioo a b) measure_Ioo_lt_top D
      hbD.measure_lt_top f hf hfinite
  obtain ⟨u, h, hu, huz, hh, hinit, hsections⟩ :=
    l2Source_weakSolution_exists hd hs0 hs1 hab D hD hbD hK hlambda hLambda
      f hsource (hg.toLp g)
  have huz' : u =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0 :=
    pointwise_zeroExterior_ae hD u huz
  have henergy := publicZeroExterior_fullEnergy hd hs0 hu huz'
  have htrace : ∀ A : Set (Space d), A ⊆ D →
      Tendsto (fun t => eLpNorm (fun x => u (t, x) - g x) 2
        (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0) := by
    intro A hAD
    exact energyRepresentative_shiftedInitialTrace D hab u h hh hsections
      g hg hinit.symm A hAD
  have hsectionAE := domainL2Sections_eq_ae u h hsections
  exact ⟨u, h, hu, huz, hh, hinit, hsections, hsectionAE, htrace, henergy.2⟩

/-- The actual public Dirichlet equation is unique under its natural compact
initial-trace condition. This applies in every positive dimension and does
not impose a mixed-exponent strict gap. -/
theorem finiteLpTimeSup_publicSolution_unique
    {d : ℕ} (hd : 0 < d)
    {s lambda Lambda a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    {D : Set (Space d)} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (g : Space d → ℝ) (hg : MemLp g 2 (volume.restrict D))
    {u v f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u f)
    (huz : u =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0)
    (hui : ∀ A : Set (Space d), IsCompact A → A ⊆ D →
      Tendsto (fun t => eLpNorm (fun x => u (t, x) - g x) 2
        (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0))
    (hv : IsWeakSolution s K (Ioo a b) D v f)
    (hvz : v =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0)
    (hvi : ∀ A : Set (Space d), IsCompact A → A ⊆ D →
      Tendsto (fun t => eLpNorm (fun x => v (t, x) - g x) 2
        (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0)) :
    v =ᵐ[volume.restrict (Ioo a b ×ˢ univ)] u := by
  exact public_commonSource_dirichlet_unique_shifted hd hs0 hs1 hab hK hlambda hLambda
    hg hu huz hui hv hvz hvi

/-- Zero-initial specialization of the finite mixed-source solver, with the
public compact-set initial trace exposed directly as `HasInitialTrace`. -/
theorem finiteLpTimeSup_zeroInitial_publicSolution_exists
    {d : ℕ} (hd : 0 < d)
    {s lambda Lambda b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hb : 0 < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {p : ℝ≥0∞} (hp : 2 ≤ p)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 b ×ˢ D)))
    (hfinite : mixedLpNorm p ∞ (Ioo 0 b) D f < ∞) :
    ∃ u : SpaceTime d → ℝ,
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict D),
      IsWeakSolution s K (Ioo 0 b) D u f ∧
      (∀ t x, x ∉ D → u (t, x) = 0) ∧
      ContinuousOn h (Icc 0 b) ∧
      (∀ t ∈ Icc 0 b,
        ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
          hm.toLp (fun x => u (t, x)) = h t) ∧
      HasInitialTrace D u (fun _ : Space d => (0 : ℝ)) := by
  obtain ⟨u, h, hu, huz, hh, _, hsections, _, htrace, _⟩ :=
    finiteLpTimeSup_publicSolution_exists hd hs0 hs1 hb D hD hbD hK hlambda hLambda
      (p := p) hp f hf hfinite (fun _ : Space d => (0 : ℝ)) MemLp.zero
  have hi : HasInitialTrace D u (fun _ : Space d => (0 : ℝ)) := by
    intro A _ hAD
    simpa only [sub_zero] using htrace A hAD
  exact ⟨u, h, hu, huz, hh, hsections, hi⟩

/-- The homogeneous specialization constructs an actual solution from
bounded nonnegative initial data and proves the usual `0 ≤ u ≤ 1` bounds in
the interior cylinder. Its trace path has the same bounds at every time.
The argument uses the actual public full-interaction energy and the public
comparison theorems. -/
theorem finiteLpTimeSup_zeroSource_boundedData
    {d : ℕ} (hd : 0 < d)
    {s lambda Lambda a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (g : Space d → ℝ) (hg : MemLp g 2 (volume.restrict D))
    (hg0 : (fun _ : Space d => (0 : ℝ)) ≤ᵐ[volume.restrict D] g)
    (hg1 : g ≤ᵐ[volume.restrict D] (fun _ : Space d => (1 : ℝ))) :
    ∃ u : SpaceTime d → ℝ,
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict D),
      IsWeakSolution s K (Ioo a b) D u 0 ∧
      (∀ t x, x ∉ D → u (t, x) = 0) ∧
      ContinuousOn h (Icc a b) ∧
      h a = hg.toLp g ∧
      (∀ t ∈ Icc a b,
        ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
          hm.toLp (fun x => u (t, x)) = h t) ∧
      (∀ t ∈ Icc a b,
        (fun _ : Space d => (0 : ℝ)) ≤ᵐ[volume.restrict D] (h t : Space d → ℝ) ∧
        (h t : Space d → ℝ) ≤ᵐ[volume.restrict D]
          (fun _ : Space d => (1 : ℝ))) ∧
      (∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ D), 0 ≤ u z ∧ u z ≤ 1) := by
  have hsolution := finiteLpTimeSup_publicSolution_exists
    hd hs0 hs1 hab D hD hbD hK hlambda hLambda (p := 2) le_rfl
    (fun _ : SpaceTime d => (0 : ℝ)) aestronglyMeasurable_const
    (by simp [mixedLpNorm]) g hg
  obtain ⟨u, h, hu, huz, hh, hinit, hsections, hsectionAE, htrace, henergy⟩ :=
    hsolution
  have huz' : u =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0 :=
    pointwise_zeroExterior_ae hD u huz
  have htraceAE : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => u (t, x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hsectionAE t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have htraceData : (h a : Space d → ℝ) =ᵐ[volume.restrict D] g := by
    have hp : (h a : Space d → ℝ) = (hg.toLp g : Space d → ℝ) :=
      congrArg (fun q : Lp ℝ 2 (volume.restrict D) => (q : Space d → ℝ)) hinit
    exact (EventuallyEq.of_eq hp).trans hg.coeFn_toLp
  have hinit0 : (fun _ : Space d => (0 : ℝ)) ≤ᵐ[volume.restrict D]
      (h a : Space d → ℝ) := by
    filter_upwards [htraceData, hg0] with x hx hxg
    rw [hx]
    exact hxg
  have hinit1 : (h a : Space d → ℝ) ≤ᵐ[volume.restrict D]
      (fun _ : Space d => (1 : ℝ)) := by
    filter_upwards [htraceData, hg1] with x hx hxg
    rw [hx]
    exact hxg
  have hExterior0 : (fun _ : SpaceTime d => (0 : ℝ)) ≤ᵐ[
      volume.restrict (Ioo a b ×ˢ Dᶜ)] u := by
    filter_upwards [huz'] with z hz
    rw [hz]
    exact le_rfl
  have hExterior1 : u ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)]
      (fun _ : SpaceTime d => (1 : ℝ)) := by
    filter_upwards [huz'] with z hz
    rw [hz]
    exact zero_le_one
  have hlocalEnergy : (∫⁻ t in Ioo a b,
      fractionalEnergy s D univ (fun x => u (t, x))) < ∞ := by
    apply lt_of_le_of_lt _ henergy
    apply lintegral_mono
    intro t
    exact fractionalEnergy_mono s (fun x => u (t, x))
      (subset_univ D) (subset_univ univ)
  have hKernelUpper : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
    intro t x y hxy
    exact (hK.2.2 t x y hxy).2
  have hLambdanonneg : 0 ≤ Lambda := le_trans hlambda.le hLambda
  have hupper := weakSolution_zero_le_const_of_fullInteraction
    hd s a b hs0 hs1 hab D 1 u hu hlocalEnergy hExterior1 h hh htraceAE
    hinit1 hLambdanonneg hK.1 hKernelUpper
  have hlower := weakSolution_zero_const_le_of_fullInteraction
    hd s a b hs0 hs1 hab D 0 u hu hlocalEnergy hExterior0 h hh htraceAE
    hinit0 hLambdanonneg hK.1 hKernelUpper
  have htimeBounds : ∀ t ∈ Icc a b,
      (fun _ : Space d => (0 : ℝ)) ≤ᵐ[volume.restrict D] (h t : Space d → ℝ) ∧
      (h t : Space d → ℝ) ≤ᵐ[volume.restrict D]
        (fun _ : Space d => (1 : ℝ)) := by
    intro t ht
    exact ⟨hlower.1 t ht, hupper.1 t ht⟩
  have hspaceTimeBounds : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ D),
      0 ≤ u z ∧ u z ≤ 1 := by
    filter_upwards [hlower.2, hupper.2] with z hz0 hz1
    exact ⟨hz0, hz1⟩
  exact ⟨u, h, hu, huz, hh, hinit, hsections,
    htimeBounds, hspaceTimeBounds⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
