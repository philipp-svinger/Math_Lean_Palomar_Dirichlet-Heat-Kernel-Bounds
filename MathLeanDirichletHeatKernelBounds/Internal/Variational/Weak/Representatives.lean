/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsSections
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
public import Mathlib.Topology.Order.LeftRightNhds

/-! Concrete representatives of L²-valued time paths. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace

private theorem stronglyMeasurable_L2_sections
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) (h : α → Lp ℝ 2 ν) (hh : StronglyMeasurable h) :
    ∃ u : α × β → ℝ, StronglyMeasurable u ∧
      ∀ t, (fun x => u (t, x)) =ᵐ[ν] (h t : β → ℝ) := by
  borelize ↥(Lp ℝ 2 ν)
  let ε : ℕ → ℝ := fun n => (1 / 2) ^ n
  have hε : ∀ n, 0 < ε n := fun n => pow_pos (by norm_num) n
  have hex (n : ℕ) (t : α) : ∃ k, ‖hh.approx k t - h t‖ < ε n := by
    have ht := (hh.tendsto_approx t).sub (tendsto_const_nhds (x := h t))
    have hn : Tendsto (fun k => ‖hh.approx k t - h t‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, norm_zero] using
        (continuous_norm.tendsto _).comp ht
    have : ∀ᶠ k in atTop, ‖hh.approx k t - h t‖ < ε n := by
      exact hn.eventually (eventually_lt_nhds (hε n))
    exact this.exists
  let f (n : ℕ) (t : α) : Lp ℝ 2 ν := hh.approx (Nat.find (hex n t)) t
  have hf (n : ℕ) (t : α) : ‖f n t - h t‖ < ε n := Nat.find_spec (hex n t)
  have hm (n : ℕ) : Measurable (fun z : α × β => (f n z.1) z.2) := by
    apply Measurable.find
      (f := fun (k : ℕ) (z : α × β) => (hh.approx k z.1) z.2)
      (p := fun (k : ℕ) (z : α × β) => ‖hh.approx k z.1 - h z.1‖ < ε n)
    · intro k
      exact ((hh.approx k).comp Prod.fst measurable_fst).measurable_bind
        (fun v z => v z.2) (fun v => (Lp.stronglyMeasurable v).measurable.comp measurable_snd)
    · intro k
      exact measurableSet_lt
        (((((hh.approx k).stronglyMeasurable.sub hh).norm).measurable).comp measurable_fst)
        measurable_const
  let u (z : α × β) : ℝ := limUnder atTop (fun n => (f n z.1) z.2)
  refine ⟨u, StronglyMeasurable.limUnder (fun n => (hm n).stronglyMeasurable), ?_⟩
  intro t
  have hbound (n : ℕ) :
      eLpNorm (fun x => (f n t) x - (h t) x) 2 ν ≤ ENNReal.ofReal (ε n) := by
    change eLpNorm (⇑(f n t) - ⇑(h t)) 2 ν ≤ ENNReal.ofReal (ε n)
    rw [eLpNorm_congr_ae (Lp.coeFn_sub (f n t) (h t)).symm, ← Lp.eNorm_def]
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hf n t).le
  have hsum : (∑' n, ENNReal.ofReal (ε n)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (hε n).le) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  have hae := summable_norm_of_tsum_eLpNorm_ne_top (μ := ν) (p := 2)
    (by norm_num) (ne_top_of_le_ne_top hsum (tsum_le_tsum hbound))
  filter_upwards [hae] with x hx
  have ht : Tendsto (fun n => (f n t) x) atTop (𝓝 ((h t) x)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hx.tendsto_atTop_zero
  exact ht.limUnder_eq

/-- Repair null time slices of an existing product representative. The repair
has exactly the same product a.e. class, and every section represents `h t`. -/
theorem representative_section_all_times
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    (h : α → Lp ℝ 2 ν) (U : α × β → ℝ)
    (hU : AEStronglyMeasurable U (μ.prod ν))
    (hsections : ∀ᵐ t ∂μ, (fun x => U (t, x)) =ᵐ[ν] (h t : β → ℝ)) :
    ∃ u : α × β → ℝ, u =ᵐ[μ.prod ν] U ∧
      AEStronglyMeasurable u (μ.prod ν) ∧
      ∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 ν,
        hm.toLp (fun x => u (t, x)) = h t := by
  classical
  let u (z : α × β) : ℝ :=
    if (fun x => U (z.1, x)) =ᵐ[ν] (h z.1 : β → ℝ) then U z else (h z.1) z.2
  have hae : u =ᵐ[μ.prod ν] U := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsections] with z hz
    exact ite_eq_left hz
  refine ⟨u, hae, hU.congr hae.symm, ?_⟩
  intro t
  have heq : (fun x => u (t, x)) =ᵐ[ν] (h t : β → ℝ) := by
    by_cases ht : (fun x => U (t, x)) =ᵐ[ν] (h t : β → ℝ)
    · simpa only [u, ite_eq_left ht] using ht
    · simp only [u, ite_eq_right ht]
      exact EventuallyEq.rfl
  have hm : MemLp (fun x => u (t, x)) 2 ν := (memLp_congr_ae heq).mpr (Lp.memLp (h t))
  exact ⟨hm, (MemLp.toLp_congr hm (Lp.memLp (h t)) heq).trans
    (Lp.toLp_coeFn (h t) (Lp.memLp (h t)))⟩

/-- Bochner a.e. strongly measurable L² paths have concrete product a.e.
strongly measurable representatives with the prescribed L² section at every
time. The jointly strongly measurable approximation is retained explicitly. -/
theorem bochnerL2_spacetime_representative
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    (h : α → Lp ℝ 2 ν) (hh : AEStronglyMeasurable h μ) :
    ∃ (U u : α × β → ℝ), StronglyMeasurable U ∧
      u =ᵐ[μ.prod ν] U ∧ AEStronglyMeasurable u (μ.prod ν) ∧
      ∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 ν,
        hm.toLp (fun x => u (t, x)) = h t := by
  obtain ⟨g, hg, heq⟩ := hh
  obtain ⟨U, hU, hsections⟩ := stronglyMeasurable_L2_sections ν g hg
  have hs : ∀ᵐ t ∂μ, (fun x => U (t, x)) =ᵐ[ν] (h t : β → ℝ) := by
    filter_upwards [heq] with t ht
    simpa only [ht] using hsections t
  obtain ⟨u, hu, hum, hus⟩ :=
    representative_section_all_times μ ν h U hU.aestronglyMeasurable hs
  exact ⟨U, u, hU, hu, hum, hus⟩

/-- A continuous H path on the closed interval has a product representative
on the open interval with the correct L² sections, including both endpoints. -/
theorem continuousL2_spacetime_representative
    {β : Type*} [MeasurableSpace β] (ν : Measure β) [SFinite ν]
    {a b : ℝ} (h : ℝ → Lp ℝ 2 ν) (hh : ContinuousOn h (Icc a b)) :
    ∃ (U u : ℝ × β → ℝ), StronglyMeasurable U ∧
      u =ᵐ[(volume.restrict (Ioo a b)).prod ν] U ∧
      AEStronglyMeasurable u ((volume.restrict (Ioo a b)).prod ν) ∧
      ∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 ν,
        hm.toLp (fun x => u (t, x)) = h t := by
  exact bochnerL2_spacetime_representative _ ν h
    (hh.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self)

/-- Zero extension of the all-time interior representative. The spacetime
function vanishes pointwise outside D and retains every interior H section. -/
theorem continuousL2_zeroExterior_spacetime_representative
    {β : Type*} [MeasurableSpace β] (ν : Measure β) [SFinite ν]
    (D : Set β) (hD : MeasurableSet D) {a b : ℝ}
    (h : ℝ → Lp ℝ 2 (ν.restrict D)) (hh : ContinuousOn h (Icc a b)) :
    ∃ (U u : ℝ × β → ℝ), StronglyMeasurable U ∧
      u =ᵐ[(volume.restrict (Ioo a b)).prod ν] U ∧
      AEStronglyMeasurable u ((volume.restrict (Ioo a b)).prod ν) ∧
      (∀ t x, x ∉ D → u (t, x) = 0) ∧
      ∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 (ν.restrict D),
        hm.toLp (fun x => u (t, x)) = h t := by
  classical
  obtain ⟨U, u, hU, hueq, hum, hus⟩ :=
    continuousL2_spacetime_representative (ν.restrict D) h hh
  let B : Set (ℝ × β) := univ ×ˢ D
  have hB : MeasurableSet B := MeasurableSet.univ.prod hD
  have hmeasure : ((volume.restrict (Ioo a b)).prod ν).restrict B =
      (volume.restrict (Ioo a b)).prod (ν.restrict D) := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := volume.restrict (Ioo a b)) (ν := ν) univ D).symm
  have heq : B.indicator u =ᵐ[(volume.restrict (Ioo a b)).prod ν] B.indicator U := by
    apply (ae_eq_restrict_iff_indicator_ae_eq hB).mp
    rwa [hmeasure]
  refine ⟨B.indicator U, B.indicator u, hU.indicator hB, heq,
    (aestronglyMeasurable_indicator_iff hB).mpr (by rwa [hmeasure]), ?_, ?_⟩
  · intro t x hx
    exact indicator_of_notMem (by simpa [B] using hx) u
  · intro t
    obtain ⟨hm, hmt⟩ := hus t
    have hs : (fun x => B.indicator u (t, x)) =ᵐ[ν.restrict D] (fun x => u (t, x)) := by
      filter_upwards [ae_restrict_mem hD] with x hx
      exact indicator_of_mem (by simp [B, hx]) u
    have hm' := (memLp_congr_ae hs).mpr hm
    exact ⟨hm', (MemLp.toLp_congr hm' hm hs).trans hmt⟩

/-- Identify the concrete norm of an all-time L² section. -/
theorem energyRepresentative_section_norm {d : ℕ} (D : Set (Space d))
    (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume.restrict D)) (t : ℝ)
    (hs : ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
      hm.toLp (fun x => u (t, x)) = h t) :
    eLpNorm (fun x => u (t, x)) 2 (volume.restrict D) = ‖h t‖ₑ := by
  obtain ⟨hm, he⟩ := hs
  rw [← he, Lp.eNorm_def, eLpNorm_congr_ae hm.coeFn_toLp]

/-- Continuous domain L² sections attain their initial section in L² on
every smaller set, from the right at an arbitrary starting time. -/
theorem energyRepresentative_shiftedInitialTrace {d : ℕ} (D : Set (Space d))
    {a b : ℝ} (hab : a < b) (u : SpaceTime d → ℝ)
    (h : ℝ → Lp ℝ 2 (volume.restrict D)) (hh : ContinuousOn h (Icc a b))
    (hs : ∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
      hm.toLp (fun x => u (t, x)) = h t)
    (g : Space d → ℝ) (hg : MemLp g 2 (volume.restrict D))
    (hga : hg.toLp g = h a) (A : Set (Space d)) (hAD : A ⊆ D) :
    Tendsto (fun t => eLpNorm (fun x => u (t, x) - g x) 2 (volume.restrict A))
      (𝓝[>] a) (𝓝 0) := by
  have hc : Tendsto h (𝓝[>] a) (𝓝 (h a)) := by
    have hc := hh a (left_mem_Icc.mpr hab.le)
    rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE hab] at hc
    exact hc.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hn : Tendsto (fun t => ‖h t - h a‖ₑ) (𝓝[>] a) (𝓝 0) := by
    simpa using (hc.sub (tendsto_const_nhds (x := h a))).eNorm
  have ht : ∀ᶠ t in 𝓝[>] a, t ∈ Icc a b := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds hab)] with t ht htb
    exact ⟨ht.le, htb.le⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hn
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [ht] with t ht
  obtain ⟨hm, he⟩ := hs t ht
  have heq : (fun x => u (t, x) - g x) =ᵐ[volume.restrict D]
      ⇑(h t - h a) := by
    have hu := hm.coeFn_toLp
    have hg' := hg.coeFn_toLp
    rw [he] at hu
    rw [hga] at hg'
    exact (hu.symm.sub hg'.symm).trans (Lp.coeFn_sub (h t) (h a)).symm
  calc
    _ ≤ eLpNorm (fun x => u (t, x) - g x) 2 (volume.restrict D) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hAD)
    _ = ‖h t - h a‖ₑ := by rw [eLpNorm_congr_ae heq, ← Lp.eNorm_def]

/-- The shifted trace theorem at zero gives the public all-time initial trace. -/
theorem energyRepresentative_hasInitialTrace {d : ℕ} (D : Set (Space d))
    {b : ℝ} (hb : 0 < b) (u : SpaceTime d → ℝ)
    (h : ℝ → Lp ℝ 2 (volume.restrict D)) (hh : ContinuousOn h (Icc 0 b))
    (hs : ∀ t ∈ Icc 0 b, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
      hm.toLp (fun x => u (t, x)) = h t)
    (g : Space d → ℝ) (hg : MemLp g 2 (volume.restrict D))
    (hg0 : hg.toLp g = h 0) : HasInitialTrace D u g := by
  intro A _ hAD
  exact energyRepresentative_shiftedInitialTrace D hb u h hh hs g hg hg0 A hAD

/-- Compact-interval H continuity gives both public mixed norms for the
chosen concrete all-time sections. -/
theorem energyRepresentative_mixedNorms {d : ℕ} (D : Set (Space d))
    {a b : ℝ} (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hh : ContinuousOn h (Icc a b))
    (hs : ∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
      hm.toLp (fun x => u (t, x)) = h t) :
    mixedLpNorm ∞ 2 (Ioo a b) D u < ∞ ∧ mixedLpNorm 2 2 (Ioo a b) D u < ∞ := by
  have hm : AEStronglyMeasurable h (volume.restrict (Ioo a b)) :=
    hh.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
    measurableSet_Ioo Ioo_subset_Icc_self
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hh).isBounded.exists_norm_le
  have hbnd : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖h t‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC (h t) (mem_image_of_mem h (Ioo_subset_Icc_self ht))
  have he (q : ℝ≥0∞) : mixedLpNorm q 2 (Ioo a b) D u =
      eLpNorm (fun t => ‖h t‖ₑ) q (volume.restrict (Ioo a b)) := by
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact energyRepresentative_section_norm D u h t (hs t (Ioo_subset_Icc_self ht))
  have hmem (q : ℝ≥0∞) : MemLp h q (volume.restrict (Ioo a b)) := MemLp.of_bound hm C hbnd
  have hn (q : ℝ≥0∞) : eLpNorm (fun t => ‖h t‖ₑ) q (volume.restrict (Ioo a b)) =
      eLpNorm h q (volume.restrict (Ioo a b)) := by
    exact eLpNorm_congr_eNorm_ae hm.eNorm.aestronglyMeasurable hm
      (Eventually.of_forall fun _ => by simp)
  rw [he ∞, hn ∞, he 2, hn 2]
  exact ⟨(hmem ∞).eLpNorm_lt_top, (hmem 2).eLpNorm_lt_top⟩

/-- The concrete zero extension represents the given V path globally at
almost every time, not just on D. -/
theorem energyRepresentative_ae_energySections {d : ℕ} {s : ℝ}
    (D : Set (Space d)) (hD : MeasurableSet D) {a b : ℝ}
    (w : ℝ → HsZero d s D) (u : SpaceTime d → ℝ)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hae : h =ᵐ[volume.restrict (Ioo a b)] (fun t => HsZero.toL2Domain s D (w t)))
    (hu0 : ∀ t x, x ∉ D → u (t, x) = 0)
    (hs : ∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
      hm.toLp (fun x => u (t, x)) = h t) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      (fun x => u (t, x)) =ᵐ[volume] ⇑(Hs.toL2 s (w t : Hs d s)) := by
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hti
  obtain ⟨hm, hmt⟩ := hs t (Ioo_subset_Icc_self hti)
  have he : (fun x => u (t, x)) =ᵐ[volume.restrict D]
      ⇑(Hs.toL2 s (w t : Hs d s)) := by
    have hsec := hm.coeFn_toLp
    rw [hmt, ht] at hsec
    exact hsec.symm.trans (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (w t : Hs d s)))
  apply ae_of_ae_restrict_of_ae_restrict_compl D he
  have hz : (fun x => u (t, x)) =ᵐ[volume.restrict Dᶜ] 0 := by
    filter_upwards [ae_restrict_mem hD.compl] with x hx
    exact hu0 t x hx
  exact hz.trans (HsZero.exterior_ae_zero s D (w t)).symm

/-- Measurable sections give the selected representative finite integrated full energy and
almost-everywhere membership in the energy space. -/
theorem energyRepresentative_integratedEnergy {d : ℕ} {s : ℝ}
    {a b : ℝ} (w : ℝ → Hs d s) (hw : MemLp w 2 (volume.restrict (Ioo a b)))
    (u : SpaceTime d → ℝ)
    (hum : AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)))
    (hrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (fun x => u (t, x)) =ᵐ[volume] ⇑(Hs.toL2 s (w t))) :
    eLpNorm u 2 (volume.restrict (Ioo a b ×ˢ univ)) < ∞ ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s univ univ (fun x => u (t, x))) < ∞ := by
  let U := hum.mk u
  let v := hw.aestronglyMeasurable.mk w
  have hv : StronglyMeasurable v := hw.aestronglyMeasurable.stronglyMeasurable_mk
  have hvL2 : MemLp v 2 (volume.restrict (Ioo a b)) :=
    (memLp_congr_ae hw.aestronglyMeasurable.ae_eq_mk).mp hw
  have hU : Measurable U := hum.measurable_mk
  have hus : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (fun x => u (t, x)) =ᵐ[volume] (fun x => U (t, x)) := by
    simpa only [U, EventuallyEq, Measure.restrict_univ] using
      ae_slices_of_ae_spacetime_restrict hum.ae_eq_mk
  have hvs : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(Hs.toL2 s (v t)) =ᵐ[volume] (fun x => U (t, x)) := by
    filter_upwards [hus, hrep, hw.aestronglyMeasurable.ae_eq_mk] with t ht hr hv'
    change w t = v t at hv'
    rw [← hv']
    exact hr.symm.trans ht
  obtain ⟨hL2, hE⟩ := product_L2_and_energy_of_memLp_hs_section s (Ioo a b) U hU v hv hvL2 hvs
  refine ⟨?_, ?_⟩
  · rwa [eLpNorm_congr_ae hum.ae_eq_mk]
  · have he : (fun t => fractionalEnergy s univ univ (fun x => u (t, x)))
        =ᵐ[volume.restrict (Ioo a b)]
        (fun t => fractionalEnergy s univ univ (fun x => U (t, x))) := by
      filter_upwards [hus] with t ht
      exact fractionalEnergy_congr_ae s univ univ ht
    rwa [lintegral_congr_ae he]

/-- A zero-exterior L² section has the weighted L¹ tail bound from
Cauchy--Schwarz on D. No full-space regularity of the section is needed. -/
theorem energyRepresentative_weightedTail_bound {d : ℕ} {s : ℝ}
    (hs : 0 ≤ (d : ℝ) + 2 * s) (D : Set (Space d)) (hD : MeasurableSet D)
    (v : Space d → ℝ) (hv : MemLp v 2 (volume.restrict D))
    (hv0 : ∀ x, x ∉ D → v x = 0) :
    weightedTailNorm s v ≤ eLpNorm v 2 (volume.restrict D) *
      (volume D) ^ (1 / 2 : ℝ) := by
  have hpoint (x : Space d) :
      ENNReal.ofReal (|v x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) ≤
        D.indicator (fun x => ‖v x‖ₑ) x := by
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, Real.eNorm_eq_ofReal_abs]
      apply ENNReal.ofReal_le_ofReal
      exact div_le_self (abs_nonneg _)
        (Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg _)) hs)
    · simp [indicator_of_notMem hx, hv0 x hx]
  calc
    weightedTailNorm s v ≤ ∫⁻ x, D.indicator (fun x => ‖v x‖ₑ) x := lintegral_mono hpoint
    _ = ∫⁻ x in D, ‖v x‖ₑ := lintegral_indicator hD _
    _ = eLpNorm v 1 (volume.restrict D) :=
      (eLpNorm_one_eq_lintegral_eNorm hv.aestronglyMeasurable).symm
    _ ≤ eLpNorm v 2 (volume.restrict D) * (volume D) ^ (1 / 2 : ℝ) := by
      convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
          (by norm_num) hv.aestronglyMeasurable using 1; norm_num

/-- Integrate the spatial tail bound with the time Cauchy--Schwarz bound.
The factors retain the actual domain and interval volumes and mixed L² norm. -/
theorem energyRepresentative_weightedTail {d : ℕ} {s : ℝ}
    (hs : 0 ≤ (d : ℝ) + 2 * s) (D : Set (Space d)) (hD : MeasurableSet D)
    (hbD : Bornology.IsBounded D) {a b : ℝ}
    (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hh : ContinuousOn h (Icc a b))
    (hu0 : ∀ t x, x ∉ D → u (t, x) = 0)
    (hsec : ∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
      hm.toLp (fun x => u (t, x)) = h t) :
    (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => u (t, x))) ≤
      mixedLpNorm 2 2 (Ioo a b) D u *
        (volume (Ioo a b)) ^ (1 / 2 : ℝ) * (volume D) ^ (1 / 2 : ℝ) ∧
    (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => u (t, x))) < ∞ := by
  have hm : AEStronglyMeasurable h (volume.restrict (Ioo a b)) :=
    hh.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  have he : (fun t => eLpNorm (fun x => u (t, x)) 2 (volume.restrict D))
      =ᵐ[volume.restrict (Ioo a b)] (fun t => ‖h t‖ₑ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact energyRepresentative_section_norm D u h t (hsec t (Ioo_subset_Icc_self ht))
  have hDfin : volume D ≠ ∞ := hbD.measure_lt_top.ne
  have hbound : (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => u (t, x))) ≤
      mixedLpNorm 2 2 (Ioo a b) D u *
        (volume (Ioo a b)) ^ (1 / 2 : ℝ) * (volume D) ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ ∫⁻ t in Ioo a b, ‖h t‖ₑ * (volume D) ^ (1 / 2 : ℝ) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo, he] with t ht he'
        obtain ⟨hv, _⟩ := hsec t (Ioo_subset_Icc_self ht)
        simpa only [he'] using energyRepresentative_weightedTail_bound hs D hD
          (fun x => u (t, x)) hv (hu0 t)
      _ = eLpNorm (fun t => ‖h t‖ₑ) 1 (volume.restrict (Ioo a b)) *
          (volume D) ^ (1 / 2 : ℝ) := by
        rw [lintegral_mul_const' _ _ (by finiteness)]
        rw [eLpNorm_one_eq_lintegral_eNorm hm.eNorm.aestronglyMeasurable]
        simp only [eNorm_eq_self]
      _ ≤ (eLpNorm (fun t => ‖h t‖ₑ) 2 (volume.restrict (Ioo a b)) *
          (volume (Ioo a b)) ^ (1 / 2 : ℝ)) * (volume D) ^ (1 / 2 : ℝ) := by
        gcongr
        convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
          (by norm_num) hm.eNorm.aestronglyMeasurable using 1; norm_num
      _ = _ := by rw [← eLpNorm_congr_ae he]; rfl
  refine ⟨hbound, hbound.trans_lt ?_⟩
  have hmix := (energyRepresentative_mixedNorms D u h hh hsec).2
  have hIfin : volume (Ioo a b) ≠ ∞ := by simp
  finiteness

/-- The continuous trace of a zero-exterior L² energy path selects a concrete representative. -/
theorem energyRepresentative_zeroExterior {d : ℕ} {s : ℝ}
    (hs : 0 ≤ (d : ℝ) + 2 * s) (D : Set (Space d)) (hD : MeasurableSet D)
    (hbD : Bornology.IsBounded D) {a b : ℝ}
    (w : ℝ → HsZero d s D) (hw : MemLp w 2 (volume.restrict (Ioo a b)))
    (h : ℝ → Lp ℝ 2 (volume.restrict D)) (hh : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[volume.restrict (Ioo a b)] (fun t => HsZero.toL2Domain s D (w t))) :
    ∃ u : SpaceTime d → ℝ,
      AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)) ∧
      (∀ t x, x ∉ D → u (t, x) = 0) ∧
      (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = h t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (fun x => u (t, x)) =ᵐ[volume] ⇑(Hs.toL2 s (w t : Hs d s))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        MemHs s (fun x => u (t, x))) ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s univ univ (fun x => u (t, x))) < ∞ ∧
      mixedLpNorm ∞ 2 (Ioo a b) D u < ∞ ∧
      mixedLpNorm 2 2 (Ioo a b) D u < ∞ ∧
      (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => u (t, x))) ≤
        mixedLpNorm 2 2 (Ioo a b) D u *
          (volume (Ioo a b)) ^ (1 / 2 : ℝ) * (volume D) ^ (1 / 2 : ℝ) ∧
      (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => u (t, x))) < ∞ := by
  obtain ⟨U, u, _, _, hum, hu0, hus⟩ :=
    continuousL2_zeroExterior_spacetime_representative volume D hD h hh
  have hmeasure : (volume.restrict (Ioo a b)).prod (volume : Measure (Space d)) =
      volume.restrict (Ioo a b ×ˢ univ) := by
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using
      (Measure.prod_restrict (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (Space d))) (Ioo a b) univ)
  rw [hmeasure] at hum
  have hsec := fun t (_ : t ∈ Icc a b) => hus t
  have hrep := energyRepresentative_ae_energySections D hD w u h hae hu0 hsec
  have hwHs : MemLp (fun t => (w t : Hs d s)) 2 (volume.restrict (Ioo a b)) :=
    hw.of_le (continuous_subtypeVal.comp_aestronglyMeasurable hw.aestronglyMeasurable)
      (Eventually.of_forall fun _ => le_rfl)
  have hE := (energyRepresentative_integratedEnergy (fun t => (w t : Hs d s))
    hwHs u hum hrep).2
  have hmix := energyRepresentative_mixedNorms D u h hh hsec
  have htail := energyRepresentative_weightedTail hs D hD hbD u h hh hu0 hsec
  refine ⟨u, hum, hu0, hsec, hrep, ?_, hE, hmix.1, hmix.2, htail⟩
  filter_upwards [hrep] with t ht
  refine ⟨(memLp_congr_ae ht).mpr (Lp.memLp _), ?_⟩
  rw [fractionalEnergy_congr_ae s univ univ ht]
  exact (Hs.memHs_rep s (w t : Hs d s)).2

end MathLeanDirichletHeatKernelBounds.Internal.Variational
