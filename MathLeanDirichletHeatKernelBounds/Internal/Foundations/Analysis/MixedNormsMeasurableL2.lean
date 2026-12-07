/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergySpaceComplete

/-! Measurable spatial slices with square-integrable norms. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [PseudoMetricSpace β]
  [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]

theorem measurable_of_measurable_dist (f : α → β)
    (hf : ∀ b : β, Measurable (fun a => dist (f a) b)) : Measurable f := by
  apply measurable_of_isOpen
  intro U hU
  let S : Set (β × ℝ) := {p | Metric.ball p.1 p.2 ⊆ U}
  have hcover : U = ⋃ p ∈ S, Metric.ball p.1 p.2 := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
      exact Set.mem_iUnion₂.mpr ⟨(x, r), hball, Metric.mem_ball_self hr⟩
    · intro hx
      rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
      exact hp hxp
  obtain ⟨T, hTS, hTc, hTcover⟩ :=
    TopologicalSpace.isOpen_biUnion_countable S (fun p : β × ℝ => Metric.ball p.1 p.2)
      (fun _ _ => Metric.isOpen_ball)
  rw [hcover, ← hTcover]
  have : Countable T := hTc.to_subtype
  have hpre : f ⁻¹' (⋃ p ∈ T, Metric.ball p.1 p.2) =
      ⋃ p : T, f ⁻¹' Metric.ball p.val.1 p.val.2 := by
    ext x
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun p : T => by
    change MeasurableSet {a | dist (f a) p.val.1 < p.val.2}
    exact measurableSet_lt (hf p.val.1) measurable_const

variable {d : ℕ}

/-- Canonical totalized L² section of a jointly measurable concrete function. -/
noncomputable def spatialL2Section (u : SpaceTime d → ℝ) (t : ℝ) :
    Lp ℝ 2 (volume : Measure (Space d)) := by
  classical
  by_cases h : eLpNorm (fun x => u (t, x)) 2 (volume : Measure (Space d)) < ∞
  · exact (show MemLp (fun x => u (t, x)) 2 volume from by
      rw [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)]
      exact h).toLp (fun x => u (t, x))
  · exact 0

theorem spatialL2Section_ae (u : SpaceTime d → ℝ) (t : ℝ)
    (h : eLpNorm (fun x => u (t, x)) 2 (volume : Measure (Space d)) < ∞) :
    (spatialL2Section u t : Space d → ℝ) =ᵐ[volume] (fun x => u (t, x)) := by
  unfold spatialL2Section
  simp only [dite_eq_left h]
  exact MemLp.coeFn_toLp (show MemLp (fun x => u (t, x)) 2 volume from by
    rwa [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)])

theorem measurable_spatialL2Section (u : SpaceTime d → ℝ) (hu : Measurable u) :
    StronglyMeasurable (spatialL2Section u) := by
  have : MeasurableSpace.CountablyGenerated (Space d) := inferInstance
  have : SFinite (volume : Measure (Space d)) := inferInstance
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : IsSeparable (volume : Measure (Space d)) := inferInstance
  have : SecondCountableTopology (Lp ℝ 2 (volume : Measure (Space d))) := inferInstance
  let : MeasurableSpace (Lp ℝ 2 (volume : Measure (Space d))) := borel _
  have : BorelSpace (Lp ℝ 2 (volume : Measure (Space d))) := ⟨rfl⟩
  apply stronglyMeasurable_iff_measurable.mpr
  let F := spatialL2Section u
  let N := fun t : ℝ => eLpNorm (fun x => u (t, x)) 2
    (volume : Measure (Space d))
  have hN : Measurable N := by
    simpa [N] using measurable_spatial_eLpNorm_two Set.univ u hu
  apply measurable_of_measurable_dist
  intro g
  have hdiff : Measurable (fun t : ℝ =>
      eLpNorm (fun x : Space d => u (t, x) - g x) 2 volume) := by
    simpa only [Measure.restrict_univ] using
      (measurable_spatial_eLpNorm_two Set.univ
        (fun z : SpaceTime d => u z - g z.2)
        (hu.sub ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)))
  have hcase : (fun t : ℝ => dist (F t) g) =
      (fun t => if N t < ∞ then
        (eLpNorm (fun x : Space d => u (t, x) - g x) 2 volume).toReal
      else dist (0 : Lp ℝ 2 volume) g) := by
    funext t
    by_cases ht : N t < ∞
    · simp only [ht, ↓reduceIte]
      rw [dist_eq_norm, Lp.norm_def]
      congr 1
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub (F t) g, spatialL2Section_ae u t ht]
        with x hsub hsec
      rw [hsub]
      simpa only [Pi.sub_apply] using congrArg (fun y : ℝ => y - g x) hsec
    · simp only [ht, ↓reduceIte]
      simp [F, spatialL2Section, N, ht]
  rw [hcase]
  exact Measurable.ite (measurableSet_lt hN measurable_const)
    hdiff.ennreal_toReal measurable_const

variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]

/-- The spatial L² norm is measurable for a jointly measurable function over
an arbitrary measured spatial factor. -/
theorem measurable_slice_eLpNorm_two (v : ℝ × X → ℝ) (hv : Measurable v) :
    Measurable (fun t : ℝ => eLpNorm (fun x => v (t, x)) 2 ν) := by
  have hs (t : ℝ) : AEStronglyMeasurable (fun x => v (t, x)) ν :=
    (hv.comp (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (hs _)]
  have hm : Measurable (fun t : ℝ =>
      ∫⁻ x : X, ‖v (t, x)‖ₑ ^ (2 : ℝ) ∂ν) :=
    (hv.eNorm.pow_const (2 : ℝ)).lintegral_prod_right
  fun_prop

/-- Totalized L² section over a measured spatial factor. -/
noncomputable def l2Slice (v : ℝ × X → ℝ) (t : ℝ) : Lp ℝ 2 ν := by
  classical
  by_cases h : eLpNorm (fun x => v (t, x)) 2 ν < ∞
  · exact ((memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 h).toLp _
  · exact 0

omit [SFinite ν] in
theorem l2Slice_ae [_νSFinite : SFinite ν] (v : ℝ × X → ℝ) (t : ℝ)
    (h : eLpNorm (fun x => v (t, x)) 2 ν < ∞) :
    (l2Slice ν v t : X → ℝ) =ᵐ[ν] (fun x => v (t, x)) := by
  unfold l2Slice
  simp only [dite_eq_left h]
  exact MemLp.coeFn_toLp ((memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 h)

/-- L²-valued measurability from joint measurability and spatial norm measurability. -/
theorem stronglyMeasurable_l2Slice [SecondCountableTopology (Lp ℝ 2 ν)]
    (v : ℝ × X → ℝ) (hv : Measurable v) :
    StronglyMeasurable (l2Slice ν v) := by
  let : MeasurableSpace (Lp ℝ 2 ν) := borel _
  have : BorelSpace (Lp ℝ 2 ν) := ⟨rfl⟩
  apply stronglyMeasurable_iff_measurable.mpr
  let F := l2Slice ν v
  let N := fun t : ℝ => eLpNorm (fun x => v (t, x)) 2 ν
  have hN : Measurable N := measurable_slice_eLpNorm_two ν v hv
  apply measurable_of_measurable_dist
  intro g
  have hdiff : Measurable (fun t : ℝ =>
      eLpNorm (fun x : X => v (t, x) - g x) 2 ν) :=
    measurable_slice_eLpNorm_two ν (fun z => v z - g z.2)
      (hv.sub ((Lp.stronglyMeasurable g).measurable.comp measurable_snd))
  have hcase : (fun t : ℝ => dist (F t) g) =
      (fun t => if N t < ∞ then
        (eLpNorm (fun x : X => v (t, x) - g x) 2 ν).toReal
      else dist (0 : Lp ℝ 2 ν) g) := by
    funext t
    by_cases ht : N t < ∞
    · simp only [ht, ↓reduceIte]
      rw [dist_eq_norm, Lp.norm_def]
      congr 1
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub (F t) g, l2Slice_ae ν v t ht]
        with x hsub hsec
      rw [hsub]
      simpa only [Pi.sub_apply] using congrArg (fun y : ℝ => y - g x) hsec
    · simp only [ht, ↓reduceIte]
      simp [F, l2Slice, N, ht]
  rw [hcase]
  exact Measurable.ite (measurableSet_lt hN measurable_const)
    hdiff.ennreal_toReal measurable_const

/-- Jointly measurable Gagliardo difference quotient on time and spatial pairs. -/
theorem measurable_joint_gagliardoDifference (s : ℝ)
    (u : SpaceTime d → ℝ) (hu : Measurable u) :
    Measurable (fun z : ℝ × (Space d × Space d) =>
      gagliardoDifference s (fun x => u (z.1, x)) z.2) := by
  unfold gagliardoDifference
  fun_prop

/-- Totalized L² difference-field section. -/
noncomputable def differenceL2Section (s : ℝ) (u : SpaceTime d → ℝ) (t : ℝ) :
    Lp ℝ 2 (volume : Measure (Space d × Space d)) :=
  l2Slice volume (fun z : ℝ × (Space d × Space d) =>
    gagliardoDifference s (fun x => u (z.1, x)) z.2) t

theorem measurable_differenceL2Section (s : ℝ)
    (u : SpaceTime d → ℝ) (hu : Measurable u) :
    StronglyMeasurable (differenceL2Section s u) := by
  have : MeasurableSpace.CountablyGenerated (Space d × Space d) := inferInstance
  have : SFinite (volume : Measure (Space d × Space d)) := inferInstance
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : IsSeparable (volume : Measure (Space d × Space d)) := inferInstance
  have : SecondCountableTopology
      (Lp ℝ 2 (volume : Measure (Space d × Space d))) := inferInstance
  exact stronglyMeasurable_l2Slice volume _
    (measurable_joint_gagliardoDifference s u hu)

theorem differenceL2Section_ae (s : ℝ) (u : SpaceTime d → ℝ) (t : ℝ)
    (h : MemHs s (fun x => u (t, x))) :
    (differenceL2Section s u t : Space d × Space d → ℝ) =ᵐ[volume]
      gagliardoDifference s (fun x => u (t, x)) := by
  apply l2Slice_ae
  exact ((memHs_iff_memLp_gagliardo s _).mp h).2.eLpNorm_lt_top

/-- The graph section, totalized to zero on exceptional times. -/
noncomputable def energyGraphSection (s : ℝ) (u : SpaceTime d → ℝ)
    (t : ℝ) : Hs d s := by
  classical
  by_cases h : MemHs s (fun x => u (t, x))
  · exact Hs.ofMemHs s (fun x => u (t, x)) h
  · exact 0

theorem energyGraphSection_ae (s : ℝ) (u : SpaceTime d → ℝ) (t : ℝ)
    (h : MemHs s (fun x => u (t, x))) :
    (Hs.toL2 s (energyGraphSection s u t) : Space d → ℝ) =ᵐ[volume]
      (fun x => u (t, x)) := by
  unfold energyGraphSection
  simp only [dite_eq_left h]
  exact Hs.ofMemHs_ae s (fun x => u (t, x)) h

theorem measurable_energy_memHs_times (s : ℝ) (u : SpaceTime d → ℝ)
    (hu : Measurable u) :
    MeasurableSet {t : ℝ | MemHs s (fun x => u (t, x))} := by
  have hN : Measurable (fun t : ℝ =>
      eLpNorm (fun x => u (t, x)) 2 (volume : Measure (Space d))) := by
    simpa only [Measure.restrict_univ] using measurable_spatial_eLpNorm_two Set.univ u hu
  have hE := measurable_global_energy_sections s u hu
  have heq : {t : ℝ | MemHs s (fun x => u (t, x))} =
      {t | eLpNorm (fun x => u (t, x)) 2 (volume : Measure (Space d)) < ∞ ∧
        fractionalEnergy s Set.univ Set.univ (fun x => u (t, x)) < ∞} := by
    ext t
    simp only [Set.mem_ofPred_eq, MemHs, memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)]
  rw [heq]
  exact (measurableSet_lt hN measurable_const).inter
    (measurableSet_lt hE measurable_const)

theorem energyGraphSection_val (s : ℝ) (u : SpaceTime d → ℝ) (t : ℝ)
    (h : MemHs s (fun x => u (t, x))) :
    (energyGraphSection s u t : HsAmbient d) =
      WithLp.toLp 2 (spatialL2Section u t, differenceL2Section s u t) := by
  unfold energyGraphSection
  simp only [dite_eq_left h]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply Lp.ext
    exact (Hs.ofMemHs_ae s _ h).trans
      (spatialL2Section_ae u t h.1.eLpNorm_lt_top).symm
  · apply Lp.ext
    have hg := Hs.graph s (Hs.ofMemHs s (fun x => u (t, x)) h)
    have hfirst := Hs.ofMemHs_ae s (fun x => u (t, x)) h
    exact hg.trans ((gagliardoDifference_congr_ae s hfirst).trans
      (differenceL2Section_ae s u t h).symm)

/-- Joint measurability, with no Bochner hypothesis, produces strongly
measurable Hˢ-valued graph sections. -/
theorem stronglyMeasurable_energyGraphSection (s : ℝ)
    (u : SpaceTime d → ℝ) (hu : Measurable u) :
    StronglyMeasurable (energyGraphSection s u) := by
  classical
  have hpair : StronglyMeasurable (fun t : ℝ =>
      (spatialL2Section u t, differenceL2Section s u t)) :=
    (measurable_spatialL2Section u hu).prodMk
      (measurable_differenceL2Section s u hu)
  have hwith : StronglyMeasurable (fun t : ℝ =>
      (WithLp.toLp 2 (spatialL2Section u t, differenceL2Section s u t) :
        HsAmbient d)) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp_stronglyMeasurable hpair
  have hval : (fun t : ℝ => (energyGraphSection s u t : HsAmbient d)) =
      (fun t : ℝ => if MemHs s (fun x => u (t, x)) then
        WithLp.toLp 2 (spatialL2Section u t, differenceL2Section s u t)
      else 0) := by
    funext t
    by_cases ht : MemHs s (fun x => u (t, x))
    · simp only [ht, ↓reduceIte]
      exact energyGraphSection_val s u t ht
    · simp only [ht, ↓reduceIte]
      simp [energyGraphSection, ht]
  apply (Embedding.comp_stronglyMeasurable_iff
    (g := (Subtype.val : Hs d s → HsAmbient d))
    Topology.IsEmbedding.subtypeVal).mp
  rw [hval]
  exact StronglyMeasurable.ite (measurable_energy_memHs_times s u hu)
    hwith stronglyMeasurable_const

/-- Concrete finite product L² and integrated energy yield strongly measurable
Hˢ sections with their actual spatial representatives and energy identity. -/
theorem measurable_energyGraphSection_of_product_L2_and_energy (s : ℝ) (I : Set ℝ)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hL2 : eLpNorm u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ∞)
    (hE : (∫⁻ t in I,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ∞) :
    StronglyMeasurable (energyGraphSection s u) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        (Hs.toL2 s (energyGraphSection s u t) : Space d → ℝ) =ᵐ[volume]
          (fun x => u (t, x)) ∧
        ‖energyGraphSection s u t‖ ^ 2 =
          ‖Hs.toL2 s (energyGraphSection s u t)‖ ^ 2 +
            (fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))).toReal := by
  refine ⟨stronglyMeasurable_energyGraphSection s u hu, ?_⟩
  filter_upwards [ae_memHs_of_product_L2_and_energy s I u hu hL2 hE]
    with t ht
  have hrep := energyGraphSection_ae s u t ht
  refine ⟨hrep, ?_⟩
  rw [Hs.norm_sq_eq_energy s (energyGraphSection s u t),
    fractionalEnergy_congr_ae s Set.univ Set.univ hrep]

end MathLeanDirichletHeatKernelBounds.Internal
