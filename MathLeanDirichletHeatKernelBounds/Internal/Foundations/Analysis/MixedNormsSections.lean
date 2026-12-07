/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsMeasurableL2

/-! Concrete zero-exterior energy sections obtained by Fubini. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Jointly measurable finite-energy data with a product-space zero exterior trace
have zero-exterior graph representatives at almost every time. -/
theorem ae_zeroExterior_graph_of_product_L2_and_energy (s : ℝ) (I : Set ℝ)
    (D : Set (Space d)) (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hL2 : eLpNorm u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ∞)
    (hE : (∫⁻ t in I,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ∞)
    (hzero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ∃ v : HsZero d s D,
        (Hs.toL2 s (v : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => u (t, x)) := by
  have hmem := ae_memHs_of_product_L2_and_energy s I u hu hL2 hE
  have hz : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (fun x => u (t, x)) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0 := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict (I := I) (D := Dᶜ) hzero]
      with t ht
    exact ht
  filter_upwards [hmem, hz] with t hmt hzt
  exact ⟨HsZero.ofMemHs s D (fun x => u (t, x)) hmt hzt,
    Hs.ofMemHs_ae s (fun x => u (t, x)) hmt⟩

/-- The measurable graph section lifted to the closed zero-exterior subspace,
with zero used at exceptional times. -/
noncomputable def zeroExteriorEnergyGraphSection (s : ℝ) (D : Set (Space d))
    (u : SpaceTime d → ℝ) (t : ℝ) : HsZero d s D := by
  classical
  by_cases h : energyGraphSection s u t ∈ HsZero d s D
  · exact ⟨energyGraphSection s u t, h⟩
  · exact 0

theorem stronglyMeasurable_zeroExteriorEnergyGraphSection (s : ℝ)
    (D : Set (Space d)) (u : SpaceTime d → ℝ) (hu : Measurable u) :
    StronglyMeasurable (zeroExteriorEnergyGraphSection s D u) := by
  classical
  have hgraph := stronglyMeasurable_energyGraphSection s u hu
  have hset : MeasurableSet
      {t : ℝ | energyGraphSection s u t ∈ HsZero d s D} := by
    let : MeasurableSpace (Hs d s) := borel _
    have : BorelSpace (Hs d s) := ⟨rfl⟩
    exact hgraph.measurable (isClosed_HsZero s D).measurableSet
  have hval : (fun t : ℝ => (zeroExteriorEnergyGraphSection s D u t : Hs d s)) =
      (fun t : ℝ => if energyGraphSection s u t ∈ HsZero d s D then
        energyGraphSection s u t else 0) := by
    funext t
    by_cases ht : energyGraphSection s u t ∈ HsZero d s D
    · simp [zeroExteriorEnergyGraphSection, ht]
    · simp [zeroExteriorEnergyGraphSection, ht]
  apply (Embedding.comp_stronglyMeasurable_iff
    (g := (Subtype.val : HsZero d s D → Hs d s))
    Topology.IsEmbedding.subtypeVal).mp
  rw [hval]
  exact StronglyMeasurable.ite hset hgraph stronglyMeasurable_const

/-- The closed-subspace lift agrees with concrete zero-exterior energy data
almost everywhere on the given time set. -/
theorem measurable_zeroExteriorEnergyGraphSection_of_product_L2_and_energy
    (s : ℝ) (I : Set ℝ) (D : Set (Space d))
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hL2 : eLpNorm u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ∞)
    (hE : (∫⁻ t in I,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ∞)
    (hzero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0) :
    StronglyMeasurable (zeroExteriorEnergyGraphSection s D u) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        (Hs.toL2 s (zeroExteriorEnergyGraphSection s D u t : Hs d s) :
          Space d → ℝ) =ᵐ[volume] (fun x => u (t, x)) := by
  refine ⟨stronglyMeasurable_zeroExteriorEnergyGraphSection s D u hu, ?_⟩
  have hmem := ae_memHs_of_product_L2_and_energy s I u hu hL2 hE
  have hz : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (fun x => u (t, x)) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0 := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict (I := I) (D := Dᶜ) hzero]
      with t ht
    exact ht
  filter_upwards [hmem, hz] with t ht hzt
  have hmember : energyGraphSection s u t ∈ HsZero d s D := by
    have heq : energyGraphSection s u t =
        Hs.ofMemHs s (fun x => u (t, x)) ht := by
      unfold energyGraphSection
      simp only [dite_eq_left ht]
    rw [heq]
    exact (HsZero.ofMemHs s D (fun x => u (t, x)) ht hzt).property
  change (Hs.toL2 s (zeroExteriorEnergyGraphSection s D u t : Hs d s) :
    Space d → ℝ) =ᵐ[volume] (fun x => u (t, x))
  simpa [zeroExteriorEnergyGraphSection, hmember] using
    energyGraphSection_ae s u t ht

/-- Conversely, the Hˢ graph norm integral splits into its spatial L²
and concrete fractional-energy integrals. -/
theorem lintegral_energyGraphSection_norm_sq (s : ℝ) (I : Set ℝ)
    (v : ℝ → Hs d s) (hv : StronglyMeasurable v) :
    (∫⁻ t in I, ENNReal.ofReal (‖v t‖ ^ 2)) =
      (∫⁻ t in I, ENNReal.ofReal (‖Hs.toL2 s (v t)‖ ^ 2)) +
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (Hs.toL2 s (v t) : Space d → ℝ)) := by
  have hfirst : Measurable (fun t : ℝ =>
      ENNReal.ofReal (‖Hs.toL2 s (v t)‖ ^ 2)) := by
    have hm : StronglyMeasurable (fun t : ℝ => Hs.toL2 s (v t)) := by
      simpa only [Hs.toL2CLM_apply] using
        (Hs.toL2CLM s).continuous.comp_stronglyMeasurable hv
    exact (hm.norm.measurable.pow_const 2).ennreal_ofReal
  have hpoint (t : ℝ) :
      ENNReal.ofReal (‖v t‖ ^ 2) =
        ENNReal.ofReal (‖Hs.toL2 s (v t)‖ ^ 2) +
          fractionalEnergy s Set.univ Set.univ
            (Hs.toL2 s (v t) : Space d → ℝ) := by
    rw [Hs.norm_sq s (v t), ENNReal.ofReal_add
      (sq_nonneg _) (sq_nonneg _)]
    rw [← Hs.energy_eq_snd_norm_sq s (v t)]
    rw [ENNReal.ofReal_toReal (Hs.memHs_rep s (v t)).2.ne]
  simp_rw [hpoint]
  exact lintegral_add_left hfirst _

/-- For concrete finite-energy data, the graph norm integral recovers the
actual integrated energy of the original jointly measurable function. -/
theorem lintegral_concrete_energyGraphSection_norm_sq (s : ℝ) (I : Set ℝ)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hL2 : eLpNorm u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ∞)
    (hE : (∫⁻ t in I,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ∞) :
    (∫⁻ t in I, ENNReal.ofReal (‖energyGraphSection s u t‖ ^ 2)) =
      (∫⁻ t in I, ENNReal.ofReal
        (‖Hs.toL2 s (energyGraphSection s u t)‖ ^ 2)) +
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => u (t, x))) := by
  obtain ⟨hsm, hrep⟩ :=
    measurable_energyGraphSection_of_product_L2_and_energy s I u hu hL2 hE
  rw [lintegral_energyGraphSection_norm_sq s I (energyGraphSection s u) hsm]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hrep] with t ht
  exact fractionalEnergy_congr_ae s Set.univ Set.univ ht.1

/-- The temporal integral of the first graph component is precisely the
square of the public mixed L² norm of the concrete data. -/
theorem lintegral_energyGraphSection_L2_eq_mixed (s : ℝ) (I : Set ℝ)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hL2 : eLpNorm u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ∞)
    (hE : (∫⁻ t in I,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ∞) :
    (∫⁻ t in I, ENNReal.ofReal
      (‖Hs.toL2 s (energyGraphSection s u t)‖ ^ 2)) =
      mixedLpNorm 2 2 I Set.univ u ^ (2 : ℕ) := by
  let μ := (volume : Measure ℝ).restrict I
  let F := fun t : ℝ => eLpNorm (fun x => u (t, x)) 2
    (volume : Measure (Space d))
  have hF : Measurable F := by
    simpa [F] using measurable_spatial_eLpNorm_two Set.univ u hu
  have hFa : AEStronglyMeasurable F μ :=
    hF.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hFpow := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := (2 : ℝ≥0))
    (by norm_num) hFa
  norm_num at hFpow
  have hrep :=
    (measurable_energyGraphSection_of_product_L2_and_energy
      s I u hu hL2 hE).2
  have hpt : ∀ᵐ t ∂μ,
      ENNReal.ofReal (‖Hs.toL2 s (energyGraphSection s u t)‖ ^ 2) =
        F t ^ (2 : ℕ) := by
    filter_upwards [hrep] with t ht
    have heq : eLpNorm
        (Hs.toL2 s (energyGraphSection s u t) : Space d → ℝ) 2 volume =
        F t := eLpNorm_congr_ae ht.1
    rw [Lp.norm_def, ENNReal.ofReal_pow (by positivity :
      0 ≤ (eLpNorm (Hs.toL2 s (energyGraphSection s u t) :
        Space d → ℝ) 2 volume).toReal),
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), heq]
  calc
    (∫⁻ t in I, ENNReal.ofReal
      (‖Hs.toL2 s (energyGraphSection s u t)‖ ^ 2)) =
        ∫⁻ t, F t ^ (2 : ℕ) ∂μ := lintegral_congr_ae hpt
    _ = eLpNorm F 2 μ ^ (2 : ℕ) := hFpow.symm
    _ = mixedLpNorm 2 2 I Set.univ u ^ (2 : ℕ) := by
      simp [F, μ, mixedLpNorm]

/-- The full Hˢ norm integral equals the public mixed L² mass squared plus
the integrated concrete Gagliardo energy. -/
theorem lintegral_energyGraphSection_norm_eq_mixed_plus_energy (s : ℝ) (I : Set ℝ)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hL2 : eLpNorm u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ∞)
    (hE : (∫⁻ t in I,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ∞) :
    (∫⁻ t in I, ENNReal.ofReal (‖energyGraphSection s u t‖ ^ 2)) =
      mixedLpNorm 2 2 I Set.univ u ^ (2 : ℕ) +
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => u (t, x))) := by
  rw [lintegral_concrete_energyGraphSection_norm_sq s I u hu hL2 hE,
    lintegral_energyGraphSection_L2_eq_mixed s I u hu hL2 hE]

/-- Finite concrete space-time L² and integrated energy make the measurable
Hˢ graph section square integrable in time. -/
theorem memLp_energyGraphSection_of_product_L2_and_energy (s : ℝ) (I : Set ℝ)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hL2 : eLpNorm u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ∞)
    (hE : (∫⁻ t in I,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ∞) :
    MemLp (energyGraphSection s u) 2 ((volume : Measure ℝ).restrict I) := by
  let μ := (volume : Measure ℝ).restrict I
  let F := fun t : ℝ => eLpNorm (fun x => u (t, x)) 2
    (volume : Measure (Space d))
  have hF : Measurable F := by
    simpa [F] using measurable_spatial_eLpNorm_two Set.univ u hu
  have hFN : eLpNorm F 2 μ < ∞ := by
    have hmixed : mixedLpNorm 2 2 I Set.univ u < ∞ := by
      rw [mixedLpNorm_two_two_eq_prod I Set.univ u hu]
      exact hL2
    simpa [F, μ, mixedLpNorm] using hmixed
  have hFa : AEStronglyMeasurable F μ :=
    hF.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hFpow := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := (2 : ℝ≥0))
    (by norm_num) hFa
  norm_num at hFpow
  have hFint : (∫⁻ t, F t ^ (2 : ℕ) ∂μ) < ∞ := by
    rw [← hFpow]
    exact (ENNReal.pow_lt_top_iff).2 (Or.inl hFN)
  obtain ⟨hsm, hrep⟩ :=
    measurable_energyGraphSection_of_product_L2_and_energy s I u hu hL2 hE
  have hfirst :
      (∫⁻ t in I, ENNReal.ofReal
        (‖Hs.toL2 s (energyGraphSection s u t)‖ ^ 2)) < ∞ := by
    have hpt : ∀ᵐ t ∂μ,
        ENNReal.ofReal (‖Hs.toL2 s (energyGraphSection s u t)‖ ^ 2) =
          F t ^ (2 : ℕ) := by
      filter_upwards [hrep] with t ht
      have heq : eLpNorm
          (Hs.toL2 s (energyGraphSection s u t) : Space d → ℝ) 2 volume =
          F t := eLpNorm_congr_ae ht.1
      have hfin : F t ≠ ∞ := by
        rw [← heq]
        exact Lp.eLpNorm_ne_top _
      rw [Lp.norm_def, ENNReal.ofReal_pow (by positivity :
        0 ≤ (eLpNorm (Hs.toL2 s (energyGraphSection s u t) :
          Space d → ℝ) 2 volume).toReal),
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), heq]
    rw [show (∫⁻ t in I, ENNReal.ofReal
        (‖Hs.toL2 s (energyGraphSection s u t)‖ ^ 2)) =
        ∫⁻ t, F t ^ (2 : ℕ) ∂μ from lintegral_congr_ae hpt]
    exact hFint
  have htotal :
      (∫⁻ t in I, ENNReal.ofReal (‖energyGraphSection s u t‖ ^ 2)) < ∞ := by
    rw [lintegral_concrete_energyGraphSection_norm_sq s I u hu hL2 hE]
    exact ENNReal.add_lt_top.mpr ⟨hfirst, hE⟩
  have hsma : AEStronglyMeasurable (energyGraphSection s u) μ :=
    hsm.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := (2 : ℝ≥0))
    (by norm_num) hsma
  norm_num at hpow
  have htotal' : (∫⁻ t, ‖energyGraphSection s u t‖ₑ ^ (2 : ℕ) ∂μ) < ∞ := by
    have heq (t : ℝ) :
        ‖energyGraphSection s u t‖ₑ ^ (2 : ℕ) =
          ENNReal.ofReal (‖energyGraphSection s u t‖ ^ 2) := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simpa only [μ, heq] using htotal
  have hpowfin : eLpNorm (energyGraphSection s u) 2 μ ^ (2 : ℕ) < ∞ := by
    rw [hpow]
    exact htotal'
  rw [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)]
  exact (ENNReal.pow_lt_top_iff.mp hpowfin).resolve_right (by norm_num)

/-- A product-space zero trace puts the measurable graph section in the
zero-exterior Bochner L² space on the specified time set. -/
theorem memLp_zeroExteriorEnergyGraphSection_of_product_L2_and_energy
    (s : ℝ) (I : Set ℝ) (D : Set (Space d))
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hL2 : eLpNorm u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ∞)
    (hE : (∫⁻ t in I,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ∞)
    (hzero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0) :
    MemLp (zeroExteriorEnergyGraphSection s D u) 2
      ((volume : Measure ℝ).restrict I) := by
  let μ := (volume : Measure ℝ).restrict I
  have hgraph := memLp_energyGraphSection_of_product_L2_and_energy
    s I u hu hL2 hE
  have hzeroSM := stronglyMeasurable_zeroExteriorEnergyGraphSection s D u hu
  have hzrep :=
    (measurable_zeroExteriorEnergyGraphSection_of_product_L2_and_energy
      s I D u hu hL2 hE hzero).2
  have hgrep :=
    (measurable_energyGraphSection_of_product_L2_and_energy
      s I u hu hL2 hE).2
  have heq : ∀ᵐ t ∂μ,
      (zeroExteriorEnergyGraphSection s D u t : Hs d s) =
        energyGraphSection s u t := by
    filter_upwards [hzrep, hgrep] with t hz hg
    apply Hs.toL2_injective s
    exact Lp.ext (hz.trans hg.1.symm)
  apply hgraph.congr_eNorm
    (hzeroSM.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
  filter_upwards [heq] with t ht
  rw [← ht]
  rfl

/-- The converse norm identity for any strongly measurable graph section
representing the concrete data; no finiteness of the concrete norms is assumed. -/
theorem lintegral_hs_section_norm_eq_mixed_plus_energy (s : ℝ) (I : Set ℝ)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (v : ℝ → Hs d s) (hv : StronglyMeasurable v)
    (hrep : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (Hs.toL2 s (v t) : Space d → ℝ) =ᵐ[volume] (fun x => u (t, x))) :
    (∫⁻ t in I, ENNReal.ofReal (‖v t‖ ^ 2)) =
      mixedLpNorm 2 2 I Set.univ u ^ (2 : ℕ) +
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) := by
  rw [lintegral_energyGraphSection_norm_sq s I v hv]
  congr 1
  · let μ := (volume : Measure ℝ).restrict I
    let F := fun t : ℝ => eLpNorm (fun x => u (t, x)) 2
      (volume : Measure (Space d))
    have hF : Measurable F := by
      simpa [F] using measurable_spatial_eLpNorm_two Set.univ u hu
    have hpow := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := (2 : ℝ≥0))
      (by norm_num) (hF.aestronglyMeasurable (μ := μ))
    norm_num at hpow
    have hpt : ∀ᵐ t ∂μ,
        ENNReal.ofReal (‖Hs.toL2 s (v t)‖ ^ 2) = F t ^ (2 : ℕ) := by
      filter_upwards [hrep] with t ht
      rw [Lp.norm_def, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae ht]
    calc
      _ = ∫⁻ t, F t ^ (2 : ℕ) ∂μ := lintegral_congr_ae hpt
      _ = eLpNorm F 2 μ ^ (2 : ℕ) := hpow.symm
      _ = _ := by simp [F, μ, mixedLpNorm]
  · apply lintegral_congr_ae
    filter_upwards [hrep] with t ht
    exact fractionalEnergy_congr_ae s Set.univ Set.univ ht

/-- A temporal L² graph section gives finite concrete product L² and
integrated energy, completing the converse of the graph-section adapter. -/
theorem product_L2_and_energy_of_memLp_hs_section (s : ℝ) (I : Set ℝ)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (v : ℝ → Hs d s) (hv : StronglyMeasurable v)
    (hvL2 : MemLp v 2 ((volume : Measure ℝ).restrict I))
    (hrep : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (Hs.toL2 s (v t) : Space d → ℝ) =ᵐ[volume] (fun x => u (t, x))) :
    eLpNorm u 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ∞ ∧
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ∞ := by
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
    (by norm_num) (hv.aestronglyMeasurable (μ := (volume : Measure ℝ).restrict I))
  norm_num at hpow
  have hfin : (∫⁻ t in I, ENNReal.ofReal (‖v t‖ ^ 2)) < ∞ := by
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [← hpow]
    exact ENNReal.pow_lt_top_iff.mpr (Or.inl hvL2.eLpNorm_lt_top)
  rw [lintegral_hs_section_norm_eq_mixed_plus_energy s I u hu v hv hrep] at hfin
  obtain ⟨hL2, hE⟩ := ENNReal.add_lt_top.mp hfin
  refine ⟨?_, hE⟩
  rw [← mixedLpNorm_two_two_eq_prod I Set.univ u hu]
  exact (ENNReal.pow_lt_top_iff.mp hL2).resolve_right (by norm_num)

end MathLeanDirichletHeatKernelBounds.Internal
