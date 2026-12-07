/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BoundedL2Sections

/-! The separated far-field term is an actual Bochner `L¹_t L²_x` source. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The scalar far-field source associated to a measurable spatial multiplier. -/
def separatedTailSource (K : Kernel d) (U : Set (Space d))
    (η : Space d → ℝ) (u : SpaceTime d → ℝ) (t : ℝ) (x : Space d) : ℝ :=
  η x * ∫ y in Uᶜ, u (t, y) * (K t x y).toReal

/-- Joint a.e. measurability of the actual scalar source, using only joint
measurability of the kernel and a.e. measurability of the data. -/
theorem separatedTailSource_aemeasurable (I : Set ℝ) (D U : Set (Space d))
    (K : Kernel d) (hK : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2)) (η : Space d → ℝ) (hη : Measurable η)
    (u : SpaceTime d → ℝ)
    (hu : AEMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ))) :
    AEMeasurable (fun z : SpaceTime d =>
      separatedTailSource K U η u z.1 z.2)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
  let w := hu.mk u
  have hw : Measurable w := hu.measurable_mk
  have hKreal : Measurable (fun z : SpaceTime d × Space d =>
      (K z.1.1 z.1.2 z.2).toReal) := by
    exact ENNReal.measurable_toReal.comp (hK.comp
      (measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk measurable_snd)))
  have hwmeas : Measurable (fun z : SpaceTime d × Space d =>
      w (z.1.1, z.2)) :=
    hw.comp (measurable_fst.fst.prodMk measurable_snd)
  have hF : Measurable (fun z : SpaceTime d × Space d =>
      w (z.1.1, z.2) * (K z.1.1 z.1.2 z.2).toReal) :=
    hwmeas.mul hKreal
  have hIntegral : Measurable (fun z : SpaceTime d =>
      ∫ y in Uᶜ, w (z.1, y) * (K z.1 z.2 y).toReal) := by
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Space d)).restrict Uᶜ)).measurable
  have hFw : Measurable (fun z : SpaceTime d =>
      separatedTailSource K U η w z.1 z.2) := by
    exact (hη.comp measurable_snd).mul hIntegral
  have hsl := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := Set.univ) hu.ae_eq_mk
  have hEq : (fun z : SpaceTime d =>
      separatedTailSource K U η u z.1 z.2) =ᵐ[
        (volume : Measure (SpaceTime d)).restrict (I ×ˢ D)]
      (fun z => separatedTailSource K U η w z.1 z.2) := by
    rw [spacetime_restrict_eq_prod]
    have hslPair : ∀ᵐ z ∂((volume : Measure ℝ).restrict I).prod
        ((volume : Measure (Space d)).restrict D),
        ∀ᵐ y ∂(volume : Measure (Space d)), u (z.1, y) = w (z.1, y) := by
      exact (Measure.quasiMeasurePreserving_fst
        (μ := (volume : Measure ℝ).restrict I)
        (ν := (volume : Measure (Space d)).restrict D)).ae (by
        filter_upwards [hsl] with t ht
        simpa only [Measure.restrict_univ] using ht)
    filter_upwards [hslPair] with z hz
    simp only [separatedTailSource]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hz] with y hy
    rw [hy]
  exact hFw.aemeasurable.restrict.congr hEq.symm

/-- The actual kernel source integrand is absolutely integrable at every
separated point whenever the spatial weighted tail is finite. -/
theorem separatedTailKernel_integrableAt
    (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (D U : Set (Space d)) (hD : Bornology.IsBounded D)
    (hU : MeasurableSet U) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (K : Kernel d)
    (hK : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2))
    (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hKup : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (u : SpaceTime d → ℝ) (t : ℝ)
    (hu : AEMeasurable (fun y => u (t, y))
      ((volume : Measure (Space d)).restrict Uᶜ))
    (htail : weightedTailNorm s (fun y => u (t, y)) < ∞)
    (x : Space d) (hx : x ∈ D) :
    IntegrableOn (fun y => u (t, y) * (K t x y).toReal) Uᶜ volume := by
  have hbase := separated_exterior_tail_integrable hd s hs D U hD hU δ hδ
    hsep (fun y => u (t, y)) hu htail x hx
  have hKreal : Measurable (fun y : Space d => (K t x y).toReal) := by
    exact ENNReal.measurable_toReal.comp (hK.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hmeas : AEStronglyMeasurable
      (fun y => u (t, y) * (K t x y).toReal)
      ((volume : Measure (Space d)).restrict Uᶜ) := by
    apply AEMeasurable.aestronglyMeasurable
    exact hu.mul hKreal.aemeasurable.restrict
  apply Integrable.mono (hbase.const_mul Λ) hmeas
  filter_upwards [ae_restrict_mem hU.compl] with y hy
  have hxy : x ≠ y := by
    intro h
    have hdistance := hsep x hx y hy
    simp [h] at hdistance
    linarith
  have hupper := hKup t x y hxy
  have hden : 0 < ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
  have hquot : 0 ≤ Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
    div_nonneg hΛ hden.le
  have hKfinite : K t x y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  have hreal := (ENNReal.toReal_le_toReal hKfinite ENNReal.ofReal_ne_top).2 hupper
  rw [ENNReal.toReal_ofReal hquot] at hreal
  have hK0 : 0 ≤ (K t x y).toReal := ENNReal.toReal_nonneg
  calc
    ‖u (t, y) * (K t x y).toReal‖ =
        |u (t, y)| * (K t x y).toReal := by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0]
    _ ≤ |u (t, y)| *
        (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
      mul_le_mul_of_nonneg_left hreal (abs_nonneg _)
    _ = Λ * (|u (t, y)| / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by ring
    _ ≤ ‖Λ * (|u (t, y)| / ‖x - y‖ ^ ((d : ℝ) + 2 * s))‖ := le_abs_self _

/-- A pointwise real bound for the actual signed integral, with the same
geometry-only constant as `separated_exterior_tail_integral_le`. -/
private theorem separatedTailKernel_integral_abs_le
    (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (D U : Set (Space d)) (hD : Bornology.IsBounded D)
    (hU : MeasurableSet U) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (C : ℝ)
    (hTailBound : ∀ (v : Space d → ℝ)
      (_hv : AEMeasurable v ((volume : Measure (Space d)).restrict Uᶜ))
      (_hfin : weightedTailNorm s v < ∞), ∀ x ∈ D,
      (∫ y in Uᶜ, |v y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) ≤
        C * (weightedTailNorm s v).toReal)
    (K : Kernel d)
    (hK : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2))
    (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hKup : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (u : SpaceTime d → ℝ) (t : ℝ)
    (hu : AEMeasurable (fun y => u (t, y))
      ((volume : Measure (Space d)).restrict Uᶜ))
    (htail : weightedTailNorm s (fun y => u (t, y)) < ∞)
    (x : Space d) (hx : x ∈ D) :
    |∫ y in Uᶜ, u (t, y) * (K t x y).toReal| ≤
      C * Λ * (weightedTailNorm s (fun y => u (t, y))).toReal := by
  let f : Space d → ℝ := fun y => u (t, y) * (K t x y).toReal
  let g : Space d → ℝ := fun y => |u (t, y)| / ‖x - y‖ ^ ((d : ℝ) + 2 * s)
  have hbase := separated_exterior_tail_integrable hd s hs D U hD hU δ hδ
    hsep (fun y => u (t, y)) hu htail x hx
  have hkernel := separatedTailKernel_integrableAt hd s hs D U hD hU δ hδ
    hsep K hK Λ hΛ hKup u t hu htail x hx
  have hpoint : ∀ᵐ y ∂((volume : Measure (Space d)).restrict Uᶜ),
      ‖f y‖ ≤ Λ * g y := by
    filter_upwards [ae_restrict_mem hU.compl] with y hy
    have hxy : x ≠ y := by
      intro h
      have hdistance := hsep x hx y hy
      simp [h] at hdistance
      linarith
    have hupper := hKup t x y hxy
    have hden : 0 < ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
    have hquot : 0 ≤ Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
      div_nonneg hΛ hden.le
    have hKfinite : K t x y ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
    have hreal := (ENNReal.toReal_le_toReal hKfinite ENNReal.ofReal_ne_top).2 hupper
    rw [ENNReal.toReal_ofReal hquot] at hreal
    have hK0 : 0 ≤ (K t x y).toReal := ENNReal.toReal_nonneg
    change ‖u (t, y) * (K t x y).toReal‖ ≤
      Λ * (|u (t, y)| / ‖x - y‖ ^ ((d : ℝ) + 2 * s))
    calc
      ‖u (t, y) * (K t x y).toReal‖ =
          |u (t, y)| * (K t x y).toReal := by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0]
      _ ≤ |u (t, y)| *
          (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
        mul_le_mul_of_nonneg_left hreal (abs_nonneg _)
      _ = Λ * (|u (t, y)| / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by ring
  have hnormIntegral := norm_integral_le_integral_norm (μ := volume.restrict Uᶜ) f
  have hmonotone := integral_mono_ae hkernel.norm (hbase.const_mul Λ) hpoint
  have htailIntegral := hTailBound (fun y => u (t, y)) hu htail x hx
  calc
    |∫ y in Uᶜ, f y| = ‖∫ y in Uᶜ, f y‖ := by rw [Real.norm_eq_abs]
    _ ≤ ∫ y in Uᶜ, ‖f y‖ := hnormIntegral
    _ ≤ Λ * (∫ y in Uᶜ, g y) := by
      simpa only [integral_const_mul] using hmonotone
    _ ≤ Λ * (C * (weightedTailNorm s (fun y => u (t, y))).toReal) :=
      mul_le_mul_of_nonneg_left htailIntegral hΛ
    _ = C * Λ * (weightedTailNorm s (fun y => u (t, y))).toReal := by ring

/-- The separated far-field source is represented by an actual Bochner
integrable `L²(D)` path. The constant is fixed from geometry before the time
interval, data, cutoff, kernel, and upper coefficient are quantified. -/
theorem separatedTailSource_bochnerL1
    (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (D U : Set (Space d)) (hD : Bornology.IsBounded D)
    (hDmeas : MeasurableSet D) (hU : MeasurableSet U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (I : Set ℝ) (u : SpaceTime d → ℝ) (η : Space d → ℝ)
        (K : Kernel d) (Λ : ℝ),
        Measurable η →
        (∀ x ∈ D, ‖η x‖ ≤ 1) →
        Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2) →
        0 ≤ Λ →
        (∀ t x y, x ≠ y →
          K t x y ≤ ENNReal.ofReal
            (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) →
        AEStronglyMeasurable u
          ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) →
        (∫⁻ t in I, weightedTailNorm s (fun y => u (t, y))) < ∞ →
        ∃ k : ℝ → Lp ℝ 2 ((volume : Measure (Space d)).restrict D),
          Integrable k ((volume : Measure ℝ).restrict I) ∧
          (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
            (k t : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict D]
              fun x => separatedTailSource K U η u t x) ∧
          (∀ᵐ t ∂(volume : Measure ℝ).restrict I, ∀ x ∈ D,
            IntegrableOn (fun y => u (t, y) * (K t x y).toReal) Uᶜ volume) ∧
          (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
            ‖k t‖ ≤ C * Λ * Real.sqrt ((volume : Measure (Space d)) D).toReal *
              (weightedTailNorm s (fun y => u (t, y))).toReal) ∧
          (∫ t, ‖k t‖ ∂(volume : Measure ℝ).restrict I) ≤
            C * Λ * Real.sqrt ((volume : Measure (Space d)) D).toReal *
              (∫ t, (weightedTailNorm s (fun y => u (t, y))).toReal
                ∂(volume : Measure ℝ).restrict I) := by
  obtain ⟨C, hC, hTailBound⟩ := separated_exterior_tail_integral_le
    hd s hs D U hD hU δ hδ hsep
  refine ⟨C, hC, ?_⟩
  intro I u η K Λ hη hηbound hK hΛ hKup hu hTail
  let μI := (volume : Measure ℝ).restrict I
  let μD := (volume : Measure (Space d)).restrict D
  let huAE := hu.aemeasurable
  let w := huAE.mk u
  have hw : Measurable w := huAE.measurable_mk
  have hsl := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := Set.univ) huAE.ae_eq_mk
  have htailMeas : AEMeasurable
      (fun t => weightedTailNorm s (fun y => u (t, y))) μI := by
    apply (measurable_weightedTailNorm_time s hw).aemeasurable.restrict.congr
    filter_upwards [hsl] with t ht
    have ht' : (fun y => u (t, y)) =ᵐ[(volume : Measure (Space d))]
        (fun y => w (t, y)) := by
      change ∀ᵐ y ∂(volume : Measure (Space d)), u (t, y) = w (t, y)
      simpa only [Measure.restrict_univ] using ht
    exact (weightedTailNorm_congr_ae s ht').symm
  have htailAE : ∀ᵐ t ∂μI,
      weightedTailNorm s (fun y => u (t, y)) < ∞ :=
    ae_lt_top' htailMeas hTail.ne
  have htailRealInt : Integrable
      (fun t => (weightedTailNorm s (fun y => u (t, y))).toReal) μI :=
    integrable_toReal_of_lintegral_ne_top htailMeas hTail.ne
  have hsectionMeas : ∀ᵐ t ∂μI,
      AEMeasurable (fun y => u (t, y))
        ((volume : Measure (Space d)).restrict Uᶜ) := by
    filter_upwards [hsl] with t ht
    have hwSlice : Measurable (fun y : Space d => w (t, y)) :=
      hw.comp (measurable_const.prodMk measurable_id)
    have hslice : (fun y : Space d => w (t, y)) =ᵐ[volume]
        (fun y => u (t, y)) := by
      change ∀ᵐ y ∂(volume : Measure (Space d)), w (t, y) = u (t, y)
      simpa only [Measure.restrict_univ] using ht.mono (fun y hy => hy.symm)
    exact hwSlice.aemeasurable.restrict.congr (ae_restrict_of_ae hslice)
  have hsourceIntegrable : ∀ᵐ t ∂μI, ∀ x ∈ D,
      IntegrableOn (fun y => u (t, y) * (K t x y).toReal) Uᶜ volume := by
    filter_upwards [hsectionMeas, htailAE] with t hut hfin
    intro x hx
    exact separatedTailKernel_integrableAt hd s hs D U hD hU δ hδ hsep
      K hK Λ hΛ hKup u t hut hfin x hx
  let B : ℝ → ℝ := fun t => C * Λ *
    (weightedTailNorm s (fun y => u (t, y))).toReal
  have hBnonneg (t : ℝ) : 0 ≤ B t :=
    mul_nonneg (mul_nonneg hC.le hΛ) ENNReal.toReal_nonneg
  have hBint : Integrable B μI := by
    change Integrable (fun t => (C * Λ) *
      (weightedTailNorm s (fun y => u (t, y))).toReal) μI
    exact htailRealInt.const_mul (C * Λ)
  have hsourceBound : ∀ᵐ t ∂μI, ∀ x ∈ D,
      ‖separatedTailSource K U η u t x‖ ≤ ‖B t‖ := by
    filter_upwards [hsectionMeas, htailAE] with t hut hfin
    intro x hx
    have hkernelBound := separatedTailKernel_integral_abs_le
      hd s hs D U hD hU δ hδ hsep C hTailBound K hK Λ hΛ hKup u t
      hut hfin x hx
    have heta : ‖η x‖ ≤ 1 := hηbound x hx
    simp only [separatedTailSource, norm_mul]
    calc
      ‖η x‖ * ‖∫ y in Uᶜ, u (t, y) * (K t x y).toReal‖ ≤
          1 * (C * Λ * (weightedTailNorm s (fun y => u (t, y))).toReal) :=
        mul_le_mul heta (by simpa only [Real.norm_eq_abs] using hkernelBound)
          (norm_nonneg _) (by norm_num)
      _ = ‖B t‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hBnonneg t)]
        ring
  have hsourceMeas : AEStronglyMeasurable
      (fun z : SpaceTime d => separatedTailSource K U η u z.1 z.2)
      (μI.prod μD) := by
    have h : AEStronglyMeasurable
        (fun z : SpaceTime d => separatedTailSource K U η u z.1 z.2)
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) :=
      (separatedTailSource_aemeasurable I D U K hK η hη u huAE).aestronglyMeasurable
    rw [spacetime_restrict_eq_prod] at h
    change AEStronglyMeasurable
      (fun z : SpaceTime d => separatedTailSource K U η u z.1 z.2)
        (((volume : Measure ℝ).restrict I).prod
          ((volume : Measure (Space d)).restrict D))
    exact h
  have hDfinite : (volume : Measure (Space d)) D < ∞ := hD.measure_lt_top
  have hsourceBoundAE : ∀ᵐ t ∂μI, ∀ᵐ x ∂μD,
      ‖separatedTailSource K U η u t x‖ ≤ ‖B t‖ := by
    filter_upwards [hsourceBound] with t ht
    filter_upwards [ae_restrict_mem hDmeas] with x hx
    exact ht x hx
  obtain ⟨k, hk, hsection, hnorm, hintegral⟩ :=
    boundedL2Sections hDfinite
      (fun z : SpaceTime d => separatedTailSource K U η u z.1 z.2)
      B hsourceMeas hBint hsourceBoundAE
  have hnormTarget : ∀ᵐ t ∂μI,
      ‖k t‖ ≤ C * Λ * Real.sqrt ((volume : Measure (Space d)) D).toReal *
        (weightedTailNorm s (fun y => u (t, y))).toReal := by
    filter_upwards [hnorm] with t ht
    calc
      ‖k t‖ ≤ Real.sqrt ((volume : Measure (Space d)) D).toReal * ‖B t‖ := ht
      _ = C * Λ * Real.sqrt ((volume : Measure (Space d)) D).toReal *
          (weightedTailNorm s (fun y => u (t, y))).toReal := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hBnonneg t)]
        dsimp [B]
        ring
  have hintegralTarget :
      (∫ t, ‖k t‖ ∂μI) ≤
        C * Λ * Real.sqrt ((volume : Measure (Space d)) D).toReal *
          (∫ t, (weightedTailNorm s (fun y => u (t, y))).toReal ∂μI) := by
    calc
      (∫ t, ‖k t‖ ∂μI) ≤
          Real.sqrt ((volume : Measure (Space d)) D).toReal *
            (∫ t, ‖B t‖ ∂μI) := hintegral
      _ = C * Λ * Real.sqrt ((volume : Measure (Space d)) D).toReal *
          (∫ t, (weightedTailNorm s (fun y => u (t, y))).toReal ∂μI) := by
        have hnormIntegral :
            (∫ t, ‖B t‖ ∂μI) =
              C * Λ *
                (∫ t, (weightedTailNorm s (fun y => u (t, y))).toReal ∂μI) := by
          calc
            (∫ t, ‖B t‖ ∂μI) =
                ∫ t, C * Λ *
                  (weightedTailNorm s (fun y => u (t, y))).toReal ∂μI := by
              apply integral_congr_ae
              filter_upwards with t
              rw [Real.norm_eq_abs, abs_of_nonneg (hBnonneg t)]
            _ = C * Λ *
                (∫ t, (weightedTailNorm s (fun y => u (t, y))).toReal ∂μI) := by
              rw [integral_const_mul]
        rw [hnormIntegral]
        ring
  refine ⟨k, hk, hsection, hsourceIntegrable, hnormTarget, hintegralTarget⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
