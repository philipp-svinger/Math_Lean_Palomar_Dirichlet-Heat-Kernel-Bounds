/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Strict mixed sources act on the parabolic energy class. The estimates in
this file do not assert an L²-time dual derivative for a mixed source. Bounded
sources have a separate L²(V*) adapter, obtained through the spatial L² pivot. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem energy_version {d : ℕ} {s : ℝ} {I : Set ℝ}
    (w : SpaceTime d → ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ))) :
    ∃ W : SpaceTime d → ℝ, Measurable W ∧
      w =ᵐ[volume.restrict (I ×ˢ univ)] W ∧
      mixedLpNorm ∞ 2 I univ w = mixedLpNorm ∞ 2 I univ W ∧
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) =
        ∫⁻ t in I, fractionalEnergy s univ univ (fun x => W (t, x)) := by
  refine ⟨hw.mk w, hw.measurable_mk, hw.ae_eq_mk,
    mixedLpNorm_congr_ae ∞ 2 I univ hw.ae_eq_mk, ?_⟩
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => hw.mk w (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hw.ae_eq_mk
  apply lintegral_congr_ae
  filter_upwards [hslices] with t ht
  exact fractionalEnergy_congr_ae s univ univ ht

/-- The full strict-range estimate holds for actual a.e. strongly measurable
energy representatives, without a public-test or time-derivative assumption.
Both infinite source exponents are allowed and the source norm is retained. -/
theorem mixedForcing_representative_scaled_bound {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), D ⊆ Metric.ball x₀ R →
      ∀ f w : SpaceTime d → ℝ,
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) →
      AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
      mixedLpNorm q r I D f < ∞ → mixedLpNorm ∞ 2 I univ w < ∞ →
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ →
      Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D)) ∧
      |∫ z in I ×ˢ D, f z * w z| ≤
        ε * ((mixedLpNorm ∞ 2 I univ w).toReal ^ 2 +
          (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))).toReal) +
        C * R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) * (mixedLpNorm q r I D f).toReal ^ 2 := by
  obtain ⟨C, hC, hb⟩ := parabolic_forcing_pairing s hs hd q q' r r' hforcing ε hε
  refine ⟨C, hC, ?_⟩
  intro R hR t₀ x₀ D hDB f w I hf hw hfN hA hE
  obtain ⟨W, hW, he, hN, heE⟩ := energy_version (s := s) w hw
  have hfN' := mixedLpNorm_congr_ae q r I D hf.ae_eq_mk
  obtain ⟨hi, hbound⟩ := hb R hR t₀ x₀ D hDB (hf.mk f) W hf.measurable_mk hW
    (hfN' ▸ hfN) (hN ▸ hA) (heE ▸ hE)
  have heD := he.filter_mono (ae_mono
    (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl))
  have hp : (fun z => f z * w z) =ᵐ[volume.restrict (I ×ˢ D)]
      (fun z => hf.mk f z * W z) := by
    filter_upwards [hf.ae_eq_mk, heD] with z hz hwz
    rw [hz, hwz]
  refine ⟨hi.congr hp.symm, ?_⟩
  rw [integral_congr_ae hp, hN, heE, hfN']
  exact hbound

/-- Linear energy-functional estimate, as opposed to an L²-time V* norm
estimate. It applies to every represented L²(V) path with finite L∞(L²)
norm; no derivative, weak equation, or assumed forcing conclusion is used. -/
theorem mixedForcing_energyPairing {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), D ⊆ Metric.ball x₀ R →
      ∀ (f w : SpaceTime d → ℝ) (v : ℝ → HsZero d s D),
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) →
      AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
      mixedLpNorm q r I D f < ∞ → mixedLpNorm ∞ 2 I univ w < ∞ →
      MemLp v 2 (volume.restrict I) →
      (∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => w (t, x))) →
      Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D)) ∧
      ‖∫ z in I ×ˢ D, f z * w z‖ₑ ≤
        (mixedLpNorm q r I D f * ENNReal.ofReal
          (C * R ^ ((d : ℝ) / 2 + 2 * s -
            (d : ℝ) * invExponent r - 2 * s * invExponent q))) *
          (mixedLpNorm ∞ 2 I univ w +
            ENNReal.ofReal (∫ t in I, ‖v t‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := parabolic_forcing_cylinder_bound s hs hd q q' r r' hforcing
  refine ⟨C, hC, ?_⟩
  intro R hR t₀ x₀ D hDB f w v I hf hw hfN hA hv hrep
  have hEn := energyPath_integratedEnergy_le v hv w hrep
  have hE := lt_of_le_of_lt hEn ENNReal.ofReal_lt_top
  obtain ⟨W, hW, he, hN, heE⟩ := energy_version (s := s) w hw
  have hfN' := mixedLpNorm_congr_ae q r I D hf.ae_eq_mk
  obtain ⟨hdual, hbound⟩ := hb R hR t₀ x₀ D hDB W hW (hN ▸ hA) (heE ▸ hE)
  have hi := integrableOn_mul_of_mixedLpNorm q q' r r' I D (hf.mk f) W
    hf.measurable_mk hW (hfN' ▸ hfN) hdual
  have heD := he.filter_mono (ae_mono
    (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl))
  have hp : (fun z => f z * w z) =ᵐ[volume.restrict (I ×ˢ D)]
      (fun z => hf.mk f z * W z) := by
    filter_upwards [hf.ae_eq_mk, heD] with z hz hwz
    rw [hz, hwz]
  refine ⟨hi.congr hp.symm, ?_⟩
  have hpair := ((eNorm_integral_le_lintegral_eNorm _).trans
    (mixedLpNorm_holder q q' r r' I D (hf.mk f) W hf.measurable_mk hW
      (hfN' ▸ hfN) hdual)).trans (mul_le_mul' le_rfl hbound)
  rw [← hfN', ← hN, ← heE, ← integral_congr_ae hp, ← mul_assoc] at hpair
  exact hpair.trans (mul_le_mul' le_rfl (add_le_add le_rfl
    (ENNReal.rpow_le_rpow hEn (show (0 : ℝ) ≤ 1 / 2 by norm_num))))

set_option maxHeartbeats 800000 in
-- Elaboration must resolve the mixed-norm and spatial energy instance chains.
set_option maxSynthPendingDepth 5 in
/-- A genuine strict mixed source defines a continuous linear functional on
the full compatible L∞(L²) ∩ L²(HsZero) energy space. Its value is the absolute
source integral for every measurable representative. The original mixed norm
and both infinite exponents are retained; no L²-time dual bound is asserted. -/
theorem mixedForcing_energyFunctional {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), D ⊆ Metric.ball x₀ R → ∀ f : SpaceTime d → ℝ,
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) →
      mixedLpNorm q r I D f < ∞ →
      ∃ F : ParabolicEnergy d s D I →L[ℝ] ℝ,
        ‖F‖ ≤ C * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q) *
            (mixedLpNorm q r I D f).toReal ∧
        ∀ (u : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
          ParabolicEnergy.Represents u w →
          Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D)) ∧
          F u = ∫ z in I ×ˢ D, f z * w z := by
  obtain ⟨C, hC, hb⟩ := mixedForcing_energyPairing hs hd q q' r r' hforcing
  refine ⟨2 * C, by positivity, ?_⟩
  intro R hR t₀ x₀ D hDB f I hf hfN
  let Q := parabolicEnergyInclusion d s D
  let A := C * R ^ ((d : ℝ) / 2 + 2 * s -
    (d : ℝ) * invExponent r - 2 * s * invExponent q)
  have hA : 0 ≤ A := mul_nonneg hC.le (Real.rpow_pos_of_pos hR _).le
  obtain ⟨F, hF, hval⟩ := EnergyIntersection.sourceFunctional_of_energyPairing
    (d := d) (V := HsZero d s D) (I := I) Q D f
    (mixedLpNorm q r I D f * ENNReal.ofReal A)
    (ENNReal.mul_ne_top hfN.ne ENNReal.ofReal_ne_top) (by
      intro w v hw hN hv hrep
      exact hb R hR t₀ x₀ D hDB f w v hf hw hfN hN hv hrep)
  refine ⟨F, hF.trans_eq ?_, hval⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA]
  dsimp [A]
  ring

/-- ε absorption for actual energy paths. The full integrated fractional
energy is bounded by the L²(V) norm before any `toReal` conversion. -/
theorem mixedForcing_scaled_bound {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), D ⊆ Metric.ball x₀ R →
      ∀ (f w : SpaceTime d → ℝ) (v : ℝ → HsZero d s D),
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) →
      AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
      mixedLpNorm q r I D f < ∞ → mixedLpNorm ∞ 2 I univ w < ∞ →
      MemLp v 2 (volume.restrict I) →
      (∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => w (t, x))) →
      Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D)) ∧
      |∫ z in I ×ˢ D, f z * w z| ≤
        ε * ((mixedLpNorm ∞ 2 I univ w).toReal ^ 2 + ∫ t in I, ‖v t‖ ^ 2) +
        C * R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) * (mixedLpNorm q r I D f).toReal ^ 2 := by
  obtain ⟨C, hC, hb⟩ := mixedForcing_representative_scaled_bound
    hs hd q q' r r' hforcing ε hε
  refine ⟨C, hC, ?_⟩
  intro R hR t₀ x₀ D hDB f w v I hf hw hfN hA hv hrep
  have hEn := energyPath_integratedEnergy_le v hv w hrep
  obtain ⟨hi, hbound⟩ := hb R hR t₀ x₀ D hDB f w hf hw hfN hA
    (lt_of_le_of_lt hEn ENNReal.ofReal_lt_top)
  refine ⟨hi, hbound.trans ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEn
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] at hreal
  gcongr

set_option maxHeartbeats 800000 in
-- Elaboration must resolve the mixed-norm and spatial energy instance chains.
set_option maxSynthPendingDepth 5 in
/-- The spatial Sobolev embedding on a finite-measure domain, bundled without
any boundary regularity or interior smooth-density assumption. -/
private theorem spatialEnergyEmbedding {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (D : Set (Space d)) (hD : volume D < ∞)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≤ ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))) :
    ∃ J : HsZero d s D →L[ℝ] Lp ℝ p (volume.restrict D),
      ∀ v, (J v : Space d → ℝ) =ᵐ[volume.restrict D]
        (Hs.toL2 s (v : Hs d s) : Space d → ℝ) := by
  let P := ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))
  let μ := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hD.ne
  have hPfin : P ≠ ∞ := ENNReal.ofReal_ne_top
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  have hpfin : p ≠ ∞ := ne_top_of_le_ne_top hPfin hp
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpfin
  have horder : p.toReal ≤ P.toReal := ENNReal.toReal_mono hPfin hp
  have ha : 0 ≤ 1 / p.toReal - 1 / P.toReal :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hpr horder)
  let M := μ univ ^ (1 / p.toReal - 1 / P.toReal)
  have hM : M ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg ha (measure_lt_top μ univ).ne).ne
  obtain ⟨C, hC, hSob⟩ := fractionalSobolev_real s hs hd
  let w (v : HsZero d s D) := (Hs.toL2 s (v : Hs d s) : Space d → ℝ)
  have hmem (v : HsZero d s D) : MemLp (w v) p μ :=
    ((hSob (w v) (Hs.memHs_rep s (v : Hs d s))).1.mono_measure
      Measure.restrict_le_self).mono_exponent hp
  let L : HsZero d s D →ₗ[ℝ] Lp ℝ p μ :=
    { toFun := fun v => (hmem v).toLp (w v)
      map_add' := by
        intro v u
        apply Lp.ext
        filter_upwards [(hmem (v + u)).coeFn_toLp,
          Lp.coeFn_add ((hmem v).toLp (w v)) ((hmem u).toLp (w u)),
          (hmem v).coeFn_toLp, (hmem u).coeFn_toLp,
          (Lp.coeFn_add (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (u : Hs d s))).filter_mono
            (ae_mono Measure.restrict_le_self)] with x hsum hadd hv hu hrep
        rw [hsum, hadd, Pi.add_apply, hv, hu]
        exact hrep
      map_smul' := by
        intro c v
        apply Lp.ext
        filter_upwards [(hmem (c • v)).coeFn_toLp,
          Lp.coeFn_smul c ((hmem v).toLp (w v)), (hmem v).coeFn_toLp,
          (Lp.coeFn_smul c (Hs.toL2 s (v : Hs d s))).filter_mono
            (ae_mono Measure.restrict_le_self)] with x hsm hcoe hv hrep
        simp only [RingHom.id_apply]
        rw [hsm, hcoe, Pi.smul_apply, hv]
        exact hrep }
  have hbound (v : HsZero d s D) : ‖L v‖ ≤ (Real.sqrt C * M.toReal) * ‖v‖ := by
    have hS := (hSob (w v) (Hs.memHs_rep s (v : Hs d s))).2
    have hE : (fractionalEnergy s univ univ (w v)).toReal ≤ ‖v‖ ^ 2 := by
      change _ ≤ ‖(v : Hs d s)‖ ^ 2
      rw [Hs.norm_sq_eq_energy]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hnorm : (eLpNorm (w v) P volume).toReal ≤ Real.sqrt C * ‖v‖ := by
      have hsq := Real.sq_sqrt hC.le
      have hpos := Real.sqrt_nonneg C
      have he := mul_le_mul_of_nonneg_left hE hC.le
      apply (sq_le_sq₀ ENNReal.toReal_nonneg (mul_nonneg hpos (norm_nonneg v))).mp
      rw [mul_pow, hsq]
      exact hS.trans he
    have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hmem v).aestronglyMeasurable
    have hcmp' : eLpNorm (w v) p μ ≤ eLpNorm (w v) P volume * M :=
      hcmp.trans (mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) le_rfl)
    have hb := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (hSob (w v) (Hs.memHs_rep s (v : Hs d s))).1.eLpNorm_ne_top hM) hcmp'
    rw [ENNReal.toReal_mul] at hb
    change ‖(hmem v).toLp (w v)‖ ≤ _
    rw [Lp.norm_toLp]
    calc
      _ ≤ (eLpNorm (w v) P volume).toReal * M.toReal := hb
      _ ≤ (Real.sqrt C * ‖v‖) * M.toReal := mul_le_mul_of_nonneg_right hnorm ENNReal.toReal_nonneg
      _ = _ := by ring
  exact ⟨L.mkContinuous (Real.sqrt C * M.toReal) hbound, fun v => (hmem v).coeFn_toLp⟩

set_option maxHeartbeats 800000 in
-- Elaboration must resolve the mixed-norm and spatial energy instance chains.
set_option maxSynthPendingDepth 5 in
/-- Spatial Lʳ sources define continuous duals whenever the conjugate exponent
is at most the critical Sobolev exponent. This includes all spatial exponents
in the strict parabolic range, including r = ∞. The construction is a bounded
linear map in the source; it makes no assertion of L² integrability in time. -/
theorem mixedForcing_spatialDual {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (D : Set (Space d)) (hD : volume D < ∞)
    (r r' : ℝ≥0∞) [ENNReal.HolderConjugate r r']
    (hr : r' ≤ ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))) :
    letI : Fact (1 ≤ r) := ⟨ENNReal.HolderConjugate.one_le r r'⟩
    ∃ B : Lp ℝ r (volume.restrict D) →L[ℝ] (HsZero d s D →L[ℝ] ℝ),
      ∀ f : Space d → ℝ, ∀ hf : MemLp f r (volume.restrict D), ∀ v : HsZero d s D,
        Integrable (fun x => f x * Hs.toL2 s (v : Hs d s) x) (volume.restrict D) ∧
        B (hf.toLp f) v = ∫ x in D, f x * Hs.toL2 s (v : Hs d s) x := by
  let : Fact (1 ≤ r) := ⟨ENNReal.HolderConjugate.one_le r r'⟩
  let : Fact (1 ≤ r') := ⟨ENNReal.HolderConjugate.one_le r' r⟩
  obtain ⟨J, hJ⟩ := spatialEnergyEmbedding hs hd D hD r' hr
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict D) r r'
  let B := (ContinuousLinearMap.compL ℝ (HsZero d s D)
    (Lp ℝ r' (volume.restrict D)) ℝ).flip J |>.comp P
  refine ⟨B, ?_⟩
  intro f hf v
  have hv : MemLp (fun x => Hs.toL2 s (v : Hs d s) x) r' (volume.restrict D) :=
    (Lp.memLp (J v)).ae_eq (hJ v)
  refine ⟨hf.integrable_mul hv, ?_⟩
  change P (hf.toLp f) (J v) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hJ v] with x hx hvx
  simp only [ContinuousLinearMap.mul_apply', hx, hvx]

/-- A bounded source on a finite cylinder gives spatial continuous duals and
an L²-time dual path with explicit measure factors. This stronger conclusion
uses boundedness of the source, not merely the strict mixed forcing gap. The
single spatial pairing null set is valid for every energy vector. -/
theorem boundedSource_dual_memLp
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {a b : ℝ} {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (B : ℝ) (hB : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ D), ‖f z‖ ≤ B) :
    ∃ F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)),
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        ‖F t‖ₑ ≤ ENNReal.ofReal ‖T.inclusion‖ *
          (volume D ^ (1 / 2 : ℝ) * ENNReal.ofReal B) ∧
        ∀ v : V, F t v = ∫ x in D, f (t, x) * (T.inclusion v) x) ∧
      eLpNorm F 2 (volume.restrict (Ioo a b)) ≤
        (ENNReal.ofReal ‖T.inclusion‖ *
          (volume D ^ (1 / 2 : ℝ) * ENNReal.ofReal B)) *
          volume (Ioo a b) ^ (1 / 2 : ℝ) := by
  let : IsFiniteMeasure (volume.restrict (Ioo a b ×ˢ D)) :=
    isFiniteMeasure_restrict.mpr
      (((isCompact_Icc.isBounded.subset Ioo_subset_Icc_self).prod hbD).measure_lt_top.ne)
  have hf2 : MemLp f 2 (volume.restrict (Ioo a b ×ˢ D)) := MemLp.of_bound hf B hB
  obtain ⟨k, hk⟩ := spacetimeL2_domainSections hD hf2
  let F := T.pivotCLM.compLp k
  have hBs : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∀ᵐ x ∂volume.restrict D, ‖f (t, x)‖ ≤ B := by
    rw [spacetime_restrict_eq_prod] at hB
    exact Measure.ae_ae_of_ae_prod hB
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖F t‖ₑ ≤ ENNReal.ofReal ‖T.inclusion‖ *
          (volume D ^ (1 / 2 : ℝ) * ENNReal.ofReal B) ∧
        ∀ v : V, F t v = ∫ x in D, f (t, x) * (T.inclusion v) x := by
    filter_upwards [T.pivotCLM.coeFn_compLp k, hk, hBs] with t ht hk hBs
    have hkB : ∀ᵐ x ∂volume.restrict D, ‖(k t) x‖ ≤ B := by
      filter_upwards [hk, hBs] with x hx hBx
      simpa only [hx] using hBx
    have hkn : ‖k t‖ₑ ≤ volume D ^ (1 / 2 : ℝ) * ENNReal.ofReal B := by
      apply (Lp.eNorm_def (k t)).trans_le
      simpa using eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable (k t)) hkB
    have hn : ‖F t‖ₑ ≤ ENNReal.ofReal ‖T.inclusion‖ * ‖k t‖ₑ := by
      have hnReal : ‖F t‖ ≤ ‖T.inclusion‖ * ‖k t‖ := by
        calc
          _ = ‖T.pivotCLM (k t)‖ :=
            congrArg (fun L : V →L[ℝ] ℝ => ‖L‖) ht
          _ ≤ _ := T.norm_pivotCLM_apply_le (k t)
      calc
        _ = ENNReal.ofReal ‖F t‖ := (ofReal_norm (F t)).symm
        _ ≤ ENNReal.ofReal (‖T.inclusion‖ * ‖k t‖) := ENNReal.ofReal_le_ofReal hnReal
        _ = ENNReal.ofReal ‖T.inclusion‖ * ENNReal.ofReal ‖k t‖ :=
          ENNReal.ofReal_mul (norm_nonneg T.inclusion)
        _ = _ := congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal ‖T.inclusion‖ * z)
          (ofReal_norm (k t))
    refine ⟨hn.trans (mul_le_mul' le_rfl hkn), ?_⟩
    intro v
    calc
      _ = T.pivotCLM (k t) v := congrArg (fun L : V →L[ℝ] ℝ => L v) ht
      _ = inner ℝ (k t) (T.inclusion v) := rfl
      _ = ∫ x in D, inner ℝ ((k t) x) ((T.inclusion v) x) := L2.inner_def _ _
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hk] with x hx
        simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  refine ⟨F, hpoint, ?_⟩
  simpa [ENNReal.toReal_ofNat] using eLpNorm_le_of_ae_eNorm_bound (p := 2)
    (Lp.aestronglyMeasurable F)
    (hpoint.mono fun _ ht => ht.1)

private theorem sourceApprox_measurable {d : ℕ} (f : SpaceTime d → ℝ)
    (hf : Measurable f) (n : ℕ) : Measurable (boundedSourceApprox f n) :=
  hf.ite (isClosed_Iic.measurableSet.preimage hf.norm) measurable_const

private theorem sourceApprox_norm_le {d : ℕ} (f : SpaceTime d → ℝ)
    (n : ℕ) (z : SpaceTime d) : ‖boundedSourceApprox f n z‖ ≤ ‖f z‖ := by
  by_cases h : ‖f z‖ ≤ (n : ℝ)
  · simp only [boundedSourceApprox, ite_eq_left h, le_refl]
  · simp only [boundedSourceApprox, ite_eq_right h, norm_zero, norm_nonneg]

private theorem sourceApprox_error_norm_le {d : ℕ} (f : SpaceTime d → ℝ)
    (n : ℕ) (z : SpaceTime d) : ‖boundedSourceApprox f n z - f z‖ ≤ ‖f z‖ := by
  by_cases h : ‖f z‖ ≤ (n : ℝ)
  · simp only [boundedSourceApprox, ite_eq_left h, sub_self, norm_zero, norm_nonneg]
  · simp only [boundedSourceApprox, ite_eq_right h, zero_sub, norm_neg, le_refl]

private theorem sourceApprox_eventually_eq {d : ℕ} (f : SpaceTime d → ℝ)
    (z : SpaceTime d) : ∀ᶠ n : ℕ in Filter.atTop, boundedSourceApprox f n z = f z := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖f z‖
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  exact ite_eq_left (hN.trans (by exact_mod_cast hn))

/-- Truncations retain the original mixed norm, even at either infinity endpoint.
The truncation error is dominated by the same original norm. -/
theorem mixedSource_boundedApprox_uniform {d : ℕ} (q r : ℝ≥0∞)
    (I : Set ℝ) (D : Set (Space d)) (f : SpaceTime d → ℝ) (hf : Measurable f)
    (n : ℕ) :
    mixedLpNorm q r I D (boundedSourceApprox f n) ≤ mixedLpNorm q r I D f ∧
    mixedLpNorm q r I D (fun z => boundedSourceApprox f n z - f z) ≤
      mixedLpNorm q r I D f := by
  have hmono (g : SpaceTime d → ℝ) (hg : Measurable g)
      (hb : ∀ z, ‖g z‖ ≤ ‖f z‖) : mixedLpNorm q r I D g ≤ mixedLpNorm q r I D f := by
    apply eLpNorm_mono_eNorm_ae (measurable_spatial_eLpNorm r D g hg).aestronglyMeasurable
    filter_upwards [] with t
    simp only [eNorm_eq_self]
    exact eLpNorm_mono_ae (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => hb (t, x)))
  exact ⟨hmono _ (sourceApprox_measurable f hf n) (sourceApprox_norm_le f n),
    hmono _ ((sourceApprox_measurable f hf n).sub hf) (sourceApprox_error_norm_le f n)⟩

private theorem enorm_dominated_eLpNorm_zero {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [ContinuousENorm E] {μ : Measure α}
    (p : ℝ≥0∞) (hp0 : p ≠ 0) (hp : p ≠ ∞) (F : ℕ → α → E) (g : α → ℝ≥0∞)
    (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ₑ ≤ g x)
    (hg : eLpNorm g p μ < ∞)
    (ht : ∀ᵐ x ∂μ, Filter.Tendsto (fun n => ‖F n x‖ₑ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => eLpNorm (F n) p μ) Filter.atTop (nhds 0) := by
  have hpos := ENNReal.toReal_pos hp0 hp
  have hlim : Filter.Tendsto (fun n => ∫⁻ x, ‖F n x‖ₑ ^ p.toReal ∂μ)
      Filter.atTop (nhds 0) := by
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence' (f := fun _ => 0) (fun x => g x ^ p.toReal)
        (fun n => (hF n).eNorm.pow_const _)
        (fun n => (hb n).mono (fun x hx => ENNReal.rpow_le_rpow hx hpos.le))
        (by simpa only [eNorm_eq_self] using
          (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp hg).ne)
        (ht.mono (fun x hx => by
          simpa only [ENNReal.zero_rpow_of_pos hpos] using hx.ennrpow_const p.toReal))
  simpa only [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hF _),
    ENNReal.zero_rpow_of_pos (div_pos zero_lt_one hpos)] using
      hlim.ennrpow_const (1 / p.toReal)

/-- For finite exponents, truncations converge in the actual mixed norm.
This includes admissible time exponents below two and needs no spacetime L²
assumption on the original source. -/
theorem mixedSource_finite_approximation {d : ℕ} (q r : ℝ≥0∞)
    (hq0 : q ≠ 0) (hq : q ≠ ∞) (hr0 : r ≠ 0) (hr : r ≠ ∞)
    (I : Set ℝ) (D : Set (Space d)) (f : SpaceTime d → ℝ) (hf : Measurable f)
    (hN : mixedLpNorm q r I D f < ∞) :
    Filter.Tendsto (fun n => mixedLpNorm q r I D
      (fun z => boundedSourceApprox f n z - f z)) Filter.atTop (nhds 0) := by
  let G := fun t => eLpNorm (fun x => f (t, x)) r (volume.restrict D)
  let F := fun n t => eLpNorm (fun x => boundedSourceApprox f n (t, x) - f (t, x))
    r (volume.restrict D)
  have hG : Measurable G := measurable_spatial_eLpNorm r D f hf
  have hF (n : ℕ) : Measurable (F n) :=
    measurable_spatial_eLpNorm r D _ ((sourceApprox_measurable f hf n).sub hf)
  have hGfinite : ∀ᵐ t ∂volume.restrict I, G t < ∞ := by
    have hpow := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hq0 hq hN
    have h := ae_lt_top (hG.pow_const q.toReal) (by
      simpa only [eNorm_eq_self] using hpow.ne)
    exact h.mono (fun t ht => (ENNReal.rpow_lt_top_iff_of_pos
      (ENNReal.toReal_pos hq0 hq)).mp ht)
  refine enorm_dominated_eLpNorm_zero q hq0 hq F G
    (fun n => (hF n).aestronglyMeasurable) ?_ hN ?_
  · intro n
    filter_upwards [] with t
    simp only [eNorm_eq_self]
    exact eLpNorm_mono_ae
      (((sourceApprox_measurable f hf n).sub hf).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => sourceApprox_error_norm_le f n (t, x)))
  · filter_upwards [hGfinite] with t ht
    simp only [eNorm_eq_self]
    apply enorm_dominated_eLpNorm_zero r hr0 hr
      (fun n x => boundedSourceApprox f n (t, x) - f (t, x))
      (fun x => ‖f (t, x)‖ₑ)
    · intro n
      exact (((sourceApprox_measurable f hf n).sub hf).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · intro n
      exact Filter.Eventually.of_forall (fun x => by
        exact (eNorm_le_iff_norm_le).mpr (sourceApprox_error_norm_le f n (t, x)))
    · rw [eLpNorm_eNorm]
      · exact ht
      · exact (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · filter_upwards [] with x
      apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x := (0 : ℝ≥0∞)))
      filter_upwards [sourceApprox_eventually_eq f (t, x)] with n hn
      simp [hn]

/-- The strict parabolic gap permits finite lower source exponents. This is
an algebraic choice independent of the cylinder and the source. -/
theorem mixedSource_finite_lower_exponents {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hd : 2 * s < (d : ℝ)) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ Q P : ℝ≥0∞, 1 ≤ Q ∧ Q ≤ q ∧ Q < ∞ ∧
      1 ≤ P ∧ P ≤ r ∧ P < ∞ ∧
      2 * s * invExponent Q + (d : ℝ) * invExponent P < 2 * s := by
  let α := invExponent q
  let β := invExponent r
  have hα : 0 ≤ α := ENNReal.toReal_nonneg
  have hβ : 0 ≤ β := ENNReal.toReal_nonneg
  have hd0 : (0 : ℝ) < d := by linarith
  have hα1 : α < 1 := by nlinarith [mul_nonneg hd0.le hβ]
  have hβ1 : β < 1 := by nlinarith [mul_nonneg hs.le hα]
  have hsum : 0 < 2 * s + (d : ℝ) := by positivity
  let k := min (1 - α) (min (1 - β)
    ((2 * s - (2 * s * α + (d : ℝ) * β)) / (2 * s + (d : ℝ))))
  have hk : 0 < k := lt_min (by linarith) (lt_min (by linarith)
    (div_pos (by exact sub_pos.mpr hgap) hsum))
  let δ := k / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδk : δ < k := by dsimp [δ]; linarith
  have hδα : δ < 1 - α := hδk.trans_le (min_le_left _ _)
  have hδβ : δ < 1 - β := hδk.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδgap : δ * (2 * s + (d : ℝ)) <
      2 * s - (2 * s * α + (d : ℝ) * β) :=
    (lt_div_iff₀ hsum).mp
      (hδk.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hA : 0 < α + δ := by linarith
  have hB : 0 < β + δ := by linarith
  have hA1 : α + δ ≤ 1 := by linarith
  have hB1 : β + δ ≤ 1 := by linarith
  have hchoose (p : ℝ≥0∞) (hp : 1 ≤ p) (a : ℝ) (ha : 0 < a)
      (ha1 : a ≤ 1) (hap : invExponent p ≤ a) :
      1 ≤ ENNReal.ofReal a⁻¹ ∧ ENNReal.ofReal a⁻¹ ≤ p := by
    constructor
    · simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
        ((one_le_inv₀ ha).mpr ha1)
    · rw [ENNReal.ofReal_inv_of_pos ha]
      apply ENNReal.inv_le_inv.mp
      rw [inv_inv, ← ENNReal.ofReal_toReal
        (ENNReal.inv_ne_top.mpr (ne_of_gt (zero_lt_one.trans_le hp)))]
      exact ENNReal.ofReal_le_ofReal hap
  obtain ⟨hQ1, hQq⟩ := hchoose q hq (α + δ) hA hA1 (by linarith)
  obtain ⟨hP1, hPr⟩ := hchoose r hr (β + δ) hB hB1 (by linarith)
  refine ⟨ENNReal.ofReal (α + δ)⁻¹, ENNReal.ofReal (β + δ)⁻¹,
    hQ1, hQq, ENNReal.ofReal_lt_top, hP1, hPr, ENNReal.ofReal_lt_top, ?_⟩
  have hval (a : ℝ) (ha : 0 < a) : invExponent (ENNReal.ofReal a⁻¹) = a := by
    simp only [invExponent, ENNReal.ofReal_inv_of_pos ha, inv_inv,
      ENNReal.toReal_ofReal ha.le]
  rw [hval _ hA, hval _ hB]
  nlinarith

/-- One bounded measurable L² sequence has uniform original-exponent bounds
and converges in finite admissible lower exponents. When both original
exponents are finite it also converges in the original mixed norm. In
particular, this never asserts L∞ norm density. -/
theorem mixedSource_bounded_approximation {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hd : 2 * s < (d : ℝ)) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (a b : ℝ) (D : Set (Space d)) (hD : Bornology.IsBounded D)
    (f : SpaceTime d → ℝ) (hf : Measurable f)
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞) :
    ∃ Q P : ℝ≥0∞, 1 ≤ Q ∧ Q ≤ q ∧ Q < ∞ ∧
      1 ≤ P ∧ P ≤ r ∧ P < ∞ ∧
      2 * s * invExponent Q + (d : ℝ) * invExponent P < 2 * s ∧
      mixedLpNorm Q P (Ioo a b) D f < ∞ ∧
      (∀ n, Measurable (boundedSourceApprox f n) ∧
        (∀ z, ‖boundedSourceApprox f n z‖ ≤ (n : ℝ)) ∧
        MemLp (boundedSourceApprox f n) 2 (volume.restrict (Ioo a b ×ˢ D)) ∧
        mixedLpNorm q r (Ioo a b) D (boundedSourceApprox f n) ≤
          mixedLpNorm q r (Ioo a b) D f) ∧
      Filter.Tendsto (fun n => mixedLpNorm Q P (Ioo a b) D
        (fun z => boundedSourceApprox f n z - f z)) Filter.atTop (nhds 0) ∧
      (q ≠ ∞ → r ≠ ∞ → Filter.Tendsto
        (fun n => mixedLpNorm q r (Ioo a b) D
          (fun z => boundedSourceApprox f n z - f z)) Filter.atTop (nhds 0)) := by
  obtain ⟨Q, P, hQ1, hQq, hQ, hP1, hPr, hP, hQP⟩ :=
    mixedSource_finite_lower_exponents hs hd q r hq hr hgap
  have hI : volume (Ioo a b) < ∞ := by simp
  have hDm : volume D < ∞ := hD.measure_lt_top
  have hspace := mixedLpNorm_space_embedding Q P r hQ1 hP1 hPr (Ioo a b) D hDm f hf
  have htime := mixedLpNorm_time_embedding Q q r hQ1 hQq (Ioo a b) hI D f hf
  have hrecip (p P : ℝ≥0∞) (hp : 1 ≤ p) (hpP : p ≤ P) :
      0 ≤ 1 / p.toReal - 1 / P.toReal := by
    simpa only [one_div, sub_nonneg, ENNReal.toReal_inv] using
      ENNReal.toReal_mono
        (ENNReal.inv_ne_top.mpr (ne_of_gt (zero_lt_one.trans_le hp)))
        (ENNReal.inv_le_inv.mpr hpP)
  have htimefinite := htime.trans_lt (ENNReal.mul_lt_top hN
    (ENNReal.rpow_lt_top_of_nonneg (hrecip Q q hQ1 hQq) hI.ne))
  have hlow : mixedLpNorm Q P (Ioo a b) D f < ∞ := hspace.trans_lt
    (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (hrecip P r hP1 hPr) hDm.ne) htimefinite)
  refine ⟨Q, P, hQ1, hQq, hQ, hP1, hPr, hP, hQP, hlow, ?_,
    mixedSource_finite_approximation Q P (ne_of_gt (zero_lt_one.trans_le hQ1)) hQ.ne
      (ne_of_gt (zero_lt_one.trans_le hP1)) hP.ne (Ioo a b) D f hf hlow, ?_⟩
  · intro n
    obtain ⟨hm, hb, h2⟩ := boundedSourceApprox_memLp hD f hf n (a := a) (b := b)
    exact ⟨hm, hb, h2, (mixedSource_boundedApprox_uniform q r (Ioo a b) D f hf n).1⟩
  · intro hqf hrf
    exact mixedSource_finite_approximation q r (ne_of_gt (zero_lt_one.trans_le hq)) hqf
      (ne_of_gt (zero_lt_one.trans_le hr)) hrf (Ioo a b) D f hf hN

/-- The bounded approximation construction for the actual a.e. strongly
measurable source class. The sequence is measurable everywhere, its uniform
norm is the original source norm, and errors converge against the original
representative rather than only against the chosen measurable version. -/
theorem mixedSource_ae_bounded_approximation {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hd : 2 * s < (d : ℝ)) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (a b : ℝ) (D : Set (Space d)) (hD : Bornology.IsBounded D)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞) :
    ∃ Q P : ℝ≥0∞, 1 ≤ Q ∧ Q ≤ q ∧ Q < ∞ ∧
      1 ≤ P ∧ P ≤ r ∧ P < ∞ ∧
      2 * s * invExponent Q + (d : ℝ) * invExponent P < 2 * s ∧
      (∀ n, Measurable (boundedSourceApprox (hf.mk f) n) ∧
        (∀ z, ‖boundedSourceApprox (hf.mk f) n z‖ ≤ (n : ℝ)) ∧
        MemLp (boundedSourceApprox (hf.mk f) n) 2 (volume.restrict (Ioo a b ×ˢ D)) ∧
        mixedLpNorm q r (Ioo a b) D (boundedSourceApprox (hf.mk f) n) ≤
          mixedLpNorm q r (Ioo a b) D f) ∧
      Filter.Tendsto (fun n => mixedLpNorm Q P (Ioo a b) D
        (fun z => boundedSourceApprox (hf.mk f) n z - f z)) Filter.atTop (nhds 0) ∧
      (q ≠ ∞ → r ≠ ∞ → Filter.Tendsto
        (fun n => mixedLpNorm q r (Ioo a b) D
          (fun z => boundedSourceApprox (hf.mk f) n z - f z)) Filter.atTop (nhds 0)) := by
  have hNm : mixedLpNorm q r (Ioo a b) D (hf.mk f) < ∞ :=
    (mixedLpNorm_congr_ae q r (Ioo a b) D hf.ae_eq_mk) ▸ hN
  obtain ⟨Q, P, hQ1, hQq, hQ, hP1, hPr, hP, hQP, _, ha, ht, htf⟩ :=
    mixedSource_bounded_approximation hs hd q r hq hr hgap a b D hD
      (hf.mk f) hf.measurable_mk hNm
  have he (Q P : ℝ≥0∞) (n : ℕ) :
      mixedLpNorm Q P (Ioo a b) D (fun z => boundedSourceApprox (hf.mk f) n z - f z) =
      mixedLpNorm Q P (Ioo a b) D (fun z => boundedSourceApprox (hf.mk f) n z - hf.mk f z) := by
    apply mixedLpNorm_congr_ae
    filter_upwards [hf.ae_eq_mk] with z hz
    rw [hz]
  refine ⟨Q, P, hQ1, hQq, hQ, hP1, hPr, hP, hQP, ?_, ?_, ?_⟩
  · intro n
    refine ⟨(ha n).1, (ha n).2.1, (ha n).2.2.1, ?_⟩
    exact (ha n).2.2.2.trans_eq (mixedLpNorm_congr_ae q r (Ioo a b) D hf.ae_eq_mk).symm
  · simpa only [he] using ht
  · intro hqf hrf
    simpa only [he] using htf hqf hrf

/-- A vanishing scalar controls truncation errors against every energy path.
The scalar is a finite admissible mixed norm times the scaled energy-pairing
constant; neither the test path nor its time regularity enters its choice. -/
theorem mixedSource_energyPairing_error_bound {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (D : Set (Space d)) (hDB : D ⊆ Metric.ball x₀ R)
    (f : SpaceTime d → ℝ) (hf : Measurable f)
    (hN : mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀) D f < ∞) :
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    ∃ e : ℕ → ℝ≥0∞, Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (w : SpaceTime d → ℝ) (v : ℝ → HsZero d s D),
        AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
        mixedLpNorm ∞ 2 I univ w < ∞ → MemLp v 2 (volume.restrict I) →
        (∀ᵐ t ∂volume.restrict I,
          (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume]
            (fun x => w (t, x))) →
        Integrable (fun z => (boundedSourceApprox f n z - f z) * w z)
          (volume.restrict (I ×ˢ D)) ∧
        ‖∫ z in I ×ˢ D, (boundedSourceApprox f n z - f z) * w z‖ₑ ≤
          e n * (mixedLpNorm ∞ 2 I univ w +
            ENNReal.ofReal (∫ t in I, ‖v t‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  intro I
  obtain ⟨Q, P, hQ1, _, _, hP1, _, _, hgap', hlow, _, hlim, _⟩ :=
    mixedSource_bounded_approximation hs.1 hd q r hq hr hgap
      (t₀ - R ^ (2 * s)) t₀ D (Metric.isBounded_ball.subset hDB) f hf hN
  let : ENNReal.HolderConjugate Q Q.conjExponent :=
    ENNReal.HolderConjugate.conjExponent hQ1
  let : ENNReal.HolderConjugate P P.conjExponent :=
    ENNReal.HolderConjugate.conjExponent hP1
  obtain ⟨C, _, hb⟩ := mixedForcing_energyPairing hs hd Q Q.conjExponent P P.conjExponent hgap'
  let A := ENNReal.ofReal (C * R ^ ((d : ℝ) / 2 + 2 * s -
    (d : ℝ) * invExponent P - 2 * s * invExponent Q))
  refine ⟨fun n => mixedLpNorm Q P I D (fun z => boundedSourceApprox f n z - f z) * A,
    ?_, ?_⟩
  · simpa only [zero_mul] using
      ENNReal.Tendsto.mul_const hlim (Or.inr ENNReal.ofReal_ne_top)
  · intro n w v hw hA hv hrep
    exact hb R hR t₀ x₀ D hDB (fun z => boundedSourceApprox f n z - f z) w v
      ((sourceApprox_measurable f hf n).sub hf).aestronglyMeasurable hw
      ((mixedSource_boundedApprox_uniform Q P I D f hf n).2.trans_lt hlow) hA hv hrep

/-- Differences of bounded source approximations have vanishing pairings
against arbitrary uniformly energy-bounded paths, with both indices tending
to infinity independently. This is the Cauchy control used by the energy
estimate, including Lᵠ_t L∞_x sources and time exponents below two. -/
theorem mixedSource_energyPairing_cauchy {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (D : Set (Space d)) (hDB : D ⊆ Metric.ball x₀ R)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀) D f < ∞)
    (w : ℕ × ℕ → SpaceTime d → ℝ) (v : ℕ × ℕ → ℝ → HsZero d s D)
    (B : ℝ≥0∞) (hB : B ≠ ∞)
    (hw : ∀ k, AEStronglyMeasurable (w k)
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ univ)))
    (hA : ∀ k, mixedLpNorm ∞ 2 (Ioo (t₀ - R ^ (2 * s)) t₀) univ (w k) < ∞)
    (hv : ∀ k, MemLp (v k) 2 (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)))
    (hrep : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀),
      (Hs.toL2 s (v k t : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => w k (t, x)))
    (hbound : ∀ k, mixedLpNorm ∞ 2 (Ioo (t₀ - R ^ (2 * s)) t₀) univ (w k) +
      ENNReal.ofReal (∫ t in Ioo (t₀ - R ^ (2 * s)) t₀, ‖v k t‖ ^ 2) ^ (1 / 2 : ℝ) ≤ B) :
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    (∀ k, Integrable (fun z =>
      (boundedSourceApprox (hf.mk f) k.1 z - boundedSourceApprox (hf.mk f) k.2 z) * w k z)
        (volume.restrict (I ×ˢ D))) ∧
    Filter.Tendsto (fun k : ℕ × ℕ => ∫ z in I ×ˢ D,
      (boundedSourceApprox (hf.mk f) k.1 z - boundedSourceApprox (hf.mk f) k.2 z) * w k z)
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
  intro I
  have hNm : mixedLpNorm q r I D (hf.mk f) < ∞ :=
    (mixedLpNorm_congr_ae q r I D hf.ae_eq_mk) ▸ hN
  obtain ⟨e, he, hb⟩ := mixedSource_energyPairing_error_bound hs hd q r hq hr hgap
    R hR t₀ x₀ D hDB (hf.mk f) hf.measurable_mk hNm
  have hpair (k : ℕ × ℕ) :
      Integrable (fun z => (boundedSourceApprox (hf.mk f) k.1 z - boundedSourceApprox (hf.mk f)
        k.2 z) * w k z)
        (volume.restrict (I ×ˢ D)) ∧
      ‖∫ z in I ×ˢ D,
        (boundedSourceApprox (hf.mk f) k.1 z - boundedSourceApprox (hf.mk f) k.2 z) * w k z‖ₑ ≤
          (e k.1 + e k.2) * B := by
    obtain ⟨hin, hbn⟩ := hb k.1 (w k) (v k) (hw k) (hA k) (hv k) (hrep k)
    obtain ⟨him, hbm⟩ := hb k.2 (w k) (v k) (hw k) (hA k) (hv k) (hrep k)
    have heq : (fun z => (boundedSourceApprox (hf.mk f) k.1 z - boundedSourceApprox (hf.mk f) k.2
      z) * w k z) =
        (fun z => (boundedSourceApprox (hf.mk f) k.1 z - hf.mk f z) * w k z -
          (boundedSourceApprox (hf.mk f) k.2 z - hf.mk f z) * w k z) := by
      funext z; ring
    refine ⟨by rw [heq]; exact hin.sub him, ?_⟩
    rw [heq, integral_sub hin him]
    exact eNorm_sub_le.trans ((add_le_add
      (hbn.trans (mul_le_mul' le_rfl (hbound k)))
      (hbm.trans (mul_le_mul' le_rfl (hbound k)))).trans_eq (add_mul _ _ _).symm)
  refine ⟨fun k => (hpair k).1, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have hlim : Filter.Tendsto (fun k : ℕ × ℕ => (e k.1 + e k.2) * B)
      (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
    simpa only [Function.comp_def, zero_add, zero_mul] using
      ENNReal.Tendsto.mul_const
        ((he.comp Filter.tendsto_fst).add (he.comp Filter.tendsto_snd)) (Or.inr hB)
  have hnorm := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k => bot_le) (fun k => (hpair k).2)
  simpa only [Function.comp_def, toReal_eNorm, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hnorm

end MathLeanDirichletHeatKernelBounds.Internal.Variational
