/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.EnergyIdentity
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.Solver
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ParabolicSobolev
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TestApproximation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicEnergyRecovery
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ZeroExteriorEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Energy paths, absolute pairings and time integration by parts for the public test class. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

private theorem triple_restrict_eq_prod {d : ℕ} (I : Set ℝ) :
    (volume : Measure (ℝ × Space d × Space d)).restrict (I ×ˢ univ) =
      (volume.restrict I).prod (volume : Measure (Space d × Space d)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem spacetime_pair_projections {d : ℕ} (I : Set ℝ) :
    QuasiMeasurePreserving (fun z : ℝ × Space d × Space d => (z.1, z.2.1))
      (volume.restrict (I ×ˢ univ)) (volume.restrict (I ×ˢ univ)) ∧
    QuasiMeasurePreserving (fun z : ℝ × Space d × Space d => (z.1, z.2.2))
      (volume.restrict (I ×ˢ univ)) (volume.restrict (I ×ˢ univ)) := by
  rw [triple_restrict_eq_prod, spacetime_restrict_eq_prod, Measure.restrict_univ,
    space_pair_volume_eq_prod]
  exact ⟨MeasureTheory.QuasiMeasurePreserving.prodMap
      (MeasureTheory.QuasiMeasurePreserving.id _) quasiMeasurePreserving_fst,
    MeasureTheory.QuasiMeasurePreserving.prodMap
      (MeasureTheory.QuasiMeasurePreserving.id _) quasiMeasurePreserving_snd⟩

/-- Every public test defines an actual L² path in the zero-exterior energy
space. The measurable-version construction does not impose joint measurability
or any spatial smoothness on the public representative. -/
theorem publicTest_energyPath {d : ℕ} {s : ℝ} {I : Set ℝ} {D : Set (Space d)}
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s I D φ φt) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∃ v : Lp (HsZero d s D) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => φ (t, x)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hm := hφ.1.1.aestronglyMeasurable
  let Φ := hm.mk φ
  have hΦ : Measurable Φ := hm.measurable_mk
  have heq : φ =ᵐ[volume.restrict (I ×ˢ univ)] Φ := hm.ae_eq_mk
  have hΦL2 : MemLp Φ 2 (volume.restrict (I ×ˢ univ)) := hφ.1.1.ae_eq heq
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => φ (t, x)) =ᵐ[volume] (fun x => Φ (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict heq
  have hΦE : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => Φ (t, x))) < ∞ := by
    have hcongr : (fun t => fractionalEnergy s univ univ (fun x => Φ (t, x)))
        =ᵐ[volume.restrict I]
          (fun t => fractionalEnergy s univ univ (fun x => φ (t, x))) := by
      filter_upwards [hslices] with t ht
      exact fractionalEnergy_congr_ae s univ univ ht.symm
    rw [lintegral_congr_ae hcongr]
    exact hφ.2.2.2.2
  have hΦzero : Φ =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 := by
    have hle : (volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ) ≤
        volume.restrict (I ×ˢ univ) :=
      Measure.restrict_mono (prod_mono_right (subset_univ Dᶜ)) le_rfl
    exact (heq.filter_mono (ae_mono hle)).symm.trans hφ.2.1
  have hv := memLp_zeroExteriorEnergyGraphSection_of_product_L2_and_energy
    s I D Φ hΦ hΦL2.eLpNorm_lt_top hΦE hΦzero
  have hrep := (measurable_zeroExteriorEnergyGraphSection_of_product_L2_and_energy
    s I D Φ hΦ hΦL2.eLpNorm_lt_top hΦE hΦzero).2
  refine ⟨hv.toLp _, ?_⟩
  filter_upwards [hv.coeFn_toLp, hrep, hslices] with t ht hr hs
  rw [ht]
  exact hr.trans hs.symm

/-- Finite integrated full energy is square integrability of the space-time
difference field. Only a.e. measurability of the chosen representative is needed. -/
theorem memLp_spacetime_gagliardo {d : ℕ} (s : ℝ) (I : Set ℝ)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hE : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => u (t, x))) < ∞) :
    MemLp (fun z : ℝ × Space d × Space d =>
      gagliardoDifference s (fun x => u (z.1, x)) z.2) 2
      (volume.restrict (I ×ˢ univ)) := by
  have hp := spacetime_pair_projections (d := d) I
  have hm : AEStronglyMeasurable (fun z : ℝ × Space d × Space d =>
      gagliardoDifference s (fun x => u (z.1, x)) z.2)
      (volume.restrict (I ×ˢ univ)) := by
    exact ((hu.comp_quasiMeasurePreserving hp.1).sub
      (hu.comp_quasiMeasurePreserving hp.2)).div₀
      (by fun_prop : Measurable (fun z : ℝ × Space d × Space d =>
        ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) / 2 + s))).aestronglyMeasurable
  rw [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)]
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have heq : (∫⁻ z : ℝ × Space d × Space d,
      ‖gagliardoDifference s (fun x => u (z.1, x)) z.2‖ₑ ^ (2 : ℕ)
        ∂volume.restrict (I ×ˢ univ)) =
      ∫⁻ t in I, fractionalEnergy s univ univ (fun x => u (t, x)) := by
    rw [triple_restrict_eq_prod]
    rw [lintegral_prod _ (by
      simpa only [triple_restrict_eq_prod] using hm.eNorm.pow_const 2)]
    apply lintegral_congr
    intro t
    simp only [fractionalEnergy, compl_univ, prod_empty, sdiff_empty,
      univ_prod_univ, Measure.restrict_univ]
    apply lintegral_congr
    intro z
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
      sq_abs, gagliardoDifference_sq]
  exact heq ▸ hE

private theorem kernel_pair_abs_bound {d : ℕ} {s Λ : ℝ} {K : Kernel d}
    (hΛ : 0 ≤ Λ)
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (t : ℝ) (v w : Space d → ℝ) (z : Space d × Space d) :
    |(v z.1 - v z.2) * (w z.1 - w z.2) * (K t z.1 z.2).toReal| ≤
      Λ * |gagliardoDifference s v z * gagliardoDifference s w z| := by
  by_cases hz : z.1 = z.2
  · simp [hz, gagliardoDifference]
  have hn : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hp : 0 < ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos hn _
  have hhalf : 0 < ‖z.1 - z.2‖ ^ ((d : ℝ) / 2 + s) :=
    Real.rpow_pos_of_pos hn _
  have hk : (K t z.1 z.2).toReal ≤ Λ / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg hΛ hp.le) (hK t _ _ hz)
  have hid : (v z.1 - v z.2) * (w z.1 - w z.2) =
      gagliardoDifference s v z * gagliardoDifference s w z *
        ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) := by
    rw [show ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) =
        (‖z.1 - z.2‖ ^ ((d : ℝ) / 2 + s)) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; ring]
    simp only [gagliardoDifference]
    field_simp
  rw [hid, abs_mul, abs_mul, abs_of_nonneg hp.le,
    abs_of_nonneg ENNReal.toReal_nonneg]
  calc
    _ ≤ |gagliardoDifference s v z * gagliardoDifference s w z| *
        ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) *
        (Λ / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) :=
      mul_le_mul_of_nonneg_left hk (mul_nonneg (abs_nonneg _) hp.le)
    _ = _ := by field_simp

/-- Absolute triple integrability follows from the two integrated full energies.
An upper kernel bound suffices; symmetry, a lower bound and spatial regularity
of the domain are unnecessary. This also applies to differences in approximation
arguments for more general sources. -/
theorem spacetime_energyPair_integrable {d : ℕ} {s Λ : ℝ} {K : Kernel d}
    {I : Set ℝ} {u v : SpaceTime d → ℝ}
    (hΛ : 0 ≤ Λ)
    (hKm : Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)))
    (huE : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => u (t, x))) < ∞)
    (hvE : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => v (t, x))) < ∞) :
    Integrable (fun z : ℝ × Space d × Space d =>
      (u (z.1, z.2.1) - u (z.1, z.2.2)) *
        (v (z.1, z.2.1) - v (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal)
      (volume.restrict (I ×ˢ univ)) := by
  have hprod := (memLp_spacetime_gagliardo s I u hu huE).integrable_mul
    (memLp_spacetime_gagliardo s I v hv hvE)
  have hp := spacetime_pair_projections (d := d) I
  have hm := (((hu.comp_quasiMeasurePreserving hp.1).sub
    (hu.comp_quasiMeasurePreserving hp.2)).mul
    ((hv.comp_quasiMeasurePreserving hp.1).sub
      (hv.comp_quasiMeasurePreserving hp.2))).mul hKm.ennreal_toReal.aestronglyMeasurable
  apply (hprod.abs.const_mul Λ).mono hm
  filter_upwards [] with z
  simpa only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply,
    Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hΛ] using
    kernel_pair_abs_bound hΛ hK z.1 (fun x => u (z.1, x)) (fun x => v (z.1, x)) z.2

/-- Every public test has an absolutely integrable full spatial pairing with
any a.e. measurable path of finite integrated full energy. -/
theorem publicTest_fullPair_integrable {d : ℕ} {s Λ : ℝ} {K : Kernel d}
    {I : Set ℝ} {D : Set (Space d)} {u φ φt : SpaceTime d → ℝ}
    (hΛ : 0 ≤ Λ)
    (hKm : Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (huE : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => u (t, x))) < ∞)
    (hφ : IsWeakTestFunction s I D φ φt) :
    Integrable (fun z : ℝ × Space d × Space d =>
      (u (z.1, z.2.1) - u (z.1, z.2.2)) *
        (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal)
      (volume.restrict (I ×ˢ univ)) :=
  spacetime_energyPair_integrable hΛ hKm hK hu hφ.1.1.aestronglyMeasurable
    huE hφ.2.2.2.2

/-- Absolute triple integrability justifies both the time integral of the
public iterated form and its identification with the product integral. -/
theorem energyForm_integrable_of_fullPair {d : ℕ} {K : Kernel d}
    {I : Set ℝ} {u v : SpaceTime d → ℝ}
    (hp : Integrable (fun z : ℝ × Space d × Space d =>
      (u (z.1, z.2.1) - u (z.1, z.2.2)) *
        (v (z.1, z.2.1) - v (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal)
      (volume.restrict (I ×ˢ univ))) :
    Integrable (fun t => energyForm K t (fun x => u (t, x)) (fun x => v (t, x)))
      (volume.restrict I) ∧
    (∫ t in I, energyForm K t (fun x => u (t, x)) (fun x => v (t, x))) =
      (1 / 2 : ℝ) * ∫ z : ℝ × Space d × Space d,
        (u (z.1, z.2.1) - u (z.1, z.2.2)) *
          (v (z.1, z.2.1) - v (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal
          ∂volume.restrict (I ×ˢ univ) := by
  rw [triple_restrict_eq_prod] at hp ⊢
  have heq : (fun t => energyForm K t (fun x => u (t, x)) (fun x => v (t, x)))
      =ᵐ[volume.restrict I] (fun t => (1 / 2 : ℝ) * ∫ z : Space d × Space d,
        (u (t, z.1) - u (t, z.2)) * (v (t, z.1) - v (t, z.2)) *
          (K t z.1 z.2).toReal) := by
    filter_upwards [hp.prod_right_ae] with t ht
    rw [energyForm, integral_space_pair_eq_iterated _ ht]
  refine ⟨(hp.integral_prod_left.const_mul (1 / 2 : ℝ)).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_const_mul, integral_prod _ hp]

/-- The public time and source products are absolutely integrable for any
public test and any concrete L² space-time solution and source. -/
theorem publicTest_l2Pair_integrable {d : ℕ} {s : ℝ} {I : Set ℝ}
    {D : Set (Space d)} {u f φ φt : SpaceTime d → ℝ}
    (hu : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hf : MemLp f 2 (volume.restrict (I ×ˢ D)))
    (hφ : IsWeakTestFunction s I D φ φt) :
    Integrable (fun z => u z * φt z) (volume.restrict (I ×ˢ D)) ∧
    Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) := by
  have hle : (volume : Measure (SpaceTime d)).restrict (I ×ˢ D) ≤
      volume.restrict (I ×ˢ univ) :=
    Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl
  exact ⟨hu.integrable_mul (hφ.1.2.1.mono_measure hle),
    hf.integrable_mul (hφ.1.1.mono_measure hle)⟩

/-- Every public test has an actual energy-space weak time derivative, obtained
by the pivot of its L² spatial derivative. The representatives are identified
with the original public fields, without additional measurability assumptions. -/
theorem publicTest_energyTimeDerivative
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {s : ℝ} {I : Set ℝ} {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)))
    (hT : T.inclusion =
      (LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D).comp Q)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s I D φ φt)
    (v : Lp V 2 (volume.restrict I))
    (hv : ∀ᵐ t ∂volume.restrict I,
      (Q (v t) : Space d → ℝ) =ᵐ[volume] (fun x => φ (t, x))) :
    ∃ (k : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I))
      (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I)),
      (∀ᵐ t ∂volume.restrict I,
        (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φt (t, x))) ∧
      (∀ᵐ t ∂volume.restrict I, g t = T.pivot (k t)) ∧
      HasEnergyTimeDerivative T I v g := by
  let R := LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D
  obtain ⟨ψ, ψt, hψ, hψt, hw, he, het⟩ :=
    HasWeakTimeDerivative.measurable_representatives I φ φt hφ.1
  have hkt := memLp_spatialL2Section I ψt hψt hw.2.1
  let k := R.compLp (hkt.toLp _)
  have hk : ∀ᵐ t ∂volume.restrict I, k t = R (spatialL2Section ψt t) := by
    filter_upwards [R.coeFn_compLp (hkt.toLp _), hkt.coeFn_toLp] with t ht heq
    exact ht.trans (congrArg R heq)
  have hvs : ∀ᵐ t ∂volume.restrict I,
      Q (v t) = spatialL2Section ψ t := by
    have he' : ∀ᵐ t ∂volume.restrict I,
        (fun x => φ (t, x)) =ᵐ[volume] (fun x => ψ (t, x)) := by
      simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
        ae_slices_of_ae_spacetime_restrict he
    filter_upwards [hv, he', ae_spatialL2Section_rep I ψ hψ hw.1] with t hv he hr
    exact Lp.ext (hv.trans (he.trans hr.symm))
  have hg := T.pivotCLM.comp_memLp' (Lp.memLp k)
  let g := hg.toLp (fun t => T.pivot (k t))
  refine ⟨k, g, ?_, hg.coeFn_toLp, ?_⟩
  · have het' : ∀ᵐ t ∂volume.restrict I,
        (fun x => φt (t, x)) =ᵐ[volume] (fun x => ψt (t, x)) := by
      simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
        ae_slices_of_ae_spacetime_restrict het
    filter_upwards [hk, het', ae_spatialL2Section_rep I ψt hψt hw.2.1]
      with t hk he hr
    rw [hk]
    exact (LpToLpRestrictCLM_coeFn ℝ D (spatialL2Section ψt t)).trans
      ((hr.trans he.symm).filter_mono (ae_mono Measure.restrict_le_self))
  · intro η hη hηc hηI w
    let L : Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ w).comp (T.pivotCLM.comp R)
    have hi := integrable_smoothTimeTest_smul_spatialL2Section I ψ hψ hw.1
      (deriv η) (contDiff_infty_iff_deriv.mp hη).2 hηc.deriv
    have hit := integrable_smoothTimeTest_smul_spatialL2Section I ψt hψt hw.2.1
      η hη hηc
    have hid := congrArg L
      (HasWeakTimeDerivative.l2_identity I ψ ψt hψ hψt hw η hη hηc hηI)
    rw [map_neg, ← L.integral_comp_comm hi, ← L.integral_comp_comm hit] at hid
    simp only [map_smul, smul_eq_mul] at hid
    have hleft : (∫ t in I, deriv η t * T.pivot (T.inclusion (v t)) w) =
        ∫ t in I, deriv η t * L (spatialL2Section ψ t) := by
      apply integral_congr_ae
      filter_upwards [hvs] with t ht
      rw [hT]
      change deriv η t * T.pivot (R (Q (v t))) w = _
      rw [ht]
      rfl
    have hright : (∫ t in I, η t * g t w) =
        ∫ t in I, η t * L (spatialL2Section ψt t) := by
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp, hk] with t ht hk
      change g t = T.pivot (k t) at ht
      rw [ht, hk]
      rfl
    rw [hleft, hright, hid, neg_neg]

/-- Compact time support of a public test forces both endpoint values of every
continuous L² representative to vanish. This uses the original compactly
supported field, so arbitrary changes of null time slices do not affect traces. -/
theorem publicTest_zero_endpointTrace {d : ℕ} {s a b : ℝ} (hab : a < b)
    {D : Set (Space d)} {φ φt : SpaceTime d → ℝ}
    (hφ : IsWeakTestFunction s (Ioo a b) D φ φt)
    (h : ℝ → Lp ℝ 2 (volume.restrict D)) (hc : ContinuousOn h (Icc a b))
    (he : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φ (t, x))) :
    h a = 0 ∧ h b = 0 := by
  let K : Set ℝ := Prod.fst '' tsupport φ
  have hK : IsClosed K := (hφ.2.2.1.image continuous_fst).isClosed
  have hKI : K ⊆ Ioo a b := by
    rintro t ⟨z, hz, rfl⟩
    exact (hφ.2.2.2.1 hz).1
  have hzero : ∀ t ∉ K, ∀ x, φ (t, x) = 0 := by
    intro t ht x
    exact image_eq_zero_of_notMem_tsupport (fun hx => ht ⟨(t, x), hx, rfl⟩)
  have hae : h =ᵐ[volume.restrict (Ioo a b ∩ Kᶜ)] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left he,
      ae_restrict_mem (measurableSet_Ioo.inter hK.measurableSet.compl)] with t ht htU
    apply Lp.ext
    filter_upwards [ht, Lp.coeFn_zero (E := ℝ) (p := 2)
      (μ := volume.restrict D)] with x hx hz
    exact hx.trans ((hzero t htU.2 x).trans hz.symm)
  have ho : EqOn h 0 (Ioo a b ∩ Kᶜ) :=
    Measure.eqOn_open_of_ae_eq hae (isOpen_Ioo.inter hK.isOpen_compl)
      (hc.mono (fun _ ht => Ioo_subset_Icc_self ht.1)) continuousOn_const
  have hz : EqOn h 0 (Icc a b ∩ Kᶜ) := by
    apply ho.of_subset_closure (hc.mono inter_subset_left) continuousOn_const
      (inter_subset_inter_left _ Ioo_subset_Icc_self)
    intro t ht
    apply hK.isOpen_compl.closure_inter
    exact ⟨by rw [closure_Ioo hab.ne]; exact ht.1, ht.2⟩
  exact ⟨hz ⟨left_mem_Icc.mpr hab.le, fun ha => (hKI ha).1.false⟩,
    hz ⟨right_mem_Icc.mpr hab.le, fun hb => (hKI hb).2.false⟩⟩

/-- When an energy derivative is represented in the pivot space, the continuous
trace has the corresponding H-valued Bochner increments. No inverse estimate
for the embedding of H into V* is needed. -/
theorem energyTrace_pivotDerivative_primitive
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) {a b : ℝ} (hab : a < b)
    (v : Lp V 2 (volume.restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : Lp H 2 (volume.restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) v g)
    (hg : ∀ᵐ t ∂volume.restrict (Ioo a b), g t = T.pivot (k t))
    (h : ℝ → H) (hc : ContinuousOn h (Icc a b))
    (he : h =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (v t))) :
    ∀ r ∈ Icc a b, ∀ t ∈ Icc a b,
      h t - h r = ∫ τ in r..t, k τ := by
  let : CompleteSpace H := T.completeH
  obtain ⟨h₁, F, hc₁, he₁, _, hF, hinc⟩ := energy_timeTrace T a b hab v g hw
  have heq := energyTrace_unique T a b hab v h h₁ hc hc₁ he he₁
  have hk : IntervalIntegrable (fun t => k t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr
      (memLp_one_iff_integrable.mp ((Lp.memLp k).mono_exponent (by norm_num)))
  have hgcc := ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc hg
  intro r hr t ht
  apply T.pivot_injective
  change T.pivotCLM (h t - h r) = T.pivotCLM (∫ τ in r..t, k τ)
  rw [map_sub]
  change T.pivot (h t) - T.pivot (h r) = _
  rw [heq ht, heq hr, hF t ht, hF r hr, hinc r hr t ht]
  have hsub : uIcc r t ⊆ uIcc a b := by
    rw [uIcc_of_le hab.le]
    exact uIcc_subset_Icc hr ht
  rw [← T.pivotCLM.intervalIntegral_comp_comm (hk.mono_set hsub)]
  apply intervalIntegral.integral_congr_ae_restrict
  apply ae_restrict_of_ae_restrict_of_subset _ hgcc
  exact (uIoc_subset_uIcc.trans hsub).trans (by rw [uIcc_of_le hab.le])

/-- The derivative of a V-valued mollification is identified in H whenever
the weak derivative is represented in H. This strengthens the dual-valued
mollification identity without inverting the pivot as a bounded map. -/
theorem mollified_pivotRepresentedDerivative
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) {a b : ℝ} (hab : a < b)
    (v : Lp V 2 (volume.restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : Lp H 2 (volume.restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) v g)
    (hg : ∀ᵐ t ∂volume.restrict (Ioo a b), g t = T.pivot (k t))
    (v₀ : Lp V 2 (volume : Measure ℝ)) (k₀ : Lp H 2 (volume : Measure ℝ))
    (hv₀ : (v₀ : ℝ → V) =ᵐ[volume.restrict (Ioo a b)] (v : ℝ → V))
    (hk₀ : (k₀ : ℝ → H) =ᵐ[volume.restrict (Ioo a b)] (k : ℝ → H))
    (ε : ℝ) (hε : 0 < ε) (t : ℝ)
    (ht : ∀ z : ℝ, ‖z‖ ≤ ε → t - z ∈ Ioo a b) :
    HasDerivAt (fun τ => T.inclusion (timeMollify ε hε (v₀ : ℝ → V) τ))
      (timeMollify ε hε (k₀ : ℝ → H) t) t := by
  let : CompleteSpace V := T.completeV
  let : CompleteSpace H := T.completeH
  let g₀ := T.pivotCLM.compLp k₀
  have hgg : (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[volume]
      (fun τ => T.pivot (k₀ τ)) := T.pivotCLM.coeFn_compLp k₀
  have hg₀ : (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[volume.restrict (Ioo a b)]
      (g : ℝ → V →L[ℝ] ℝ) := by
    filter_upwards [ae_restrict_of_ae hgg, hk₀, hg] with τ hτ hk hg
    rw [hτ, hk, hg]
  have hid := mollified_energyDerivative_kernel_eq T a b hab v g hw
    v₀ g₀ hv₀ hg₀ ε hε t ht
  rw [timeMollify_congr_ae ε hε hgg] at hid
  have hmap := timeMollify_map_L2 ε hε T.pivotCLM k₀ t
  simp only [HilbertTriple.pivotCLM_apply] at hmap
  rw [hmap] at hid
  have hder := T.inclusion.hasFDerivAt.comp_hasDerivAt t
    (timeMollify_hasDerivAt ε hε (v₀ : ℝ → V)
      ((Lp.memLp v₀).locallyIntegrable (by norm_num)) t)
  change HasDerivAt _
    (T.inclusion (timeMollifyKernelDerivative ε hε (v₀ : ℝ → V) t)) t at hder
  rw [T.pivot_injective hid] at hder
  exact hder

open scoped ContDiff in
/-- Simultaneous time regularization in L²(V) and L²(H) for a pivot-represented
derivative. The smooth V paths have the displayed H derivative on every
radius neighborhood contained in the original interval. Zero extension is
used only as convolution data; no derivative identity across its endpoints
is asserted. -/
theorem energyTime_pivotDerivative_mollification
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) {a b : ℝ} (hab : a < b)
    (v : Lp V 2 (volume.restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : Lp H 2 (volume.restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) v g)
    (hg : ∀ᵐ t ∂volume.restrict (Ioo a b), g t = T.pivot (k t)) :
    ∃ (U : ℕ → ℝ → V) (K : ℕ → ℝ → H),
      (∀ n, ContDiff ℝ ∞ (U n) ∧ ContDiff ℝ ∞ (K n) ∧
        MemLp (U n) 2 (volume.restrict (Ioo a b)) ∧
        MemLp (K n) 2 (volume.restrict (Ioo a b))) ∧
      (∀ c e : ℝ, a < c → e < b →
        ∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Icc c e,
          HasDerivAt (fun τ => T.inclusion (U n τ)) (K n t) t) ∧
      Filter.Tendsto (fun n =>
        (∫ t in Ioo a b, ‖U n t - v t‖ ^ 2) +
          ∫ t in Ioo a b, ‖K n t - k t‖ ^ 2)
        Filter.atTop (nhds (0 : ℝ)) := by
  let : CompleteSpace V := T.completeV
  let : CompleteSpace H := T.completeH
  have hvz := (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr (Lp.memLp v)
  have hkz := (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr (Lp.memLp k)
  let v₀ := hvz.toLp ((Ioo a b).indicator (v : ℝ → V))
  let k₀ := hkz.toLp ((Ioo a b).indicator (k : ℝ → H))
  have hv₀ : (v₀ : ℝ → V) =ᵐ[volume.restrict (Ioo a b)] (v : ℝ → V) := by
    filter_upwards [ae_restrict_of_ae hvz.coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    exact ht.trans (indicator_of_mem htI _)
  have hk₀ : (k₀ : ℝ → H) =ᵐ[volume.restrict (Ioo a b)] (k : ℝ → H) := by
    filter_upwards [ae_restrict_of_ae hkz.coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    exact ht.trans (indicator_of_mem htI _)
  let U := fun n => timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n) (v₀ : ℝ → V)
  let K := fun n => timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n) (k₀ : ℝ → H)
  refine ⟨U, K, ?_, ?_, ?_⟩
  · intro n
    exact ⟨timeMollify_smooth _ _ _ ((Lp.memLp v₀).locallyIntegrable (by norm_num)),
      timeMollify_smooth _ _ _ ((Lp.memLp k₀).locallyIntegrable (by norm_num)),
      (timeMollify_memLp _ _ _ (Lp.memLp v₀)).restrict _,
      (timeMollify_memLp _ _ _ (Lp.memLp k₀)).restrict _⟩
  · intro c e hac heb
    have hrad : Filter.Tendsto timeMollifyRadius Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have heps := hrad.eventually
      (gt_mem_nhds (show 0 < min (c-a) (b-e) from lt_min (sub_pos.mpr hac) (sub_pos.mpr heb)))
    filter_upwards [heps] with n hn
    intro t ht
    apply mollified_pivotRepresentedDerivative T hab v g k hw hg v₀ k₀ hv₀ hk₀
      (timeMollifyRadius n) (timeMollifyRadius_pos n) t
    intro z hz
    have hz' := (abs_le.mp (show |z| ≤ timeMollifyRadius n by simpa using hz))
    have hn₁ := lt_of_lt_of_le hn (min_le_left _ _)
    have hn₂ := lt_of_lt_of_le hn (min_le_right _ _)
    constructor <;> linarith [ht.1, ht.2, hz'.1, hz'.2]
  · simpa only [add_zero] using
      (timeMollify_restrict_L2_tendsto_congr_ae v₀ (Ioo a b) v hv₀).add
        (timeMollify_restrict_L2_tendsto_congr_ae k₀ (Ioo a b) k hk₀)

/-- A public test has an absolutely continuous H-valued trace whose derivative
is the represented public time derivative. Its primitive starts and ends at
zero, and the increment formula holds on every closed subinterval. This is the
H-valued input needed for approximation of test derivatives in L²(H). -/
theorem publicTest_H1_trace {d : ℕ} (hd : 0 < d) {s a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    {D : Set (Space d)} (hD : IsOpen D)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s (Ioo a b) D φ φt) :
    ∃ (h : ℝ → Lp ℝ 2 (volume.restrict D))
      (k : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b))),
      ContinuousOn h (Icc a b) ∧ AbsolutelyContinuousOnInterval h a b ∧
      h a = 0 ∧ h b = 0 ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φ (t, x))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φt (t, x))) ∧
      (∀ r ∈ Icc a b, ∀ t ∈ Icc a b, h t - h r = ∫ τ in r..t, k τ) ∧
      (∫ τ in a..b, k τ) = 0 := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let T := energyTriple hd s hs0 hs1 D hD
  let Q := (Hs.toL2CLM (d := d) s).comp (HsZero d s D).subtypeL
  obtain ⟨v, hv⟩ := publicTest_energyPath hφ
  obtain ⟨k, g, hk, hg, hw⟩ := publicTest_energyTimeDerivative T Q rfl hφ v hv
  obtain ⟨h, hc, he⟩ := energy_timeTrace_ae T a b hab v g hw
  have hrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φ (t, x)) := by
    filter_upwards [he, hv] with t ht hv
    rw [ht]
    exact (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v t : Hs d s))).trans
      (hv.filter_mono (ae_mono Measure.restrict_le_self))
  obtain ⟨ha, hb⟩ := publicTest_zero_endpointTrace hab hφ h hc hrep
  have hinc := energyTrace_pivotDerivative_primitive T hab v g k hw hg h hc he
  have hki : IntervalIntegrable (fun t => k t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr
      (memLp_one_iff_integrable.mp ((Lp.memLp k).mono_exponent (by norm_num)))
  have hprim : EqOn (dualPrimitive a (fun t => k t)) h (Icc a b) := by
    intro t ht
    simpa [ha, dualPrimitive] using (hinc a (left_mem_Icc.mpr hab.le) t ht).symm
  have hac := (dualPrimitive_absolutelyContinuousOnInterval a b (fun t => k t) hki).congr
    (by simpa only [uIcc_of_le hab.le] using hprim)
  refine ⟨h, k, hc, hac, ha, hb, hrep, hk, hinc, ?_⟩
  simpa [ha, hb] using
    (hinc a (left_mem_Icc.mpr hab.le) b (right_mem_Icc.mpr hab.le)).symm

private theorem energy_ibp_zero_trace
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) {a b : ℝ} (hab : a < b)
    (p q : energyTimeSubmodule T a b)
    (ha : energyTraceRep T a b hab q a = 0)
    (hb : energyTraceRep T a b hab q b = 0) :
    -(∫ t in Ioo a b, q.val.2 t (p.val.1 t)) =
      ∫ t in Ioo a b, p.val.2 t (q.val.1 t) := by
  have hi := energy_integration_by_parts T a b hab p q a b
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  rw [ha, hb] at hi
  simp only [inner_zero_right, sub_zero] at hi
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_add (dualPair_integrable p.val.2 q.val.1)
      (dualPair_integrable q.val.2 p.val.1)] at hi
  exact (eq_neg_of_add_eq_zero_left hi).symm

/-- Integration by parts against the entire public test class. The energy
path may have a genuinely dual-valued derivative; only the test derivative is
represented in spatial L². Compact time support removes both trace terms. -/
theorem publicTest_energy_ibp
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {s a b : ℝ} (hab : a < b) {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)))
    (hT : T.inclusion =
      (LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D).comp Q)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s (Ioo a b) D φ φt)
    (v : Lp V 2 (volume.restrict (Ioo a b)))
    (hv : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (Q (v t) : Space d → ℝ) =ᵐ[volume] (fun x => φ (t, x)))
    (p : energyTimeSubmodule T a b) (u : SpaceTime d → ℝ)
    (hu : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (T.inclusion (p.val.1 t) : Space d → ℝ)
        =ᵐ[volume.restrict D] (fun x => u (t, x))) :
    -(∫ t in Ioo a b, ∫ x in D, u (t, x) * φt (t, x)) =
      ∫ t in Ioo a b, p.val.2 t (v t) := by
  obtain ⟨k, g, hk, hg, hdv⟩ := publicTest_energyTimeDerivative T Q hT hφ v hv
  let q : energyTimeSubmodule T a b := ⟨(v, g), hdv⟩
  have hq := energyTraceRep_spec T a b hab q
  generalize hdef : energyTraceRep T a b hab q = h at hq
  have hqrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => φ (t, x)) := by
    filter_upwards [hq.2, hv] with t ht hv
    rw [ht, hT]
    exact (LpToLpRestrictCLM_coeFn ℝ D (Q (v t))).trans
      (hv.filter_mono (ae_mono Measure.restrict_le_self))
  have hz := publicTest_zero_endpointTrace hab hφ _ hq.1 hqrep
  have hza : energyTraceRep T a b hab q a = 0 := by rw [hdef]; exact hz.1
  have hzb : energyTraceRep T a b hab q b = 0 := by rw [hdef]; exact hz.2
  have hi := energy_ibp_zero_trace T hab p q hza hzb
  change -(∫ t in Ioo a b, g t (p.val.1 t)) = ∫ t in Ioo a b, p.val.2 t (v t) at hi
  have heq : (∫ t in Ioo a b, g t (p.val.1 t)) =
      ∫ t in Ioo a b, ∫ x in D, u (t, x) * φt (t, x) := by
    apply integral_congr_ae
    filter_upwards [hg, hk, hu] with t hg hk hu
    rw [hg, HilbertTriple.pivot_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hk, hu] with x hk hu
    change inner ℝ (k t x) ((T.inclusion (p.val.1 t)) x) = _
    simp only [RCLike.inner_apply, conj_trivial, hk, hu]
  rw [heq] at hi
  exact hi

/-- A spacetime L² function on a measurable domain has domain-L² Bochner
sections. No choice of values outside the domain or on exceptional slices is
imposed on the original source. -/
theorem spacetimeL2_domainSections {d : ℕ} {I : Set ℝ} {D : Set (Space d)}
    (hD : MeasurableSet D) {f : SpaceTime d → ℝ}
    (hf : MemLp f 2 (volume.restrict (I ×ˢ D))) :
    ∃ k : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I,
        (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => f (t, x)) := by
  let f₀ := (univ ×ˢ D).indicator f
  have hf₀ : MemLp f₀ 2 (volume.restrict (I ×ˢ univ)) := by
    apply (memLp_indicator_iff_restrict (MeasurableSet.univ.prod hD).nullMeasurableSet).mpr
    simpa only [Measure.restrict_restrict (MeasurableSet.univ.prod hD),
      prod_inter_prod, univ_inter, inter_univ] using hf
  let ψ := hf₀.aestronglyMeasurable.mk f₀
  have hψ := hf₀.aestronglyMeasurable.measurable_mk
  have he := hf₀.aestronglyMeasurable.ae_eq_mk
  have hψL2 := hf₀.ae_eq he
  have hsec := memLp_spatialL2Section I ψ hψ hψL2
  let R := LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D
  let k := R.compLp (hsec.toLp _)
  have hψf : ψ =ᵐ[volume.restrict (I ×ˢ D)] f := by
    have hle : (volume : Measure (SpaceTime d)).restrict (I ×ˢ D) ≤
        volume.restrict (I ×ˢ univ) :=
      Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl
    have hmem : ∀ᵐ z ∂volume.restrict (I ×ˢ D), z ∈ univ ×ˢ D :=
      (ae_restrict_mem (MeasurableSet.univ.prod hD)).filter_mono
        (ae_mono (Measure.restrict_mono (prod_mono_left (subset_univ I)) le_rfl))
    filter_upwards [he.filter_mono (ae_mono hle), hmem] with z hz hm
    exact hz.symm.trans (indicator_of_mem hm f)
  refine ⟨k, ?_⟩
  filter_upwards [R.coeFn_compLp (hsec.toLp _), hsec.coeFn_toLp,
    ae_spatialL2Section_rep I ψ hψ hψL2,
    ae_slices_of_ae_spacetime_restrict hψf] with t hk ht hr he
  rw [hk, ht]
  exact (LpToLpRestrictCLM_coeFn ℝ D (spatialL2Section ψ t)).trans
    ((hr.filter_mono (ae_mono Measure.restrict_le_self)).trans he)

/-- An actual L² spacetime source defines L² dual forcing by the Hilbert
pivot, with a single null set valid for every energy vector. -/
theorem spacetimeL2_pivotForcing
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {I : Set ℝ} {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (hD : MeasurableSet D) {f : SpaceTime d → ℝ}
    (hf : MemLp f 2 (volume.restrict (I ×ˢ D))) :
    ∃ F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I, ∀ v : V,
        F t v = ∫ x in D, f (t, x) * (T.inclusion v) x := by
  obtain ⟨k, hk⟩ := spacetimeL2_domainSections hD hf
  let F := T.pivotCLM.compLp k
  refine ⟨F, ?_⟩
  filter_upwards [T.pivotCLM.coeFn_compLp k, hk] with t ht hk v
  have hp := congrArg (fun L : V →L[ℝ] ℝ => L v) ht
  change F t v = inner ℝ (k t) (T.inclusion v) at hp
  rw [hp, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hk] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- The a.e. variational equation extends to every public test. Its source is
an actual function represented by dual forcing; the solution derivative stays
dual-valued. Integrability of the form density follows from the equation. -/
theorem publicTest_variational_identity
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {s a b : ℝ} (hab : a < b) {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)))
    (hT : T.inclusion =
      (LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D).comp Q)
    (K : Kernel d) (p : energyTimeSubmodule T a b)
    (F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (u f : SpaceTime d → ℝ)
    (hu : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (Q (p.val.1 t) : Space d → ℝ) =ᵐ[volume] (fun x => u (t, x)))
    (hF : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ w : V,
      F t w = ∫ x in D, f (t, x) * (T.inclusion w) x)
    (heq : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ w : V,
      p.val.2 t w + energyForm K t (Q (p.val.1 t)) (Q w) = F t w)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s (Ioo a b) D φ φt)
    (v : Lp V 2 (volume.restrict (Ioo a b)))
    (hv : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (Q (v t) : Space d → ℝ) =ᵐ[volume] (fun x => φ (t, x))) :
    Integrable (fun t => energyForm K t (fun x => u (t, x))
      (fun x => φ (t, x))) (volume.restrict (Ioo a b)) ∧
    -(∫ t in Ioo a b, ∫ x in D, u (t, x) * φt (t, x)) +
      (∫ t in Ioo a b, energyForm K t (fun x => u (t, x))
        (fun x => φ (t, x))) =
      ∫ t in Ioo a b, ∫ x in D, f (t, x) * φ (t, x) := by
  have huD : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (T.inclusion (p.val.1 t) : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => u (t, x)) := by
    filter_upwards [hu] with t ht
    rw [hT]
    exact (LpToLpRestrictCLM_coeFn ℝ D (Q (p.val.1 t))).trans
      (ht.filter_mono (ae_mono Measure.restrict_le_self))
  have hi := publicTest_energy_ibp hab T Q hT hφ v hv p u huD
  have hform : (fun t => energyForm K t (fun x => u (t, x))
      (fun x => φ (t, x))) =ᵐ[volume.restrict (Ioo a b)]
        (fun t => F t (v t) - p.val.2 t (v t)) := by
    filter_upwards [heq, hu, hv] with t he hu hv
    have h := he (v t)
    rw [energyForm_congr_ae K t hu hv] at h
    linarith only [h]
  have hsource : (fun t => F t (v t)) =ᵐ[volume.restrict (Ioo a b)]
      (fun t => ∫ x in D, f (t, x) * φ (t, x)) := by
    filter_upwards [hF, hv] with t hF hv
    rw [hF (v t)]
    have hvD : (T.inclusion (v t) : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => φ (t, x)) := by
      rw [hT]
      exact (LpToLpRestrictCLM_coeFn ℝ D (Q (v t))).trans
        (hv.filter_mono (ae_mono Measure.restrict_le_self))
    apply integral_congr_ae
    filter_upwards [hvD] with x hx
    rw [hx]
  have hFi := dualPair_integrable F v
  have hgi := dualPair_integrable p.val.2 v
  refine ⟨(hFi.sub hgi).congr hform.symm, ?_⟩
  rw [hi, integral_congr_ae hform, integral_sub hFi hgi,
    ← integral_congr_ae hsource]
  ring

/-- A zero-exterior energy solution with an actual L² function source satisfies
the entire public weak-solution predicate, including every absolute pairing.
The selected representative retains all sections of the supplied continuous
trace, so subsequent initial-trace statements need no a.e. transport. -/
theorem energySolution_isWeakSolution {d : ℕ} {s Λ a b : ℝ}
    (hs : 0 ≤ (d : ℝ) + 2 * s) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
    (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
    (K : Kernel d) (_hΛ : 0 ≤ Λ)
    (_hKm : Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
    (_hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (p : energyTimeSubmodule T a b)
    (F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (f : SpaceTime d → ℝ) (_hf : MemLp f 2 (volume.restrict (Ioo a b ×ˢ D)))
    (_hF : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ w : HsZero d s D,
      F t w = ∫ x in D, f (t, x) * (T.inclusion w) x)
    (_heq : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ w : HsZero d s D,
      p.val.2 t w + energyForm K t (Hs.toL2 s (p.val.1 t : Hs d s))
        (Hs.toL2 s (w : Hs d s)) = F t w)
    (h : ℝ → Lp ℝ 2 (volume.restrict D)) (_hh : ContinuousOn h (Icc a b))
    (_hae : h =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (p.val.1 t))),
    ∃ u : SpaceTime d → ℝ, IsWeakSolution s K (Ioo a b) D u f ∧
      (∀ t x, x ∉ D → u (t, x) = 0) ∧
      (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = h t) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT K hΛ hKm hK p F f hf hF heq h hh hae
  have hae' : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D (p.val.1 t)) := by
    simpa only [hT, HsZero.toL2DomainCLM_apply] using hae
  obtain ⟨u, hum, hu0, hsec, hrep, _, huE, hinf, htwo, _, htail⟩ :=
    energyRepresentative_zeroExterior hs D hD.measurableSet hbD p.val.1
      (Lp.memLp _) h hh hae'
  refine ⟨u, ?_, hu0, hsec⟩
  have hwHs : MemLp (fun t => (p.val.1 t : Hs d s)) 2 (volume.restrict (Ioo a b)) :=
    (Lp.memLp p.val.1).of_le
      (continuous_subtypeVal.comp_aestronglyMeasurable (Lp.memLp p.val.1).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ => le_rfl)
  have huL2 : MemLp u 2 (volume.restrict (Ioo a b ×ˢ univ)) :=
    (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2
      (energyRepresentative_integratedEnergy
      (fun t => (p.val.1 t : Hs d s)) hwHs u hum hrep).1
  have huD : MemLp u 2 (volume.restrict (Ioo a b ×ˢ D)) :=
    huL2.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)
  refine ⟨isOpen_Ioo, hD, hbD, hum, hf.aestronglyMeasurable, hinf, htwo,
    ⟨univ, isOpen_univ, subset_univ _, ?_⟩, htail, ?_⟩
  · exact lt_of_le_of_lt (lintegral_mono fun t =>
      fractionalEnergy_mono s (fun x => u (t, x)) (subset_univ D) Subset.rfl) huE
  · intro φ φt hφ
    obtain ⟨v, hv⟩ := publicTest_energyPath hφ
    have hpair := publicTest_l2Pair_integrable huD hf hφ
    have hfull := publicTest_fullPair_integrable hΛ hKm hK hum huE hφ
    let Q := (Hs.toL2CLM (d := d) s).comp (HsZero d s D).subtypeL
    have hcompat : T.inclusion =
        (LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D).comp Q := hT
    have huQ : ∀ᵐ t ∂volume.restrict (Ioo a b),
        (Q (p.val.1 t) : Space d → ℝ) =ᵐ[volume] (fun x => u (t, x)) := by
      filter_upwards [hrep] with t ht
      exact ht.symm
    exact ⟨hpair.1, hpair.2, hfull,
      (publicTest_variational_identity hab T Q hcompat K p F u f huQ hF heq hφ v hv).2⟩

open scoped ContDiff in
private theorem parabolic_exists_open
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    {a b : ℝ} (hab : a < b)
    (F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) (h₀ : H) :
    ∃ (p : energyTimeSubmodule T a b) (h : ℝ → H),
      (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : V,
        p.val.2 t v + A.form t (p.val.1 t) v = F t v) ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (p.val.1 t)) ∧ h a = h₀ := by
  have hex : ∀ F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b),
      ∃ (w : Lp V 2 (timeAverageMeasure a b))
        (g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h : ℝ → H),
        (∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo a b →
          ∀ v : V, -(∫ t, deriv η t * T.pivot (T.inclusion (w t)) v
            ∂timeAverageMeasure a b) = ∫ t, η t * g t v ∂timeAverageMeasure a b) ∧
        (∀ᵐ t ∂timeAverageMeasure a b, ∀ v : V, g t v + A.form t (w t) v = F t v) ∧
        ContinuousOn h (Icc a b) ∧
        h =ᵐ[timeAverageMeasure a b] (fun t => T.inclusion (w t)) ∧ h a = h₀ := by
    intro F
    obtain ⟨w, g, h, hs⟩ := garding_parabolic_exists T A hab F h₀
    exact ⟨w, g, h, hs.1, hs.equation_ae, hs.2.2⟩
  rw [timeAverageMeasure_eq_open a b] at hex
  obtain ⟨w, g, h, hd, heq, hh, hae, hi⟩ := hex F
  exact ⟨⟨(w, g), hd⟩, h, heq, hh, hae, hi⟩

/-- Bounded-open Dirichlet existence for actual L² spacetime sources, in the
entire public test class. The source is first converted to pivot forcing, then
the variational solver and the public bridge construct the same zero-exterior
representative with the prescribed continuous domain-L² trace. -/
theorem l2Source_weakSolution_exists {d : ℕ} (hd : 0 < d)
    {s «λ» Λ a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (f : SpaceTime d → ℝ) (hf : MemLp f 2 (volume.restrict (Ioo a b ×ˢ D)))
    (h₀ : Lp ℝ 2 (volume.restrict D)) :
    ∃ (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume.restrict D)),
      IsWeakSolution s K (Ioo a b) D u f ∧
      (∀ t x, x ∉ D → u (t, x) = 0) ∧
      ContinuousOn h (Icc a b) ∧ h a = h₀ ∧
      (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = h t) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  generalize hTeq : energyTriple hd s hs0 hs1 D hD = T
  have hT : T.inclusion = HsZero.toL2DomainCLM s D := by rw [← hTeq]; rfl
  let A : MeasurableEnergyForm T :=
    hTeq ▸ kernelEnergyForm hd hs0 hs1 D hD hbD hK hlambda hΛ
  have hA : ∀ t v w, A.form t v w =
      energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) := by
    subst T
    exact kernelEnergyForm_apply hd hs0 hs1 D hD hbD hK hlambda hΛ
  obtain ⟨F, hF⟩ := spacetimeL2_pivotForcing T hD.measurableSet hf
  obtain ⟨p, h, heq, hh, hae, hi⟩ := parabolic_exists_open T A hab F h₀
  have heq' : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ w : HsZero d s D,
      p.val.2 t w + energyForm K t (Hs.toL2 s (p.val.1 t : Hs d s))
        (Hs.toL2 s (w : Hs d s)) = F t w := by
    simpa only [hA] using heq
  obtain ⟨u, hu, hu0, hsec⟩ := energySolution_isWeakSolution (by positivity) hab D hD hbD
    T hT K (le_trans hlambda.le hΛ) hK.1 (fun t x y hxy => (hK.2.2 t x y hxy).2)
    p F f hf hF heq' h hh hae
  exact ⟨u, h, hu, hu0, hh, hi, hsec⟩

/-- Public tests have finite global L∞L² and L²L² norms. The first bound
comes from the constructed continuous pivot trace, not from an extra test
hypothesis. Zero exterior values transport the domain norm to the full space. -/
theorem publicTest_mixedNorms {d : ℕ} (hd : 0 < d) {s a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    {D : Set (Space d)} (hD : IsOpen D)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s (Ioo a b) D φ φt) :
    mixedLpNorm ∞ 2 (Ioo a b) univ φ < ∞ ∧
      mixedLpNorm 2 2 (Ioo a b) univ φ < ∞ := by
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
  have hm : AEStronglyMeasurable h (volume.restrict (Ioo a b)) :=
    hc.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.exists_norm_le
  have hbnd : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖h t‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC (h t) (mem_image_of_mem h (Ioo_subset_Icc_self ht))
  have hn (q : ℝ≥0∞) : mixedLpNorm q 2 (Ioo a b) D φ =
      eLpNorm h q (volume.restrict (Ioo a b)) := by
    calc
      _ = eLpNorm (fun t => ‖h t‖ₑ) q (volume.restrict (Ioo a b)) := by
        apply eLpNorm_congr_ae
        filter_upwards [hrep] with t ht
        rw [← eLpNorm_congr_ae ht, ← Lp.eNorm_def]
      _ = _ := eLpNorm_congr_eNorm_ae hm.eNorm.aestronglyMeasurable hm
        (Filter.Eventually.of_forall fun _ => by simp)
  rw [mixedLpNorm_univ_eq_of_zero_exterior ∞ 2 _ D hD.measurableSet φ hφ.2.1,
    mixedLpNorm_univ_eq_of_zero_exterior 2 2 _ D hD.measurableSet φ hφ.2.1,
    hn ∞, hn 2]
  exact ⟨(MemLp.of_bound hm C hbnd (p := ∞)).eLpNorm_lt_top,
    (MemLp.of_bound hm C hbnd (p := 2)).eLpNorm_lt_top⟩

/-- Every public test pairs absolutely with a source in the full strict
mixed class, including infinite exponents. The scaled absorption estimate
retains the original source norm. Only the test has an energy derivative. -/
theorem publicTest_mixedPair_bound {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), IsOpen D → D ⊆ Metric.ball x₀ R →
      ∀ (f φ φt : SpaceTime d → ℝ),
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      Measurable f → mixedLpNorm q r I D f < ∞ →
      IsWeakTestFunction s I D φ φt →
      Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
      |∫ z in I ×ˢ D, f z * φ z| ≤
        ε * ((mixedLpNorm ∞ 2 I univ φ).toReal ^ 2 +
          (∫⁻ t in I, fractionalEnergy s univ univ (fun x => φ (t, x))).toReal) +
        C * R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) * (mixedLpNorm q r I D f).toReal ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := parabolic_forcing_pairing s hs hd q q' r r' hforcing ε hε
  refine ⟨C, hC, ?_⟩
  intro R hR t₀ x₀ D hD hDB f φ φt I hf hfN hφ
  have hd0 : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith [hs.1])
  have hab : t₀ - R ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have hA := (publicTest_mixedNorms hd0 hs.1 hs.2 hab hD hφ).1
  let hm := hφ.1.1.aestronglyMeasurable
  let Φ := hm.mk φ
  have hΦ : Measurable Φ := hm.measurable_mk
  have he : φ =ᵐ[volume.restrict (I ×ˢ univ)] Φ := hm.ae_eq_mk
  have heD := he.filter_mono (ae_mono
    (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl))
  have hN := mixedLpNorm_congr_ae ∞ 2 I univ he
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => φ (t, x)) =ᵐ[volume] (fun x => Φ (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict he
  have hE : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => φ (t, x))) =
      ∫⁻ t in I, fractionalEnergy s univ univ (fun x => Φ (t, x)) := by
    apply lintegral_congr_ae
    filter_upwards [hslices] with t ht
    exact fractionalEnergy_congr_ae s univ univ ht
  obtain ⟨hi, hb⟩ := hbound R hR t₀ x₀ D hDB f Φ hf hΦ hfN
    (hN ▸ hA) (hE ▸ hφ.2.2.2.2)
  have hp : (fun z => f z * φ z) =ᵐ[volume.restrict (I ×ˢ D)]
      (fun z => f z * Φ z) := by
    filter_upwards [heD] with z hz
    rw [hz]
  refine ⟨hi.congr hp.symm, ?_⟩
  rw [integral_congr_ae hp, hN, hE]
  exact hb

/-- Bounded measurable approximations of a function source. These are used
through dominated pairings; no density assertion in an L∞ norm is made. -/
def boundedSourceApprox {d : ℕ} (f : SpaceTime d → ℝ) (n : ℕ)
    (z : SpaceTime d) : ℝ := if ‖f z‖ ≤ (n : ℝ) then f z else 0

/-- Each source truncation is measurable, bounded and spacetime L² on
bounded cylinders, even when the original source is not spacetime L². -/
theorem boundedSourceApprox_memLp {d : ℕ} {a b : ℝ}
    {D : Set (Space d)} (hD : Bornology.IsBounded D)
    (f : SpaceTime d → ℝ) (hf : Measurable f) (n : ℕ) :
    Measurable (boundedSourceApprox f n) ∧
      (∀ z, ‖boundedSourceApprox f n z‖ ≤ (n : ℝ)) ∧
      MemLp (boundedSourceApprox f n) 2 (volume.restrict (Ioo a b ×ˢ D)) := by
  have hm : Measurable (boundedSourceApprox f n) :=
    hf.ite (isClosed_Iic.measurableSet.preimage hf.norm) measurable_const
  have hb : ∀ z, ‖boundedSourceApprox f n z‖ ≤ (n : ℝ) := by
    intro z
    by_cases hz : ‖f z‖ ≤ (n : ℝ)
    · simpa only [boundedSourceApprox, ite_eq_left hz] using hz
    · simp only [boundedSourceApprox, ite_eq_right hz, norm_zero, Nat.cast_nonneg]
  let : IsFiniteMeasure (volume.restrict (Ioo a b ×ˢ D)) :=
    isFiniteMeasure_restrict.mpr
      (((isCompact_Icc.isBounded.subset Ioo_subset_Icc_self).prod hD).measure_lt_top.ne)
  exact ⟨hm, hb, MemLp.of_bound hm.aestronglyMeasurable n
    (Filter.Eventually.of_forall hb)⟩

/-- A strict mixed source admits a single sequence of bounded L² sources
whose pairings converge for EVERY public test. Domination by the original
integrable source-test product handles infinite exponents as well. No time
regularity or dual-valued derivative of a prospective solution is assumed. -/
theorem publicTest_mixedSource_approximation {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (D : Set (Space d)) (hD : IsOpen D) (hDB : D ⊆ Metric.ball x₀ R)
    (f : SpaceTime d → ℝ) (hf : Measurable f)
    (hfN : mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀) D f < ∞) :
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    (∀ n, Measurable (boundedSourceApprox f n) ∧
      (∀ z, ‖boundedSourceApprox f n z‖ ≤ (n : ℝ)) ∧
      MemLp (boundedSourceApprox f n) 2 (volume.restrict (I ×ˢ D))) ∧
    ∀ φ φt, IsWeakTestFunction s I D φ φt →
      Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
      (∀ n, Integrable (fun z => boundedSourceApprox f n z * φ z)
        (volume.restrict (I ×ˢ D))) ∧
      Filter.Tendsto (fun n => ∫ z in I ×ˢ D, boundedSourceApprox f n z * φ z)
        Filter.atTop (nhds (∫ z in I ×ˢ D, f z * φ z)) := by
  intro I
  have happrox := boundedSourceApprox_memLp (Metric.isBounded_ball.subset hDB) f hf
    (a := t₀ - R ^ (2 * s)) (b := t₀)
  refine ⟨happrox, ?_⟩
  intro φ φt hφ
  obtain ⟨C, _, hbound⟩ := publicTest_mixedPair_bound hs hd q q' r r' hforcing 1 zero_lt_one
  have hi := (hbound R hR t₀ x₀ D hD hDB f φ φt hf hfN hφ).1
  have hφm : AEStronglyMeasurable φ (volume.restrict (I ×ˢ D)) :=
    hφ.1.1.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun z => boundedSourceApprox f n z * φ z) (volume.restrict (I ×ˢ D)) :=
    (happrox n).1.aestronglyMeasurable.mul hφm
  have hb (n : ℕ) : ∀ᵐ z ∂volume.restrict (I ×ˢ D),
      ‖boundedSourceApprox f n z * φ z‖ ≤ ‖f z * φ z‖ := by
    filter_upwards [] with z
    by_cases hz : ‖f z‖ ≤ (n : ℝ)
    · simp only [boundedSourceApprox, ite_eq_left hz, le_refl]
    · simp only [boundedSourceApprox, ite_eq_right hz, zero_mul, norm_zero, norm_nonneg]
  refine ⟨hi, (fun n => hi.norm.mono' (hm n) (hb n)), ?_⟩
  apply tendsto_integral_of_dominated_convergence (fun z => ‖f z * φ z‖) hm hi.norm hb
  filter_upwards [] with z
  have he : ∀ᶠ n : ℕ in Filter.atTop, ‖f z‖ ≤ (n : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖f z‖
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    exact hN.trans (by exact_mod_cast hn)
  apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x := f z * φ z))
  filter_upwards [he] with n hn
  simp only [boundedSourceApprox, ite_eq_left hn]

open scoped ContDiff in
/-- A public test admits a compact time cutoff preserving its actual energy
path and its H-valued derivative. The extra product-rule term vanishes in V,
so localization of regularizations has the original test as its limit. -/
theorem publicTest_energy_cutoff
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d : ℕ} {s a b : ℝ}
    {D : Set (Space d)} {φ φt : SpaceTime d → ℝ}
    (hφ : IsWeakTestFunction s (Ioo a b) D φ φt)
    (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d))) (hQ : Function.Injective Q)
    (v : ℝ → V)
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (hv : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (Q (v t) : Space d → ℝ) =ᵐ[volume] (fun x => φ (t, x)))
    (hk : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φt (t, x))) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ioo a b ∧ (∀ t, χ t ∈ Icc 0 1) ∧
      (∀ z, χ z.1 * φ z = φ z) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        χ t • v t = v t ∧ χ t • k t = k t ∧ deriv χ t • v t = 0) := by
  obtain ⟨χ, hχ, hχrange, hχc, hχs, O, hO, hφO, hχO⟩ :=
    IsWeakTestFunction.exists_smooth_time_cutoff s (Ioo a b) D φ φt isOpen_Ioo hφ
  have hval : ∀ z, χ z.1 * φ z = φ z := by
    intro z
    by_cases hz : φ z = 0
    · simp [hz]
    · simp [hχO z.1 (hφO z hz)]
  have hder : ∀ z, deriv χ z.1 * φ z = 0 := by
    intro z
    by_cases hz : φ z = 0
    · simp [hz]
    · have he : χ =ᶠ[nhds z.1] (fun _ => (1 : ℝ)) :=
        Filter.mem_of_superset (hO.mem_nhds (hφO z hz)) (fun t ht => hχO t ht)
      rw [he.deriv_eq]
      simp
  have hkt := HasWeakTimeDerivative.unique (Ioo a b) isOpen_Ioo φ φt
    (fun z => χ z.1 * φt z) hφ.1
    (HasWeakTimeDerivative.cutoff_on_support (Ioo a b) φ φt hφ.1
      χ hχ hχrange O hO hφO hχO)
  have hkt' : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (fun x => φt (t, x)) =ᵐ[volume] (fun x => χ t * φt (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hkt
  refine ⟨χ, hχ, hχc, hχs, fun t => hχrange ⟨t, rfl⟩, hval, ?_⟩
  filter_upwards [hv, hk, hkt'] with t hvt hkt het
  refine ⟨?_, ?_, ?_⟩
  · apply hQ
    rw [map_smul]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (χ t) (Q (v t)), hvt] with x hx hvx
    simpa only [Pi.smul_apply, smul_eq_mul, hvx] using hx.trans (by
      simpa only [Pi.smul_apply, smul_eq_mul, hvx] using hval (t, x))
  · apply Lp.ext
    filter_upwards [Lp.coeFn_smul (χ t) (k t), hkt,
      het.filter_mono (ae_mono Measure.restrict_le_self)] with x hx hkx he
    simpa only [hkx] using hx.trans (by
      simpa only [Pi.smul_apply, smul_eq_mul, hkx] using he.symm)
  · apply hQ
    rw [map_smul, map_zero]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (deriv χ t) (Q (v t)), hvt,
      Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure (Space d)))]
      with x hx hvx hz
    exact hx.trans (by
      simpa only [Pi.smul_apply, smul_eq_mul, hvx] using
        (hder (t, x)).trans hz.symm)

open scoped ContDiff in
/-- Every represented public test admits smooth compact-time V approximations
converging on the whole real axis to its zero extension, together with their
actual H-valued derivatives. No stronger derivative hypothesis is imposed on
solutions. This supplies the time step before finite tensor diagonalization. -/
theorem publicTest_compact_H1_approximation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)} (hab : a < b)
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)))
    (hT : T.inclusion =
      (LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D).comp Q)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s (Ioo a b) D φ φt)
    (v : Lp V 2 (volume.restrict (Ioo a b)))
    (hv : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (Q (v t) : Space d → ℝ) =ᵐ[volume] (fun x => φ (t, x))) :
    ∃ (k : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)))
      (W : ℕ → ℝ → V),
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φt (t, x))) ∧
      (∀ n, ContDiff ℝ ∞ (W n) ∧ HasCompactSupport (W n) ∧
        tsupport (W n) ⊆ Ioo a b) ∧
      (∀ n t, HasDerivAt (fun τ => T.inclusion (W n τ))
        (T.inclusion (deriv (W n) t)) t) ∧
      Filter.Tendsto (fun n =>
        (∫ t, ‖W n t - (Ioo a b).indicator (v : ℝ → V) t‖ ^ 2) +
        ∫ t, ‖T.inclusion (deriv (W n) t) -
          (Ioo a b).indicator (k : ℝ → Lp ℝ 2 (volume.restrict D)) t‖ ^ 2)
        Filter.atTop (nhds (0 : ℝ)) := by
  classical
  obtain ⟨k, g, hk, hg, hw⟩ := publicTest_energyTimeDerivative T Q hT hφ v hv
  obtain ⟨U, K, hsm, hder, hlim⟩ :=
    energyTime_pivotDerivative_mollification T hab v g k hw hg
  have hQ : Function.Injective Q := by
    intro x y he
    apply T.inclusion_injective
    rw [hT]
    exact congrArg (LpToLpRestrictCLM (Space d) ℝ ℝ
      (volume : Measure (Space d)) 2 D) he
  obtain ⟨χ, hχ, hχc, hχs, hχb, _, hfix⟩ :=
    publicTest_energy_cutoff hφ Q hQ v k hv hk
  let W : ℕ → ℝ → V := fun n t => χ t • U n t
  have hW (n) : ContDiff ℝ ∞ (W n) := hχ.smul (hsm n).1
  have hWs (n) : tsupport (W n) ⊆ tsupport χ := tsupport_smul_subset_left _ _
  have hWd (n t) : HasDerivAt (fun τ => T.inclusion (W n τ))
      (T.inclusion (deriv (W n) t)) t :=
    T.inclusion.hasFDerivAt.comp_hasDerivAt t
      ((hW n).differentiable (by simp)).differentiableAt.hasDerivAt
  have hglobal := smoothPath_localized_derivative T.inclusion hab U K
    (fun n => (hsm n).1) hder χ hχ hχc hχs
  have hloc := localizedPath_L2_convergence T.inclusion (volume.restrict (Ioo a b))
    U K v k (fun n => (hsm n).2.2.1) (fun n => (hsm n).2.2.2)
    (Lp.memLp v) (Lp.memLp k) χ hχ hχc
    (fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hχb t).1]; exact (hχb t).2)
    hfix hlim
  have hloc' : Filter.Tendsto (fun n => (∫ t in Ioo a b, ‖W n t - v t‖ ^ 2) +
      ∫ t in Ioo a b, ‖T.inclusion (deriv (W n) t) - k t‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ)) := by
    apply hloc.congr'
    filter_upwards [hglobal] with n hn
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    rw [(hWd n t).unique (hn t)]
  refine ⟨k, W, hk, fun n => ⟨hW n,
    hχc.mono' ((subset_tsupport _).trans (hWs n)), (hWs n).trans hχs⟩, hWd, ?_⟩
  have heq (n) :
      (∫ t in Ioo a b, ‖W n t - v t‖ ^ 2) +
        (∫ t in Ioo a b, ‖T.inclusion (deriv (W n) t) - k t‖ ^ 2) =
      (∫ t, ‖W n t - (Ioo a b).indicator (v : ℝ → V) t‖ ^ 2) +
        ∫ t, ‖T.inclusion (deriv (W n) t) -
          (Ioo a b).indicator (k : ℝ → Lp ℝ 2 (volume.restrict D)) t‖ ^ 2 := by
    have hout (t) (ht : t ∉ Ioo a b) : t ∉ tsupport (W n) :=
      fun h => ht (hχs (hWs n h))
    congr 1
    · calc
        _ = ∫ t in Ioo a b, ‖W n t - (Ioo a b).indicator (v : ℝ → V) t‖ ^ 2 := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro t ht
          simp only [indicator_of_mem ht]
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
          simp [image_eq_zero_of_notMem_tsupport (hout t ht), indicator_of_notMem ht])
    · calc
        _ = ∫ t in Ioo a b, ‖T.inclusion (deriv (W n) t) -
            (Ioo a b).indicator (k : ℝ → Lp ℝ 2 (volume.restrict D)) t‖ ^ 2 := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro t ht
          simp only [indicator_of_mem ht]
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
          simp [deriv_of_notMem_tsupport (hout t ht), indicator_of_notMem ht])
  simpa only [heq] using hloc'

open scoped ContDiff in
/-- Every public test has a single sequence of compact-time finite tensors
converging to its zero extension in L²(V), with derivatives converging to the
represented public derivative in L²(H). -/
theorem publicTest_finiteTensor_approximation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)} (hab : a < b)
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)))
    (hT : T.inclusion =
      (LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D).comp Q)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s (Ioo a b) D φ φt)
    (v : Lp V 2 (volume.restrict (Ioo a b)))
    (hv : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (Q (v t) : Space d → ℝ) =ᵐ[volume] (fun x => φ (t, x))) :
    ∃ (k : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)))
      (N : ℕ → ℕ) (w : (n : ℕ) → Fin (N n) → V)
      (η : (n : ℕ) → Fin (N n) → ℝ → ℝ),
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φt (t, x))) ∧
      (∀ n i, ContDiff ℝ ∞ (η n i) ∧ HasCompactSupport (η n i) ∧
        tsupport (η n i) ⊆ Ioo a b) ∧
      (∀ n t, HasDerivAt (fun τ => T.inclusion (∑ i, η n i τ • w n i))
        (T.inclusion (∑ i, deriv (η n i) t • w n i)) t) ∧
      Filter.Tendsto (fun n =>
        (∫ t, ‖(∑ i, η n i t • w n i) - (Ioo a b).indicator (v : ℝ → V) t‖ ^ 2) +
        ∫ t, ‖T.inclusion (∑ i, deriv (η n i) t • w n i) -
          (Ioo a b).indicator (k : ℝ → Lp ℝ 2 (volume.restrict D)) t‖ ^ 2)
        Filter.atTop (nhds (0 : ℝ)) := by
  obtain ⟨k, U, hk, hU, _, hlim⟩ :=
    publicTest_compact_H1_approximation hab T Q hT hφ v hv
  obtain ⟨N, w, η, hη, hdη, happrox⟩ :=
    compactSmoothSequence_finiteTensor_approximation T.inclusion U hU
      ((Ioo a b).indicator (v : ℝ → V))
      ((Ioo a b).indicator (k : ℝ → Lp ℝ 2 (volume.restrict D)))
      ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr (Lp.memLp v))
      ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr (Lp.memLp k)) hlim
  exact ⟨k, N, w, η, hk, hη, fun n t =>
    T.inclusion.hasFDerivAt.comp_hasDerivAt t (hdη n t), happrox⟩

private theorem integratedEnergy_of_memLp_gagliardo {d : ℕ} (s : ℝ) (I : Set ℝ)
    (u : SpaceTime d → ℝ)
    (hG : MemLp (fun z : ℝ × Space d × Space d =>
      gagliardoDifference s (fun x => u (z.1, x)) z.2) 2
      (volume.restrict (I ×ˢ univ))) :
    (∫⁻ t in I, fractionalEnergy s univ univ (fun x => u (t, x))) < ∞ := by
  have hf := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    hG.aestronglyMeasurable).mp hG.eLpNorm_lt_top
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hf
  have heq : (∫⁻ z : ℝ × Space d × Space d,
      ‖gagliardoDifference s (fun x => u (z.1, x)) z.2‖ₑ ^ (2 : ℕ)
        ∂volume.restrict (I ×ˢ univ)) =
      ∫⁻ t in I, fractionalEnergy s univ univ (fun x => u (t, x)) := by
    rw [triple_restrict_eq_prod]
    rw [lintegral_prod _ (by
      simpa only [triple_restrict_eq_prod] using hG.aestronglyMeasurable.eNorm.pow_const 2)]
    apply lintegral_congr
    intro t
    simp only [fractionalEnergy, compl_univ, prod_empty, sdiff_empty,
      univ_prod_univ, Measure.restrict_univ]
    apply lintegral_congr
    intro z
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
      sq_abs, gagliardoDifference_sq]
  exact heq ▸ hf

-- Finite sums through the concrete Hs quotient require extra elaboration heartbeats.
set_option maxHeartbeats 800000 in
-- The tensor test proof elaborates both the spatial and time approximation estimates.
open scoped ContDiff in
/-- Finite sums of compact smooth time tensors with arbitrary zero-exterior
energy vectors satisfy every clause of the public test definition. -/
theorem energyFiniteTensor_isWeakTestFunction
    {d : ℕ} {s : ℝ} {D : Set (Space d)} (hD : MeasurableSet D)
    (hbD : Bornology.IsBounded D) (I : Set ℝ) {N : ℕ}
    (w : Fin N → HsZero d s D) (η : Fin N → ℝ → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i) ∧ HasCompactSupport (η i) ∧ tsupport (η i) ⊆ I) :
    IsWeakTestFunction s I D
      (fun z => ∑ i, η i z.1 * energyTestRep (w i) z.2)
      (fun z => ∑ i, deriv (η i) z.1 * energyTestRep (w i) z.2) := by
  classical
  let f : Fin N → SpaceTime d → ℝ := fun i z => η i z.1 * energyTestRep (w i) z.2
  let g : Fin N → SpaceTime d → ℝ := fun i z => deriv (η i) z.1 * energyTestRep (w i) z.2
  have ht (i) : IsWeakTestFunction s I D (f i) (g i) :=
    energyTensor_isWeakTestFunction hD hbD I (w i) (η i)
      (hη i).1 (hη i).2.1 (hη i).2.2
  have hsum : MemLp (fun z => ∑ i, f i z) 2 (volume.restrict (I ×ˢ univ)) :=
    memLp_finsetSum _ (fun i _ => (ht i).1.1)
  have hsupp (l : Finset (Fin N)) : tsupport (fun z => ∑ i ∈ l, f i z) ⊆ I ×ˢ univ := by
    induction l using Finset.induction_on with
    | empty => simp
    | @insert i l hi ih =>
      simp only [Finset.sum_insert hi]
      exact (tsupport_add _ _).trans (union_subset (ht i).2.2.2.1 ih)
  refine ⟨⟨hsum, memLp_finsetSum _ (fun i _ => (ht i).1.2.1), ?_⟩, ?_, ?_,
    hsupp Finset.univ, ?_⟩
  · intro ρ hρ hρc hρI
    filter_upwards [ae_all_iff.mpr (fun i => (ht i).1.2.2 ρ hρ hρc hρI)] with x hx
    have hi (i) : Integrable (fun t => f i (t, x) * deriv ρ t) (volume.restrict I) := by
      apply Continuous.integrable_of_hasCompactSupport
      · change Continuous (fun t => η i t * energyTestRep (w i) x * deriv ρ t)
        exact (((hη i).1.continuous.mul continuous_const).mul
          (hρ.continuous_deriv (by simp)))
      · exact ((hη i).2.1.mul_right).mul_right
    have hj (i) : Integrable (fun t => g i (t, x) * ρ t) (volume.restrict I) := by
      apply Continuous.integrable_of_hasCompactSupport
      · change Continuous (fun t => deriv (η i) t * energyTestRep (w i) x * ρ t)
        exact ((((hη i).1.continuous_deriv (by simp)).mul continuous_const).mul hρ.continuous)
      · exact ((hη i).2.1.deriv.mul_right).mul_right
    change (∫ t in I, (∑ i, f i (t, x)) * deriv ρ t) =
      -(∫ t in I, (∑ i, g i (t, x)) * ρ t)
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hj i)]
    simp only [hx, Finset.sum_neg_distrib]
  · filter_upwards [ae_all_iff.mpr (fun i => (ht i).2.1)] with z hz
    change ∑ i, f i z = 0
    simp only [hz, Pi.zero_apply, Finset.sum_const_zero]
  · change HasCompactSupport (fun z => ∑ i, f i z)
    simpa only [Finset.sum_fn] using
      (HasCompactSupport.finset_sum (s := Finset.univ) (fun i _ => (ht i).2.2.1))
  · apply integratedEnergy_of_memLp_gagliardo s I (fun z => ∑ i, f i z)
    have hG : MemLp (fun z : ℝ × Space d × Space d =>
        ∑ i, gagliardoDifference s (fun x => f i (z.1, x)) z.2) 2
        (volume.restrict (I ×ˢ univ)) := memLp_finsetSum Finset.univ (fun i _ =>
      memLp_spacetime_gagliardo s I (f i) (ht i).1.1.aestronglyMeasurable (ht i).2.2.2.2)
    convert hG using 1
    ext z
    dsimp only [gagliardoDifference, f]
    rw [← Finset.sum_div, Finset.sum_sub_distrib]

/-- The pointwise finite tensor represents its finite sum in the energy space.
No choice of representatives is required to commute pointwise with addition. -/
theorem energyFiniteTensor_rep {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (hD : MeasurableSet D) {N : ℕ} (w : Fin N → HsZero d s D)
    (c : Fin N → ℝ) :
    (Hs.toL2 s ((∑ i, c i • w i : HsZero d s D) : Hs d s) : Space d → ℝ)
      =ᵐ[volume] (fun x => ∑ i, c i * energyTestRep (w i) x) := by
  classical
  let Q := (Hs.toL2CLM (d := d) s).comp (HsZero d s D).subtypeL
  change (Q (∑ i, c i • w i) : Space d → ℝ) =ᵐ[volume] _
  rw [_root_.map_sum]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => Q (c i • w i)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (Q (w i))),
    ae_all_iff.mpr (fun i => (energyTestRep_spec hD (w i)).1)] with x hx hc hw
  rw [hx]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, hc i]
  exact congrArg (fun y : ℝ => c i * y) (hw i).symm

/-- The integrated full energy of a represented path is controlled by its
actual L² energy-space norm. The bound is in ENNReal, before taking `toReal`. -/
theorem energyPath_integratedEnergy_le {d : ℕ} {s : ℝ} {I : Set ℝ}
    {D : Set (Space d)} (v : ℝ → HsZero d s D)
    (hv : MemLp v 2 (volume.restrict I)) (φ : SpaceTime d → ℝ)
    (hrep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => φ (t, x))) :
    (∫⁻ t in I, fractionalEnergy s univ univ (fun x => φ (t, x))) ≤
      ENNReal.ofReal (∫ t in I, ‖v t‖ ^ 2) := by
  have hi : Integrable (fun t => ‖v t‖ ^ 2) (volume.restrict I) :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have he : ENNReal.ofReal (∫ t in I, ‖v t‖ ^ 2) =
      ∫⁻ t in I, ENNReal.ofReal (‖v t‖ ^ 2) :=
    ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun t => sq_nonneg ‖v t‖)
  rw [he]
  apply lintegral_mono_ae
  filter_upwards [hrep] with t ht
  rw [← fractionalEnergy_congr_ae s univ univ ht]
  have hf := (Hs.memHs_rep s (v t : Hs d s)).2
  apply (ENNReal.toReal_le_toReal hf.ne ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (sq_nonneg _)]
  have hn := Hs.norm_sq_eq_energy s (v t : Hs d s)
  rw [Submodule.norm_coe] at hn
  nlinarith [sq_nonneg ‖Hs.toL2 s (v t : Hs d s)‖]

/-- Strong L² convergence of represented energy paths forces convergence of
the integrated full fractional energy, including finiteness at every index. -/
theorem energyPath_integratedEnergy_tendsto_zero {d : ℕ} {s : ℝ} {I : Set ℝ}
    {D : Set (Space d)} (v : ℕ → ℝ → HsZero d s D)
    (hv : ∀ n, MemLp (v n) 2 (volume.restrict I))
    (φ : ℕ → SpaceTime d → ℝ)
    (hrep : ∀ n, ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (v n t : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => φ n (t, x)))
    (hlim : Filter.Tendsto (fun n => ∫ t in I, ‖v n t‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ))) :
    (∀ n, (∫⁻ t in I, fractionalEnergy s univ univ (fun x => φ n (t, x))) < ∞) ∧
      Filter.Tendsto (fun n =>
        ∫⁻ t in I, fractionalEnergy s univ univ (fun x => φ n (t, x)))
        Filter.atTop (nhds (0 : ℝ≥0∞)) := by
  have hb (n) := energyPath_integratedEnergy_le (v n) (hv n) (φ n) (hrep n)
  refine ⟨fun n => lt_of_le_of_lt (hb n) ENNReal.ofReal_lt_top, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim)
    (fun _ => bot_le) hb

/-- L²(V) approximation of a zero-extended path controls the full energy of
the error between its chosen spacetime representatives on the original interval. -/
theorem energyPath_L2_energy_convergence {d : ℕ} {s : ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) {D : Set (Space d)}
    (v : ℝ → HsZero d s D) (hv : MemLp v 2 (volume.restrict I))
    (U : ℕ → ℝ → HsZero d s D) (hU : ∀ n, MemLp (U n) 2 volume)
    (φ : SpaceTime d → ℝ) (Φ : ℕ → SpaceTime d → ℝ)
    (hvrep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume] (fun x => φ (t, x)))
    (hUrep : ∀ n, ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (U n t : Hs d s) : Space d → ℝ) =ᵐ[volume] (fun x => Φ n (t, x)))
    (hlim : Filter.Tendsto (fun n => ∫ t, ‖U n t - I.indicator v t‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ))) :
    (∀ n, (∫⁻ t in I, fractionalEnergy s univ univ
      (fun x => Φ n (t, x) - φ (t, x))) < ∞) ∧
      Filter.Tendsto (fun n => ∫⁻ t in I, fractionalEnergy s univ univ
        (fun x => Φ n (t, x) - φ (t, x))) Filter.atTop (nhds (0 : ℝ≥0∞)) := by
  let E : ℕ → ℝ → HsZero d s D := fun n t => U n t - I.indicator v t
  have hE (n) : MemLp (E n) 2 volume :=
    (hU n).sub ((memLp_indicator_iff_restrict hI.nullMeasurableSet).mpr hv)
  have hlimI : Filter.Tendsto (fun n => ∫ t in I, ‖E n t‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ)) := by
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) _ hlim
    intro n
    exact integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm (hE n).aestronglyMeasurable).mp (hE n))
  apply energyPath_integratedEnergy_tendsto_zero E
    (fun n => (hE n).mono_measure Measure.restrict_le_self)
    (fun n z => Φ n z - φ z) _ hlimI
  intro n
  filter_upwards [hvrep, hUrep n, ae_restrict_mem hI] with t hvt hUt ht
  let Q := (Hs.toL2CLM (d := d) s).comp (HsZero d s D).subtypeL
  change (Q (E n t) : Space d → ℝ) =ᵐ[volume] _
  have he : E n t = U n t - v t := by simp only [E, indicator_of_mem ht]
  rw [he, map_sub]
  filter_upwards [Lp.coeFn_sub (Q (U n t)) (Q (v t)), hUt, hvt] with x hx hux hvx
  exact hx.trans (congrArg₂ (· - ·) hux hvx)

/-- The primitive of an L² Hilbert-valued path is controlled uniformly by
its L² norm on the whole interval. This estimate also applies to errors. -/
theorem l2_primitive_uniform_bound
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a b : ℝ} (hab : a < b) (k : ℝ → H)
    (hk : MemLp k 2 (volume.restrict (Ioo a b)))
    (t : ℝ) (ht : t ∈ Icc a b) :
    ‖∫ τ in a..t, k τ‖ ≤
      Real.sqrt (b - a) * Real.sqrt (∫ τ in Ioo a b, ‖k τ‖ ^ 2) := by
  have hki : IntervalIntegrable k volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr
      (memLp_one_iff_integrable.mp (hk.mono_exponent (by norm_num)))
  have hmono := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Filter.Eventually.of_forall (fun τ => norm_nonneg (k τ))) hki.norm
  have hCS := integral_mul_norm_le_Lp_mul_Lq
    (μ := volume.restrict (Ioo a b))
    (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    (f := fun _ : ℝ => (1 : ℝ)) (g := fun τ => ‖k τ‖)
    (by simpa using (memLp_const (1 : ℝ) (p := (2 : ℝ≥0∞))
      (μ := volume.restrict (Ioo a b)))) (by simpa using hk.norm)
  have hbound : (∫ τ in Ioo a b, ‖k τ‖) ≤
      Real.sqrt (b - a) * Real.sqrt (∫ τ in Ioo a b, ‖k τ‖ ^ 2) := by
    simpa [Real.sqrt_eq_rpow, Real.rpow_two, Real.volume_Ioo,
      Real.toNNReal_of_nonneg (sub_nonneg.mpr hab.le),
      max_eq_left (sub_nonneg.mpr hab.le)] using hCS
  exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    (hmono.trans (by simpa only [intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo] using hbound))

/-- L² convergence of actual derivatives implies uniform convergence of
paths anchored at zero. The limit is supplied by its proved H primitive. -/
theorem zeroEndpoint_H1_uniform_convergence
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} (hab : a < b) (h : ℝ → H) (k : ℝ → H)
    (hk : MemLp k 2 (volume.restrict (Ioo a b)))
    (hprim : ∀ t ∈ Icc a b, h t = ∫ τ in a..t, k τ)
    (U K : ℕ → ℝ → H)
    (hK : ∀ n, MemLp (K n) 2 volume)
    (hdU : ∀ n t, HasDerivAt (U n) (K n t) t)
    (hUa : ∀ n, U n a = 0)
    (hlim : Filter.Tendsto (fun n =>
      ∫ t, ‖K n t - (Ioo a b).indicator k t‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ))) :
    TendstoUniformlyOn U h Filter.atTop (Icc a b) := by
  let E := fun n t => K n t - (Ioo a b).indicator k t
  have hE (n) : MemLp (E n) 2 volume :=
    (hK n).sub ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hk)
  have hEI (n) : MemLp (fun t => K n t - k t) 2
      (volume.restrict (Ioo a b)) :=
    ((hK n).mono_measure Measure.restrict_le_self).sub hk
  have hi (n) : (∫ t in Ioo a b, ‖K n t - k t‖ ^ 2) ≤
      ∫ t, ‖E n t‖ ^ 2 := by
    calc
      _ = ∫ t in Ioo a b, ‖E n t‖ ^ 2 := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        simp only [E, indicator_of_mem ht]
      _ ≤ _ := integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        ((memLp_two_iff_integrable_sq_norm (hE n).aestronglyMeasurable).mp (hE n))
  have hb (n) (t) (ht : t ∈ Icc a b) : ‖U n t - h t‖ ≤
      Real.sqrt (b - a) * Real.sqrt (∫ τ, ‖E n τ‖ ^ 2) := by
    have hki : IntervalIntegrable k volume a t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        ((show IntegrableOn k (Ioo a b) volume from
          memLp_one_iff_integrable.mp (hk.mono_exponent (by norm_num))).mono_set
          (Ioo_subset_Ioo_right ht.2))
    have hKi : IntervalIntegrable (K n) volume a t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        (memLp_one_iff_integrable.mp
          (((hK n).mono_measure Measure.restrict_le_self).mono_exponent (by norm_num)))
    have hUprim : U n t = ∫ τ in a..t, K n τ := by
      simpa [hUa n] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hdU n τ) hKi).symm
    rw [hUprim, hprim t ht, ← intervalIntegral.integral_sub hKi hki]
    exact (l2_primitive_uniform_bound hab _ (hEI n) t ht).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hi n)) (Real.sqrt_nonneg _))
  have hzero : Filter.Tendsto
      (fun n => Real.sqrt (b - a) * Real.sqrt (∫ τ, ‖E n τ‖ ^ 2))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa using (Filter.Tendsto.const_mul (Real.sqrt (b - a))
      (Real.continuous_sqrt.continuousAt.tendsto.comp hlim))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hzero.eventually (gt_mem_nhds hε)] with n hn t ht
  simpa only [dist_eq_norm, norm_sub_rev] using (hb n t ht).trans_lt hn

-- Concrete graph-space coercions and dependent finite sums need extra heartbeats.
set_option maxHeartbeats 1600000 in
-- The tensor test proof elaborates both the spatial and time approximation estimates.
open scoped ContDiff in
/-- Finite time tensors approximate every public test uniformly in the spatial
L² trace as well as in L²(V) and L² of the actual H derivative. -/
theorem publicTest_finiteTensor_uniform_approximation
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) {D : Set (Space d)} (hD : IsOpen D)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s (Ioo a b) D φ φt) :
    ∃ (v : ℝ → HsZero d s D)
      (h : ℝ → Lp ℝ 2 (volume.restrict D))
      (k : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)))
      (N : ℕ → ℕ) (w : (n : ℕ) → Fin (N n) → HsZero d s D)
      (η : (n : ℕ) → Fin (N n) → ℝ → ℝ),
      MemLp v 2 (volume.restrict (Ioo a b)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => φ (t, x))) ∧
      ContinuousOn h (Icc a b) ∧ h a = 0 ∧ h b = 0 ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φ (t, x))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φt (t, x))) ∧
      (∀ n i, ContDiff ℝ ∞ (η n i) ∧ HasCompactSupport (η n i) ∧
        tsupport (η n i) ⊆ Ioo a b) ∧
      Filter.Tendsto (fun n =>
        (∫ t, ‖(∑ i, η n i t • w n i) -
          (Ioo a b).indicator (v : ℝ → HsZero d s D) t‖ ^ 2) +
        ∫ t, ‖HsZero.toL2Domain s D (∑ i, deriv (η n i) t • w n i) -
          (Ioo a b).indicator (k : ℝ → Lp ℝ 2 (volume.restrict D)) t‖ ^ 2)
        Filter.atTop (nhds (0 : ℝ)) ∧
      TendstoUniformlyOn
        (fun n t => HsZero.toL2Domain s D (∑ i, η n i t • w n i))
        h Filter.atTop (Icc a b) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let T := energyTriple hd s hs0 hs1 D hD
  let Q := (Hs.toL2CLM (d := d) s).comp (HsZero d s D).subtypeL
  obtain ⟨v, hv⟩ := publicTest_energyPath hφ
  obtain ⟨k, N, w, η, hk, hη, hdη, hlim⟩ :=
    publicTest_finiteTensor_approximation hab T Q rfl hφ v hv
  obtain ⟨h, k₀, hc, _, ha, hb, hrep, hk₀, hinc, _⟩ :=
    publicTest_H1_trace hd hs0 hs1 hab hD hφ
  have heq : k₀ = k := by
    apply Lp.ext
    filter_upwards [hk₀, hk] with t h₀ h₁
    exact Lp.ext (h₀.trans h₁.symm)
  subst k₀
  refine ⟨v, h, k, N, w, η, Lp.memLp v, hv, hc, ha, hb, hrep, hk, hη, hlim, ?_⟩
  apply zeroEndpoint_H1_uniform_convergence hab h k (Lp.memLp k)
    (fun t ht => by simpa [ha] using hinc a ⟨le_rfl, hab.le⟩ t ht)
    (fun n t => HsZero.toL2Domain s D (∑ i, η n i t • w n i))
    (fun n t => HsZero.toL2Domain s D (∑ i, deriv (η n i) t • w n i))
  · intro n
    have hsum : MemLp (fun t => ∑ i, deriv (η n i) t • w n i) 2 volume := by
      apply memLp_finsetSum
      intro i _
      exact (((hη n i).1.continuous_deriv (by simp)).smul
        continuous_const).memLp_of_hasCompactSupport
          ((hη n i).2.1.deriv.comp_left (g := fun r : ℝ => r • w n i) (zero_smul ℝ _))
    exact (HsZero.toL2DomainCLM s D).comp_memLp' hsum
  · exact hdη
  · intro n
    have hz (i) : η n i a = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro ht
      exact (lt_irrefl a) ((hη n i).2.2 ht).1
    change (HsZero.toL2DomainCLM s D) _ = 0
    simp only [hz, zero_smul, Finset.sum_const_zero, map_zero]
  · apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) _ hlim
    intro n
    exact le_add_of_nonneg_left (integral_nonneg (fun _ => sq_nonneg _))

/-- Uniform convergence of actual L² sections controls the public essential
supremum in time. Representatives need agree only for almost every time. -/
theorem uniform_L2_sections_mixedNorm_convergence
    {d : ℕ} {a b : ℝ} {D : Set (Space d)}
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (U : ℕ → ℝ → Lp ℝ 2 (volume.restrict D))
    (hh : AEStronglyMeasurable h (volume.restrict (Ioo a b)))
    (hU : ∀ n, AEStronglyMeasurable (U n) (volume.restrict (Ioo a b)))
    (φ : SpaceTime d → ℝ) (ψ : ℕ → SpaceTime d → ℝ)
    (hφ : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φ (t, x)))
    (hψ : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b),
      (U n t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => ψ n (t, x)))
    (hlim : TendstoUniformlyOn U h Filter.atTop (Icc a b)) :
    Filter.Tendsto (fun n => mixedLpNorm ∞ 2 (Ioo a b) D
      (fun z => ψ n z - φ z)) Filter.atTop (nhds (0 : ℝ≥0∞)) := by
  have hn (n) : mixedLpNorm ∞ 2 (Ioo a b) D (fun z => ψ n z - φ z) =
      eLpNorm (fun t => U n t - h t) ∞ (volume.restrict (Ioo a b)) := by
    calc
      _ = eLpNorm (fun t => ‖U n t - h t‖ₑ) ∞ (volume.restrict (Ioo a b)) := by
        apply eLpNorm_congr_ae
        filter_upwards [hψ n, hφ] with t ht ht'
        exact (eLpNorm_congr_ae
          ((Lp.coeFn_sub (U n t) (h t)).trans (ht.sub ht'))).symm.trans
            (Lp.eNorm_def (U n t - h t)).symm
      _ = _ := eLpNorm_congr_eNorm_ae ((hU n).sub hh).eNorm.aestronglyMeasurable
        ((hU n).sub hh) (Filter.Eventually.of_forall fun _ => by simp)
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases htop : ε = ∞
  · simp [htop]
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim ε.toReal he] with n hn'
  rw [hn n]
  change eLpNorm (U n - h) ∞ (volume.restrict (Ioo a b)) ≤ ε
  rw [eLpNorm_exponent_top ((hU n).sub hh)]
  calc
    _ ≤ ENNReal.ofReal ε.toReal := eLpNormEssSup_le_of_ae_bound (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simpa only [dist_eq_norm, Pi.sub_apply, norm_sub_rev] using
        (hn' t (Ioo_subset_Icc_self ht)).le)
    _ = ε := ENNReal.ofReal_toReal htop

private theorem spacetimeL2_time_slices {d : ℕ} {I : Set ℝ}
    {φ : SpaceTime d → ℝ} (hφ : MemLp φ 2 (volume.restrict (I ×ˢ univ))) :
    ∀ᵐ x : Space d, MemLp (fun t => φ (t, x)) 2 (volume.restrict I) := by
  rw [spacetime_restrict_eq_prod, Measure.restrict_univ] at hφ
  filter_upwards [hφ.aestronglyMeasurable.prodMk_right, hφ.integrable_sq.prod_left_ae]
    with x hm hi
  exact (memLp_two_iff_integrable_sq hm).mpr hi

/-- Differences of arbitrary public tests remain in the entire public class,
including their scalar weak derivative identities and full interaction energy. -/
theorem publicTest_sub {d : ℕ} {s : ℝ} {I : Set ℝ} {D : Set (Space d)}
    {φ φt ψ ψt : SpaceTime d → ℝ}
    (hφ : IsWeakTestFunction s I D φ φt)
    (hψ : IsWeakTestFunction s I D ψ ψt) :
    IsWeakTestFunction s I D (fun z => φ z - ψ z) (fun z => φt z - ψt z) := by
  refine ⟨⟨hφ.1.1.sub hψ.1.1, hφ.1.2.1.sub hψ.1.2.1, ?_⟩, ?_,
    hφ.2.2.1.sub hψ.2.2.1,
    (tsupport_sub _ _).trans (union_subset hφ.2.2.2.1 hψ.2.2.2.1), ?_⟩
  · intro η hη hηc hηI
    have hηL : MemLp η 2 (volume.restrict I) :=
      hη.continuous.memLp_of_hasCompactSupport hηc
    have hdηL : MemLp (deriv η) 2 (volume.restrict I) :=
      (hη.continuous_deriv (by simp)).memLp_of_hasCompactSupport hηc.deriv
    filter_upwards [hφ.1.2.2 η hη hηc hηI, hψ.1.2.2 η hη hηc hηI,
      spacetimeL2_time_slices hφ.1.1, spacetimeL2_time_slices hψ.1.1,
      spacetimeL2_time_slices hφ.1.2.1, spacetimeL2_time_slices hψ.1.2.1]
      with x hx hy hxL hyL hxtL hytL
    simp_rw [sub_mul]
    rw [integral_sub (f := fun t => φ (t, x) * deriv η t)
        (g := fun t => ψ (t, x) * deriv η t)
        (hxL.integrable_mul hdηL) (hyL.integrable_mul hdηL),
      integral_sub (f := fun t => φt (t, x) * η t) (g := fun t => ψt (t, x) * η t)
        (hxtL.integrable_mul hηL) (hytL.integrable_mul hηL), hx, hy]
    ring
  · filter_upwards [hφ.2.1, hψ.2.1] with z hz hz'
    simp only [hz, hz', Pi.zero_apply, sub_self]
  · apply integratedEnergy_of_memLp_gagliardo s I (fun z => φ z - ψ z)
    have hg := (memLp_spacetime_gagliardo s I φ hφ.1.1.aestronglyMeasurable hφ.2.2.2.2).sub
      (memLp_spacetime_gagliardo s I ψ hψ.1.1.aestronglyMeasurable hψ.2.2.2.2)
    convert hg using 1
    ext z
    simp only [gagliardoDifference, Pi.sub_apply]
    ring

-- Concrete graph norms and dependent finite families need extra heartbeats.
set_option maxHeartbeats 1600000 in
-- The tensor test proof elaborates both the spatial and time approximation estimates.
open scoped ContDiff in
/-- A single admissible finite-tensor sequence approximates an arbitrary public
test in both terms of the parabolic energy norm. Its differences are public tests. -/
theorem publicTest_finiteTensor_energyNorm_approximation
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
      (∀ n, IsWeakTestFunction s (Ioo a b) D
        (fun z => (∑ i, η n i z.1 * energyTestRep (w n i) z.2) - φ z)
        (fun z => (∑ i, deriv (η n i) z.1 * energyTestRep (w n i) z.2) - φt z)) ∧
      Filter.Tendsto (fun n => ∫⁻ t in Ioo a b, fractionalEnergy s univ univ
        (fun x => (∑ i, η n i t * energyTestRep (w n i) x) - φ (t, x)))
        Filter.atTop (nhds (0 : ℝ≥0∞)) ∧
      Filter.Tendsto (fun n => mixedLpNorm ∞ 2 (Ioo a b) univ
        (fun z => (∑ i, η n i z.1 * energyTestRep (w n i) z.2) - φ z))
        Filter.atTop (nhds (0 : ℝ≥0∞)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  obtain ⟨v, h, k, N, w, η, hvL, hv, hc, _, _, hrep, _, hη, hlim, hu⟩ :=
    publicTest_finiteTensor_uniform_approximation hd hs0 hs1 hab hD hφ
  have ht n := energyFiniteTensor_isWeakTestFunction hD.measurableSet hbD
    (Ioo a b) (w n) (η n) (hη n)
  have he n := publicTest_sub (ht n) hφ
  refine ⟨N, w, η, hη, ht, he, ?_, ?_⟩
  · have hU (n) : MemLp (fun t => ∑ i, η n i t • w n i) 2 volume := by
      apply memLp_finsetSum
      intro i _
      exact ((hη n i).1.continuous.smul continuous_const).memLp_of_hasCompactSupport
        ((hη n i).2.1.comp_left (g := fun r : ℝ => r • w n i) (zero_smul ℝ _))
    have hlimV : Filter.Tendsto (fun n =>
        ∫ t, ‖(∑ i, η n i t • w n i) - (Ioo a b).indicator v t‖ ^ 2)
        Filter.atTop (nhds (0 : ℝ)) := by
      apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) _ hlim
      intro n
      exact le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))
    exact (energyPath_L2_energy_convergence measurableSet_Ioo v hvL
      (fun n t => ∑ i, η n i t • w n i) hU φ
      (fun n z => ∑ i, η n i z.1 * energyTestRep (w n i) z.2) hv
      (fun n => Filter.Eventually.of_forall fun t =>
        energyFiniteTensor_rep hD.measurableSet (w n) (fun i => η n i t)) hlimV).2
  · have hm : AEStronglyMeasurable h (volume.restrict (Ioo a b)) :=
      hc.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self
    have hUm (n) : AEStronglyMeasurable
        (fun t => HsZero.toL2Domain s D (∑ i, η n i t • w n i))
        (volume.restrict (Ioo a b)) := by
      apply Continuous.aestronglyMeasurable
      apply (HsZero.toL2DomainCLM s D).continuous.comp
      exact continuous_finsetSum _ (fun i _ => (hη n i).1.continuous.smul continuous_const)
    have hUr (n) : ∀ᵐ t ∂volume.restrict (Ioo a b),
        (HsZero.toL2Domain s D (∑ i, η n i t • w n i) : Space d → ℝ)
          =ᵐ[volume.restrict D] (fun x => ∑ i, η n i t * energyTestRep (w n i) x) := by
      apply Filter.Eventually.of_forall
      intro t
      exact (LpToLpRestrictCLM_coeFn ℝ D
        (Hs.toL2 s ((∑ i, η n i t • w n i : HsZero d s D) : Hs d s))).trans
          ((energyFiniteTensor_rep hD.measurableSet (w n) (fun i => η n i t)).filter_mono
            (ae_mono Measure.restrict_le_self))
    have hconv := uniform_L2_sections_mixedNorm_convergence h _ hm hUm φ
      (fun n z => ∑ i, η n i z.1 * energyTestRep (w n i) z.2) hrep hUr hu
    have heq (n) := mixedLpNorm_univ_eq_of_zero_exterior ∞ 2 (Ioo a b) D
      hD.measurableSet _ (he n).2.1
    simpa only [heq] using hconv

/-- Linear continuity bound for strict mixed sources on the entire public test
class. The original source norm and cylinder scaling are retained, including
infinite source exponents. -/
theorem publicTest_mixedPair_linear_bound {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), IsOpen D → D ⊆ Metric.ball x₀ R →
      ∀ (f φ φt : SpaceTime d → ℝ),
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      Measurable f → mixedLpNorm q r I D f < ∞ →
      IsWeakTestFunction s I D φ φt →
      Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
      ‖∫ z in I ×ˢ D, f z * φ z‖ₑ ≤
        (mixedLpNorm q r I D f *
          ENNReal.ofReal (C * R ^ ((d : ℝ) / 2 + 2 * s -
            (d : ℝ) * invExponent r - 2 * s * invExponent q))) *
          (mixedLpNorm ∞ 2 I univ φ +
            (∫⁻ t in I, fractionalEnergy s univ univ (fun x => φ (t, x))) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := parabolic_forcing_cylinder_bound s hs hd q q' r r' hforcing
  refine ⟨C, hC, ?_⟩
  intro R hR t₀ x₀ D hD hDB f φ φt I hf hfN hφ
  have hd0 : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith [hs.1])
  have hab : t₀ - R ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have hA := (publicTest_mixedNorms hd0 hs.1 hs.2 hab hD hφ).1
  let hm := hφ.1.1.aestronglyMeasurable
  let Φ := hm.mk φ
  have hΦ : Measurable Φ := hm.measurable_mk
  have he : φ =ᵐ[volume.restrict (I ×ˢ univ)] Φ := hm.ae_eq_mk
  have heD := he.filter_mono (ae_mono
    (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl))
  have hN := mixedLpNorm_congr_ae ∞ 2 I univ he
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => φ (t, x)) =ᵐ[volume] (fun x => Φ (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict he
  have hE : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => φ (t, x))) =
      ∫⁻ t in I, fractionalEnergy s univ univ (fun x => Φ (t, x)) := by
    apply lintegral_congr_ae
    filter_upwards [hslices] with t ht
    exact fractionalEnergy_congr_ae s univ univ ht
  obtain ⟨hdual, hb⟩ := hbound R hR t₀ x₀ D hDB Φ hΦ (hN ▸ hA) (hE ▸ hφ.2.2.2.2)
  have hi := integrableOn_mul_of_mixedLpNorm q q' r r' I D f Φ hf hΦ hfN hdual
  have hp : (fun z => f z * φ z) =ᵐ[volume.restrict (I ×ˢ D)]
      (fun z => f z * Φ z) := by
    filter_upwards [heD] with z hz
    rw [hz]
  refine ⟨hi.congr hp.symm, ?_⟩
  rw [integral_congr_ae hp, hN, hE, mul_assoc]
  exact ((eNorm_integral_le_lintegral_eNorm _).trans
    (mixedLpNorm_holder q q' r r' I D f Φ hf hΦ hfN hdual)).trans
      (mul_le_mul' le_rfl hb)

/-- Testing against a fixed strict mixed source is continuous for public tests
converging to zero in the parabolic energy norm. No derivative class is imposed
on the source, and neither infinite exponent is replaced by a density assumption. -/
theorem publicTest_mixedSource_testing_continuity {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (D : Set (Space d)) (hD : IsOpen D) (hDB : D ⊆ Metric.ball x₀ R)
    (f : SpaceTime d → ℝ) (hf : Measurable f)
    (hfN : mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀) D f < ∞)
    (ψ ψt : ℕ → SpaceTime d → ℝ)
    (hψ : ∀ n, IsWeakTestFunction s (Ioo (t₀ - R ^ (2 * s)) t₀) D (ψ n) (ψt n))
    (hA : Filter.Tendsto (fun n => mixedLpNorm ∞ 2
      (Ioo (t₀ - R ^ (2 * s)) t₀) univ (ψ n)) Filter.atTop (nhds (0 : ℝ≥0∞)))
    (hE : Filter.Tendsto (fun n => ∫⁻ t in Ioo (t₀ - R ^ (2 * s)) t₀,
      fractionalEnergy s univ univ (fun x => ψ n (t, x)))
        Filter.atTop (nhds (0 : ℝ≥0∞))) :
    (∀ n, Integrable (fun z => f z * ψ n z)
      (volume.restrict ((Ioo (t₀ - R ^ (2 * s)) t₀) ×ˢ D))) ∧
    Filter.Tendsto (fun n => ∫ z in (Ioo (t₀ - R ^ (2 * s)) t₀) ×ˢ D,
      f z * ψ n z) Filter.atTop (nhds (0 : ℝ)) := by
  obtain ⟨C, _, hb⟩ := publicTest_mixedPair_linear_bound hs hd q q' r r' hforcing
  have hb' n := hb R hR t₀ x₀ D hD hDB f (ψ n) (ψt n) hf hfN (hψ n)
  refine ⟨fun n => (hb' n).1, ?_⟩
  have hsum : Filter.Tendsto (fun n => mixedLpNorm ∞ 2
      (Ioo (t₀ - R ^ (2 * s)) t₀) univ (ψ n) +
      (∫⁻ t in Ioo (t₀ - R ^ (2 * s)) t₀,
        fractionalEnergy s univ univ (fun x => ψ n (t, x))) ^ (1 / 2 : ℝ))
      Filter.atTop (nhds (0 : ℝ≥0∞)) := by
    simpa using hA.add (hE.ennrpow_const (1 / 2 : ℝ))
  have hscaled := ENNReal.Tendsto.const_mul
    (a := mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀) D f *
      ENNReal.ofReal (C * R ^ ((d : ℝ) / 2 + 2 * s -
        (d : ℝ) * invExponent r - 2 * s * invExponent q)))
    hsum (Or.inr (ENNReal.mul_ne_top hfN.ne ENNReal.ofReal_ne_top))
  have hz : Filter.Tendsto (fun n =>
      ‖∫ z in (Ioo (t₀ - R ^ (2 * s)) t₀) ×ˢ D, f z * ψ n z‖ₑ)
      Filter.atTop (nhds (0 : ℝ≥0∞)) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hscaled) (fun _ => bot_le) (fun n => (hb' n).2)
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, ENNReal.toReal_zero, toReal_eNorm] using hr


end MathLeanDirichletHeatKernelBounds.Internal.Variational
