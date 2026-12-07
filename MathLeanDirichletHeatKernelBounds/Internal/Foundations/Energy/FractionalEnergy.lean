/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import Mathlib.MeasureTheory.Function.L2Space

/-! Concrete fractional interaction energy and its measure-theoretic calculus. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

variable {d : ℕ}

/-- The part of `U × U` with at least one endpoint in `D`. -/
def energyInteraction (D U : Set (Space d)) : Set (Space d × Space d) :=
  (U ×ˢ U) \ (Dᶜ ×ˢ Dᶜ)

/-- The nonnegative pointwise integrand of the public fractional energy. -/
def fractionalEnergyIntegrand (s : ℝ) (v : Space d → ℝ)
    (z : Space d × Space d) : ℝ≥0∞ :=
  ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s))

/-- The totalized fractional difference quotient used in the L² graph. -/
def gagliardoDifference (s : ℝ) (v : Space d → ℝ)
    (z : Space d × Space d) : ℝ :=
  (v z.1 - v z.2) / ‖z.1 - z.2‖ ^ (((d : ℝ) / 2) + s)

/-- Concrete global fractional Sobolev membership. -/
def MemHs (s : ℝ) (v : Space d → ℝ) : Prop :=
  MemLp v 2 (volume : Measure (Space d)) ∧
    fractionalEnergy s Set.univ Set.univ v < ∞

/-- Concrete local energy membership on the actual interaction region. -/
def MemLocalEnergy (s : ℝ) (D U : Set (Space d)) (v : Space d → ℝ) : Prop :=
  AEMeasurable v ((volume : Measure (Space d)).restrict U) ∧
    MemLp v 2 ((volume : Measure (Space d)).restrict D) ∧
    fractionalEnergy s D U v < ∞

theorem energyInteraction_mono {D D' U U' : Set (Space d)}
    (hD : D ⊆ D') (hU : U ⊆ U') :
    energyInteraction D U ⊆ energyInteraction D' U' := by
  intro z hz
  rcases hz with ⟨hzU, hzD⟩
  refine ⟨⟨hU hzU.1, hU hzU.2⟩, ?_⟩
  intro hcomp
  exact hzD ⟨fun h => hcomp.1 (hD h), fun h => hcomp.2 (hD h)⟩

/-- Enlarging both the active region and ambient region enlarges the energy. -/
theorem fractionalEnergy_mono {D D' U U' : Set (Space d)} (s : ℝ)
    (v : Space d → ℝ) (hD : D ⊆ D') (hU : U ⊆ U') :
    fractionalEnergy s D U v ≤ fractionalEnergy s D' U' v := by
  exact lintegral_mono_set (energyInteraction_mono hD hU)

/-- Regional energy is bounded by the actual interaction energy when `D ⊆ U`. -/
theorem fractionalEnergy_regional_le_interaction (s : ℝ) (v : Space d → ℝ)
    {D U : Set (Space d)} (hDU : D ⊆ U) :
    fractionalEnergy s D D v ≤ fractionalEnergy s D U v :=
  fractionalEnergy_mono s v (Subset.rfl) hDU

/-- A global almost-everywhere change of representative preserves every interaction energy. -/
theorem fractionalEnergy_congr_ae (s : ℝ) (D U : Set (Space d))
    {v w : Space d → ℝ}
    (h : v =ᵐ[(volume : Measure (Space d))] w) :
    fractionalEnergy s D U v = fractionalEnergy s D U w := by
  unfold fractionalEnergy
  apply lintegral_congr_ae
  have hp : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
      v z.1 = w z.1 ∧ v z.2 = w z.2 := by
    rw [space_pair_volume_eq_prod]
    exact ae_pair_of_ae h h
  filter_upwards [ae_restrict_of_ae hp] with z hz
  rw [hz.1, hz.2]

/-- Equality almost everywhere on the ambient set suffices for local interaction energy. -/
theorem fractionalEnergy_congr_ae_restrict (s : ℝ) (D U : Set (Space d))
    {v w : Space d → ℝ}
    (h : v =ᵐ[(volume : Measure (Space d)).restrict U] w) :
    fractionalEnergy s D U v = fractionalEnergy s D U w := by
  unfold fractionalEnergy
  apply lintegral_congr_ae
  have hpair := ae_pair_of_ae_restrict (D := U) (U := U) h h
  have hsub : energyInteraction D U ⊆ U ×ˢ U := fun _ hz => hz.1
  have hp := ae_restrict_of_ae_restrict_of_subset hsub hpair
  filter_upwards [hp] with z hz
  rw [hz.1, hz.2]

/-- The interaction set is exactly the union of the two oriented cross regions. -/
theorem energyInteraction_eq_cross (D U : Set (Space d)) :
    energyInteraction D U = ((D ∩ U) ×ˢ U) ∪ (U ×ˢ (D ∩ U)) := by
  ext z
  simp only [energyInteraction, mem_sdiff, mem_prod, mem_compl_iff, mem_union, mem_inter_iff]
  tauto

/-- The energy integrand is measurable for a measurable concrete representative. -/
theorem measurable_fractionalEnergyIntegrand (s : ℝ) {v : Space d → ℝ}
    (hv : Measurable v) : Measurable (fractionalEnergyIntegrand s v) := by
  unfold fractionalEnergyIntegrand
  have h₁ : Measurable (fun z : Space d × Space d => v z.1) := hv.comp measurable_fst
  have h₂ : Measurable (fun z : Space d × Space d => v z.2) := hv.comp measurable_snd
  have hn : Measurable (fun z : Space d × Space d => ‖z.1 - z.2‖) :=
    ((measurable_fst.sub measurable_snd).norm)
  have hpow : Measurable (fun z : Space d × Space d =>
      ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by
    fun_prop
  exact ENNReal.measurable_ofReal.comp
    (((h₁.sub h₂).pow_const 2).div hpow)

/-- The integrand remains a.e. measurable for an a.e. measurable representative. -/
theorem aemeasurable_fractionalEnergyIntegrand (s : ℝ) {v : Space d → ℝ}
    (hv : AEMeasurable v (volume : Measure (Space d))) :
    AEMeasurable (fractionalEnergyIntegrand s v)
      (volume : Measure (Space d × Space d)) := by
  have heq : fractionalEnergyIntegrand s v =ᵐ[(volume : Measure (Space d × Space d))]
      fractionalEnergyIntegrand s (hv.mk v) := by
    rw [space_pair_volume_eq_prod]
    filter_upwards [ae_pair_of_ae hv.ae_eq_mk hv.ae_eq_mk] with z hz
    simp [fractionalEnergyIntegrand, hz.1, hz.2]
  exact ((measurable_fractionalEnergyIntegrand s hv.measurable_mk).aemeasurable).congr
    heq.symm

theorem measurable_gagliardoDifference (s : ℝ) {v : Space d → ℝ}
    (hv : Measurable v) : Measurable (gagliardoDifference s v) := by
  unfold gagliardoDifference
  fun_prop

/-- The exact square identity, valid also on the totalized diagonal. -/
theorem gagliardoDifference_sq (s : ℝ) (v : Space d → ℝ)
    (z : Space d × Space d) :
    (gagliardoDifference s v z) ^ 2 =
      (v z.1 - v z.2) ^ 2 / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) := by
  unfold gagliardoDifference
  rw [div_pow]
  congr 1
  calc
    (‖z.1 - z.2‖ ^ (((d : ℝ) / 2) + s)) ^ 2 =
        ‖z.1 - z.2‖ ^ ((((d : ℝ) / 2) + s) * 2) := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_mul (norm_nonneg _) _ _).symm
    _ = ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) := by
      congr 1
      ring

theorem fractionalEnergyIntegrand_eq_gagliardo (s : ℝ) (v : Space d → ℝ)
    (z : Space d × Space d) :
    fractionalEnergyIntegrand s v z = ‖gagliardoDifference s v z‖ₑ ^ (2 : ℕ) := by
  rw [fractionalEnergyIntegrand, ← gagliardoDifference_sq,
    Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
  congr 1
  exact (sq_abs _).symm

/-- Scalar multiplication has the expected squared energy factor, including zero. -/
theorem fractionalEnergy_smul (s c : ℝ) (D U : Set (Space d))
    (v : Space d → ℝ) :
    fractionalEnergy s D U (fun x => c * v x) =
      ENNReal.ofReal (c ^ 2) * fractionalEnergy s D U v := by
  unfold fractionalEnergy
  have hpoint (z : Space d × Space d) :
      ENNReal.ofReal (((c * v z.1 - c * v z.2) ^ 2) /
        ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) =
      ENNReal.ofReal (c ^ 2) *
        ENNReal.ofReal (((v z.1 - v z.2) ^ 2) /
          ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg c)]
    ring_nf
  simp_rw [hpoint]
  exact lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)

/-- For a pointwise zero exterior representative, complement-complement pairs contribute zero. -/
theorem fractionalEnergy_zeroExterior_eq_global (s : ℝ) (D : Set (Space d))
    (hD : MeasurableSet D) (v : Space d → ℝ)
    (hv : ∀ x ∉ D, v x = 0) :
    fractionalEnergy s D Set.univ v =
      fractionalEnergy s Set.univ Set.univ v := by
  let A : Set (Space d × Space d) := energyInteraction D Set.univ
  have hA : MeasurableSet A :=
    (MeasurableSet.prod MeasurableSet.univ MeasurableSet.univ).diff
      (hD.compl.prod hD.compl)
  have hzero : EqOn (fractionalEnergyIntegrand s v) 0 Aᶜ := by
    intro z hz
    have hzc : z.1 ∉ D ∧ z.2 ∉ D := by
      simpa [A, energyInteraction] using hz
    simp [fractionalEnergyIntegrand, hv z.1 hzc.1, hv z.2 hzc.2]
  have hcomp : (∫⁻ z in Aᶜ, fractionalEnergyIntegrand s v z
      ∂(volume : Measure (Space d × Space d))) = 0 :=
    setLIntegral_eq_zero hA.compl hzero
  have hall := lintegral_add_compl (μ := (volume : Measure (Space d × Space d)))
    (fractionalEnergyIntegrand s v) hA
  rw [hcomp, add_zero] at hall
  unfold fractionalEnergy
  simpa [A, energyInteraction, fractionalEnergyIntegrand] using hall

/-- The global zero-exterior reduction also holds for an a.e. zero representative. -/
theorem fractionalEnergy_zeroExterior_ae_eq_global (s : ℝ) (D : Set (Space d))
    (hD : MeasurableSet D) (v : Space d → ℝ)
    (hv : v =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] (fun _ => 0)) :
    fractionalEnergy s D Set.univ v =
      fractionalEnergy s Set.univ Set.univ v := by
  classical
  let v' : Space d → ℝ := fun x => if x ∈ D then v x else 0
  have hOn : v =ᵐ[(volume : Measure (Space d)).restrict D] v' :=
    ae_restrict_of_forall_mem hD (fun x hx => by simp [v', hx])
  have hOff : v =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] v' := by
    filter_upwards [hv, ae_restrict_mem hD.compl] with x hx hxc
    have hxD : x ∉ D := hxc
    simpa [v', hxD] using hx
  have hEq : v =ᵐ[(volume : Measure (Space d))] v' :=
    ae_of_ae_restrict_of_ae_restrict_compl D hOn hOff
  calc
    fractionalEnergy s D Set.univ v = fractionalEnergy s D Set.univ v' :=
      fractionalEnergy_congr_ae s D Set.univ hEq
    _ = fractionalEnergy s Set.univ Set.univ v' :=
      fractionalEnergy_zeroExterior_eq_global s D hD v' (by
        intro x hx
        simp [v', hx])
    _ = fractionalEnergy s Set.univ Set.univ v :=
      (fractionalEnergy_congr_ae s Set.univ Set.univ hEq).symm

/-- On any measurable ambient set, a zero exterior representative has no
complement-complement contribution. -/
theorem fractionalEnergy_zeroExterior_eq_ambient (s : ℝ)
    (D U : Set (Space d)) (hD : MeasurableSet D) (hU : MeasurableSet U)
    (v : Space d → ℝ) (hv : ∀ x ∉ D, v x = 0) :
    fractionalEnergy s D U v =
      ∫⁻ z in U ×ˢ U, fractionalEnergyIntegrand s v z
        ∂(volume : Measure (Space d × Space d)) := by
  let A : Set (Space d × Space d) := energyInteraction D U
  let B : Set (Space d × Space d) := (U ×ˢ U) ∩ (Dᶜ ×ˢ Dᶜ)
  have hB : MeasurableSet B := (hU.prod hU).inter (hD.compl.prod hD.compl)
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro z hzA hzB
    exact hzA.2 hzB.2
  have hZero : EqOn (fractionalEnergyIntegrand s v) 0 B := by
    intro z hz
    have hzc : z.1 ∉ D ∧ z.2 ∉ D := hz.2
    simp [fractionalEnergyIntegrand, hv z.1 hzc.1, hv z.2 hzc.2]
  have hIntB : (∫⁻ z in B, fractionalEnergyIntegrand s v z
      ∂(volume : Measure (Space d × Space d))) = 0 :=
    setLIntegral_eq_zero hB hZero
  have hUnion : A ∪ B = U ×ˢ U := by
    exact Set.sdiff_union_inter (U ×ˢ U) (Dᶜ ×ˢ Dᶜ)
  have h := lintegral_union (μ := (volume : Measure (Space d × Space d)))
    (f := fractionalEnergyIntegrand s v) hB hAB
  rw [hUnion, hIntB, add_zero] at h
  simpa [fractionalEnergy, A, energyInteraction, fractionalEnergyIntegrand] using h.symm

/-- The elementary quadratic estimate for the concrete interaction integrand. -/
theorem fractionalEnergyIntegrand_add_le (s : ℝ)
    (v w : Space d → ℝ) (z : Space d × Space d) :
    fractionalEnergyIntegrand s (fun x => v x + w x) z ≤
      2 * fractionalEnergyIntegrand s v z +
        2 * fractionalEnergyIntegrand s w z := by
  let a := v z.1 - v z.2
  let b := w z.1 - w z.2
  let t := ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)
  have ht : 0 ≤ t := Real.rpow_nonneg (norm_nonneg _) _
  have hs : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    nlinarith [sq_nonneg (a - b)]
  have hdiv : (a + b) ^ 2 / t ≤ 2 * (a ^ 2 / t) + 2 * (b ^ 2 / t) := by
    calc
      _ ≤ (2 * a ^ 2 + 2 * b ^ 2) / t := div_le_div_of_nonneg_right hs ht
      _ = _ := by ring
  have ha : 0 ≤ 2 * (a ^ 2 / t) := mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) ht)
  have hb : 0 ≤ 2 * (b ^ 2 / t) := mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) ht)
  have hpoint : ENNReal.ofReal ((a + b) ^ 2 / t) ≤
      2 * ENNReal.ofReal (a ^ 2 / t) + 2 * ENNReal.ofReal (b ^ 2 / t) := by
    calc
      _ ≤ ENNReal.ofReal (2 * (a ^ 2 / t) + 2 * (b ^ 2 / t)) :=
        ENNReal.ofReal_le_ofReal hdiv
      _ = _ := by
        rw [ENNReal.ofReal_add ha hb, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
  simpa [fractionalEnergyIntegrand, a, b, t, sub_add_sub_comm] using hpoint

/-- Energy of a sum is at most twice each constituent energy. -/
theorem fractionalEnergy_add_le (s : ℝ) (D U : Set (Space d))
    {v w : Space d → ℝ} (hv : Measurable v) :
    fractionalEnergy s D U (fun x => v x + w x) ≤
      2 * fractionalEnergy s D U v + 2 * fractionalEnergy s D U w := by
  unfold fractionalEnergy
  have hmeas := (measurable_fractionalEnergyIntegrand s hv).const_mul (2 : ℝ≥0∞)
  calc
    (∫⁻ z in energyInteraction D U,
      fractionalEnergyIntegrand s (fun x => v x + w x) z) ≤
        ∫⁻ z in energyInteraction D U,
          (2 * fractionalEnergyIntegrand s v z +
            2 * fractionalEnergyIntegrand s w z) :=
      lintegral_mono (fractionalEnergyIntegrand_add_le s v w)
    _ = 2 * (∫⁻ z in energyInteraction D U, fractionalEnergyIntegrand s v z) +
        2 * (∫⁻ z in energyInteraction D U, fractionalEnergyIntegrand s w z) := by
      rw [lintegral_add_left hmeas, lintegral_const_mul' _ _ (by norm_num),
        lintegral_const_mul' _ _ (by norm_num)]

/-- The sum bound for almost-everywhere measurable representatives. -/
theorem fractionalEnergy_add_le_ae (s : ℝ) (D U : Set (Space d))
    {v w : Space d → ℝ}
    (hv : AEMeasurable v (volume : Measure (Space d)))
    (hw : AEMeasurable w (volume : Measure (Space d))) :
    fractionalEnergy s D U (fun x => v x + w x) ≤
      2 * fractionalEnergy s D U v + 2 * fractionalEnergy s D U w := by
  let v' := hv.mk v
  let w' := hw.mk w
  have hveq : fractionalEnergy s D U v = fractionalEnergy s D U v' :=
    fractionalEnergy_congr_ae s D U hv.ae_eq_mk
  have hweq : fractionalEnergy s D U w = fractionalEnergy s D U w' :=
    fractionalEnergy_congr_ae s D U hw.ae_eq_mk
  calc
    fractionalEnergy s D U (fun x => v x + w x) =
        fractionalEnergy s D U (fun x => v' x + w' x) :=
      fractionalEnergy_congr_ae s D U (hv.ae_eq_mk.fun_add hw.ae_eq_mk)
    _ ≤ 2 * fractionalEnergy s D U v' + 2 * fractionalEnergy s D U w' :=
      fractionalEnergy_add_le s D U hv.measurable_mk
    _ = _ := by rw [hveq, hweq]

/-- Finite global energy is exactly square integrability of the concrete difference. -/
theorem fractionalEnergy_lt_top_iff_memLp_gagliardo_measurable (s : ℝ)
    {v : Space d → ℝ} (hv : Measurable v) :
    fractionalEnergy s Set.univ Set.univ v < ∞ ↔
      MemLp (gagliardoDifference s v) 2
        (volume : Measure (Space d × Space d)) := by
  have hnorm := eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (p := (2 : ℝ≥0∞)) (μ := (volume : Measure (Space d × Space d)))
    (by norm_num) (by norm_num)
    (measurable_gagliardoDifference s hv).aestronglyMeasurable
  have heq : fractionalEnergy s Set.univ Set.univ v =
      ∫⁻ z, ‖gagliardoDifference s v z‖ₑ ^ (2 : ℕ)
        ∂(volume : Measure (Space d × Space d)) := by
    calc
      fractionalEnergy s Set.univ Set.univ v =
          ∫⁻ z, fractionalEnergyIntegrand s v z
            ∂(volume : Measure (Space d × Space d)) := by
        simp [fractionalEnergy, fractionalEnergyIntegrand]
      _ = _ := by
        apply lintegral_congr
        intro z
        exact fractionalEnergyIntegrand_eq_gagliardo s v z
  rw [heq]
  simpa [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)] using hnorm.symm

/-- The energy/L² bridge for almost-everywhere measurable concrete functions. -/
theorem fractionalEnergy_lt_top_iff_memLp_gagliardo (s : ℝ)
    {v : Space d → ℝ}
    (hv : AEMeasurable v (volume : Measure (Space d))) :
    fractionalEnergy s Set.univ Set.univ v < ∞ ↔
      MemLp (gagliardoDifference s v) 2
        (volume : Measure (Space d × Space d)) := by
  let v' := hv.mk v
  have hG : gagliardoDifference s v =ᵐ[(volume : Measure (Space d × Space d))]
      gagliardoDifference s v' := by
    rw [space_pair_volume_eq_prod]
    filter_upwards [ae_pair_of_ae hv.ae_eq_mk hv.ae_eq_mk] with z hz
    change (v z.1 - v z.2) / _ = (v' z.1 - v' z.2) / _
    rw [hz.1, hz.2]
  rw [fractionalEnergy_congr_ae s Set.univ Set.univ hv.ae_eq_mk]
  exact (fractionalEnergy_lt_top_iff_memLp_gagliardo_measurable s hv.measurable_mk).trans
    (memLp_congr_ae hG).symm

/-- Concrete `Hˢ` membership is exactly membership of both graph coordinates in L². -/
theorem memHs_iff_memLp_gagliardo (s : ℝ) (v : Space d → ℝ) :
    MemHs s v ↔
      MemLp v 2 (volume : Measure (Space d)) ∧
        MemLp (gagliardoDifference s v) 2
          (volume : Measure (Space d × Space d)) := by
  constructor
  · rintro ⟨hv, hE⟩
    exact ⟨hv, (fractionalEnergy_lt_top_iff_memLp_gagliardo s hv.aemeasurable).1 hE⟩
  · rintro ⟨hv, hG⟩
    exact ⟨hv, (fractionalEnergy_lt_top_iff_memLp_gagliardo s hv.aemeasurable).2 hG⟩

end MathLeanDirichletHeatKernelBounds.Internal
