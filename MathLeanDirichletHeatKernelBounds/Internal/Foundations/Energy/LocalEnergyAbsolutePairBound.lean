/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absolute `L¹` control of the raw pair integrand for a local-energy input
paired with a globally `Hˢ` test supported almost everywhere in the bounded
local domain. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

private theorem localEnergy_near_testPair_absIntegral_bound {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) (D U : Set (Space d)) (v w : Space d → ℝ)
    (hv : MemLocalEnergy s D U v) (hw : MemHs s w) :
    (∫ z in energyInteraction D U, |energyIntegrand K t v w z|) ≤
      Λ * (fractionalEnergy s D U v).toReal ^ (1 / 2 : ℝ) *
        (fractionalEnergy s Set.univ Set.univ w).toReal ^ (1 / 2 : ℝ) := by
  let μ : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict (energyInteraction D U)
  have hvG := memLp_gagliardo_localInteraction s D U hv.1 hv.2.2
  have hwG : MemLp (gagliardoDifference s w) 2 μ :=
    (((memHs_iff_memLp_gagliardo s w).1 hw).2).mono_measure Measure.restrict_le_self
  have hprod : Integrable (fun z : Space d × Space d =>
      gagliardoDifference s v z * gagliardoDifference s w z) μ :=
    hvG.integrable_mul hwG
  have hmaj : Integrable (fun z : Space d × Space d =>
      Λ * |gagliardoDifference s v z| * |gagliardoDifference s w z|) μ := by
    convert hprod.abs.const_mul Λ using 1
    ext z
    rw [abs_mul]
    ring
  have hraw := localEnergy_near_testPair_integrable hd hK hlambda hLambda
    t D U v w hv hw
  have hpoint : ∀ᵐ z ∂μ, |energyIntegrand K t v w z| ≤
      Λ * |gagliardoDifference s v z| * |gagliardoDifference s w z| := by
    filter_upwards [ae_restrict_of_ae (realKernel_ae_eq (K := K) hd t)] with z hz
    change |(v z.1 - v z.2) * (w z.1 - w z.2) * (K t z.1 z.2).toReal| ≤ _
    rw [← hz]
    exact energyIntegrand_abs_le_gagliardo hK hlambda hLambda t v w z
  have hCS : (∫ z : Space d × Space d,
      |gagliardoDifference s v z| * |gagliardoDifference s w z| ∂μ) ≤
      (fractionalEnergy s D U v).toReal ^ (1 / 2 : ℝ) *
      (fractionalEnergy s D U w).toReal ^ (1 / 2 : ℝ) := by
    have hvG' : MemLp (gagliardoDifference s v) (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa [μ] using hvG
    have hwG' : MemLp (gagliardoDifference s w) (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa [μ] using hwG
    have h := integral_mul_norm_le_Lp_mul_Lq
      (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ))
      (f := gagliardoDifference s v) (g := gagliardoDifference s w)
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) hvG' hwG'
    simp only [Real.norm_eq_abs, one_div] at h
    have hvE := integral_gagliardo_localInteraction_sq s D U v hvG
    have hwE := integral_gagliardo_localInteraction_sq s D U w hwG
    simp_rw [Real.rpow_two, sq_abs] at h
    rw [hvE, hwE] at h
    simpa only [one_div] using h
  have hΛ : 0 ≤ Λ := le_trans hlambda.le hLambda
  have hwenergy : fractionalEnergy s D U w ≤
      fractionalEnergy s Set.univ Set.univ w :=
    fractionalEnergy_mono s w (Set.subset_univ _) (Set.subset_univ _)
  have hwreal : (fractionalEnergy s D U w).toReal ≤
      (fractionalEnergy s Set.univ Set.univ w).toReal :=
    ENNReal.toReal_mono hw.2.ne hwenergy
  calc
    (∫ z in energyInteraction D U, |energyIntegrand K t v w z|) ≤
        ∫ z in energyInteraction D U,
          Λ * |gagliardoDifference s v z| * |gagliardoDifference s w z| :=
      integral_mono_ae hraw.abs hmaj hpoint
    _ = Λ * ∫ z : Space d × Space d,
        |gagliardoDifference s v z| * |gagliardoDifference s w z| ∂μ := by
      rw [show (fun z : Space d × Space d =>
          Λ * |gagliardoDifference s v z| * |gagliardoDifference s w z|) =
          (fun z => Λ * (|gagliardoDifference s v z| *
            |gagliardoDifference s w z|)) by ext z; ring, integral_const_mul]
    _ ≤ Λ * (fractionalEnergy s D U v).toReal ^ (1 / 2 : ℝ) *
        (fractionalEnergy s D U w).toReal ^ (1 / 2 : ℝ) := by
      convert mul_le_mul_of_nonneg_left hCS hΛ using 1
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left
      · exact Real.rpow_le_rpow (ENNReal.toReal_nonneg) hwreal (by norm_num)
      · exact mul_nonneg hΛ (Real.rpow_nonneg (ENNReal.toReal_nonneg) _)

private theorem localEnergy_exterior_cross_absIntegral_bound {s «λ» Λ : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (D U : Set (Space d)) (hD : Bornology.IsBounded D)
    (hDmeas : MeasurableSet D) (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (K : Kernel d) (_hK : IsEllipticKernel s «λ» Λ K)
      (t : ℝ) (u w : Space d → ℝ)
      (_hu : MemLocalEnergy s D U u)
      (_hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
      (_hutail : weightedTailNorm s u < ∞)
      (_hw : MemHs s w)
      (_hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0),
      (∫ z in D ×ˢ Uᶜ, |energyIntegrand K t u w z|) ≤
        Λ * (C₁ * δ ^ (-2 * s) * (∫ x in D, |u x * w x|) +
          C₂ * (weightedTailNorm s u).toReal * (∫ x in D, |w x|)) := by
  obtain ⟨C₁, hC₁, hlocal⟩ := separated_exterior_local_product_integral_le
    hd s hs D U hDmeas δ hδ hsep
  obtain ⟨C₂, hC₂, htail⟩ := separated_exterior_tail_product_integral_le
    hd s hs D U hD hDmeas hU δ hδ hsep
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro K hK t u w hu hext hutail hw hwzero
  obtain ⟨hwD, huwD⟩ := localEnergy_test_localProducts_integrable s D U hD u w hu hw
  have hlocalBound := hlocal (fun x => u x * w x) huwD
  have htailBound := htail u w hext hutail hwD
  let μ : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict (D ×ˢ Uᶜ)
  let A : Space d × Space d → ℝ := fun z =>
    |u z.1 * w z.1| * ‖z.2 - z.1‖ ^ (-((d : ℝ) + 2 * s))
  let B : Space d × Space d → ℝ := fun z =>
    |w z.1| * (|u z.2| / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s))
  have hA := separated_exterior_local_product_integrable hd s hs D U
    hDmeas δ hδ hsep (fun x => u x * w x) huwD
  have hB := separated_exterior_tail_product_integrable hd s hs D U
    hD hDmeas hU δ hδ hsep u w hext hutail hwD
  have htail' : Integrable (fun z : Space d × Space d =>
      |w z.1| * (|u z.2| / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s))) μ := hB
  have hmajor : Integrable (fun z : Space d × Space d => Λ * (A z + B z)) μ :=
    (hA.add htail').const_mul Λ
  have hraw := localEnergy_exterior_cross_integrable hd hs hK hlambda hLambda
    t D U hD hDmeas hU hDU δ hδ hsep u w hu hext hutail hw hwzero
  have hUcomp : Uᶜ ⊆ Dᶜ := by
    intro y hy hDy
    exact hy ((subset_closure.trans hDU) hDy)
  have hzeroU : ∀ᵐ y ∂(volume : Measure (Space d)).restrict Uᶜ, w y = 0 :=
    ae_restrict_of_ae_restrict_of_subset hUcomp hwzero
  have hwPair := ae_pair_of_ae_restrict
    (D := D) (U := Uᶜ)
    (Filter.Eventually.of_forall (fun x => (rfl : w x = w x))) hzeroU
  have hpoint : ∀ᵐ z ∂μ, |energyIntegrand K t u w z| ≤ Λ * (A z + B z) := by
    filter_upwards [hwPair, ae_restrict_mem (hDmeas.prod hU.compl)] with z hwz hz
    have hxy : z.1 ≠ z.2 := by
      intro heq
      have h := hsep z.1 hz.1 z.2 hz.2
      simp [heq] at h
      linarith
    exact energyIntegrand_exterior_abs_le hK hlambda hLambda t u w
      z.1 z.2 hxy hwz.2 (realKernel_eq_offDiagonal t hxy).symm
  have hΛ : 0 ≤ Λ := le_trans hlambda.le hLambda
  calc
    (∫ z in D ×ˢ Uᶜ, |energyIntegrand K t u w z|) ≤
        ∫ z in D ×ˢ Uᶜ, Λ * (A z + B z) :=
      integral_mono_ae hraw.abs hmajor hpoint
    _ = Λ * ((∫ z in D ×ˢ Uᶜ, A z) + (∫ z in D ×ˢ Uᶜ, B z)) := by
      rw [integral_const_mul, integral_add hA hB]
    _ ≤ Λ * (C₁ * δ ^ (-2 * s) * (∫ x in D, |u x * w x|) +
          C₂ * (weightedTailNorm s u).toReal * (∫ x in D, |w x|)) := by
      apply mul_le_mul_of_nonneg_left _ hΛ
      exact add_le_add hlocalBound htailBound

private theorem localEnergy_absIntegrand_zero_on_double_exterior (K : Kernel d) (t : ℝ)
    (D : Set (Space d)) (u w : Space d → ℝ)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0) :
    (fun z => |energyIntegrand K t u w z|) =ᵐ[
      (volume : Measure (Space d × Space d)).restrict (Dᶜ ×ˢ Dᶜ)] 0 := by
  have hpair := ae_pair_of_ae_restrict hwzero hwzero
  filter_upwards [hpair] with z hz
  simp [energyIntegrand, hz.1, hz.2]

private theorem localEnergy_energyIntegrand_swap {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K) (t : ℝ) (u w : Space d → ℝ) :
    energyIntegrand K t u w ∘ Prod.swap = energyIntegrand K t u w := by
  funext z
  simp only [Function.comp_apply, Prod.swap, energyIntegrand]
  rw [kernel_toReal_symm hK t z.2 z.1]
  ring

private theorem localEnergy_abs_integrand_swap {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K) (t : ℝ) (u w : Space d → ℝ) :
    (fun z => |energyIntegrand K t u w (Prod.swap z)|) =
      (fun z => |energyIntegrand K t u w z|) := by
  funext z
  exact congrArg abs (congrFun (localEnergy_energyIntegrand_swap hK t u w) z)

private theorem localEnergy_integral_four_regions (U : Set (Space d))
    (hU : MeasurableSet U) (f : Space d × Space d → ℝ)
    (hf : Integrable f (volume : Measure (Space d × Space d))) :
    (∫ z : Space d × Space d, f z) =
      (∫ z in U ×ˢ U, f z) + (∫ z in U ×ˢ Uᶜ, f z) +
        (∫ z in Uᶜ ×ˢ U, f z) + (∫ z in Uᶜ ×ˢ Uᶜ, f z) := by
  let A := U ×ˢ U
  let B := U ×ˢ Uᶜ
  let C := Uᶜ ×ˢ U
  let D := Uᶜ ×ˢ Uᶜ
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro z hzA hzB
    exact hzB.2 hzA.2
  have hCD : Disjoint C D := by
    apply Set.disjoint_left.mpr
    intro z hzC hzD
    exact hzD.2 hzC.2
  have hAC : Disjoint (A ∪ B) (C ∪ D) := by
    apply Set.disjoint_left.mpr
    intro z hzL hzR
    rcases hzL with hzA | hzB
    · rcases hzR with hzC | hzD
      · exact hzC.1 hzA.1
      · exact hzD.1 hzA.1
    · rcases hzR with hzC | hzD
      · exact hzC.1 hzB.1
      · exact hzD.1 hzB.1
  have hset : (A ∪ B) ∪ (C ∪ D) = Set.univ := by
    ext z
    by_cases hx : z.1 ∈ U <;> by_cases hy : z.2 ∈ U <;>
      simp [A, B, C, D, hx, hy, Set.mem_prod]
  have hABeq := setIntegral_union hAB (hU.prod hU.compl)
    (hf.integrableOn : IntegrableOn f A volume)
    (hf.integrableOn : IntegrableOn f B volume)
  have hCDeq := setIntegral_union hCD (hU.compl.prod hU.compl)
    (hf.integrableOn : IntegrableOn f C volume)
    (hf.integrableOn : IntegrableOn f D volume)
  have hAlleq := setIntegral_union hAC
    ((hU.compl.prod hU).union (hU.compl.prod hU.compl))
    (hf.integrableOn : IntegrableOn f (A ∪ B))
    (hf.integrableOn : IntegrableOn f (C ∪ D))
  rw [hset, setIntegral_univ, hABeq, hCDeq] at hAlleq
  dsimp [A, B, C, D] at hAlleq
  linarith

private theorem localEnergy_near_ambient_abs_eq_interaction (K : Kernel d) (t : ℝ)
    (D U : Set (Space d)) (u w : Space d → ℝ)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0) :
    (∫ z in U ×ˢ U, |energyIntegrand K t u w z|) =
      ∫ z in energyInteraction D U, |energyIntegrand K t u w z| := by
  have hsub : (U ×ˢ U) \ energyInteraction D U ⊆ Dᶜ ×ˢ Dᶜ := by
    intro z hz
    by_contra hnot
    exact hz.2 ⟨hz.1, hnot⟩
  have hzero := ae_restrict_of_ae_restrict_of_subset hsub
    (localEnergy_absIntegrand_zero_on_double_exterior K t D u w hwzero)
  have hset : energyInteraction D U ∪
      ((U ×ˢ U) \ energyInteraction D U) = U ×ˢ U := by
    ext z
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro (hz | ⟨hz, _⟩)
      · exact hz.1
      · exact hz
    · intro hz
      by_cases h : z ∈ energyInteraction D U
      · exact Or.inl h
      · exact Or.inr ⟨hz, h⟩
  rw [← hset]
  exact integral_union_eq_left_of_ae hzero

private theorem localEnergy_exterior_ambient_abs_eq_cross (K : Kernel d) (t : ℝ)
    (D U : Set (Space d)) (hDU : D ⊆ U) (u w : Space d → ℝ)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0) :
    (∫ z in U ×ˢ Uᶜ, |energyIntegrand K t u w z|) =
      ∫ z in D ×ˢ Uᶜ, |energyIntegrand K t u w z| := by
  have hsub : (U \ D) ×ˢ Uᶜ ⊆ Dᶜ ×ˢ Dᶜ := by
    intro z hz
    exact ⟨hz.1.2, fun hy => hz.2 (hDU hy)⟩
  have hzero := ae_restrict_of_ae_restrict_of_subset hsub
    (localEnergy_absIntegrand_zero_on_double_exterior K t D u w hwzero)
  have hset : (D ×ˢ Uᶜ) ∪ ((U \ D) ×ˢ Uᶜ) = U ×ˢ Uᶜ := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact ⟨hDU hz.1, hz.2⟩
      · exact ⟨hz.1.1, hz.2⟩
    · intro hz
      by_cases h : z.1 ∈ D
      · exact Or.inl ⟨h, hz.2⟩
      · exact Or.inr ⟨⟨hz.1, h⟩, hz.2⟩
  rw [← hset]
  exact integral_union_eq_left_of_ae hzero

private theorem localEnergy_abs_exterior_integral_symm {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K) (t : ℝ) (U : Set (Space d))
    (u w : Space d → ℝ) :
    (∫ z in Uᶜ ×ˢ U, |energyIntegrand K t u w z|) =
      ∫ z in U ×ˢ Uᶜ, |energyIntegrand K t u w z| := by
  let μ : Measure (Space d) := (volume : Measure (Space d)).restrict U
  let ν : Measure (Space d) := (volume : Measure (Space d)).restrict Uᶜ
  have h := integral_prod_swap (μ := μ) (ν := ν)
    (fun z : Space d × Space d => |energyIntegrand K t u w z|)
  have hsym := localEnergy_abs_integrand_swap hK t u w
  rw [hsym] at h
  rw [show ν.prod μ = (volume : Measure (Space d × Space d)).restrict (Uᶜ ×ˢ U) from
        (space_pair_restrict_eq_prod Uᶜ U).symm,
    show μ.prod ν = (volume : Measure (Space d × Space d)).restrict (U ×ˢ Uᶜ) from
        (space_pair_restrict_eq_prod U Uᶜ).symm] at h
  exact h

/-- The complete absolute pair integral is controlled by the actual local
energy, the weighted tail, and the full `Hˢ` graph norm of a zero-exterior
test. The coefficient is selected before the kernel, time, and test. -/
theorem localEnergy_testPair_absIntegral_hs_bound {s «λ» Λ : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (D U : Set (Space d)) (hD : Bornology.IsBounded D)
    (hDmeas : MeasurableSet D) (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u : Space d → ℝ) (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s u < ∞) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d) (_hK : IsEllipticKernel s «λ» Λ K)
      (t : ℝ) (w : Space d → ℝ)
      (hw : MemHs s w)
      (_hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0),
      (∫ z : Space d × Space d, |energyIntegrand K t u w z|) ≤
        C * ‖Hs.ofMemHs s w hw‖ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hcross⟩ :=
    localEnergy_exterior_cross_absIntegral_bound hd hs hlambda hLambda
      D U hD hDmeas hU hDU δ hδ hsep
  obtain ⟨C₃, hC₃, hL1⟩ := localEnergy_test_l1_l2_bound D hD
  let E : ℝ := (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ)
  let T : ℝ := (weightedTailNorm s u).toReal
  let N : ℝ := ‖hu.2.1.toLp u‖
  let B : ℝ := C₁ * δ ^ (-2 * s) * N + C₂ * T * C₃
  let A : ℝ := Λ * E + 2 * Λ * B
  have hΛ : 0 ≤ Λ := le_trans hlambda.le hLambda
  have hE : 0 ≤ E := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hN : 0 ≤ N := norm_nonneg _
  have hδpow : 0 ≤ δ ^ (-2 * s) := Real.rpow_nonneg hδ.le _
  have hB : 0 ≤ B := by
    dsimp [B, T, N]
    positivity
  have hA : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg (mul_nonneg hΛ hE)
      (mul_nonneg (mul_nonneg (by norm_num) hΛ) hB)
  refine ⟨1 + A, by linarith only [hA], ?_⟩
  intro K hK t w hw hwzero
  let H : ℝ := ‖Hs.ofMemHs s w hw‖
  have hH : 0 ≤ H := norm_nonneg _
  have hnear := localEnergy_near_testPair_absIntegral_bound
    hd hK hlambda hLambda t D U u w hu hw
  have hnearH :
      (∫ z in energyInteraction D U, |energyIntegrand K t u w z|) ≤
        Λ * E * H := by
    calc
      (∫ z in energyInteraction D U, |energyIntegrand K t u w z|) ≤
          Λ * (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ) *
            (fractionalEnergy s Set.univ Set.univ w).toReal ^ (1 / 2 : ℝ) := hnear
      _ ≤ Λ * E * H := by
        apply mul_le_mul_of_nonneg_left (localEnergy_test_hs_norm_controls s D w hw).2
        exact mul_nonneg hΛ hE
  have hfar := hcross K hK t u w hu hext hutail hw hwzero
  let hwD : MemLp w 2 ((volume : Measure (Space d)).restrict D) :=
    hw.1.mono_measure Measure.restrict_le_self
  have hnorm := localEnergy_test_hs_norm_controls s D w hw
  have hwDnorm : ‖hwD.toLp w‖ ≤ H := by
    rw [Lp.norm_toLp]
    exact hnorm.1
  have hprod := localEnergy_local_product_l2_bound D u w hu.2.1 hwD
  have hprodH : (∫ x in D, |u x * w x|) ≤ N * H :=
    hprod.trans (mul_le_mul_of_nonneg_left hwDnorm (norm_nonneg _))
  have hL1H : (∫ x in D, |w x|) ≤ C₃ * H :=
    (hL1 w hwD).trans (mul_le_mul_of_nonneg_left hwDnorm hC₃.le)
  have htailReal : 0 ≤ (weightedTailNorm s u).toReal := ENNReal.toReal_nonneg
  have hlocalWeighted :
      C₁ * δ ^ (-2 * s) * (∫ x in D, |u x * w x|) ≤
        C₁ * δ ^ (-2 * s) * (N * H) :=
    mul_le_mul_of_nonneg_left hprodH (mul_nonneg hC₁.le hδpow)
  have htailWeighted :
      C₂ * (weightedTailNorm s u).toReal * (∫ x in D, |w x|) ≤
        C₂ * (weightedTailNorm s u).toReal * (C₃ * H) :=
    mul_le_mul_of_nonneg_left hL1H (mul_nonneg hC₂.le htailReal)
  have hcrossH : (∫ z in D ×ˢ Uᶜ, |energyIntegrand K t u w z|) ≤
      Λ * B * H := by
    calc
      (∫ z in D ×ˢ Uᶜ, |energyIntegrand K t u w z|) ≤
          Λ * (C₁ * δ ^ (-2 * s) * (∫ x in D, |u x * w x|) +
            C₂ * (weightedTailNorm s u).toReal * (∫ x in D, |w x|)) := hfar
      _ ≤ Λ * (C₁ * δ ^ (-2 * s) * (N * H) +
            C₂ * (weightedTailNorm s u).toReal * (C₃ * H)) :=
        mul_le_mul_of_nonneg_left (add_le_add hlocalWeighted htailWeighted) hΛ
      _ = Λ * B * H := by
        dsimp [B, T]
        ring
  have hfull := localEnergy_testPair_integrable hd hs hK hlambda hLambda
    t D U hD hDmeas hU hDU δ hδ hsep u w hu hext hutail hw hwzero
  have hfour := localEnergy_integral_four_regions U hU
    (fun z : Space d × Space d => |energyIntegrand K t u w z|) hfull.abs
  have hnearEq := localEnergy_near_ambient_abs_eq_interaction K t D U u w hwzero
  have hDU' : D ⊆ U := subset_closure.trans hDU
  have hcrossEq := localEnergy_exterior_ambient_abs_eq_cross K t D U hDU' u w hwzero
  have hswap := localEnergy_abs_exterior_integral_symm hK t U u w
  have hdoubleSub : Uᶜ ×ˢ Uᶜ ⊆ Dᶜ ×ˢ Dᶜ := by
    intro z hz
    exact ⟨fun hx => hz.1 (hDU' hx), fun hy => hz.2 (hDU' hy)⟩
  have hdouble := ae_restrict_of_ae_restrict_of_subset hdoubleSub
    (localEnergy_absIntegrand_zero_on_double_exterior K t D u w hwzero)
  have hdoubleInt :
      (∫ z in Uᶜ ×ˢ Uᶜ, |energyIntegrand K t u w z|) = 0 :=
    integral_eq_zero_of_ae hdouble
  have hdecomp :
      (∫ z : Space d × Space d, |energyIntegrand K t u w z|) =
        (∫ z in energyInteraction D U, |energyIntegrand K t u w z|) +
          2 * (∫ z in D ×ˢ Uᶜ, |energyIntegrand K t u w z|) := by
    calc
      (∫ z : Space d × Space d, |energyIntegrand K t u w z|) =
          (∫ z in U ×ˢ U, |energyIntegrand K t u w z|) +
            (∫ z in U ×ˢ Uᶜ, |energyIntegrand K t u w z|) +
            (∫ z in Uᶜ ×ˢ U, |energyIntegrand K t u w z|) +
            (∫ z in Uᶜ ×ˢ Uᶜ, |energyIntegrand K t u w z|) := hfour
      _ = _ := by simp only [hnearEq, hswap, hcrossEq, hdoubleInt]; ring
  have hcoeff : A ≤ 1 + A := by dsimp [A]; linarith only [hA]
  calc
    (∫ z : Space d × Space d, |energyIntegrand K t u w z|) =
        (∫ z in energyInteraction D U, |energyIntegrand K t u w z|) +
          2 * (∫ z in D ×ˢ Uᶜ, |energyIntegrand K t u w z|) := hdecomp
    _ ≤ Λ * E * H + 2 * (Λ * B * H) := by
      exact add_le_add hnearH (mul_le_mul_of_nonneg_left hcrossH (by norm_num))
    _ = A * H := by dsimp [A]; ring
    _ ≤ (1 + A) * H := mul_le_mul_of_nonneg_right hcoeff hH

end MathLeanDirichletHeatKernelBounds.Internal
