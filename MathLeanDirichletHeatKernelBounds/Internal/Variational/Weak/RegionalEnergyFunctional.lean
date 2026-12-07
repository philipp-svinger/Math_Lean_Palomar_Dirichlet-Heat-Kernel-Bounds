/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace

/-! Regional interaction pairings as actual bounded energy-dual functionals. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational
open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The half-normalized pairing on precisely the local interaction region. -/
def localInteractionPair (K : Kernel d) (t : ℝ) (D U : Set (Space d))
    (g v : Space d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ z in energyInteraction D U, energyIntegrand K t g v z

/-- On a regional set, the interaction pairing integrates all of `N × N`. -/
theorem localInteractionPair_regional (K : Kernel d) (t : ℝ) (N : Set (Space d))
    (g v : Space d → ℝ) :
    localInteractionPair K t N N g v =
      (1 / 2 : ℝ) * ∫ z in N ×ˢ N, energyIntegrand K t g v z := by
  have hset : energyInteraction N N = N ×ˢ N := by
    ext z
    simp only [energyInteraction, mem_sdiff, mem_prod, mem_compl_iff]
    tauto
  rw [localInteractionPair, hset]

private theorem regional_test_energy_le_norm (s : ℝ) (v : Hs d s) :
    (fractionalEnergy s univ univ (Hs.toL2 s v)).toReal ^ (1 / 2 : ℝ) ≤ ‖v‖ := by
  have hle : (fractionalEnergy s univ univ (Hs.toL2 s v)).toReal ≤ ‖v‖ ^ 2 := by
    rw [Hs.norm_sq_eq_energy]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [← Real.sqrt_eq_rpow]
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    using Real.sqrt_le_sqrt hle

/-- Local interaction energy alone bounds the functional on global energy
tests. No global energy or tail condition is required on the first input. -/
theorem localInteractionPair_bound {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (D U : Set (Space d)) (g : Space d → ℝ)
    (hg : MemLocalEnergy s D U g) (v : Hs d s) :
    |localInteractionPair K t D U g (Hs.toL2 s v)| ≤
      (Lambda / 2) * (fractionalEnergy s D U g).toReal ^ (1 / 2 : ℝ) * ‖v‖ := by
  have h := localEnergy_near_testPair_bound hd hK hlambda hLambda
    t D U g (Hs.toL2 s v) hg (Hs.memHs_rep s v)
  have he := regional_test_energy_le_norm s v
  have hc : 0 ≤ (Lambda / 2) *
      (fractionalEnergy s D U g).toReal ^ (1 / 2 : ℝ) :=
    mul_nonneg (div_nonneg (hlambda.le.trans hLambda) (by norm_num))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  calc
    |localInteractionPair K t D U g (Hs.toL2 s v)| ≤
        (Lambda / 2) * (fractionalEnergy s D U g).toReal ^ (1 / 2 : ℝ) *
          (fractionalEnergy s univ univ (Hs.toL2 s v)).toReal ^ (1 / 2 : ℝ) := by
      rw [localInteractionPair, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc
        _ ≤ (1 / 2 : ℝ) * (Lambda *
            (fractionalEnergy s D U g).toReal ^ (1 / 2 : ℝ) *
            (fractionalEnergy s univ univ (Hs.toL2 s v)).toReal ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he hc

/-- Additivity uses the actual almost-everywhere graph representatives and
absolute integrability of both local pair integrands. -/
theorem localInteractionPair_add_right {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (D U : Set (Space d)) (g : Space d → ℝ)
    (hg : MemLocalEnergy s D U g) (v w : Hs d s) :
    localInteractionPair K t D U g (Hs.toL2 s (v + w)) =
      localInteractionPair K t D U g (Hs.toL2 s v) +
        localInteractionPair K t D U g (Hs.toL2 s w) := by
  have hrep : (Hs.toL2 s (v + w) : Space d → ℝ) =ᵐ[volume]
      (fun x => Hs.toL2 s v x + Hs.toL2 s w x) := Lp.coeFn_add _ _
  have hpair := ae_pair_of_ae hrep hrep
  rw [← space_pair_volume_eq_prod] at hpair
  have heq : energyIntegrand K t g (Hs.toL2 s (v + w)) =ᵐ[
      volume.restrict (energyInteraction D U)]
      (fun z => energyIntegrand K t g (Hs.toL2 s v) z +
        energyIntegrand K t g (Hs.toL2 s w) z) := by
    filter_upwards [ae_restrict_of_ae hpair] with z hz
    simp only [energyIntegrand, hz.1, hz.2]
    ring
  have hv := localEnergy_near_testPair_integrable hd hK hlambda hLambda
    t D U g (Hs.toL2 s v) hg (Hs.memHs_rep s v)
  have hw := localEnergy_near_testPair_integrable hd hK hlambda hLambda
    t D U g (Hs.toL2 s w) hg (Hs.memHs_rep s w)
  simp only [localInteractionPair]
  rw [integral_congr_ae heq, integral_add hv hw]
  ring

/-- Homogeneity of the local pairing on actual graph representatives. -/
theorem localInteractionPair_smul_right {s : ℝ} (K : Kernel d)
    (t c : ℝ) (D U : Set (Space d)) (g : Space d → ℝ) (v : Hs d s) :
    localInteractionPair K t D U g (Hs.toL2 s (c • v)) =
      c * localInteractionPair K t D U g (Hs.toL2 s v) := by
  have hrep : (Hs.toL2 s (c • v) : Space d → ℝ) =ᵐ[volume]
      (fun x => c * Hs.toL2 s v x) := by
    filter_upwards [Lp.coeFn_smul c (Hs.toL2 s v)] with x hx
    exact hx
  have hpair := ae_pair_of_ae hrep hrep
  rw [← space_pair_volume_eq_prod] at hpair
  have heq : energyIntegrand K t g (Hs.toL2 s (c • v)) =ᵐ[
      volume.restrict (energyInteraction D U)]
      (fun z => c * energyIntegrand K t g (Hs.toL2 s v) z) := by
    filter_upwards [ae_restrict_of_ae hpair] with z hz
    simp only [energyIntegrand, hz.1, hz.2]
    ring
  simp only [localInteractionPair]
  rw [integral_congr_ae heq, integral_const_mul]
  ring

/-- The actual local pairing as a continuous dual functional on global Hˢ.
Its bound uses only the supplied regional interaction energy. -/
def localInteractionFunctional {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (D U : Set (Space d)) (g : Space d → ℝ)
    (hg : MemLocalEnergy s D U g) : Hs d s →L[ℝ] ℝ := by
  let F : Hs d s →ₗ[ℝ] ℝ := {
    toFun := fun v => localInteractionPair K t D U g (Hs.toL2 s v)
    map_add' := localInteractionPair_add_right hd hK hlambda hLambda t D U g hg
    map_smul' := fun c v => localInteractionPair_smul_right K t c D U g v }
  exact F.mkContinuous ((Lambda / 2) * (fractionalEnergy s D U g).toReal ^ (1 / 2 : ℝ))
    (fun v => localInteractionPair_bound hd hK hlambda hLambda t D U g hg v)

@[simp] theorem localInteractionFunctional_apply {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (D U : Set (Space d)) (g : Space d → ℝ)
    (hg : MemLocalEnergy s D U g) (v : Hs d s) :
    localInteractionFunctional hd hK hlambda hLambda t D U g hg v =
      localInteractionPair K t D U g (Hs.toL2 s v) := rfl

/-- Uniform operator norm bound, with the kernel normalization retained. -/
theorem localInteractionFunctional_norm_le {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (D U : Set (Space d)) (g : Space d → ℝ)
    (hg : MemLocalEnergy s D U g) :
    ‖localInteractionFunctional hd hK hlambda hLambda t D U g hg‖ ≤
      (Lambda / 2) * (fractionalEnergy s D U g).toReal ^ (1 / 2 : ℝ) := by
  apply (localInteractionFunctional hd hK hlambda hLambda t D U g hg).opNorm_le_bound
    (mul_nonneg (div_nonneg (hlambda.le.trans hLambda) (by norm_num))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  exact fun v => localInteractionPair_bound hd hK hlambda hLambda t D U g hg v

end MathLeanDirichletHeatKernelBounds.Internal.Variational
