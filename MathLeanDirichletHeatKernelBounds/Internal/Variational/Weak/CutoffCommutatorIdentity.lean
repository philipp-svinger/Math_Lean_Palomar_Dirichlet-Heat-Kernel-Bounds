/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.RegionalEnergyFunctional

/-! The exact near/far commutator identity for spatial cutoff testing. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational
open MeasureTheory Set

variable {d : ℕ}

/-- The pointwise weak commutator, before any integration. -/
theorem energyIntegrand_cutoff_commutator (K : Kernel d) (t : ℝ)
    (η u v : Space d → ℝ) (z : Space d × Space d) :
    energyIntegrand K t (fun x => η x * u x) v z -
        energyIntegrand K t u (fun x => η x * v x) z =
      (η z.1 - η z.2) * (u z.2 * v z.1 - u z.1 * v z.2) *
        (K t z.1 z.2).toReal := by
  simp only [energyIntegrand]
  ring

private theorem cutoff_form_product (K : Kernel d) (t : ℝ)
    (u v : Space d → ℝ) (hint : Integrable (energyIntegrand K t u v) volume) :
    energyForm K t u v =
      (1 / 2 : ℝ) * ∫ z : Space d × Space d, energyIntegrand K t u v z := by
  exact congrArg (fun r : ℝ => (1 / 2 : ℝ) * r)
    (integral_space_pair_eq_iterated _ hint).symm

private theorem cutoff_half_decomposition (F P N C : ℝ)
    (hF : F = (1 / 2 : ℝ) * P) (hP : P = N + 2 * C) :
    F = (1 / 2 : ℝ) * N + C := by
  linarith only [hF, hP]

/-- A supported test splits the physical form into the regional half form and
one oriented cross integral. Symmetry cancels the factor two. -/
theorem energyForm_eq_regional_add_cross {s lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K) (t : ℝ)
    (D N : Set (Space d)) (hN : MeasurableSet N) (hDN : D ⊆ N)
    (u v : Space d → ℝ)
    (hv : v =ᵐ[volume.restrict Dᶜ] 0)
    (hint : Integrable (energyIntegrand K t u v) volume) :
    energyForm K t u v = localInteractionPair K t N N u v +
      ∫ z in D ×ˢ Nᶜ, energyIntegrand K t u v z := by
  rw [localInteractionPair_regional]
  exact cutoff_half_decomposition _ _ _ _ (cutoff_form_product K t u v hint)
    (localEnergy_full_integral_decomposition hK t D N hN hDN u v hv hint)

private theorem cutoff_commutator_rearrange (A B N M X Y F : ℝ)
    (hA : A = N + X) (hB : B = M + Y) (hF : X - Y = F) :
    A - B = N - M + F := by
  linarith only [hA, hB, hF]

/-- For integrable physical pairings, the cutoff commutator has its actual
regional difference and a positive far-source term, without an extra factor
two. These integrability premises are supplied by local energy and separated
tail estimates in the localization construction. -/
theorem energyForm_cutoff_commutator {s lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K) (t : ℝ)
    (D N : Set (Space d)) (hD : MeasurableSet D) (hN : MeasurableSet N)
    (hDN : D ⊆ N) (η u v : Space d → ℝ)
    (hη : ∀ x ∉ N, η x = 0) (hv : ∀ x ∉ D, v x = 0)
    (hcut : Integrable (energyIntegrand K t (fun x => η x * u x) v) volume)
    (hraw : Integrable (energyIntegrand K t u (fun x => η x * v x)) volume) :
    IntegrableOn (fun x => η x * (∫ y in Nᶜ, u y * (K t x y).toReal) * v x) D volume ∧
    energyForm K t (fun x => η x * u x) v -
        energyForm K t u (fun x => η x * v x) =
      localInteractionPair K t N N (fun x => η x * u x) v -
        localInteractionPair K t N N u (fun x => η x * v x) +
          ∫ x in D, η x * (∫ y in Nᶜ, u y * (K t x y).toReal) * v x := by
  have hvAE : v =ᵐ[volume.restrict Dᶜ] 0 :=
    ae_restrict_of_forall_mem hD.compl (fun x hx => hv x hx)
  have hηvAE : (fun x => η x * v x) =ᵐ[volume.restrict Dᶜ] 0 := by
    filter_upwards [hvAE] with x hx
    exact (congrArg (fun r : ℝ => η x * r) hx).trans (mul_zero _)
  have hA := energyForm_eq_regional_add_cross hK t D N hN hDN
    (fun x => η x * u x) v hvAE hcut
  have hB := energyForm_eq_regional_add_cross hK t D N hN hDN
    u (fun x => η x * v x) hηvAE hraw
  let P : Space d × Space d → ℝ :=
    fun z => η z.1 * v z.1 * (u z.2 * (K t z.1 z.2).toReal)
  have hcross : (fun z => energyIntegrand K t (fun x => η x * u x) v z -
      energyIntegrand K t u (fun x => η x * v x) z) =ᵐ[
        volume.restrict (D ×ˢ Nᶜ)] P := by
    filter_upwards [ae_restrict_mem (hD.prod hN.compl)] with z hz
    have hηy := hη z.2 hz.2
    have hvy : v z.2 = 0 := hv z.2 (fun hy => hz.2 (hDN hy))
    simp only [energyIntegrand, P, hηy, hvy]
    ring
  have hP : Integrable P (volume.restrict (D ×ˢ Nᶜ)) :=
    (hcut.integrableOn.sub hraw.integrableOn).congr hcross
  have hPprod : Integrable P ((volume.restrict D).prod (volume.restrict Nᶜ)) := by
    rwa [← space_pair_restrict_eq_prod]
  have hsection (x : Space d) : (∫ y in Nᶜ, P (x, y)) =
      η x * (∫ y in Nᶜ, u y * (K t x y).toReal) * v x := by
    change (∫ y in Nᶜ, (η x * v x) * (u y * (K t x y).toReal)) = _
    rw [integral_const_mul]
    ring
  have hsource : IntegrableOn
      (fun x => η x * (∫ y in Nᶜ, u y * (K t x y).toReal) * v x) D volume := by
    exact hPprod.integral_prod_left.congr (Filter.Eventually.of_forall hsection)
  have hcrossIntegral :
      (∫ z in D ×ˢ Nᶜ, energyIntegrand K t (fun x => η x * u x) v z) -
        (∫ z in D ×ˢ Nᶜ, energyIntegrand K t u (fun x => η x * v x) z) =
          ∫ x in D, η x * (∫ y in Nᶜ, u y * (K t x y).toReal) * v x := by
    calc
      _ = ∫ z in D ×ˢ Nᶜ, energyIntegrand K t (fun x => η x * u x) v z -
          energyIntegrand K t u (fun x => η x * v x) z :=
        (integral_sub hcut.integrableOn hraw.integrableOn).symm
      _ = ∫ z in D ×ˢ Nᶜ, P z := integral_congr_ae hcross
      _ = ∫ x in D, ∫ y in Nᶜ, P (x, y) := by
        rw [space_pair_restrict_eq_prod]
        exact integral_prod P hPprod
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall hsection)
  exact ⟨hsource, cutoff_commutator_rearrange _ _ _ _ _ _ _ hA hB hcrossIntegral⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
