/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HarmonicExteriorEnergyStability
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalPoincare
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ZeroExteriorDensity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Elliptic
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! The localized harmonic replacement in the comparison of two barriers. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set Variational

/-- The weak energy harmonic solution with any global `Hˢ` exterior lift
is still globally in `Hˢ`. -/
theorem harmonic_exterior_memHs_exists {d : ℕ} (hd : 0 < d)
    {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1) {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (t : ℝ) (D : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (g : Space d → ℝ) (hg : MemHs s g) :
    ∃ v : Space d → ℝ, MemHs s v ∧ v =ᵐ[volume.restrict Dᶜ] g ∧
      ∀ p : HsZero d s D, energyForm K t v (Hs.toL2 s (p : Hs d s)) = 0 := by
  obtain ⟨C, _, hTail⟩ := weightedTailNorm_le_of_memLp_two hd hs
  have hgTail := (hTail g hg.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.1.eLpNorm_lt_top)
  have hgLocal : MemLocalEnergy s D univ g := by
    refine ⟨?_, hg.1.mono_measure Measure.restrict_le_self, ?_⟩
    · simpa only [Measure.restrict_univ] using hg.1.aemeasurable
    · exact (fractionalEnergy_mono s g (subset_univ D) Subset.rfl).trans_lt hg.2
  let G : InteractionLift d s D := ⟨g, hgLocal, hgTail⟩
  let F : (HsZero d s D) →L[ℝ] ℝ := 0
  let v := elliptic_exterior_solution hd hs hs₁ D hD hDb hK hlower hupper t F G
  refine ⟨v, ?_, elliptic_exterior_solution_exterior_ae hd hs hs₁ D hD hDb hK hlower hupper
    t F G, ?_⟩
  · let p := elliptic_exterior_correction hd hs hs₁ D hD hDb hK hlower hupper t F G
    exact hg.add s (Hs.memHs_rep s (p : Hs d s))
  · intro p
    exact (elliptic_exterior_solution_equation hd hs hs₁ D hD hDb hK hlower hupper
      t F G p).trans rfl

/-- The energy harmonic equation restricts to tests on a subdomain. -/
theorem energyForm_harmonic_on_subdomain {d : ℕ} {s : ℝ} {D U : Set (Space d)}
    (hUD : U ⊆ D) {K : Kernel d} {t : ℝ} {u : Space d → ℝ}
    (hForm : ∀ p : HsZero d s D, energyForm K t u (Hs.toL2 s (p : Hs d s)) = 0)
    (p : HsZero d s U) : energyForm K t u (Hs.toL2 s (p : Hs d s)) = 0 := by
  let w : Space d → ℝ := Hs.toL2 s (p : Hs d s)
  have hw : MemHs s w := Hs.memHs_rep s (p : Hs d s)
  have hwZero : w =ᵐ[volume.restrict Dᶜ] 0 :=
    ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hUD)
      (HsZero.exterior_ae_zero s U p)
  let q := HsZero.ofMemHs s D w hw hwZero
  exact (energyForm_congr_ae K t Filter.EventuallyEq.rfl
    (Hs.ofMemHs_ae s w hw).symm).trans (hForm q)

/-- In a bounded open subdomain, replace the difference of two harmonic
profiles by the second kernel's harmonic solution with the same exterior
values. The actual error is controlled by the first barrier's local
interaction energy and by the radius-scaled zero-exterior Poincaré estimate. -/
theorem harmonic_difference_local_replacement_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (γ : ℝ), 0 ≤ γ → ∀ (K₁ K₂ : Kernel d),
      IsEllipticKernel s lower upper K₁ → IsEllipticKernel s lower upper K₂ → ∀ (t : ℝ),
      (∀ x y : Space d, x ≠ y →
        |(K₁ t x y).toReal - (K₂ t x y).toReal| ≤ γ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) →
      ∀ (D U : Set (Space d)), IsOpen U → U ⊆ D →
      ∀ (x₀ : Space d) (R : ℝ), 0 < R → U ⊆ ball x₀ R →
      ∀ (u₁ u₂ : Space d → ℝ), MemHs s u₁ → MemHs s u₂ →
      (∀ p : HsZero d s D, energyForm K₁ t u₁ (Hs.toL2 s (p : Hs d s)) = 0) →
      (∀ p : HsZero d s D, energyForm K₂ t u₂ (Hs.toL2 s (p : Hs d s)) = 0) →
      ∃ v : Space d → ℝ, MemHs s v ∧ v =ᵐ[volume.restrict Uᶜ] u₁ - u₂ ∧
        (∀ p : HsZero d s U, energyForm K₂ t v (Hs.toL2 s (p : Hs d s)) = 0) ∧
        let w := u₁ - u₂ - v
        MemHs s w ∧ w =ᵐ[volume.restrict Uᶜ] 0 ∧
        (∀ p : HsZero d s U, energyForm K₂ t w (Hs.toL2 s (p : Hs d s)) =
          energyForm K₂ t u₁ (Hs.toL2 s (p : Hs d s)) -
            energyForm K₁ t u₁ (Hs.toL2 s (p : Hs d s))) ∧
        Real.sqrt (fractionalEnergy s univ univ w).toReal ≤
          (γ / lower) * Real.sqrt (fractionalEnergy s U univ u₁).toReal ∧
        (∫ x in ball x₀ R, |w x|) ≤
          C * R ^ ((d : ℝ) / 2 + s) * γ * Real.sqrt (fractionalEnergy s U univ u₁).toReal := by
  let V := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let P := (((4 : ℝ) ^ ((d : ℝ) + 2 * s) / (((3 : ℝ) ^ d - (2 : ℝ) ^ d) * V)) * V) ^
    (1 / 2 : ℝ)
  have hP : 0 ≤ P := by
    have hV : 0 < V := unit_ball_volume_real_pos hd
    have hGap : 0 < (3 : ℝ) ^ d - (2 : ℝ) ^ d :=
      sub_pos.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) hd.ne')
    exact Real.rpow_nonneg
      (mul_nonneg (div_nonneg (by positivity) (mul_nonneg hGap.le hV.le)) hV.le) _
  refine ⟨1 + P / lower, by positivity, ?_⟩
  intro γ hγ K₁ K₂ hK₁ hK₂ t hclose D U hU hUD x₀ R hR hUB u₁ u₂ hu₁ hu₂ hForm₁ hForm₂
  let u := u₁ - u₂
  have hu : MemHs s u := hu₁.sub s hu₂
  obtain ⟨v, hv, hvExt, hvForm⟩ := harmonic_exterior_memHs_exists hd hs hs₁ hK₂ hlower hupper
    t U hU (isBounded_ball.subset hUB) u hu
  let w := u - v
  have hw : MemHs s w := hu.sub s hv
  have hwExt : w =ᵐ[volume.restrict Uᶜ] 0 := by
    filter_upwards [hvExt] with x hx
    simp only [w, Pi.sub_apply, hx, sub_self, Pi.zero_apply]
  have hwForm (p : HsZero d s U) : energyForm K₂ t w (Hs.toL2 s (p : Hs d s)) =
      energyForm K₂ t u₁ (Hs.toL2 s (p : Hs d s)) -
        energyForm K₁ t u₁ (Hs.toL2 s (p : Hs d s)) := by
    let z : Space d → ℝ := Hs.toL2 s (p : Hs d s)
    have hz : MemHs s z := Hs.memHs_rep s (p : Hs d s)
    have hAdd₁ := energyForm_add_left hd hK₂ hlower hupper t w v z hw hv hz
    have hAdd₂ := energyForm_add_left hd hK₂ hlower hupper t u u₂ z hu hu₂ hz
    change energyForm K₂ t (u - v + v) z = _ at hAdd₁
    change energyForm K₂ t (u₁ - u₂ + u₂) z = _ at hAdd₂
    rw [sub_add_cancel, hvForm p, add_zero] at hAdd₁
    rw [sub_add_cancel, energyForm_harmonic_on_subdomain hUD hForm₂ p, add_zero] at hAdd₂
    rw [energyForm_harmonic_on_subdomain hUD hForm₁ p, sub_zero, hAdd₂, hAdd₁]
  have hwEnergy := zero_exterior_kernel_difference_fractionalEnergy_sqrt_le hd hK₁ hK₂
    hlower hupper hγ t hclose U u₁ w hu₁ hw hwExt hwForm
  refine ⟨v, hv, hvExt, hvForm, hw, hwExt, hwForm, hwEnergy, ?_⟩
  have hPoincare : (∫ x in ball x₀ R, |w x|) ≤
      P * R ^ ((d : ℝ) / 2 + s) * Real.sqrt (fractionalEnergy s univ univ w).toReal := by
    simpa only [Real.sqrt_eq_rpow] using
      poincare_zeroExterior_subdomain_l1 hd hs U hU.measurableSet x₀ hR hUB w hw hwExt
  have hRP : 0 ≤ R ^ ((d : ℝ) / 2 + s) := Real.rpow_nonneg hR.le _
  have hE : 0 ≤ Real.sqrt (fractionalEnergy s U univ u₁).toReal := Real.sqrt_nonneg _
  calc
    _ ≤ P * R ^ ((d : ℝ) / 2 + s) *
        ((γ / lower) * Real.sqrt (fractionalEnergy s U univ u₁).toReal) :=
      hPoincare.trans (mul_le_mul_of_nonneg_left hwEnergy (mul_nonneg hP hRP))
    _ = (P / lower) * R ^ ((d : ℝ) / 2 + s) * γ *
        Real.sqrt (fractionalEnergy s U univ u₁).toReal := by
      ring
    _ ≤ _ := by gcongr; linarith

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
