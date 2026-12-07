/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BoundedSourceOscillationStep
import Mathlib.Tactic.FieldSimp

/-! Physical scale and amplitude transport for the bounded-forcing step. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The step on a physical double ball keeps the actual exterior tail.
The forcing budget is divided by the physical time scale and multiplied
by the same amplitude as the solution. -/
theorem exists_bounded_source_physical_oscillation_step
    {d : ℕ} {s lower upper α γ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hαγ : α < γ) (hγmax : γ < min (2 * s) 1) :
    ∃ r E C : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ 0 < E ∧ E ≤ 1 ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R M : ℝ), 0 < R → 0 < M →
      ∀ (u f : SpaceTime d → ℝ),
        let I := Ioo (t₀ - R ^ (2 * s)) t₀
        let Q := I ×ˢ ball x₀ (2 * R)
        IsWeakSolution s (fun _ => K₀) I (ball x₀ (2 * R)) u f →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Q, |u z| ≤ M) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I, tail s R x₀ u t ≤ ENNReal.ofReal M) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Q, |f z| ≤ E * M / R ^ (2 * s)) →
        ∃ c : ℝ, |c| ≤ C * M ∧
          let J := Ioo (t₀ - (R * r) ^ (2 * s)) t₀
          (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ ball x₀ (2 * (R * r))),
            |u z - c| ≤ M * r ^ α) ∧
          ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
            tail s (R * r) x₀ (fun z => u z - c) t ≤ ENNReal.ofReal (M * r ^ α) := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  obtain ⟨r, E, C, hr, hr₄, hE, hE₁, hC, hStep⟩ :=
    exists_bounded_source_oscillation_step (d := d) hs hs₁ hds hlower hupper hα hαγ hγmax
  refine ⟨r, E, C, hr, hr₄, hE, hE₁, hC, ?_⟩
  intro K₀ hK hTrans t₀ x₀ R M hR hM u f I Q hu hLocal hTail hSource
  let J := Ioo (t₀ - (R * r) ^ (2 * s)) t₀
  let I₁ := Ioo (-1 : ℝ) 0
  let J₁ := Ioo (-(r ^ (2 * s))) 0
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let T := timeAffine t₀ R s hR
  let S := spatialAffine x₀ R hR O
  let P := spacetimeAffine t₀ x₀ R s hR O
  let K₁ (x y : Space d) :=
    ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (S x) (S y)
  let u₁ (z : SpaceTime d) := M⁻¹ * u (P z)
  let f₁ (z : SpaceTime d) := (R ^ (2 * s) / M) * f (P z)
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hTpre (a : ℝ) : T ⁻¹' Ioo (t₀ - a * R ^ (2 * s)) t₀ = Ioo (-a) 0 := by
    change timeAffine t₀ R s hR ⁻¹' Ioo (t₀ - a * R ^ (2 * s)) t₀ = _
    rw [timeAffine_preimage_Ioo]
    have hleft : T.symm (t₀ - a * R ^ (2 * s)) = -a := by
      rw [show T = timeAffine t₀ R s hR from rfl, timeAffine_symm_apply]
      field_simp [hRpow.ne']
      ring
    have hright : T.symm t₀ = 0 := by
      simp only [T, timeAffine_symm_apply, sub_self, mul_zero]
    exact congrArg₂ Ioo hleft hright
  have hIpre : T ⁻¹' I = I₁ := by simpa only [I, I₁, one_mul] using hTpre 1
  have hJpre : T ⁻¹' J = J₁ := by
    simpa only [J, J₁, Real.mul_rpow hR.le hr.le, mul_comm (R ^ (2 * s))]
      using hTpre (r ^ (2 * s))
  have hSzero : S 0 = x₀ := by simp [S, spatialAffine_apply]
  have hSpre (a : ℝ) : S ⁻¹' ball x₀ (R * a) = ball 0 a := by
    have h := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) a
    change S ⁻¹' ball (S 0) (R * a) = ball 0 a at h
    rwa [hSzero] at h
  have hDpre : S ⁻¹' ball x₀ (2 * R) = ball 0 2 := by
    simpa only [mul_comm R 2] using hSpre 2
  have hPpre (A : Set ℝ) (B : Set (Space d)) :
      P ⁻¹' (A ×ˢ B) = (T ⁻¹' A) ×ˢ (S ⁻¹' B) := rfl
  have hQpre : P ⁻¹' Q = I₁ ×ˢ ball 0 2 := by
    change P ⁻¹' (I ×ˢ ball x₀ (2 * R)) = _
    rw [hPpre, hIpre, hDpre]
  have hQsmallpre : P ⁻¹' (J ×ˢ ball x₀ (2 * (R * r))) = J₁ ×ˢ ball 0 (2 * r) := by
    rw [hPpre, hJpre, show 2 * (R * r) = R * (2 * r) by ring, hSpre]
  have hRescale := IsWeakSolution.rescale hd s hs (fun _ => K₀) I (ball x₀ (2 * R))
    u f hu t₀ x₀ R M hR hM O
  have hKRescale : energyFormScaledKernel (fun _ : ℝ => K₀) s t₀ x₀ R hR O =
      (fun _ => K₁) := rfl
  have hu₁ : IsWeakSolution s (fun _ => K₁) I₁ (ball 0 2) u₁ f₁ := by
    change IsWeakSolution s (energyFormScaledKernel (fun _ : ℝ => K₀) s t₀ x₀ R hR O)
      (T ⁻¹' I) (S ⁻¹' ball x₀ (2 * R)) u₁ f₁ at hRescale
    rwa [hKRescale, hIpre, hDpre] at hRescale
  have hK₁ : IsEllipticKernel s lower upper (fun _ => K₁) :=
    IsEllipticKernel.rescale hK t₀ x₀ R hR O
  have hTrans₁ (x y a : Space d) : K₁ (x + a) (y + a) = K₁ x y := by
    have hAdd (w : Space d) : S (w + a) = S w + R • O a := by
      simp [S, spatialAffine_apply, map_add, smul_add, add_assoc]
    simp only [K₁, hAdd, hTrans]
  have hLocal₁ : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I₁ ×ˢ ball 0 2),
      |u₁ z| ≤ 1 := by
    have h := spacetimeAffine_ae_pull t₀ x₀ R s hR O Q hLocal
    rw [hQpre] at h
    filter_upwards [h] with z hz
    change |M⁻¹ * u (P z)| ≤ 1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hM)]
    exact (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hM.le)).trans_eq
      (inv_mul_cancel₀ hM.ne')
  have hSource₁ : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I₁ ×ˢ ball 0 2),
      |f₁ z| ≤ E := by
    have h := spacetimeAffine_ae_pull t₀ x₀ R s hR O Q hSource
    rw [hQpre] at h
    filter_upwards [h] with z hz
    change |(R ^ (2 * s) / M) * f (P z)| ≤ E
    rw [abs_mul, abs_of_pos (div_pos hRpow hM)]
    exact (mul_le_mul_of_nonneg_left hz (div_nonneg hRpow.le hM.le)).trans_eq
      (by field_simp [hRpow.ne', hM.ne'])
  have hTailScale (A : Set ℝ) (hA : MeasurableSet A) (v : SpaceTime d → ℝ)
      (hv : AEStronglyMeasurable v ((volume : Measure (SpaceTime d)).restrict (A ×ˢ univ)))
      (a : ℝ) (ha : 0 < a) :
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (T ⁻¹' A),
        tail s a 0 (fun z => v (P z)) t = tail s (R * a) x₀ v (T t) := by
    exact (tailTimeNorm_spacetimeAffine_of_ae_eq_measurable hd hs ⊤ A hA
      v (hv.mk v) hv.ae_eq_mk hv.measurable_mk t₀ x₀ R hR O 0 a ha).1.mono
        (fun t ht => by
          change tail s a 0 (fun z => v (P z)) t = tail s (R * a) (S 0) v (T t) at ht
          rwa [hSzero] at ht)
  have huMeas := hu.2.2.2.1
  have hActual₁ := hTailScale I measurableSet_Ioo u huMeas 1 zero_lt_one
  have hTailPull := timeAffine_ae_pull t₀ R s hR I hTail
  change ∀ᵐ t ∂(volume : Measure ℝ).restrict (T ⁻¹' I),
    tail s R x₀ u (T t) ≤ ENNReal.ofReal M at hTailPull
  rw [hIpre] at hActual₁ hTailPull
  have hTail₁ : ∀ᵐ t ∂(volume : Measure ℝ).restrict I₁, tail s 1 0 u₁ t ≤ 1 := by
    filter_upwards [hActual₁, hTailPull] with t ht hBound
    rw [mul_one] at ht
    change tail s 1 0 (fun z => M⁻¹ * u (P z)) t ≤ 1
    rw [tail_smul, abs_of_pos (inv_pos.mpr hM), ht]
    exact (mul_le_mul' le_rfl hBound).trans_eq (by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hM.le), inv_mul_cancel₀ hM.ne',
        ENNReal.ofReal_one])
  obtain ⟨c₁, hc₁, hSmall₁, hSmallTail₁⟩ :=
    hStep K₁ hK₁ hTrans₁ u₁ f₁ hu₁ hLocal₁ hTail₁ hSource₁
  let c := M * c₁
  have hSmallEq (z : SpaceTime d) : u (P z) - c = M * (u₁ z - c₁) := by
    dsimp only [c, u₁]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
  have hJI : J ⊆ I := by
    have hrr : R * r ≤ R := mul_le_of_le_one_right hR.le (hr₄.trans (by norm_num))
    exact Ioo_subset_Ioo
      (sub_le_sub_left (Real.rpow_le_rpow (mul_nonneg hR.le hr.le) hrr (by positivity)) _) le_rfl
  refine ⟨c, ?_, ?_, ?_⟩
  · change |M * c₁| ≤ C * M
    rw [abs_mul, abs_of_pos hM, mul_comm C M]
    exact mul_le_mul_of_nonneg_left hc₁ hM.le
  · have hSmallPull : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (P ⁻¹' (J ×ˢ ball x₀ (2 * (R * r)))), |u₁ z - c₁| ≤ r ^ α := by
      rwa [hQsmallpre]
    have hSmall := spacetimeAffine_ae_push t₀ x₀ R s hR O
      (J ×ˢ ball x₀ (2 * (R * r))) hSmallPull
    filter_upwards [hSmall] with z hz
    change |u₁ (P.symm z) - c₁| ≤ r ^ α at hz
    have hExpr := hSmallEq (P.symm z)
    rw [P.apply_symm_apply] at hExpr
    rw [hExpr, abs_mul, abs_of_pos hM]
    exact mul_le_mul_of_nonneg_left hz hM.le
  · let w : SpaceTime d → ℝ := fun z => u z - c
    have hwMeas : AEStronglyMeasurable w (volume.restrict (J ×ˢ univ)) :=
      (huMeas.mono_measure (Measure.restrict_mono_set _ (prod_mono_left hJI))).sub
        aestronglyMeasurable_const
    have hwScale := hTailScale J measurableSet_Ioo w hwMeas r hr
    have hScaleW : (fun z => w (P z)) = fun z => M * (u₁ z - c₁) := funext hSmallEq
    rw [hJpre, hScaleW] at hwScale
    have hPhysicalPull : ∀ᵐ t ∂(volume : Measure ℝ).restrict (T ⁻¹' J),
        tail s (R * r) x₀ w (T t) ≤ ENNReal.ofReal (M * r ^ α) := by
      rw [hJpre]
      filter_upwards [hwScale, hSmallTail₁] with t ht hBound
      rw [← ht, tail_smul, abs_of_pos hM, ENNReal.ofReal_mul hM.le]
      exact mul_le_mul' le_rfl hBound
    have hPhysical := timeAffine_ae_push t₀ R s hR J hPhysicalPull
    filter_upwards [hPhysical] with t ht
    change tail s (R * r) x₀ w (T (T.symm t)) ≤ ENNReal.ofReal (M * r ^ α) at ht
    rwa [T.apply_symm_apply] at ht

end MathLeanDirichletHeatKernelBounds.Internal.Interior
