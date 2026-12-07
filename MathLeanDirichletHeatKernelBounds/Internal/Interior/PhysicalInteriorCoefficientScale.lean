/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalInteriorSourceHolder

/-! A fixed-radius cap lets ellipticity control shifts beyond the original local window. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Rescaling a kernel on a fixed physical radius cap preserves a structural
simultaneous-shift modulus. Short physical shifts use the given local modulus;
long shifts use the elliptic upper bound. -/
theorem isHolderKernelOn_rescale_centered_capped {d : ℕ} {s σ lower upper : ℝ}
    (hs : 0 < s) (hσ : 0 < σ) (hupper : 0 ≤ upper)
    (D : ℝ) (hD : 0 < D)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R) (hRD : R ≤ D)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (K : Kernel d)
    (hK : IsEllipticKernel s lower upper K)
    (hH : IsHolderKernelOn s σ upper (centeredCylinder s univ t₀ x₀ R) K) :
    IsHolderKernelOn s σ (2 * upper * max 1 (D ^ σ))
      (centeredCylinder s univ 0 0 1) (rescaleKernel K s t₀ x₀ R hR O) := by
  let m : ℝ := (d : ℝ) + 2 * s
  let e : ℝ := 2 * s
  let cap : ℝ := 2 * upper * max 1 (D ^ σ)
  let K₁ := rescaleKernel K s t₀ x₀ R hR O
  have he : 0 < e := by dsimp [e]; positivity
  have hp : 0 < R ^ m := Real.rpow_pos_of_pos hR _
  have hep : 0 < R ^ e := Real.rpow_pos_of_pos hR _
  have hRσD : R ^ σ ≤ D ^ σ := Real.rpow_le_rpow hR.le hRD hσ.le
  have hRσMax : R ^ σ ≤ max 1 (D ^ σ) := hRσD.trans (le_max_right _ _)
  have hPre : spacetimeAffine t₀ x₀ R s hR O ⁻¹'
        centeredCylinder s univ t₀ x₀ R = centeredCylinder s univ 0 0 1 := by
    simpa only [mul_one] using spacetimeAffine_preimage_centeredCylinder_mul_radius
      t₀ x₀ R s hR O (ρ := 1) one_pos
  have hK₁ : IsEllipticKernel s lower upper K₁ :=
    IsEllipticKernel.rescale hK t₀ x₀ R hR O
  have hpoint (t : ℝ) (x y : Space d) (hxy : x ≠ y) :
      (K₁ t x y).toReal ≤ upper / ‖x - y‖ ^ m := by
    have hbound := (hK₁.2.2 t x y hxy).2
    have hnonneg : 0 ≤ upper / ‖x - y‖ ^ m :=
      div_nonneg hupper (Real.rpow_nonneg (norm_nonneg _) _)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
      (ENNReal.toReal_ofReal hnonneg)
  have hspaceNorm (h : Space d) : ‖R • O h‖ = R * ‖h‖ := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hR, O.norm_map]
  rw [← hPre]
  intro t x y hx hy hxy τ hτ h hh
  have hx' : (timeAffine t₀ R s hR t, spatialAffine x₀ R hR O x) ∈
      centeredCylinder s univ t₀ x₀ R := hx
  have hy' : (timeAffine t₀ R s hR t, spatialAffine x₀ R hR O y) ∈
      centeredCylinder s univ t₀ x₀ R := hy
  have hSxy : spatialAffine x₀ R hR O x ≠ spatialAffine x₀ R hR O y :=
    (spatialAffine x₀ R hR O).injective.ne hxy
  have ht : timeAffine t₀ R s hR (t + τ) =
      timeAffine t₀ R s hR t + R ^ e * τ := by
    simp only [timeAffine_apply, e]
    ring
  have hS (z : Space d) : spatialAffine x₀ R hR O (z + h) =
      spatialAffine x₀ R hR O z + R • O h := by
    simp only [spatialAffine_apply, map_add, smul_add]
    abel
  have hnorm : ‖x - y‖ > 0 := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hden : ‖x - y‖ ^ m ≠ 0 := (Real.rpow_pos_of_pos hnorm _).ne'
  have hden0 : 0 ≤ ‖x - y‖ ^ m := Real.rpow_nonneg (norm_nonneg _) _
  have hsum : 0 ≤ ‖h‖ ^ σ + |τ| ^ (σ / e) := by positivity
  have hph : ‖R • O h‖ ^ σ = R ^ σ * ‖h‖ ^ σ := by
    rw [hspaceNorm h, Real.mul_rpow hR.le (norm_nonneg h)]
  have habs : |R ^ e * τ| = R ^ e * |τ| := by
    rw [abs_mul, abs_of_pos hep]
  have hpτ : |R ^ e * τ| ^ (σ / e) = R ^ σ * |τ| ^ (σ / e) := by
    rw [habs, Real.mul_rpow hep.le (abs_nonneg τ), ← Real.rpow_mul hR.le]
    congr 1
    dsimp [e]
    field_simp
  have hd : ‖spatialAffine x₀ R hR O x - spatialAffine x₀ R hR O y‖ =
      R * ‖x - y‖ := by
    simpa only [dist_eq_norm] using spatialAffine_dist x₀ R hR O x y
  have hfactor : R ^ m *
      (upper * (‖R • O h‖ ^ σ + |R ^ e * τ| ^ (σ / e)) /
        ‖spatialAffine x₀ R hR O x - spatialAffine x₀ R hR O y‖ ^ m) =
      (upper * R ^ σ) * (‖h‖ ^ σ + |τ| ^ (σ / e)) / ‖x - y‖ ^ m := by
    rw [hph, hpτ, hd, Real.mul_rpow hR.le hnorm.le]
    field_simp
  have hfactorCap : upper * R ^ σ ≤ cap := by
    dsimp [cap]
    calc
      upper * R ^ σ ≤ upper * max 1 (D ^ σ) :=
        mul_le_mul_of_nonneg_left hRσMax hupper
      _ ≤ 2 * upper * max 1 (D ^ σ) := by
        nlinarith [mul_nonneg hupper (show 0 ≤ max 1 (D ^ σ) by positivity)]
  by_cases hshort : ‖R • O h‖ < 1 ∧ |R ^ e * τ| < 1
  · rcases hshort with ⟨hshortSpace, hshortTime⟩
    have htimeNonpos : R ^ e * τ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hep.le hτ.2
    have htimeAbsNeg : |R ^ e * τ| = -(R ^ e * τ) := abs_of_nonpos htimeNonpos
    have hτ' : R ^ e * τ ∈ Ioc (-1 : ℝ) 0 := by
      rw [htimeAbsNeg] at hshortTime
      exact ⟨by linarith, htimeNonpos⟩
    have hh' : R • O h ∈ ball (0 : Space d) 1 := by
      simpa only [mem_ball, dist_zero_right] using hshortSpace
    have hKshift := hH
      (timeAffine t₀ R s hR t)
      (spatialAffine x₀ R hR O x) (spatialAffine x₀ R hR O y)
      hx' hy' hSxy (R ^ e * τ) hτ' (R • O h) hh'
    have hscaled := mul_le_mul_of_nonneg_left hKshift hp.le
    calc
      _ = R ^ m * |(K (timeAffine t₀ R s hR t + R ^ e * τ)
            (spatialAffine x₀ R hR O x + R • O h)
            (spatialAffine x₀ R hR O y + R • O h)).toReal -
          (K (timeAffine t₀ R s hR t)
            (spatialAffine x₀ R hR O x)
            (spatialAffine x₀ R hR O y)).toReal| := by
          simp [rescaleKernel, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal hp.le, ht, hS, ← mul_sub, abs_mul,
            abs_of_pos hp, m]
      _ ≤ R ^ m *
          (upper * (‖R • O h‖ ^ σ + |R ^ e * τ| ^ (σ / e)) /
            ‖spatialAffine x₀ R hR O x - spatialAffine x₀ R hR O y‖ ^ m) := hscaled
      _ = (upper * R ^ σ) * (‖h‖ ^ σ + |τ| ^ (σ / e)) / ‖x - y‖ ^ m := hfactor
      _ ≤ cap * (‖h‖ ^ σ + |τ| ^ (σ / e)) / ‖x - y‖ ^ m := by
          apply div_le_div_of_nonneg_right _ hden0
          exact mul_le_mul_of_nonneg_right hfactorCap hsum
  · have hlong : ¬ (‖R • O h‖ < 1) ∨ ¬ (|R ^ e * τ| < 1) :=
      not_and_or.mp hshort
    have hspacePow : 0 ≤ ‖h‖ ^ σ := Real.rpow_nonneg (norm_nonneg _) _
    have htimePow : 0 ≤ |τ| ^ (σ / e) := Real.rpow_nonneg (abs_nonneg τ) _
    have hscaleSum : 1 ≤ max 1 (D ^ σ) * (‖h‖ ^ σ + |τ| ^ (σ / e)) := by
      rcases hlong with hspaceLong | htimeLong
      · have hRnorm : 1 ≤ R * ‖h‖ := by rw [← hspaceNorm h]; exact le_of_not_gt hspaceLong
        have hDnorm : 1 ≤ D * ‖h‖ :=
          hRnorm.trans (mul_le_mul_of_nonneg_right hRD (norm_nonneg _))
        have hpow : 1 ≤ (D * ‖h‖) ^ σ := by
          have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (1 : ℝ)) hDnorm hσ.le
          simpa using h
        have hmul : (D * ‖h‖) ^ σ = D ^ σ * ‖h‖ ^ σ :=
          Real.mul_rpow hD.le (norm_nonneg _)
        have hbase : 1 ≤ D ^ σ * ‖h‖ ^ σ := by rw [← hmul]; exact hpow
        have hsumspace : ‖h‖ ^ σ ≤ ‖h‖ ^ σ + |τ| ^ (σ / e) :=
          le_add_of_nonneg_right htimePow
        exact hbase.trans (mul_le_mul (le_max_right 1 (D ^ σ)) hsumspace
          hspacePow (zero_le_one.trans (le_max_left _ _)))
      · have hσe : 0 < σ / e := div_pos hσ he
        have htime : 1 ≤ |R ^ e * τ| := le_of_not_gt htimeLong
        have hpow : 1 ≤ |R ^ e * τ| ^ (σ / e) := by
          have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (1 : ℝ)) htime hσe.le
          simpa using h
        have hbaseR : 1 ≤ R ^ σ * |τ| ^ (σ / e) := by rw [← hpτ]; exact hpow
        have hbase : 1 ≤ D ^ σ * |τ| ^ (σ / e) :=
          hbaseR.trans (mul_le_mul_of_nonneg_right hRσD htimePow)
        have hsumtime : |τ| ^ (σ / e) ≤ ‖h‖ ^ σ + |τ| ^ (σ / e) :=
          le_add_of_nonneg_left hspacePow
        exact hbase.trans (mul_le_mul (le_max_right 1 (D ^ σ)) hsumtime
          htimePow (zero_le_one.trans (le_max_left _ _)))
    have hlongCoeff : 2 * upper ≤ cap *
        (‖h‖ ^ σ + |τ| ^ (σ / e)) := by
      dsimp [cap]
      calc
        2 * upper = (2 * upper) * 1 := by ring
        _ ≤ (2 * upper) *
            (max 1 (D ^ σ) * (‖h‖ ^ σ + |τ| ^ (σ / e))) :=
          mul_le_mul_of_nonneg_left hscaleSum (by positivity)
        _ = 2 * upper * max 1 (D ^ σ) *
            (‖h‖ ^ σ + |τ| ^ (σ / e)) := by ring
    have hshiftNe : x + h ≠ y + h := by
      intro heq
      exact hxy (add_right_cancel heq)
    have hshiftBound := hpoint (t + τ) (x + h) (y + h) hshiftNe
    have hshiftDist : ‖(x + h) - (y + h)‖ = ‖x - y‖ := by
      congr 1
      abel
    rw [hshiftDist] at hshiftBound
    have hbaseBound := hpoint t x y hxy
    have hshiftNonneg : 0 ≤ (K₁ (t + τ) (x + h) (y + h)).toReal := by positivity
    have hbaseNonneg : 0 ≤ (K₁ t x y).toReal := by positivity
    have hdiff : |(K₁ (t + τ) (x + h) (y + h)).toReal -
        (K₁ t x y).toReal| ≤ 2 * upper / ‖x - y‖ ^ m := by
      calc
        _ ≤ |(K₁ (t + τ) (x + h) (y + h)).toReal| + |(K₁ t x y).toReal| :=
          by simpa only [sub_zero, zero_sub, abs_neg] using
            abs_sub_le (K₁ (t + τ) (x + h) (y + h)).toReal 0 (K₁ t x y).toReal
        _ = (K₁ (t + τ) (x + h) (y + h)).toReal + (K₁ t x y).toReal := by
          rw [abs_of_nonneg hshiftNonneg, abs_of_nonneg hbaseNonneg]
        _ ≤ upper / ‖x - y‖ ^ m + upper / ‖x - y‖ ^ m :=
          add_le_add hshiftBound hbaseBound
        _ = 2 * upper / ‖x - y‖ ^ m := by ring
    calc
      _ ≤ 2 * upper / ‖x - y‖ ^ m := hdiff
      _ ≤ cap * (‖h‖ ^ σ + |τ| ^ (σ / e)) / ‖x - y‖ ^ m :=
        div_le_div_of_nonneg_right hlongCoeff hden0

/-- The variable-kernel interior estimate in physical coordinates, with the constant allowed to
depend on a fixed radius cap. -/
theorem publicWeak_physical_interior_endpoint_holder_on_radius_cap_exists
    {d : ℕ} {s σ lower upper γ : ℝ} {q r : ℝ≥0∞}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 < σ) (hσs : σ < 2 * s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hγ : 0 < γ) (hγmax : γ < min (2 * s) 1)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hγF : γ ≤ 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q))
    (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R → R ≤ D →
        IsHolderKernelOn s σ upper (centeredCylinder s univ t₀ x₀ R) K →
      ∀ (u f : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        IsWeakSolution s K (backwardInterval s t₀ R) (ball x₀ R) u f →
        mixedLpNorm q r (backwardInterval s t₀ R) (ball x₀ R) f < ∞ →
        (∀ᵐ t ∂volume.restrict (backwardInterval s t₀ R),
          tail s (R / 2) x₀ u t ≤ ENNReal.ofReal T) →
        ∃ v : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn (centeredCylinder s univ t₀ x₀ (R / 2)) u v ∧
          ContinuousOn v (closure (centeredCylinder s univ t₀ x₀ (R / 2))) ∧
          parabolicHolderSeminorm s γ
            (closure (centeredCylinder s univ t₀ x₀ (R / 2))) v ≤
            ENNReal.ofReal (C * R ^ (-γ) *
              (R ^ (-(d : ℝ) / 2 - s) * (eLpNorm u 2 (volume.restrict
                  (backwardInterval s t₀ R ×ˢ ball x₀ R))).toReal + T +
                R ^ (2 * s - (2 * s * invExponent q + (d : ℝ) * invExponent r)) *
                  (mixedLpNorm q r (backwardInterval s t₀ R) (ball x₀ R) f).toReal)) := by
  have hupper0 : 0 ≤ upper := hlower.le.trans hupper
  let upperD : ℝ := 2 * upper * max 1 (D ^ σ)
  have hupperLe : upper ≤ upperD := by
    dsimp [upperD]
    have hmax : 1 ≤ max 1 (D ^ σ) := le_max_left _ _
    nlinarith [mul_nonneg hupper0 (sub_nonneg.mpr hmax)]
  have hlowerD : lower ≤ upperD := hupper.trans hupperLe
  obtain ⟨C, hC, hUnit⟩ := interior_holder_with_rescaled_kernel_exists
    hs hs₁ hds hσ hσs hlower hlowerD hγ hγmax hq hr hγF
  refine ⟨C, hC, ?_⟩
  intro K hK t₀ x₀ R hR hRD hKH u f T hT hWeak hF hTail
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let K₁ := rescaleKernel K s t₀ x₀ R hR O
  have hK' : IsEllipticKernel s lower upperD K := by
    rcases hK with ⟨hmeas, hsym, hell⟩
    refine ⟨hmeas, hsym, ?_⟩
    intro t x y hxy
    obtain ⟨hl, hu⟩ := hell t x y hxy
    refine ⟨hl, ?_⟩
    apply le_trans hu
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right hupperLe
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hKH' : IsHolderKernelOn s σ upperD
      (centeredCylinder s univ 0 0 1) K₁ := by
    dsimp [upperD, K₁]
    exact isHolderKernelOn_rescale_centered_capped hs hσ hupper0 D hD
      t₀ x₀ R hR hRD O K hK hKH
  exact hUnit K hK' t₀ x₀ R hR hKH' u f T hT hWeak hF hTail

end MathLeanDirichletHeatKernelBounds.Internal.Interior
end
