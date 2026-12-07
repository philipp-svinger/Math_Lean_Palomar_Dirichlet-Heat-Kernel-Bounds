/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InteriorCampanatoUnitData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalL1LocalBound
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderOscillationScaling
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenLocalDataTails
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData

/-! The physical interior Campanato estimate at radii up to the kernel shift scale. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

private theorem physicalCampanato_large_radius
    {R ρ z b p γ V A X CL Y : ℝ} (hR : 0 < R) (hzPos : 0 < z) (hz : z = ρ / R)
    (hb : 0 < b) (hZ : b ≤ z) (hpg : 0 ≤ p + γ) (hV : 0 < V)
    (hA : 0 ≤ A) (hX : 0 ≤ X) (hCL : 0 ≤ CL) (hAX : R ^ (-p) * X ≤ A)
    (hlarge : Y ≤ 2 * V⁻¹ * ρ ^ (-p) * X) :
    Y ≤ (CL + 2 * V⁻¹ * b ^ (-(p + γ))) * z ^ γ * A := by
  let CR := 2 * V⁻¹ * b ^ (-(p + γ))
  let C := CL + CR
  have hZpow : z ^ (-(p + γ)) ≤ b ^ (-(p + γ)) :=
    Real.rpow_le_rpow_of_nonpos hb hZ (neg_nonpos.mpr hpg)
  have hRpow : ρ ^ (-p) = R ^ (-p) * (z ^ (-(p + γ)) * z ^ γ) := by
    rw [← Real.rpow_add hzPos, show -(p + γ) + γ = -p by ring, ← Real.mul_rpow hR.le hzPos.le,
      show R * z = ρ by rw [hz]; field_simp [hR.ne']]
  calc
    _ ≤ _ := hlarge
    _ = (2 * V⁻¹ * z ^ (-(p + γ))) * z ^ γ * (R ^ (-p) * X) := by rw [hRpow]; ring
    _ ≤ CR * z ^ γ * A := by
      apply mul_le_mul _ hAX (by positivity) (by dsimp only [CR]; positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZpow (by positivity))
        (by positivity)
    _ ≤ C * z ^ γ * A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hCL) (by positivity)) hA

private theorem physicalCampanato_crop_budget
    {ℓ R β A T : ℝ} {Fc F : ℝ≥0∞}
    (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (hβ : 0 ≤ β)
    (hF : F < ∞) (hFc : Fc ≤ F) (hT : T ≤ A) (hA : R ^ β * F.toReal ≤ A)
    (C₀ Kt : ℝ) :
    C₀ * A + (T + Kt * (C₀ * A)) + (ENNReal.ofReal (ℓ ^ β) * Fc).toReal ≤
      (C₀ * (1 + Kt) + 2) * A := by
  have hForce : ℓ ^ β * Fc.toReal ≤ R ^ β * F.toReal :=
    mul_le_mul (Real.rpow_le_rpow hℓ.le hℓR hβ)
      (ENNReal.toReal_mono hF.ne hFc) ENNReal.toReal_nonneg (Real.rpow_nonneg (hℓ.le.trans hℓR) _)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hℓ.le _)]
  linarith only [hT, hA, hForce]

/-- The interior Campanato estimate on every smaller radius of a physical
cylinder with `R ≤ 1`. It measures its original L¹ mass, ordinary half-radius
tail and mixed source, including the endpoint forcing exponent. -/
theorem publicWeak_physical_interior_campanato_exists
    {d : ℕ} {s σ lower upper γ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 < σ) (hσs : σ < 2 * s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hγ : 0 < γ) (hγmax : γ < min (2 * s) 1)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hγF : γ ≤ 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R → R ≤ 1 →
        IsHolderKernelOn s σ upper (centeredCylinder s univ t₀ x₀ R) K →
      ∀ (u f : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        let I := backwardInterval s t₀ R
        let B := ball x₀ R
        let F := mixedLpNorm q r I B f
        let β := 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)
        let A := R ^ (-(d : ℝ) - 2 * s) * (eLpNorm u 1 (volume.restrict (I ×ˢ B))).toReal +
          T + R ^ β * F.toReal
        IsWeakSolution s K I B u f →
        F < ∞ →
        (∀ᵐ t ∂volume.restrict I, tail s (R / 2) x₀ u t ≤ ENNReal.ofReal T) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R →
          cylinderMeanOscillation s univ t₀ x₀ ρ u ≤ C * (ρ / R) ^ γ * A := by
  have hTwoS : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hTwoS.trans hds
  have hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s := by
    linarith only [hγ, hγF]
  let : ENNReal.HolderConjugate q q.conjExponent := ENNReal.HolderConjugate.conjExponent hq
  let : ENNReal.HolderConjugate r r.conjExponent := ENNReal.HolderConjugate.conjExponent hr
  obtain ⟨C₀, hC₀, hLocal⟩ := publicWeak_physical_L1_local_bound
    hd hs hs₁ hds q r q.conjExponent r.conjExponent hq hr hgap lower upper hlower hupper
  obtain ⟨R₀, C₁, hR₀, _, _, hC₁, hCamp⟩ :=
    publicWeak_bounded_interior_campanato_closedTop_exists (d := d) hs hs₁ hds hσ hσs
      hlower hupper hγ hγmax hq hr hγF
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let p : ℝ := (d : ℝ) + 2 * s
  let Kt := (2 : ℝ) ^ d * V
  let L := C₀ * (1 + Kt) + 2
  let b := R₀ / 4
  let CL := C₁ * L * (4 : ℝ) ^ γ
  let CR := 2 * V⁻¹ * b ^ (-(p + γ))
  let C := CL + CR
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hb : 0 < b := by dsimp only [b]; positivity
  have hC₀' : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hCL : 0 < CL := by dsimp only [CL, L, Kt]; positivity
  have hCR : 0 < CR := by dsimp only [CR]; positivity
  refine ⟨C, add_pos hCL hCR, ?_⟩
  intro K hK t₀ x₀ R hR hR₁ hKH u f T hT I B F β A hu hF hTail ρ hρ hρR
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hβ : 0 < β := hγ.trans_le hγF
  let ℓ := R / 4
  let M := C₀ * A
  let T₁ := T + Kt * M
  have hℓ : 0 < ℓ := by dsimp only [ℓ]; positivity
  have hℓR : ℓ ≤ R := by dsimp only [ℓ]; linarith
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hT₁ : 0 ≤ T₁ := by dsimp only [T₁, Kt]; positivity
  by_cases hρsmall : ρ ≤ ℓ * R₀
  · let J := backwardInterval s t₀ (R / 2)
    let D := ball x₀ (R / 2)
    let J₁ := backwardInterval s t₀ ℓ
    let D₁ := ball x₀ ℓ
    have hRhalf : R / 2 ≤ R := by linarith
    have hJI : J ⊆ I := backwardInterval_subset
      (sub_le_sub_left (radius_two_mul_s_mono hs (by positivity) hRhalf) _) le_rfl
    have hJ₁J : J₁ ⊆ J := backwardInterval_subset
      (sub_le_sub_left (radius_two_mul_s_mono hs hℓ (by dsimp only [ℓ]; linarith : ℓ ≤ R / 2)) _)
        le_rfl
    have hJ₁I : J₁ ⊆ I := hJ₁J.trans hJI
    have hD₁D : D₁ ⊆ D := ball_subset_ball (by dsimp only [ℓ]; linarith)
    have hD₁B : D₁ ⊆ B := ball_subset_ball hℓR
    have hReg := hLocal univ isOpen_univ K hK t₀ x₀ R hR u f
      (by simpa only [univ_inter] using hu)
      (by simp only [sdiff_univ, prod_empty, Measure.restrict_empty, ae_zero]; exact eventually_bot)
      T hT (by simpa only [univ_inter] using hF) hTail
    have hL : eLpNorm u ∞ (volume.restrict (J ×ˢ D)) ≤ ENNReal.ofReal M := by
      simpa only [centeredCylinder, univ_inter, J, D, I, B, F, A, M, β,
        sub_sub, add_comm ((d : ℝ) * invExponent r) (2 * s * invExponent q)] using hReg
    have hHeight : ∀ᵐ z ∂volume.restrict (J ×ˢ D), |u z| ≤ M := by
      have hbnd := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
      rw [ENNReal.toReal_ofReal hM] at hbnd
      exact (ae_abs_le_eLpNorm_top_toReal _ u (hL.trans_lt ENNReal.ofReal_lt_top)).mono
        fun _ hx => hx.trans hbnd
    have hTcrop : ∀ᵐ t ∂volume.restrict J₁, tail s ℓ x₀ u t ≤ ENNReal.ofReal T₁ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hJ₁I hTail,
        ae_restrict_of_ae_restrict_of_subset hJ₁J
          (ae_slices_of_ae_spacetime_restrict hHeight)] with t ht hLoc
      have h := tail_le_parent_tail_add_local_height hd hs hℓ (show 0 < R / 2 by positivity)
        (by dsimp only [ℓ]; linarith) x₀ u t M hM hLoc
      have hRatio : R / 2 / ℓ = 2 := by dsimp only [ℓ]; field_simp [hR.ne']; norm_num
      rw [hRatio] at h
      exact h.trans ((add_le_add ht le_rfl).trans_eq (by
        dsimp only [T₁, Kt, V]
        rw [ENNReal.ofReal_add hT (by positivity)]))
    have hW := IsWeakSolution.restrict s K I J₁ B D₁ u f hu isOpen_Ioo hJ₁I isOpen_ball hD₁B
    have hKHcrop : IsHolderKernelOn s σ upper (centeredCylinder s univ t₀ x₀ ℓ) K := by
      have hFit : centeredCylinder s (univ : Set (Space d)) t₀ x₀ ℓ ⊆
          centeredCylinder s univ t₀ x₀ R := centeredCylinder_mono hs hℓ hℓR
      intro t x y hx hy
      exact hKH t x y (hFit hx) (hFit hy)
    obtain ⟨hw, hku, hkuH, hMu, hTu, hFu⟩ :=
      publicWeak_interior_campanato_unit_data hd hs hσ (hlower.le.trans hupper) K hK
        t₀ x₀ hℓ (hℓR.trans hR₁) hKHcrop q r u f M T₁ hW
        (ae_restrict_of_ae_restrict_of_subset (prod_mono hJ₁J hD₁D) hHeight) hTcrop
    let Fc := mixedLpNorm q r J₁ D₁ f
    have hFc : Fc ≤ F := frozen_mixed_source_norm_mono q r hJ₁I hD₁B hu.2.2.2.2.1
    have hFcu : ENNReal.ofReal (ℓ ^ β) * Fc < ∞ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hFc.trans_lt hF)
    have hData := physicalCampanato_crop_budget hℓ hℓR hβ.le
      hF hFc (show T ≤ A from by
        dsimp only [A]
        exact (le_add_of_nonneg_left (by positivity)).trans
          (le_add_of_nonneg_right (by positivity)))
      (show R ^ β * F.toReal ≤ A from by
        dsimp only [A]; exact le_add_of_nonneg_left (by positivity)) C₀ Kt
    let η := ρ / ℓ
    have hη : 0 < η := div_pos hρ hℓ
    have hη₀ : η ≤ R₀ := (div_le_iff₀ hℓ).2 (by linarith only [hρsmall])
    have h := hCamp _ hku hkuH _ _ M T₁ hM hT₁ hw
      (by rw [hFu]; exact hFcu) hMu hTu 0 0 (by norm_num) (mem_ball_self (by norm_num))
      η hη hη₀
    rw [hFu] at h
    have hScale := cylinderMeanOscillation_spacetimeAffine t₀ x₀ ℓ s hℓ
      (LinearIsometryEquiv.refl ℝ (Space d)) hη u
    rw [show ℓ * η = ρ by dsimp only [η]; field_simp [hℓ.ne']] at hScale
    rw [hScale] at h
    have hηpow : η ^ γ = (4 : ℝ) ^ γ * (ρ / R) ^ γ := by
      rw [show η = 4 * (ρ / R) by dsimp only [η, ℓ]; ring,
        Real.mul_rpow (by norm_num) (by positivity)]
    calc
      _ ≤ C₁ * (L * A) * η ^ γ := h.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hData hC₁.le) (by positivity))
      _ = CL * (ρ / R) ^ γ * A := by rw [hηpow]; dsimp only [CL]; ring
      _ ≤ C * (ρ / R) ^ γ * A := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCR.le) (by positivity)) hA
  · let ν := (volume : Measure (SpaceTime d)).restrict (I ×ˢ B)
    let Q := centeredCylinder s (univ : Set (Space d)) t₀ x₀ ρ
    let X := (eLpNorm u 1 ν).toReal
    have hRfin : (volume : Measure (SpaceTime d)) (I ×ˢ B) ≠ ∞ := by
      have := interior_cylinder_volume_eq hd s t₀ x₀ hR
      rw [this]
      exact ENNReal.ofReal_ne_top
    let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hRfin
    have hz : u =ᵐ[volume.restrict (I ×ˢ (B \ B))] 0 := by
      simp [Filter.EventuallyEq]
    have hu₂ : MemLp u 2 ν := (Variational.publicWeak_localZero_regionalData hd hs
      (t₀ - R ^ (2 * s)) t₀ K B B u f hu measurableSet_ball hz).1
    have hu₁ : MemLp u 1 ν := hu₂.mono_exponent (by norm_num)
    have huI : IntegrableOn u (I ×ˢ B) volume := memLp_one_iff_integrable.1 hu₁
    have hQ : Q ⊆ I ×ˢ B := by
      simpa only [Q, centeredCylinder, univ_inter, I, B] using
        (centeredCylinder_mono (D := (univ : Set (Space d))) (t₀ := t₀) (x₀ := x₀) hs hρ hρR)
    have hInt := huI.mono_set hQ
    have hVol : (volume : Measure (SpaceTime d)) Q = ENNReal.ofReal (ρ ^ p * V) := by
      simpa only [Q, centeredCylinder, univ_inter, p, V] using interior_cylinder_volume_eq hd s t₀
        x₀ hρ
    have hVolpos : (volume : Measure (SpaceTime d)) Q ≠ 0 :=
      hVol.trans_ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hVolfin : (volume : Measure (SpaceTime d)) Q ≠ ∞ :=
      hVol.trans_ne ENNReal.ofReal_ne_top
    have hMass : (∫ z in Q, |u z|) ≤ X := by
      have hEq : (∫ z in I ×ˢ B, |u z|) = X := by
        dsimp only [X]
        rw [eLpNorm_one_eq_lintegral_eNorm huI.aestronglyMeasurable]
        simp only [Real.eNorm_eq_ofReal_abs]
        exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
          huI.abs.aestronglyMeasurable
      rw [← hEq]
      exact setIntegral_mono_set huI.abs (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall hQ)
    have hOsc := cylinderMeanOscillation_le_twice_error s univ t₀ x₀ ρ u
      hVolpos hVolfin hInt 0
    have hAux : cylinderMeanOscillation s univ t₀ x₀ ρ u ≤ 2 * V⁻¹ * ρ ^ (-p) * X := by
      have hVol' : (volume : Measure (SpaceTime d)).real Q = ρ ^ p * V := by
        rw [measureReal_def, hVol, ENNReal.toReal_ofReal (by positivity)]
      simp only [sub_zero, setAverage_eq, smul_eq_mul] at hOsc
      rw [show (volume : Measure (SpaceTime d)).real (centeredCylinder s univ t₀ x₀ ρ) =
        ρ ^ p * V from hVol'] at hOsc
      refine hOsc.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hMass (by positivity)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_)
      rw [mul_inv_rev, Real.rpow_neg hρ.le]
      ring
    let z := ρ / R
    have hzPos : 0 < z := div_pos hρ hR
    have hZ : b ≤ z := by
      apply (le_div_iff₀ hR).2
      dsimp only [b, ℓ] at hρsmall ⊢
      linarith only [lt_of_not_ge hρsmall]
    have hAX : R ^ (-p) * X ≤ A := by
      change R ^ (-p) * (eLpNorm u 1 (volume.restrict (I ×ˢ B))).toReal ≤ A
      dsimp only [A]
      rw [show -(d : ℝ) - 2 * s = -p by dsimp only [p]; ring]
      have ha := add_nonneg hT (show 0 ≤ R ^ β * F.toReal by positivity)
      linarith only [ha]
    exact physicalCampanato_large_radius hR hzPos rfl hb hZ
      (by dsimp only [p]; linarith [Nat.cast_nonneg (α := ℝ) d])
      hV hA ENNReal.toReal_nonneg hCL.le hAX hAux

end MathLeanDirichletHeatKernelBounds.Internal.Interior
