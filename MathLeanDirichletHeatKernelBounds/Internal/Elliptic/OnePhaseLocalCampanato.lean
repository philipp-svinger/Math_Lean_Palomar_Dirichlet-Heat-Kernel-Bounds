/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseLocalMeanOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CampanatoScaleBalance
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SpatialL2OscillationToL1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Campanato decay for locally bounded one-phase minima. See Ros-Oton–Weidner, lines 925–985. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric Variational
open scoped ENNReal

private theorem localCampanato_exponent_eq (D s : ℝ)
    (hD : 0 < D) (hs : 0 < s) :
    s * (1 - (D + 2*s) / (D + 2*s + 2*s)) =
      2*s*s / (D + 4*s) := by
  have hden : D + 4*s ≠ 0 := ne_of_gt (by linarith only [hD, hs])
  rw [show D + 2*s + 2*s = D + 4*s by ring]
  field_simp [hden]; ring

private theorem localCampanato_ratio_power
    (D s r R : ℝ) (hr : 0 < r) (hR : 0 < R) :
    r^D * (r/R)^(2*s) = r^(D + 2*s) * R^(-2*s) := by
  calc
    r^D * (r/R)^(2*s) = (r^D * r^(2*s)) * (R^(2*s))⁻¹ := by
      rw [Real.div_rpow hr.le hR.le, div_eq_mul_inv, mul_assoc]
    _ = r^(D + 2*s) * R^(-2*s) := by
      rw [← Real.rpow_add hr, show -2*s = -(2*s) by ring,
        Real.rpow_neg hR.le]

private theorem localCampanato_ball_subset_two
    {d : ℕ} {x₀ : Space d} (hx₀ : x₀ ∈ ball (0 : Space d) 1)
    {R : ℝ} (hR : R ≤ (1 / 4 : ℝ)) :
    ball x₀ R ⊆ ball (0 : Space d) 2 := by
  intro y hy
  rw [mem_ball] at hx₀ hy ⊢
  calc
    dist y 0 ≤ dist y x₀ + dist x₀ 0 := dist_triangle y x₀ 0
    _ < R + 1 := add_lt_add hy hx₀
    _ ≤ 2 := by linarith only [hR]

private theorem localCampanato_ball_subset_domain
    {d : ℕ} {D : Set (Space d)} (hBD : ball (0 : Space d) 2 ⊆ D)
    {x₀ : Space d} (hx₀ : x₀ ∈ ball (0 : Space d) 1)
    {R : ℝ} (hR : R ≤ (1 / 4 : ℝ)) : ball x₀ R ⊆ D :=
  (localCampanato_ball_subset_two hx₀ hR).trans hBD

/-- Uniform unnormalized L² Campanato decay for actual local-bound one-phase
minima, in every dimension and for the full range `0 < s < 1`. The radius
and constant are fixed before the kernel, domain, minimum, penalty, or local
bound. The theorem consumes the actual minimum and produces its oscillation
estimate; no harmonicity or Campanato estimate is assumed. -/
theorem onePhase_local_campanato_l2_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ r₀ ≤ (1/4 : ℝ) ∧ 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
      (∀ x y a : Space d, K0 (x+a) (y+a) = K0 x y) →
      ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
      ball (0 : Space d) 2 ⊆ D →
      ∀ (u : InteractionLift d s D),
        (∀ᵐ x ∂volume, 0 ≤ u x) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ z : InteractionLift d s D,
        (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 u u q) +
            M*(volume (D ∩ {x | 0 < u x})).toReal ≤
          (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 z z q) +
            M*(volume (D ∩ {x | 0 < z x})).toReal) →
      ∀ H : ℝ, 0 ≤ H →
        (∀ᵐ x ∂volume.restrict (ball (0 : Space d) 2), |u x| ≤ H) →
      ∀ x₀ : Space d, x₀ ∈ ball (0 : Space d) 1 →
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        IntegrableOn (u : Space d → ℝ) (ball x₀ r) volume ∧
        IntegrableOn (fun x => |u x - ⨍ y in ball x₀ r, u y|^2)
          (ball x₀ r) volume ∧
        (∫ x in ball x₀ r, |u x - ⨍ y in ball x₀ r, u y|^2) ≤
          C*(H^2 + M)*r^((d : ℝ) + 2*(2*s*s / ((d : ℝ) + 4*s))) := by
  obtain ⟨rho, Cmean, hrho, hrhoMax, hCmean, hmean⟩ :=
    onePhase_local_mean_oscillation_exists hd hs hs1 hlower hupper
  have hdreal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨rstar, hrstar, hscale⟩ :=
    campanato_balanced_scale_choice (d : ℝ) s s rho (1/4 : ℝ)
      hdreal hs hs hrho (by norm_num)
  let a : ℝ := ((d : ℝ) + 2*s) / ((d : ℝ) + 2*s + 2*s)
  have hbeta : s*(1-a) = 2*s*s / ((d : ℝ) + 4*s) :=
    localCampanato_exponent_eq (d : ℝ) s hdreal hs
  refine ⟨min rstar (1/4), 2*Cmean,
    lt_min hrstar (by norm_num), min_le_right _ _,
    mul_pos (by norm_num) hCmean, ?_⟩
  intro K0 hK htrans D hD hbD hBD u hu M hM hminimum H hH hlocal
    x₀ hx₀ r hr hrr₀
  have hrrstar : r ≤ rstar := hrr₀.trans (min_le_left _ _)
  obtain ⟨hRpos, hRmax, hrsmall, hbalance⟩ := hscale r hr hrrstar
  let R : ℝ := r^a
  have hR : 0 < R := by simpa only [R] using hRpos
  have hRquarter : R ≤ (1/4 : ℝ) := by simpa only [R] using hRmax
  have hRle1 : R ≤ 1 := hRquarter.trans (by norm_num)
  have hbalance' :
      r^((d : ℝ)+2*s)*R^(-2*s) + R^((d : ℝ)+2*s) =
        2*r^((d : ℝ)+2*(2*s*s / ((d : ℝ)+4*s))) := by
    change r^((d : ℝ)+2*s)*(r^a)^(-2*s) +
      (r^a)^((d : ℝ)+2*s) = _
    rw [← hbeta]
    exact hbalance
  have hballD : ball x₀ R ⊆ D :=
    localCampanato_ball_subset_domain hBD hx₀ hRquarter
  have hballTwo : ball x₀ R ⊆ ball (0 : Space d) 2 :=
    localCampanato_ball_subset_two hx₀ hRquarter
  have hlocalR : ∀ᵐ x ∂volume.restrict (ball x₀ R), |u x| ≤ H :=
    ae_restrict_of_ae_restrict_of_subset hballTwo hlocal
  have hrsmall' : r ≤ rho*R := by simpa only [R] using hrsmall
  obtain ⟨huInt, hoscInt, hosc⟩ :=
    hmean K0 hK htrans D hD hbD u hu M hM hminimum
      x₀ R hR hballD H hH hlocalR r hr hrsmall'
  have hRpow : R^(2*s) ≤ 1 := by
    calc
      R^(2*s) ≤ (1 : ℝ)^(2*s) :=
        Real.rpow_le_rpow hR.le hRle1 (by linarith only [hs])
      _ = 1 := by rw [Real.one_rpow]
  let F : ℝ := H^2 + M*R^(2*s)
  let A : ℝ := r^((d : ℝ))*(r/R)^(2*s)
  let B : ℝ := R^((d : ℝ)+2*s)
  have hFle : F ≤ H^2 + M := by
    have hMpow : M*R^(2*s) ≤ M := by
      calc
        M*R^(2*s) ≤ M*1 := mul_le_mul_of_nonneg_left hRpow hM
        _ = M := by ring
    dsimp [F]
    exact add_le_add (le_refl (H^2)) hMpow
  have hMle : M ≤ H^2+M := by nlinarith only [sq_nonneg H]
  have hAnonneg : 0 ≤ A :=
    mul_nonneg (Real.rpow_nonneg hr.le _)
      (Real.rpow_nonneg (div_nonneg hr.le hR.le) _)
  have hBnonneg : 0 ≤ B := Real.rpow_nonneg hR.le _
  have hterms : F*A + M*B ≤ (H^2+M)*(A+B) := by
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right hFle hAnonneg)
      (mul_le_mul_of_nonneg_right hMle hBnonneg)
  have hbalancedSum : A+B =
      2*r^((d : ℝ)+2*(2*s*s / ((d : ℝ)+4*s))) := by
    change r^((d : ℝ))*(r/R)^(2*s) + R^((d : ℝ)+2*s) =
      2*r^((d : ℝ)+2*(2*s*s / ((d : ℝ)+4*s)))
    rw [localCampanato_ratio_power (d : ℝ) s r R hr hR]
    exact hbalance'
  have hsourceTerms :
      (H^2+M*R^(2*s))*r^((d : ℝ))*(r/R)^(2*s) +
        M*R^((d : ℝ)+2*s) = F*A+M*B := by
    dsimp [F, A, B]
    ring
  refine ⟨huInt, hoscInt, hosc.trans ?_⟩
  calc
    Cmean*((H^2+M*R^(2*s))*r^((d : ℝ))*(r/R)^(2*s) +
        M*R^((d : ℝ)+2*s)) ≤
        Cmean*((H^2+M)*(A+B)) :=
      mul_le_mul_of_nonneg_left (hsourceTerms.le.trans hterms) hCmean.le
    _ = (2*Cmean)*(H^2+M)*
        r^((d : ℝ)+2*(2*s*s / ((d : ℝ)+4*s))) := by
      rw [hbalancedSum]
      ring

/-- The L¹ Campanato decay follows by applying finite-ball Cauchy--Schwarz
to the L² estimate produced by `onePhase_local_campanato_l2_exists`. -/
theorem onePhase_local_campanato_l1_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ r₀ ≤ (1/4 : ℝ) ∧ 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
      (∀ x y a : Space d, K0 (x+a) (y+a) = K0 x y) →
      ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
      ball (0 : Space d) 2 ⊆ D →
      ∀ (u : InteractionLift d s D),
        (∀ᵐ x ∂volume, 0 ≤ u x) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ z : InteractionLift d s D,
        (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 u u q) +
            M*(volume (D ∩ {x | 0 < u x})).toReal ≤
          (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 z z q) +
            M*(volume (D ∩ {x | 0 < z x})).toReal) →
      ∀ H : ℝ, 0 ≤ H →
        (∀ᵐ x ∂volume.restrict (ball (0 : Space d) 2), |u x| ≤ H) →
      ∀ x₀ : Space d, x₀ ∈ ball (0 : Space d) 1 →
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        IntegrableOn (u : Space d → ℝ) (ball x₀ r) volume ∧
        IntegrableOn (fun x => |u x - ⨍ y in ball x₀ r, u y|)
          (ball x₀ r) volume ∧
        (∫ x in ball x₀ r, |u x - ⨍ y in ball x₀ r, u y|) ≤
          C*(H + Real.sqrt M)*
            r^((d : ℝ) + (2*s*s / ((d : ℝ) + 4*s))) := by
  obtain ⟨r₀, C₂, hr₀, hr₀small, hC₂, hbound⟩ :=
    onePhase_local_campanato_l2_exists hd hs hs1 hlower hupper
  let V : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  let C₁ : ℝ := (C₂*V)^(1/2 : ℝ)
  have hC₁ : 0 < C₁ := Real.rpow_pos_of_pos (mul_pos hC₂ hV) _
  refine ⟨r₀, C₁, hr₀, hr₀small, hC₁, ?_⟩
  intro K0 hK htrans D hD hbD hBD u hu M hM hminimum H hH hlocal
    x₀ hx₀ r hr hrr₀
  obtain ⟨huInt, _hoscInt, hosc⟩ :=
    hbound K0 hK htrans D hD hbD hBD u hu M hM hminimum
      H hH hlocal x₀ hx₀ r hr hrr₀
  have hballD : ball x₀ r ⊆ D :=
    localCampanato_ball_subset_domain hBD hx₀ (hrr₀.trans hr₀small)
  let μ : Measure (Space d) := volume.restrict (ball x₀ r)
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have huL2 : MemLp (u : Space d → ℝ) 2 μ :=
    u.localEnergy.2.1.mono_measure
      (Measure.restrict_mono_set volume hballD)
  let f : Space d → ℝ := fun x => u x - ⨍ y in ball x₀ r, u y
  have hf : MemLp f 2 μ := huL2.sub (memLp_const (⨍ y in ball x₀ r, u y))
  let A : ℝ := C₂*(H^2+M)
  have hAnonneg : 0 ≤ A :=
    mul_nonneg hC₂.le (add_nonneg (sq_nonneg H) hM)
  have hbudget :
      (∫ x in ball x₀ r, |f x|^2) ≤
        A*r^((d : ℝ)+2*(2*s*s / ((d : ℝ)+4*s))) := by
    simpa only [A, f] using hosc
  have hraw := spatial_l2_ball_budget_to_l1 hd x₀ hr hAnonneg f hf hbudget
  have hroot : Real.sqrt (H^2+M) ≤ H + Real.sqrt M := by
    have hcross : 0 ≤ H*Real.sqrt M :=
      mul_nonneg hH (Real.sqrt_nonneg M)
    have hsquare : H^2+M ≤ (H+Real.sqrt M)^2 := by
      nlinarith only [hcross, Real.sq_sqrt hM]
    calc
      Real.sqrt (H^2+M) ≤ Real.sqrt ((H+Real.sqrt M)^2) :=
        Real.sqrt_le_sqrt hsquare
      _ = H+Real.sqrt M := by
        rw [Real.sqrt_sq_eq_abs,
          abs_of_nonneg (add_nonneg hH (Real.sqrt_nonneg M))]
  have hroot' : (H^2+M)^(1/2 : ℝ) ≤ H+Real.sqrt M := by
    simpa only [Real.sqrt_eq_rpow] using hroot
  have hcoeff :
      (A*V)^(1/2 : ℝ) ≤ C₁*(H+Real.sqrt M) := by
    calc
      (A*V)^(1/2 : ℝ) = ((C₂*V)*(H^2+M))^(1/2 : ℝ) := by
        dsimp [A]
        rw [show C₂*(H^2+M)*V = (C₂*V)*(H^2+M) by ring]
      _ = (C₂*V)^(1/2 : ℝ)*(H^2+M)^(1/2 : ℝ) :=
        Real.mul_rpow (mul_nonneg hC₂.le hV.le)
          (add_nonneg (sq_nonneg H) hM)
      _ ≤ C₁*(H+Real.sqrt M) := by
        change (C₂*V)^(1/2 : ℝ)*(H^2+M)^(1/2 : ℝ) ≤
          (C₂*V)^(1/2 : ℝ)*(H+Real.sqrt M)
        exact mul_le_mul_of_nonneg_left hroot'
          (Real.rpow_nonneg (mul_nonneg hC₂.le hV.le) _)
  have hresult :
      (∫ x in ball x₀ r, |u x - ⨍ y in ball x₀ r, u y|) ≤
        C₁*(H+Real.sqrt M)*
          r^((d : ℝ)+(2*s*s/((d : ℝ)+4*s))) := by
    have hraw' :
        (∫ x in ball x₀ r, |u x - ⨍ y in ball x₀ r, u y|) ≤
          (A*V)^(1/2 : ℝ)*
            r^((d : ℝ)+(2*s*s/((d : ℝ)+4*s))) := by
      simpa only [f] using hraw
    calc
      _ ≤ (A*V)^(1/2 : ℝ)*
          r^((d : ℝ)+(2*s*s/((d : ℝ)+4*s))) := hraw'
      _ ≤ C₁*(H+Real.sqrt M)*
          r^((d : ℝ)+(2*s*s/((d : ℝ)+4*s))) :=
        mul_le_mul_of_nonneg_right hcoeff
          (Real.rpow_nonneg hr.le _)
  refine ⟨huInt, ?_, hresult⟩
  change Integrable (fun x => |u x - ⨍ y in ball x₀ r, u y|) μ
  simpa only [f] using (hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).abs

end MathLeanDirichletHeatKernelBounds.Internal
