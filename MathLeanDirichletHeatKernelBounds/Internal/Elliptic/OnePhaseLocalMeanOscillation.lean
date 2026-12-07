/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseReplacementMass
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryLocalL2Holder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.QuadraticOscillationComparison
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCompactness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Mean oscillation for one-phase minima using only a local upper bound. See Ros-Oton–Weidner,
lines 845–985. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Set Metric Variational
open scoped ENNReal

private theorem localMean_square_split (a b c : ℝ) :
    (a-c)^2 ≤ 2*(a-b)^2 + 2*(b-c)^2 := by
  nlinarith only [sq_nonneg (a - 2*b + c)]

private theorem localMean_comparison
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (c A : ℝ) (hbound : ∀ᵐ x ∂μ, |g x - c| ≤ A) :
    (∫ x, |f x - ⨍ y, f y ∂μ|^2 ∂μ) ≤
      2 * (∫ x, |f x-g x|^2 ∂μ) + 2*A^2*μ.real univ := by
  have hfg : Integrable (fun x => (f x-g x)^2) μ :=
    (hf.sub hg).integrable_sq
  have hgc : Integrable (fun x => (g x-c)^2) μ :=
    (hg.sub (memLp_const c)).integrable_sq
  have hfc : Integrable (fun x => (f x-c)^2) μ :=
    (hf.sub (memLp_const c)).integrable_sq
  have hsplit : (∫ x, (f x-c)^2 ∂μ) ≤
      2 * (∫ x, (f x-g x)^2 ∂μ) + 2 * (∫ x, (g x-c)^2 ∂μ) := by
    calc
      _ ≤ ∫ x, 2*(f x-g x)^2 + 2*(g x-c)^2 ∂μ :=
        integral_mono_ae hfc ((hfg.const_mul 2).add (hgc.const_mul 2))
          (Filter.Eventually.of_forall (fun x => localMean_square_split _ _ _))
      _ = _ := by rw [integral_add (hfg.const_mul 2) (hgc.const_mul 2),
        integral_const_mul, integral_const_mul]
  have hsecond : (∫ x, (g x-c)^2 ∂μ) ≤ A^2*μ.real univ := by
    calc
      _ ≤ ∫ _ : α, A^2 ∂μ := by
        apply integral_mono_ae hgc (integrable_const _)
        filter_upwards [hbound] with x hx
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (g x-c)) hx 2
      _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hsecond_scaled : 2 * (∫ x, (g x-c)^2 ∂μ) ≤
      2 * (A^2*μ.real univ) :=
    mul_le_mul_of_nonneg_left hsecond (by norm_num : (0 : ℝ) ≤ 2)
  have hresult := (integral_sq_sub_average_le_const_error μ f hf c).trans
    (hsplit.trans (add_le_add_right hsecond_scaled
      (2 * (∫ x, (f x-g x)^2 ∂μ))))
  simpa only [sq_abs, mul_assoc] using hresult

private theorem localMean_holder_center
    {d : ℕ} {s rho R r H : ℝ} (hs : 0 < s)
    (hrho : 0 < rho) (hR : 0 < R) (hH : 0 ≤ H)
    (hr : r ≤ rho * R) (x₀ : Space d) (f : Space d → ℝ)
    (w : {x : Space d // x ∈ ball x₀ (rho*R)} → ℝ)
    (hae : ∀ᵐ x : {x : Space d // x ∈ ball x₀ (rho*R)}
      ∂(volume : Measure (Space d)).comap Subtype.val, f x.val = w x)
    (hholder : ∀ x y, |w x - w y| ≤ H * (‖x.val - y.val‖ / R) ^ s) :
    ∀ᵐ x ∂volume.restrict (ball x₀ r),
      |f x - w ⟨x₀, mem_ball_self (mul_pos hrho hR)⟩| ≤ H*(r/R)^s := by
  have hamb : ∀ᵐ x ∂volume.restrict (ball x₀ (rho*R)),
      ∀ hx : x ∈ ball x₀ (rho*R), f x = w ⟨x,hx⟩ := by
    apply (ae_restrict_iff_subtype measurableSet_ball).mpr
    filter_upwards [hae] with x hx
    intro _
    exact hx
  have hsub : ball x₀ r ⊆ ball x₀ (rho*R) := ball_subset_ball hr
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hamb,
    ae_restrict_mem measurableSet_ball] with x hx hxr
  rw [hx (hsub hxr)]
  exact (hholder ⟨x,hsub hxr⟩ ⟨x₀,mem_ball_self (mul_pos hrho hR)⟩).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hR.le)
        (div_le_div_of_nonneg_right (by
          simpa only [dist_eq_norm] using (mem_ball.mp hxr).le) hR.le) hs.le) hH)

private theorem localMean_holder_integral_coefficient
    {d : ℕ} (hd : 0 < d) {s r R H : ℝ} (hr : 0 < r) (hR : 0 < R) :
    2*(H*(r/R)^s)^2*(volume : Measure (Space d)).real (ball (0 : Space d) r) =
      (2*H^2*(volume : Measure (Space d)).real (ball 0 1)) *
        (r^(d : ℝ)*(r/R)^(2*s)) := by
  rw [ball_volume_real_eq_radius_pow hd 0 hr, mul_pow,
    ← Real.rpow_mul_natCast (div_nonneg hr.le hR.le) s 2,
    ← Real.rpow_natCast r d]
  norm_num only [Nat.cast_ofNat]
  rw [show s * (2 : ℝ) = 2*s by ring]
  ring

/-- Actual harmonic replacement and stationary local regularity control the
mean oscillation from a local bound. The comparison retains both the phase
error and its radius factor; no global upper bound on `u` is assumed. -/
theorem onePhase_local_mean_oscillation_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ rho C : ℝ, 0 < rho ∧ rho ≤ (1/16 : ℝ) ∧ 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
        (∀ x y a : Space d, K0 (x+a) (y+a) = K0 x y) →
      ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
      ∀ (u : InteractionLift d s D),
        (∀ᵐ x ∂volume, 0 ≤ u x) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ z : InteractionLift d s D,
        (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 u u q) +
          M*(volume (D ∩ {x | 0 < u x})).toReal ≤
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 z z q) +
          M*(volume (D ∩ {x | 0 < z x})).toReal) →
      ∀ (x₀ : Space d) (R : ℝ), 0 < R → ball x₀ R ⊆ D →
      ∀ H : ℝ, 0 ≤ H →
        (∀ᵐ x ∂volume.restrict (ball x₀ R), |u x| ≤ H) →
      ∀ r : ℝ, 0 < r → r ≤ rho*R →
        IntegrableOn (u : Space d → ℝ) (ball x₀ r) volume ∧
        IntegrableOn (fun x => |u x - ⨍ y in ball x₀ r, u y|^2)
          (ball x₀ r) volume ∧
        (∫ x in ball x₀ r, |u x - ⨍ y in ball x₀ r, u y|^2) ≤
          C*((H^2 + M*R^(2*s))*r^(d : ℝ)*(r/R)^(2*s) +
            M*R^((d : ℝ)+2*s)) := by
  obtain ⟨Cm,hCm,hreplace⟩ :=
    exists_interactionLift_harmonicReplacement_mass hd hs hs1 hlower hupper
  obtain ⟨rho,Ch,hrho,hrhoMax,hCh,hholder⟩ :=
    Elliptic.elliptic_stationary_local_l2_holder_exists hd hs hs1 hlower hupper
  let U : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let C : ℝ := max (2*Cm) (2*Ch^2*Cm*U)
  refine ⟨rho,C,hrho,hrhoMax,lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro K0 hK htrans D hD hbD u hu M hM hminimum x₀ R hR hBD H hH hlocal r hr hrsmall
  obtain ⟨v,_,hform,hvn,hierr,herr,hmass⟩ :=
    hreplace K0 hK D hD hbD x₀ R hR hBD M hM u hu hminimum H hH hlocal
  let B : Set (Space d) := ball x₀ R
  let vB : InteractionLift d s B :=
    ⟨(v : Space d → ℝ),v.localEnergy.mono hBD (Subset.refl _),v.tail⟩
  let F : ℝ := H^2+M*R^(2*s)
  have hF : 0 ≤ F := add_nonneg (sq_nonneg H)
    (mul_nonneg hM (Real.rpow_nonneg hR.le _))
  let A : ℝ := Real.sqrt (Cm*F)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hAsq : A^2 = Cm*F := Real.sq_sqrt (mul_nonneg hCm.le hF)
  have hmassA : (∫ x in B, (vB : Space d → ℝ) x ^ 2) ≤ A^2*R^d := by
    rw [hAsq]
    exact hmass
  obtain ⟨w,_,hwae,hwholder⟩ :=
    hholder K0 hK htrans x₀ R hR vB hform hvn A hA hmassA
  have hcenter := localMean_holder_center hs hrho hR (mul_nonneg hCh.le hA)
    hrsmall x₀ (v : Space d → ℝ) w hwae hwholder
  have hrR : r ≤ R := hrsmall.trans (mul_le_of_le_one_left hR.le
    (hrhoMax.trans (by norm_num : (1/16 : ℝ) ≤ 1)))
  have hrD : ball x₀ r ⊆ D := (ball_subset_ball hrR).trans hBD
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball x₀ r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have huL2 : MemLp (u : Space d → ℝ) 2 (volume.restrict (ball x₀ r)) :=
    u.localEnergy.2.1.mono_measure (Measure.restrict_mono_set volume hrD)
  have hvL2 : MemLp (v : Space d → ℝ) 2 (volume.restrict (ball x₀ r)) :=
    v.localEnergy.2.1.mono_measure (Measure.restrict_mono_set volume hrD)
  have hmain := localMean_comparison (volume.restrict (ball x₀ r)) huL2 hvL2
    (w ⟨x₀,mem_ball_self (mul_pos hrho hR)⟩) (Ch*A*(r/R)^s) hcenter
  rw [measureReal_restrict_apply_univ] at hmain
  have hrestrict : (∫ x in ball x₀ r, |u x-v x|^2) ≤ ∫ x, |u x-v x|^2 :=
    integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun x => sq_nonneg _) hierr
  have hE : 2*(∫ x in ball x₀ r, |u x-v x|^2) ≤ C*(M*R^((d : ℝ)+2*s)) := by
    calc
      _ ≤ 2*(Cm*M*R^((d : ℝ)+2*s)) :=
        mul_le_mul_of_nonneg_left (hrestrict.trans herr) (by norm_num)
      _ = (2*Cm)*(M*R^((d : ℝ)+2*s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg hM (Real.rpow_nonneg hR.le _))
  have hV : 2*(Ch*A*(r/R)^s)^2*(volume : Measure (Space d)).real (ball x₀ r) ≤
      C*(F*r^(d : ℝ)*(r/R)^(2*s)) := by
    have hvol : (volume : Measure (Space d)).real (ball x₀ r) =
        (volume : Measure (Space d)).real (ball 0 r) := by
      rw [ball_volume_real_eq_radius_pow hd x₀ hr,ball_volume_real_eq_radius_pow hd 0 hr]
    rw [hvol,localMean_holder_integral_coefficient hd hr hR]
    rw [mul_pow,hAsq]
    calc
      _ = (2*Ch^2*Cm*U)*(F*r^(d : ℝ)*(r/R)^(2*s)) := by dsimp [U]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (mul_nonneg hF (Real.rpow_nonneg hr.le _))
          (Real.rpow_nonneg (div_nonneg hr.le hR.le) _))
  refine ⟨huL2.integrable (by norm_num),?_,?_⟩
  · change Integrable (fun x => |u x - ⨍ y in ball x₀ r, u y|^2)
      (volume.restrict (ball x₀ r))
    simpa only [Pi.sub_apply, sq_abs] using
      (huL2.sub (memLp_const (⨍ y in ball x₀ r, u y))).integrable_sq
  · calc
      _ ≤ C*(M*R^((d : ℝ)+2*s)) + C*(F*r^(d : ℝ)*(r/R)^(2*s)) :=
        hmain.trans (add_le_add hE hV)
      _ = _ := by dsimp [F]; ring

end MathLeanDirichletHeatKernelBounds.Internal
