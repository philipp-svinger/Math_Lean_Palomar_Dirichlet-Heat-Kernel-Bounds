/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseHarmonicReplacementL2
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.EllipticPhysicalInteriorHolder
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedEllipticBounds
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ConstantTailFormula
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.QuadraticOscillationComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Spatial mean oscillation of globally bounded nonnegative one-phase minima. See
`RosOton2024-main.tex`, lines 925–950. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Set Metric
open scoped ENNReal

private theorem boundedMean_square_split (a b c : ℝ) :
    (a-c)^2 ≤ 2*(a-b)^2 + 2*(b-c)^2 := by
  nlinarith only [sq_nonneg (a - 2*b + c)]

private theorem boundedMean_comparison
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
          (Filter.Eventually.of_forall (fun x => boundedMean_square_split _ _ _))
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

private theorem boundedMean_collect
    {a b C X Y E V : ℝ} (ha : a ≤ C) (hb : b ≤ C)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hE : E ≤ a * Y) (hV : V ≤ b * X)
    {I : ℝ} (hI : I ≤ E + V) : I ≤ C*(X+Y) := by
  calc
    I ≤ a*Y + b*X := hI.trans (add_le_add hE hV)
    _ ≤ C*Y + C*X := add_le_add
      (mul_le_mul_of_nonneg_right ha hY) (mul_le_mul_of_nonneg_right hb hX)
    _ = C*(X+Y) := by ring

private theorem boundedMean_scaled_error
    {p CL M R E : ℝ} (hR : 0 < R) (herror : E ≤ CL * M * (2 * R) ^ p) :
    2*E ≤ (2*CL*2^p)*(M*R^p) := by
  calc
    2*E ≤ 2*(CL*M*(2*R)^p) :=
      mul_le_mul_of_nonneg_left herror (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le]
      ring

private theorem boundedMean_tail_le_one
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (f : Space d → ℝ)
    (hf : ∀ᵐ x ∂volume, |f x| ≤ 1) :
    (tail s R x₀ (fun z => f z.2) 0).toReal ≤
      (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2*s) := by
  have hmono : tail s R x₀ (fun z => f z.2) 0 ≤
      tail s R x₀ (fun _ => (1 : ℝ)) 0 := by
    unfold tail
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hf] with y hy
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (by simpa only [abs_one] using hy) (Real.rpow_nonneg (norm_nonneg _) _))
  rw [tail_const_eq hd hs R hR x₀ 1 0, abs_one, one_mul] at hmono
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmono
  rw [ENNReal.toReal_ofReal (tail_radial_coefficient_pos hd hs).le] at ht
  exact ht

private theorem boundedMean_harmonic_bounds
    {d : ℕ} {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (B : Set (Space d)) (hB : IsOpen B) (hbB : Bornology.IsBounded B)
    (f : Space d → ℝ) (hf : MemLocalEnergy s B univ f)
    (hext : ∀ᵐ x ∂volume.restrict Bᶜ, 0 ≤ f x ∧ f x ≤ 1)
    (hform : ∀ p : HsZero d s B,
      energyForm K 0 f (Hs.toL2 s (p : Hs d s)) = 0) :
    ∀ᵐ x ∂volume, 0 ≤ f x ∧ f x ≤ 1 := by
  have htest (p : HsZero d s B) :
      energyForm K 0 f (Variational.energyTestRep p) = 0 :=
    (energyForm_congr_ae K 0 Filter.EventuallyEq.rfl
      (Variational.energyTestRep_spec hB.measurableSet p).1).trans (hform p)
  have hlo : (fun _ : Space d => (0 : ℝ)) ≤ᵐ[volume] f := by
    apply Variational.orderedElliptic_const_le hd hs B hB hbB hK hlower hupper
      0 0 f hf (hext.mono (fun _ hx => hx.1)) (0 : HsZero d s B →L[ℝ] ℝ)
    · intro p _
      simp only [_root_.zero_apply, le_refl]
    · intro p _
      rw [htest]
      exact le_rfl
  have hhi : f ≤ᵐ[volume] (fun _ : Space d => (1 : ℝ)) := by
    apply Variational.orderedElliptic_le_const hd hs B hB hbB hK hlower hupper
      0 1 f hf (hext.mono (fun _ hx => hx.2)) (0 : HsZero d s B →L[ℝ] ℝ)
    · intro p _
      simp only [_root_.zero_apply, le_refl]
    · intro p _
      rw [htest]
      exact le_rfl
  filter_upwards [hlo, hhi] with x hx hy
  exact ⟨hx,hy⟩

private theorem boundedMean_holder_center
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

private theorem boundedMean_holder_integral_coefficient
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

/-- The genuine spatial L² mean oscillation comparison for the globally
bounded initial barrier class. Constants are uniform over all kernels, domains,
minimizers, penalties, centers and radii. The integral is unnormalized. -/
theorem onePhase_bounded_mean_oscillation_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ rho C : ℝ, 0 < rho ∧ rho ≤ (1/4 : ℝ) ∧ 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
      (∀ x y a : Space d, K0 (x+a) (y+a) = K0 x y) →
      ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
      ∀ (u : Variational.InteractionLift d s D),
      (∀ᵐ x ∂volume, 0 ≤ u x ∧ u x ≤ 1) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ z : Variational.InteractionLift d s D,
        (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
        (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 u u y) +
            M*(volume (D ∩ {x | 0 < u x})).toReal ≤
          (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 z z y) +
            M*(volume (D ∩ {x | 0 < z x})).toReal) →
      ∀ (x₀ : Space d) (R : ℝ), 0 < R → ball x₀ (2*R) ⊆ D →
      ∀ r : ℝ, 0 < r → r ≤ rho*R →
        IntegrableOn (u : Space d → ℝ) (ball x₀ r) volume ∧
        IntegrableOn (fun x => |u x - ⨍ y in ball x₀ r, u y|^2)
          (ball x₀ r) volume ∧
        (∫ x in ball x₀ r, |u x - ⨍ y in ball x₀ r, u y|^2) ≤
          C*(r^(d : ℝ)*(r/R)^(2*s) + M*R^((d : ℝ)+2*s)) := by
  obtain ⟨CL,hCL,hreplace⟩ := exists_interactionLift_harmonicReplacement_l2 hd hs hs1 hlower
  obtain ⟨rho,CH,hrho,hrho1,hCH,hphysical⟩ :=
    elliptic_physical_interior_holder_exists hd hs hs1 hlower hupper
  let T : ℝ := (d : ℝ)*(volume : Measure (Space d)).real (ball 0 1)/(2*s)
  let H : ℝ := CH*(1+T)
  let a : ℝ := 2*CL*2^((d : ℝ)+2*s)
  let b : ℝ := 2*H^2*(volume : Measure (Space d)).real (ball 0 1)
  let C : ℝ := max a b
  have hT : 0 < T := tail_radial_coefficient_pos hd hs
  have hH : 0 < H := mul_pos hCH (by linarith only [hT])
  have ha : 0 < a := mul_pos (mul_pos (by norm_num) hCL) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨rho,C,hrho,hrho1,lt_of_lt_of_le ha (le_max_left _ _),?_⟩
  intro K0 hK htrans D hD hbD u hu M hM hminimum x₀ R hR hBD r hr hrsmall
  obtain ⟨v,q,hext,hdiff,hqD,hform,hgapD,hgapB,hbudget,herrorInt,herrorSet,herror⟩ :=
    hreplace upper (fun _ => K0) hK hupper 0 D hD hbD x₀ (2*R)
      (mul_pos (by norm_num) hR) hBD M hM u (hu.mono (fun _ hx => hx.1)) hminimum
  have hvlocal : MemLocalEnergy s (ball x₀ (2*R)) univ (v : Space d → ℝ) :=
    v.localEnergy.mono hBD (Subset.refl _)
  have hvext : ∀ᵐ x ∂volume.restrict (ball x₀ (2*R))ᶜ, 0 ≤ v x ∧ v x ≤ 1 := by
    filter_upwards [hext, ae_restrict_of_ae hu] with x hx hy
    rw [hx]
    exact hy
  have hvbounds := boundedMean_harmonic_bounds hd hs hK hlower hupper
    (ball x₀ (2*R)) isOpen_ball isBounded_ball v hvlocal hvext hform
  have hvabs : ∀ᵐ x ∂volume, |v x| ≤ 1 := by
    filter_upwards [hvbounds] with x hx
    rw [abs_of_nonneg hx.1]
    exact hx.2
  let f : Variational.InteractionLift d s (ball x₀ (2*R)) :=
    ⟨v,hvlocal,v.tail⟩
  obtain ⟨w,hwcont,hwae,hwholder⟩ := hphysical K0 hK htrans x₀ R hR f hform
    1 (by norm_num) (ae_restrict_of_ae hvabs)
  have htail : (tail s R x₀ (fun z => f z.2) 0).toReal ≤ T :=
    boundedMean_tail_le_one hd hs x₀ R hR v hvabs
  have hwH : ∀ x y, |w x-w y| ≤ H*(‖x.val-y.val‖/R)^s := by
    intro x y
    exact (hwholder x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right htail 1) hCH.le)
      (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hR.le) _))
  have hcenter := boundedMean_holder_center hs hrho hR hH.le hrsmall x₀
    (v : Space d → ℝ) w hwae hwH
  have hr2 : r ≤ 2*R := hrsmall.trans (mul_le_mul_of_nonneg_right
    (hrho1.trans (by norm_num : (1/4 : ℝ) ≤ 2)) hR.le)
  have hrD : ball x₀ r ⊆ D := (ball_subset_ball hr2).trans hBD
  let : IsFiniteMeasure (volume.restrict (ball x₀ r) : Measure (Space d)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have huL2 : MemLp (u : Space d → ℝ) 2 (volume.restrict (ball x₀ r)) :=
    u.localEnergy.2.1.mono_measure (Measure.restrict_mono_set volume hrD)
  have hvL2 : MemLp (v : Space d → ℝ) 2 (volume.restrict (ball x₀ r)) :=
    v.localEnergy.2.1.mono_measure (Measure.restrict_mono_set volume hrD)
  have hmain := boundedMean_comparison (volume.restrict (ball x₀ r)) huL2 hvL2
    (w ⟨x₀,mem_ball_self (mul_pos hrho hR)⟩) (H*(r/R)^s) hcenter
  rw [measureReal_restrict_apply_univ] at hmain
  have hrestrict : (∫ x in ball x₀ r, |u x-v x|^2) ≤ ∫ x, |u x-v x|^2 :=
    integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall (fun x => sq_nonneg _)) herrorInt
  have hE : 2*(∫ x in ball x₀ r, |u x-v x|^2) ≤ a*(M*R^((d : ℝ)+2*s)) := by
    exact boundedMean_scaled_error hR (hrestrict.trans herror)
  have hV : 2*(H*(r/R)^s)^2*(volume : Measure (Space d)).real (ball x₀ r) ≤
      b*(r^(d : ℝ)*(r/R)^(2*s)) := by
    have hvol : (volume : Measure (Space d)).real (ball x₀ r) =
        (volume : Measure (Space d)).real (ball 0 r) := by
      rw [ball_volume_real_eq_radius_pow hd x₀ hr, ball_volume_real_eq_radius_pow hd 0 hr]
    rw [hvol]
    exact (boundedMean_holder_integral_coefficient hd hr hR).le
  refine ⟨huL2.integrable (by norm_num), ?_, ?_⟩
  · have hmeanSq : Integrable
        (fun x => (u x - ⨍ y in ball x₀ r, u y)^2)
        (volume.restrict (ball x₀ r)) :=
      (huL2.sub (memLp_const (⨍ y in ball x₀ r, u y))).integrable_sq
    change Integrable (fun x => |u x - ⨍ y in ball x₀ r, u y| ^ 2)
      (volume.restrict (ball x₀ r))
    simpa only [sq_abs] using hmeanSq
  · exact boundedMean_collect (le_max_left a b) (le_max_right a b)
      (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (div_nonneg hr.le hR.le) _))
      (mul_nonneg hM (Real.rpow_nonneg hR.le _)) hE hV hmain

end MathLeanDirichletHeatKernelBounds.Internal
