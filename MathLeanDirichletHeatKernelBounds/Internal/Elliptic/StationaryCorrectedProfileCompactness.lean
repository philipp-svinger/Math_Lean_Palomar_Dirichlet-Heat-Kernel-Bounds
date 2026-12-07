/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationarySmallExteriorCorrection
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryCurvedPhysicalHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Continuous corrected profiles on growing small-slope caps. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

/-- A bound for the difference of continuous representatives on an open
set holds at every point once it holds almost everywhere. -/
theorem abs_sub_le_on_open_of_ae
    {d : ℕ} {S : Set (Space d)} (hS : IsOpen S) {u v : Space d → ℝ}
    (hu : ContinuousOn u S) (hv : ContinuousOn v S) {m : ℝ}
    (hae : ∀ᵐ x ∂(volume : Measure (Space d)).restrict S, |u x - v x| ≤ m) :
    ∀ x ∈ S, |u x - v x| ≤ m := by
  let U (x : Space d) := max |u x - v x| m
  have hEq : U =ᵐ[(volume : Measure (Space d)).restrict S] (fun _ => m) :=
    hae.mono fun x hx => max_eq_right hx
  have hU : ContinuousOn U S := (hu.sub hv).abs.sup continuousOn_const
  have hPoint := Measure.eqOn_open_of_ae_eq hEq hS hU continuousOn_const
  exact fun x hx => (le_max_left _ _).trans_eq (hPoint hx)

/-- Correct the exterior values on the actual growing caps, then select
one continuous representative of each corrected profile. On every
fixed closed ball the representatives have a uniform Hölder modulus
and stay within the original exterior budget of the raw residuals. -/
theorem exists_stationary_corrected_profiles_with_local_holder
    {d : ℕ} {s lower upper γ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hγ : 0 ≤ γ) (hγ₂ : γ < 2 * s) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ s ∧
      ∀ (K : ℕ → Space d → Space d → ℝ≥0∞),
        (∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => K n)) →
        (∀ n x y a, K n (x + a) (y + a) = K n x y) →
      ∀ (Ω : ℕ → Set (Space d)), (∀ n, IsOpen (Ω n)) →
        (∀ n, (0 : Space d) ∈ frontier (Ω n)) →
      ∀ (S : ℕ → ℝ), (∀ n, 0 < S n) → Tendsto S atTop atTop →
        (∀ n (R : ℝ), 0 < R → R ≤ S n →
          ∃ η : Space d, ‖η‖ = 1 ∧ ∃ g : Space d → ℝ,
            g 0 = 0 ∧ LipschitzOnWith (1 / 32) g (ball 0 1) ∧
            ∀ x ∈ ball (0 : Space d) 1, R • x ∈ Ω n ↔ g x < inner ℝ x η) →
      ∀ (v f : ℕ → Space d → ℝ),
        (∀ n, Continuous (v n)) →
        (∀ n, MemLocalEnergy s (ball (0 : Space d) (2 * (2 * S n)))
          (ball 0 (2 * (2 * S n))) (v n)) →
      ∀ G : ℝ, 0 ≤ G → (∀ n x, |v n x| ≤ G * (1 + ‖x‖ ^ γ)) →
      ∀ (m F : ℕ → ℝ), (∀ n, 0 ≤ m n ∧ m n ≤ 1) → (∀ n, 0 ≤ F n ∧ F n ≤ 1) →
        (∀ n x, x ∈ ball (0 : Space d) (S n) \ Ω n → |v n x| ≤ m n) →
        (∀ n, ∀ᵐ x ∂(volume : Measure (Space d)).restrict (Ω n ∩ ball 0 (S n)),
          |f n x| ≤ F n) →
        (∀ n a b, a < b →
          IsWeakSolution s (fun _ => K n) (Ioo a b) (Ω n ∩ ball 0 (S n))
            (fun z => v n z.2) (fun z => f n z.2)) →
      ∃ w : ℕ → Space d → ℝ,
        (∀ n, ∀ᵐ x ∂volume, |v n x - w n x| ≤ m n) ∧
        (∀ n, w n =ᵐ[volume.restrict (ball 0 (S n) \ Ω n)] 0) ∧
        (∀ n a b, a < b →
          IsWeakSolution s (fun _ => K n) (Ioo a b) (Ω n ∩ ball 0 (S n))
            (fun z => w n z.2) (fun z => f n z.2)) ∧
        (∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
          ∀ x ∈ closedBall (0 : Space d) R, |v n x - w n x| ≤ m n) ∧
        ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
          ∀ x ∈ closedBall (0 : Space d) R, ∀ y ∈ closedBall (0 : Space d) R,
            |w n x - w n y| ≤ C * ‖x - y‖ ^ κ := by
  classical
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  obtain ⟨κ, C, hκ, hκs, hC, hHolder⟩ :=
    stationary_boundary_holder_on_physical_graph_exists (d := d) hs hs₁ hds hlower hupper
  refine ⟨κ, hκ, hκs, ?_⟩
  intro K hK hTrans Ω hΩ hFront S hS hSLim hGraph v f hv hEnergy G hG hVBound
    m F hm hF hExterior hForce hWeak
  have hCorrect := fun n => exists_stationary_weak_small_exterior_correction
    hd hs hs₁ hlower hupper (hS n) (hm n).1 (Ω n) (hΩ n)
    (K n) (hK n) (v n) (f n) (hEnergy n) (hExterior n) (hWeak n)
  choose u huDiff huZero huWeak using hCorrect
  let b (x : Space d) := (G + 1) * (1 + ‖x‖ ^ γ)
  have hUbound (n : ℕ) : ∀ᵐ x ∂volume, |u n x| ≤ b x := by
    filter_upwards [huDiff n] with x hx
    have hp : 0 ≤ ‖x‖ ^ γ := Real.rpow_nonneg (norm_nonneg x) _
    have hTri : |u n x| ≤ |v n x - u n x| + |v n x| := by
      have hh := abs_sub_le (u n x) (v n x) (0 : ℝ)
      simpa only [sub_zero, abs_sub_comm (u n x) (v n x)] using hh
    exact hTri.trans (by dsimp only [b]; nlinarith only [hx, (hm n).2, hVBound n x, hp])
  have hb (x : Space d) : 0 ≤ b x :=
    mul_nonneg (add_nonneg hG zero_le_one) (add_nonneg zero_le_one
      (Real.rpow_nonneg (norm_nonneg _) _))
  have hbCont : Continuous b :=
    continuous_const.mul (continuous_const.add
      (continuous_norm.rpow_const (fun _ => Or.inr hγ)))
  have hbTail : weightedTailNorm s b < ⊤ := by
    apply weightedTailNorm_lt_top_of_ae_subcritical_growth hd s γ (2 * (G + 1))
      hs hγ hγ₂ (by positivity) hbCont.measurable.aemeasurable
    filter_upwards [] with x
    have hOne := Real.one_le_rpow
      (le_add_of_nonneg_right (norm_nonneg x)) hγ
    have hPow : ‖x‖ ^ γ ≤ (1 + ‖x‖) ^ γ := Real.rpow_le_rpow (norm_nonneg _)
      (le_add_of_nonneg_left zero_le_one) hγ
    rw [abs_of_nonneg (hb x)]
    exact (mul_le_mul_of_nonneg_left (add_le_add hOne hPow)
      (add_nonneg hG zero_le_one)).trans_eq (by ring)
  let T := (weightedTailNorm s b).toReal
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hTail (n : ℕ) : weightedTailNorm s (u n) ≤ ENNReal.ofReal T := by
    rw [show ENNReal.ofReal T = weightedTailNorm s b from ENNReal.ofReal_toReal hbTail.ne]
    unfold weightedTailNorm
    apply lintegral_mono_ae
    filter_upwards [hUbound n] with x hx
    rw [abs_of_nonneg (hb x)]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hx (by positivity))
  let M (R : ℝ) := (G + 1) * (1 + R ^ γ)
  let L (R : ℝ) := C * (M R + (R ^ d)⁻¹ * (1 + ‖(0 : Space d)‖ + R) ^ ((d : ℝ) + 2 * s) * T
    + R ^ (2 * s) * 1)
  have hAt (n : ℕ) (R : ℝ) (hR : 0 < R) (hFit : R ≤ S n) :
      ∃ w : Space d → ℝ, ContinuousOn w (ball 0 (R / 32)) ∧
        u n =ᵐ[volume.restrict (ball 0 (R / 32))] w ∧
        ∀ x ∈ ball (0 : Space d) (R / 32), ∀ y ∈ ball (0 : Space d) (R / 32),
          |w x - w y| ≤ L R * (‖x - y‖ / R) ^ κ := by
    obtain ⟨η, hη, g, hg₀, hgLip, hg⟩ := hGraph n R hR hFit
    have hOpen : IsOpen (Ω n ∩ ball (0 : Space d) R) := (hΩ n).inter isOpen_ball
    have hSub : Ω n ∩ ball (0 : Space d) R ⊆ Ω n ∩ ball 0 (S n) :=
      inter_subset_inter_right _ (ball_subset_ball hFit)
    have hEq := IsWeakSolution.restrict_space s (fun _ => K n) (Ioo (-(R ^ (2 * s))) 0)
      (Ω n ∩ ball 0 (S n)) (Ω n ∩ ball 0 R) _ _
      (huWeak n _ _ (neg_lt_zero.mpr (Real.rpow_pos_of_pos hR _))) hOpen hSub
    have hZero := ae_restrict_of_ae_restrict_of_subset
      (sdiff_subset_sdiff (ball_subset_ball hFit) subset_rfl) (huZero n)
    have hLocal : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 (R * (3 / 4))),
        |u n x| ≤ M R := by
      filter_upwards [ae_restrict_of_ae (hUbound n), ae_restrict_mem measurableSet_ball]
        with x hx hxball
      have hxnorm : ‖x‖ ≤ R := (mem_ball_zero_iff.mp hxball).le.trans
        (mul_le_of_le_one_right hR.le (by norm_num))
      exact hx.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Real.rpow_le_rpow (norm_nonneg _) hxnorm hγ)) (by positivity))
    have hf' := (ae_restrict_of_ae_restrict_of_subset hSub (hForce n)).mono
      fun _ hx => hx.trans (hF n).2
    obtain ⟨w, hw, hRep, _, _, hPair⟩ := hHolder (K n) (hK n) (hTrans n)
      (Ω n) (hΩ n) 0 (hFront n) R hR η hη g hg₀ hgLip
      (fun x hx => by simpa only [zero_add] using hg x hx)
      (u n) (f n) hEq hZero (M R) T 1 (by dsimp [M]; positivity) hT zero_le_one hLocal
      (hTail n) hf'
    exact ⟨w, hw, hRep, hPair⟩
  choose w₀ hw₀ hRep _ using fun n => hAt n (S n) (hS n) le_rfl
  let B (n : ℕ) := ball (0 : Space d) (S n / 32)
  let w (n : ℕ) (x : Space d) := if x ∈ B n then w₀ n x else u n x
  have hW (n : ℕ) : EqOn (w n) (w₀ n) (B n) := fun _ hx => ite_eq_left hx
  have hwCont (n : ℕ) : ContinuousOn (w n) (B n) := (hw₀ n).congr (hW n)
  have huw (n : ℕ) : u n =ᵐ[volume] w n := by
    apply ae_of_ae_restrict_of_ae_restrict_compl (B n)
    · filter_upwards [hRep n, ae_restrict_mem (isOpen_ball : IsOpen (B n)).measurableSet]
        with x hx hIn
      exact hx.trans (hW n hIn).symm
    · filter_upwards [ae_restrict_mem (isOpen_ball : IsOpen (B n)).measurableSet.compl]
        with x hx
      exact (ite_eq_right (show x ∉ B n from hx)).symm
  have hwDiff (n : ℕ) : ∀ᵐ x ∂volume, |v n x - w n x| ≤ m n := by
    filter_upwards [huw n, huDiff n] with x he hb
    rwa [← he]
  have hwZero (n : ℕ) : w n =ᵐ[volume.restrict (ball 0 (S n) \ Ω n)] 0 :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae (huw n).symm) (huZero n)
  refine ⟨w, hwDiff, hwZero, ?_, ?_, ?_⟩
  · intro n a b hab
    have he : (fun z : SpaceTime d => u n z.2) =ᵐ[
        volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))] (fun z => w n z.2) := by
      rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
      exact Measure.quasiMeasurePreserving_snd.ae (huw n)
    exact IsWeakSolution.congr_ae s (fun _ => K n) (Ioo a b) (Ω n ∩ ball 0 (S n)) _ _ _ _
      (huWeak n a b hab) he Filter.EventuallyEq.rfl
  · intro R hR
    filter_upwards [hSLim.eventually_ge_atTop (64 * R)] with n hn x hx
    have hSub : closedBall (0 : Space d) R ⊆ B n :=
      closedBall_subset_ball (by linarith only [hR, hn])
    exact abs_sub_le_on_open_of_ae isOpen_ball (hv n).continuousOn (hwCont n)
      (ae_restrict_of_ae (hwDiff n)) x (hSub hx)
  · intro R hR
    let R₁ := 64 * R
    have hR₁ : 0 < R₁ := mul_pos (by norm_num) hR
    have hL : 0 ≤ L R₁ := by dsimp only [L, M]; positivity
    refine ⟨L R₁ / R₁ ^ κ, div_nonneg hL (Real.rpow_nonneg hR₁.le _), ?_⟩
    filter_upwards [hSLim.eventually_ge_atTop R₁] with n hn
    obtain ⟨p, hp, hpAE, hpMod⟩ := hAt n R₁ hR₁ hn
    have hFit : ball (0 : Space d) (R₁ / 32) ⊆ B n :=
      ball_subset_ball (div_le_div_of_nonneg_right hn (by norm_num))
    have hEq := Measure.eqOn_open_of_ae_eq
      (Filter.EventuallyEq.trans (ae_restrict_of_ae (huw n).symm) hpAE)
      isOpen_ball ((hwCont n).mono hFit) hp
    have hSub : closedBall (0 : Space d) R ⊆ ball 0 (R₁ / 32) :=
      closedBall_subset_ball (by dsimp only [R₁]; linarith only [hR])
    intro x hx y hy
    rw [hEq (hSub hx), hEq (hSub hy)]
    calc
      _ ≤ L R₁ * (‖x - y‖ / R₁) ^ κ := hpMod x (hSub hx) y (hSub hy)
      _ = (L R₁ / R₁ ^ κ) * ‖x - y‖ ^ κ := by
        rw [Real.div_rpow (norm_nonneg _) hR₁.le]
        ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
