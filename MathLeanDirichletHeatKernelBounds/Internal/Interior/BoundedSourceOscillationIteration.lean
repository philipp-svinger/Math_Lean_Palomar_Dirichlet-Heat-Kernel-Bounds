/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BoundedSourcePhysicalOscillationStep
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicLevelShift
import Mathlib.Analysis.SpecificLimits.Basic

/-! Geometric convergence of the local oscillation constants for bounded forcing. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- At any physical center and every selected smaller scale, the same limit
constant approximates the actual solution. The amplitude and forcing budget
refer to the original double ball and its original ordinary tail. -/
theorem exists_bounded_source_oscillation_decay
    {d : ℕ} {s lower upper α : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hαmax : α < min (2 * s) 1) :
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
        ∃ c : ℝ, |c| ≤ C * M ∧ ∀ n : ℕ,
          let Rₙ := R * r ^ n
          ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
            (Ioo (t₀ - Rₙ ^ (2 * s)) t₀ ×ˢ ball x₀ (2 * Rₙ)),
            |u z - c| ≤ C * M * (r ^ α) ^ n := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  obtain ⟨γ, hαγ, hγmax⟩ := exists_between hαmax
  obtain ⟨r, E, B, hr, hr₄, hE, hE₁, hB, hStep⟩ :=
    exists_bounded_source_physical_oscillation_step (d := d)
      hs hs₁ hds hlower hupper hα hαγ hγmax
  have hr₁ : r < 1 := hr₄.trans_lt (by norm_num)
  let q := r ^ α
  have hq : 0 < q := Real.rpow_pos_of_pos hr _
  have hq₁ : q < 1 := Real.rpow_lt_one hr.le hr₁ hα
  let C := 1 + B / (1 - q)
  have hBq : 0 < B / (1 - q) := div_pos hB (sub_pos.mpr hq₁)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨r, E, C, hr, hr₄, hE, hE₁, hC, ?_⟩
  intro K₀ hK hTrans t₀ x₀ R M hR hM u f I Q hu huLocal huTail hf
  let Rn (n : ℕ) := R * r ^ n
  let Mn (n : ℕ) := M * q ^ n
  let In (n : ℕ) := Ioo (t₀ - (Rn n) ^ (2 * s)) t₀
  let Dn (n : ℕ) := ball x₀ (2 * Rn n)
  let Qn (n : ℕ) := In n ×ˢ Dn n
  let Good (n : ℕ) (c : ℝ) :=
    (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Qn n), |u z - c| ≤ Mn n) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (In n),
        tail s (Rn n) x₀ (fun z => u z - c) t ≤ ENNReal.ofReal (Mn n)
  have hRn (n : ℕ) : 0 < Rn n := mul_pos hR (pow_pos hr _)
  have hMn (n : ℕ) : 0 < Mn n := mul_pos hM (pow_pos hq _)
  have hTwoS : 0 < 2 * s := by positivity
  have hαs : α < 2 * s := hαmax.trans_le (min_le_left _ _)
  have hIlen : t₀ - R ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have hInit : Good 0 0 := by
    refine ⟨?_, ?_⟩
    · simpa only [Qn, In, Dn, Rn, Mn, pow_zero, mul_one, sub_zero, I, Q] using huLocal
    · simpa only [In, Rn, Mn, pow_zero, mul_one, sub_zero, I] using huTail
  have hNext (n : ℕ) (c : ℝ) (hc : Good n c) :
      ∃ c' : ℝ, Good (n + 1) c' ∧ |c' - c| ≤ B * Mn n := by
    let v : SpaceTime d → ℝ := fun z => u z - c
    have hpow : r ^ n ≤ 1 := pow_le_one₀ hr.le hr₁.le
    have hRad : Rn n ≤ R := mul_le_of_le_one_right hR.le hpow
    have hIn : In n ⊆ I := Ioo_subset_Ioo
      (sub_le_sub_left (Real.rpow_le_rpow (hRn n).le hRad hTwoS.le) _) le_rfl
    have hDn : Dn n ⊆ ball x₀ (2 * R) := ball_subset_ball
      (mul_le_mul_of_nonneg_left hRad (by norm_num))
    have hv0 : IsWeakSolution s (fun _ => K₀) I (ball x₀ (2 * R)) v f :=
      Variational.publicWeak_sub_const hd hs hs₁ hIlen hu c
    have hvT := IsWeakSolution.restrict_time s (fun _ => K₀) I (In n) (ball x₀ (2 * R))
      v f hv0 isOpen_Ioo hIn
    have hv := IsWeakSolution.restrict_space s (fun _ => K₀) (In n) (ball x₀ (2 * R)) (Dn n)
      v f hvT isOpen_ball hDn
    have hPower (a : ℝ) : (r ^ n) ^ a = (r ^ a) ^ n := by
      rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr.le, mul_comm (n : ℝ) a,
        Real.rpow_mul hr.le, Real.rpow_natCast]
    have hfN : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Qn n),
        |f z| ≤ E * Mn n / (Rn n) ^ (2 * s) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hIn hDn) hf] with z hz
      refine hz.trans ?_
      have hFactor : (r ^ n) ^ (2 * s) ≤ q ^ n := by
        rw [← hPower α]
        exact Real.rpow_le_rpow_of_exponent_ge (pow_pos hr _) hpow hαs.le
      have hRpow := Real.rpow_pos_of_pos hR (2 * s)
      have hFactorPos := Real.rpow_pos_of_pos (pow_pos hr n) (2 * s)
      dsimp only [Rn, Mn]
      rw [Real.mul_rpow hR.le (pow_nonneg hr.le _)]
      apply (le_div_iff₀ (mul_pos hRpow hFactorPos)).mpr
      calc
        E * M / R ^ (2 * s) * (R ^ (2 * s) * (r ^ n) ^ (2 * s)) =
            (E * M) * (r ^ n) ^ (2 * s) := by field_simp [hRpow.ne']
        _ ≤ (E * M) * q ^ n := mul_le_mul_of_nonneg_left hFactor (mul_nonneg hE.le hM.le)
        _ = _ := by ring
    obtain ⟨k, hk, hLoc, hTail⟩ :=
      hStep K₀ hK hTrans t₀ x₀ (Rn n) (Mn n) (hRn n) (hMn n) v f hv hc.1 hc.2 hfN
    have hRnSucc : Rn (n + 1) = Rn n * r := by simp only [Rn, pow_succ, mul_assoc]
    have hMnSucc : Mn (n + 1) = Mn n * r ^ α := by simp only [Mn, pow_succ, mul_assoc, q]
    have hShift : (fun z => v z - k) = fun z => u z - (c + k) := by
      funext z
      exact sub_sub _ _ _
    refine ⟨c + k, ⟨?_, ?_⟩, ?_⟩
    · simpa only [v, sub_sub, Qn, In, Dn, hRnSucc, hMnSucc] using hLoc
    · simpa only [hShift, In, hRnSucc, hMnSucc] using hTail
    · rwa [add_sub_cancel_left]
  let a : (n : ℕ) → {c : ℝ // Good n c} := fun n =>
    Nat.rec (motive := fun j => {c : ℝ // Good j c}) ⟨0, hInit⟩
      (fun j v => ⟨Classical.choose (hNext j v.val v.property),
        (Classical.choose_spec (hNext j v.val v.property)).1⟩) n
  let cSeq (n : ℕ) : ℝ := (a n).val
  have hGood (n : ℕ) : Good n (cSeq n) := (a n).property
  have hInc (n : ℕ) : dist (cSeq n) (cSeq (n + 1)) ≤ (B * M) * q ^ n := by
    rw [dist_comm, Real.dist_eq, mul_assoc]
    exact (Classical.choose_spec (hNext n (a n).val (a n).property)).2
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q (B * M) hq₁ hInc)
  have hDistance (n : ℕ) : |cSeq n - c| ≤ (B / (1 - q)) * M * q ^ n := by
    have h := dist_le_of_le_geometric_of_tendsto q (B * M) hq₁ hInc hc n
    rw [Real.dist_eq] at h
    convert h using 1
    ring
  have hcBound : |c| ≤ C * M := by
    have h := hDistance 0
    change |0 - c| ≤ (B / (1 - q)) * M * q ^ 0 at h
    rw [zero_sub, abs_neg, pow_zero, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hM.le)
  refine ⟨c, hcBound, ?_⟩
  intro n
  filter_upwards [(hGood n).1] with z hz
  calc
    |u z - c| ≤ |u z - cSeq n| + |cSeq n - c| := abs_sub_le _ _ _
    _ ≤ Mn n + (B / (1 - q)) * M * q ^ n := add_le_add hz (hDistance n)
    _ = C * M * (r ^ α) ^ n := by dsimp only [C, Mn, q]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
