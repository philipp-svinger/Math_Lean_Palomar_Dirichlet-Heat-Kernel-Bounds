/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletShiftedReversedTailHarnack
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.OffDiagonalTailEstimate
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.OffDiagonalDonorGeometry

/-! The off-diagonal step of the interior Dirichlet lower estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Metric Set
open scoped ENNReal

/-- A uniform shifted near-diagonal bound yields the far branch of Proposition
9.2. The upper tail bound is applied to the actual reversed column, and all
donor points and times use the near-diagonal bound of that same family. -/
theorem dirichlet_shifted_off_diagonal_lower_of_near_diagonal
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {depth κNear κFar m : ℝ} (hDepth : 0 < depth)
    (hκNear : 0 < κNear) (hκFar : 0 < κFar) (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω),
      IsOpen Ω' → Ω ⊆ Ω' →
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) :=
        dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
          ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a r b : ℝ) (ha : 0 ≤ a) (har : a < r) (hrb : r < b) (hb : b ≤ 1) (x y : Ω),
          let ar : S := ⟨(a, r), ⟨ha, har, hrb.le.trans hb⟩⟩
          let rb : S := ⟨(r, b), ⟨ha.trans har.le, hrb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, har.trans hrb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k rb).row x z * (k ar).column y z) →
        (∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x y : Ω),
          (depth / 2) * (b - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω x.val →
          (depth / 2) * (b - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω y.val →
          dist x.val y.val ≤ κNear * (b - a) ^ (1 / (2 * s)) →
          m / ((b - a) ^ (1 / (2 * s))) ^ d ≤
            (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y)) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x y : Ω),
          depth * (b - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω x.val →
          depth * (b - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω y.val →
          κFar * (b - a) ^ (1 / (2 * s)) ≤ dist x.val y.val →
          c * (b - a) / dist x.val y.val ^ ((d : ℝ) + 2 * s) ≤
            (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
  obtain ⟨C, hC, hTail⟩ := dirichlet_reversed_kernel_shifted_tail_harnack_exists hd hs hs₁ hds
    hα hαs hσ hσs hlower hupper
  obtain ⟨η, hη, hGeom⟩ := off_diagonal_donor_radius_exists hd hs hDepth hκNear hκFar
  refine ⟨offDiagonalTailCoefficient d s η m C, offDiagonalTailCoefficient_pos hd hη hm hC, ?_⟩
  intro Ω Ω' hΩ hBounded hΩ' hSub K hK hKH S P Q k hComp hNear a b ha hab hb x y hDx hDy hFar
  obtain ⟨w, hW, _, hTailW⟩ := hTail Ω Ω' hΩ hBounded hΩ' hSub K hK hKH k hComp a b ha hab hb x
  let ℓ := b - a
  have hℓ0 : 0 < ℓ := sub_pos.mpr hab
  have hℓb : ℓ ≤ b := sub_le_self b ha
  let L := ℓ ^ (1 / (2 * s))
  let R := η * L
  let p := R ^ (2 * s)
  let J := Ioo (ℓ - (19 / 16) * p) (ℓ - (13 / 16) * p)
  have hL : 0 < L := Real.rpow_pos_of_pos hℓ0 _
  have hR : 0 < R := mul_pos hη hL
  obtain ⟨hSep, hRoom, hYBall, hXBall, hDonorGeom⟩ :=
    hGeom Ω hΩ.1 hBounded ℓ hℓ0 x.val y.val x.property y.property hDx hDy hFar
  have hTop : w (ℓ, y.val) = (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) :=
    (hW ℓ ⟨hℓ0, hℓb⟩ y).trans (congrArg (fun ab : S => (k ab).density (x, y))
      (Subtype.ext (Prod.ext (show b - ℓ = a by dsimp only [ℓ]; ring) rfl)))
  have hTop0 : 0 ≤ w (ℓ, y.val) :=
    ((k ⟨(a, b), ⟨ha, hab, hb⟩⟩).nonnegative (x, y)).trans_eq hTop.symm
  have hDonor : ∀ t ∈ J, ∀ z ∈ ball x.val R, m / L ^ d ≤ w (t, z) := by
    intro t ht z hz
    obtain ⟨htB, hG⟩ := hDonorGeom t ht
    have ht0 : 0 < t := (by positivity : 0 < ℓ / 2).trans htB.1
    obtain ⟨hX, hZ, hDist⟩ := hG z hz
    let z' : Ω := ⟨z, hXBall hz⟩
    have hbsub : b - (b - t) = t := by ring
    have hNear' := hNear (b - t) b (sub_nonneg.mpr (htB.2.le.trans hℓb)) (sub_lt_self b ht0) hb x z'
    rw [hbsub] at hNear'
    have hNearVal := hNear' hX hZ hDist
    have hPow : (t ^ (1 / (2 * s))) ^ d ≤ L ^ d :=
      pow_le_pow_left₀ (Real.rpow_nonneg ht0.le _)
        (Real.rpow_le_rpow ht0.le htB.2.le (by positivity)) _
    have hDen : 0 < (t ^ (1 / (2 * s))) ^ d := pow_pos (Real.rpow_pos_of_pos ht0 _) _
    exact (div_le_div_of_nonneg_left hm.le hDen hPow).trans
      (hNearVal.trans_eq (hW t ⟨ht0, htB.2.le.trans hℓb⟩ z').symm)
  have hTailBound : tailTimeNorm 1 J s (R / 8) y.val w ≤
      ENNReal.ofReal (C * p * w (ℓ, y.val)) := by
    rw [hTop]
    exact hTailW y R hR hRoom hYBall
  have hLower := off_diagonal_value_ge_of_tail_and_donor hd hs hL hη hm hC
    ℓ x.val y.val w hTop0 hSep hDonor hTailBound
  have hLtime : L ^ (2 * s) = ℓ := by
    dsimp only [L]
    rw [← Real.rpow_mul hℓ0.le, one_div_mul_cancel (by positivity : 2 * s ≠ 0), Real.rpow_one]
  simpa only [hTop, hLtime] using hLower

/-- The far branch specialized to the start-zero transition. -/
theorem dirichlet_off_diagonal_lower_of_near_diagonal
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {depth κNear κFar m : ℝ} (hDepth : 0 < depth)
    (hκNear : 0 < κNear) (hκFar : 0 < κFar) (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω),
      IsOpen Ω' → Ω ⊆ Ω' →
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) :=
        dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
          ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a r b : ℝ) (ha : 0 ≤ a) (har : a < r) (hrb : r < b) (hb : b ≤ 1) (x y : Ω),
          let ar : S := ⟨(a, r), ⟨ha, har, hrb.le.trans hb⟩⟩
          let rb : S := ⟨(r, b), ⟨ha.trans har.le, hrb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, har.trans hrb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k rb).row x z * (k ar).column y z) →
        (∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x y : Ω),
          (depth / 2) * (b - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω x.val →
          (depth / 2) * (b - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω y.val →
          dist x.val y.val ≤ κNear * (b - a) ^ (1 / (2 * s)) →
          m / ((b - a) ^ (1 / (2 * s))) ^ d ≤
            (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y)) →
        ∀ (b : ℝ) (hb0 : 0 < b) (hb : b ≤ 1) (x y : Ω),
          depth * b ^ (1 / (2 * s)) ≤ boundaryDistance Ω x.val →
          depth * b ^ (1 / (2 * s)) ≤ boundaryDistance Ω y.val →
          κFar * b ^ (1 / (2 * s)) ≤ dist x.val y.val →
          c * b / dist x.val y.val ^ ((d : ℝ) + 2 * s) ≤
            (k ⟨(0, b), ⟨le_rfl, hb0, hb⟩⟩).density (x, y) := by
  obtain ⟨c, hc, hFar⟩ := dirichlet_shifted_off_diagonal_lower_of_near_diagonal hd hs hs₁ hds
    hα hαs hσ hσs hlower hupper hDepth hκNear hκFar hm
  refine ⟨c, hc, ?_⟩
  intro Ω Ω' hΩ hBounded hΩ' hSub K hK hKH S P Q k hComp hNear b hb0 hb x y hx hy hSep
  have h := hFar Ω Ω' hΩ hBounded hΩ' hSub K hK hKH k hComp hNear 0 b le_rfl hb0 hb x y
  rw [sub_zero] at h
  exact h hx hy hSep

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
