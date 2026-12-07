/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundedOpenEvaluations

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughReversedKernelColumns

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletReversedKernelColumns
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletCanonicalTailHarnack

/-! Tail Harnack for an actual reversed transition column at any earlier
physical start time, with the original terminal time fixed. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set
open scoped ENNReal

/-- Closed-top weak Harnack bound for the reflected row on a bounded open set. -/
theorem dirichlet_reversed_kernel_shifted_tail_harnack_bounded_open_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω),
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) :=
        dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a c b : ℝ) (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1) (x y : Ω),
          let ac : S := ⟨(a, c), ⟨ha, hac, hcb.le.trans hb⟩⟩
          let cb : S := ⟨(c, b), ⟨ha.trans hac.le, hcb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, hac.trans hcb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k cb).row x z * (k ac).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x : Ω),
          ∃ w : SpaceTime d → ℝ,
            (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ y : Ω,
              w (t, y.val) =
                (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2, sub_lt_self b ht.1, hb⟩⟩).density (x, y)) ∧
            (∀ z, z ∉ Ioc (0 : ℝ) b ×ˢ Ω → w z = 0) ∧
            ∀ (y : Ω) (R : ℝ), 0 < R →
              (3 / 2) * R ^ (2 * s) < b - a →
              ball y.val (16 * R / 7) ⊆ Ω →
              let p := R ^ (2 * s)
              let L := b - a
              let J := Ioo (L - (19 / 16) * p) (L - (13 / 16) * p)
              tailTimeNorm 1 J s (R / 8) y.val w ≤
                ENNReal.ofReal
                  (C * p * (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y)) := by
  obtain ⟨C, hC, hHarnack⟩ :=
    dirichlet_canonical_closed_top_tail_harnack_exists hd hs hs₁ hlower hupper
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ hBounded K hK S P Q k hComp a b ha hab hb x
  have hEvaluations := bounded_open_dirichlet_evaluations_exist hd hs hs₁ hds hlower hupper Ω hΩ
    hBounded
  obtain ⟨w, hW, hWZero, hStrip⟩ := dirichlet_rough_reversed_kernel_columns_with_sections_exist
    hd hs hs₁ hlower hupper Ω hΩ hBounded
    K hK hEvaluations k hComp b (lt_of_le_of_lt ha hab) hb x
  refine ⟨w, hW, hWZero, ?_⟩
  intro y R hR hRoom hBall p L J
  have hp : 0 < p := Real.rpow_pos_of_pos hR _
  have hRoomL : (3 / 2) * p < L := by simpa [L, p] using hRoom
  have hL : 0 < L := by simpa [L] using (sub_pos.mpr hab)
  have hLb : L ≤ b := by dsimp [L]; linarith only [ha]
  let ε : ℝ := (L - (3 / 2) * p) / 2
  have hεPos : 0 < ε := by dsimp [ε]; linarith only [hRoomL]
  have hεL : ε < L := by dsimp [ε]; linarith only [hL, hp]
  have hεb : ε < b := hεL.trans_le hLb
  have hεTop : ε ≤ L - (3 / 2) * p := by dsimp [ε]; linarith only [hRoomL]
  obtain ⟨hw, hwCont, f, hf, hSec⟩ := hStrip ε ⟨hεPos, hεb⟩
  have hWeakL : IsWeakSolution s (reverseKernel 0 b K) (Ioo ε L) Ω w 0 :=
    IsWeakSolution.restrict_time s (reverseKernel 0 b K) (Ioo ε b) (Ioo ε L) Ω w 0 hw
      isOpen_Ioo (Ioo_subset_Ioo le_rfl hLb)
  have hSpaceTimeSubset : Ioc ε L ×ˢ Ω ⊆ Ioc ε b ×ˢ Ω := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    exact ⟨⟨ht.1, ht.2.trans hLb⟩, hz⟩
  have hContL : ContinuousOn w (Ioc ε L ×ˢ Ω) := hwCont.mono hSpaceTimeSubset
  have hSecL : ∀ t, ∀ ht : t ∈ Ioo ε L,
      (fun y => w (t, y)) =ᵐ[volume.restrict Ω]
        (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
          (IsEllipticKernel.reverse hK 0 b) hlower hupper ε t ht.1.le f : Space d → ℝ) := by
    intro t ht
    exact hSec t ⟨ht.1, ht.2.trans_le hLb⟩
  have hwZero (z : SpaceTime d) (hz : z.2 ∉ Ω) : w z = 0 :=
    hWZero z (fun hz' => hz hz'.2)
  have hElapsed : L ∈ Ioc (0 : ℝ) b := ⟨hL, hLb⟩
  have hTop : w (L, y.val) = (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
    let abElapsed : S := ⟨(b - L, b),
      ⟨sub_nonneg.mpr hLb, sub_lt_self b hL, hb⟩⟩
    let abPhysical : S := ⟨(a, b), ⟨ha, hab, hb⟩⟩
    have hFirst : b - L = a := by dsimp [L]; ring
    have hPair : abElapsed = abPhysical :=
      Subtype.ext (Prod.ext hFirst rfl)
    calc
      w (L, y.val) = (k abElapsed).density (x, y) := hW L hElapsed y
      _ = (k abPhysical).density (x, y) :=
        congrArg (fun ab : S => (k ab).density (x, y)) hPair
  have h := hHarnack ε L R hR hεTop Ω hΩ hBounded y.val hBall
    (reverseKernel 0 b K) (IsEllipticKernel.reverse hK 0 b) w f hf
    hWeakL hContL hwZero hSecL
  rw [hTop] at h
  exact h

/-- The terminal tail estimate applies to the actual time-reversed kernel
on a fitted window ending at the elapsed time from `a` to the fixed
physical terminal time `b`. The value at that top is the transition from
`a` to `b`. -/
theorem dirichlet_reversed_kernel_shifted_tail_harnack_uniform_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (α σ : ℝ) (_hα : 0 < α) (_hαs : α < s)
        (_hσ : 0 < σ) (_hσs : σ < s),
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
        (∀ (a c b : ℝ) (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1) (x y : Ω),
          let ac : S := ⟨(a, c), ⟨ha, hac, hcb.le.trans hb⟩⟩
          let cb : S := ⟨(c, b), ⟨ha.trans hac.le, hcb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, hac.trans hcb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k cb).row x z * (k ac).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x : Ω),
          ∃ w : SpaceTime d → ℝ,
            (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ y : Ω,
              w (t, y.val) =
                (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2, sub_lt_self b ht.1, hb⟩⟩).density (x, y)) ∧
            (∀ z, z ∉ Ioc (0 : ℝ) b ×ˢ Ω → w z = 0) ∧
            ∀ (y : Ω) (R : ℝ), 0 < R →
              (3 / 2) * R ^ (2 * s) < b - a →
              ball y.val (16 * R / 7) ⊆ Ω →
              let p := R ^ (2 * s)
              let L := b - a
              let J := Ioo (L - (19 / 16) * p) (L - (13 / 16) * p)
              tailTimeNorm 1 J s (R / 8) y.val w ≤
                ENNReal.ofReal
                  (C * p * (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y)) := by
  obtain ⟨C, hC, h⟩ := dirichlet_reversed_kernel_shifted_tail_harnack_bounded_open_exists hd hs
    hs₁ hds hlower hupper
  refine ⟨C, hC, ?_⟩
  intro α σ hα hαs hσ hσs Ω Ω' hΩ hBounded hΩ' hSub K hK hKH
  exact h Ω hΩ.1 hBounded K hK

/-- The original qualitative-parameter form is the corresponding specialization
of the structural-constant estimate. -/
theorem dirichlet_reversed_kernel_shifted_tail_harnack_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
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
        (∀ (a c b : ℝ) (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1) (x y : Ω),
          let ac : S := ⟨(a, c), ⟨ha, hac, hcb.le.trans hb⟩⟩
          let cb : S := ⟨(c, b), ⟨ha.trans hac.le, hcb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, hac.trans hcb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k cb).row x z * (k ac).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x : Ω),
          ∃ w : SpaceTime d → ℝ,
            (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ y : Ω,
              w (t, y.val) =
                (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2, sub_lt_self b ht.1, hb⟩⟩).density (x, y)) ∧
            (∀ z, z ∉ Ioc (0 : ℝ) b ×ˢ Ω → w z = 0) ∧
            ∀ (y : Ω) (R : ℝ), 0 < R →
              (3 / 2) * R ^ (2 * s) < b - a →
              ball y.val (16 * R / 7) ⊆ Ω →
              let p := R ^ (2 * s)
              let L := b - a
              let J := Ioo (L - (19 / 16) * p) (L - (13 / 16) * p)
              tailTimeNorm 1 J s (R / 8) y.val w ≤
                ENNReal.ofReal
                  (C * p * (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y)) := by
  obtain ⟨C, hC, hUniform⟩ :=
    dirichlet_reversed_kernel_shifted_tail_harnack_uniform_exists
      hd hs hs₁ hds hlower hupper
  exact ⟨C, hC, hUniform α σ hα hαs hσ hσs⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
