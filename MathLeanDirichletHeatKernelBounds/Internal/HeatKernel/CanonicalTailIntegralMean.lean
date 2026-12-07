/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundedOpenEvaluations

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughReversedKernelColumns

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletReversedKernelColumns
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletShiftedReversedTailHarnack
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.PositiveTailIntegralNormalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The time mean of the positive tail for the reflected Dirichlet transition row. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set
open scoped ENNReal

/-- Mean tail inequality for reflected rows on bounded open sets. -/
theorem dirichlet_reversed_kernel_shifted_time_mean_harnack_bounded_open_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω),
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK
        hlower hupper ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ
        hBounded hK hlower hupper ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a c b : ℝ) (ha : 0 ≤ a) (hac : a < c) (hcb : c < b)
          (hb : b ≤ 1) (x y : Ω),
          let ac : S := ⟨(a, c), ⟨ha, hac, hcb.le.trans hb⟩⟩
          let cb : S := ⟨(c, b), ⟨ha.trans hac.le, hcb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, hac.trans hcb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k cb).row x z * (k ac).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x : Ω),
          ∃ w : SpaceTime d → ℝ,
            (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ y : Ω,
              w (t, y.val) =
                (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2,
                  sub_lt_self b ht.1, hb⟩⟩).density (x, y)) ∧
            (∀ z, z ∉ Ioc (0 : ℝ) b ×ˢ Ω → w z = 0) ∧
            ∀ (y : Ω) (R : ℝ), 0 < R →
              (3 / 2) * R ^ (2 * s) < b - a →
              ball y.val (16 * R / 7) ⊆ Ω →
              let p := R ^ (2 * s)
              let L := b - a
              let J := Ioo (L - (19 / 16) * p) (L - (13 / 16) * p)
              let A := J ×ˢ (ball y.val (R / 8))ᶜ
              IntegrableOn
                  (fun z : SpaceTime d =>
                    w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)) A ∧
                ((R / 8) ^ (2 * s) *
                  ∫ z in A, w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)) /
                    ((3 / 8 : ℝ) * p) ≤
                  C * (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
  obtain ⟨C, hC, hTailRows⟩ :=
    dirichlet_reversed_kernel_shifted_tail_harnack_bounded_open_exists hd hs hs₁ hds
      hlower hupper
  refine ⟨(8 / 3 : ℝ) * C, mul_pos (by norm_num) hC, ?_⟩
  intro Ω hΩ hBounded K hK S P Q k hComp a b ha hab hb x
  have hEvaluations := bounded_open_dirichlet_evaluations_exist hd hs hs₁ hds hlower hupper Ω hΩ
    hBounded
  obtain ⟨wTail, hWTail, hWZeroTail, hTailAll⟩ :=
    hTailRows Ω hΩ hBounded K hK k hComp a b ha hab hb x
  obtain ⟨w, hW, hWZero, hStrip⟩ := dirichlet_rough_reversed_kernel_columns_with_sections_exist
    hd hs hs₁ hlower hupper Ω hΩ hBounded
    K hK hEvaluations k hComp b (lt_of_le_of_lt ha hab) hb x
  have hProfileEq : wTail = w := by
    funext z
    by_cases hz : z ∈ Ioc (0 : ℝ) b ×ˢ Ω
    · rcases hz with ⟨ht, hy⟩
      let y' : Ω := ⟨z.2, hy⟩
      exact (hWTail z.1 ht y').trans (hW z.1 ht y').symm
    · rw [hWZeroTail z hz, hWZero z hz]
  refine ⟨w, hW, hWZero, ?_⟩
  intro y R hR hRoom hBall p L J A
  have hp : 0 < p := Real.rpow_pos_of_pos hR _
  have hLb : L ≤ b := by dsimp only [L]; linarith only [ha]
  let ε := (L - (3 / 2) * p) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith only [hRoom]
  have hJTime : J ⊆ Ioo ε b := by
    intro t ht
    obtain ⟨ht₀, ht₁⟩ := ht
    constructor
    · dsimp only [ε]; linarith only [ht₀, hRoom, hp]
    · linarith only [ht₁, hp, hLb]
  have hεb : ε < b := by dsimp only [ε]; linarith only [hRoom, hp, hLb]
  obtain ⟨hw, _, _, _, _⟩ := hStrip ε ⟨hε, hεb⟩
  have hJFull : J ⊆ Ioc (0 : ℝ) b :=
    fun _ ht => ⟨hε.trans (hJTime ht).1, (hJTime ht).2.le⟩
  have hAMeas : MeasurableSet A := measurableSet_Ioo.prod measurableSet_ball.compl
  have hWMeasA : AEMeasurable w (volume.restrict A) := hw.2.2.2.1.aemeasurable.mono_measure
    (Measure.restrict_mono_set _ (Set.prod_mono hJTime (subset_univ _)))
  have hTail := hTailAll y R hR hRoom hBall
  rw [hProfileEq] at hTail
  have hFinite : tailTimeNorm 1 J s (R / 8) y.val w < ⊤ := hTail.trans_lt ENNReal.ofReal_lt_top
  have hWNonnegA : 0 ≤ᵐ[volume.restrict A] w := by
    filter_upwards [ae_restrict_mem hAMeas] with z hz
    rcases z with ⟨t, zSpace⟩
    rcases hz with ⟨ht, _⟩
    by_cases hzΩ : zSpace ∈ Ω
    · let z' : Ω := ⟨zSpace, hzΩ⟩
      change 0 ≤ w (t, z'.val)
      rw [hW t (hJFull ht) z']
      exact (k ⟨(b - t, b), ⟨sub_nonneg.mpr (hJFull ht).2,
        sub_lt_self b (hJFull ht).1, hb⟩⟩).nonnegative (x, z')
    · have hzOut : (t, zSpace) ∉ Ioc (0 : ℝ) b ×ˢ Ω := by
        rintro ⟨_, hzΩ'⟩
        exact hzΩ hzΩ'
      change 0 ≤ w (t, zSpace)
      rw [hWZero (t, zSpace) hzOut]
  have hR8 : 0 < R / 8 := div_pos hR (by norm_num)
  obtain ⟨hIntegrable, hIntegral⟩ :=
    MathLeanDirichletHeatKernelBounds.Internal.positive_tailTimeNorm_one_toReal_eq_integral
      s (R / 8) hR8 y.val J w hWMeasA hWNonnegA hFinite
  have hTailReal :
      (tailTimeNorm 1 J s (R / 8) y.val w).toReal ≤
        C * p * (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
    calc
      _ ≤ (ENNReal.ofReal
          (C * p * (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hTail
      _ = C * p * (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) :=
        ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC.le hp.le)
          ((k ⟨(a, b), ⟨ha, hab, hb⟩⟩).nonnegative (x, y)))
  have hLength : 0 < (3 / 8 : ℝ) * p := mul_pos (by norm_num) hp
  refine ⟨hIntegrable, ?_⟩
  calc
    _ = (tailTimeNorm 1 J s (R / 8) y.val w).toReal / ((3 / 8 : ℝ) * p) := by
      rw [← hIntegral]
    _ ≤ (C * p * (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y)) / ((3 / 8 : ℝ) * p) :=
      div_le_div_of_nonneg_right hTailReal hLength.le
    _ = ((8 / 3 : ℝ) * C) * (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
      field_simp [hp.ne']

/-- On the fitted donor interval, the ordinary weighted space-time integral of the positive
row, divided by the interval length, is controlled by its terminal transition density. -/
theorem dirichlet_reversed_kernel_shifted_time_mean_harnack_uniform_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (α σ : ℝ) (hα : 0 < α) (hαs : α < s)
        (hσ : 0 < σ) (hσs : σ < s),
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
        (hBounded : Bornology.IsBounded Ω),
      IsOpen Ω' → Ω ⊆ Ω' →
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
        (hKH : IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K),
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK
        hlower hupper ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1
        hBounded hK hlower hupper ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a c b : ℝ) (ha : 0 ≤ a) (hac : a < c) (hcb : c < b)
          (hb : b ≤ 1) (x y : Ω),
          let ac : S := ⟨(a, c), ⟨ha, hac, hcb.le.trans hb⟩⟩
          let cb : S := ⟨(c, b), ⟨ha.trans hac.le, hcb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, hac.trans hcb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k cb).row x z * (k ac).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x : Ω),
          ∃ w : SpaceTime d → ℝ,
            (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ y : Ω,
              w (t, y.val) =
                (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2,
                  sub_lt_self b ht.1, hb⟩⟩).density (x, y)) ∧
            (∀ z, z ∉ Ioc (0 : ℝ) b ×ˢ Ω → w z = 0) ∧
            ∀ (y : Ω) (R : ℝ), 0 < R →
              (3 / 2) * R ^ (2 * s) < b - a →
              ball y.val (16 * R / 7) ⊆ Ω →
              let p := R ^ (2 * s)
              let L := b - a
              let J := Ioo (L - (19 / 16) * p) (L - (13 / 16) * p)
              let A := J ×ˢ (ball y.val (R / 8))ᶜ
              IntegrableOn
                  (fun z : SpaceTime d =>
                    w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)) A ∧
                ((R / 8) ^ (2 * s) *
                  ∫ z in A, w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)) /
                    ((3 / 8 : ℝ) * p) ≤
                  C * (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
  obtain ⟨C, hC, h⟩ := dirichlet_reversed_kernel_shifted_time_mean_harnack_bounded_open_exists hd
    hs hs₁ hds hlower hupper
  refine ⟨C, hC, ?_⟩
  intro α σ hα hαs hσ hσs Ω Ω' hΩ hBounded hΩ' hSub K hK hKH
  exact h Ω hΩ.1 hBounded K hK

/-- The original qualitative-parameter time-mean form is the corresponding
specialization of the structural-constant estimate. -/
theorem dirichlet_reversed_kernel_shifted_time_mean_harnack_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
        (hBounded : Bornology.IsBounded Ω),
      IsOpen Ω' → Ω ⊆ Ω' →
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
        (hKH : IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K),
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK
        hlower hupper ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1
        hBounded hK hlower hupper ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a c b : ℝ) (ha : 0 ≤ a) (hac : a < c) (hcb : c < b)
          (hb : b ≤ 1) (x y : Ω),
          let ac : S := ⟨(a, c), ⟨ha, hac, hcb.le.trans hb⟩⟩
          let cb : S := ⟨(c, b), ⟨ha.trans hac.le, hcb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, hac.trans hcb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k cb).row x z * (k ac).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x : Ω),
          ∃ w : SpaceTime d → ℝ,
            (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ y : Ω,
              w (t, y.val) =
                (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2,
                  sub_lt_self b ht.1, hb⟩⟩).density (x, y)) ∧
            (∀ z, z ∉ Ioc (0 : ℝ) b ×ˢ Ω → w z = 0) ∧
            ∀ (y : Ω) (R : ℝ), 0 < R →
              (3 / 2) * R ^ (2 * s) < b - a →
              ball y.val (16 * R / 7) ⊆ Ω →
              let p := R ^ (2 * s)
              let L := b - a
              let J := Ioo (L - (19 / 16) * p) (L - (13 / 16) * p)
              let A := J ×ˢ (ball y.val (R / 8))ᶜ
              IntegrableOn
                  (fun z : SpaceTime d =>
                    w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)) A ∧
                ((R / 8) ^ (2 * s) *
                  ∫ z in A, w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)) /
                    ((3 / 8 : ℝ) * p) ≤
                  C * (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
  obtain ⟨C, hC, hUniform⟩ :=
    dirichlet_reversed_kernel_shifted_time_mean_harnack_uniform_exists
      hd hs hs₁ hds hlower hupper
  exact ⟨C, hC, hUniform α σ hα hαs hσ hσs⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
