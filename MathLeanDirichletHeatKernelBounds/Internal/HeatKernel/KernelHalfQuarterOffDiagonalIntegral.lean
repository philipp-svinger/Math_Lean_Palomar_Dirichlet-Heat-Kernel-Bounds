/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.CanonicalTailIntegralMean
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.PositiveFiniteStripCover
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A finite-cover consequence of the canonical reflected-row tail estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set

private def donorTimePower (L : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then L / 4 else if i = 1 then L / 3 else 4 * L / 9

private theorem donor_time_power_bounds {L : ℝ} (hL : 0 < L) (i : Fin 3) :
    0 < donorTimePower L i ∧ donorTimePower L i ≤ 4 * L / 9 := by
  fin_cases i <;> constructor <;> norm_num [donorTimePower] <;> linarith only [hL]

private theorem half_quarter_time_cover {L t : ℝ} (hL : 0 < L) (ht : t ∈ Ioo (L / 2) (3 * L / 4)) :
    ∃ i : Fin 3, t ∈ Ioo (L - (19 / 16) * donorTimePower L i)
      (L - (13 / 16) * donorTimePower L i) := by
  rcases ht with ⟨ht₁, ht₂⟩
  by_cases h₁ : t < 5 * L / 8
  · refine ⟨2, ?_⟩
    norm_num only [donorTimePower, Fin.reduceEq, ite_false, mem_Ioo]
    constructor <;> linarith only [hL, ht₁, h₁]
  by_cases h₂ : t < 23 * L / 32
  · refine ⟨1, ?_⟩
    norm_num only [donorTimePower, Fin.reduceEq, ite_false, ite_true, mem_Ioo]
    constructor <;> linarith only [hL, h₁, h₂]
  · refine ⟨0, ?_⟩
    simp only [donorTimePower, ite_true, mem_Ioo]
    constructor <;> linarith only [hL, h₂, ht₂]

/-- The exact half-quarter strip of the off-diagonal integral is controlled by
one reflected Dirichlet row. The three radii are fitted inside
`ball y (16 * r₃ / 7)`, and the common exterior starts at `r₃ / 8`.
The spatial fitting hypothesis is part of the conclusion's input. -/
theorem dirichlet_reversed_kernel_half_quarter_off_diagonal_integral_exists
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
            ∀ (y : Ω) (e : ℝ),
              ((4 * (b - a) / 9) ^ (1 / (2 * s))) / 8 ≤ e →
              ball y.val (16 * ((4 * (b - a) / 9) ^ (1 / (2 * s))) / 7) ⊆ Ω →
              let L := b - a
              let E := (ball y.val e)ᶜ
              let T := Ioo (L / 2) (3 * L / 4) ×ˢ E
              IntegrableOn
                  (fun z : SpaceTime d =>
                    w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)) T ∧
                ∫ z in T,
                    w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s) ≤
                  C * (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
  obtain ⟨C₀, hC₀, hMean⟩ :=
    dirichlet_reversed_kernel_shifted_time_mean_harnack_exists hd hs hs₁ hds
      hα hαs hσ hσs hlower hupper
  let c := (3 / 8 : ℝ) * (8 : ℝ) ^ (2 * s) * C₀
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨3 * c, by positivity, ?_⟩
  intro Ω Ω' hΩ hBounded hΩ' hSub K hK hKH S P Q k hComp a b ha hab hb x
  obtain ⟨w, hW, hWZero, hStrip⟩ :=
    hMean Ω Ω' hΩ hBounded hΩ' hSub K hK hKH k hComp a b ha hab hb x
  refine ⟨w, hW, hWZero, ?_⟩
  intro y e he hFit L E T
  let F (z : SpaceTime d) := w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)
  let Pxy := (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y)
  have hL : 0 < L := sub_pos.mpr hab
  let p := donorTimePower L
  let R (i : Fin 3) := (p i) ^ (1 / (2 * s))
  let J (i : Fin 3) := Ioo (L - (19 / 16) * p i) (L - (13 / 16) * p i)
  let A (i : Fin 3) := J i ×ˢ (ball y.val (R i / 8))ᶜ
  have hrad (i : Fin 3) : R i ≤ (4 * L / 9) ^ (1 / (2 * s)) :=
    Real.rpow_le_rpow (donor_time_power_bounds hL i).1.le
      (donor_time_power_bounds hL i).2 (by positivity)
  have hpositive (z : SpaceTime d) : 0 ≤ F z := by
    by_cases hz : z ∈ Ioc (0 : ℝ) b ×ˢ Ω
    · let u : Ω := ⟨z.2, hz.2⟩
      have hw := hW z.1 hz.1 u
      change w (z.1, z.2) = _ at hw
      exact div_nonneg (hw.ge.trans' ((k _).nonnegative (x, u))) (Real.rpow_nonneg (norm_nonneg _)
        _)
    · dsimp only [F]
      rw [hWZero z hz, zero_div]
  have hcover : T ⊆ ⋃ i, A i := by
    intro z hz
    obtain ⟨i, hi⟩ := half_quarter_time_cover hL hz.1
    refine mem_iUnion.mpr ⟨i, hi, ?_⟩
    apply compl_subset_compl.mpr _ hz.2
    apply ball_subset_ball
    exact (div_le_div_of_nonneg_right (hrad i) (by norm_num : (0 : ℝ) ≤ 8)).trans he
  have hbound (i : Fin 3) : IntegrableOn F (A i) ∧ ∫ z in A i, F z ≤ c * Pxy := by
    obtain ⟨hpi, hmax⟩ := donor_time_power_bounds hL i
    have hR : 0 < R i := Real.rpow_pos_of_pos hpi _
    have hpow : (R i) ^ (2 * s) = p i := by
      dsimp only [R]
      rw [← Real.rpow_mul hpi.le, one_div_mul_cancel (by positivity : 2 * s ≠ 0), Real.rpow_one]
    have hroom : (3 / 2 : ℝ) * (R i) ^ (2 * s) < L := by
      rw [hpow]
      change p i ≤ 4 * L / 9 at hmax
      linarith only [hL, hmax]
    have hball : ball y.val (16 * R i / 7) ⊆ Ω :=
      (ball_subset_ball (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hrad i) (by norm_num : 0 ≤ (16 : ℝ))) (by norm_num : 0 ≤
          (7 : ℝ)))).trans hFit
    have raw := hStrip y (R i) hR hroom hball
    dsimp only at raw
    have hJ : Ioo (b - a - 19 / 16 * R i ^ (2 * s)) (b - a - 13 / 16 * R i ^ (2 * s)) = J i := by
      rw [hpow]
    rw [hJ] at raw
    refine ⟨raw.1, ?_⟩
    exact (positive_tail_strip_remove_time_mean hR raw.2).trans_eq (by
      dsimp only [c, Pxy, A, F]
      ring)
  obtain ⟨hInt, hsum⟩ := positive_integral_le_sum_of_finite_cover volume F hpositive A hcover
    (fun _ => c * Pxy) hbound
  refine ⟨hInt, hsum.trans_eq ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
end
