/-
Copyright (c) 2026.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughHalflineHeight
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ForcedEquationRestriction
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.EssentialSupBallIteration
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.QuantitativeWeightedTail
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Weighted essential height on the stationary unit cap -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem ae_on_compact_of_ball_cover {d : ℕ} {ι : Type*}
    {S : Set (Space d)} (hS : IsCompact S) (z : ι → Space d) (r : ℝ)
    (P : Space d → Prop) (hcover : S ⊆ ⋃ i, ball (z i) r)
    (hlocal : ∀ i, ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball (z i) r), P x) :
    ∀ᵐ x ∂(volume : Measure (Space d)).restrict S, P x := by
  classical
  let U : ι → Set (Space d) := fun i => ball (z i) r
  obtain ⟨J, hJ⟩ := hS.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  exact ae_restrict_of_ae_restrict_of_subset hJ
    ((ae_restrict_biUnion_finset_iff (μ := (volume : Measure (Space d))) U J P).2
      (fun i _ => hlocal i))

private theorem stationary_cap_l2_le_of_ae_height
    {d : ℕ} (u : Space d → ℝ) {E D : Set (Space d)} (hED : E ⊆ D)
    (h2 : MemLp u 2 (volume.restrict E)) (h1 : Integrable u (volume.restrict D))
    {Q L A : ℝ} (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    (hmass : (∫ x in D, |u x|) ≤ Q * L)
    (hheight : ∀ᵐ x ∂(volume : Measure (Space d)).restrict E, |u x| ≤ A) :
    (eLpNorm u 2 (volume.restrict E)).toReal ≤ Real.sqrt Q * Real.sqrt (A * L) := by
  have hmassE : (∫ x in E, |u x|) ≤ Q * L :=
    (setIntegral_mono_set h1.abs (Eventually.of_forall fun x => abs_nonneg (u x))
      (Eventually.of_forall fun x hx => hED hx)).trans hmass
  have habs : Integrable (fun x => |u x|) (volume.restrict E) :=
    h1.abs.mono_measure (Measure.restrict_mono_set volume hED)
  have hpoint : ∀ᵐ x ∂(volume : Measure (Space d)).restrict E, (u x) ^ 2 ≤ A * |u x| := by
    filter_upwards [hheight] with x hx
    simpa only [← pow_two, sq_abs] using (mul_le_mul_of_nonneg_right hx (abs_nonneg (u x)))
  have hsquare := integral_mono_ae h2.integrable_sq (habs.const_mul A) hpoint
  rw [integral_const_mul] at hsquare
  have hnorm : eLpNorm u 2 (volume.restrict E) = ENNReal.ofReal
      (Real.sqrt (∫ x in E, ‖u x‖ ^ 2)) := by
    have h := h2.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simpa [Real.sqrt_eq_rpow] using h
  have hnormSq : (eLpNorm u 2 (volume.restrict E)).toReal ^ 2 = ∫ x in E, (u x) ^ 2 := by
    rw [hnorm, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt]
    · simp only [Real.norm_eq_abs, sq_abs]
    · exact integral_nonneg (fun x => sq_nonneg ‖u x‖)
  have hsq : (eLpNorm u 2 (volume.restrict E)).toReal ^ 2 ≤ Q * (A * L) := by
    rw [hnormSq]
    calc
      _ ≤ A * (∫ x in E, |u x|) := hsquare
      _ ≤ A * (Q * L) := mul_le_mul_of_nonneg_left hmassE hA
      _ = Q * (A * L) := by ring
  have hroot := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul hQ] at hroot
  exact hroot

private theorem stationary_child_radius_mass_bound
    {d : ℕ} {s Q Cu L F : ℝ} {u : Space d → ℝ} {z₀ : Space d}
    (hQ : 0 < Q) (hCuPos : 0 < Cu) (hL : 0 ≤ L)
    (hz₀ : dist z₀ 0 ≤ (21 / 32 : ℝ))
    (huEnergy : MemLocalEnergy s (ball (0 : Space d) (4 / 3)) (ball 0 (4 / 3)) u)
    (hunit : IntegrableOn u (ball (0 : Space d) 1))
    (hmass : (∫ x in ball (0 : Space d) 1, |u x|) ≤ Q * L)
    (hlocal : ∀ (z : Space d) (r : ℝ), 0 < r → ball z r ⊆ ball 0 1 →
      ∀ᵐ x ∂volume.restrict (ball z (r / 2)),
        |u x| ≤ Cu * (r ^ (-(d : ℝ) / 2) * (eLpNorm u 2 (volume.restrict (ball z r))).toReal +
          (tail s (r / 2) z (fun q : SpaceTime d => u q.2) 0).toReal + r ^ (2 * s) * F))
    (htailFor : ∀ (z : Space d), ‖z‖ ≤ 1 → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      (tail s (r / 2) z (fun q : SpaceTime d => u q.2) 0).toReal ≤
        (Q * (2 : ℝ) ^ (d : ℝ)) * (r ^ (-(d : ℝ)) * L))
    (hscaleF : ∀ (r : ℝ), 0 < r → r ≤ 1 → r ^ (2 * s) * F ≤ r ^ (-(d : ℝ)) * L) :
    let S := Real.sqrt Q + Q * (2 : ℝ) ^ (d : ℝ) + 1
    let C0 := Cu * S
    ∀ rho sigma A : ℝ,
        (1 / 2 : ℝ) ≤ rho → rho < sigma → sigma ≤ 1 → 0 ≤ A →
        (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball (z₀ : Space d) (sigma / 4)),
          |u x| ≤ A) →
        ∀ᵐ x ∂(volume : Measure (Space d)).restrict (closedBall (z₀ : Space d) (rho / 4)),
          |u x| ≤ C0 * (((sigma - rho) / 8) ^ (-(d : ℝ) / 2) * Real.sqrt (A * L) +
            ((sigma - rho) / 8) ^ (-(d : ℝ)) * L + 0) := by
  intro S C0
  have hQP : 0 ≤ Q * (2 : ℝ) ^ (d : ℝ) := by positivity
  intro rho sigma A hrho hrs hsigma hA hheight
  let r : ℝ := (sigma - rho) / 8
  have hr : 0 < r := div_pos (sub_pos.mpr hrs) (by norm_num)
  have hr1 : r ≤ 1 := by dsimp only [r]; linarith only [hrho, hsigma]
  let Children := {z : Space d // z ∈ closedBall (z₀ : Space d) (rho / 4)}
  let X : ℝ := r ^ (-(d : ℝ) / 2) * Real.sqrt (A * L)
  let Y : ℝ := r ^ (-(d : ℝ)) * L
  have hX : 0 ≤ X := mul_nonneg (Real.rpow_nonneg hr.le _) (Real.sqrt_nonneg _)
  have hY : 0 ≤ Y := mul_nonneg (Real.rpow_nonneg hr.le _) hL
  change ∀ᵐ x ∂(volume : Measure (Space d)).restrict
    (closedBall (z₀ : Space d) (rho / 4)), |u x| ≤ C0 * (X + Y + 0)
  apply ae_on_compact_of_ball_cover (ι := Children) (isCompact_closedBall _ _)
    Subtype.val (r / 2) (fun x => |u x| ≤ C0 * (X + Y + 0))
  · intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by linarith only [hr])⟩
  · intro z
    have hzz₀ : dist (z : Space d) (z₀ : Space d) ≤ rho / 4 := mem_closedBall.mp z.property
    have hz : ‖(z : Space d)‖ ≤ 1 := by
      rw [← dist_zero_right]
      have ht := dist_triangle (z : Space d) (z₀ : Space d) 0
      linarith only [ht, hzz₀, hz₀, hrs, hsigma]
    have hfit : ball (z : Space d) r ⊆ ball (z₀ : Space d) (sigma / 4) := by
      intro w hw
      have hwz := mem_ball.mp hw
      have ht := dist_triangle w (z : Space d) (z₀ : Space d)
      apply mem_ball.mpr
      dsimp only [r] at hwz
      linarith only [ht, hwz, hzz₀, hrs]
    have hball : ball (z : Space d) r ⊆ ball (0 : Space d) 1 := by
      intro w hw
      have hwσ := mem_ball.mp (hfit hw)
      have ht := dist_triangle w (z₀ : Space d) 0
      exact mem_ball.mpr (by linarith only [ht, hwσ, hz₀, hsigma])
    have hball₂ := hball.trans (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4 / 3))
    have hl2 := stationary_cap_l2_le_of_ae_height u hball
      (huEnergy.2.1.mono_measure (Measure.restrict_mono_set volume hball₂))
      hunit hQ.le hA hmass (ae_restrict_of_ae_restrict_of_subset hfit hheight)
    have hfirst : r ^ (-(d : ℝ) / 2) *
        (eLpNorm u 2 (volume.restrict (ball (z : Space d) r))).toReal ≤ Real.sqrt Q * X := by
      have hh := mul_le_mul_of_nonneg_left hl2 (Real.rpow_nonneg hr.le (-(d : ℝ) / 2))
      convert hh using 1
      dsimp only [X]
      ring
    have hsecond : (tail s (r / 2) (z : Space d) (fun q : SpaceTime d => u q.2) 0).toReal ≤
        (Q * (2 : ℝ) ^ (d : ℝ)) * Y := htailFor (z : Space d) hz r hr hr1
    have hthird : r ^ (2 * s) * F ≤ Y := hscaleF r hr hr1
    have hcoeff1 : Real.sqrt Q ≤ S := by dsimp only [S]; linarith only [hQP]
    have hcoeff2 : Q * (2 : ℝ) ^ (d : ℝ) + 1 ≤ S := by
      dsimp only [S]
      linarith only [Real.sqrt_nonneg Q]
    filter_upwards [hlocal (z : Space d) r hr hball] with x hx
    calc
      _ ≤ _ := hx
      _ ≤ Cu * (Real.sqrt Q * X + (Q * (2 : ℝ) ^ (d : ℝ)) * Y + Y) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hfirst hsecond) hthird) hCuPos.le
      _ = Cu * (Real.sqrt Q * X + (Q * (2 : ℝ) ^ (d : ℝ) + 1) * Y) := by ring
      _ ≤ Cu * (S * X + S * Y) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hcoeff1 hX)
          (mul_le_mul_of_nonneg_right hcoeff2 hY)) hCuPos.le
      _ = C0 * (X + Y + 0) := by dsimp only [C0]; ring

/-- The essential height on the closed three-quarter ball of a raw forced stationary
Dirichlet solution is bounded by its weighted mass and the restricted source
infinity norm. The energy hypothesis uses the single regional ball of radius `4/3`. -/
theorem stationary_forced_dirichlet_ae_weighted_height_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (u : Space d → ℝ), AEMeasurable u (volume : Measure (Space d)) →
      MemLocalEnergy s (ball (0 : Space d) (4 / 3)) (ball (0 : Space d) (4 / 3)) u →
      weightedTailNorm s u < ∞ →
      ∀ f : Space d → ℝ,
      MemLp f ⊤ (volume.restrict (Ω ∩ ball (0 : Space d) 1)) →
      (∀ p : HsZero d s (Ω ∩ ball (0 : Space d) 1),
        energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) =
          ∫ y in Ω ∩ ball (0 : Space d) 1, f y * (Hs.toL2 s (p : Hs d s)) y) →
      u =ᵐ[(volume : Measure (Space d)).restrict (ball (0 : Space d) 1 \ Ω)] 0 →
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict (closedBall (0 : Space d) (3 / 4)),
        |u x| ≤ C * ((weightedTailNorm s u).toReal +
          (eLpNorm f ⊤ (volume.restrict (Ω ∩ ball (0 : Space d) 1))).toReal) := by
  obtain ⟨Q, hQ, hCompare⟩ := weighted_tail_local_mass_and_tail_comparisons_exists hd hs0
  obtain ⟨Cu, hCu, hUpper⟩ :=
    stationary_forced_dirichlet_ae_local_bound_exists hd hs0 hs1 hlambda hLambda
  have hCuPos : 0 < Cu := zero_lt_one.trans_le hCu
  let S : ℝ := Real.sqrt Q + Q * (2 : ℝ) ^ (d : ℝ) + 1
  have hQP : 0 ≤ Q * (2 : ℝ) ^ (d : ℝ) :=
    mul_nonneg hQ.le (Real.rpow_pos_of_pos (by norm_num) _).le
  have hS : 0 < S := by
    dsimp only [S]
    linarith only [Real.sqrt_nonneg Q, hQP]
  let C0 : ℝ := Cu * S
  obtain ⟨C, hC, hIterate⟩ := essential_sup_ball_radius_iteration_exists
    d hd C0 (mul_pos hCuPos hS)
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K0 hK u hu huEnergy hutail f hf hform hzero
  let N : ℝ := (weightedTailNorm s u).toReal
  let F : ℝ := (eLpNorm f ⊤ (volume.restrict (Ω ∩ ball (0 : Space d) 1))).toReal
  let L : ℝ := N + F
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hL : 0 ≤ L := add_nonneg hN hF
  have hNL : N ≤ L := le_add_of_nonneg_right hF
  have hFL : F ≤ L := le_add_of_nonneg_left hN
  obtain ⟨hunit, hmassN, hTail⟩ := hCompare u hu hutail
  have hmass : (∫ x in ball (0 : Space d) 1, |u x|) ≤ Q * L :=
    hmassN.trans (mul_le_mul_of_nonneg_left hNL hQ.le)
  have hlocal (z : Space d) (r : ℝ) (hr : 0 < r) (hball : ball z r ⊆ ball (0 : Space d) 1) :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball z (r / 2)),
        |u x| ≤ Cu * (r ^ (-(d : ℝ) / 2) *
          (eLpNorm u 2 (volume.restrict (ball z r))).toReal +
          (tail s (r / 2) z (fun q : SpaceTime d => u q.2) 0).toReal +
          r ^ (2 * s) * F) := by
    have hball₂ : ball z r ⊆ ball (0 : Space d) (4 / 3) :=
      hball.trans (ball_subset_ball (by norm_num))
    have hclosure : closure (ball z r) ⊆ ball (0 : Space d) (4 / 3) :=
      ((closure_mono hball).trans closure_ball_subset_closedBall).trans
        (closedBall_subset_ball (by norm_num))
    have henergy : MemLocalEnergy s (ball z r) (ball (0 : Space d) (4 / 3)) u :=
      ⟨huEnergy.1, huEnergy.2.1.mono_measure (Measure.restrict_mono_set volume hball₂),
        (fractionalEnergy_mono s u hball₂ Subset.rfl).trans_lt huEnergy.2.2⟩
    have hDE : Ω ∩ ball z r ⊆ Ω ∩ ball (0 : Space d) 1 :=
      fun _ hw => ⟨hw.1, hball hw.2⟩
    have hsourceMeasure : (volume : Measure (Space d)).restrict (Ω ∩ ball z r) ≤
        volume.restrict (Ω ∩ ball (0 : Space d) 1) :=
      Measure.restrict_mono_set volume hDE
    have hsourceNorm : (eLpNorm f ⊤ (volume.restrict (Ω ∩ ball z r))).toReal ≤ F :=
      ENNReal.toReal_mono hf.eLpNorm_lt_top.ne (eLpNorm_mono_measure f hsourceMeasure)
    have hzeroSub : ball z r \ Ω ⊆ ball (0 : Space d) 1 \ Ω :=
      fun _ hw => ⟨hball hw.1, hw.2⟩
    have hbound := (hUpper Ω hΩ K0 hK z r hr (ball (0 : Space d) (4 / 3)) isOpen_ball
      hclosure u hu henergy hutail f (hf.mono_measure hsourceMeasure)
      (forced_energyForm_eq_source_on_subset (hΩ.measurableSet.inter measurableSet_ball)
        (hΩ.measurableSet.inter measurableSet_ball) hDE K0 u f hform)
      (ae_restrict_of_ae_restrict_of_subset hzeroSub hzero)).2
    filter_upwards [hbound] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hsourceNorm
        (Real.rpow_nonneg hr.le _)) _) hCuPos.le)
  have htailFor (z : Space d) (hz : ‖z‖ ≤ 1) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
      (tail s (r / 2) z (fun q : SpaceTime d => u q.2) 0).toReal ≤
        (Q * (2 : ℝ) ^ (d : ℝ)) * (r ^ (-(d : ℝ)) * L) := by
    have ht := (hTail z hz (r / 2) (by linarith only [hr]) (by linarith only [hr1])).2.1
    have hscale : (r / 2) ^ (-(d : ℝ)) = (2 : ℝ) ^ (d : ℝ) * r ^ (-(d : ℝ)) := by
      rw [Real.div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    rw [hscale] at ht
    calc
      _ ≤ Q * ((2 : ℝ) ^ (d : ℝ) * r ^ (-(d : ℝ))) * N := ht
      _ ≤ Q * ((2 : ℝ) ^ (d : ℝ) * r ^ (-(d : ℝ))) * L :=
        mul_le_mul_of_nonneg_left hNL
          (mul_nonneg hQ.le (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (Real.rpow_nonneg hr.le _)))
      _ = _ := by ring
  have hscaleF (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
      r ^ (2 * s) * F ≤ r ^ (-(d : ℝ)) * L := by
    have hrpow : r ^ (2 * s) ≤ 1 :=
      Real.rpow_le_one hr.le hr1 (mul_nonneg (by norm_num) hs0.le)
    have hrpow' : 1 ≤ r ^ (-(d : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (neg_nonpos.mpr (Nat.cast_nonneg d))
    calc
      r ^ (2 * s) * F ≤ 1 * F := mul_le_mul_of_nonneg_right hrpow hF
      _ = F := one_mul F
      _ ≤ L := hFL
      _ = 1 * L := (one_mul L).symm
      _ ≤ r ^ (-(d : ℝ)) * L := mul_le_mul_of_nonneg_right hrpow' hL
  let M : ℝ := Cu * ((1 / 16 : ℝ) ^ (-(d : ℝ) / 2) *
    (eLpNorm u 2 (volume.restrict (ball (0 : Space d) (4 / 3)))).toReal +
    (Q * (2 : ℝ) ^ (d : ℝ) + 1) * ((1 / 16 : ℝ) ^ (-(d : ℝ)) * L))
  have hseed : ∀ᵐ x ∂(volume : Measure (Space d)).restrict
      (closedBall (0 : Space d) (15 / 16)), |u x| ≤ M := by
    let SeedCenters := {z : Space d // z ∈ closedBall (0 : Space d) (15 / 16)}
    apply ae_on_compact_of_ball_cover (ι := SeedCenters) (isCompact_closedBall _ _)
      Subtype.val (1 / 32) (fun x => |u x| ≤ M)
    · intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by norm_num)⟩
    · intro z
      have hz : ‖(z : Space d)‖ ≤ (15 / 16 : ℝ) := by
        simpa only [mem_closedBall, dist_zero_right] using z.property
      have hball : ball (z : Space d) (1 / 16) ⊆ ball (0 : Space d) 1 := by
        intro w hw
        have hwz := mem_ball.mp hw
        have ht := dist_triangle w (z : Space d) 0
        have hzdist : dist (z : Space d) 0 ≤ (15 / 16 : ℝ) := by
          simpa only [dist_zero_right] using hz
        exact mem_ball.mpr (by linarith only [ht, hwz, hzdist])
      have hball₂ := hball.trans (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4 / 3))
      have hl2 := ENNReal.toReal_mono huEnergy.2.1.eLpNorm_lt_top.ne
        (eLpNorm_mono_measure u (Measure.restrict_mono_set volume hball₂))
      have hbound := hlocal (z : Space d) (1 / 16) (by norm_num) hball
      have ht := htailFor (z : Space d) (by linarith only [hz]) (1 / 16)
        (by norm_num) (by norm_num)
      have hfScale := hscaleF (1 / 16) (by norm_num) (by norm_num)
      have hbound' : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball (z : Space d) (1 / 32)),
          |u x| ≤ Cu * ((1 / 16 : ℝ) ^ (-(d : ℝ) / 2) *
            (eLpNorm u 2 (volume.restrict (ball (z : Space d) (1 / 16)))).toReal +
            (tail s ((1 / 16 : ℝ) / 2) (z : Space d) (fun q : SpaceTime d => u q.2) 0).toReal +
            (1 / 16 : ℝ) ^ (2 * s) * F) := by
        rw [show (1 / 32 : ℝ) = (1 / 16 : ℝ) / 2 by norm_num]
        exact hbound
      filter_upwards [hbound'] with x hx
      dsimp only [M]
      refine hx.trans (mul_le_mul_of_nonneg_left ?_ hCuPos.le)
      rw [add_mul, one_mul, ← add_assoc]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hl2 (Real.rpow_nonneg (by norm_num) _)) ht) hfScale
  let Centers := {z : Space d // z ∈ closedBall (0 : Space d) (21 / 32)}
  change ∀ᵐ x ∂(volume : Measure (Space d)).restrict (closedBall (0 : Space d) (3 / 4)),
    |u x| ≤ C * L
  apply ae_on_compact_of_ball_cover (ι := Centers) (isCompact_closedBall _ _)
    Subtype.val (1 / 8) (fun x => |u x| ≤ C * L)
  · intro x hx
    have hxnorm : ‖x‖ ≤ (3 / 4 : ℝ) := by
      simpa only [mem_closedBall, dist_zero_right] using hx
    let z : Space d := (7 / 8 : ℝ) • x
    have hznorm : ‖z‖ = (7 / 8 : ℝ) * ‖x‖ := by
      dsimp only [z]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8)]
    have hz : z ∈ closedBall (0 : Space d) (21 / 32) := by
      rw [mem_closedBall, dist_zero_right, hznorm]
      linarith only [hxnorm]
    have hxz : x ∈ ball z (1 / 8) := by
      rw [mem_ball, dist_eq_norm]
      have hsub : x - z = (1 / 8 : ℝ) • x := by
        calc
          x - z = (1 : ℝ) • x - (7 / 8 : ℝ) • x := by simp only [z, one_smul]
          _ = (1 / 8 : ℝ) • x := by rw [← sub_smul]; congr 1; norm_num
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      linarith only [hxnorm]
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hxz⟩
  · intro z₀
    have hz₀ : dist (z₀ : Space d) 0 ≤ (21 / 32 : ℝ) := mem_closedBall.mp z₀.property
    have hbuffer : closedBall (z₀ : Space d) (1 / 4) ⊆ closedBall (0 : Space d) (15 / 16) := by
      intro w hw
      have hwz := mem_closedBall.mp hw
      have ht := dist_triangle w (z₀ : Space d) 0
      exact mem_closedBall.mpr (by linarith only [ht, hwz, hz₀])
    have hchild := stationary_child_radius_mass_bound hQ hCuPos hL hz₀
      huEnergy hunit hmass hlocal htailFor hscaleF
    have hfinal := hIterate (z₀ : Space d) u L 0 M hu hL le_rfl
      (ae_restrict_of_ae_restrict_of_subset hbuffer hseed) hchild
    exact ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall
      (by simpa only [add_zero] using hfinal)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
