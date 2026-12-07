/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicCampanato
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling

/-! Pointwise consequences and algebra of the public parabolic Hölder norm. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric
open scoped ENNReal Topology

variable {d : ℕ}

private theorem holder_sup_le_norm (s β : ℝ) (A : Set (SpaceTime d))
    (u : SpaceTime d → ℝ) :
    parabolicSupNorm A u ≤ parabolicHolderNorm s β A u := by
  rw [parabolicHolderNorm_eq_sup_add_seminorm]
  exact le_add_right le_rfl

private theorem holder_semi_le_norm (s β : ℝ) (A : Set (SpaceTime d))
    (u : SpaceTime d → ℝ) :
    parabolicHolderSeminorm s β A u ≤ parabolicHolderNorm s β A u := by
  rw [parabolicHolderNorm_eq_sup_add_seminorm]
  exact le_add_left le_rfl

/-- A finite public full norm gives both the pointwise bound and the quotient bound.
The real constant is used only after excluding infinity. -/
theorem parabolicHolder_pointwise_of_finite (s β : ℝ) (A : Set (SpaceTime d))
    (u : SpaceTime d → ℝ) (hfin : parabolicHolderNorm s β A u ≠ ∞) :
    (∀ z ∈ A, |u z| ≤ (parabolicHolderNorm s β A u).toReal) ∧
    (∀ z ∈ A, ∀ w ∈ A,
      |u z - u w| /
        (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β) ≤
          (parabolicHolderNorm s β A u).toReal) := by
  constructor
  · intro z hz
    apply (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    exact (le_iSup_of_le ⟨z, hz⟩ le_rfl).trans (holder_sup_le_norm s β A u)
  · intro z hz w hw
    apply (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    have hq : ENNReal.ofReal
        (|u z - u w| /
          (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β)) ≤
        parabolicHolderSeminorm s β A u := by
      unfold parabolicHolderSeminorm
      apply le_iSup_of_le ⟨z, hz⟩
      exact le_iSup_of_le ⟨w, hw⟩ le_rfl
    exact hq.trans (holder_semi_le_norm s β A u)

/-- Finiteness of the full norm justifies real bounds for its separate summands. -/
theorem parabolicHolder_component_bounds (s β : ℝ) (A : Set (SpaceTime d))
    (u : SpaceTime d → ℝ) (hfin : parabolicHolderNorm s β A u ≠ ∞) :
    (∀ z ∈ A, |u z| ≤ (parabolicSupNorm A u).toReal) ∧
    (∀ z ∈ A, ∀ w ∈ A,
      |u z - u w| /
        (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β) ≤
          (parabolicHolderSeminorm s β A u).toReal) := by
  have hSfin : parabolicSupNorm A u ≠ ∞ :=
    (lt_of_le_of_lt (holder_sup_le_norm s β A u)
      (lt_top_iff_ne_top.mpr hfin)).ne
  have hHfin : parabolicHolderSeminorm s β A u ≠ ∞ :=
    (lt_of_le_of_lt (holder_semi_le_norm s β A u)
      (lt_top_iff_ne_top.mpr hfin)).ne
  constructor
  · intro z hz
    apply (ENNReal.ofReal_le_iff_le_toReal hSfin).mp
    exact le_iSup_of_le ⟨z, hz⟩ le_rfl
  · intro z hz w hw
    apply (ENNReal.ofReal_le_iff_le_toReal hHfin).mp
    unfold parabolicHolderSeminorm
    apply le_iSup_of_le ⟨z, hz⟩
    exact le_iSup_of_le ⟨w, hw⟩ le_rfl

/-- Pointwise supremum and difference bounds imply a finite public full norm. -/
theorem parabolicHolderNorm_finite_of_pointwise_bounds
    (s β : ℝ) (A : Set (SpaceTime d)) (u : SpaceTime d → ℝ)
    (S H : ℝ) (hS : ∀ z ∈ A, |u z| ≤ S)
    (hH : ∀ z ∈ A, ∀ w ∈ A,
      |u z - u w| ≤ H *
        (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β)) :
    parabolicHolderNorm s β A u ≠ ∞ ∧
      parabolicHolderNorm s β A u ≤ ENNReal.ofReal S + ENNReal.ofReal H := by
  have hbound := parabolicHolderNorm_le_of_pointwise_bounds s β A u S H hS hH
  have htop : ENNReal.ofReal S + ENNReal.ofReal H ≠ ∞ := by finiteness
  exact ⟨(lt_of_le_of_lt hbound (lt_top_iff_ne_top.mpr htop)).ne, hbound⟩

/-- Restriction preserves the public full Hölder norm bound. -/
theorem parabolicHolderNorm_restrict (s β : ℝ) {A B : Set (SpaceTime d)}
    (hBA : B ⊆ A) (u : SpaceTime d → ℝ) :
    parabolicHolderNorm s β B u ≤ parabolicHolderNorm s β A u := by
  simp only [parabolicHolderNorm_eq_sup_add_seminorm]
  apply add_le_add
  · unfold parabolicSupNorm
    apply iSup_le
    intro z
    exact le_iSup_of_le ⟨z, hBA z.property⟩ le_rfl
  · unfold parabolicHolderSeminorm
    apply iSup_le
    intro z
    apply iSup_le
    intro w
    exact le_iSup_of_le ⟨z, hBA z.property⟩
      (le_iSup_of_le ⟨w, hBA w.property⟩ le_rfl)

/-- The anisotropic separation is strictly positive for distinct points. -/
theorem parabolicHolderDenom_pos (s β : ℝ) (hs : 0 < s) (hβ : 0 < β)
    {z w : SpaceTime d} (hzw : z ≠ w) :
    0 < |z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β := by
  have ht : 0 < β / (2 * s) := div_pos hβ (by positivity)
  by_cases htime : z.1 = w.1
  · have hspace : z.2 ≠ w.2 := by
      intro h
      exact hzw (Prod.ext htime h)
    have hp : 0 < ‖z.2 - w.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hspace)
    exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg (abs_nonneg _) _) 
      (Real.rpow_pos_of_pos hp _)
  · have hp : 0 < |z.1 - w.1| := abs_pos.mpr (sub_ne_zero.mpr htime)
    exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hp _)
      (Real.rpow_nonneg (norm_nonneg _) _)

/-- Finite full norm bounds actual differences, including coincident points. -/
theorem parabolicHolder_difference_of_finite (s β : ℝ) (hs : 0 < s)
    (hβ : 0 < β) (A : Set (SpaceTime d)) (u : SpaceTime d → ℝ)
    (hfin : parabolicHolderNorm s β A u ≠ ∞)
    {z w : SpaceTime d} (hz : z ∈ A) (hw : w ∈ A) :
    |u z - u w| ≤ (parabolicHolderNorm s β A u).toReal *
      (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β) := by
  by_cases hzw : z = w
  · subst w
    have ht : 0 < β / (2 * s) := div_pos hβ (by positivity)
    simp [Real.zero_rpow ht.ne' , Real.zero_rpow hβ.ne']
  · have hδ := parabolicHolderDenom_pos s β hs hβ hzw
    exact (div_le_iff₀ hδ).mp
      ((parabolicHolder_pointwise_of_finite s β A u hfin).2 z hz w hw)


/-- The seminorm component alone controls pointwise differences. -/
theorem parabolicHolder_difference_of_finite_semi (s β : ℝ) (hs : 0 < s)
    (hβ : 0 < β) (A : Set (SpaceTime d)) (u : SpaceTime d → ℝ)
    (hfin : parabolicHolderNorm s β A u ≠ ∞)
    {z w : SpaceTime d} (hz : z ∈ A) (hw : w ∈ A) :
    |u z - u w| ≤ (parabolicHolderSeminorm s β A u).toReal *
      (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β) := by
  by_cases hzw : z = w
  · subst w
    have ht : 0 < β / (2 * s) := div_pos hβ (by positivity)
    simp [Real.zero_rpow ht.ne', Real.zero_rpow hβ.ne']
  · have hδ := parabolicHolderDenom_pos s β hs hβ hzw
    exact (div_le_iff₀ hδ).mp
      ((parabolicHolder_component_bounds s β A u hfin).2 z hz w hw)

/-- Scalar multiplication preserves the full Hölder norm, with an explicit real bound. -/
theorem parabolicHolderNorm_smul (s β : ℝ) (hs : 0 < s) (hβ : 0 < β)
    (A : Set (SpaceTime d)) (u : SpaceTime d → ℝ)
    (hfin : parabolicHolderNorm s β A u ≠ ∞) (c : ℝ) :
    parabolicHolderNorm s β A (fun z => c * u z) ≤
      ENNReal.ofReal (|c| * (parabolicHolderNorm s β A u).toReal) +
      ENNReal.ofReal (|c| * (parabolicHolderNorm s β A u).toReal) := by
  let N := (parabolicHolderNorm s β A u).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  apply parabolicHolderNorm_le_of_pointwise_bounds
  · intro z hz
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((parabolicHolder_pointwise_of_finite s β A u hfin).1 z hz) (abs_nonneg _)
  · intro z hz w hw
    have h := parabolicHolder_difference_of_finite s β hs hβ A u hfin hz hw
    have h' := mul_le_mul_of_nonneg_left h (abs_nonneg c)
    simpa only [← mul_sub, abs_mul, mul_assoc] using h'

/-- Addition preserves the full Hölder norm under finite norm hypotheses. -/
theorem parabolicHolderNorm_add (s β : ℝ) (hs : 0 < s) (hβ : 0 < β)
    (A : Set (SpaceTime d)) (u v : SpaceTime d → ℝ)
    (hu : parabolicHolderNorm s β A u ≠ ∞)
    (hv : parabolicHolderNorm s β A v ≠ ∞) :
    parabolicHolderNorm s β A (fun z => u z + v z) ≤
      ENNReal.ofReal ((parabolicHolderNorm s β A u).toReal +
        (parabolicHolderNorm s β A v).toReal) +
      ENNReal.ofReal ((parabolicHolderNorm s β A u).toReal +
        (parabolicHolderNorm s β A v).toReal) := by
  apply parabolicHolderNorm_le_of_pointwise_bounds
  · intro z hz
    exact (abs_add_le _ _).trans (add_le_add
      ((parabolicHolder_pointwise_of_finite s β A u hu).1 z hz)
      ((parabolicHolder_pointwise_of_finite s β A v hv).1 z hz))
  · intro z hz w hw
    have h₁ := parabolicHolder_difference_of_finite s β hs hβ A u hu hz hw
    have h₂ := parabolicHolder_difference_of_finite s β hs hβ A v hv hz hw
    have htri := abs_add_le (u z - u w) (v z - v w)
    have heq : (u z + v z) - (u w + v w) =
        (u z - u w) + (v z - v w) := by ring
    rw [heq]
    calc
      _ ≤ |u z - u w| + |v z - v w| := htri
      _ ≤ _ := by nlinarith


/-- A product of finite Hölder functions has a quantitative full norm bound. -/
theorem parabolicHolderNorm_mul (s β : ℝ) (hs : 0 < s) (hβ : 0 < β)
    (A : Set (SpaceTime d)) (u v : SpaceTime d → ℝ)
    (hu : parabolicHolderNorm s β A u ≠ ∞)
    (hv : parabolicHolderNorm s β A v ≠ ∞) :
    parabolicHolderNorm s β A (fun z => u z * v z) ≤
      ENNReal.ofReal ((parabolicHolderNorm s β A u).toReal *
        (parabolicHolderNorm s β A v).toReal) +
      ENNReal.ofReal (2 * (parabolicHolderNorm s β A u).toReal *
        (parabolicHolderNorm s β A v).toReal) := by
  let U := (parabolicHolderNorm s β A u).toReal
  let V := (parabolicHolderNorm s β A v).toReal
  have hU : 0 ≤ U := ENNReal.toReal_nonneg
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  apply parabolicHolderNorm_le_of_pointwise_bounds
  · intro z hz
    rw [abs_mul]
    exact mul_le_mul
      ((parabolicHolder_pointwise_of_finite s β A u hu).1 z hz)
      ((parabolicHolder_pointwise_of_finite s β A v hv).1 z hz)
      (abs_nonneg _) hU
  · intro z hz w hw
    let δ := |z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β
    have hδ : 0 ≤ δ := add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
    have hdu := parabolicHolder_difference_of_finite s β hs hβ A u hu hz hw
    have hdv := parabolicHolder_difference_of_finite s β hs hβ A v hv hz hw
    have hsu := (parabolicHolder_pointwise_of_finite s β A u hu).1 z hz
    have hsv := (parabolicHolder_pointwise_of_finite s β A v hv).1 w hw
    have hfirst : |u z| * |v z - v w| ≤ U * (V * δ) := by
      exact mul_le_mul hsu hdv (abs_nonneg _) hU
    have hsecond : |v w| * |u z - u w| ≤ V * (U * δ) := by
      exact mul_le_mul hsv hdu (abs_nonneg _) hV
    have heq : u z * v z - u w * v w =
        u z * (v z - v w) + v w * (u z - u w) := by ring
    rw [heq]
    calc
      _ ≤ |u z * (v z - v w)| + |v w * (u z - u w)| := abs_add_le _ _
      _ = |u z| * |v z - v w| + |v w| * |u z - u w| := by rw [abs_mul, abs_mul]
      _ ≤ U * (V * δ) + V * (U * δ) := add_le_add hfirst hsecond
      _ = 2 * U * V * δ := by ring


/-- A strictly positive absolute denominator yields a finite reciprocal Hölder norm. -/
theorem parabolicHolderNorm_inv (s β : ℝ) (hs : 0 < s) (hβ : 0 < β)
    (A : Set (SpaceTime d)) (u : SpaceTime d → ℝ)
    (hu : parabolicHolderNorm s β A u ≠ ∞)
    (m : ℝ) (hm : 0 < m) (hlower : ∀ z ∈ A, m ≤ |u z|) :
    parabolicHolderNorm s β A (fun z => (u z)⁻¹) ≤
      ENNReal.ofReal (1 / m) +
      ENNReal.ofReal ((parabolicHolderNorm s β A u).toReal / (m * m)) := by
  let N := (parabolicHolderNorm s β A u).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  apply parabolicHolderNorm_le_of_pointwise_bounds
  · intro z hz
    have hp := lt_of_lt_of_le hm (hlower z hz)
    rw [abs_inv]
    have haux : 1 / |u z| ≤ 1 / m :=
      (div_le_div_iff₀ hp hm).2 (by simpa using hlower z hz)
    simpa only [one_div] using haux
  · intro z hz w hw
    let δ := |z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β
    have hδ : 0 ≤ δ := add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
    have hpz := lt_of_lt_of_le hm (hlower z hz)
    have hpw := lt_of_lt_of_le hm (hlower w hw)
    have hz0 : u z ≠ 0 := by intro h; simp [h] at hpz
    have hw0 : u w ≠ 0 := by intro h; simp [h] at hpw
    have hD : 0 < |u z| * |u w| := mul_pos hpz hpw
    have hm2 : 0 < m * m := mul_pos hm hm
    have hden : m * m ≤ |u z| * |u w| :=
      mul_le_mul (hlower z hz) (hlower w hw) hm.le (abs_nonneg _)
    have hnum := parabolicHolder_difference_of_finite s β hs hβ A u hu hz hw
    have heq : (u z)⁻¹ - (u w)⁻¹ = (u w - u z) / (u z * u w) := by
      field_simp
    rw [heq, abs_div, abs_mul, abs_sub_comm]
    have hfrac : |u z - u w| / (|u z| * |u w|) ≤ (N * δ) / (m * m) := by
      apply (div_le_div_iff₀ hD hm2).2
      calc
        |u z - u w| * (m * m) ≤ (N * δ) * (m * m) :=
          mul_le_mul_of_nonneg_right hnum hm2.le
        _ ≤ (N * δ) * (|u z| * |u w|) :=
          mul_le_mul_of_nonneg_left hden (mul_nonneg hN hδ)
    convert hfrac using 1
    ring


/-- A quotient bound uses two finite Hölder norms and a proved positive
absolute lower bound for the denominator. -/
theorem parabolicHolderNorm_div (s β : ℝ) (hs : 0 < s) (hβ : 0 < β)
    (A : Set (SpaceTime d)) (u v : SpaceTime d → ℝ)
    (hu : parabolicHolderNorm s β A u ≠ ∞)
    (hv : parabolicHolderNorm s β A v ≠ ∞)
    (m : ℝ) (hm : 0 < m) (hlower : ∀ z ∈ A, m ≤ |v z|) :
    parabolicHolderNorm s β A (fun z => u z / v z) ≤
      ENNReal.ofReal ((parabolicHolderNorm s β A u).toReal *
        (ENNReal.ofReal (1 / m) +
          ENNReal.ofReal ((parabolicHolderNorm s β A v).toReal / (m * m))).toReal) +
      ENNReal.ofReal (2 * (parabolicHolderNorm s β A u).toReal *
        (ENNReal.ofReal (1 / m) +
          ENNReal.ofReal ((parabolicHolderNorm s β A v).toReal / (m * m))).toReal) := by
  let I := parabolicHolderNorm s β A (fun z => (v z)⁻¹)
  let R := ENNReal.ofReal (1 / m) +
    ENNReal.ofReal ((parabolicHolderNorm s β A v).toReal / (m * m))
  have hIR : I ≤ R := parabolicHolderNorm_inv s β hs hβ A v hv m hm hlower
  have hRfin : R ≠ ∞ := by dsimp [R]; finiteness
  have hIfin : I ≠ ∞ := (lt_of_le_of_lt hIR (lt_top_iff_ne_top.mpr hRfin)).ne
  have hIRreal : I.toReal ≤ R.toReal :=
    (ENNReal.toReal_le_toReal hIfin hRfin).mpr hIR
  have hU : 0 ≤ (parabolicHolderNorm s β A u).toReal := ENNReal.toReal_nonneg
  have hbound := parabolicHolderNorm_mul s β hs hβ A u
    (fun z => (v z)⁻¹) hu hIfin
  change parabolicHolderNorm s β A (fun z => u z * (v z)⁻¹) ≤ _ at hbound
  have hfun : (fun z => u z / v z) = (fun z => u z * (v z)⁻¹) := by
    funext z
    exact div_eq_mul_inv _ _
  rw [hfun]
  exact hbound.trans (add_le_add
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hIRreal hU))
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hIRreal (by positivity))))


/-- A joint parabolic difference estimate is uniformly continuous in the ordinary
space-time topology. -/
theorem uniformContinuousOn_of_parabolicHolder_bound (s β : ℝ) (hs : 0 < s)
    (hβ : 0 < β) (A : Set (SpaceTime d)) (u : SpaceTime d → ℝ)
    (H : ℝ) (hH : 0 ≤ H)
    (hbound : ∀ z ∈ A, ∀ w ∈ A,
      |u z - u w| ≤ H *
        (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β)) :
    UniformContinuousOn u A := by
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  let gap (p : SpaceTime d) := |p.1| ^ (β / (2 * s)) + ‖p.2‖ ^ β
  have ht : 0 < β / (2 * s) := div_pos hβ (by positivity)
  have hgap : ContinuousAt gap 0 := by
    have htime : Continuous (fun p : SpaceTime d => |p.1| ^ (β / (2 * s))) :=
      (continuous_fst.abs).rpow_const (fun _ => Or.inr ht.le)
    have hspace : Continuous (fun p : SpaceTime d => ‖p.2‖ ^ β) :=
      (continuous_snd.norm).rpow_const (fun _ => Or.inr hβ.le)
    exact (htime.add hspace).continuousAt
  have hzero : gap 0 = 0 := by
    simp [gap, Real.zero_rpow ht.ne', Real.zero_rpow hβ.ne']
  have hη : 0 < ε / (H + 1) := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hsmall⟩ := (Metric.continuousAt_iff.mp hgap) _ hη
  refine ⟨δ, hδ, ?_⟩
  intro z hz w hw hdist
  have hdist' : dist (z - w) (0 : SpaceTime d) < δ := by
    simpa [dist_eq_norm] using hdist
  have hgaplt : gap (z - w) < ε / (H + 1) := by
    have h := hsmall hdist'
    rw [hzero, Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  have hdiff := hbound z hz w hw
  rw [Real.dist_eq]
  have hH1 : 0 < H + 1 := by linarith
  have hmul := mul_lt_mul_of_pos_left hgaplt hH1
  have heq : (H + 1) * (ε / (H + 1)) = ε := by field_simp
  rw [heq] at hmul
  have hgap_eq : gap (z - w) =
      |z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β := rfl
  rw [hgap_eq] at hmul
  nlinarith


/-- The finite norm supplies a continuous representative on the topological closure.
The extension is a total function; values outside the closure are immaterial. -/
theorem parabolicHolder_extend_closure_pointwise (s β : ℝ) (hs : 0 < s) (hβ : 0 < β)
    (A : Set (SpaceTime d)) (u : SpaceTime d → ℝ)
    (hfin : parabolicHolderNorm s β A u ≠ ∞) :
    ∃ v : SpaceTime d → ℝ,
      ContinuousOn v (closure A) ∧ Set.EqOn v u A ∧
      (∀ z ∈ closure A, |v z| ≤ (parabolicSupNorm A u).toReal) ∧
      (∀ z ∈ closure A, ∀ w ∈ closure A,
        |v z - v w| ≤ (parabolicHolderSeminorm s β A u).toReal *
          (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β)) ∧
      (∀ w : SpaceTime d → ℝ, ContinuousOn w (closure A) →
        Set.EqOn w u A → Set.EqOn w v (closure A)) := by
  classical
  by_cases hA : A = ∅
  · subst A
    exact ⟨fun _ => 0, by simp⟩
  let e : A → closure A := inclusion subset_closure
  have hi : IsUniformInducing e := by
    apply (isUniformInducing_val (closure A)).of_comp_iff.mp
    simpa only [e, Function.comp_def] using (isUniformInducing_val A)
  have hdense : DenseRange e := (denseRange_inclusion_iff subset_closure).2 subset_rfl
  have hUC : UniformContinuous (fun z : A => u z) :=
    uniformContinuousOn_iff_restrict.mp
      (uniformContinuousOn_of_parabolicHolder_bound s β hs hβ A u
        _ ENNReal.toReal_nonneg
        (fun z hz w hw => parabolicHolder_difference_of_finite_semi s β hs hβ A u
          hfin hz hw))
  let fext : closure A → ℝ := (hi.isDenseInducing hdense).extend (fun z : A => u z)
  have hfext : Continuous fext :=
    (uniformContinuous_uniformly_extend hi hdense hUC).continuous
  have hfeq (z : A) : fext (e z) = u z := by
    exact (hi.isDenseInducing hdense).extend_eq hUC.continuous z
  let v : SpaceTime d → ℝ := fun z => if hz : z ∈ closure A then fext ⟨z, hz⟩ else 0
  have hv (z : closure A) : v z = fext z := by simp [v]
  have hvcont : ContinuousOn v (closure A) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hfext using 1
    funext z
    exact hv z
  have hveq : Set.EqOn v u A := by
    intro z hz
    rw [hv ⟨z, subset_closure hz⟩]
    exact hfeq ⟨z, hz⟩
  refine ⟨v, hvcont, hveq, ?_, ?_, ?_⟩
  · intro z hz
    rw [hv ⟨z, hz⟩]
    refine hdense.induction_on (p := fun x => |fext x| ≤
      (parabolicSupNorm A u).toReal) ⟨z, hz⟩ ?_ ?_
    · exact isClosed_le hfext.abs continuous_const
    · intro a
      rw [hfeq a]
      exact (parabolicHolder_component_bounds s β A u hfin).1 a a.property
  · intro z hz w hw
    rw [hv ⟨z, hz⟩, hv ⟨w, hw⟩]
    let N := (parabolicHolderSeminorm s β A u).toReal
    have ht : 0 ≤ β / (2 * s) := (div_pos hβ (by positivity)).le
    have hclosed : IsClosed {p : closure A × closure A |
        |fext p.1 - fext p.2| ≤ N *
          (|p.1.val.1 - p.2.val.1| ^ (β / (2 * s)) +
            ‖p.1.val.2 - p.2.val.2‖ ^ β)} := by
      apply isClosed_le
      · fun_prop
      · fun_prop (disch := positivity)
    refine hdense.induction_on₂ (p := fun x y =>
      |fext x - fext y| ≤ N *
        (|x.val.1 - y.val.1| ^ (β / (2 * s)) +
          ‖x.val.2 - y.val.2‖ ^ β)) hclosed ?_ ⟨z, hz⟩ ⟨w, hw⟩
    intro a b
    rw [hfeq a, hfeq b]
    exact parabolicHolder_difference_of_finite_semi s β hs hβ A u hfin
      a.property b.property
  · intro w hwcont hweq z hz
    have hwcontinuous : Continuous (fun x : closure A => w x) :=
      continuousOn_iff_continuous_domRestrict.mp hwcont
    have hcomp : (fun x : closure A => w x) ∘ e = fext ∘ e := by
      funext a
      exact (hweq a.property).trans (hfeq a).symm
    have heq := hdense.equalizer hwcontinuous hfext hcomp
    rw [hv ⟨z, hz⟩]
    exact congrFun heq ⟨z, hz⟩


/-- Sharp bounds on closure points preserve each ENNReal norm component. -/
theorem parabolicHolder_closure_components_le (s β : ℝ)
    (A : Set (SpaceTime d)) (u v : SpaceTime d → ℝ)
    (hfin : parabolicHolderNorm s β A u ≠ ∞)
    (hsup : ∀ z ∈ closure A, |v z| ≤ (parabolicSupNorm A u).toReal)
    (hdiff : ∀ z ∈ closure A, ∀ w ∈ closure A,
      |v z - v w| ≤ (parabolicHolderSeminorm s β A u).toReal *
        (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β)) :
    parabolicSupNorm (closure A) v ≤ parabolicSupNorm A u ∧
    parabolicHolderSeminorm s β (closure A) v ≤ parabolicHolderSeminorm s β A u := by
  have hSfin : parabolicSupNorm A u ≠ ∞ :=
    (lt_of_le_of_lt (holder_sup_le_norm s β A u)
      (lt_top_iff_ne_top.mpr hfin)).ne
  have hHfin : parabolicHolderSeminorm s β A u ≠ ∞ :=
    (lt_of_le_of_lt (holder_semi_le_norm s β A u)
      (lt_top_iff_ne_top.mpr hfin)).ne
  constructor
  · unfold parabolicSupNorm
    apply iSup_le
    intro z
    have h := ENNReal.ofReal_le_ofReal (hsup z z.property)
    change ENNReal.ofReal |v z| ≤ parabolicSupNorm A u
    simpa only [ENNReal.ofReal_toReal hSfin] using h
  · unfold parabolicHolderSeminorm
    apply iSup_le
    intro z
    apply iSup_le
    intro w
    let δ := |z.val.1 - w.val.1| ^ (β / (2 * s)) +
      ‖z.val.2 - w.val.2‖ ^ β
    have h := hdiff z z.property w w.property
    by_cases hδ : δ = 0
    · have hzero : |v z - v w| = 0 := by
        have : |v z - v w| ≤ 0 := by simpa [δ, hδ] using h
        exact le_antisymm this (abs_nonneg _)
      simp [δ, hδ, hzero]
    · have hδpos : 0 < δ := by
        have hδnonneg : 0 ≤ δ := by
          dsimp [δ]
          exact add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg (norm_nonneg _) _)
        exact lt_of_le_of_ne hδnonneg (Ne.symm hδ)
      have hq : |v z - v w| / δ ≤ (parabolicHolderSeminorm s β A u).toReal :=
        (div_le_iff₀ hδpos).2 h
      have he := ENNReal.ofReal_le_ofReal hq
      change ENNReal.ofReal (|v z - v w| / δ) ≤
        parabolicHolderSeminorm s β A u
      simpa only [ENNReal.ofReal_toReal hHfin] using he

/-- Passing the sharp pointwise bounds to the closure preserves the full norm. -/
theorem parabolicHolder_closure_norm_le (s β : ℝ)
    (A : Set (SpaceTime d)) (u v : SpaceTime d → ℝ)
    (hfin : parabolicHolderNorm s β A u ≠ ∞)
    (hsup : ∀ z ∈ closure A, |v z| ≤ (parabolicSupNorm A u).toReal)
    (hdiff : ∀ z ∈ closure A, ∀ w ∈ closure A,
      |v z - v w| ≤ (parabolicHolderSeminorm s β A u).toReal *
        (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β)) :
    parabolicHolderNorm s β (closure A) v ≤ parabolicHolderNorm s β A u := by
  have hSfin : parabolicSupNorm A u ≠ ∞ :=
    (lt_of_le_of_lt (holder_sup_le_norm s β A u)
      (lt_top_iff_ne_top.mpr hfin)).ne
  have hHfin : parabolicHolderSeminorm s β A u ≠ ∞ :=
    (lt_of_le_of_lt (holder_semi_le_norm s β A u)
      (lt_top_iff_ne_top.mpr hfin)).ne
  have h := parabolicHolderNorm_le_of_pointwise_bounds s β (closure A) v
    (parabolicSupNorm A u).toReal (parabolicHolderSeminorm s β A u).toReal
    hsup hdiff
  simpa only [ENNReal.ofReal_toReal hSfin, ENNReal.ofReal_toReal hHfin,
    ← parabolicHolderNorm_eq_sup_add_seminorm] using h


/-- A finite public parabolic Hölder norm extends uniquely to the closure.
The total output preserves both public norm components exactly as bounds, even
when the original set is empty. -/
theorem parabolicHolder_extend_closure (s β : ℝ) (hs : 0 < s) (hβ : 0 < β)
    (A : Set (SpaceTime d)) (u : SpaceTime d → ℝ)
    (hfin : parabolicHolderNorm s β A u ≠ ∞) :
    ∃ v : SpaceTime d → ℝ,
      ContinuousOn v (closure A) ∧ Set.EqOn v u A ∧
      parabolicSupNorm (closure A) v ≤ parabolicSupNorm A u ∧
      parabolicHolderSeminorm s β (closure A) v ≤ parabolicHolderSeminorm s β A u ∧
      parabolicHolderNorm s β (closure A) v ≤ parabolicHolderNorm s β A u ∧
      (∀ w : SpaceTime d → ℝ, ContinuousOn w (closure A) →
        Set.EqOn w u A → Set.EqOn w v (closure A)) := by
  obtain ⟨v, hvcont, hveq, hsup, hdiff, hunique⟩ :=
    parabolicHolder_extend_closure_pointwise s β hs hβ A u hfin
  have hcomponents := parabolicHolder_closure_components_le s β A u v hfin hsup hdiff
  have hnorm := parabolicHolder_closure_norm_le s β A u v hfin hsup hdiff
  exact ⟨v, hvcont, hveq, hcomponents.1, hcomponents.2, hnorm, hunique⟩


end MathLeanDirichletHeatKernelBounds.Internal
