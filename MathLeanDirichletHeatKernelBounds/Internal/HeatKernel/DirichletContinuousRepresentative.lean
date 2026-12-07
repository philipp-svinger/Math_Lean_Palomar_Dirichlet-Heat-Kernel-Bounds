/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpLocalAmbientPhysicalRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.Tactic.Linarith

/-! Continuous representatives of actual homogeneous Dirichlet weak solutions. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open scoped ENNReal

/-- An interior point lies in a small fitted backward half cylinder. -/
theorem dirichlet_small_backward_chart_exists
    {d : ℕ} {a b s : ℝ} (hs : 0 < s)
    {Ω Ω' : Set (Space d)} (hΩ' : IsOpen Ω') (hΩΩ' : Ω ⊆ Ω')
    (t : ℝ) (x : Space d) (ht : t ∈ Ioo a b) (hx : x ∈ Ω) :
    ∃ t₀ R,
      x ∈ Ω ∧ 0 < R ∧ R ≤ 1 ∧
      backwardInterval s t₀ R ⊆ Ioo a b ∧
      ball x R ⊆ Ω' ∧
      (t, x) ∈ centeredCylinder s univ t₀ x (R * (1 / 2 : ℝ)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ' x (hΩΩ' hx)
  have hs₂ : 0 < 2 * s := by positivity
  have hpowCont : Continuous (fun r : ℝ => r ^ (2 * s)) :=
    Real.continuous_rpow_const hs₂.le
  have hhalfCont : Continuous (fun r : ℝ =>
      (r * (1 / 2 : ℝ)) ^ (2 * s)) :=
    (Real.continuous_rpow_const hs₂.le).comp
      (continuous_id.mul continuous_const)
  have hpowZero : (0 : ℝ) ^ (2 * s) < t - a := by
    rw [Real.zero_rpow hs₂.ne']
    exact sub_pos.mpr ht.1
  have hhalfZero : (0 * (1 / 2 : ℝ)) ^ (2 * s) < 2 * (b - t) := by
    rw [zero_mul, Real.zero_rpow hs₂.ne']
    exact mul_pos (by norm_num) (sub_pos.mpr ht.2)
  have hpowOpen : IsOpen {r : ℝ | r ^ (2 * s) < t - a} :=
    isOpen_Iio.preimage hpowCont
  have hhalfOpen : IsOpen {r : ℝ | (r * (1 / 2 : ℝ)) ^ (2 * s) < 2 * (b - t)} :=
    isOpen_Iio.preimage hhalfCont
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hpowOpen 0 hpowZero
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hhalfOpen 0 hhalfZero
  let ρ := min ε (min δ₁ (min δ₂ 1))
  let R := ρ / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hρleε : ρ ≤ ε := by dsimp [ρ]; exact min_le_left _ _
  have hρleδ₁ : ρ ≤ δ₁ := by
    dsimp [ρ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hρleδ₂ : ρ ≤ δ₂ := by
    dsimp [ρ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρle1 : ρ ≤ 1 := by
    dsimp [ρ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hRε : R ≤ ε := by dsimp [R]; linarith only [hρ, hρleε]
  have hRδ₁ : R < δ₁ := by dsimp [R]; linarith only [hρ, hρleδ₁]
  have hRδ₂ : R < δ₂ := by
    have hRρ : R < ρ := by dsimp [R]; linarith only [hρ]
    nlinarith only [hR, hRρ, hρleδ₂]
  have hR1 : R ≤ 1 := by
    have hRρ : R < ρ := by dsimp [R]; linarith only [hρ]
    linarith only [hRρ, hρle1]
  have hRball₁ : R ∈ Metric.ball (0 : ℝ) δ₁ := by
    change dist R 0 < δ₁
    rw [dist_eq_norm]
    simpa only [sub_zero, Real.norm_eq_abs, abs_of_pos hR] using hRδ₁
  have hRhalfpos : 0 < R * (1 / 2 : ℝ) := mul_pos hR (by norm_num)
  have hRball₂ : R ∈ Metric.ball (0 : ℝ) δ₂ := by
    change dist R 0 < δ₂
    rw [dist_eq_norm]
    simpa only [sub_zero, Real.norm_eq_abs, abs_of_pos hR] using hRδ₂
  have hRpow : R ^ (2 * s) < t - a := hball₁ hRball₁
  have hRhalfPow : (R * (1 / 2 : ℝ)) ^ (2 * s) < 2 * (b - t) :=
    hball₂ hRball₂
  let t₀ := t + (R * (1 / 2 : ℝ)) ^ (2 * s) / 2
  have hleft : a < t₀ - R ^ (2 * s) := by
    dsimp [t₀]
    have hnonneg : 0 ≤ (R * (1 / 2 : ℝ)) ^ (2 * s) := by positivity
    linarith
  have hright : t₀ < b := by
    dsimp [t₀]
    linarith
  have htime : backwardInterval s t₀ R ⊆ Ioo a b := by
    intro τ hτ
    change τ ∈ Ioo (t₀ - R ^ (2 * s)) t₀ at hτ
    exact ⟨lt_trans hleft hτ.1, lt_trans hτ.2 hright⟩
  have hspace : ball x R ⊆ Ω' := (ball_subset_ball hRε).trans hball
  have htop : t < t₀ := by
    dsimp only [t₀]
    exact lt_add_of_pos_right _ (half_pos (Real.rpow_pos_of_pos hRhalfpos _))
  have hbottom : t₀ - (R * (1 / 2 : ℝ)) ^ (2 * s) < t := by
    dsimp [t₀]
    have hpos : 0 < (R * (1 / 2 : ℝ)) ^ (2 * s) := by positivity
    linarith
  have hpoint : (t, x) ∈ centeredCylinder s univ t₀ x (R * (1 / 2 : ℝ)) := by
    rw [centeredCylinder]
    refine ⟨⟨hbottom, htop⟩, ⟨mem_univ x, ?_⟩⟩
    rw [Metric.mem_ball, dist_self]
    exact hRhalfpos
  exact ⟨t₀, R, hx, hR, hR1, htime, hspace, hpoint⟩

/-- A homogeneous weak solution on an open Dirichlet cylinder has one
continuous representative at every interior point. The finite-tail premise is
on each actual fitted outer cap and supplies the half-radius norm used by the
physical local representative theorem. -/
theorem homogeneous_dirichlet_continuous_representative_exists
    {d : ℕ} {a b s α σ lower upper : ℝ}
    (_hab : a < b)
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (hΩ' : IsOpen Ω') (hΩΩ' : Ω ⊆ Ω')
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hKH : IsHolderKernelOn s σ upper (Ioo a b ×ˢ Ω') K)
    (u : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K (Ioo a b) Ω u 0)
    (hzero : ∀ t ∈ Ioo a b, ∀ x ∉ Ω, u (t, x) = 0)
    (htail : ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ),
      x₀ ∈ Ω → 0 < R → R ≤ 1 →
      backwardInterval s t₀ R ⊆ Ioo a b →
      ball x₀ R ⊆ Ω' →
      tailTimeNorm ⊤ (backwardInterval s t₀ R) s (R * (1 / 2 : ℝ)) x₀ u < ∞) :
    ∃ U : SpaceTime d → ℝ,
      IsContinuousRepresentativeOn (Ioo a b ×ˢ Ω) u U ∧
      ∀ z, z ∉ Ioo a b ×ˢ Ω → U z = 0 := by
  classical
  let I := Ioo a b
  let A := I ×ˢ Ω
  let Fits (c : ℝ × Space d × ℝ) : Prop :=
    c.2.1 ∈ Ω ∧ 0 < c.2.2 ∧ c.2.2 ≤ 1 ∧
      backwardInterval s c.1 c.2.2 ⊆ I ∧ ball c.2.1 c.2.2 ⊆ Ω'
  let Chart := {c : ℝ × Space d × ℝ // Fits c}
  let patch (i : Chart) : Set (SpaceTime d) :=
    centeredCylinder s univ i.val.1 i.val.2.1 (i.val.2.2 * (1 / 2 : ℝ)) ∩ A
  have hA : IsOpen A := isOpen_Ioo.prod hΩ.1
  have hpatchOpen (i : Chart) : IsOpen (patch i) := by
    dsimp [patch, centeredCylinder, backwardInterval]
    exact (isOpen_Ioo.prod (isOpen_univ.inter isOpen_ball)).inter hA
  have hpatchA (i : Chart) : patch i ⊆ A := inter_subset_right
  have hcover : A ⊆ ⋃ i : Chart, patch i := by
    rintro ⟨t, x⟩ hz
    obtain ⟨t₀, R, hxΩ, hR, hR1, htime, hspace, hzcap⟩ :=
      dirichlet_small_backward_chart_exists hs hΩ' hΩΩ' t x hz.1 hz.2
    let i : Chart := ⟨(t₀, x, R), ⟨hxΩ, hR, hR1, htime, hspace⟩⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change (t, x) ∈
      centeredCylinder s univ t₀ x (R * (1 / 2 : ℝ)) ∩ A
    exact ⟨hzcap, hz⟩
  have hlocal (i : Chart) :
      ∃ v : SpaceTime d → ℝ,
        IsContinuousRepresentativeOn
          (centeredCylinder s univ i.val.1 i.val.2.1 (i.val.2.2 * (1 / 2 : ℝ))) u v := by
    rcases i.property with ⟨hxΩ, hR, hR1, htime, hspace⟩
    let t₀ := i.val.1
    let x₀ := i.val.2.1
    let R := i.val.2.2
    let J := backwardInterval s t₀ R
    let D := Ω ∩ ball x₀ R
    have hJ : IsOpen J := by dsimp [J, backwardInterval]; exact isOpen_Ioo
    have hD : IsOpen D := hΩ.1.inter isOpen_ball
    have hWeak : IsWeakSolution s K J D u 0 := by
      exact IsWeakSolution.restrict s K (Ioo a b) J Ω D u 0 hsol hJ
        (by simpa [I, J] using htime) hD inter_subset_left
    have hKHlocal : IsHolderKernelOn s σ upper
        (centeredCylinder s univ t₀ x₀ R) K := by
      intro t x y hx hy hxy τ hτ hshift
      change t ∈ J ∧ x ∈ univ ∩ ball x₀ R at hx
      change t ∈ J ∧ y ∈ univ ∩ ball x₀ R at hy
      exact hKH t x y ⟨htime hx.1, hspace hx.2.2⟩
        ⟨htime hy.1, hspace hy.2.2⟩ hxy τ hτ hshift
    have hzeroLocal : u =ᵐ[volume.restrict (J ×ˢ (ball x₀ R \ Ω))]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [ae_restrict_mem (hJ.measurableSet.prod
        (measurableSet_ball.diff hΩ.1.measurableSet))] with z hz
      exact hzero z.1 (htime hz.1) z.2 hz.2.2
    have hF : mixedLpNorm ⊤ ⊤ J D (fun _ => (0 : ℝ)) < ∞ := by
      simp [mixedLpNorm]
    have hGap : (d : ℝ) * invExponent ⊤ + 2 * s * invExponent ⊤ < s := by
      simpa [invExponent] using hs
    exact Elliptic.sharp_local_kernel_ambient_physical_half_rep_exists
      hs hs₁ hds hα hαs hσ hσs hlower hupper
      (p := ⊤) (q := ⊤) (r := ⊤) (by norm_num) (by norm_num) (by norm_num) hGap
      Ω hΩ K hK t₀ x₀ hR hR1 hKHlocal u (fun _ => 0) hWeak hzeroLocal hF
      (htail t₀ x₀ R hxΩ hR hR1 htime hspace)
  let v (i : Chart) : SpaceTime d → ℝ := Classical.choose (hlocal i)
  have hvWhole (i : Chart) :
      IsContinuousRepresentativeOn
        (centeredCylinder s univ i.val.1 i.val.2.1 (i.val.2.2 * (1 / 2 : ℝ))) u (v i) :=
    Classical.choose_spec (hlocal i)
  have hv (i : Chart) : IsContinuousRepresentativeOn (patch i) u (v i) := by
    exact continuousRepresentative_restrict inter_subset_left (hvWhole i)
  obtain ⟨w, hw, _⟩ :=
    continuousRepresentative_glue_openCover patch hpatchOpen hpatchA hcover u v hv
  let U : SpaceTime d → ℝ := fun z => if z ∈ A then w z else 0
  have hwU : w =ᵐ[volume.restrict A] U := by
    exact (show Set.EqOn w U A from fun z hz => by simp [U, hz]).aeEq_restrict
      hA.measurableSet
  refine ⟨U, ?_, ?_⟩
  · exact ⟨hw.1.congr (fun z hz => by simp [U, hz]), hw.2.trans hwU⟩
  · intro z hz
    change z ∉ A at hz
    exact ite_eq_right hz

end MathLeanDirichletHeatKernelBounds.Internal

end
