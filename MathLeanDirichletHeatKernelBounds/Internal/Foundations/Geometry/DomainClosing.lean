/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.RoundedHalfBall
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainChartBounds
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.CompactBoundaryAtlas
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainDensity
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Local geometric facts used when closing a graph domain by an artificial cap. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric
open scoped NNReal RealInnerProductSpace

variable {d : ℕ}

/-- The artificial boundary of a closing cap cannot enter a ball where the
closed domain agrees exactly with the original one. -/
theorem frontier_inter_ball_eq_of_local_agreement
    (Ω D : Set (Space d)) (z : Space d) (R : ℝ)
    (hag : Ω ∩ ball z R = D ∩ ball z R) :
    frontier Ω ∩ ball z R = frontier D ∩ ball z R := by
  calc
    frontier Ω ∩ ball z R = frontier (Ω ∩ ball z R) ∩ ball z R :=
      (frontier_inter_open_inter isOpen_ball).symm
    _ = frontier (D ∩ ball z R) ∩ ball z R := by rw [hag]
    _ = frontier D ∩ ball z R := frontier_inter_open_inter isOpen_ball

/-- If two domains agree on a ball and their common boundary passes through its
center, their distances to the complements agree on the half-sized ball. The
closed-ball localization ensures the artificial cap cannot affect this distance. -/
theorem boundaryDistance_eq_of_ball_agreement
    (Ω D : Set (Space d)) (z x : Space d) (R : ℝ)
    (hzΩ : z ∉ Ω) (hzD : z ∉ D)
    (hag : Ω ∩ ball z R = D ∩ ball z R)
    (hx : dist x z < R / 2) :
    boundaryDistance Ω x = boundaryDistance D x := by
  have hball : closedBall x (dist z x) ⊆ ball z R := by
    intro q hq
    rw [mem_closedBall] at hq
    rw [mem_ball]
    calc
      dist q z ≤ dist q x + dist x z := dist_triangle _ _ _
      _ ≤ dist z x + dist x z := by gcongr
      _ < R := by rw [dist_comm z x]; linarith
  have hsets : Ωᶜ ∩ closedBall x (dist z x) =
      Dᶜ ∩ closedBall x (dist z x) := by
    ext q
    constructor
    · rintro ⟨hqΩ, hqball⟩
      refine ⟨?_, hqball⟩
      intro hqD
      have hmem := (Set.ext_iff.mp hag q).mpr ⟨hqD, hball hqball⟩
      exact hqΩ hmem.1
    · rintro ⟨hqD, hqball⟩
      refine ⟨?_, hqball⟩
      intro hqΩ
      have hmem := (Set.ext_iff.mp hag q).mp ⟨hqΩ, hball hqball⟩
      exact hqD hmem.1
  unfold boundaryDistance
  calc
    infDist x Ωᶜ = infDist x (Ωᶜ ∩ closedBall x (dist z x)) :=
      (infDist_inter_closedBall_of_mem hzΩ).symm
    _ = infDist x (Dᶜ ∩ closedBall x (dist z x)) := by rw [hsets]
    _ = infDist x Dᶜ := infDist_inter_closedBall_of_mem hzD

/-- The local distance statement in the hypotheses of the public C¹,α
domain, once the comparison domain has been closed near the target point. -/
theorem IsC1AlphaDomain.boundaryDistance_eq_of_local_agreement
    {α : ℝ} {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω)
    (D : Set (Space d)) (z x : Space d) (R : ℝ)
    (hz : z ∈ frontier Ω)
    (hag : Ω ∩ ball z R = D ∩ ball z R)
    (hR : 0 < R) (hx : dist x z < R / 2) :
    boundaryDistance Ω x = boundaryDistance D x := by
  have hzΩ : z ∉ Ω := by
    rw [hΩ.1.frontier_eq] at hz
    exact hz.2
  have hzD : z ∉ D := by
    intro hmem
    have h := (Set.ext_iff.mp hag z).mpr ⟨hmem, mem_ball_self hR⟩
    exact hzΩ h.1
  exact boundaryDistance_eq_of_ball_agreement Ω D z x R hzΩ hzD hag hx

/-- The chart cutoff is harmless: the pulled-back rounded cap will have its
closure strictly inside this ball. No extension of the local graph is needed. -/
def localClosingCap (F : Space (d + 1) → Space (d + 1)) : Set (Space (d + 1)) :=
  ball 0 2 ∩ F ⁻¹' roundedHalfBall d

/-- The explicit cap buffer is independent of the graph and its modulus. -/
theorem localClosingCap_outer_bound
    (F : Space (d + 1) → Space (d + 1))
    (hsmall : ∀ x ∈ ball (0 : Space (d + 1)) 2, ‖F x - x‖ ≤ 1 / 16) :
    closure (localClosingCap F) ⊆ closedBall 0 (31 / 16) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have hcap := roundedHalfBall_subset_ball d hx.2
  have hnorm : ‖F x‖ < (15 / 8 : ℝ) := by simpa using hcap
  have hdist := hsmall x hx.1
  have htri : ‖x‖ ≤ ‖F x‖ + ‖F x - x‖ := by
    simpa [norm_sub_rev] using norm_le_insert' x (F x)
  simp only [mem_closedBall, dist_zero_right]
  linarith

/-- Small displacement of the flattening map leaves a positive margin between
the entire pulled-back cap and the edge of the chart. -/
theorem localClosingCap_geometry
    (F : Space (d + 1) → Space (d + 1)) (Ω : Set (Space (d + 1)))
    (hF : ContinuousOn F (ball 0 2))
    (hsmall : ∀ x ∈ ball (0 : Space (d + 1)) 2, ‖F x - x‖ ≤ 1 / 16)
    (hside : ∀ x ∈ ball (0 : Space (d + 1)) 2,
      x ∈ Ω ↔ F x ∈ roundedHalfSpace d) :
    IsOpen (localClosingCap F) ∧ Bornology.IsBounded (localClosingCap F) ∧
      closure (localClosingCap F) ⊆ ball 0 2 ∧
      Ω ∩ ball 0 1 ⊆ localClosingCap F ∧
      localClosingCap F ⊆ Ω ∩ ball 0 2 ∧
      Ω ∩ ball 0 1 = localClosingCap F ∩ ball 0 1 := by
  have hopen : IsOpen (localClosingCap F) :=
    hF.isOpen_inter_preimage isOpen_ball (roundedHalfBall_isOpen d)
  have hbound : localClosingCap F ⊆ closedBall 0 (31 / 16) := by
    intro x hx
    have hcap := roundedHalfBall_subset_ball d hx.2
    have hnorm : ‖F x‖ < (15 / 8 : ℝ) := by simpa using hcap
    have hdist := hsmall x hx.1
    have htri : ‖x‖ ≤ ‖F x‖ + ‖F x - x‖ := by
      simpa [norm_sub_rev] using norm_le_insert' x (F x)
    simp only [mem_closedBall, dist_zero_right]
    linarith
  have hclosure : closure (localClosingCap F) ⊆ ball 0 2 := by
    intro x hx
    have hb := closure_minimal hbound isClosed_closedBall hx
    simp only [mem_closedBall, dist_zero_right] at hb
    simpa only [mem_ball, dist_zero_right] using (show ‖x‖ < 2 by linarith)
  have hinner : Ω ∩ ball 0 1 ⊆ localClosingCap F := by
    rintro x ⟨hxΩ, hx⟩
    have hx2 : x ∈ ball (0 : Space (d + 1)) 2 :=
      ball_subset_ball (by norm_num) hx
    refine ⟨hx2, roundedHalfBall_inner_buffer d ⟨(hside x hx2).mp hxΩ, ?_⟩⟩
    have hxnorm : ‖x‖ < 1 := by simpa using hx
    have hdist := hsmall x hx2
    have htri : ‖F x‖ ≤ ‖x‖ + ‖F x - x‖ := norm_le_insert' (F x) x
    simp only [mem_closedBall, dist_zero_right]
    linarith
  have houter : localClosingCap F ⊆ Ω ∩ ball 0 2 := by
    intro x hx
    exact ⟨(hside x hx.1).mpr (roundedHalfBall_subset_halfSpace d hx.2), hx.1⟩
  refine ⟨hopen, (isBounded_closedBall (x := (0 : Space (d + 1)))
    (r := 31 / 16)).subset hbound, hclosure, hinner, houter, ?_⟩
  ext x
  exact ⟨fun hx => ⟨hinner hx, hx.2⟩, fun hx => ⟨(houter hx.1).1, hx.2⟩⟩

/-- A lifted graph is flattened by changing only the normal coordinate. -/
def closingGraphShear (g : Space (d + 1) → ℝ) (x : Space (d + 1)) :
    Space (d + 1) := x - g x • PiLp.single 2 (0 : Fin (d + 1)) 1

/-- Small graph slope gives a uniform buffer, including the artificial cap. -/
theorem closingGraphShear_cap_outer_bound
    (g : Space (d + 1) → ℝ) (hg0 : g 0 = 0)
    (hg : LipschitzOnWith (1 / 32) g (ball 0 4)) :
    closure (localClosingCap (closingGraphShear g)) ⊆ closedBall 0 (31 / 16) := by
  apply localClosingCap_outer_bound
  intro x hx
  have hx4 : x ∈ ball (0 : Space (d + 1)) 4 :=
    ball_subset_ball (by norm_num) hx
  have h := hg.dist_le_mul x hx4 0 (mem_ball_self (by norm_num))
  have hn : ‖x‖ < 2 := by simpa using hx
  have heq : ‖closingGraphShear g x - x‖ = |g x| := by
    simp [closingGraphShear, sub_sub_cancel_left, norm_smul, PiLp.norm_single]
  rw [heq]
  simp only [hg0, dist_zero_right, Real.norm_eq_abs] at h
  norm_num at h
  linarith

/-- The explicit normalized buffer survives the physical affine coordinates. -/
theorem closing_affine_cap_outer_bound
    (O : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1))
    (R : ℝ) (hR : 0 < R) (z : Space (d + 1))
    (g : Space (d + 1) → ℝ) (hg0 : g 0 = 0)
    (hg : LipschitzOnWith (1 / 32) g (ball 0 4)) :
    closure ((fun y => z + R • O.symm y) ''
      localClosingCap (closingGraphShear g)) ⊆ closedBall z (31 / 16 * R) := by
  let T : Space (d + 1) ≃ₜ Space (d + 1) := O.symm.toHomeomorph.trans
    ((Homeomorph.smulOfNeZero R (ne_of_gt hR)).trans (Homeomorph.addLeft z))
  have hT (y : Space (d + 1)) : T y = z + R • O.symm y := rfl
  intro x hx
  have hx' : x ∈ closure (T '' localClosingCap (closingGraphShear g)) := hx
  rw [← T.image_closure] at hx'
  obtain ⟨y, hy, rfl⟩ := hx'
  have hyb := closingGraphShear_cap_outer_bound g hg0 hg hy
  simp only [mem_closedBall, dist_zero_right] at hyb
  simp only [mem_closedBall, hT, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos hR, O.symm.norm_map]
  nlinarith

/-- A normalized small graph on the four-ball gives a bounded open comparison set with exact local
agreement and matching boundary distances on the half-ball. -/
theorem closingGraphShear_cap_geometry
    (Ω : Set (Space (d + 1))) (g : Space (d + 1) → ℝ)
    (hg0 : g 0 = 0)
    (hg : LipschitzOnWith (1 / 32) g (ball 0 4))
    (hside : ∀ x ∈ ball (0 : Space (d + 1)) 4, x ∈ Ω ↔ g x < x 0) :
    let D := localClosingCap (closingGraphShear g)
    IsOpen D ∧ Bornology.IsBounded D ∧
      closure D ⊆ ball 0 2 ∧ Ω ∩ ball 0 1 ⊆ D ∧ D ⊆ Ω ∩ ball 0 2 ∧
      Ω ∩ ball 0 1 = D ∩ ball 0 1 ∧
      frontier Ω ∩ ball 0 1 = frontier D ∩ ball 0 1 ∧
      ∀ x ∈ ball (0 : Space (d + 1)) (1 / 2),
        boundaryDistance Ω x = boundaryDistance D x := by
  have h24 : ball (0 : Space (d + 1)) 2 ⊆ ball 0 4 := ball_subset_ball (by norm_num)
  have hcont : ContinuousOn (closingGraphShear g) (ball 0 2) :=
    continuousOn_id.sub ((hg.continuousOn.mono h24).smul continuousOn_const)
  have hsmall : ∀ x ∈ ball (0 : Space (d + 1)) 2,
      ‖closingGraphShear g x - x‖ ≤ 1 / 16 := by
    intro x hx
    have h := hg.dist_le_mul x (h24 hx) 0 (mem_ball_self (by norm_num))
    have hn : ‖x‖ < 2 := by simpa using hx
    simp only [hg0, dist_zero_right, Real.norm_eq_abs] at h
    have hnorm : ‖closingGraphShear g x - x‖ = |g x| := by
      simp [closingGraphShear, sub_sub_cancel_left, norm_smul, PiLp.norm_single]
    rw [hnorm]
    norm_num at h
    linarith
  have hsideF : ∀ x ∈ ball (0 : Space (d + 1)) 2,
      x ∈ Ω ↔ closingGraphShear g x ∈ roundedHalfSpace d := by
    intro x hx
    rw [hside x (h24 hx)]
    change g x < x 0 ↔ 0 < (closingGraphShear g x) 0
    simp [closingGraphShear, sub_pos]
  obtain ⟨hopen, hbounded, hclosure, hinner, houter, hag⟩ :=
    localClosingCap_geometry (closingGraphShear g) Ω hcont hsmall hsideF
  refine ⟨hopen, hbounded, hclosure,
    hinner, houter, hag, frontier_inter_ball_eq_of_local_agreement Ω _ 0 1 hag, ?_⟩
  have hzΩ : (0 : Space (d + 1)) ∉ Ω := by
    rw [hside 0 (mem_ball_self (by norm_num)), hg0]
    simp
  have hzD : (0 : Space (d + 1)) ∉ localClosingCap (closingGraphShear g) :=
    fun h => hzΩ (houter h).1
  intro x hx
  exact boundaryDistance_eq_of_ball_agreement Ω _ 0 x 1 hzΩ hzD hag hx

/-- The artificial chart cutoff creates no boundary: every boundary point is
sent to the genuine boundary of the smooth rounded cap. -/
theorem localClosingCap_frontier_image
    (F : Space (d + 1) → Space (d + 1))
    (hF : ContinuousOn F (ball 0 2))
    (hsmall : ∀ x ∈ ball (0 : Space (d + 1)) 2, ‖F x - x‖ ≤ 1 / 16)
    {x : Space (d + 1)} (hx : x ∈ frontier (localClosingCap F)) :
    F x ∈ frontier (roundedHalfBall d) := by
  have hgeom := localClosingCap_geometry F (F ⁻¹' roundedHalfSpace d)
    hF hsmall (fun _ _ => Iff.rfl)
  have hxcl := frontier_subset_closure hx
  have hxball := hgeom.2.2.1 hxcl
  have hcont := (hF x hxball).continuousAt (isOpen_ball.mem_nhds hxball)
  rw [(roundedHalfBall_isOpen d).frontier_eq]
  refine ⟨hcont.continuousWithinAt.mem_closure hxcl (fun _ h => h.2), ?_⟩
  intro hcap
  exact (hgeom.1.frontier_eq ▸ hx).2 ⟨hxball, hcap⟩

/-- Regularity of the defining differential survives the actual cap pullback.
Surjectivity is needed only for the differential of the flattening map. -/
theorem localClosingCap_defining_regular
    (F : Space (d + 1) → Space (d + 1))
    (hF : ContinuousOn F (ball 0 2))
    (hsmall : ∀ x ∈ ball (0 : Space (d + 1)) 2, ‖F x - x‖ ≤ 1 / 16)
    {x : Space (d + 1)} (hx : x ∈ frontier (localClosingCap F))
    (hFd : DifferentiableAt ℝ F x) (hsurj : Function.Surjective (fderiv ℝ F x)) :
    roundedHalfBallDefining d (F x) = 0 ∧
      fderiv ℝ (roundedHalfBallDefining d ∘ F) x ≠ 0 := by
  have hcap := localClosingCap_frontier_image F hF hsmall hx
  refine ⟨roundedHalfBallDefining_eq_zero_of_frontier d hcap, ?_⟩
  have hd := (roundedHalfBallDefining_contDiff d).differentiable (by decide)
  rw [fderiv_comp x hd.differentiableAt hFd]
  intro heq
  apply roundedHalfBallDefining_fderiv_ne_zero d hcap
  ext v
  obtain ⟨w, rfl⟩ := hsurj v
  exact DFunLike.congr_fun heq w

/-- The differential of a small graph shear is onto. This is proved directly
by solving its rank-one linear equation, including in ambient dimension one. -/
theorem closingGraphShear_fderiv_surjective
    (g : Space (d + 1) → ℝ) (hg : LipschitzOnWith (1 / 32) g (ball 0 4))
    {x : Space (d + 1)} (hx : x ∈ ball (0 : Space (d + 1)) 4)
    (hgd : DifferentiableAt ℝ g x) :
    Function.Surjective (fderiv ℝ (closingGraphShear g) x) := by
  let e : Space (d + 1) := PiLp.single 2 (0 : Fin (d + 1)) 1
  let A := fderiv ℝ g x
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hnorm : ‖A‖ ≤ (1 / 32 : ℝ) := by
    exact_mod_cast norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hx) hg
  have hAe : A e < 1 := by
    have h := A.le_opNorm e
    rw [he, mul_one, Real.norm_eq_abs] at h
    linarith [le_abs_self (A e)]
  have hne : 1 - A e ≠ 0 := by linarith
  have hformula : fderiv ℝ (closingGraphShear g) x =
      ContinuousLinearMap.id ℝ _ - A.smulRight e :=
    ((hasFDerivAt_id x).sub (hgd.hasFDerivAt.smul_const e)).fderiv
  rw [hformula]
  intro v
  refine ⟨v + (A v / (1 - A e)) • e, ?_⟩
  have hscalar : A (v + (A v / (1 - A e)) • e) = A v / (1 - A e) := by
    simp only [map_add, map_smul, smul_eq_mul]
    field_simp
    ring
  simp [ContinuousLinearMap.smulRight_apply, hscalar]

/-- The constructed cap has a C¹ regular defining function throughout its
boundary. In particular neither the chart cutoff nor the shear can introduce
a corner or a zero defining differential. -/
theorem closingGraphShear_cap_regular
    (g : Space (d + 1) → ℝ) (hg0 : g 0 = 0)
    (hg : LipschitzOnWith (1 / 32) g (ball 0 4))
    (hgC : ContDiffOn ℝ 1 g (ball 0 4)) :
    ContDiffOn ℝ 1 (roundedHalfBallDefining d ∘ closingGraphShear g) (ball 0 2) ∧
      ∀ x ∈ frontier (localClosingCap (closingGraphShear g)),
        roundedHalfBallDefining d (closingGraphShear g x) = 0 ∧
          fderiv ℝ (roundedHalfBallDefining d ∘ closingGraphShear g) x ≠ 0 := by
  have h24 : ball (0 : Space (d + 1)) 2 ⊆ ball 0 4 := ball_subset_ball (by norm_num)
  have hshear : ContDiffOn ℝ 1 (closingGraphShear g) (ball 0 2) :=
    contDiffOn_id.sub ((hgC.mono h24).smul contDiffOn_const)
  have hsmall : ∀ x ∈ ball (0 : Space (d + 1)) 2,
      ‖closingGraphShear g x - x‖ ≤ 1 / 16 := by
    intro x hx
    have h := hg.dist_le_mul x (h24 hx) 0 (mem_ball_self (by norm_num))
    have hn : ‖x‖ < 2 := by simpa using hx
    simp only [hg0, dist_zero_right, Real.norm_eq_abs] at h
    have hnorm : ‖closingGraphShear g x - x‖ = |g x| := by
      simp [closingGraphShear, sub_sub_cancel_left, norm_smul, PiLp.norm_single]
    rw [hnorm]
    norm_num at h
    linarith
  refine ⟨((roundedHalfBallDefining_contDiff d).of_le (by simp)).comp_contDiffOn hshear, ?_⟩
  intro x hx
  have hgeom := localClosingCap_geometry (closingGraphShear g)
    ((closingGraphShear g) ⁻¹' roundedHalfSpace d) hshear.continuousOn hsmall
    (fun _ _ => Iff.rfl)
  have hx2 := hgeom.2.2.1 (frontier_subset_closure hx)
  have hgd : DifferentiableAt ℝ g x :=
    ((hgC x (h24 hx2)).differentiableWithinAt (by decide)).differentiableAt
      (isOpen_ball.mem_nhds (h24 hx2))
  apply localClosingCap_defining_regular _ hshear.continuousOn hsmall hx
  · exact ((hshear x hx2).differentiableWithinAt (by decide)).differentiableAt
      (isOpen_ball.mem_nhds hx2)
  · exact closingGraphShear_fderiv_surjective g hg (h24 hx2) hgd

/-- The small shear has a fixed Lipschitz bound on the whole chart. -/
theorem closingGraphShear_lipschitz
    (g : Space (d + 1) → ℝ) (hg : LipschitzOnWith (1 / 32) g (ball 0 4)) :
    LipschitzOnWith (33 / 32) (closingGraphShear g) (ball 0 4) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have heq : closingGraphShear g x - closingGraphShear g y =
      (x - y) - (g x - g y) • PiLp.single 2 (0 : Fin (d + 1)) 1 := by
    simp only [closingGraphShear, sub_smul]
    abel
  have h := hg.dist_le_mul x hx y hy
  norm_num at h ⊢
  rw [dist_eq_norm, heq]
  calc
    _ ≤ ‖x - y‖ + ‖(g x - g y) • PiLp.single 2 (0 : Fin (d + 1)) 1‖ :=
      norm_sub_le _ _
    _ = dist x y + dist (g x) (g y) := by
      simp [dist_eq_norm, norm_smul, PiLp.norm_single]
    _ ≤ dist x y + (1 / 32) * dist x y := add_le_add_right h _
    _ = 33 / 32 * dist x y := by ring

private theorem closing_dist_le_rpow {α t : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (ht : 0 ≤ t) (ht4 : t ≤ 4) : t ≤ 4 * t ^ α := by
  rcases le_total t 1 with ht1 | ht1
  · have hpow : t ≤ t ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' ht ht1 hα.le hα1
    nlinarith [Real.rpow_nonneg ht α]
  · have hpow : 1 ≤ t ^ α := Real.one_le_rpow ht1 hα.le
    nlinarith

/-- Dimension-dependent constants control the Hölder differential of every
normalized cap. They are chosen before the graph and its Hölder coefficient. -/
theorem closingGraphShear_cap_holder (d : ℕ) :
    ∃ A B : ℝ≥0, ∀ (α : ℝ), 0 < α → α ≤ 1 →
      ∀ (g : Space (d + 1) → ℝ) (C : ℝ≥0), g 0 = 0 →
      LipschitzOnWith (1 / 32) g (ball 0 4) → ContDiffOn ℝ 1 g (ball 0 4) →
      (∀ x ∈ ball (0 : Space (d + 1)) 4, ∀ y ∈ ball (0 : Space (d + 1)) 4,
        ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ (C : ℝ) * dist x y ^ α) →
      ∀ x ∈ ball (0 : Space (d + 1)) 2, ∀ y ∈ ball (0 : Space (d + 1)) 2,
        ‖fderiv ℝ (roundedHalfBallDefining d ∘ closingGraphShear g) x -
          fderiv ℝ (roundedHalfBallDefining d ∘ closingGraphShear g) y‖ ≤
            ((A : ℝ) + (B : ℝ) * C) * dist x y ^ α := by
  let H := fderiv ℝ (roundedHalfBallDefining d)
  have hHC : ContDiff ℝ 1 H := (roundedHalfBallDefining_contDiff d).fderiv_right (by simp)
  obtain ⟨L, hL⟩ := hHC.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall (0 : Space (d + 1)) 3) (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space (d + 1)) 3).exists_bound_of_continuousOn
    hHC.continuous.continuousOn
  let B : ℝ≥0 := ⟨max 0 M, le_max_left _ _⟩
  refine ⟨16 * L, B, ?_⟩
  intro α hα hα1 g C hg0 hg hgC hgH x hx y hy
  let F := closingGraphShear g
  let e : Space (d + 1) := PiLp.single 2 (0 : Fin (d + 1)) 1
  have h24 : ball (0 : Space (d + 1)) 2 ⊆ ball 0 4 := ball_subset_ball (by norm_num)
  have hLip := closingGraphShear_lipschitz g hg
  have hF0 : F 0 = 0 := by simp [F, closingGraphShear, hg0]
  have hFx (w : Space (d + 1)) (hw : w ∈ ball (0 : Space (d + 1)) 2) :
      F w ∈ closedBall 0 3 := by
    have h := hLip.dist_le_mul w (h24 hw) 0 (mem_ball_self (by norm_num))
    change dist (F w) (F 0) ≤ _ at h
    have hn : ‖w‖ < 2 := by simpa using hw
    rw [hF0] at h
    simp only [dist_zero_right] at h
    norm_num at h
    simp only [mem_closedBall, dist_zero_right]
    linarith
  have hgd (w : Space (d + 1)) (hw : w ∈ ball (0 : Space (d + 1)) 4) :
      DifferentiableAt ℝ g w :=
    ((hgC w hw).differentiableWithinAt (by decide)).differentiableAt
      (isOpen_ball.mem_nhds hw)
  have hFd (w : Space (d + 1)) (hw : w ∈ ball (0 : Space (d + 1)) 4) :
      HasFDerivAt F (ContinuousLinearMap.id ℝ _ - (fderiv ℝ g w).smulRight e) w :=
    (hasFDerivAt_id w).sub ((hgd w hw).hasFDerivAt.smul_const e)
  have hnormF : ‖fderiv ℝ F x‖ ≤ 2 := by
    have h := norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds (h24 hx)) hLip
    norm_num at h
    exact h.trans (by norm_num)
  have hdiff : fderiv ℝ F x - fderiv ℝ F y =
      -((fderiv ℝ g x - fderiv ℝ g y).smulRight e) := by
    rw [(hFd x (h24 hx)).fderiv, (hFd y (h24 hy)).fderiv]
    ext v
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply,
      neg_apply, sub_smul]
    abel_nf
  have hdiffnorm : ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ (C : ℝ) * dist x y ^ α := by
    rw [hdiff, norm_neg, ContinuousLinearMap.norm_smulRight_apply]
    simpa [e, PiLp.norm_single] using hgH x (h24 hx) y (h24 hy)
  have hHdiff : ‖H (F x) - H (F y)‖ ≤ (L : ℝ) * (2 * dist x y) := by
    have h1 := hL.dist_le_mul (F x) (hFx x hx) (F y) (hFx y hy)
    have h2 := hLip.dist_le_mul x (h24 hx) y (h24 hy)
    have h3 : dist (F x) (F y) ≤ 2 * dist x y := by
      exact h2.trans (mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg)
    simpa only [dist_eq_norm] using h1.trans (mul_le_mul_of_nonneg_left h3 L.coe_nonneg)
  have hHnorm : ‖H (F y)‖ ≤ (B : ℝ) := (hM _ (hFx y hy)).trans (le_max_right _ _)
  have hcomp (w : Space (d + 1)) (hw : w ∈ ball (0 : Space (d + 1)) 4) :
      fderiv ℝ (roundedHalfBallDefining d ∘ F) w = (H (F w)).comp (fderiv ℝ F w) :=
    fderiv_comp w ((roundedHalfBallDefining_contDiff d).differentiable (by decide)).differentiableAt
      (hFd w hw).differentiableAt
  have heq : (H (F x)).comp (fderiv ℝ F x) - (H (F y)).comp (fderiv ℝ F y) =
      (H (F x) - H (F y)).comp (fderiv ℝ F x) +
        (H (F y)).comp (fderiv ℝ F x - fderiv ℝ F y) := by
    ext v
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  have ht4 : dist x y ≤ 4 := by
    have h := dist_triangle x (0 : Space (d + 1)) y
    have hx' : dist x 0 < 2 := hx
    have hy' : dist 0 y < 2 := by simpa [dist_comm] using hy
    linarith
  have ht := closing_dist_le_rpow hα hα1 dist_nonneg ht4
  change ‖fderiv ℝ (roundedHalfBallDefining d ∘ F) x -
    fderiv ℝ (roundedHalfBallDefining d ∘ F) y‖ ≤ _
  rw [hcomp x (h24 hx), hcomp y (h24 hy), heq]
  calc
    _ ≤ ‖(H (F x) - H (F y)).comp (fderiv ℝ F x)‖ +
        ‖(H (F y)).comp (fderiv ℝ F x - fderiv ℝ F y)‖ := norm_add_le _ _
    _ ≤ ‖H (F x) - H (F y)‖ * ‖fderiv ℝ F x‖ +
        ‖H (F y)‖ * ‖fderiv ℝ F x - fderiv ℝ F y‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ ((L : ℝ) * (2 * dist x y)) * 2 + (B : ℝ) * ((C : ℝ) * dist x y ^ α) := by
      gcongr
    _ ≤ (16 * (L : ℝ) + (B : ℝ) * C) * dist x y ^ α := by
      nlinarith [mul_le_mul_of_nonneg_left ht L.coe_nonneg]
    _ = _ := by norm_num

/-- The normalized local closing construction gives a C¹,α defining function with controlled
Hölder constant. It does not require connectedness. -/
theorem exists_localClosedDomain_normalized (d : ℕ) :
    ∃ A B : ℝ≥0, ∀ (α : ℝ), 0 < α → α ≤ 1 →
      ∀ (Ω : Set (Space (d + 1))) (g : Space (d + 1) → ℝ) (C : ℝ≥0),
      g 0 = 0 → LipschitzOnWith (1 / 32) g (ball 0 4) →
      ContDiffOn ℝ 1 g (ball 0 4) →
      (∀ x ∈ ball (0 : Space (d + 1)) 4, ∀ y ∈ ball (0 : Space (d + 1)) 4,
        ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ (C : ℝ) * dist x y ^ α) →
      (∀ x ∈ ball (0 : Space (d + 1)) 4, x ∈ Ω ↔ g x < x 0) →
      ∃ D : Set (Space (d + 1)), ∃ ρ : Space (d + 1) → ℝ,
        IsOpen D ∧ Bornology.IsBounded D ∧ closure D ⊆ ball 0 2 ∧
        Ω ∩ ball 0 1 ⊆ D ∧ D ⊆ Ω ∩ ball 0 2 ∧
        Ω ∩ ball 0 1 = D ∩ ball 0 1 ∧
        frontier Ω ∩ ball 0 1 = frontier D ∩ ball 0 1 ∧
        (∀ x ∈ ball (0 : Space (d + 1)) (1 / 2),
          boundaryDistance Ω x = boundaryDistance D x) ∧
        ContDiffOn ℝ 1 ρ (ball 0 2) ∧
        HolderOnWith (A + B * C) α.toNNReal (fderiv ℝ ρ) (ball 0 2) ∧
        (∀ x ∈ frontier D, ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0) ∧
        (∀ x ∈ ball (0 : Space (d + 1)) 2, x ∈ D ↔ ρ x < 0) := by
  obtain ⟨A, B, hAB⟩ := closingGraphShear_cap_holder d
  refine ⟨A, B, ?_⟩
  intro α hα hα1 Ω g C hg0 hg hgC hgH hside
  obtain ⟨hopen, hbdd, hcl, hin, hout, hag, hfront, hdist⟩ :=
    closingGraphShear_cap_geometry Ω g hg0 hg hside
  obtain ⟨hC, hreg⟩ := closingGraphShear_cap_regular g hg0 hg hgC
  refine ⟨localClosingCap (closingGraphShear g),
    roundedHalfBallDefining d ∘ closingGraphShear g,
    hopen, hbdd, hcl, hin, hout, hag, hfront, hdist, hC, ?_, hreg, ?_⟩
  · intro x hx y hy
    have h := hAB α hα hα1 g C hg0 hg hgC hgH x hx y hy
    rw [edist_dist, edist_dist, Real.coe_toNNReal _ hα.le,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simpa [dist_eq_norm] using h
  · intro x hx
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- A normalized graph has arbitrarily small slope on the whole four-ball
after a proved scale reduction. The cutoff is chosen before the scale. -/
theorem C1AlphaGraphChart.exists_closing_scale
    {α : ℝ} {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z) (hα : 0 < α)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ R₀ > 0, ∀ R : ℝ, 0 < R → R ≤ R₀ →
      4 * R ≤ c.radius ∧
      LipschitzOnWith δ (fun y : TangentPlane c.normal => R⁻¹ * c.graph (R • y))
        (ball 0 4) ∧
      ∀ y : TangentPlane c.normal, ‖y‖ < 4 → ∀ r : ℝ, |r| < 4 →
        (z + R • tangentNormalMap c.normal (y, r) ∈ Ω ↔
          R⁻¹ * c.graph (R • y) < r) := by
  obtain ⟨C, hC⟩ := c.graph_holder
  obtain ⟨hpos, hcap, hbound⟩ := smallSlopeRadius_spec hα C c.radius_pos δ hδ
  refine ⟨smallSlopeRadius α C c.radius δ / 4, by positivity, ?_⟩
  intro R hR hRsmall
  have h4R : 0 < 4 * R := by positivity
  have h4small : 4 * R ≤ smallSlopeRadius α C c.radius δ := by linarith
  have hradius := h4small.trans hcap
  have hmem (y : TangentPlane c.normal) (hy : y ∈ ball (0 : TangentPlane c.normal) 4) :
      R • y ∈ ball (0 : TangentPlane c.normal) (4 * R) := by
    have hn : ‖y‖ < 4 := by simpa using hy
    simpa [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      mul_comm] using mul_lt_mul_of_pos_left hn hR
  refine ⟨hradius, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro y hy y' hy'
    have h := (c.graph_smallSlope hα C hC h4R hradius).dist_le_mul
      (R • y) (hmem y hy) (R • y') (hmem y' hy')
    have hscale : dist (R • y) (R • y') = R * dist y y' := by
      simp [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    have hout : dist (R⁻¹ * c.graph (R • y)) (R⁻¹ * c.graph (R • y')) =
        R⁻¹ * dist (c.graph (R • y)) (c.graph (R • y')) := by
      simp [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hR)]
    rw [hscale] at h
    rw [hout]
    calc
      _ ≤ R⁻¹ * (((C : ℝ) * (4 * R) ^ α) * (R * dist y y')) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hR.le)
      _ = ((C : ℝ) * (4 * R) ^ α) * dist y y' := by field_simp
      _ ≤ (δ : ℝ) * dist y y' :=
        mul_le_mul_of_nonneg_right (hbound (4 * R) h4R h4small) dist_nonneg
  · intro y hy r hr
    have hyR : ‖R • y‖ < c.radius :=
      (show ‖R • y‖ < 4 * R from by
        simpa only [mem_ball, dist_zero_right] using
          hmem y (by simpa only [mem_ball, dist_zero_right] using hy)).trans_le hradius
    have hrR : |R * r| < c.radius := by
      rw [abs_mul, abs_of_pos hR]
      nlinarith
    have heq : R • tangentNormalMap c.normal (y, r) =
        tangentNormalMap c.normal (R • y, R * r) := by
      simp [tangentNormalMap_apply, smul_add, smul_smul]
    rw [heq, c.mem_iff _ hyR _ hrR]
    constructor
    · intro h
      have := mul_lt_mul_of_pos_left h (inv_pos.mpr hR)
      simpa [← mul_assoc, ne_of_gt hR] using this
    · intro h
      have := mul_lt_mul_of_pos_left h hR
      simpa [← mul_assoc, ne_of_gt hR] using this

/-- A finite boundary atlas admits one closing scale for all its selected
charts. The scale is chosen before the center and the smaller working scale. -/
theorem CompactBoundaryAtlas.exists_uniform_closing_scale
    {α : ℝ} {Ω K : Set (Space d)}
    (a : CompactBoundaryAtlas α Ω K) (hα : 0 < α)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ R₀ > 0, ∀ z ∈ a.centers, ∀ R : ℝ, 0 < R → R ≤ R₀ →
      4 * R ≤ (a.data z).chart.radius ∧
      LipschitzOnWith δ
        (fun y : TangentPlane (a.data z).chart.normal =>
          R⁻¹ * (a.data z).chart.graph (R • y)) (ball 0 4) ∧
      ∀ y : TangentPlane (a.data z).chart.normal, ‖y‖ < 4 →
        ∀ r : ℝ, |r| < 4 →
          (z.val + R • tangentNormalMap (a.data z).chart.normal (y, r) ∈ Ω ↔
            R⁻¹ * (a.data z).chart.graph (R • y) < r) := by
  let P : Finset (frontier Ω) → Prop := fun s =>
    ∃ R₀ > 0, ∀ z ∈ s, ∀ R : ℝ, 0 < R → R ≤ R₀ →
      4 * R ≤ (a.data z).chart.radius ∧
      LipschitzOnWith δ
        (fun y : TangentPlane (a.data z).chart.normal =>
          R⁻¹ * (a.data z).chart.graph (R • y)) (ball 0 4) ∧
      ∀ y : TangentPlane (a.data z).chart.normal, ‖y‖ < 4 →
        ∀ r : ℝ, |r| < 4 →
          (z.val + R • tangentNormalMap (a.data z).chart.normal (y, r) ∈ Ω ↔
            R⁻¹ * (a.data z).chart.graph (R • y) < r)
  have hP : ∀ s : Finset (frontier Ω), P s := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨1, by norm_num, ?_⟩
        intro z hz
        simp at hz
    | @insert z s _ ih =>
        obtain ⟨Rz, hRz, hz⟩ :=
          (a.data z).chart.exists_closing_scale hα δ hδ
        obtain ⟨Rs, hRs, hs⟩ := ih
        refine ⟨min Rz Rs, lt_min hRz hRs, ?_⟩
        intro w hw R hR hRsmall
        rcases Finset.mem_insert.mp hw with rfl | hws
        · exact hz R hR (hRsmall.trans (min_le_left _ _))
        · exact hs w hws R hR (hRsmall.trans (min_le_right _ _))
  exact hP a.centers

/-- The public chart's membership test in normalized ambient coordinates.
The orthogonal coordinate map is defined for every ambient point, including in
dimension one, where the tangent plane is zero dimensional. -/
theorem C1AlphaGraphChart.closing_normalized_mem_iff
    {α : ℝ} {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z) (R : ℝ) (hR : 0 < R)
    (h4R : 4 * R ≤ c.radius) (q : Space d) (hq : q ∈ ball 0 4) :
    let p : TangentPlane c.normal × ℝ :=
      WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm q)
    (z + R • q ∈ Ω ↔ R⁻¹ * c.graph (R • p.1) < p.2) := by
  let e := tangentNormalIsometry c.normal c.normal_unit
  let p : TangentPlane c.normal × ℝ := WithLp.ofLp (e.symm q)
  have hpNorm : ‖(WithLp.toLp 2 p : WithLp 2 (TangentPlane c.normal × ℝ))‖ = ‖q‖ := by
    change ‖e.symm q‖ = ‖q‖
    exact e.symm.norm_map q
  have hqnorm : ‖q‖ < 4 := by simpa using hq
  have hy : ‖p.1‖ < 4 := lt_of_le_of_lt
    (hpNorm ▸ WithLp.norm_fst_le (TangentPlane c.normal) (WithLp.toLp 2 p)) hqnorm
  have hr : |p.2| < 4 := by
    have h := WithLp.norm_snd_le (TangentPlane c.normal) (WithLp.toLp 2 p)
    rw [hpNorm] at h
    simpa [Real.norm_eq_abs] using lt_of_le_of_lt h hqnorm
  have hyR : ‖R • p.1‖ < c.radius := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    nlinarith
  have hrR : |R * p.2| < c.radius := by
    rw [abs_mul, abs_of_pos hR]
    nlinarith
  have hcoord : q = tangentNormalMap c.normal p := by
    have he : e (WithLp.toLp 2 p) = q := by
      change e (WithLp.toLp 2 (WithLp.ofLp (e.symm q))) = q
      simp
    rw [tangentNormalIsometry_apply c.normal c.normal_unit p] at he
    exact he.symm
  have hscale : R • tangentNormalMap c.normal p =
      tangentNormalMap c.normal (R • p.1, R * p.2) := by
    simp [tangentNormalMap_apply, smul_add, smul_smul]
  change z + R • q ∈ Ω ↔ R⁻¹ * c.graph (R • p.1) < p.2
  rw [hcoord, hscale, c.mem_iff (R • p.1) hyR (R * p.2) hrR]
  constructor
  · intro h
    have := mul_lt_mul_of_pos_left h (inv_pos.mpr hR)
    simpa [← mul_assoc, ne_of_gt hR] using this
  · intro h
    have := mul_lt_mul_of_pos_left h hR
    simpa [← mul_assoc, ne_of_gt hR] using this

/-- The tangential small-slope estimate survives the orthogonal lift into
normalized ambient coordinates. -/
theorem C1AlphaGraphChart.closing_liftedGraph_lipschitz
    {α : ℝ} {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z) (R : ℝ) (δ : ℝ≥0)
    (hsmall : LipschitzOnWith δ
      (fun y : TangentPlane c.normal => R⁻¹ * c.graph (R • y)) (ball 0 4)) :
    LipschitzOnWith δ
      (fun q : Space d =>
        let p : TangentPlane c.normal × ℝ :=
          WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm q)
        R⁻¹ * c.graph (R • p.1)) (ball 0 4) := by
  let e := tangentNormalIsometry c.normal c.normal_unit
  let p (q : Space d) : TangentPlane c.normal × ℝ := WithLp.ofLp (e.symm q)
  apply LipschitzOnWith.of_dist_le_mul
  intro q hq q' hq'
  have hp (w : Space d) (hw : w ∈ ball (0 : Space d) 4) :
      (p w).1 ∈ ball (0 : TangentPlane c.normal) 4 := by
    have h := WithLp.norm_fst_le (TangentPlane c.normal) (e.symm w)
    rw [e.symm.norm_map] at h
    simpa using (lt_of_le_of_lt h (by simpa using hw) : ‖(p w).1‖ < 4)
  have hproj : dist (p q).1 (p q').1 ≤ dist q q' := by
    have h := WithLp.dist_fst_le (e.symm q) (e.symm q')
    change dist (p q).1 (p q').1 ≤ dist (e.symm q) (e.symm q') at h
    simpa only [e.symm.dist_map] using h
  change dist (R⁻¹ * c.graph (R • (p q).1))
    (R⁻¹ * c.graph (R • (p q').1)) ≤ (δ : ℝ) * dist q q'
  exact (hsmall.dist_le_mul (p q).1 (hp q hq) (p q').1 (hp q' hq')).trans
    (mul_le_mul_of_nonneg_left hproj δ.coe_nonneg)

/-- Rotate the chart normal to the canonical first coordinate. The reflection
construction also covers the case where the normal already equals that axis. -/
def closingNormalRotation (ν : Space (d + 1)) :
    Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) :=
  (ℝ ∙ (ν - PiLp.single 2 (0 : Fin (d + 1)) 1))ᗮ.reflection

theorem closingNormalRotation_normal (ν : Space (d + 1)) (hν : ‖ν‖ = 1) :
    closingNormalRotation ν ν = PiLp.single 2 (0 : Fin (d + 1)) 1 := by
  exact Submodule.reflection_sub (by simpa [PiLp.norm_single] using hν)

theorem closingNormalRotation_first_coordinate
    (ν : Space (d + 1)) (hν : ‖ν‖ = 1) (q : Space (d + 1)) :
    (closingNormalRotation ν q) 0 = ⟪q, ν⟫ := by
  let e : Space (d + 1) := PiLp.single 2 (0 : Fin (d + 1)) 1
  have he : closingNormalRotation ν ν = e := closingNormalRotation_normal ν hν
  calc
    (closingNormalRotation ν q) 0 = ⟪closingNormalRotation ν q, e⟫ := by
      simp [e, PiLp.inner_apply, PiLp.single_apply]
    _ = ⟪closingNormalRotation ν q, closingNormalRotation ν ν⟫ := by rw [he]
    _ = ⟪q, ν⟫ := (closingNormalRotation ν).inner_map_map q ν

theorem tangentNormalMap_inner_normal (ν : Space d) (hν : ‖ν‖ = 1)
    (p : TangentPlane ν × ℝ) : ⟪tangentNormalMap ν p, ν⟫ = p.2 := by
  have hperp : ⟪(p.1 : Space d), ν⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp p.1.property
  simp [tangentNormalMap_apply, inner_add_left, real_inner_smul_left, hperp, hν]

/-- The scalar chart coordinate is exactly the normal component of the
normalized ambient point; rotation sends it to the first Euclidean coordinate. -/
theorem C1AlphaGraphChart.closing_normalized_height_eq
    {α : ℝ} {Ω : Set (Space (d + 1))} {z : Space (d + 1)}
    (c : C1AlphaGraphChart α Ω z) (q : Space (d + 1)) :
    let p : TangentPlane c.normal × ℝ :=
      WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm q)
    p.2 = (closingNormalRotation c.normal q) 0 := by
  let e := tangentNormalIsometry c.normal c.normal_unit
  let p : TangentPlane c.normal × ℝ := WithLp.ofLp (e.symm q)
  have hq : tangentNormalMap c.normal p = q := by
    have he : e (WithLp.toLp 2 p) = q := by
      change e (WithLp.toLp 2 (WithLp.ofLp (e.symm q))) = q
      simp
    rw [tangentNormalIsometry_apply c.normal c.normal_unit p] at he
    exact he
  calc
    p.2 = ⟪tangentNormalMap c.normal p, c.normal⟫ :=
      (tangentNormalMap_inner_normal c.normal c.normal_unit p).symm
    _ = ⟪q, c.normal⟫ := by rw [hq]
    _ = (closingNormalRotation c.normal q) 0 :=
      (closingNormalRotation_first_coordinate c.normal c.normal_unit q).symm

/-- The rescaled public graph stays small after aligning its normal with the
canonical rounded cap. -/
theorem C1AlphaGraphChart.closing_rotatedGraph_lipschitz
    {α : ℝ} {Ω : Set (Space (d + 1))} {z : Space (d + 1)}
    (c : C1AlphaGraphChart α Ω z) (R : ℝ) (δ : ℝ≥0)
    (hsmall : LipschitzOnWith δ
      (fun y : TangentPlane c.normal => R⁻¹ * c.graph (R • y)) (ball 0 4)) :
    LipschitzOnWith δ
      (fun q : Space (d + 1) =>
        let p : TangentPlane c.normal × ℝ :=
          WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm
            ((closingNormalRotation c.normal).symm q))
        R⁻¹ * c.graph (R • p.1)) (ball 0 4) := by
  let O := closingNormalRotation c.normal
  have hLift := c.closing_liftedGraph_lipschitz R δ hsmall
  apply LipschitzOnWith.of_dist_le_mul
  intro q hq q' hq'
  have hb (w : Space (d + 1)) (hw : w ∈ ball (0 : Space (d + 1)) 4) :
      O.symm w ∈ ball (0 : Space (d + 1)) 4 := by
    simpa [mem_ball, O.symm.norm_map] using hw
  change dist
    (R⁻¹ * c.graph (R • (WithLp.ofLp
      ((tangentNormalIsometry c.normal c.normal_unit).symm (O.symm q))).1))
    (R⁻¹ * c.graph (R • (WithLp.ofLp
      ((tangentNormalIsometry c.normal c.normal_unit).symm (O.symm q'))).1)) ≤
      (δ : ℝ) * dist q q'
  simpa only [O.symm.dist_map] using
    hLift.dist_le_mul (O.symm q) (hb q hq) (O.symm q') (hb q' hq')

/-- The rotated rescaled graph retains its C¹ chart regularity on the full
four-ball used by the cap construction. -/
theorem C1AlphaGraphChart.closing_rotatedGraph_contDiffOn
    {α : ℝ} {Ω : Set (Space (d + 1))} {z : Space (d + 1)}
    (c : C1AlphaGraphChart α Ω z) (R : ℝ) (hR : 0 < R)
    (h4R : 4 * R ≤ c.radius) :
    ContDiffOn ℝ 1
      (fun q : Space (d + 1) =>
        let p : TangentPlane c.normal × ℝ :=
          WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm
            ((closingNormalRotation c.normal).symm q))
        R⁻¹ * c.graph (R • p.1)) (ball 0 4) := by
  let O := closingNormalRotation c.normal
  let e := tangentNormalIsometry c.normal c.normal_unit
  let P : Space (d + 1) →L[ℝ] TangentPlane c.normal :=
    (WithLp.fstL 2 ℝ (TangentPlane c.normal) ℝ).comp
      ((e.symm : Space (d + 1) →L[ℝ] WithLp 2 (TangentPlane c.normal × ℝ)).comp
        (O.symm : Space (d + 1) →L[ℝ] Space (d + 1)))
  have hP (q : Space (d + 1)) :
      P q = (WithLp.ofLp (e.symm (O.symm q)) : TangentPlane c.normal × ℝ).1 := rfl
  have hmaps : Set.MapsTo (fun q : Space (d + 1) => R • P q)
      (ball 0 4) (ball 0 c.radius) := by
    intro q hq
    have hcoord := WithLp.norm_fst_le (TangentPlane c.normal) (e.symm (O.symm q))
    have hqnorm : ‖q‖ < 4 := by simpa using hq
    have hPnorm : ‖P q‖ < 4 := by
      rw [hP] 
      rw [e.symm.norm_map, O.symm.norm_map] at hcoord
      exact hcoord.trans_lt hqnorm
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    nlinarith
  have hF : ContDiff ℝ 1 (fun q : Space (d + 1) => R • P q) := by fun_prop
  have hcomp : ContDiffOn ℝ 1 (fun q : Space (d + 1) => c.graph (R • P q))
      (ball 0 4) := c.graph_contDiffOn.comp hF.contDiffOn hmaps
  have hscaled := hcomp.const_smul R⁻¹
  simp_rw [hP] at hscaled
  simpa [smul_eq_mul, O, e] using hscaled

/-- The chart derivative Hölder bound survives scaling and normal alignment. -/
theorem closing_scaledGraph_holder
    {d : ℕ} {α : ℝ} {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z) (R : ℝ) (hR : 0 < R)
    (h4R : 4 * R ≤ c.radius)
    (P : Space d →L[ℝ] TangentPlane c.normal) (hP : ‖P‖ ≤ 1)
    (hα : 0 ≤ α) (C : ℝ≥0)
    (hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (C : ℝ) * dist y y' ^ α) :
    ∀ q ∈ ball (0 : Space d) 4, ∀ q' ∈ ball (0 : Space d) 4,
      ‖fderiv ℝ (fun w : Space d => R⁻¹ * c.graph (R • P w)) q -
        fderiv ℝ (fun w : Space d => R⁻¹ * c.graph (R • P w)) q'‖ ≤
          (C : ℝ) * R ^ α * dist q q' ^ α := by
  have hmap (w : Space d) (hw : w ∈ ball (0 : Space d) 4) :
      R • P w ∈ ball (0 : TangentPlane c.normal) c.radius := by
    have hnorm : ‖P w‖ ≤ ‖w‖ := by
      calc
        ‖P w‖ ≤ ‖P‖ * ‖w‖ := P.le_opNorm w
        _ ≤ ‖w‖ := by nlinarith [norm_nonneg w]
    have hw4 : ‖w‖ < 4 := by simpa using hw
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    nlinarith
  have hd (w : Space d) (hw : w ∈ ball (0 : Space d) 4) :
      fderiv ℝ (fun v : Space d => R⁻¹ * c.graph (R • P v)) w =
        (fderiv ℝ c.graph (R • P w)).comp P := by
    have hgd : DifferentiableAt ℝ c.graph (R • P w) :=
      ((c.graph_contDiffOn _ (hmap w hw)).differentiableWithinAt (by decide)).differentiableAt
        (isOpen_ball.mem_nhds (hmap w hw))
    have hinner : HasFDerivAt (fun v : Space d => R • P v) (R • P) w :=
      (R • P).hasFDerivAt
    have hcomp := (hgd.hasFDerivAt.comp w hinner).const_smul R⁻¹
    change HasFDerivAt (fun v : Space d => R⁻¹ • c.graph (R • P v)) _ w at hcomp
    have heq := hcomp.fderiv
    change fderiv ℝ (fun v : Space d => R⁻¹ * c.graph (R • P v)) w = _ at heq
    rw [heq]
    ext v
    simp [ContinuousLinearMap.comp_apply, smul_smul, ne_of_gt hR]
  intro q hq q' hq'
  rw [hd q hq, hd q' hq']
  have heq : (fderiv ℝ c.graph (R • P q)).comp P -
      (fderiv ℝ c.graph (R • P q')).comp P =
      (fderiv ℝ c.graph (R • P q) - fderiv ℝ c.graph (R • P q')).comp P := by
    ext v
    simp
  rw [heq]
  have hdiff := hC _ (hmap q hq) _ (hmap q' hq')
  have hdist : dist (R • P q) (R • P q') ≤ R * dist q q' := by
    calc
      dist (R • P q) (R • P q') = R * dist (P q) (P q') := by
        simp [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      _ ≤ R * dist q q' := by
        apply mul_le_mul_of_nonneg_left _ hR.le
        calc
          dist (P q) (P q') ≤ ‖P‖ * dist q q' := by
            simpa [dist_eq_norm, map_sub] using P.le_opNorm (q - q')
          _ ≤ dist q q' := by nlinarith [show 0 ≤ dist q q' from dist_nonneg]
  calc
    _ ≤ ‖fderiv ℝ c.graph (R • P q) - fderiv ℝ c.graph (R • P q')‖ * ‖P‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ((C : ℝ) * dist (R • P q) (R • P q') ^ α) * 1 := by
      gcongr
    _ ≤ ((C : ℝ) * (R * dist q q') ^ α) * 1 := by
      gcongr
    _ = (C : ℝ) * R ^ α * dist q q' ^ α := by
      rw [Real.mul_rpow hR.le (show 0 ≤ dist q q' from dist_nonneg)]
      ring
theorem C1AlphaGraphChart.closing_rotatedGraph_holder
    {d : ℕ} {α : ℝ} {Ω : Set (Space (d + 1))} {z : Space (d + 1)}
    (c : C1AlphaGraphChart α Ω z) (R : ℝ) (hR : 0 < R)
    (h4R : 4 * R ≤ c.radius) (hα : 0 ≤ α) (C : ℝ≥0)
    (hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (C : ℝ) * dist y y' ^ α) :
    ∀ q ∈ ball (0 : Space (d + 1)) 4,
      ∀ q' ∈ ball (0 : Space (d + 1)) 4,
      ‖fderiv ℝ (fun w : Space (d + 1) =>
          let p : TangentPlane c.normal × ℝ :=
            WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm
              ((closingNormalRotation c.normal).symm w))
          R⁻¹ * c.graph (R • p.1)) q -
        fderiv ℝ (fun w : Space (d + 1) =>
          let p : TangentPlane c.normal × ℝ :=
            WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm
              ((closingNormalRotation c.normal).symm w))
          R⁻¹ * c.graph (R • p.1)) q'‖ ≤
        (C : ℝ) * R ^ α * dist q q' ^ α := by
  let O := closingNormalRotation c.normal
  let e := tangentNormalIsometry c.normal c.normal_unit
  let P : Space (d + 1) →L[ℝ] TangentPlane c.normal :=
    (WithLp.fstL 2 ℝ (TangentPlane c.normal) ℝ).comp
      ((e.symm : Space (d + 1) →L[ℝ] WithLp 2 (TangentPlane c.normal × ℝ)).comp
        (O.symm : Space (d + 1) →L[ℝ] Space (d + 1)))
  have hP : ‖P‖ ≤ 1 := by
    apply P.opNorm_le_bound (by norm_num)
    intro q
    have h := WithLp.norm_fst_le (TangentPlane c.normal) (e.symm (O.symm q))
    change ‖P q‖ ≤ ‖e.symm (O.symm q)‖ at h
    simpa only [e.symm.norm_map, O.symm.norm_map, one_mul] using h
  have heq (w : Space (d + 1)) :
      P w = (WithLp.ofLp (e.symm (O.symm w)) : TangentPlane c.normal × ℝ).1 := rfl
  simpa only [heq, O, e] using
    closing_scaledGraph_holder c R hR h4R P hP hα C hC

/-- A public chart supplies the Hölder bound needed by the normalized cap,
with the graph contribution reduced by the working scale. -/
theorem C1AlphaGraphChart.closing_rotatedCap_holder
    {α : ℝ} {Ω : Set (Space (d + 1))} {z : Space (d + 1)}
    (c : C1AlphaGraphChart α Ω z) (hα : 0 < α) (hα1 : α ≤ 1)
    (R : ℝ) (hR : 0 < R) (h4R : 4 * R ≤ c.radius)
    (C : ℝ≥0)
    (hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (C : ℝ) * dist y y' ^ α)
    (hsmall : LipschitzOnWith (1 / 32)
      (fun y : TangentPlane c.normal => R⁻¹ * c.graph (R • y)) (ball 0 4)) :
    ∃ A B : ℝ≥0,
      ∀ q ∈ ball (0 : Space (d + 1)) 2,
        ∀ q' ∈ ball (0 : Space (d + 1)) 2,
          ‖fderiv ℝ (roundedHalfBallDefining d ∘ closingGraphShear
            (fun w : Space (d + 1) =>
              let p : TangentPlane c.normal × ℝ :=
                WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm
                  ((closingNormalRotation c.normal).symm w))
              R⁻¹ * c.graph (R • p.1))) q -
            fderiv ℝ (roundedHalfBallDefining d ∘ closingGraphShear
            (fun w : Space (d + 1) =>
              let p : TangentPlane c.normal × ℝ :=
                WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm
                  ((closingNormalRotation c.normal).symm w))
              R⁻¹ * c.graph (R • p.1))) q'‖ ≤
            ((A : ℝ) + (B : ℝ) * (C : ℝ) * R ^ α) * dist q q' ^ α := by
  let g : Space (d + 1) → ℝ := fun w =>
    let p : TangentPlane c.normal × ℝ :=
      WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm
        ((closingNormalRotation c.normal).symm w))
    R⁻¹ * c.graph (R • p.1)
  obtain ⟨A, B, hAB⟩ := closingGraphShear_cap_holder d
  refine ⟨A, B, ?_⟩
  have hg0 : g 0 = 0 := by simp [g, c.graph_zero]
  have hgLip : LipschitzOnWith (1 / 32) g (ball 0 4) :=
    c.closing_rotatedGraph_lipschitz R (1 / 32) hsmall
  have hgC : ContDiffOn ℝ 1 g (ball 0 4) :=
    c.closing_rotatedGraph_contDiffOn R hR h4R
  have hgH := c.closing_rotatedGraph_holder R hR h4R hα.le C hC
  let Cscale : ℝ≥0 := ⟨(C : ℝ) * R ^ α,
    mul_nonneg C.coe_nonneg (Real.rpow_nonneg hR.le α)⟩
  have hCscale : (Cscale : ℝ) = (C : ℝ) * R ^ α := rfl
  intro q hq q' hq'
  have h := hAB α hα hα1 g Cscale hg0 hgLip hgC
    (by simpa only [hCscale, g] using hgH) q hq q' hq'
  simpa only [g, hCscale, mul_assoc] using h

/-- The normalized cap coefficients can be selected before the chart, center,
scale, and graph modulus. -/
theorem closing_rotatedCap_holder_uniform (d : ℕ) :
    ∃ A B : ℝ≥0, ∀ {α : ℝ} {Ω : Set (Space (d + 1))}
      {z : Space (d + 1)} (c : C1AlphaGraphChart α Ω z),
      0 < α → α ≤ 1 → ∀ (R : ℝ), 0 < R → 4 * R ≤ c.radius →
      ∀ (C : ℝ≥0),
      (∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
        ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
          ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
            (C : ℝ) * dist y y' ^ α) →
      LipschitzOnWith (1 / 32)
        (fun y : TangentPlane c.normal => R⁻¹ * c.graph (R • y)) (ball 0 4) →
      ∀ q ∈ ball (0 : Space (d + 1)) 2,
        ∀ q' ∈ ball (0 : Space (d + 1)) 2,
          ‖fderiv ℝ (roundedHalfBallDefining d ∘ closingGraphShear
            (fun w : Space (d + 1) =>
              let p : TangentPlane c.normal × ℝ :=
                WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm
                  ((closingNormalRotation c.normal).symm w))
              R⁻¹ * c.graph (R • p.1))) q -
            fderiv ℝ (roundedHalfBallDefining d ∘ closingGraphShear
            (fun w : Space (d + 1) =>
              let p : TangentPlane c.normal × ℝ :=
                WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm
                  ((closingNormalRotation c.normal).symm w))
              R⁻¹ * c.graph (R • p.1))) q'‖ ≤
            ((A : ℝ) + (B : ℝ) * (C : ℝ) * R ^ α) * dist q q' ^ α := by
  obtain ⟨A, B, hAB⟩ := closingGraphShear_cap_holder d
  refine ⟨A, B, ?_⟩
  intro α Ω z c hα hα1 R hR h4R C hC hsmall
  let g : Space (d + 1) → ℝ := fun w =>
    let p : TangentPlane c.normal × ℝ :=
      WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm
        ((closingNormalRotation c.normal).symm w))
    R⁻¹ * c.graph (R • p.1)
  have hg0 : g 0 = 0 := by simp [g, c.graph_zero]
  have hgLip : LipschitzOnWith (1 / 32) g (ball 0 4) :=
    c.closing_rotatedGraph_lipschitz R (1 / 32) hsmall
  have hgC : ContDiffOn ℝ 1 g (ball 0 4) :=
    c.closing_rotatedGraph_contDiffOn R hR h4R
  have hgH := c.closing_rotatedGraph_holder R hR h4R hα.le C hC
  let Cscale : ℝ≥0 := ⟨(C : ℝ) * R ^ α,
    mul_nonneg C.coe_nonneg (Real.rpow_nonneg hR.le α)⟩
  have hCscale : (Cscale : ℝ) = (C : ℝ) * R ^ α := rfl
  intro q hq q' hq'
  have h := hAB α hα hα1 g Cscale hg0 hgLip hgC
    (by simpa only [hCscale, g] using hgH) q hq q' hq'
  simpa only [g, hCscale, mul_assoc] using h

/-- In rotated normalized coordinates the public chart has exactly the side
condition required by the canonical rounded cap. -/
theorem C1AlphaGraphChart.closing_rotated_mem_iff
    {α : ℝ} {Ω : Set (Space (d + 1))} {z : Space (d + 1)}
    (c : C1AlphaGraphChart α Ω z) (R : ℝ) (hR : 0 < R)
    (h4R : 4 * R ≤ c.radius) (q : Space (d + 1)) (hq : q ∈ ball 0 4) :
    let O := closingNormalRotation c.normal
    let p : TangentPlane c.normal × ℝ :=
      WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm (O.symm q))
    (z + R • O.symm q ∈ Ω ↔ R⁻¹ * c.graph (R • p.1) < q 0) := by
  let O := closingNormalRotation c.normal
  let w := O.symm q
  have hw : w ∈ ball (0 : Space (d + 1)) 4 := by
    simpa [w, mem_ball, O.symm.norm_map] using hq
  have hheight := c.closing_normalized_height_eq w
  have hmem := c.closing_normalized_mem_iff R hR h4R w hw
  change (z + R • w ∈ Ω ↔
    R⁻¹ * c.graph (R • (WithLp.ofLp
      ((tangentNormalIsometry c.normal c.normal_unit).symm w)).1) < q 0)
  have hheight' :
      (WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm w)).2 = q 0 := by
    change (WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm w)).2 =
      (O w) 0 at hheight
    simpa [w] using hheight
  rw [← hheight']
  exact hmem

/-- Transport the geometric part of a normalized closing domain back to the
physical chart scale. The boundary distance conclusion uses exact agreement,
so it does not require a separate scaling formula for `infDist`. -/
theorem closing_affine_transport_geometry
    (Ω D₀ : Set (Space d)) (z : Space d) (R : ℝ) (hR : 0 < R)
    (hΩopen : IsOpen Ω)
    (hopen : IsOpen D₀)
    (hcl : closure D₀ ⊆ ball 0 2)
    (hin : (fun q : Space d => z + R • q) ⁻¹' Ω ∩ ball 0 1 ⊆ D₀)
    (hout : D₀ ⊆ (fun q : Space d => z + R • q) ⁻¹' Ω ∩ ball 0 2)
    (hag : (fun q : Space d => z + R • q) ⁻¹' Ω ∩ ball 0 1 =
      D₀ ∩ ball 0 1)
    (hz : z ∈ frontier Ω) :
    let D := (fun q : Space d => z + R • q) '' D₀
    IsOpen D ∧ Bornology.IsBounded D ∧ closure D ⊆ ball z (2 * R) ∧
      Ω ∩ ball z R ⊆ D ∧ D ⊆ Ω ∩ ball z (2 * R) ∧
      Ω ∩ ball z R = D ∩ ball z R ∧
      frontier Ω ∩ ball z R = frontier D ∩ ball z R ∧
      ∀ x ∈ ball z (R / 2), boundaryDistance Ω x = boundaryDistance D x := by
  let S : Space d ≃ₜ Space d :=
    (Homeomorph.smulOfNeZero R (ne_of_gt hR)).trans (Homeomorph.addLeft z)
  have hS (q : Space d) : S q = z + R • q := rfl
  have hSeq : (S : Space d → Space d) = fun q => z + R • q := funext hS
  have hball (q : Space d) (t : ℝ) :
      q ∈ ball (0 : Space d) t ↔ S q ∈ ball z (R * t) := by
    simp only [mem_ball, hS, dist_eq_norm, sub_zero,
      add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    constructor
    · exact fun h => mul_lt_mul_of_pos_left h hR
    · exact fun h => lt_of_mul_lt_mul_left h hR.le
  have hball_image (t : ℝ) :
      S '' ball (0 : Space d) t = ball z (R * t) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (hball q t).mp hq
    · intro hx
      obtain ⟨q, rfl⟩ := S.surjective x
      exact ⟨q, (hball q t).mpr hx, rfl⟩
  have hΩimage : S '' (S ⁻¹' Ω) = Ω := Set.image_preimage_eq Ω S.surjective
  have hImage (A B : Set (Space d)) : S '' (A ∩ B) = S '' A ∩ S '' B :=
    Set.image_inter S.injective
  have hball1 : S '' ball (0 : Space d) 1 = ball z R := by
    simpa only [mul_one] using hball_image 1
  have hball2 : S '' ball (0 : Space d) 2 = ball z (2 * R) := by
    simpa only [mul_comm] using hball_image 2
  have hinS : S ⁻¹' Ω ∩ ball 0 1 ⊆ D₀ := by simpa only [hSeq] using hin
  have houtS : D₀ ⊆ S ⁻¹' Ω ∩ ball 0 2 := by simpa only [hSeq] using hout
  have hagS : S ⁻¹' Ω ∩ ball 0 1 = D₀ ∩ ball 0 1 := by
    simpa only [hSeq] using hag
  have hDopen : IsOpen (S '' D₀) := S.isOpen_image.mpr hopen
  have hclosure : closure (S '' D₀) ⊆ ball z (2 * R) := by
    rw [← S.image_closure, ← hball2]
    exact Set.image_mono hcl
  have hinner : Ω ∩ ball z R ⊆ S '' D₀ := by
    rw [← hΩimage, ← hball1, ← hImage]
    exact Set.image_mono hinS
  have houter : S '' D₀ ⊆ Ω ∩ ball z (2 * R) := by
    rw [← hΩimage, ← hball2, ← hImage]
    exact Set.image_mono houtS
  have hag' : Ω ∩ ball z R = S '' D₀ ∩ ball z R := by
    rw [← hΩimage, ← hball1, ← hImage, ← hImage, hagS]
  have hbounded : Bornology.IsBounded (S '' D₀) :=
    (isBounded_ball : Bornology.IsBounded (ball z (2 * R))).subset
      (fun x hx => (houter hx).2)
  have hfront := frontier_inter_ball_eq_of_local_agreement Ω (S '' D₀) z R hag'
  have hzΩ : z ∉ Ω := (hΩopen.frontier_eq ▸ hz).2
  have hzD : z ∉ S '' D₀ := by
    intro h
    exact hzΩ (houter h).1
  refine ⟨hDopen, hbounded, hclosure, hinner, houter, hag', hfront, ?_⟩
  intro x hx
  exact boundaryDistance_eq_of_ball_agreement Ω (S '' D₀) z x R
    hzΩ hzD hag' hx

/-- An orthogonal change of coordinates preserves all geometric closing
properties, including the exact distance on the inner half-ball. -/
theorem closing_isometry_transport_geometry
    (O : Space d ≃ₗᵢ[ℝ] Space d) (Ω D₀ : Set (Space d))
    (hΩopen : IsOpen Ω) (hopen : IsOpen D₀)
    (hcl : closure D₀ ⊆ ball 0 2)
    (hin : O ⁻¹' Ω ∩ ball 0 1 ⊆ D₀)
    (hout : D₀ ⊆ O ⁻¹' Ω ∩ ball 0 2)
    (hag : O ⁻¹' Ω ∩ ball 0 1 = D₀ ∩ ball 0 1)
    (hzero : (0 : Space d) ∈ frontier Ω) :
    let D := O '' D₀
    IsOpen D ∧ Bornology.IsBounded D ∧ closure D ⊆ ball 0 2 ∧
      Ω ∩ ball 0 1 ⊆ D ∧ D ⊆ Ω ∩ ball 0 2 ∧
      Ω ∩ ball 0 1 = D ∩ ball 0 1 ∧
      frontier Ω ∩ ball 0 1 = frontier D ∩ ball 0 1 ∧
      ∀ x ∈ ball (0 : Space d) (1 / 2),
        boundaryDistance Ω x = boundaryDistance D x := by
  have hball (t : ℝ) : O '' ball (0 : Space d) t = ball 0 t := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa [mem_ball, O.norm_map] using hq
    · intro hx
      obtain ⟨q, rfl⟩ := O.surjective x
      exact ⟨q, by simpa [mem_ball, O.norm_map] using hx, rfl⟩
  have hΩimage : O '' (O ⁻¹' Ω) = Ω := Set.image_preimage_eq Ω O.surjective
  have hImage (A B : Set (Space d)) : O '' (A ∩ B) = O '' A ∩ O '' B :=
    Set.image_inter O.injective
  have hOpen : IsOpen (O '' D₀) := O.toHomeomorph.isOpen_image.mpr hopen
  have hclosure : closure (O '' D₀) ⊆ ball 0 2 := by
    have hi := O.toHomeomorph.image_closure D₀
    change O '' closure D₀ = closure (O '' D₀) at hi
    rw [← hi, ← hball 2]
    exact Set.image_mono hcl
  have hinner : Ω ∩ ball 0 1 ⊆ O '' D₀ := by
    rw [← hΩimage, ← hball 1, ← hImage]
    exact Set.image_mono hin
  have houter : O '' D₀ ⊆ Ω ∩ ball 0 2 := by
    rw [← hΩimage, ← hball 2, ← hImage]
    exact Set.image_mono hout
  have hag' : Ω ∩ ball 0 1 = O '' D₀ ∩ ball 0 1 := by
    rw [← hΩimage, ← hball 1, ← hImage, ← hImage, hag]
  have hbounded : Bornology.IsBounded (O '' D₀) :=
    (isBounded_ball : Bornology.IsBounded (ball (0 : Space d) 2)).subset
      (fun x hx => (houter hx).2)
  have hfront := frontier_inter_ball_eq_of_local_agreement Ω (O '' D₀) 0 1 hag'
  have hzΩ : (0 : Space d) ∉ Ω := (hΩopen.frontier_eq ▸ hzero).2
  have hzD : (0 : Space d) ∉ O '' D₀ := by
    intro h
    exact hzΩ (houter h).1
  refine ⟨hOpen, hbounded, hclosure, hinner, houter, hag', hfront, ?_⟩
  intro x hx
  exact boundaryDistance_eq_of_ball_agreement Ω (O '' D₀) 0 x 1
    hzΩ hzD hag' hx

/-- The public chart constructs the physical comparison domain's geometric
properties after scale reduction and normal alignment. -/
theorem C1AlphaGraphChart.closing_physical_geometry
    {α : ℝ} {Ω : Set (Space (d + 1))} {z : Space (d + 1)}
    (hΩ : IsC1AlphaDomain α Ω) (c : C1AlphaGraphChart α Ω z)
    (hz : z ∈ frontier Ω) (R : ℝ) (hR : 0 < R)
    (h4R : 4 * R ≤ c.radius)
    (hsmall : LipschitzOnWith (1 / 32)
      (fun y : TangentPlane c.normal => R⁻¹ * c.graph (R • y)) (ball 0 4)) :
    ∃ D : Set (Space (d + 1)), IsOpen D ∧ Bornology.IsBounded D ∧
      closure D ⊆ ball z (2 * R) ∧
      Ω ∩ ball z R ⊆ D ∧ D ⊆ Ω ∩ ball z (2 * R) ∧
      Ω ∩ ball z R = D ∩ ball z R ∧
      frontier Ω ∩ ball z R = frontier D ∩ ball z R ∧
      ∀ x ∈ ball z (R / 2), boundaryDistance Ω x = boundaryDistance D x := by
  let O := closingNormalRotation c.normal
  let S : Space (d + 1) ≃ₜ Space (d + 1) :=
    (Homeomorph.smulOfNeZero R (ne_of_gt hR)).trans (Homeomorph.addLeft z)
  let Ω₀ : Set (Space (d + 1)) := S ⁻¹' Ω
  let Ωrot : Set (Space (d + 1)) := O.symm ⁻¹' Ω₀
  let g : Space (d + 1) → ℝ := fun q =>
    let p : TangentPlane c.normal × ℝ :=
      WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm (O.symm q))
    R⁻¹ * c.graph (R • p.1)
  have hg0 : g 0 = 0 := by simp [g, c.graph_zero]
  have hg : LipschitzOnWith (1 / 32) g (ball 0 4) :=
    c.closing_rotatedGraph_lipschitz R (1 / 32) hsmall
  have hside : ∀ q ∈ ball (0 : Space (d + 1)) 4, q ∈ Ωrot ↔ g q < q 0 := by
    intro q hq
    exact c.closing_rotated_mem_iff R hR h4R q hq
  let Drot := localClosingCap (closingGraphShear g)
  obtain ⟨hopen, _, hcl, hin, hout, hag, _, _⟩ :=
    closingGraphShear_cap_geometry Ωrot g hg0 hg hside
  have hΩ₀open : IsOpen Ω₀ := S.isOpen_preimage.mpr hΩ.1
  have hS0 : S (0 : Space (d + 1)) = z := by simp [S]
  have h0 : (0 : Space (d + 1)) ∈ frontier Ω₀ := by
    rw [← S.preimage_frontier]
    simpa [hS0] using hz
  obtain ⟨hopen₀, _, hcl₀, hin₀, hout₀, hag₀, _, _⟩ :=
    closing_isometry_transport_geometry O.symm Ω₀ Drot hΩ₀open
      hopen hcl hin hout hag h0
  let D₀ := O.symm '' Drot
  have hSeq : (S : Space (d + 1) → Space (d + 1)) =
      fun q => z + R • q := rfl
  have hin' : (fun q : Space (d + 1) => z + R • q) ⁻¹' Ω ∩ ball 0 1 ⊆ D₀ := by
    simpa only [← hSeq] using hin₀
  have hout' : D₀ ⊆
      (fun q : Space (d + 1) => z + R • q) ⁻¹' Ω ∩ ball 0 2 := by
    simpa only [← hSeq] using hout₀
  have hag' : (fun q : Space (d + 1) => z + R • q) ⁻¹' Ω ∩ ball 0 1 =
      D₀ ∩ ball 0 1 := by
    simpa only [← hSeq] using hag₀
  let D := (fun q : Space (d + 1) => z + R • q) '' D₀
  exact ⟨D, closing_affine_transport_geometry Ω D₀ z R hR hΩ.1
    hopen₀ hcl₀ hin' hout' hag' hz⟩

/-- A regular defining differential remains nonzero after the inverse
orthogonal and affine coordinate change. -/
theorem closing_affine_pullback_fderiv_ne_zero
    (O : Space d ≃ₗᵢ[ℝ] Space d) (R : ℝ) (hR : 0 < R)
    (z x : Space d) (ρ : Space d → ℝ)
    (hρ : DifferentiableAt ℝ ρ (O (R⁻¹ • (x - z))))
    (hne : fderiv ℝ ρ (O (R⁻¹ • (x - z))) ≠ 0) :
    fderiv ℝ (fun y => ρ (O (R⁻¹ • (y - z)))) x ≠ 0 := by
  let F : Space d → Space d := fun y => O (R⁻¹ • (y - z))
  let A : Space d →L[ℝ] Space d :=
    (O : Space d →L[ℝ] Space d).comp
      (R⁻¹ • ContinuousLinearMap.id ℝ (Space d))
  have hF : HasFDerivAt F A x := by
    exact O.hasFDerivAt.comp x
      (((hasFDerivAt_id x).sub_const z).const_smul R⁻¹)
  have hsurj : Function.Surjective A := by
    intro v
    refine ⟨R • O.symm v, ?_⟩
    simp [A, smul_smul, ne_of_gt hR]
  have hcomp := (hρ.hasFDerivAt.comp x hF).fderiv
  change fderiv ℝ (fun y => ρ (F y)) x = _ at hcomp
  rw [hcomp]
  intro heq
  apply hne
  ext v
  obtain ⟨w, rfl⟩ := hsurj v
  exact DFunLike.congr_fun heq w

/-- C¹ regularity of a local defining function survives the inverse chart map
on exactly the preimage of its normalized chart ball. -/
theorem closing_affine_pullback_contDiffOn
    (O : Space d ≃ₗᵢ[ℝ] Space d) (R : ℝ) (z : Space d)
    (ρ : Space d → ℝ)
    (hρ : ContDiffOn ℝ 1 ρ (ball 0 2)) :
    ContDiffOn ℝ 1 (fun x => ρ (O (R⁻¹ • (x - z))))
      ((fun x => O (R⁻¹ • (x - z))) ⁻¹' ball 0 2) := by
  have hF : ContDiff ℝ 1 (fun x : Space d => O (R⁻¹ • (x - z))) := by
    fun_prop
  exact hρ.comp hF.contDiffOn (fun _ hx => hx)

/-- The transported cap keeps a regular C¹ defining function at every point
of its physical boundary. -/
theorem closing_affine_pullback_frontier_regular
    (O : Space d ≃ₗᵢ[ℝ] Space d) (R : ℝ) (hR : 0 < R)
    (z : Space d) (D₀ : Set (Space d)) (ρ₀ : Space d → ℝ)
    (hcl : closure D₀ ⊆ ball 0 2)
    (hρC : ContDiffOn ℝ 1 ρ₀ (ball 0 2))
    (hreg : ∀ y ∈ frontier D₀, ρ₀ y = 0 ∧ fderiv ℝ ρ₀ y ≠ 0) :
    ∀ x ∈ frontier ((fun y : Space d => z + R • O.symm y) '' D₀),
      ρ₀ (O (R⁻¹ • (x - z))) = 0 ∧
        fderiv ℝ (fun w => ρ₀ (O (R⁻¹ • (w - z)))) x ≠ 0 := by
  let T : Space d ≃ₜ Space d := O.symm.toHomeomorph.trans
    ((Homeomorph.smulOfNeZero R (ne_of_gt hR)).trans (Homeomorph.addLeft z))
  have hT (y : Space d) : T y = z + R • O.symm y := rfl
  have hTinv (y : Space d) : O (R⁻¹ • (T y - z)) = y := by
    rw [hT]
    simp [smul_smul, ne_of_gt hR]
  intro x hx
  have hx' : x ∈ frontier (T '' D₀) := by simpa only [hT] using hx
  rw [← T.image_frontier] at hx'
  obtain ⟨y, hy, rfl⟩ := hx'
  have hyball : y ∈ ball (0 : Space d) 2 := hcl (frontier_subset_closure hy)
  have hρd : DifferentiableAt ℝ ρ₀ y :=
    ((hρC y hyball).differentiableWithinAt (by decide)).differentiableAt
      (isOpen_ball.mem_nhds hyball)
  have hspec := hreg y hy
  rw [hTinv]
  exact ⟨hspec.1, closing_affine_pullback_fderiv_ne_zero O R hR z (T y) ρ₀
    (by simpa [hTinv] using hρd) (by simpa [hTinv] using hspec.2)⟩

/-- Hölder control of a defining differential under the physical affine chart. -/
theorem closing_affine_pullback_holder
    {d : ℕ} {α : ℝ} (O : Space d ≃ₗᵢ[ℝ] Space d)
    (R : ℝ) (hR : 0 < R) (z : Space d)
    (ρ : Space d → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hρC : ContDiffOn ℝ 1 ρ (ball 0 2))
    (hρH : ∀ q ∈ ball (0 : Space d) 2, ∀ q' ∈ ball (0 : Space d) 2,
      ‖fderiv ℝ ρ q - fderiv ℝ ρ q'‖ ≤ K * dist q q' ^ α) :
    ∀ x ∈ ball z (2 * R), ∀ y ∈ ball z (2 * R),
      ‖fderiv ℝ (fun w => ρ (O (R⁻¹ • (w - z)))) x -
        fderiv ℝ (fun w => ρ (O (R⁻¹ • (w - z)))) y‖ ≤
          (K * R⁻¹ * (R⁻¹)^α) * dist x y ^ α := by
  let F : Space d → Space d := fun w => O (R⁻¹ • (w - z))
  let A : Space d →L[ℝ] Space d :=
    (O : Space d →L[ℝ] Space d).comp
      (R⁻¹ • ContinuousLinearMap.id ℝ (Space d))
  have hA : ‖A‖ ≤ R⁻¹ := by
    apply A.opNorm_le_bound (le_of_lt (inv_pos.mpr hR))
    intro v
    change ‖O (R⁻¹ • v)‖ ≤ R⁻¹ * ‖v‖
    rw [O.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have hmap (w : Space d) (hw : w ∈ ball z (2 * R)) : F w ∈ ball 0 2 := by
    have hn : ‖w - z‖ < 2 * R := by simpa [mem_ball, dist_eq_norm] using hw
    simp only [mem_ball, dist_zero_right] at *
    change ‖O (R⁻¹ • (w - z))‖ < 2
    rw [O.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have := mul_lt_mul_of_pos_left hn (inv_pos.mpr hR)
    convert this using 1; field_simp
  have hd (w : Space d) (hw : w ∈ ball z (2 * R)) :
      fderiv ℝ (fun v => ρ (F v)) w = (fderiv ℝ ρ (F w)).comp A := by
    have hρd : DifferentiableAt ℝ ρ (F w) :=
      ((hρC _ (hmap w hw)).differentiableWithinAt (by decide)).differentiableAt
        (isOpen_ball.mem_nhds (hmap w hw))
    have hFd : HasFDerivAt F A w := by
      exact O.hasFDerivAt.comp w
        (((hasFDerivAt_id w).sub_const z).const_smul R⁻¹)
    exact (hρd.hasFDerivAt.comp w hFd).fderiv
  intro x hx y hy
  change ‖fderiv ℝ (fun v => ρ (F v)) x - fderiv ℝ (fun v => ρ (F v)) y‖ ≤ _
  rw [hd x hx, hd y hy]
  have heq : (fderiv ℝ ρ (F x)).comp A - (fderiv ℝ ρ (F y)).comp A =
      (fderiv ℝ ρ (F x) - fderiv ℝ ρ (F y)).comp A := by
    ext v
    simp
  rw [heq]
  have hdist : dist (F x) (F y) = R⁻¹ * dist x y := by
    change dist (O (R⁻¹ • (x - z))) (O (R⁻¹ • (y - z))) = _
    rw [O.dist_map]
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
    have heq : (x - z) - (y - z) = x - y := by abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  calc
    _ ≤ ‖fderiv ℝ ρ (F x) - fderiv ℝ ρ (F y)‖ * ‖A‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (K * dist (F x) (F y) ^ α) * R⁻¹ := by
      exact (mul_le_mul_of_nonneg_right (hρH (F x) (hmap x hx) (F y) (hmap y hy))
        (norm_nonneg A)).trans (mul_le_mul_of_nonneg_left hA
          (mul_nonneg hK (Real.rpow_nonneg dist_nonneg α)))
    _ = (K * R⁻¹ * (R⁻¹)^α) * dist x y ^ α := by
      rw [hdist, Real.mul_rpow (inv_pos.mpr hR).le (show 0 ≤ dist x y from dist_nonneg)]
      ring
/-- The explicit physical defining function of the chart cap has a
quantitative Hölder differential on its enclosing ball. -/
theorem C1AlphaGraphChart.closing_physical_defining_holder
    {α : ℝ} {Ω : Set (Space (d + 1))} {z : Space (d + 1)}
    (c : C1AlphaGraphChart α Ω z) (hα : 0 < α) (hα1 : α ≤ 1)
    (R : ℝ) (hR : 0 < R) (h4R : 4 * R ≤ c.radius)
    (C : ℝ≥0)
    (hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (C : ℝ) * dist y y' ^ α)
    (hsmall : LipschitzOnWith (1 / 32)
      (fun y : TangentPlane c.normal => R⁻¹ * c.graph (R • y)) (ball 0 4)) :
    let O := closingNormalRotation c.normal
    let g : Space (d + 1) → ℝ := fun w =>
      let p : TangentPlane c.normal × ℝ :=
        WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm
          (O.symm w))
      R⁻¹ * c.graph (R • p.1)
    let ρ := fun x =>
      (roundedHalfBallDefining d ∘ closingGraphShear g)
        (O (R⁻¹ • (x - z)))
    ∃ A B : ℝ≥0,
      ∀ x ∈ ball z (2 * R), ∀ y ∈ ball z (2 * R),
        ‖fderiv ℝ ρ x - fderiv ℝ ρ y‖ ≤
          (((A : ℝ) + (B : ℝ) * (C : ℝ) * R ^ α) * R⁻¹ * (R⁻¹)^α) *
            dist x y ^ α := by
  let O := closingNormalRotation c.normal
  let g : Space (d + 1) → ℝ := fun w =>
    let p : TangentPlane c.normal × ℝ :=
      WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm
        (O.symm w))
    R⁻¹ * c.graph (R • p.1)
  let ρrot := roundedHalfBallDefining d ∘ closingGraphShear g
  obtain ⟨A, B, hcapH⟩ :=
    c.closing_rotatedCap_holder hα hα1 R hR h4R C hC hsmall
  have hg0 : g 0 = 0 := by simp [g, c.graph_zero]
  have hgLip : LipschitzOnWith (1 / 32) g (ball 0 4) :=
    c.closing_rotatedGraph_lipschitz R (1 / 32) hsmall
  have hgC : ContDiffOn ℝ 1 g (ball 0 4) :=
    c.closing_rotatedGraph_contDiffOn R hR h4R
  have hρC : ContDiffOn ℝ 1 ρrot (ball 0 2) :=
    (closingGraphShear_cap_regular g hg0 hgLip hgC).1
  have hK : 0 ≤ (A : ℝ) + (B : ℝ) * (C : ℝ) * R ^ α := by positivity
  refine ⟨A, B, ?_⟩
  exact closing_affine_pullback_holder O R hR z ρrot
    ((A : ℝ) + (B : ℝ) * (C : ℝ) * R ^ α) hK hρC
      (by simpa [ρrot, g, O] using hcapH)

/-- The physical defining-function modulus uses coefficients selected before
the chart and the working scale. -/
theorem closing_physical_defining_holder_uniform (d : ℕ) :
    ∃ A B : ℝ≥0, ∀ {α : ℝ} {Ω : Set (Space (d + 1))}
      {z : Space (d + 1)} (c : C1AlphaGraphChart α Ω z),
      0 < α → α ≤ 1 → ∀ (R : ℝ), 0 < R → 4 * R ≤ c.radius →
      ∀ (C : ℝ≥0),
      (∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
        ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
          ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
            (C : ℝ) * dist y y' ^ α) →
      LipschitzOnWith (1 / 32)
        (fun y : TangentPlane c.normal => R⁻¹ * c.graph (R • y)) (ball 0 4) →
      let O := closingNormalRotation c.normal
      let g : Space (d + 1) → ℝ := fun w =>
        let p : TangentPlane c.normal × ℝ :=
          WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm
            (O.symm w))
        R⁻¹ * c.graph (R • p.1)
      let ρ := fun x =>
        (roundedHalfBallDefining d ∘ closingGraphShear g)
          (O (R⁻¹ • (x - z)))
      ∀ x ∈ ball z (2 * R), ∀ y ∈ ball z (2 * R),
        ‖fderiv ℝ ρ x - fderiv ℝ ρ y‖ ≤
          (((A : ℝ) + (B : ℝ) * (C : ℝ) * R ^ α) * R⁻¹ * (R⁻¹)^α) *
            dist x y ^ α := by
  obtain ⟨A, B, hAB⟩ := closing_rotatedCap_holder_uniform d
  refine ⟨A, B, ?_⟩
  intro α Ω z c hα hα1 R hR h4R C hC hsmall
  let O := closingNormalRotation c.normal
  let g : Space (d + 1) → ℝ := fun w =>
    let p : TangentPlane c.normal × ℝ :=
      WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm
        (O.symm w))
    R⁻¹ * c.graph (R • p.1)
  let ρrot := roundedHalfBallDefining d ∘ closingGraphShear g
  have hcapH := hAB c hα hα1 R hR h4R C hC hsmall
  have hg0 : g 0 = 0 := by simp [g, c.graph_zero]
  have hgLip : LipschitzOnWith (1 / 32) g (ball 0 4) :=
    c.closing_rotatedGraph_lipschitz R (1 / 32) hsmall
  have hgC : ContDiffOn ℝ 1 g (ball 0 4) :=
    c.closing_rotatedGraph_contDiffOn R hR h4R
  have hρC : ContDiffOn ℝ 1 ρrot (ball 0 2) :=
    (closingGraphShear_cap_regular g hg0 hgLip hgC).1
  have hK : 0 ≤ (A : ℝ) + (B : ℝ) * (C : ℝ) * R ^ α := by positivity
  exact closing_affine_pullback_holder O R hR z ρrot
    ((A : ℝ) + (B : ℝ) * (C : ℝ) * R ^ α) hK hρC
      (by simpa [ρrot, g, O] using hcapH)

/-- At a public chart, the constructed physical comparison domain has a
regular C¹ defining function on an open neighborhood of its entire boundary. -/
theorem C1AlphaGraphChart.closing_physical_regular
    {α : ℝ} {Ω : Set (Space (d + 1))} {z : Space (d + 1)}
    (hΩ : IsC1AlphaDomain α Ω) (c : C1AlphaGraphChart α Ω z)
    (hz : z ∈ frontier Ω) (R : ℝ) (hR : 0 < R)
    (h4R : 4 * R ≤ c.radius)
    (hsmall : LipschitzOnWith (1 / 32)
      (fun y : TangentPlane c.normal => R⁻¹ * c.graph (R • y)) (ball 0 4)) :
    ∃ D : Set (Space (d + 1)), ∃ ρ : Space (d + 1) → ℝ,
      IsOpen D ∧ Bornology.IsBounded D ∧ closure D ⊆ ball z (2 * R) ∧
      Ω ∩ ball z R ⊆ D ∧ D ⊆ Ω ∩ ball z (2 * R) ∧
      Ω ∩ ball z R = D ∩ ball z R ∧
      (∀ x ∈ ball z (R / 2), boundaryDistance Ω x = boundaryDistance D x) ∧
      ContDiffOn ℝ 1 ρ (ball z (2 * R)) ∧
      (∀ x ∈ frontier D, ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0) ∧
      ∀ x ∈ ball z (2 * R), x ∈ D ↔ ρ x < 0 := by
  let O := closingNormalRotation c.normal
  let S : Space (d + 1) ≃ₜ Space (d + 1) :=
    (Homeomorph.smulOfNeZero R (ne_of_gt hR)).trans (Homeomorph.addLeft z)
  let Ω₀ : Set (Space (d + 1)) := S ⁻¹' Ω
  let Ωrot : Set (Space (d + 1)) := O.symm ⁻¹' Ω₀
  let g : Space (d + 1) → ℝ := fun q =>
    let p : TangentPlane c.normal × ℝ :=
      WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm (O.symm q))
    R⁻¹ * c.graph (R • p.1)
  have hg0 : g 0 = 0 := by simp [g, c.graph_zero]
  have hg : LipschitzOnWith (1 / 32) g (ball 0 4) :=
    c.closing_rotatedGraph_lipschitz R (1 / 32) hsmall
  have hgC : ContDiffOn ℝ 1 g (ball 0 4) :=
    c.closing_rotatedGraph_contDiffOn R hR h4R
  have hside : ∀ q ∈ ball (0 : Space (d + 1)) 4, q ∈ Ωrot ↔ g q < q 0 := by
    intro q hq
    exact c.closing_rotated_mem_iff R hR h4R q hq
  let Drot := localClosingCap (closingGraphShear g)
  let ρrot := roundedHalfBallDefining d ∘ closingGraphShear g
  obtain ⟨hopen, _, hcl, hin, hout, hag, _, _⟩ :=
    closingGraphShear_cap_geometry Ωrot g hg0 hg hside
  obtain ⟨hρC, hρreg⟩ := closingGraphShear_cap_regular g hg0 hg hgC
  have hΩ₀open : IsOpen Ω₀ := S.isOpen_preimage.mpr hΩ.1
  have hS0 : S (0 : Space (d + 1)) = z := by simp [S]
  have h0 : (0 : Space (d + 1)) ∈ frontier Ω₀ := by
    rw [← S.preimage_frontier]
    simpa [hS0] using hz
  obtain ⟨hopen₀, _, hcl₀, hin₀, hout₀, hag₀, _, _⟩ :=
    closing_isometry_transport_geometry O.symm Ω₀ Drot hΩ₀open
      hopen hcl hin hout hag h0
  let D₀ := O.symm '' Drot
  have hSeq : (S : Space (d + 1) → Space (d + 1)) =
      fun q => z + R • q := rfl
  have hin' : (fun q : Space (d + 1) => z + R • q) ⁻¹' Ω ∩ ball 0 1 ⊆ D₀ := by
    simpa only [← hSeq] using hin₀
  have hout' : D₀ ⊆
      (fun q : Space (d + 1) => z + R • q) ⁻¹' Ω ∩ ball 0 2 := by
    simpa only [← hSeq] using hout₀
  have hag' : (fun q : Space (d + 1) => z + R • q) ⁻¹' Ω ∩ ball 0 1 =
      D₀ ∩ ball 0 1 := by
    simpa only [← hSeq] using hag₀
  let D := (fun q : Space (d + 1) => z + R • q) '' D₀
  let ρ := fun x => ρrot (O (R⁻¹ • (x - z)))
  obtain ⟨hDopen, hDbdd, hDcl, hDin, hDout, hDag, _, hDdist⟩ :=
    closing_affine_transport_geometry Ω D₀ z R hR hΩ.1
      hopen₀ hcl₀ hin' hout' hag' hz
  have hpre : ball z (2 * R) ⊆
      (fun x => O (R⁻¹ • (x - z))) ⁻¹' ball (0 : Space (d + 1)) 2 := by
    intro x hx
    simp only [Set.mem_preimage, mem_ball, dist_zero_right]
    have hnorm : ‖x - z‖ < 2 * R := by simpa [mem_ball, dist_eq_norm] using hx
    rw [O.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc
      R⁻¹ * ‖x - z‖ < R⁻¹ * (2 * R) :=
        mul_lt_mul_of_pos_left hnorm (inv_pos.mpr hR)
      _ = 2 := by field_simp
  have hDeq : D = (fun y => z + R • O.symm y) '' Drot := by
      simp only [D, D₀, Set.image_image]
  refine ⟨D, ρ, hDopen, hDbdd, hDcl, hDin, hDout, hDag, hDdist,
    (closing_affine_pullback_contDiffOn O R z ρrot hρC).mono hpre, ?_, ?_⟩
  · rw [hDeq]
    exact closing_affine_pullback_frontier_regular O R hR z Drot ρrot
      hcl hρC hρreg
  · intro x hx
    have hq : O (R⁻¹ • (x - z)) ∈ ball (0 : Space (d + 1)) 2 := hpre hx
    have hback (y : Space (d + 1)) :
        O (R⁻¹ • ((z + R • O.symm y) - z)) = y := by
      simp [smul_smul, ne_of_gt hR]
    have hforward : z + R • O.symm (O (R⁻¹ • (x - z))) = x := by
      simp [smul_smul, ne_of_gt hR]
    rw [hDeq]
    change (x ∈ (fun y => z + R • O.symm y) '' Drot) ↔
      ρrot (O (R⁻¹ • (x - z))) < 0
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hback]
      exact hy.2
    · intro hρ
      exact ⟨O (R⁻¹ • (x - z)), ⟨hq, hρ⟩, hforward⟩


/-- Physical closing geometry and Hölder defining-function data are realized
by one and the same cap domain. -/
theorem C1AlphaGraphChart.closing_physical_buffered_holder
    {α : ℝ} {Ω : Set (Space (d + 1))} {z : Space (d + 1)}
    (hΩ : IsC1AlphaDomain α Ω) (c : C1AlphaGraphChart α Ω z)
    (hz : z ∈ frontier Ω) (hα : 0 < α) (hα1 : α ≤ 1)
    (R : ℝ) (hR : 0 < R)
    (h4R : 4 * R ≤ c.radius)
    (C : ℝ≥0)
    (hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (C : ℝ) * dist y y' ^ α)
    (hsmall : LipschitzOnWith (1 / 32)
      (fun y : TangentPlane c.normal => R⁻¹ * c.graph (R • y)) (ball 0 4)) :
    ∃ A B : ℝ≥0, ∃ D : Set (Space (d + 1)), ∃ ρ : Space (d + 1) → ℝ,
      IsOpen D ∧ Bornology.IsBounded D ∧ closure D ⊆ closedBall z (31 / 16 * R) ∧
      Ω ∩ ball z R ⊆ D ∧ D ⊆ Ω ∩ ball z (2 * R) ∧
      Ω ∩ ball z R = D ∩ ball z R ∧
      (∀ x ∈ ball z (R / 2), boundaryDistance Ω x = boundaryDistance D x) ∧
      ContDiffOn ℝ 1 ρ (ball z (2 * R)) ∧
      (∀ x ∈ ball z (2 * R), ∀ y ∈ ball z (2 * R),
        ‖fderiv ℝ ρ x - fderiv ℝ ρ y‖ ≤
          (((A : ℝ) + (B : ℝ) * (C : ℝ) * R ^ α) * R⁻¹ * (R⁻¹)^α) *
            dist x y ^ α) ∧
      (∀ x ∈ frontier D, ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0) ∧
      ∀ x ∈ ball z (2 * R), x ∈ D ↔ ρ x < 0 := by
  let O := closingNormalRotation c.normal
  let S : Space (d + 1) ≃ₜ Space (d + 1) :=
    (Homeomorph.smulOfNeZero R (ne_of_gt hR)).trans (Homeomorph.addLeft z)
  let Ω₀ : Set (Space (d + 1)) := S ⁻¹' Ω
  let Ωrot : Set (Space (d + 1)) := O.symm ⁻¹' Ω₀
  let g : Space (d + 1) → ℝ := fun q =>
    let p : TangentPlane c.normal × ℝ :=
      WithLp.ofLp ((tangentNormalIsometry c.normal c.normal_unit).symm (O.symm q))
    R⁻¹ * c.graph (R • p.1)
  have hg0 : g 0 = 0 := by simp [g, c.graph_zero]
  have hg : LipschitzOnWith (1 / 32) g (ball 0 4) :=
    c.closing_rotatedGraph_lipschitz R (1 / 32) hsmall
  have hgC : ContDiffOn ℝ 1 g (ball 0 4) :=
    c.closing_rotatedGraph_contDiffOn R hR h4R
  have hside : ∀ q ∈ ball (0 : Space (d + 1)) 4, q ∈ Ωrot ↔ g q < q 0 := by
    intro q hq
    exact c.closing_rotated_mem_iff R hR h4R q hq
  let Drot := localClosingCap (closingGraphShear g)
  let ρrot := roundedHalfBallDefining d ∘ closingGraphShear g
  obtain ⟨hopen, _, hcl, hin, hout, hag, _, _⟩ :=
    closingGraphShear_cap_geometry Ωrot g hg0 hg hside
  obtain ⟨hρC, hρreg⟩ := closingGraphShear_cap_regular g hg0 hg hgC
  have hΩ₀open : IsOpen Ω₀ := S.isOpen_preimage.mpr hΩ.1
  have hS0 : S (0 : Space (d + 1)) = z := by simp [S]
  have h0 : (0 : Space (d + 1)) ∈ frontier Ω₀ := by
    rw [← S.preimage_frontier]
    simpa [hS0] using hz
  obtain ⟨hopen₀, _, hcl₀, hin₀, hout₀, hag₀, _, _⟩ :=
    closing_isometry_transport_geometry O.symm Ω₀ Drot hΩ₀open
      hopen hcl hin hout hag h0
  let D₀ := O.symm '' Drot
  have hSeq : (S : Space (d + 1) → Space (d + 1)) =
      fun q => z + R • q := rfl
  have hin' : (fun q : Space (d + 1) => z + R • q) ⁻¹' Ω ∩ ball 0 1 ⊆ D₀ := by
    simpa only [← hSeq] using hin₀
  have hout' : D₀ ⊆
      (fun q : Space (d + 1) => z + R • q) ⁻¹' Ω ∩ ball 0 2 := by
    simpa only [← hSeq] using hout₀
  have hag' : (fun q : Space (d + 1) => z + R • q) ⁻¹' Ω ∩ ball 0 1 =
      D₀ ∩ ball 0 1 := by
    simpa only [← hSeq] using hag₀
  let D := (fun q : Space (d + 1) => z + R • q) '' D₀
  let ρ := fun x => ρrot (O (R⁻¹ • (x - z)))
  obtain ⟨A, B, hρH⟩ :=
    c.closing_physical_defining_holder hα hα1 R hR h4R C hC hsmall
  obtain ⟨hDopen, hDbdd, hDcl, hDin, hDout, hDag, _, hDdist⟩ :=
    closing_affine_transport_geometry Ω D₀ z R hR hΩ.1
      hopen₀ hcl₀ hin' hout' hag' hz
  have hpre : ball z (2 * R) ⊆
      (fun x => O (R⁻¹ • (x - z))) ⁻¹' ball (0 : Space (d + 1)) 2 := by
    intro x hx
    simp only [Set.mem_preimage, mem_ball, dist_zero_right]
    have hnorm : ‖x - z‖ < 2 * R := by simpa [mem_ball, dist_eq_norm] using hx
    rw [O.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc
      R⁻¹ * ‖x - z‖ < R⁻¹ * (2 * R) :=
        mul_lt_mul_of_pos_left hnorm (inv_pos.mpr hR)
      _ = 2 := by field_simp
  have hDeq : D = (fun y => z + R • O.symm y) '' Drot := by
      simp only [D, D₀, Set.image_image]
  have hBuffer : closure D ⊆ closedBall z (31 / 16 * R) := by
    rw [hDeq]
    exact closing_affine_cap_outer_bound O R hR z g hg0 hg
  refine ⟨A, B, D, ρ, hDopen, hDbdd, hBuffer, hDin, hDout, hDag, hDdist,
    (closing_affine_pullback_contDiffOn O R z ρrot hρC).mono hpre,
    (by simpa [ρ, ρrot, g, O] using hρH), ?_, ?_⟩
  · rw [hDeq]
    exact closing_affine_pullback_frontier_regular O R hR z Drot ρrot
      hcl hρC hρreg
  · intro x hx
    have hq : O (R⁻¹ • (x - z)) ∈ ball (0 : Space (d + 1)) 2 := hpre hx
    have hback (y : Space (d + 1)) :
        O (R⁻¹ • ((z + R • O.symm y) - z)) = y := by
      simp [smul_smul, ne_of_gt hR]
    have hforward : z + R • O.symm (O (R⁻¹ • (x - z))) = x := by
      simp [smul_smul, ne_of_gt hR]
    rw [hDeq]
    change (x ∈ (fun y => z + R • O.symm y) '' Drot) ↔
      ρrot (O (R⁻¹ • (x - z))) < 0
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hback]
      exact hy.2
    · intro hρ
      exact ⟨O (R⁻¹ • (x - z)), ⟨hq, hρ⟩, hforward⟩

/-- The physical defining function with the original outer-ball API. -/
theorem C1AlphaGraphChart.closing_physical_holder
    {α : ℝ} {Ω : Set (Space (d + 1))} {z : Space (d + 1)}
    (hΩ : IsC1AlphaDomain α Ω) (c : C1AlphaGraphChart α Ω z)
    (hz : z ∈ frontier Ω) (hα : 0 < α) (hα1 : α ≤ 1)
    (R : ℝ) (hR : 0 < R)
    (h4R : 4 * R ≤ c.radius)
    (C : ℝ≥0)
    (hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (C : ℝ) * dist y y' ^ α)
    (hsmall : LipschitzOnWith (1 / 32)
      (fun y : TangentPlane c.normal => R⁻¹ * c.graph (R • y)) (ball 0 4)) :
    ∃ A B : ℝ≥0, ∃ D : Set (Space (d + 1)), ∃ ρ : Space (d + 1) → ℝ,
      IsOpen D ∧ Bornology.IsBounded D ∧ closure D ⊆ ball z (2 * R) ∧
      Ω ∩ ball z R ⊆ D ∧ D ⊆ Ω ∩ ball z (2 * R) ∧
      Ω ∩ ball z R = D ∩ ball z R ∧
      (∀ x ∈ ball z (R / 2), boundaryDistance Ω x = boundaryDistance D x) ∧
      ContDiffOn ℝ 1 ρ (ball z (2 * R)) ∧
      (∀ x ∈ ball z (2 * R), ∀ y ∈ ball z (2 * R),
        ‖fderiv ℝ ρ x - fderiv ℝ ρ y‖ ≤
          (((A : ℝ) + (B : ℝ) * (C : ℝ) * R ^ α) * R⁻¹ * (R⁻¹)^α) *
            dist x y ^ α) ∧
      (∀ x ∈ frontier D, ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0) ∧
      ∀ x ∈ ball z (2 * R), x ∈ D ↔ ρ x < 0 := by
  obtain ⟨A, B, D, ρ, hOpen, hBdd, hBuffer, hRest⟩ :=
    c.closing_physical_buffered_holder hΩ hz hα hα1 R hR h4R C hC hsmall
  refine ⟨A, B, D, ρ, hOpen, hBdd, ?_, hRest⟩
  exact hBuffer.trans (closedBall_subset_ball (by nlinarith))

/-- A regular Hölder defining function gives local boundary charts without
any connectedness assumption. -/
theorem closing_regular_defining_boundary_atlas
    {d : ℕ} {α R K : ℝ} (hα : 0 < α) (hK : 0 ≤ K)
    (D : Set (Space d)) (z : Space d) (ρ : Space d → ℝ)
    (hcl : closure D ⊆ ball z (2 * R))
    (hC : ContDiffOn ℝ 1 ρ (ball z (2 * R)))
    (hH : ∀ x ∈ ball z (2 * R), ∀ y ∈ ball z (2 * R),
      ‖fderiv ℝ ρ x - fderiv ℝ ρ y‖ ≤ K * dist x y ^ α)
    (hreg : ∀ x ∈ frontier D, ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0)
    (hside : ∀ x ∈ ball z (2 * R), x ∈ D ↔ ρ x < 0) :
    ∀ x ∈ frontier D, ∃ r > 0,
      ContDiffOn ℝ 1 ρ (ball x r) ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
      HolderOnWith (K.toNNReal) α.toNNReal (fderiv ℝ ρ) (ball x r) ∧
      ∀ y ∈ ball x r, y ∈ D ↔ ρ y < 0 := by
  intro x hx
  have hxball := hcl (frontier_subset_closure hx)
  have hxlt : dist x z < 2 * R := hxball
  let r := 2 * R - dist x z
  have hr : 0 < r := by dsimp [r]; linarith
  have hsub : ball x r ⊆ ball z (2 * R) := by
    intro y hy
    have hy' : dist y x < r := by simpa [mem_ball] using hy
    have htri := dist_triangle y x z
    simp only [mem_ball]
    dsimp [r] at hy'
    linarith
  refine ⟨r, hr, hC.mono hsub, (hreg x hx).1, (hreg x hx).2, ?_, ?_⟩
  · intro u hu v hv
    have h := hH u (hsub hu) v (hsub hv)
    rw [edist_dist, edist_dist, Real.coe_toNNReal _ hα.le,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hK,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simpa [dist_eq_norm] using h
  · intro y hy
    exact hside y (hsub hy)
/-- Compact closure gives one atlas radius for every point of the cap boundary. -/
theorem closing_regular_defining_uniform_atlas
    {d : ℕ} {α R K : ℝ} (hα : 0 < α) (hK : 0 ≤ K)
    (D : Set (Space d)) (z : Space d) (ρ : Space d → ℝ)
    (hcompact : IsCompact (closure D))
    (hcl : closure D ⊆ ball z (2 * R))
    (hC : ContDiffOn ℝ 1 ρ (ball z (2 * R)))
    (hH : ∀ x ∈ ball z (2 * R), ∀ y ∈ ball z (2 * R),
      ‖fderiv ℝ ρ x - fderiv ℝ ρ y‖ ≤ K * dist x y ^ α)
    (hreg : ∀ x ∈ frontier D, ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0)
    (hside : ∀ x ∈ ball z (2 * R), x ∈ D ↔ ρ x < 0) :
    ∃ r > 0, ∀ x ∈ frontier D,
      ContDiffOn ℝ 1 ρ (ball x r) ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
      HolderOnWith K.toNNReal α.toNNReal (fderiv ℝ ρ) (ball x r) ∧
      ∀ y ∈ ball x r, y ∈ D ↔ ρ y < 0 := by
  obtain ⟨r, hr, hthick⟩ := hcompact.exists_thickening_subset_open isOpen_ball hcl
  refine ⟨r, hr, ?_⟩
  intro x hx
  have hsub : ball x r ⊆ ball z (2 * R) :=
    (ball_subset_thickening (frontier_subset_closure hx) r).trans hthick
  refine ⟨hC.mono hsub, (hreg x hx).1, (hreg x hx).2, ?_, ?_⟩
  · intro u hu v hv
    have h := hH u (hsub hu) v (hsub hv)
    rw [edist_dist, edist_dist, Real.coe_toNNReal _ hα.le,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hK,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simpa [dist_eq_norm] using h
  · intro y hy
    exact hside y (hsub hy)
/-- The geometric cap buffer fixes the atlas radius before the graph,
center, or boundary point is selected; compactness is unnecessary. -/
theorem closing_regular_defining_buffered_atlas
    {d : ℕ} {α R K : ℝ} (hα : 0 < α) (hK : 0 ≤ K)
    (D : Set (Space d)) (z : Space d) (ρ : Space d → ℝ)
    (hcl : closure D ⊆ closedBall z (31 / 16 * R))
    (hC : ContDiffOn ℝ 1 ρ (ball z (2 * R)))
    (hH : ∀ x ∈ ball z (2 * R), ∀ y ∈ ball z (2 * R),
      ‖fderiv ℝ ρ x - fderiv ℝ ρ y‖ ≤ K * dist x y ^ α)
    (hreg : ∀ x ∈ frontier D, ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0)
    (hside : ∀ x ∈ ball z (2 * R), x ∈ D ↔ ρ x < 0) :
    ∀ x ∈ frontier D,
      ContDiffOn ℝ 1 ρ (ball x (R / 16)) ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
      HolderOnWith K.toNNReal α.toNNReal (fderiv ℝ ρ) (ball x (R / 16)) ∧
      ∀ y ∈ ball x (R / 16), y ∈ D ↔ ρ y < 0 := by
  intro x hx
  have hsub : ball x (R / 16) ⊆ ball z (2 * R) := by
    intro y hy
    have hxz : dist x z ≤ 31 / 16 * R := hcl (frontier_subset_closure hx)
    have hyx : dist y x < R / 16 := hy
    have htri := dist_triangle y x z
    simp only [mem_ball]
    linarith
  refine ⟨hC.mono hsub, (hreg x hx).1, (hreg x hx).2, ?_, ?_⟩
  · intro u hu v hv
    have h := hH u (hsub hu) v (hsub hv)
    rw [edist_dist, edist_dist, Real.coe_toNNReal _ hα.le,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hK,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simpa [dist_eq_norm] using h
  · intro y hy
    exact hside y (hsub hy)
/-- Normalized closing with universal modulus coefficients and the explicit
atlas radius `1 / 16`, fixed before all graphs in the family. -/
theorem exists_localClosedDomain_normalized_quantitative_atlas (d : ℕ) :
    ∃ A B : ℝ≥0, ∀ (α : ℝ), 0 < α → α ≤ 1 →
      ∀ (Ω : Set (Space (d + 1))) (g : Space (d + 1) → ℝ) (C : ℝ≥0),
      g 0 = 0 → LipschitzOnWith (1 / 32) g (ball 0 4) →
      ContDiffOn ℝ 1 g (ball 0 4) →
      (∀ x ∈ ball (0 : Space (d + 1)) 4, ∀ y ∈ ball (0 : Space (d + 1)) 4,
        ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ (C : ℝ) * dist x y ^ α) →
      (∀ x ∈ ball (0 : Space (d + 1)) 4, x ∈ Ω ↔ g x < x 0) →
      ∃ D : Set (Space (d + 1)), ∃ ρ : Space (d + 1) → ℝ,
        IsOpen D ∧ Bornology.IsBounded D ∧ closure D ⊆ closedBall 0 (31 / 16) ∧
        Ω ∩ ball 0 1 ⊆ D ∧ D ⊆ Ω ∩ ball 0 2 ∧
        Ω ∩ ball 0 1 = D ∩ ball 0 1 ∧
        frontier Ω ∩ ball 0 1 = frontier D ∩ ball 0 1 ∧
        (∀ x ∈ ball (0 : Space (d + 1)) (1 / 2),
          boundaryDistance Ω x = boundaryDistance D x) ∧
        ContDiffOn ℝ 1 ρ (ball 0 2) ∧
        (∀ x ∈ ball (0 : Space (d + 1)) 2,
          ∀ y ∈ ball (0 : Space (d + 1)) 2,
            ‖fderiv ℝ ρ x - fderiv ℝ ρ y‖ ≤
              ((A : ℝ) + (B : ℝ) * (C : ℝ)) * dist x y ^ α) ∧
        (∀ x ∈ frontier D, ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0) ∧
        (∀ x ∈ ball (0 : Space (d + 1)) 2, x ∈ D ↔ ρ x < 0) ∧
        ∀ x ∈ frontier D,
          ContDiffOn ℝ 1 ρ (ball x (1 / 16)) ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
          HolderOnWith (A + B * C) α.toNNReal (fderiv ℝ ρ) (ball x (1 / 16)) ∧
          ∀ y ∈ ball x (1 / 16), y ∈ D ↔ ρ y < 0 := by
  obtain ⟨A, B, hAB⟩ := closingGraphShear_cap_holder d
  refine ⟨A, B, ?_⟩
  intro α hα hα1 Ω g C hg0 hg hgC hgH hside
  obtain ⟨hopen, hbdd, _, hin, hout, hag, hfront, hdist⟩ :=
    closingGraphShear_cap_geometry Ω g hg0 hg hside
  obtain ⟨hC, hreg⟩ := closingGraphShear_cap_regular g hg0 hg hgC
  have hcl := closingGraphShear_cap_outer_bound g hg0 hg
  refine ⟨localClosingCap (closingGraphShear g),
    roundedHalfBallDefining d ∘ closingGraphShear g,
    hopen, hbdd, hcl, hin, hout, hag, hfront, hdist, hC,
    (hAB α hα hα1 g C hg0 hg hgC hgH), hreg,
    (by intro x hx; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩), ?_⟩
  have hAtlas := closing_regular_defining_buffered_atlas (R := 1)
    (K := ((A + B * C : ℝ≥0) : ℝ)) hα (by positivity)
    (localClosingCap (closingGraphShear g)) 0
    (roundedHalfBallDefining d ∘ closingGraphShear g)
    (by simpa using hcl) (by simpa using hC)
    (by simpa using hAB α hα hα1 g C hg0 hg hgC hgH)
    hreg (by intro x hx; exact ⟨fun h => h.2, fun h => ⟨by simpa using hx, h⟩⟩)
  have hCoeff : (((A + B * C : ℝ≥0) : ℝ)).toNNReal = A + B * C := by
    apply NNReal.coe_injective
    exact Real.coe_toNNReal _ (by positivity)
  rw [hCoeff] at hAtlas
  simpa only [mul_one] using hAtlas

/-- One physical cap has all comparison geometry and a uniform C¹,α
boundary atlas; connectedness is not used. -/
theorem C1AlphaGraphChart.closing_physical_atlas
    {α : ℝ} {Ω : Set (Space (d + 1))} {z : Space (d + 1)}
    (hΩ : IsC1AlphaDomain α Ω) (c : C1AlphaGraphChart α Ω z)
    (hz : z ∈ frontier Ω) (hα : 0 < α) (hα1 : α ≤ 1)
    (R : ℝ) (hR : 0 < R) (h4R : 4 * R ≤ c.radius)
    (C : ℝ≥0)
    (hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (C : ℝ) * dist y y' ^ α)
    (hsmall : LipschitzOnWith (1 / 32)
      (fun y : TangentPlane c.normal => R⁻¹ * c.graph (R • y)) (ball 0 4)) :
    ∃ A B : ℝ≥0, ∃ D : Set (Space (d + 1)),
      ∃ ρ : Space (d + 1) → ℝ, ∃ r : ℝ,
        0 < r ∧ IsOpen D ∧ Bornology.IsBounded D ∧
        closure D ⊆ ball z (2 * R) ∧
        Ω ∩ ball z R ⊆ D ∧ D ⊆ Ω ∩ ball z (2 * R) ∧
        Ω ∩ ball z R = D ∩ ball z R ∧
        (∀ x ∈ ball z (R / 2), boundaryDistance Ω x = boundaryDistance D x) ∧
        ∀ x ∈ frontier D,
          ContDiffOn ℝ 1 ρ (ball x r) ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
          HolderOnWith
            (((A : ℝ) + (B : ℝ) * (C : ℝ) * R ^ α) *
              R⁻¹ * (R⁻¹)^α).toNNReal α.toNNReal
            (fderiv ℝ ρ) (ball x r) ∧
          ∀ y ∈ ball x r, y ∈ D ↔ ρ y < 0 := by
  obtain ⟨A, B, D, ρ, hOpen, hBdd, hCl, hIn, hOut, hAg, hDist,
    hρC, hρH, hReg, hSide⟩ :=
    c.closing_physical_holder hΩ hz hα hα1 R hR h4R C hC hsmall
  have hK : 0 ≤ (((A : ℝ) + (B : ℝ) * (C : ℝ) * R ^ α) *
      R⁻¹ * (R⁻¹)^α) := by positivity
  have hCompact : IsCompact (closure D) := by
    exact isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hBdd.closure⟩
  obtain ⟨r, hr, hAtlas⟩ := closing_regular_defining_uniform_atlas hα hK
    D z ρ hCompact hCl hρC hρH hReg hSide
  exact ⟨A, B, D, ρ, r, hr, hOpen, hBdd, hCl, hIn, hOut, hAg, hDist, hAtlas⟩

/-- The comparison cap has an explicit boundary atlas radius `R / 16`
independent of the particular chart; the derivative modulus retains its scaling. -/
theorem C1AlphaGraphChart.closing_physical_quantitative_atlas
    {α : ℝ} {Ω : Set (Space (d + 1))} {z : Space (d + 1)}
    (hΩ : IsC1AlphaDomain α Ω) (c : C1AlphaGraphChart α Ω z)
    (hz : z ∈ frontier Ω) (hα : 0 < α) (hα1 : α ≤ 1)
    (R : ℝ) (hR : 0 < R) (h4R : 4 * R ≤ c.radius)
    (C : ℝ≥0)
    (hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (C : ℝ) * dist y y' ^ α)
    (hsmall : LipschitzOnWith (1 / 32)
      (fun y : TangentPlane c.normal => R⁻¹ * c.graph (R • y)) (ball 0 4)) :
    ∃ A B : ℝ≥0, ∃ D : Set (Space (d + 1)),
      ∃ ρ : Space (d + 1) → ℝ,
        IsOpen D ∧ Bornology.IsBounded D ∧
        closure D ⊆ closedBall z (31 / 16 * R) ∧
        Ω ∩ ball z R ⊆ D ∧ D ⊆ Ω ∩ ball z (2 * R) ∧
        Ω ∩ ball z R = D ∩ ball z R ∧
        (∀ x ∈ ball z (R / 2), boundaryDistance Ω x = boundaryDistance D x) ∧
        ∀ x ∈ frontier D,
          ContDiffOn ℝ 1 ρ (ball x (R / 16)) ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
          HolderOnWith
            (((A : ℝ) + (B : ℝ) * (C : ℝ) * R ^ α) *
              R⁻¹ * (R⁻¹)^α).toNNReal α.toNNReal
            (fderiv ℝ ρ) (ball x (R / 16)) ∧
          ∀ y ∈ ball x (R / 16), y ∈ D ↔ ρ y < 0 := by
  obtain ⟨A, B, D, ρ, hOpen, hBdd, hCl, hIn, hOut, hAg, hDist,
    hρC, hρH, hReg, hSide⟩ :=
    c.closing_physical_buffered_holder hΩ hz hα hα1 R hR h4R C hC hsmall
  have hK : 0 ≤ (((A : ℝ) + (B : ℝ) * (C : ℝ) * R ^ α) *
      R⁻¹ * (R⁻¹)^α) := by positivity
  have hAtlas := closing_regular_defining_buffered_atlas hα hK
    D z ρ hCl hρC hρH hReg hSide
  exact ⟨A, B, D, ρ, hOpen, hBdd, hCl, hIn, hOut, hAg, hDist, hAtlas⟩

/-- At each point of a public C¹,α boundary, scale reduction produces a
bounded comparison cap with exact local distance agreement and a C¹,α
boundary atlas. The radius and atlas constants are retained in the output. -/
theorem exists_localClosedDomain_at_point
    {α : ℝ} {Ω : Set (Space (d + 1))}
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α) (hα1 : α ≤ 1)
    (z : Space (d + 1)) (hz : z ∈ frontier Ω) :
    ∃ R₀ > 0, ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∃ D : Set (Space (d + 1)), ∃ ρ : Space (d + 1) → ℝ,
        ∃ r : ℝ, ∃ M : ℝ≥0,
          0 < r ∧ IsOpen D ∧ Bornology.IsBounded D ∧
          closure D ⊆ ball z (2 * R) ∧
          Ω ∩ ball z R ⊆ D ∧ D ⊆ Ω ∩ ball z (2 * R) ∧
          Ω ∩ ball z R = D ∩ ball z R ∧
          (∀ x ∈ ball z (R / 2),
            boundaryDistance Ω x = boundaryDistance D x) ∧
          ∀ x ∈ frontier D,
            ContDiffOn ℝ 1 ρ (ball x r) ∧ ρ x = 0 ∧
            fderiv ℝ ρ x ≠ 0 ∧
            HolderOnWith M α.toNNReal (fderiv ℝ ρ) (ball x r) ∧
            ∀ y ∈ ball x r, y ∈ D ↔ ρ y < 0 := by
  obtain ⟨c⟩ := IsC1AlphaDomain.exists_C1AlphaGraphChart hΩ hα z hz
  obtain ⟨C, hC⟩ := c.graph_holder
  obtain ⟨R₀, hR₀, hscale⟩ :=
    c.exists_closing_scale hα (1 / 32) (by norm_num)
  refine ⟨R₀, hR₀, ?_⟩
  intro R hR hRsmall
  obtain ⟨h4R, hsmall, _⟩ := hscale R hR hRsmall
  obtain ⟨A, B, D, ρ, r, hr, hOpen, hBdd, hCl, hIn, hOut, hAg,
    hDist, hAtlas⟩ :=
    c.closing_physical_atlas hΩ hz hα hα1 R hR h4R C hC hsmall
  exact ⟨D, ρ, r,
    (((A : ℝ) + (B : ℝ) * (C : ℝ) * R ^ α) *
      R⁻¹ * (R⁻¹)^α).toNNReal,
    hr, hOpen, hBdd, hCl, hIn, hOut, hAg, hDist, hAtlas⟩

/-- A public boundary point admits closing caps at every sufficiently small
scale with an explicit outer buffer and a boundary-atlas radius `R / 16`.
The cutoff is selected before the scale, and the cap is constructed rather
than supplied as an input. -/
theorem exists_localClosedDomain_at_point_quantitative
    {α : ℝ} {Ω : Set (Space (d + 1))}
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α) (hα1 : α ≤ 1)
    (z : Space (d + 1)) (hz : z ∈ frontier Ω) :
    ∃ R₀ > 0, ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∃ D : Set (Space (d + 1)), ∃ ρ : Space (d + 1) → ℝ,
        ∃ M : ℝ≥0,
          IsOpen D ∧ Bornology.IsBounded D ∧
          closure D ⊆ closedBall z (31 / 16 * R) ∧
          Ω ∩ ball z R ⊆ D ∧ D ⊆ Ω ∩ ball z (2 * R) ∧
          Ω ∩ ball z R = D ∩ ball z R ∧
          (∀ x ∈ ball z (R / 2),
            boundaryDistance Ω x = boundaryDistance D x) ∧
          ∀ x ∈ frontier D,
            ContDiffOn ℝ 1 ρ (ball x (R / 16)) ∧ ρ x = 0 ∧
            fderiv ℝ ρ x ≠ 0 ∧
            HolderOnWith M α.toNNReal (fderiv ℝ ρ) (ball x (R / 16)) ∧
            ∀ y ∈ ball x (R / 16), y ∈ D ↔ ρ y < 0 := by
  obtain ⟨c⟩ := IsC1AlphaDomain.exists_C1AlphaGraphChart hΩ hα z hz
  obtain ⟨C, hC⟩ := c.graph_holder
  obtain ⟨R₀, hR₀, hscale⟩ :=
    c.exists_closing_scale hα (1 / 32) (by norm_num)
  refine ⟨R₀, hR₀, ?_⟩
  intro R hR hRsmall
  obtain ⟨h4R, hsmall, _⟩ := hscale R hR hRsmall
  obtain ⟨A, B, D, ρ, hOpen, hBdd, hCl, hIn, hOut, hAg,
    hDist, hAtlas⟩ :=
    c.closing_physical_quantitative_atlas hΩ hz hα hα1 R hR h4R C hC hsmall
  exact ⟨D, ρ,
    (((A : ℝ) + (B : ℝ) * (C : ℝ) * R ^ α) *
      R⁻¹ * (R⁻¹)^α).toNNReal,
    hOpen, hBdd, hCl, hIn, hOut, hAg, hDist, hAtlas⟩

/-- Subtracting the tangent plane at a moving point leaves a graph whose
derivative is uniformly small on a buffered tangent ball. This is the local
estimate needed when the center moves inside a finite boundary chart. -/
theorem C1AlphaGraphChart.moving_tangent_remainder_smallSlope
    {α : ℝ} {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z) (hα : 0 < α)
    (C : ℝ≥0)
    (hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (C : ℝ) * dist y y' ^ α)
    (y₀ : TangentPlane c.normal)
    {t : ℝ} (ht : 0 < t)
    (hbuf : ball y₀ t ⊆ ball (0 : TangentPlane c.normal) c.radius) :
    LipschitzOnWith
      ⟨(C : ℝ) * t ^ α, mul_nonneg C.coe_nonneg (Real.rpow_nonneg ht.le _)⟩
      (fun u : TangentPlane c.normal =>
        c.graph (y₀ + u) - c.graph y₀ - (fderiv ℝ c.graph y₀) u)
      (ball 0 t) := by
  let f : TangentPlane c.normal → ℝ := fun u =>
    c.graph (y₀ + u) - c.graph y₀ - (fderiv ℝ c.graph y₀) u
  have hy₀ : y₀ ∈ ball (0 : TangentPlane c.normal) c.radius := by
    apply hbuf
    simpa using (mem_ball_self ht : y₀ ∈ ball y₀ t)
  apply (convex_ball (0 : TangentPlane c.normal) t).lipschitzOnWith_of_nnNorm_fderiv_le
    (𝕜 := ℝ)
  · intro u hu
    have hu' : y₀ + u ∈ ball (0 : TangentPlane c.normal) c.radius := by
      apply hbuf
      simpa [mem_ball, dist_eq_norm, add_sub_cancel_left] using hu
    have hd : DifferentiableAt ℝ c.graph (y₀ + u) :=
      ((c.graph_contDiffOn (y₀ + u) hu').differentiableWithinAt (by decide)).differentiableAt
        (isOpen_ball.mem_nhds hu')
    have hcomp : HasFDerivAt (fun v => c.graph (y₀ + v))
        (fderiv ℝ c.graph (y₀ + u)) u :=
      (hasFDerivAt_comp_add_left y₀).2 hd.hasFDerivAt
    exact ((hcomp.sub_const (c.graph y₀)).sub
      (fderiv ℝ c.graph y₀).hasFDerivAt).differentiableAt
  · intro u hu
    have hu' : y₀ + u ∈ ball (0 : TangentPlane c.normal) c.radius := by
      apply hbuf
      simpa [mem_ball, dist_eq_norm, add_sub_cancel_left] using hu
    have hd : DifferentiableAt ℝ c.graph (y₀ + u) :=
      ((c.graph_contDiffOn (y₀ + u) hu').differentiableWithinAt (by decide)).differentiableAt
        (isOpen_ball.mem_nhds hu')
    have hf : fderiv ℝ f u = fderiv ℝ c.graph (y₀ + u) - fderiv ℝ c.graph y₀ := by
      have hcomp : HasFDerivAt (fun v => c.graph (y₀ + v))
          (fderiv ℝ c.graph (y₀ + u)) u :=
        (hasFDerivAt_comp_add_left y₀).2 hd.hasFDerivAt
      exact ((hcomp.sub_const (c.graph y₀)).sub
        (fderiv ℝ c.graph y₀).hasFDerivAt).fderiv
    rw [hf]
    have h := hC (y₀ + u) hu' y₀ hy₀
    have hdist : dist (y₀ + u) y₀ = ‖u‖ := by simp [dist_eq_norm]
    rw [hdist] at h
    have hnorm : ‖u‖ ≤ t := le_of_lt (by simpa using hu)
    exact_mod_cast h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hnorm hα.le) C.coe_nonneg)

/-- A moving boundary point in a compact atlas has a tangent graph point with
a uniform buffered tangent ball. The Taylor remainder therefore has one
modulus fixed before the target point is chosen. -/
theorem CompactBoundaryAtlas.moving_graph_remainder_bound
    {α : ℝ} {Ω K : Set (Space d)}
    (a : CompactBoundaryAtlas α Ω K) (hΩ : IsC1AlphaDomain α Ω)
    (hα : 0 < α) (x : Space d) (hx : x ∈ K)
    (hKfront : K ⊆ frontier Ω) :
    ∃ z ∈ a.centers, ∃ y₀ : TangentPlane (a.data z).chart.normal,
      x = z.val + tangentNormalMap (a.data z).chart.normal
        (y₀, (a.data z).chart.graph y₀) ∧
      ball y₀ (a.radius / 2) ⊆
        ball (0 : TangentPlane (a.data z).chart.normal) (a.data z).chart.radius ∧
      LipschitzOnWith
        ⟨(a.holder : ℝ) * (a.radius / 2) ^ α,
          mul_nonneg a.holder.coe_nonneg
            (Real.rpow_nonneg (div_nonneg a.radius_pos.le (by norm_num)) _)⟩
        (fun u : TangentPlane (a.data z).chart.normal =>
          (a.data z).chart.graph (y₀ + u) - (a.data z).chart.graph y₀ -
            (fderiv ℝ (a.data z).chart.graph y₀) u)
        (ball 0 (a.radius / 2)) ∧
      ball x a.radius ⊆ ball z.val ((a.data z).chart.radius / 2) := by
  obtain ⟨z, hz, hcover⟩ := a.covers x hx
  let c := (a.data z).chart
  obtain ⟨p, hp⟩ := tangentNormalMap_surjective c.normal c.normal_unit (x - z.val)
  rcases p with ⟨y₀, r⟩
  have hxcoord : x = z.val + tangentNormalMap c.normal (y₀, r) := by
    calc
      x = z.val + (x - z.val) := by abel
      _ = z.val + tangentNormalMap c.normal (y₀, r) := by rw [← hp]
  have hxhalf : dist x z.val < c.radius / 2 :=
    hcover (mem_ball_self a.radius_pos)
  have hb := tangentNormalMap_coordinate_bounds c.normal c.normal_unit y₀ 0 r 0
  have hdist : dist (tangentNormalMap c.normal (y₀, r))
      (tangentNormalMap c.normal (0, 0)) = dist x z.val := by
    rw [hxcoord]
    simp [tangentNormalMap_apply]
  rw [hdist] at hb
  have hy : ‖y₀‖ < c.radius / 2 := by simpa using lt_of_le_of_lt hb.1 hxhalf
  have hr : |r| < c.radius / 2 := by simpa using lt_of_le_of_lt hb.2 hxhalf
  have heq : r = c.graph y₀ := c.frontier_eq_graph_in_box hΩ.1 y₀
    (by linarith [c.radius_pos]) r (by linarith [c.radius_pos])
      (hxcoord ▸ hKfront hx)
  subst r
  have hbuf : ball y₀ (a.radius / 2) ⊆ ball (0 : TangentPlane c.normal) c.radius := by
    intro y hyball
    have hnorm : ‖y - y₀‖ < a.radius / 2 := by simpa [mem_ball, dist_eq_norm] using hyball
    let q := z.val + tangentNormalMap c.normal (y, c.graph y₀)
    have hqx : dist q x = ‖y - y₀‖ := by
      have hsub : q - x = ((y - y₀ : TangentPlane c.normal) : Space d) := by
        simp [q, hxcoord, tangentNormalMap_apply]
      rw [dist_eq_norm, hsub]
      exact Submodule.norm_coe _
    have hqball : q ∈ ball x a.radius := by
      simpa only [mem_ball, hqx] using lt_trans hnorm
        (by linarith [a.radius_pos] : a.radius / 2 < a.radius)
    have hqhalf : dist q z.val < c.radius / 2 := hcover hqball
    have hbq := tangentNormalMap_coordinate_bounds c.normal c.normal_unit y 0
      (c.graph y₀) 0
    have hqd : dist (tangentNormalMap c.normal (y, c.graph y₀))
        (tangentNormalMap c.normal (0, 0)) = dist q z.val := by
      simp [q, tangentNormalMap_apply]
    rw [hqd] at hbq
    have hyn : ‖y‖ < c.radius / 2 := by simpa using lt_of_le_of_lt hbq.1 hqhalf
    exact (ball_subset_ball (by linarith [c.radius_pos] : c.radius / 2 ≤ c.radius))
      (by simpa only [mem_ball, dist_zero_right] using hyn)
  have hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
      ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
        (a.holder : ℝ) * dist y y' ^ α := by
    intro y hy' y' hy''
    exact ((a.data z).holder_bound y hy' y' hy'').trans
      (mul_le_mul_of_nonneg_right (a.holder_le z hz) (Real.rpow_nonneg dist_nonneg _))
  refine ⟨z, hz, y₀, hxcoord, hbuf, ?_, hcover⟩
  exact c.moving_tangent_remainder_smallSlope hα a.holder hC y₀
    (half_pos a.radius_pos) hbuf

/-- The Taylor remainders at every target in a compact boundary patch obey
the same requested slope at all sufficiently small scales. -/
theorem CompactBoundaryAtlas.exists_uniform_moving_remainder_scale
    {α : ℝ} {Ω K : Set (Space d)}
    (a : CompactBoundaryAtlas α Ω K) (hΩ : IsC1AlphaDomain α Ω)
    (hα : 0 < α) (hKfront : K ⊆ frontier Ω)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ R₀ > 0, ∀ x ∈ K, ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∃ z ∈ a.centers, ∃ y₀ : TangentPlane (a.data z).chart.normal,
        x = z.val + tangentNormalMap (a.data z).chart.normal
          (y₀, (a.data z).chart.graph y₀) ∧
        LipschitzOnWith δ
          (fun u : TangentPlane (a.data z).chart.normal =>
            (a.data z).chart.graph (y₀ + u) - (a.data z).chart.graph y₀ -
              (fderiv ℝ (a.data z).chart.graph y₀) u)
          (ball 0 (4 * R)) := by
  let T := smallSlopeRadius α a.holder (a.radius / 2) δ
  obtain ⟨hT, hTcap, hTbound⟩ :=
    smallSlopeRadius_spec hα a.holder (half_pos a.radius_pos) δ hδ
  refine ⟨T / 4, by positivity, ?_⟩
  intro x hx R hR hRsmall
  obtain ⟨z, hz, y₀, hxcoord, hbuf, _⟩ :=
    a.moving_graph_remainder_bound hΩ hα x hx hKfront
  let c := (a.data z).chart
  have h4R : 0 < 4 * R := by positivity
  have h4small : 4 * R ≤ T := by dsimp [T] at *; linarith
  have hbuf' : ball y₀ (4 * R) ⊆ ball (0 : TangentPlane c.normal) c.radius :=
    (ball_subset_ball (h4small.trans hTcap)).trans hbuf
  have hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
      ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
        (a.holder : ℝ) * dist y y' ^ α := by
    intro y hy y' hy'
    exact ((a.data z).holder_bound y hy y' hy').trans
      (mul_le_mul_of_nonneg_right (a.holder_le z hz) (Real.rpow_nonneg dist_nonneg _))
  have hsmall := c.moving_tangent_remainder_smallSlope hα a.holder hC y₀ h4R hbuf'
  refine ⟨z, hz, y₀, hxcoord, ?_⟩
  exact hsmall.weaken (hTbound (4 * R) h4R h4small)

/-- The same compact-patch cutoff controls the recentered graph after
normalizing the physical scale to the four-ball used by the cap. -/
theorem CompactBoundaryAtlas.exists_uniform_moving_normalized_remainder_scale
    {α : ℝ} {Ω K : Set (Space d)}
    (a : CompactBoundaryAtlas α Ω K) (hΩ : IsC1AlphaDomain α Ω)
    (hα : 0 < α) (hKfront : K ⊆ frontier Ω)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ R₀ > 0, ∀ x ∈ K, ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∃ z ∈ a.centers, ∃ y₀ : TangentPlane (a.data z).chart.normal,
        x = z.val + tangentNormalMap (a.data z).chart.normal
          (y₀, (a.data z).chart.graph y₀) ∧
        LipschitzOnWith δ
          (fun u : TangentPlane (a.data z).chart.normal =>
            R⁻¹ * ((a.data z).chart.graph (y₀ + R • u) -
              (a.data z).chart.graph y₀ -
              (fderiv ℝ (a.data z).chart.graph y₀) (R • u)))
          (ball 0 4) := by
  obtain ⟨R₀, hR₀, hscale⟩ :=
    a.exists_uniform_moving_remainder_scale hΩ hα hKfront δ hδ
  refine ⟨R₀, hR₀, ?_⟩
  intro x hx R hR hRsmall
  obtain ⟨z, hz, y₀, hxcoord, hLip⟩ := hscale x hx R hR hRsmall
  let f : TangentPlane (a.data z).chart.normal → ℝ := fun u =>
    (a.data z).chart.graph (y₀ + u) - (a.data z).chart.graph y₀ -
      (fderiv ℝ (a.data z).chart.graph y₀) u
  refine ⟨z, hz, y₀, hxcoord, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  have hmem (w : TangentPlane (a.data z).chart.normal)
      (hw : w ∈ ball (0 : TangentPlane (a.data z).chart.normal) 4) :
      R • w ∈ ball (0 : TangentPlane (a.data z).chart.normal) (4 * R) := by
    have hn : ‖w‖ < 4 := by simpa using hw
    simpa [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      mul_comm] using mul_lt_mul_of_pos_left hn hR
  have h := hLip.dist_le_mul (R • u) (hmem u hu) (R • v) (hmem v hv)
  have hscaleDist : dist (R • u) (R • v) = R * dist u v := by
    simp [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hscaled : dist (R⁻¹ * f (R • u)) (R⁻¹ * f (R • v)) =
      R⁻¹ * dist (f (R • u)) (f (R • v)) := by
    simp [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hR)]
  change dist (R⁻¹ * f (R • u)) (R⁻¹ * f (R • v)) ≤ _
  rw [hscaled]
  change dist (f (R • u)) (f (R • v)) ≤ _ at h
  rw [hscaleDist] at h
  calc
    R⁻¹ * dist (f (R • u)) (f (R • v)) ≤
        R⁻¹ * ((δ : ℝ) * (R * dist u v)) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hR.le)
    _ = (δ : ℝ) * dist u v := by field_simp

/-- The recentered, rescaled Taylor remainder has a derivative modulus with
the same scale factor as the original chart. The affine tangent term cancels
from the difference of derivatives. -/
theorem C1AlphaGraphChart.moving_normalized_remainder_holder
    {α : ℝ} {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z) (_hα : 0 < α)
    (C : ℝ≥0)
    (hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (C : ℝ) * dist y y' ^ α)
    (y₀ : TangentPlane c.normal) (R : ℝ) (hR : 0 < R)
    (hbuf : ball y₀ (4 * R) ⊆ ball (0 : TangentPlane c.normal) c.radius) :
    let f : TangentPlane c.normal → ℝ := fun u =>
      R⁻¹ * (c.graph (y₀ + R • u) - c.graph y₀ -
        (fderiv ℝ c.graph y₀) (R • u))
    f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
      ∀ u ∈ ball (0 : TangentPlane c.normal) 4,
        ∀ v ∈ ball (0 : TangentPlane c.normal) 4,
          ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤
            (C : ℝ) * R ^ α * dist u v ^ α := by
  let f : TangentPlane c.normal → ℝ := fun u =>
    R⁻¹ * (c.graph (y₀ + R • u) - c.graph y₀ -
      (fderiv ℝ c.graph y₀) (R • u))
  have hmap (u : TangentPlane c.normal) (hu : u ∈ ball 0 4) :
      y₀ + R • u ∈ ball (0 : TangentPlane c.normal) c.radius := by
    apply hbuf
    have hn : ‖u‖ < 4 := by simpa using hu
    simpa [mem_ball, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      mul_comm] using mul_lt_mul_of_pos_left hn hR
  have hd (u : TangentPlane c.normal) (hu : u ∈ ball 0 4) :
      fderiv ℝ f u = fderiv ℝ c.graph (y₀ + R • u) -
        fderiv ℝ c.graph y₀ := by
    have hgd : DifferentiableAt ℝ c.graph (y₀ + R • u) :=
      ((c.graph_contDiffOn _ (hmap u hu)).differentiableWithinAt (by decide)).differentiableAt
        (isOpen_ball.mem_nhds (hmap u hu))
    have hinner : HasFDerivAt (fun v : TangentPlane c.normal => y₀ + R • v)
        (R • ContinuousLinearMap.id ℝ (TangentPlane c.normal)) u := by
      fun_prop
    have hlin : HasFDerivAt (fun v : TangentPlane c.normal =>
        (fderiv ℝ c.graph y₀) (R • v))
        (R • fderiv ℝ c.graph y₀) u := by
      convert (R • fderiv ℝ c.graph y₀).hasFDerivAt using 1; ext v; simp
    have hcomp := (((hgd.hasFDerivAt.comp u hinner).sub_const (c.graph y₀)).sub
      hlin).const_smul R⁻¹
    have heq := hcomp.fderiv
    change fderiv ℝ f u = _ at heq
    rw [heq]
    ext w
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply,
      _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    field_simp
    simp [map_smul, smul_eq_mul, mul_sub]
  have hzero : (0 : TangentPlane c.normal) ∈ ball 0 4 := by norm_num
  refine ⟨by simp, ?_, ?_⟩
  · rw [hd 0 hzero]
    simp
  · intro u hu v hv
    rw [hd u hu, hd v hv]
    have hdiff : (fderiv ℝ c.graph (y₀ + R • u) - fderiv ℝ c.graph y₀) -
        (fderiv ℝ c.graph (y₀ + R • v) - fderiv ℝ c.graph y₀) =
        fderiv ℝ c.graph (y₀ + R • u) - fderiv ℝ c.graph (y₀ + R • v) := by
      abel
    rw [hdiff]
    have hh := hC _ (hmap u hu) _ (hmap v hv)
    have hdist : dist (y₀ + R • u) (y₀ + R • v) = R * dist u v := by
      simp [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    rw [hdist, Real.mul_rpow hR.le (dist_nonneg : 0 ≤ dist u v)] at hh
    simpa only [mul_assoc] using hh

/-- One cutoff works for the normalized derivative modulus of the moving
Taylor graph at every target in the compact patch. -/
theorem CompactBoundaryAtlas.exists_uniform_moving_remainder_holder_scale
    {α : ℝ} {Ω K : Set (Space d)}
    (a : CompactBoundaryAtlas α Ω K) (hΩ : IsC1AlphaDomain α Ω)
    (hα : 0 < α) (hKfront : K ⊆ frontier Ω) :
    ∃ R₀ > 0, ∀ x ∈ K, ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∃ z ∈ a.centers, ∃ y₀ : TangentPlane (a.data z).chart.normal,
        x = z.val + tangentNormalMap (a.data z).chart.normal
          (y₀, (a.data z).chart.graph y₀) ∧
        let f : TangentPlane (a.data z).chart.normal → ℝ := fun u =>
          R⁻¹ * ((a.data z).chart.graph (y₀ + R • u) -
            (a.data z).chart.graph y₀ -
            (fderiv ℝ (a.data z).chart.graph y₀) (R • u))
        f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
          ∀ u ∈ ball (0 : TangentPlane (a.data z).chart.normal) 4,
            ∀ v ∈ ball (0 : TangentPlane (a.data z).chart.normal) 4,
              ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤
                (a.holder : ℝ) * R ^ α * dist u v ^ α := by
  refine ⟨a.radius / 8, div_pos a.radius_pos (by norm_num), ?_⟩
  intro x hx R hR hRsmall
  obtain ⟨z, hz, y₀, hxcoord, hbuf, _⟩ :=
    a.moving_graph_remainder_bound hΩ hα x hx hKfront
  let c := (a.data z).chart
  have h4R : 4 * R ≤ a.radius / 2 := by linarith
  have hbuf' : ball y₀ (4 * R) ⊆ ball (0 : TangentPlane c.normal) c.radius :=
    (ball_subset_ball h4R).trans hbuf
  have hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (a.holder : ℝ) * dist y y' ^ α := by
    intro y hy y' hy'
    exact ((a.data z).holder_bound y hy y' hy').trans
      (mul_le_mul_of_nonneg_right (a.holder_le z hz) (Real.rpow_nonneg dist_nonneg _))
  refine ⟨z, hz, y₀, hxcoord, ?_⟩
  exact c.moving_normalized_remainder_holder hα a.holder hC y₀ R hR hbuf'

/-- The pulled-back smooth cap retains a fixed positive gradient buffer for
every small graph shear. The constant depends only on the fixed rounded cap. -/
theorem closingGraphShear_cap_gradient_buffer (d : ℕ) :
    ∃ m : ℝ, 0 < m ∧
      ∀ (g : Space (d + 1) → ℝ) (_hg0 : g 0 = 0)
        (_hg : LipschitzOnWith (1 / 32) g (ball 0 4))
        (_hgC : ContDiffOn ℝ 1 g (ball 0 4)),
        ∀ x ∈ frontier (localClosingCap (closingGraphShear g)),
          m ≤ ‖fderiv ℝ (roundedHalfBallDefining d ∘ closingGraphShear g) x‖ := by
  obtain ⟨m, hm, hmcap⟩ := roundedHalfBall_gradient_buffer d
  refine ⟨m / 2, half_pos hm, ?_⟩
  intro g hg0 hg hgC x hx
  have h24 : ball (0 : Space (d + 1)) 2 ⊆ ball 0 4 :=
    ball_subset_ball (by norm_num)
  have hside : ∀ q ∈ ball (0 : Space (d + 1)) 4,
      q ∈ {q | g q < q 0} ↔ g q < q 0 := by intro q hq; rfl
  have hgeom := closingGraphShear_cap_geometry {q | g q < q 0} g hg0 hg hside
  have hx2 : x ∈ ball (0 : Space (d + 1)) 2 :=
    hgeom.2.2.1 (frontier_subset_closure hx)
  have hgd : DifferentiableAt ℝ g x :=
    ((hgC x (h24 hx2)).differentiableWithinAt (by decide)).differentiableAt
      (isOpen_ball.mem_nhds (h24 hx2))
  have hsmall : ∀ q ∈ ball (0 : Space (d + 1)) 2,
      ‖closingGraphShear g q - q‖ ≤ 1 / 16 := by
    intro q hq
    have h := hg.dist_le_mul q (h24 hq) 0 (mem_ball_self (by norm_num))
    have hn : ‖q‖ < 2 := by simpa using hq
    simp only [hg0, dist_zero_right, Real.norm_eq_abs] at h
    have hnorm : ‖closingGraphShear g q - q‖ = |g q| := by
      simp [closingGraphShear, sub_sub_cancel_left, norm_smul, PiLp.norm_single]
    rw [hnorm]
    norm_num at h
    linarith
  have hcont : ContinuousOn (closingGraphShear g) (ball 0 2) :=
    continuousOn_id.sub ((hg.continuousOn.mono h24).smul continuousOn_const)
  have hcap : closingGraphShear g x ∈ frontier (roundedHalfBall d) :=
    localClosingCap_frontier_image (closingGraphShear g) hcont hsmall hx
  let H := fderiv ℝ (roundedHalfBallDefining d) (closingGraphShear g x)
  let A := fderiv ℝ g x
  let e : Space (d + 1) := PiLp.single 2 (0 : Fin (d + 1)) 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hA : ‖A‖ ≤ (1 / 32 : ℝ) := by
    exact_mod_cast norm_fderiv_le_of_lipschitzOn ℝ
      (isOpen_ball.mem_nhds (h24 hx2)) hg
  have hF : fderiv ℝ (closingGraphShear g) x =
      ContinuousLinearMap.id ℝ _ - A.smulRight e :=
    ((hasFDerivAt_id x).sub (hgd.hasFDerivAt.smul_const e)).fderiv
  have hcomp : fderiv ℝ (roundedHalfBallDefining d ∘ closingGraphShear g) x =
      H.comp (ContinuousLinearMap.id ℝ _ - A.smulRight e) := by
    have hFd : DifferentiableAt ℝ (closingGraphShear g) x :=
      ((hasFDerivAt_id x).sub (hgd.hasFDerivAt.smul_const e)).differentiableAt
    rw [fderiv_comp x
      ((roundedHalfBallDefining_contDiff d).differentiable (by decide)).differentiableAt
      hFd, hF]
  have hdiff : H.comp (ContinuousLinearMap.id ℝ _ - A.smulRight e) =
      H - H.comp (A.smulRight e) := by ext v; simp
  have herror : ‖H.comp (A.smulRight e)‖ ≤ ‖H‖ / 32 := by
    calc
      ‖H.comp (A.smulRight e)‖ ≤ ‖H‖ * ‖A.smulRight e‖ := H.opNorm_comp_le _
      _ = ‖H‖ * ‖A‖ := by rw [A.norm_smulRight_apply, he, mul_one]
      _ ≤ ‖H‖ / 32 := by nlinarith [norm_nonneg H]
  have htri : ‖H‖ ≤ ‖H - H.comp (A.smulRight e)‖ +
      ‖H.comp (A.smulRight e)‖ := by
    simpa using norm_le_insert' H (H - H.comp (A.smulRight e))
  rw [hcomp, hdiff]
  have hH := hmcap _ hcap
  linarith

/-- A lower bound for a defining gradient scales by `R⁻¹` under the physical
affine coordinates of a chart. -/
theorem closing_affine_pullback_gradient_lower
    (O : Space d ≃ₗᵢ[ℝ] Space d) (R : ℝ) (hR : 0 < R)
    (z x : Space d) (ρ : Space d → ℝ)
    (hρ : DifferentiableAt ℝ ρ (O (R⁻¹ • (x - z))))
    (m : ℝ) (hm : m ≤ ‖fderiv ℝ ρ (O (R⁻¹ • (x - z)))‖) :
    m / R ≤ ‖fderiv ℝ (fun y => ρ (O (R⁻¹ • (y - z)))) x‖ := by
  let F : Space d → Space d := fun y => O (R⁻¹ • (y - z))
  let A : Space d →L[ℝ] Space d :=
    (O : Space d →L[ℝ] Space d).comp
      (R⁻¹ • ContinuousLinearMap.id ℝ (Space d))
  let B : Space d →L[ℝ] Space d :=
    R • (O.symm : Space d →L[ℝ] Space d)
  have hF : HasFDerivAt F A x := by
    exact O.hasFDerivAt.comp x
      (((hasFDerivAt_id x).sub_const z).const_smul R⁻¹)
  have hAB : A.comp B = ContinuousLinearMap.id ℝ (Space d) := by
    ext v
    simp [A, B, smul_smul, ne_of_gt hR]
  have hB : ‖B‖ ≤ R := by
    apply B.opNorm_le_bound hR.le
    intro v
    simp [B, norm_smul, O.symm.norm_map, Real.norm_eq_abs, abs_of_pos hR]
  let H := fderiv ℝ ρ (F x)
  let J := fderiv ℝ (fun y => ρ (F y)) x
  have hJ : J = H.comp A := (hρ.hasFDerivAt.comp x hF).fderiv
  have hH : H = J.comp B := by
    rw [hJ, ContinuousLinearMap.comp_assoc, hAB]
    simp
  have hnorm : ‖H‖ ≤ ‖J‖ * R := by
    calc
      ‖H‖ = ‖J.comp B‖ := by rw [hH]
      _ ≤ ‖J‖ * ‖B‖ := J.opNorm_comp_le B
      _ ≤ ‖J‖ * R := mul_le_mul_of_nonneg_left hB (norm_nonneg J)
  have hme : m ≤ ‖H‖ := hm
  apply (div_le_iff₀ hR).2
  simpa only [mul_comm] using le_trans hme hnorm

/-- Every physical affine copy of a normalized small-graph cap has the same
dimension-dependent gradient buffer after accounting for its scale. -/
theorem closingGraphShear_cap_physical_gradient_buffer (d : ℕ) :
    ∃ m : ℝ, 0 < m ∧
      ∀ (g : Space (d + 1) → ℝ) (_hg0 : g 0 = 0)
        (_hg : LipschitzOnWith (1 / 32) g (ball 0 4))
        (_hgC : ContDiffOn ℝ 1 g (ball 0 4))
        (O : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1))
        (R : ℝ) (_hR : 0 < R) (z x : Space (d + 1)),
        O (R⁻¹ • (x - z)) ∈ frontier (localClosingCap (closingGraphShear g)) →
          m / R ≤ ‖fderiv ℝ (fun y =>
            (roundedHalfBallDefining d ∘ closingGraphShear g)
              (O (R⁻¹ • (y - z)))) x‖ := by
  obtain ⟨m, hm, hbound⟩ := closingGraphShear_cap_gradient_buffer d
  refine ⟨m, hm, ?_⟩
  intro g hg0 hg hgC O R hR z x hx
  let q := O (R⁻¹ • (x - z))
  have hside : ∀ w ∈ ball (0 : Space (d + 1)) 4,
      w ∈ {w | g w < w 0} ↔ g w < w 0 := by intro w hw; rfl
  have hgeom := closingGraphShear_cap_geometry {w | g w < w 0} g hg0 hg hside
  have hq2 : q ∈ ball (0 : Space (d + 1)) 2 :=
    hgeom.2.2.1 (frontier_subset_closure hx)
  have hρC := (closingGraphShear_cap_regular g hg0 hg hgC).1
  have hρdiff : DifferentiableAt ℝ
      (roundedHalfBallDefining d ∘ closingGraphShear g) q :=
    ((hρC q hq2).differentiableWithinAt (by decide)).differentiableAt
      (isOpen_ball.mem_nhds hq2)
  exact closing_affine_pullback_gradient_lower O R hR z x
    (roundedHalfBallDefining d ∘ closingGraphShear g) hρdiff m
    (hbound g hg0 hg hgC q hx)

/-- Translation and scaling preserve the local C¹ regularity of the moving
Taylor remainder on the normalized ball. -/
theorem C1AlphaGraphChart.moving_normalized_remainder_contDiffOn
    {α : ℝ} {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z)
    (y₀ : TangentPlane c.normal) (R : ℝ) (hR : 0 < R)
    (hbuf : ball y₀ (4 * R) ⊆ ball (0 : TangentPlane c.normal) c.radius) :
    ContDiffOn ℝ 1
      (fun u : TangentPlane c.normal =>
        R⁻¹ * (c.graph (y₀ + R • u) - c.graph y₀ -
          (fderiv ℝ c.graph y₀) (R • u))) (ball 0 4) := by
  have hmap : Set.MapsTo (fun u : TangentPlane c.normal => y₀ + R • u)
      (ball 0 4) (ball 0 c.radius) := by
    intro u hu
    apply hbuf
    have hn : ‖u‖ < 4 := by simpa using hu
    simpa [mem_ball, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      mul_comm] using mul_lt_mul_of_pos_left hn hR
  have hinner : ContDiff ℝ 1
      (fun u : TangentPlane c.normal => y₀ + R • u) := by fun_prop
  have hg : ContDiffOn ℝ 1
      (fun u : TangentPlane c.normal => c.graph (y₀ + R • u)) (ball 0 4) :=
    c.graph_contDiffOn.comp hinner.contDiffOn hmap
  have hlin : ContDiffOn ℝ 1
      (fun u : TangentPlane c.normal =>
        (fderiv ℝ c.graph y₀) (R • u)) (ball 0 4) := by fun_prop
  exact ((hg.sub contDiffOn_const).sub hlin).const_smul R⁻¹

/-- The moving graph's slope bound is unchanged by normalizing its scale. -/
theorem C1AlphaGraphChart.moving_normalized_remainder_lipschitz
    {α : ℝ} {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z)
    (y₀ : TangentPlane c.normal) (R : ℝ) (hR : 0 < R) (δ : ℝ≥0)
    (hLip : LipschitzOnWith δ
      (fun u : TangentPlane c.normal =>
        c.graph (y₀ + u) - c.graph y₀ - (fderiv ℝ c.graph y₀) u)
      (ball 0 (4 * R))) :
    LipschitzOnWith δ
      (fun u : TangentPlane c.normal =>
        R⁻¹ * (c.graph (y₀ + R • u) - c.graph y₀ -
          (fderiv ℝ c.graph y₀) (R • u))) (ball 0 4) := by
  let f : TangentPlane c.normal → ℝ := fun u =>
    c.graph (y₀ + u) - c.graph y₀ - (fderiv ℝ c.graph y₀) u
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  have hmem (w : TangentPlane c.normal) (hw : w ∈ ball 0 4) :
      R • w ∈ ball (0 : TangentPlane c.normal) (4 * R) := by
    have hn : ‖w‖ < 4 := by simpa using hw
    simpa [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      mul_comm] using mul_lt_mul_of_pos_left hn hR
  have h := hLip.dist_le_mul (R • u) (hmem u hu) (R • v) (hmem v hv)
  have hscaleDist : dist (R • u) (R • v) = R * dist u v := by
    simp [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hscaled : dist (R⁻¹ * f (R • u)) (R⁻¹ * f (R • v)) =
      R⁻¹ * dist (f (R • u)) (f (R • v)) := by
    simp [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hR)]
  change dist (R⁻¹ * f (R • u)) (R⁻¹ * f (R • v)) ≤ _
  rw [hscaled]
  change dist (f (R • u)) (f (R • v)) ≤ _ at h
  rw [hscaleDist] at h
  calc
    R⁻¹ * dist (f (R • u)) (f (R • v)) ≤
        R⁻¹ * ((δ : ℝ) * (R * dist u v)) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hR.le)
    _ = (δ : ℝ) * dist u v := by field_simp

/-- A single compact-patch scale controls the C¹ regularity and derivative
modulus of the same recentered graph at every target. -/
theorem CompactBoundaryAtlas.exists_uniform_moving_remainder_regular_scale
    {α : ℝ} {Ω K : Set (Space d)}
    (a : CompactBoundaryAtlas α Ω K) (hΩ : IsC1AlphaDomain α Ω)
    (hα : 0 < α) (hKfront : K ⊆ frontier Ω) :
    ∃ R₀ > 0, ∀ x ∈ K, ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∃ z ∈ a.centers, ∃ y₀ : TangentPlane (a.data z).chart.normal,
        x = z.val + tangentNormalMap (a.data z).chart.normal
          (y₀, (a.data z).chart.graph y₀) ∧
        let f : TangentPlane (a.data z).chart.normal → ℝ := fun u =>
          R⁻¹ * ((a.data z).chart.graph (y₀ + R • u) -
            (a.data z).chart.graph y₀ -
            (fderiv ℝ (a.data z).chart.graph y₀) (R • u))
        LipschitzOnWith (1 / 32) f (ball 0 4) ∧
          ContDiffOn ℝ 1 f (ball 0 4) ∧ f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
          (∀ u ∈ ball (0 : TangentPlane (a.data z).chart.normal) 4,
            ∀ v ∈ ball (0 : TangentPlane (a.data z).chart.normal) 4,
              ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤
                (a.holder : ℝ) * R ^ α * dist u v ^ α) ∧
          ball x a.radius ⊆ ball z.val ((a.data z).chart.radius / 2) := by
  let T := smallSlopeRadius α a.holder (a.radius / 2) (1 / 32)
  obtain ⟨hT, hTcap, hTbound⟩ :=
    smallSlopeRadius_spec hα a.holder (half_pos a.radius_pos) (1 / 32) (by norm_num)
  refine ⟨T / 4, by positivity, ?_⟩
  intro x hx R hR hRsmall
  obtain ⟨z, hz, y₀, hxcoord, hbuf, _, hcover⟩ :=
    a.moving_graph_remainder_bound hΩ hα x hx hKfront
  let c := (a.data z).chart
  have h4R : 4 * R ≤ T := by dsimp [T] at *; linarith
  have hbuf' : ball y₀ (4 * R) ⊆ ball (0 : TangentPlane c.normal) c.radius :=
    (ball_subset_ball (h4R.trans hTcap)).trans hbuf
  have hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (a.holder : ℝ) * dist y y' ^ α := by
    intro y hy y' hy'
    exact ((a.data z).holder_bound y hy y' hy').trans
      (mul_le_mul_of_nonneg_right (a.holder_le z hz) (Real.rpow_nonneg dist_nonneg _))
  refine ⟨z, hz, y₀, hxcoord, ?_⟩
  have hLip := c.moving_tangent_remainder_smallSlope hα a.holder hC y₀
    (by positivity : 0 < 4 * R) hbuf'
  have hsmall : (⟨(a.holder : ℝ) * (4 * R) ^ α,
      mul_nonneg a.holder.coe_nonneg (Real.rpow_nonneg (by positivity) _)⟩ : ℝ≥0) ≤
      (1 / 32 : ℝ≥0) := by
    exact_mod_cast hTbound (4 * R) (by positivity) h4R
  have hLip' := (c.moving_normalized_remainder_lipschitz y₀ R hR _ hLip).weaken hsmall
  have hreg := c.moving_normalized_remainder_contDiffOn y₀ R hR hbuf'
  have hholder := c.moving_normalized_remainder_holder hα a.holder hC y₀ R hR hbuf'
  exact ⟨hLip', hreg, hholder.1, hholder.2.1, hholder.2.2, hcover⟩

/-- In the moving tangent coordinates of a selected chart, subtracting the
tangent plane gives the exact membership test for the original domain. The
vertical box condition is stated explicitly because the chart is local. -/
theorem C1AlphaGraphChart.moving_tangent_remainder_mem_iff
    {α : ℝ} {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z)
    (y₀ u : TangentPlane c.normal) (r R : ℝ) (hR : 0 < R)
    (hy : ‖y₀ + R • u‖ < c.radius)
    (hr : |c.graph y₀ + R * r + (fderiv ℝ c.graph y₀) (R • u)| < c.radius) :
    (z + tangentNormalMap c.normal (y₀, c.graph y₀) +
        R • tangentNormalMap c.normal (u, r) +
        ((fderiv ℝ c.graph y₀) (R • u)) • c.normal ∈ Ω ↔
      R⁻¹ * (c.graph (y₀ + R • u) - c.graph y₀ -
        (fderiv ℝ c.graph y₀) (R • u)) < r) := by
  let L : ℝ := (fderiv ℝ c.graph y₀) (R • u)
  have heq : z + tangentNormalMap c.normal (y₀, c.graph y₀) +
      R • tangentNormalMap c.normal (u, r) + L • c.normal =
      z + tangentNormalMap c.normal (y₀ + R • u, c.graph y₀ + R * r + L) := by
    simp [tangentNormalMap_apply, smul_add, smul_smul, smul_eq_mul, add_smul,
      add_assoc, add_left_comm, add_comm, L]
  rw [heq]
  have hside := c.mem_iff (y₀ + R • u) hy
    (c.graph y₀ + R * r + L) hr
  rw [hside]
  dsimp [L]
  constructor <;> intro h
  · apply (inv_mul_lt_iff₀ hR).2
    linarith
  · have h' := (inv_mul_lt_iff₀ hR).1 h
    linarith

/-- A physical half-chart ball supplies both box conditions for the moving
membership test. This lets a compact atlas use the same chart witness for
every point of a target neighborhood. -/
theorem C1AlphaGraphChart.moving_tangent_remainder_mem_iff_of_ball
    {α : ℝ} {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z)
    (y₀ u : TangentPlane c.normal) (r R : ℝ) (hR : 0 < R)
    (hw : z + tangentNormalMap c.normal (y₀, c.graph y₀) +
      R • tangentNormalMap c.normal (u, r) +
      ((fderiv ℝ c.graph y₀) (R • u)) • c.normal ∈ ball z (c.radius / 2)) :
    (z + tangentNormalMap c.normal (y₀, c.graph y₀) +
        R • tangentNormalMap c.normal (u, r) +
        ((fderiv ℝ c.graph y₀) (R • u)) • c.normal ∈ Ω ↔
      R⁻¹ * (c.graph (y₀ + R • u) - c.graph y₀ -
        (fderiv ℝ c.graph y₀) (R • u)) < r) := by
  let t := c.graph y₀ + R * r + (fderiv ℝ c.graph y₀) (R • u)
  have heq : z + tangentNormalMap c.normal (y₀, c.graph y₀) +
      R • tangentNormalMap c.normal (u, r) +
      ((fderiv ℝ c.graph y₀) (R • u)) • c.normal =
      z + tangentNormalMap c.normal (y₀ + R • u, t) := by
    simp [t, tangentNormalMap_apply, smul_add, smul_smul, smul_eq_mul,
      add_smul, add_assoc, add_left_comm, add_comm]
  have hcoord := tangentNormalMap_coordinate_bounds c.normal c.normal_unit
    (y₀ + R • u) 0 t 0
  have hd : dist (tangentNormalMap c.normal (y₀ + R • u, t))
      (tangentNormalMap c.normal (0, 0)) < c.radius / 2 := by
    have hw' : dist (z + tangentNormalMap c.normal (y₀ + R • u, t)) z <
        c.radius / 2 := by simpa only [heq, mem_ball] using hw
    have hw'' : dist (z + tangentNormalMap c.normal (y₀ + R • u, t))
        (z + tangentNormalMap c.normal (0, 0)) < c.radius / 2 := by
      simpa [tangentNormalMap_apply] using hw'
    simpa only [dist_add_left] using hw''
  have hy : ‖y₀ + R • u‖ < c.radius := by
    have h := lt_of_le_of_lt hcoord.1 hd
    simpa using lt_of_lt_of_le h (by linarith [c.radius_pos] : c.radius / 2 ≤ c.radius)
  have hr : |t| < c.radius := by
    have h := lt_of_le_of_lt hcoord.2 hd
    simpa using lt_of_lt_of_le h (by linarith [c.radius_pos] : c.radius / 2 ≤ c.radius)
  exact c.moving_tangent_remainder_mem_iff y₀ u r R hR hy (by simpa [t] using hr)

/-- The compact atlas selects one chart at each target whose entire moving
physical ball lies in the chart box. The exact membership test is therefore
uniformly available on that ball, without separate coordinate assumptions. -/
theorem CompactBoundaryAtlas.moving_tangent_remainder_mem_iff_on_ball
    {α : ℝ} {Ω K : Set (Space d)}
    (a : CompactBoundaryAtlas α Ω K) (hΩ : IsC1AlphaDomain α Ω)
    (hα : 0 < α) (hKfront : K ⊆ frontier Ω)
    (x : Space d) (hx : x ∈ K) :
    ∃ z ∈ a.centers, ∃ y₀ : TangentPlane (a.data z).chart.normal,
      x = z.val + tangentNormalMap (a.data z).chart.normal
        (y₀, (a.data z).chart.graph y₀) ∧
      ∀ (R : ℝ), 0 < R →
        ∀ (u : TangentPlane (a.data z).chart.normal) (r : ℝ),
          x + R • tangentNormalMap (a.data z).chart.normal (u, r) +
            ((fderiv ℝ (a.data z).chart.graph y₀) (R • u)) •
              (a.data z).chart.normal ∈ ball x a.radius →
          (x + R • tangentNormalMap (a.data z).chart.normal (u, r) +
              ((fderiv ℝ (a.data z).chart.graph y₀) (R • u)) •
                (a.data z).chart.normal ∈ Ω ↔
            R⁻¹ * ((a.data z).chart.graph (y₀ + R • u) -
              (a.data z).chart.graph y₀ -
              (fderiv ℝ (a.data z).chart.graph y₀) (R • u)) < r) := by
  obtain ⟨z, hz, y₀, hcoord, _, _, hcover⟩ :=
    a.moving_graph_remainder_bound hΩ hα x hx hKfront
  refine ⟨z, hz, y₀, hcoord, ?_⟩
  intro R hR u r hw
  have hbox : z.val + tangentNormalMap (a.data z).chart.normal
      (y₀, (a.data z).chart.graph y₀) +
      R • tangentNormalMap (a.data z).chart.normal (u, r) +
      ((fderiv ℝ (a.data z).chart.graph y₀) (R • u)) •
        (a.data z).chart.normal ∈ ball z.val ((a.data z).chart.radius / 2) := by
    rw [← hcoord]
    exact hcover hw
  simpa only [hcoord] using
    (a.data z).chart.moving_tangent_remainder_mem_iff_of_ball y₀ u r R hR hbox

/-- One chart witness supplies the normalized small graph, its derivative
modulus, and the exact physical-ball domain test at a moving target. -/
theorem CompactBoundaryAtlas.exists_uniform_moving_cap_input_scale
    {α : ℝ} {Ω K : Set (Space d)}
    (a : CompactBoundaryAtlas α Ω K) (hΩ : IsC1AlphaDomain α Ω)
    (hα : 0 < α) (hKfront : K ⊆ frontier Ω) :
    ∃ R₀ > 0, ∀ x ∈ K, ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∃ z ∈ a.centers, ∃ y₀ : TangentPlane (a.data z).chart.normal,
        x = z.val + tangentNormalMap (a.data z).chart.normal
          (y₀, (a.data z).chart.graph y₀) ∧
        let f : TangentPlane (a.data z).chart.normal → ℝ := fun u =>
          R⁻¹ * ((a.data z).chart.graph (y₀ + R • u) -
            (a.data z).chart.graph y₀ -
            (fderiv ℝ (a.data z).chart.graph y₀) (R • u))
        LipschitzOnWith (1 / 32) f (ball 0 4) ∧
          ContDiffOn ℝ 1 f (ball 0 4) ∧ f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
          (∀ u ∈ ball (0 : TangentPlane (a.data z).chart.normal) 4,
            ∀ v ∈ ball (0 : TangentPlane (a.data z).chart.normal) 4,
              ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤
                (a.holder : ℝ) * R ^ α * dist u v ^ α) ∧
          ∀ (u : TangentPlane (a.data z).chart.normal) (r : ℝ),
            x + R • tangentNormalMap (a.data z).chart.normal (u, r) +
              ((fderiv ℝ (a.data z).chart.graph y₀) (R • u)) •
                (a.data z).chart.normal ∈ ball x a.radius →
            (x + R • tangentNormalMap (a.data z).chart.normal (u, r) +
                ((fderiv ℝ (a.data z).chart.graph y₀) (R • u)) •
                  (a.data z).chart.normal ∈ Ω ↔ f u < r) := by
  obtain ⟨R₀, hR₀, hscale⟩ :=
    a.exists_uniform_moving_remainder_regular_scale hΩ hα hKfront
  refine ⟨R₀, hR₀, ?_⟩
  intro x hx R hR hRsmall
  obtain ⟨z, hz, y₀, hcoord, hLip, hreg, hzero, hderiv, hholder, hcover⟩ :=
    hscale x hx R hR hRsmall
  refine ⟨z, hz, y₀, hcoord, hLip, hreg, hzero, hderiv, hholder, ?_⟩
  intro u r hw
  have hbox : z.val + tangentNormalMap (a.data z).chart.normal
      (y₀, (a.data z).chart.graph y₀) +
      R • tangentNormalMap (a.data z).chart.normal (u, r) +
      ((fderiv ℝ (a.data z).chart.graph y₀) (R • u)) •
        (a.data z).chart.normal ∈ ball z.val ((a.data z).chart.radius / 2) := by
    rw [← hcoord]
    exact hcover hw
  simpa only [hcoord] using
    (a.data z).chart.moving_tangent_remainder_mem_iff_of_ball y₀ u r R hR hbox

/-- Restrict a C¹,α graph chart without changing its graph or normal. -/
def C1AlphaGraphChart.restrictRadius
    {α : ℝ} {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z) (r : ℝ)
    (hr : 0 < r) (hle : r ≤ c.radius) : C1AlphaGraphChart α Ω z where
  toLipschitzGraphChart := c.toLipschitzGraphChart.restrictRadius r hr hle
  graph_holder := by
    obtain ⟨C, hC⟩ := c.graph_holder
    exact ⟨C, fun y hy y' hy' =>
      hC y ((ball_subset_ball hle) hy) y' ((ball_subset_ball hle) hy')⟩

/-- At every public boundary point one can choose a chart whose entire graph
box has arbitrarily small slope. The selected derivative bound is quantitative
and can be carried into a finite compact-patch atlas. -/
theorem IsC1AlphaDomain.exists_smallSlopeBoundaryChartData
    {α : ℝ} {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω)
    (hα : 0 < α) (z : Space d) (hz : z ∈ frontier Ω)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ b : BoundaryChartData α Ω z,
      b.lipschitz ≤ δ ∧ b.derivative ≤ δ := by
  obtain ⟨c⟩ := IsC1AlphaDomain.exists_C1AlphaGraphChart hΩ hα z hz
  obtain ⟨C, hC⟩ := c.graph_holder
  let r := smallSlopeRadius α C c.radius δ
  obtain ⟨hr, hle, hbound⟩ := smallSlopeRadius_spec hα C c.radius_pos δ hδ
  let c' := c.restrictRadius r hr hle
  let L : ℝ≥0 := ⟨(C : ℝ) * r ^ α,
    mul_nonneg C.coe_nonneg (Real.rpow_nonneg hr.le _)⟩
  have hL : L ≤ δ := by
    exact_mod_cast hbound r hr le_rfl
  have hLip : LipschitzOnWith L c'.graph (ball 0 c'.radius) := by
    exact c.graph_smallSlope hα C hC hr hle
  have hDeriv : ∀ y ∈ ball (0 : TangentPlane c'.normal) c'.radius,
      ‖fderiv ℝ c'.graph y‖ ≤ (L : ℝ) := by
    intro y hy
    exact c.graph_derivative_small hα C hC hle hy
  refine ⟨{
    chart := c'
    holder := C
    holder_bound := fun y hy y' hy' =>
      hC y ((ball_subset_ball hle) hy) y' ((ball_subset_ball hle) hy')
    lipschitz := L
    lipschitz_bound := hLip
    derivative := L
    derivative_bound := hDeriv
  }, hL, hL⟩

/-- A compact public boundary patch has a finite atlas whose chart graphs
all have the same arbitrarily small slope and derivative bound. -/
theorem compactBoundary_uniformSmallSlopeCharts
    {α : ℝ} {Ω K : Set (Space d)}
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (hK : IsCompact K) (hKfront : K ⊆ frontier Ω)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ a : CompactBoundaryAtlas α Ω K,
      a.lipschitz ≤ δ ∧ a.derivative ≤ δ := by
  let F : ∀ z : frontier Ω, BoundaryChartData α Ω z.val := fun z =>
    Classical.choose
      (IsC1AlphaDomain.exists_smallSlopeBoundaryChartData hΩ hα z.val z.property δ hδ)
  have hF (z : frontier Ω) :
      (F z).lipschitz ≤ δ ∧ (F z).derivative ≤ δ :=
    Classical.choose_spec
      (IsC1AlphaDomain.exists_smallSlopeBoundaryChartData hΩ hα z.val z.property δ hδ)
  let U : frontier Ω → Set (Space d) := fun z =>
    ball z.val ((F z).chart.radius / 2)
  have hcover : K ⊆ ⋃ z, U z := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hKfront hx⟩,
      mem_ball_self (half_pos (F ⟨x, hKfront hx⟩).chart.radius_pos)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  let V : {z // z ∈ t} → Set (Space d) := fun z => U z.val
  have hVcover : K ⊆ ⋃ z, V z := by
    intro x hx
    rcases mem_iUnion₂.mp (ht hx) with ⟨z, hz, hxz⟩
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hxz⟩
  obtain ⟨r, hr, hrcover⟩ :=
    lebesgue_number_lemma_of_metric hK (fun z => isOpen_ball) hVcover
  let a : CompactBoundaryAtlas α Ω K := {
    centers := t
    data := F
    radius := r
    radius_pos := hr
    holder := t.sup (fun z => (F z).holder)
    lipschitz := t.sup (fun z => (F z).lipschitz)
    derivative := t.sup (fun z => (F z).derivative)
    holder_le := fun z hz => Finset.le_sup (f := fun w => (F w).holder) hz
    lipschitz_le := fun z hz => Finset.le_sup (f := fun w => (F w).lipschitz) hz
    derivative_le := fun z hz => Finset.le_sup (f := fun w => (F w).derivative) hz
    covers := by
      intro x hx
      obtain ⟨z, hzball⟩ := hrcover x hx
      exact ⟨z.val, z.property, hzball⟩
  }
  refine ⟨a, ?_, ?_⟩
  · exact Finset.sup_le (fun z hz => (hF z).1)
  · exact Finset.sup_le (fun z hz => (hF z).2)

/-- The original chart normal remains orthogonal when the graph is recentered
at another boundary point; exact membership holds throughout the chart ball. -/
theorem C1AlphaGraphChart.moving_orthogonal_mem_iff_of_ball
    {α : ℝ} {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z)
    (y₀ u : TangentPlane c.normal) (r R : ℝ) (hR : 0 < R)
    (hw : z + tangentNormalMap c.normal (y₀, c.graph y₀) +
      R • tangentNormalMap c.normal (u, r) ∈ ball z (c.radius / 2)) :
    (z + tangentNormalMap c.normal (y₀, c.graph y₀) +
        R • tangentNormalMap c.normal (u, r) ∈ Ω ↔
      R⁻¹ * (c.graph (y₀ + R • u) - c.graph y₀) < r) := by
  let t := c.graph y₀ + R * r
  have heq : z + tangentNormalMap c.normal (y₀, c.graph y₀) +
      R • tangentNormalMap c.normal (u, r) =
      z + tangentNormalMap c.normal (y₀ + R • u, t) := by
    simp [t, tangentNormalMap_apply, smul_add, smul_smul,
      add_smul, add_assoc, add_left_comm, add_comm]
  have hcoord := tangentNormalMap_coordinate_bounds c.normal c.normal_unit
    (y₀ + R • u) 0 t 0
  have hd : dist (tangentNormalMap c.normal (y₀ + R • u, t))
      (tangentNormalMap c.normal (0, 0)) < c.radius / 2 := by
    have hw' : dist (z + tangentNormalMap c.normal (y₀ + R • u, t)) z <
        c.radius / 2 := by simpa only [heq, mem_ball] using hw
    have hw'' : dist (z + tangentNormalMap c.normal (y₀ + R • u, t))
        (z + tangentNormalMap c.normal (0, 0)) < c.radius / 2 := by
      simpa [tangentNormalMap_apply] using hw'
    simpa only [dist_add_left] using hw''
  have hy : ‖y₀ + R • u‖ < c.radius := by
    have h := lt_of_le_of_lt hcoord.1 hd
    simpa using lt_of_lt_of_le h (by linarith [c.radius_pos] : c.radius / 2 ≤ c.radius)
  have hr : |t| < c.radius := by
    have h := lt_of_le_of_lt hcoord.2 hd
    simpa using lt_of_lt_of_le h (by linarith [c.radius_pos] : c.radius / 2 ≤ c.radius)
  rw [heq, c.mem_iff (y₀ + R • u) hy t hr]
  constructor
  · intro h
    have hsub : c.graph (y₀ + R • u) - c.graph y₀ < R * r :=
      sub_lt_iff_lt_add.mpr (by simpa [t, add_comm] using h)
    have h' := mul_lt_mul_of_pos_left hsub (inv_pos.mpr hR)
    simpa [← mul_sub, ne_of_gt hR] using h'
  · intro h
    have h' := mul_lt_mul_of_pos_left h hR
    have hsub : c.graph (y₀ + R • u) - c.graph y₀ < R * r := by
      simpa [← mul_sub, ne_of_gt hR] using h'
    simpa [t, add_comm] using (sub_lt_iff_lt_add.mp hsub)

/-- The recentered graph in the original orthogonal normal coordinates is C¹
on the normalized four-ball. -/
theorem C1AlphaGraphChart.moving_orthogonal_graph_contDiffOn
    {α : ℝ} {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z)
    (y₀ : TangentPlane c.normal) (R : ℝ) (hR : 0 < R)
    (hbuf : ball y₀ (4 * R) ⊆ ball (0 : TangentPlane c.normal) c.radius) :
    ContDiffOn ℝ 1
      (fun u : TangentPlane c.normal =>
        R⁻¹ * (c.graph (y₀ + R • u) - c.graph y₀)) (ball 0 4) := by
  have hmap : Set.MapsTo (fun u : TangentPlane c.normal => y₀ + R • u)
      (ball 0 4) (ball 0 c.radius) := by
    intro u hu
    apply hbuf
    have hn : ‖u‖ < 4 := by simpa using hu
    simpa [mem_ball, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      mul_comm] using mul_lt_mul_of_pos_left hn hR
  have hinner : ContDiff ℝ 1
      (fun u : TangentPlane c.normal => y₀ + R • u) := by fun_prop
  have hg : ContDiffOn ℝ 1
      (fun u : TangentPlane c.normal => c.graph (y₀ + R • u)) (ball 0 4) :=
    c.graph_contDiffOn.comp hinner.contDiffOn hmap
  exact (hg.sub contDiffOn_const).const_smul R⁻¹

/-- The recentered orthogonal graph retains the scale-correct derivative
Hölder coefficient; subtracting its value does not change derivatives. -/
theorem C1AlphaGraphChart.moving_orthogonal_graph_holder
    {α : ℝ} {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z) (_hα : 0 < α)
    (C : ℝ≥0)
    (hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (C : ℝ) * dist y y' ^ α)
    (y₀ : TangentPlane c.normal) (R : ℝ) (hR : 0 < R)
    (hbuf : ball y₀ (4 * R) ⊆ ball (0 : TangentPlane c.normal) c.radius) :
    ∀ u ∈ ball (0 : TangentPlane c.normal) 4,
      ∀ v ∈ ball (0 : TangentPlane c.normal) 4,
        ‖fderiv ℝ (fun w : TangentPlane c.normal =>
          R⁻¹ * (c.graph (y₀ + R • w) - c.graph y₀)) u -
          fderiv ℝ (fun w : TangentPlane c.normal =>
          R⁻¹ * (c.graph (y₀ + R • w) - c.graph y₀)) v‖ ≤
          (C : ℝ) * R ^ α * dist u v ^ α := by
  let f : TangentPlane c.normal → ℝ := fun u =>
    R⁻¹ * (c.graph (y₀ + R • u) - c.graph y₀)
  have hmap (u : TangentPlane c.normal) (hu : u ∈ ball 0 4) :
      y₀ + R • u ∈ ball (0 : TangentPlane c.normal) c.radius := by
    apply hbuf
    have hn : ‖u‖ < 4 := by simpa using hu
    simpa [mem_ball, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      mul_comm] using mul_lt_mul_of_pos_left hn hR
  have hd (u : TangentPlane c.normal) (hu : u ∈ ball 0 4) :
      fderiv ℝ f u = fderiv ℝ c.graph (y₀ + R • u) := by
    have hgd : DifferentiableAt ℝ c.graph (y₀ + R • u) :=
      ((c.graph_contDiffOn _ (hmap u hu)).differentiableWithinAt (by decide)).differentiableAt
        (isOpen_ball.mem_nhds (hmap u hu))
    have hinner : HasFDerivAt (fun v : TangentPlane c.normal => y₀ + R • v)
        (R • ContinuousLinearMap.id ℝ (TangentPlane c.normal)) u := by fun_prop
    have hcomp := ((hgd.hasFDerivAt.comp u hinner).sub_const (c.graph y₀)).const_smul R⁻¹
    have heq := hcomp.fderiv
    change fderiv ℝ f u = _ at heq
    rw [heq]
    ext w
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    field_simp
    simp [map_smul, smul_eq_mul]
  intro u hu v hv
  change ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤ _
  rw [hd u hu, hd v hv]
  have hh := hC _ (hmap u hu) _ (hmap v hv)
  have hdist : dist (y₀ + R • u) (y₀ + R • v) = R * dist u v := by
    simp [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  rw [hdist, Real.mul_rpow hR.le (dist_nonneg : 0 ≤ dist u v)] at hh
  simpa only [mul_assoc] using hh

/-- In a uniformly small-slope atlas, recentering at any target retains the
cap's slope threshold in orthogonal coordinates of the selected chart. -/
theorem CompactBoundaryAtlas.exists_uniform_recentered_graph_lipschitz
    {α : ℝ} {Ω K : Set (Space d)}
    (a : CompactBoundaryAtlas α Ω K) (hΩ : IsC1AlphaDomain α Ω)
    (hα : 0 < α) (hKfront : K ⊆ frontier Ω)
    (ha : a.lipschitz ≤ 1 / 32) :
    ∃ R₀ > 0, ∀ x ∈ K, ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∃ z ∈ a.centers, ∃ y₀ : TangentPlane (a.data z).chart.normal,
        x = z.val + tangentNormalMap (a.data z).chart.normal
          (y₀, (a.data z).chart.graph y₀) ∧
        LipschitzOnWith (1 / 32)
          (fun u : TangentPlane (a.data z).chart.normal =>
            R⁻¹ * ((a.data z).chart.graph (y₀ + R • u) -
              (a.data z).chart.graph y₀)) (ball 0 4) ∧
        ContDiffOn ℝ 1
          (fun u : TangentPlane (a.data z).chart.normal =>
            R⁻¹ * ((a.data z).chart.graph (y₀ + R • u) -
              (a.data z).chart.graph y₀)) (ball 0 4) ∧
        R⁻¹ * ((a.data z).chart.graph (y₀ + R • (0 : TangentPlane (a.data z).chart.normal)) -
          (a.data z).chart.graph y₀) = 0 ∧
        (∀ u ∈ ball (0 : TangentPlane (a.data z).chart.normal) 4,
          ∀ v ∈ ball (0 : TangentPlane (a.data z).chart.normal) 4,
            ‖fderiv ℝ (fun w : TangentPlane (a.data z).chart.normal =>
              R⁻¹ * ((a.data z).chart.graph (y₀ + R • w) -
                (a.data z).chart.graph y₀)) u -
              fderiv ℝ (fun w : TangentPlane (a.data z).chart.normal =>
              R⁻¹ * ((a.data z).chart.graph (y₀ + R • w) -
                (a.data z).chart.graph y₀)) v‖ ≤
                (a.holder : ℝ) * R ^ α * dist u v ^ α) ∧
        ∀ (u : TangentPlane (a.data z).chart.normal) (r : ℝ),
          x + R • tangentNormalMap (a.data z).chart.normal (u, r) ∈ ball x a.radius →
          (x + R • tangentNormalMap (a.data z).chart.normal (u, r) ∈ Ω ↔
            R⁻¹ * ((a.data z).chart.graph (y₀ + R • u) -
              (a.data z).chart.graph y₀) < r) := by
  refine ⟨a.radius / 8, div_pos a.radius_pos (by norm_num), ?_⟩
  intro x hx R hR hRsmall
  obtain ⟨z, hz, y₀, hxcoord, hbuf, _, hcover⟩ :=
    a.moving_graph_remainder_bound hΩ hα x hx hKfront
  let c := (a.data z).chart
  have h4R : 4 * R ≤ a.radius / 2 := by linarith
  have hmem (u : TangentPlane c.normal)
      (hu : u ∈ ball (0 : TangentPlane c.normal) 4) :
      y₀ + R • u ∈ ball (0 : TangentPlane c.normal) c.radius := by
    apply hbuf
    have hn : ‖u‖ < 4 := by simpa using hu
    have hsmul : ‖R • u‖ < 4 * R := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      nlinarith
    have hdist : dist (y₀ + R • u) y₀ = ‖R • u‖ := by simp [dist_eq_norm]
    simpa only [mem_ball, hdist] using lt_of_lt_of_le hsmul h4R
  have hLip : LipschitzOnWith (1 / 32) c.graph (ball 0 c.radius) :=
    ((a.data z).lipschitz_bound).weaken
      (((a.lipschitz_le z hz).trans ha))
  have hbuf' : ball y₀ (4 * R) ⊆ ball (0 : TangentPlane c.normal) c.radius :=
    (ball_subset_ball h4R).trans hbuf
  have hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (a.holder : ℝ) * dist y y' ^ α := by
    intro y hy y' hy'
    exact ((a.data z).holder_bound y hy y' hy').trans
      (mul_le_mul_of_nonneg_right (a.holder_le z hz) (Real.rpow_nonneg dist_nonneg _))
  refine ⟨z, hz, y₀, hxcoord, ?_, ?_, ?_, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have h := hLip.dist_le_mul (y₀ + R • u) (hmem u hu)
      (y₀ + R • v) (hmem v hv)
    have hdist : dist (y₀ + R • u) (y₀ + R • v) = R * dist u v := by
      simp [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    have hscaled : dist (R⁻¹ * (c.graph (y₀ + R • u) - c.graph y₀))
        (R⁻¹ * (c.graph (y₀ + R • v) - c.graph y₀)) =
        R⁻¹ * dist (c.graph (y₀ + R • u)) (c.graph (y₀ + R • v)) := by
      simp [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hR)]
    rw [hscaled, hdist] at *
    norm_num at h
    have hdist0 : dist (R • u) (R • v) = R * dist u v := by
      simp [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    rw [hdist0] at h
    calc
      R⁻¹ * dist (c.graph (y₀ + R • u)) (c.graph (y₀ + R • v)) ≤
          R⁻¹ * ((1 / 32) * (R * dist u v)) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hR.le)
      _ = (1 / 32) * dist u v := by field_simp
  · exact c.moving_orthogonal_graph_contDiffOn y₀ R hR hbuf'
  · simp
  · exact c.moving_orthogonal_graph_holder hα a.holder hC y₀ R hR hbuf'
  · intro u r hw
    have hbox : z.val + tangentNormalMap c.normal (y₀, c.graph y₀) +
        R • tangentNormalMap c.normal (u, r) ∈ ball z.val (c.radius / 2) := by
      rw [← hxcoord]
      exact hcover hw
    simpa only [hxcoord] using
      c.moving_orthogonal_mem_iff_of_ball y₀ u r R hR hbox

/-- Lifting a recentered tangent graph through a norm-one linear projection
preserves exactly the analytic input required by the normalized cap. -/
theorem closing_linear_lift_cap_input
    {α : ℝ} (ν : Space (d + 1))
    (P : Space (d + 1) →L[ℝ] TangentPlane ν) (hP : ‖P‖ ≤ 1)
    (f : TangentPlane ν → ℝ) (C : ℝ) (hCnonneg : 0 ≤ C) (hα : 0 ≤ α)
    (hLip : LipschitzOnWith (1 / 32) f (ball 0 4))
    (hC : ContDiffOn ℝ 1 f (ball 0 4))
    (hH : ∀ u ∈ ball (0 : TangentPlane ν) 4,
      ∀ v ∈ ball (0 : TangentPlane ν) 4,
        ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤
          C * dist u v ^ α) :
    LipschitzOnWith (1 / 32) (f ∘ P) (ball 0 4) ∧
      ContDiffOn ℝ 1 (f ∘ P) (ball 0 4) ∧
      ∀ q ∈ ball (0 : Space (d + 1)) 4,
        ∀ q' ∈ ball (0 : Space (d + 1)) 4,
          ‖fderiv ℝ (f ∘ P) q - fderiv ℝ (f ∘ P) q'‖ ≤
            C * dist q q' ^ α := by
  have hmap (q : Space (d + 1)) (hq : q ∈ ball 0 4) :
      P q ∈ ball (0 : TangentPlane ν) 4 := by
    have hn : ‖P q‖ ≤ ‖q‖ := by
      calc
        ‖P q‖ ≤ ‖P‖ * ‖q‖ := P.le_opNorm q
        _ ≤ ‖q‖ := by nlinarith [norm_nonneg q]
    exact (by simpa using hn.trans_lt (by simpa using hq : ‖q‖ < 4))
  have hdist (q q' : Space (d + 1)) : dist (P q) (P q') ≤ dist q q' := by
    calc
      dist (P q) (P q') ≤ ‖P‖ * dist q q' := by
        simpa [dist_eq_norm, map_sub] using P.le_opNorm (q - q')
      _ ≤ dist q q' := by nlinarith [(dist_nonneg : 0 ≤ dist q q')]
  have hLiftLip : LipschitzOnWith (1 / 32) (f ∘ P) (ball 0 4) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro q hq q' hq'
    exact (hLip.dist_le_mul (P q) (hmap q hq) (P q') (hmap q' hq')).trans
      (mul_le_mul_of_nonneg_left (hdist q q') (by norm_num))
  have hLiftC : ContDiffOn ℝ 1 (f ∘ P) (ball 0 4) :=
    hC.comp P.contDiff.contDiffOn (fun q hq => hmap q hq)
  refine ⟨hLiftLip, hLiftC, ?_⟩
  have hd (q : Space (d + 1)) (hq : q ∈ ball 0 4) :
      fderiv ℝ (f ∘ P) q = (fderiv ℝ f (P q)).comp P := by
    have hf : DifferentiableAt ℝ f (P q) :=
      ((hC _ (hmap q hq)).differentiableWithinAt (by decide)).differentiableAt
        (isOpen_ball.mem_nhds (hmap q hq))
    exact (hf.hasFDerivAt.comp q P.hasFDerivAt).fderiv
  intro q hq q' hq'
  rw [hd q hq, hd q' hq']
  have heq : (fderiv ℝ f (P q)).comp P - (fderiv ℝ f (P q')).comp P =
      (fderiv ℝ f (P q) - fderiv ℝ f (P q')).comp P := by
    ext v
    simp
  rw [heq]
  calc
    _ ≤ ‖fderiv ℝ f (P q) - fderiv ℝ f (P q')‖ * ‖P‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ((C : ℝ) * dist (P q) (P q') ^ α) * 1 := by
      apply mul_le_mul (hH (P q) (hmap q hq) (P q') (hmap q' hq')) hP
      · exact norm_nonneg P
      · exact mul_nonneg hCnonneg (Real.rpow_nonneg dist_nonneg _)
    _ ≤ (C : ℝ) * dist q q' ^ α := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg (hdist q q') hα) hCnonneg

/-- Exact membership in a recentered orthogonal chart becomes the canonical
height test after normal alignment, throughout the normalized four-ball. -/
theorem closing_orthogonal_recentered_mem_iff
    (ν : Space (d + 1)) (hν : ‖ν‖ = 1)
    (x : Space (d + 1)) (Ω : Set (Space (d + 1)))
    (R M : ℝ) (hR : 0 < R) (h4R : 4 * R ≤ M)
    (f : TangentPlane ν → ℝ)
    (hmem : ∀ (u : TangentPlane ν) (r : ℝ),
      x + R • tangentNormalMap ν (u, r) ∈ ball x M →
        (x + R • tangentNormalMap ν (u, r) ∈ Ω ↔ f u < r)) :
    let O := closingNormalRotation ν
    let P : Space (d + 1) →L[ℝ] TangentPlane ν :=
      (WithLp.fstL 2 ℝ (TangentPlane ν) ℝ).comp
        (((tangentNormalIsometry ν hν).symm :
          Space (d + 1) →L[ℝ] WithLp 2 (TangentPlane ν × ℝ)).comp
          (O.symm : Space (d + 1) →L[ℝ] Space (d + 1)))
    ∀ q ∈ ball (0 : Space (d + 1)) 4,
      (x + R • O.symm q ∈ Ω ↔ f (P q) < q 0) := by
  let O := closingNormalRotation ν
  let e := tangentNormalIsometry ν hν
  let P : Space (d + 1) →L[ℝ] TangentPlane ν :=
    (WithLp.fstL 2 ℝ (TangentPlane ν) ℝ).comp
      ((e.symm : Space (d + 1) →L[ℝ] WithLp 2 (TangentPlane ν × ℝ)).comp
        (O.symm : Space (d + 1) →L[ℝ] Space (d + 1)))
  change ∀ q ∈ ball (0 : Space (d + 1)) 4,
    (x + R • O.symm q ∈ Ω ↔ f (P q) < q 0)
  intro q hq
  let p : TangentPlane ν × ℝ := WithLp.ofLp (e.symm (O.symm q))
  have hcoord : tangentNormalMap ν p = O.symm q := by
    have he : e (WithLp.toLp 2 p) = O.symm q := by
      simp [p]
    rw [tangentNormalIsometry_apply ν hν p] at he
    exact he
  have hheight : p.2 = q 0 := by
    calc
      p.2 = ⟪tangentNormalMap ν p, ν⟫ :=
        (tangentNormalMap_inner_normal ν hν p).symm
      _ = ⟪O.symm q, ν⟫ := by rw [hcoord]
      _ = (O (O.symm q)) 0 :=
        (closingNormalRotation_first_coordinate ν hν (O.symm q)).symm
      _ = q 0 := by simp
  have hball : x + R • tangentNormalMap ν p ∈ ball x M := by
    have hqnorm : ‖q‖ < 4 := by simpa using hq
    have hscaled : R * ‖q‖ < M := by
      calc
        R * ‖q‖ < R * 4 := mul_lt_mul_of_pos_left hqnorm hR
        _ = 4 * R := by ring
        _ ≤ M := h4R
    rw [hcoord]
    simpa [mem_ball, dist_eq_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR, O.symm.norm_map] using hscaled
  have hspec := hmem p.1 p.2 hball
  have hPq : P q = p.1 := rfl
  rw [hPq, ← hheight, ← hcoord]
  exact hspec

/-- The selected recentered chart supplies an actual normalized comparison cap.
The graph estimates and the domain membership identity use the same chart
and target witness. The coefficients are selected before the target and scale. -/
theorem CompactBoundaryAtlas.exists_uniform_recentered_normalized_cap
    {α : ℝ} {Ω K : Set (Space (d + 1))}
    (a : CompactBoundaryAtlas α Ω K) (hΩ : IsC1AlphaDomain α Ω)
    (hα : 0 < α) (hα1 : α ≤ 1) (hKfront : K ⊆ frontier Ω)
    (ha : a.lipschitz ≤ 1 / 32) :
    ∃ A B : ℝ≥0, ∃ R₀ > 0,
      ∀ x ∈ K, ∀ R : ℝ, 0 < R → R ≤ R₀ →
        ∃ z ∈ a.centers, ∃ y₀ : TangentPlane (a.data z).chart.normal,
          x = z.val + tangentNormalMap (a.data z).chart.normal
            (y₀, (a.data z).chart.graph y₀) ∧
          let O := closingNormalRotation (a.data z).chart.normal
          let Ω₀ : Set (Space (d + 1)) :=
            (fun q => x + R • O.symm q) ⁻¹' Ω
          ∃ D₀ : Set (Space (d + 1)), ∃ ρ₀ : Space (d + 1) → ℝ,
            IsOpen D₀ ∧ Bornology.IsBounded D₀ ∧
            closure D₀ ⊆ closedBall 0 (31 / 16) ∧
            Ω₀ ∩ ball 0 1 ⊆ D₀ ∧ D₀ ⊆ Ω₀ ∩ ball 0 2 ∧
            Ω₀ ∩ ball 0 1 = D₀ ∩ ball 0 1 ∧
            (∀ q ∈ ball (0 : Space (d + 1)) (1 / 2),
              boundaryDistance Ω₀ q = boundaryDistance D₀ q) ∧
            ContDiffOn ℝ 1 ρ₀ (ball 0 2) ∧
            (∀ q ∈ ball (0 : Space (d + 1)) 2,
              ∀ q' ∈ ball (0 : Space (d + 1)) 2,
                ‖fderiv ℝ ρ₀ q - fderiv ℝ ρ₀ q'‖ ≤
                  ((A : ℝ) + (B : ℝ) * ((a.holder : ℝ) * R ^ α)) *
                    dist q q' ^ α) ∧
            (∀ q ∈ frontier D₀, ρ₀ q = 0 ∧ fderiv ℝ ρ₀ q ≠ 0) ∧
            (∀ q ∈ ball (0 : Space (d + 1)) 2, q ∈ D₀ ↔ ρ₀ q < 0) ∧
            ∀ q ∈ frontier D₀,
              ContDiffOn ℝ 1 ρ₀ (ball q (1 / 16)) ∧
              ρ₀ q = 0 ∧ fderiv ℝ ρ₀ q ≠ 0 ∧
              HolderOnWith (A + B * (((a.holder : ℝ) * R ^ α).toNNReal))
                α.toNNReal (fderiv ℝ ρ₀) (ball q (1 / 16)) ∧
              ∀ w ∈ ball q (1 / 16), w ∈ D₀ ↔ ρ₀ w < 0 := by
  obtain ⟨A, B, hAB⟩ := exists_localClosedDomain_normalized_quantitative_atlas d
  obtain ⟨R₁, hR₁, hscale⟩ :=
    a.exists_uniform_recentered_graph_lipschitz hΩ hα hKfront ha
  refine ⟨A, B, min R₁ (a.radius / 8),
    lt_min hR₁ (div_pos a.radius_pos (by norm_num)), ?_⟩
  intro x hx R hR hRsmall
  obtain ⟨z, hz, y₀, hcoord, hLip, hDiff, hf0, hHolder, hmem⟩ :=
    hscale x hx R hR (hRsmall.trans (min_le_left _ _))
  let c := (a.data z).chart
  let O := closingNormalRotation c.normal
  let P : Space (d + 1) →L[ℝ] TangentPlane c.normal :=
    (WithLp.fstL 2 ℝ (TangentPlane c.normal) ℝ).comp
      (((tangentNormalIsometry c.normal c.normal_unit).symm :
        Space (d + 1) →L[ℝ] WithLp 2 (TangentPlane c.normal × ℝ)).comp
        (O.symm : Space (d + 1) →L[ℝ] Space (d + 1)))
  have hP : ‖P‖ ≤ 1 := by
    apply P.opNorm_le_bound (by norm_num)
    intro q
    have h := WithLp.norm_fst_le (TangentPlane c.normal)
      ((tangentNormalIsometry c.normal c.normal_unit).symm (O.symm q))
    change ‖P q‖ ≤ ‖(tangentNormalIsometry c.normal c.normal_unit).symm (O.symm q)‖ at h
    simpa only [(tangentNormalIsometry c.normal c.normal_unit).symm.norm_map,
      O.symm.norm_map, one_mul] using h
  let f : TangentPlane c.normal → ℝ := fun u =>
    R⁻¹ * (c.graph (y₀ + R • u) - c.graph y₀)
  let g : Space (d + 1) → ℝ := f ∘ P
  let C : ℝ≥0 := ((a.holder : ℝ) * R ^ α).toNNReal
  have hCcast : (C : ℝ) = (a.holder : ℝ) * R ^ α :=
    Real.coe_toNNReal _ (mul_nonneg a.holder.coe_nonneg
      (Real.rpow_nonneg hR.le _))
  have hH : ∀ u ∈ ball (0 : TangentPlane c.normal) 4,
      ∀ v ∈ ball (0 : TangentPlane c.normal) 4,
        ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤
          (C : ℝ) * dist u v ^ α := by
    intro u hu v hv
    simpa only [hCcast] using hHolder u hu v hv
  obtain ⟨hgLip, hgDiff, hgH⟩ :=
    closing_linear_lift_cap_input c.normal P hP f (C : ℝ) C.coe_nonneg
      hα.le hLip hDiff hH
  have hg0 : g 0 = 0 := by simp [g, f]
  have h4R : 4 * R ≤ a.radius := by
    have hsmall := hRsmall.trans (min_le_right _ _)
    linarith [a.radius_pos]
  let Ω₀ : Set (Space (d + 1)) := (fun q => x + R • O.symm q) ⁻¹' Ω
  have hside : ∀ q ∈ ball (0 : Space (d + 1)) 4,
      q ∈ Ω₀ ↔ g q < q 0 := by
    exact closing_orthogonal_recentered_mem_iff c.normal c.normal_unit
      x Ω R a.radius hR h4R f hmem
  obtain ⟨D₀, ρ₀, hopen, hbdd, hcl, hin, hout, hag, _, hdist,
    hρC, hρH, hreg, hside₀, hatlas⟩ :=
    hAB α hα hα1 Ω₀ g C hg0 hgLip hgDiff hgH hside
  exact ⟨z, hz, y₀, hcoord, D₀, ρ₀,
    hopen, hbdd, hcl, hin, hout, hag, hdist, hρC,
    (by simpa only [hCcast] using hρH), hreg, hside₀, hatlas⟩

/-- Transport a normalized cap's fixed outer buffer through an orthogonal
chart and a positive scaling. -/
theorem closing_orthogonal_affine_buffer
    (O : Space d ≃ₗᵢ[ℝ] Space d) (R : ℝ) (hR : 0 < R)
    (x : Space d) (D₀ : Set (Space d))
    (hcl : closure D₀ ⊆ closedBall 0 (31 / 16)) :
    closure ((fun q => x + R • O.symm q) '' D₀) ⊆
      closedBall x (31 / 16 * R) := by
  let T : Space d ≃ₜ Space d := O.symm.toHomeomorph.trans
    ((Homeomorph.smulOfNeZero R (ne_of_gt hR)).trans (Homeomorph.addLeft x))
  have hT (q : Space d) : T q = x + R • O.symm q := rfl
  intro w hw
  have hw' : w ∈ closure (T '' D₀) := hw
  rw [← T.image_closure] at hw'
  obtain ⟨q, hq, rfl⟩ := hw'
  have hq' := hcl hq
  simp only [mem_closedBall, dist_zero_right] at hq'
  simp only [mem_closedBall, hT, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos hR, O.symm.norm_map]
  nlinarith

/-- One normalized comparison cap and its regular defining function give a
physical cap with the same geometry, distance agreement, and quantitative
boundary atlas. -/
theorem closing_orthogonal_affine_transport
    {α : ℝ} (hα : 0 < α) (Ω : Set (Space d))
    (hΩ : IsOpen Ω) (x : Space d) (hx : x ∈ frontier Ω)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (R : ℝ) (hR : 0 < R)
    (D₀ : Set (Space d)) (ρ₀ : Space d → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hopen : IsOpen D₀)
    (hcl : closure D₀ ⊆ closedBall 0 (31 / 16))
    (hin : (fun q => x + R • O.symm q) ⁻¹' Ω ∩ ball 0 1 ⊆ D₀)
    (hout : D₀ ⊆ (fun q => x + R • O.symm q) ⁻¹' Ω ∩ ball 0 2)
    (hag : (fun q => x + R • O.symm q) ⁻¹' Ω ∩ ball 0 1 =
      D₀ ∩ ball 0 1)
    (hρC : ContDiffOn ℝ 1 ρ₀ (ball 0 2))
    (hρH : ∀ q ∈ ball (0 : Space d) 2,
      ∀ q' ∈ ball (0 : Space d) 2,
        ‖fderiv ℝ ρ₀ q - fderiv ℝ ρ₀ q'‖ ≤ K * dist q q' ^ α)
    (hreg : ∀ q ∈ frontier D₀, ρ₀ q = 0 ∧ fderiv ℝ ρ₀ q ≠ 0)
    (hside : ∀ q ∈ ball (0 : Space d) 2, q ∈ D₀ ↔ ρ₀ q < 0) :
    ∃ D : Set (Space d), ∃ ρ : Space d → ℝ,
      IsOpen D ∧ Bornology.IsBounded D ∧
      closure D ⊆ closedBall x (31 / 16 * R) ∧
      Ω ∩ ball x R ⊆ D ∧ D ⊆ Ω ∩ ball x (2 * R) ∧
      Ω ∩ ball x R = D ∩ ball x R ∧
      (∀ w ∈ ball x (R / 2), boundaryDistance Ω w = boundaryDistance D w) ∧
      ∀ w ∈ frontier D,
        ContDiffOn ℝ 1 ρ (ball w (R / 16)) ∧
        ρ w = 0 ∧ fderiv ℝ ρ w ≠ 0 ∧
        HolderOnWith (K * R⁻¹ * (R⁻¹)^α).toNNReal α.toNNReal
          (fderiv ℝ ρ) (ball w (R / 16)) ∧
        ∀ v ∈ ball w (R / 16), v ∈ D ↔ ρ v < 0 := by
  let S : Space d ≃ₜ Space d :=
    (Homeomorph.smulOfNeZero R (ne_of_gt hR)).trans (Homeomorph.addLeft x)
  have hSeq : (S : Space d → Space d) = fun q => x + R • q := rfl
  let Ω' : Set (Space d) := S ⁻¹' Ω
  have hΩ' : IsOpen Ω' := S.isOpen_preimage.mpr hΩ
  have hzero : (0 : Space d) ∈ frontier Ω' := by
    rw [← S.preimage_frontier]
    simpa [S] using hx
  have hcl0 : closure D₀ ⊆ ball (0 : Space d) 2 := by
    intro q hq
    have h := hcl hq
    simp only [mem_closedBall, mem_ball, dist_zero_right] at *
    linarith
  have hin' : O.symm ⁻¹' Ω' ∩ ball 0 1 ⊆ D₀ := by
    simpa only [Ω', Set.preimage_preimage, Function.comp_def, hSeq] using hin
  have hout' : D₀ ⊆ O.symm ⁻¹' Ω' ∩ ball 0 2 := by
    simpa only [Ω', Set.preimage_preimage, Function.comp_def, hSeq] using hout
  have hag' : O.symm ⁻¹' Ω' ∩ ball 0 1 = D₀ ∩ ball 0 1 := by
    simpa only [Ω', Set.preimage_preimage, Function.comp_def, hSeq] using hag
  let D' := O.symm '' D₀
  obtain ⟨hopen', _, hcl', hin'', hout'', hag'', _, _⟩ :=
    closing_isometry_transport_geometry O.symm Ω' D₀ hΩ' hopen
      hcl0 hin' hout' hag' hzero
  have hinS : (fun q : Space d => x + R • q) ⁻¹' Ω ∩ ball 0 1 ⊆ D' := by
    simpa only [D', Ω', hSeq] using hin''
  have houtS : D' ⊆
      (fun q : Space d => x + R • q) ⁻¹' Ω ∩ ball 0 2 := by
    simpa only [D', Ω', hSeq] using hout''
  have hagS : (fun q : Space d => x + R • q) ⁻¹' Ω ∩ ball 0 1 =
      D' ∩ ball 0 1 := by
    simpa only [D', Ω', hSeq] using hag''
  let D := (fun q : Space d => x + R • q) '' D'
  let ρ := fun w => ρ₀ (O (R⁻¹ • (w - x)))
  obtain ⟨hDopen, hDbdd, _, hDin, hDout, hDag, _, hDist⟩ :=
    closing_affine_transport_geometry Ω D' x R hR hΩ hopen'
      hcl' hinS houtS hagS hx
  have hDeq : D = (fun q => x + R • O.symm q) '' D₀ := by
    simp only [D, D', Set.image_image]
  have hBuffer : closure D ⊆ closedBall x (31 / 16 * R) := by
    rw [hDeq]
    exact closing_orthogonal_affine_buffer O R hR x D₀ hcl
  have hpre : ball x (2 * R) ⊆
      (fun w => O (R⁻¹ • (w - x))) ⁻¹' ball (0 : Space d) 2 := by
    intro w hw
    simp only [Set.mem_preimage, mem_ball, dist_zero_right]
    have hn : ‖w - x‖ < 2 * R := by simpa [mem_ball, dist_eq_norm] using hw
    rw [O.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc
      R⁻¹ * ‖w - x‖ < R⁻¹ * (2 * R) :=
        mul_lt_mul_of_pos_left hn (inv_pos.mpr hR)
      _ = 2 := by field_simp
  have hρC' : ContDiffOn ℝ 1 ρ (ball x (2 * R)) :=
    (closing_affine_pullback_contDiffOn O R x ρ₀ hρC).mono hpre
  have hρH' := closing_affine_pullback_holder O R hR x ρ₀ K hK hρC hρH
  have hreg' : ∀ w ∈ frontier D, ρ w = 0 ∧ fderiv ℝ ρ w ≠ 0 := by
    rw [hDeq]
    exact closing_affine_pullback_frontier_regular O R hR x D₀ ρ₀
      hcl0 hρC hreg
  have hside' : ∀ w ∈ ball x (2 * R), w ∈ D ↔ ρ w < 0 := by
    intro w hw
    have hq := hpre hw
    have hback (q : Space d) :
        O (R⁻¹ • ((x + R • O.symm q) - x)) = q := by
      simp [smul_smul, ne_of_gt hR]
    have hforward : x + R • O.symm (O (R⁻¹ • (w - x))) = w := by
      simp [smul_smul, ne_of_gt hR]
    rw [hDeq]
    change (w ∈ (fun q => x + R • O.symm q) '' D₀) ↔
      ρ₀ (O (R⁻¹ • (w - x))) < 0
    constructor
    · rintro ⟨q, hqD, rfl⟩
      rw [hback]
      exact (hside q (by simpa [smul_smul, ne_of_gt hR] using hq)).mp hqD
    · intro hρ
      exact ⟨O (R⁻¹ • (w - x)), (hside _ hq).mpr hρ, hforward⟩
  have hCoeff : 0 ≤ K * R⁻¹ * (R⁻¹)^α := by positivity
  have hAtlas := closing_regular_defining_buffered_atlas hα hCoeff
    D x ρ hBuffer hρC' hρH' hreg' hside'
  exact ⟨D, ρ, hDopen, hDbdd, hBuffer, hDin, hDout, hDag, hDist, hAtlas⟩

/-- A public C¹,α domain has uniformly scaled, locally closed comparison
domains at every point of a compact boundary patch. The cap is constructed
before the exterior-value problem and does not use connectedness. -/
theorem exists_localClosedDomain
    {α : ℝ} {Ω K : Set (Space (d + 1))}
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α) (hα1 : α ≤ 1)
    (hK : IsCompact K) (hKfront : K ⊆ frontier Ω) :
    ∃ C A B : ℝ≥0, ∃ R₀ > 0,
      ∀ x ∈ K, ∀ R : ℝ, 0 < R → R ≤ R₀ →
        ∃ D : Set (Space (d + 1)), ∃ ρ : Space (d + 1) → ℝ,
          IsOpen D ∧ Bornology.IsBounded D ∧
          closure D ⊆ closedBall x (31 / 16 * R) ∧
          Ω ∩ ball x R ⊆ D ∧ D ⊆ Ω ∩ ball x (2 * R) ∧
          Ω ∩ ball x R = D ∩ ball x R ∧
          (∀ w ∈ ball x (R / 2), boundaryDistance Ω w = boundaryDistance D w) ∧
          ∀ w ∈ frontier D,
            ContDiffOn ℝ 1 ρ (ball w (R / 16)) ∧
            ρ w = 0 ∧ fderiv ℝ ρ w ≠ 0 ∧
            HolderOnWith
              (((A : ℝ) + (B : ℝ) * ((C : ℝ) * R ^ α)) *
                R⁻¹ * (R⁻¹)^α).toNNReal α.toNNReal
              (fderiv ℝ ρ) (ball w (R / 16)) ∧
            ∀ v ∈ ball w (R / 16), v ∈ D ↔ ρ v < 0 := by
  obtain ⟨a, ha, _⟩ := compactBoundary_uniformSmallSlopeCharts
    hΩ hα hK hKfront (1 / 32) (by norm_num)
  obtain ⟨A, B, R₀, hR₀, hcap⟩ :=
    a.exists_uniform_recentered_normalized_cap hΩ hα hα1 hKfront ha
  refine ⟨a.holder, A, B, R₀, hR₀, ?_⟩
  intro x hx R hR hRsmall
  obtain ⟨z, hz, y₀, hcoord, D₀, ρ₀, hopen, hbdd, hcl, hin, hout,
    hag, hdist, hρC, hρH, hreg, hside, hatlas⟩ := hcap x hx R hR hRsmall
  let O := closingNormalRotation (a.data z).chart.normal
  have hKcoeff :
      0 ≤ (A : ℝ) + (B : ℝ) * ((a.holder : ℝ) * R ^ α) := by positivity
  exact closing_orthogonal_affine_transport hα Ω hΩ.1 x (hKfront hx)
    O R hR D₀ ρ₀ _ hKcoeff hopen hcl hin hout hag hρC hρH hreg hside

end MathLeanDirichletHeatKernelBounds.Internal
