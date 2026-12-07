/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Capped distance from a point to the local zero set, with a sphere added to
keep the set nonempty when there is no nearby zero. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- The capped distance to the local zero set. The artificial sphere makes
the compact set nonempty even when u has no zero in the three-quarter ball.
Inside the five-eighths ball, every uncapped nearest point is a genuine zero,
and the open ball of the capped radius lies in the positive phase. -/
theorem capped_zero_set_distance_geometry
    {d : ℕ} (hd : 0 < d) (u : Space d → ℝ)
    (hu_cont : ContinuousOn u (Metric.closedBall (0 : Space d) 1))
    (hu_nonneg : ∀ x, 0 ≤ u x) :
    (let Z : Set (Space d) :=
      (Metric.closedBall (0 : Space d) (3 / 4 : ℝ) ∩ {x | u x = 0}) ∪
        Metric.sphere (0 : Space d) (3 / 4 : ℝ)
     let delta : Space d → ℝ :=
       fun x => min (1 / 256 : ℝ) (Metric.infDist x Z)
     IsCompact Z ∧
       Z.Nonempty ∧
       (∀ x, 0 ≤ delta x) ∧
       (∀ x, delta x ≤ (1 / 256 : ℝ)) ∧
       (∀ x y, |delta x - delta y| ≤ dist x y) ∧
       (∀ x, x ∈ Metric.ball (0 : Space d) (5 / 8 : ℝ) →
         Metric.ball x (delta x) ⊆ Metric.ball (0 : Space d) (3 / 4 : ℝ) ∧
           (∀ q ∈ Metric.ball x (delta x), 0 < u q) ∧
           (delta x < (1 / 256 : ℝ) →
             ∃ z, z ∈ Metric.closedBall (0 : Space d) (3 / 4 : ℝ) ∧
               u z = 0 ∧ dist x z = delta x))) := by
  let Z : Set (Space d) :=
    (Metric.closedBall (0 : Space d) (3 / 4 : ℝ) ∩ {x | u x = 0}) ∪
      Metric.sphere (0 : Space d) (3 / 4 : ℝ)
  let delta : Space d → ℝ :=
    fun x => min (1 / 256 : ℝ) (Metric.infDist x Z)
  change IsCompact Z ∧
    Z.Nonempty ∧
    (∀ x, 0 ≤ delta x) ∧
    (∀ x, delta x ≤ (1 / 256 : ℝ)) ∧
    (∀ x y, |delta x - delta y| ≤ dist x y) ∧
    (∀ x, x ∈ Metric.ball (0 : Space d) (5 / 8 : ℝ) →
      Metric.ball x (delta x) ⊆ Metric.ball (0 : Space d) (3 / 4 : ℝ) ∧
        (∀ q ∈ Metric.ball x (delta x), 0 < u q) ∧
        (delta x < (1 / 256 : ℝ) →
          ∃ z, z ∈ Metric.closedBall (0 : Space d) (3 / 4 : ℝ) ∧
            u z = 0 ∧ dist x z = delta x))
  let U : Set (Space d) := Metric.closedBall (0 : Space d) (3 / 4 : ℝ)
  let Zzero : Set U := {y | u y = 0}
  let g : U → ℝ := fun y => u y
  have hUcompact : IsCompact U := by
    exact isCompact_closedBall (0 : Space d) (3 / 4 : ℝ)
  let : CompactSpace U := (isCompact_iff_compactSpace (s := U)).mp hUcompact
  have hUsubset : U ⊆ Metric.closedBall (0 : Space d) 1 := by
    intro y hy
    change y ∈ Metric.closedBall (0 : Space d) (3 / 4 : ℝ) at hy
    apply Metric.mem_closedBall.mpr
    exact (Metric.mem_closedBall.mp hy).trans (by norm_num)
  have hu_cont_U : ContinuousOn u U := hu_cont.mono hUsubset
  have hg : Continuous g := by
    change Continuous (U.domRestrict u)
    exact hu_cont_U.domRestrict
  have hZzeroClosed : IsClosed Zzero := by
    change IsClosed (g ⁻¹' ({0} : Set ℝ))
    exact isClosed_singleton.preimage hg
  have hZzeroCompact : IsCompact Zzero := hZzeroClosed.isCompact
  have hZzeroEq :
      (Metric.closedBall (0 : Space d) (3 / 4 : ℝ) ∩ {y : Space d | u y = 0}) =
        (Subtype.val : U → Space d) '' Zzero := by
    ext y
    constructor
    · rintro ⟨hyU, huy⟩
      exact ⟨⟨y, hyU⟩, huy, rfl⟩
    · rintro ⟨y, huy, rfl⟩
      exact ⟨y.property, huy⟩
  have hZzeroCompactAmbient :
      IsCompact
        (Metric.closedBall (0 : Space d) (3 / 4 : ℝ) ∩ {y : Space d | u y = 0}) := by
    rw [hZzeroEq]
    exact hZzeroCompact.image continuous_subtypeVal
  have hZcompact : IsCompact Z := by
    dsimp [Z]
    exact hZzeroCompactAmbient.union
      (isCompact_sphere (0 : Space d) (3 / 4 : ℝ))
  have hSphereNonempty :
      (Metric.sphere (0 : Space d) (3 / 4 : ℝ)).Nonempty := by
    obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp hd
    refine ⟨EuclideanSpace.single i (3 / 4 : ℝ), ?_⟩
    apply Metric.mem_sphere.mpr
    simp [dist_zero_right]
  have hZnonempty : Z.Nonempty := by
    rcases hSphereNonempty with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    change z ∈
      (Metric.closedBall (0 : Space d) (3 / 4 : ℝ) ∩ {x | u x = 0}) ∪
        Metric.sphere (0 : Space d) (3 / 4 : ℝ)
    exact Or.inr hz
  have hdeltaNonneg : ∀ x, 0 ≤ delta x := by
    intro x
    change 0 ≤ min (1 / 256 : ℝ) (Metric.infDist x Z)
    exact le_min (by norm_num) Metric.infDist_nonneg
  have hdeltaCap : ∀ x, delta x ≤ (1 / 256 : ℝ) := by
    intro x
    change min (1 / 256 : ℝ) (Metric.infDist x Z) ≤ (1 / 256 : ℝ)
    exact min_le_left _ _
  have hdeltaLeInf : ∀ x, delta x ≤ Metric.infDist x Z := by
    intro x
    change min (1 / 256 : ℝ) (Metric.infDist x Z) ≤ Metric.infDist x Z
    exact min_le_right _ _
  have hdeltaLipschitz : LipschitzWith 1 delta := by
    change LipschitzWith 1
      (fun x => min (1 / 256 : ℝ) (Metric.infDist x Z))
    exact (Metric.lipschitz_infDist_pt Z).const_min (1 / 256 : ℝ)
  have hballContained :
      ∀ x, x ∈ Metric.ball (0 : Space d) (5 / 8 : ℝ) →
        Metric.ball x (delta x) ⊆ Metric.ball (0 : Space d) (3 / 4 : ℝ) := by
    intro x hx q hq
    have hqx : dist q x < delta x := Metric.mem_ball.mp hq
    have hx0 : dist x 0 < (5 / 8 : ℝ) := Metric.mem_ball.mp hx
    have hq0 : dist q 0 < (3 / 4 : ℝ) := by
      have htriangle : dist q 0 ≤ dist q x + dist x 0 := dist_triangle q x 0
      have hnumeric : (1 / 256 : ℝ) + (5 / 8 : ℝ) < (3 / 4 : ℝ) := by
        norm_num
      linarith [htriangle, hqx, hx0, hdeltaCap x, hnumeric]
    exact Metric.mem_ball.mpr hq0
  have hballPositive :
      ∀ x, x ∈ Metric.ball (0 : Space d) (5 / 8 : ℝ) →
        ∀ q ∈ Metric.ball x (delta x), 0 < u q := by
    intro x hx q hq
    have hqx : dist q x < delta x := Metric.mem_ball.mp hq
    have hq0 : dist q 0 < (3 / 4 : ℝ) := by
      have hqBall : q ∈ Metric.ball (0 : Space d) (3 / 4 : ℝ) :=
        hballContained x hx hq
      exact Metric.mem_ball.mp hqBall
    have hqClosed : q ∈ Metric.closedBall (0 : Space d) (3 / 4 : ℝ) :=
      Metric.mem_closedBall.mpr (le_of_lt hq0)
    have hqZero : u q ≠ 0 := by
      intro hqZero
      have hqZ : q ∈ Z := by
        change q ∈
          (Metric.closedBall (0 : Space d) (3 / 4 : ℝ) ∩ {y | u y = 0}) ∪
            Metric.sphere (0 : Space d) (3 / 4 : ℝ)
        exact Or.inl ⟨hqClosed, hqZero⟩
      have hinf : Metric.infDist x Z ≤ dist q x := by
        calc
          Metric.infDist x Z ≤ dist x q := Metric.infDist_le_dist_of_mem hqZ
          _ = dist q x := dist_comm x q
      have hlt : Metric.infDist x Z < delta x := lt_of_le_of_lt hinf hqx
      exact (not_le_of_gt hlt) (hdeltaLeInf x)
    exact lt_of_le_of_ne (hu_nonneg q) (Ne.symm hqZero)
  have hnearestZero :
      ∀ x, x ∈ Metric.ball (0 : Space d) (5 / 8 : ℝ) →
        delta x < (1 / 256 : ℝ) →
          ∃ z, z ∈ Metric.closedBall (0 : Space d) (3 / 4 : ℝ) ∧
            u z = 0 ∧ dist x z = delta x := by
    intro x hx hdelta
    have hinfLt : Metric.infDist x Z < (1 / 256 : ℝ) := by
      by_contra hnot
      have hcapLe : (1 / 256 : ℝ) ≤ Metric.infDist x Z := le_of_not_gt hnot
      have hdeltaEq : delta x = (1 / 256 : ℝ) := by
        change min (1 / 256 : ℝ) (Metric.infDist x Z) = (1 / 256 : ℝ)
        exact min_eq_left hcapLe
      rw [hdeltaEq] at hdelta
      exact (lt_irrefl (1 / 256 : ℝ)) hdelta
    have hdeltaEq : delta x = Metric.infDist x Z := by
      change min (1 / 256 : ℝ) (Metric.infDist x Z) = Metric.infDist x Z
      exact min_eq_right (le_of_lt hinfLt)
    obtain ⟨z, hzZ, hnearest⟩ :=
      hZcompact.exists_infDist_eq_dist hZnonempty x
    have hnotSphere : z ∉ Metric.sphere (0 : Space d) (3 / 4 : ℝ) := by
      intro hzs
      have hzsDist : dist z 0 = (3 / 4 : ℝ) := Metric.mem_sphere.mp hzs
      have hx0 : dist x 0 < (5 / 8 : ℝ) := Metric.mem_ball.mp hx
      have htriangle : dist z 0 ≤ dist z x + dist x 0 := dist_triangle z x 0
      have hzx : dist z x = delta x := by
        calc
          dist z x = dist x z := dist_comm z x
          _ = Metric.infDist x Z := hnearest.symm
          _ = delta x := hdeltaEq.symm
      have hsmall : delta x + (5 / 8 : ℝ) < (3 / 4 : ℝ) := by
        calc
          delta x + (5 / 8 : ℝ) < (1 / 256 : ℝ) + (5 / 8 : ℝ) :=
            by linarith
          _ < (3 / 4 : ℝ) := by norm_num
      rw [hzsDist, hzx] at htriangle
      linarith
    have hzActual :
        z ∈ Metric.closedBall (0 : Space d) (3 / 4 : ℝ) ∧ u z = 0 := by
      change z ∈
        (Metric.closedBall (0 : Space d) (3 / 4 : ℝ) ∩ {y | u y = 0}) ∪
          Metric.sphere (0 : Space d) (3 / 4 : ℝ) at hzZ
      rcases hzZ with hzzero | hzs
      · exact hzzero
      · exact (hnotSphere hzs).elim
    refine ⟨z, hzActual.1, hzActual.2, ?_⟩
    calc
      dist x z = Metric.infDist x Z := hnearest.symm
      _ = delta x := hdeltaEq.symm
  refine ⟨hZcompact, hZnonempty, hdeltaNonneg, hdeltaCap, ?_, ?_⟩
  · intro x y
    have hxy := hdeltaLipschitz.dist_le_mul x y
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using hxy
  · intro x hx
    exact ⟨hballContained x hx, hballPositive x hx, hnearestZero x hx⟩

end MathLeanDirichletHeatKernelBounds.Internal

end
