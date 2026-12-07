/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary-depth donor time mesh

Time mesh and radius geometry for the far off-diagonal lower bound. See
`DirichletHeatKernelBounds.tex`, lines 2645–2657.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

def deepDonorExponent (s : ℝ) : ℝ := 1 / (2 * s)

def deepDonorTolerance (s θ depth ε : ℝ) : ℝ :=
  min (θ * (1 / 8 : ℝ) ^ deepDonorExponent s)
    (min (4 * ε) ((56 / 135 : ℝ) * depth))

def deepDonorMeshTime (L p : ℝ) (i : ℕ) : ℝ :=
  L / 2 + (i : ℝ) * p / 4 + 9 * p / 8

def deepDonorMeshPiece {N : ℕ} (L p : ℝ) (i : Fin N) : Set ℝ :=
  Ico (L / 2 + (i.val : ℝ) * p / 4)
    (L / 2 + ((i.val : ℝ) + 1) * p / 4)

def deepDonorLength (a b : ℝ) : ℝ := b - a

def deepDonorPitch (N : ℕ) (a b : ℝ) : ℝ :=
  deepDonorLength a b / (N : ℝ)

def deepDonorRadius (N : ℕ) (s a b : ℝ) : ℝ :=
  (deepDonorPitch N a b) ^ deepDonorExponent s

def deepDonorAverageRadius (N : ℕ) (s a b : ℝ) : ℝ :=
  deepDonorRadius N s a b / 8

def deepDonorTau {N : ℕ} (a b : ℝ) (i : Fin N) : ℝ :=
  deepDonorMeshTime (deepDonorLength a b) (deepDonorPitch N a b) i.val

def deepDonorMidpoint {N : ℕ} (a b : ℝ) (i : Fin N) : ℝ :=
  b - deepDonorTau a b i

def deepDonorTimePiece {N : ℕ} (a b : ℝ) (i : Fin N) : Set ℝ :=
  deepDonorMeshPiece (deepDonorLength a b) (deepDonorPitch N a b) i

/-- Select the mesh count before the interval length. The tolerance is chosen
so that all three radius inequalities below hold at every scale. -/
theorem deep_donor_mesh_count
    {s θ depth ε : ℝ} (hs : 0 < s) (_hs₁ : s < 1)
    (hθ : 0 < θ) (hdepth : 0 < depth) (hε : 0 < ε) :
    ∃ N : ℕ, 10 ≤ N ∧
      (N : ℝ) ^ (-deepDonorExponent s) ≤ deepDonorTolerance s θ depth ε := by
  let q : ℝ := deepDonorExponent s
  let δ : ℝ := deepDonorTolerance s θ depth ε
  have hq : 0 < q := by
    dsimp [q, deepDonorExponent]
    positivity
  have hδ : 0 < δ := by
    dsimp [δ, deepDonorTolerance]
    positivity
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-q)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop
  have hev := (hlim.eventually (Iio_mem_nhds hδ)).and
    (eventually_ge_atTop (10 : ℕ))
  obtain ⟨N, hNpair⟩ := hev.exists
  rcases hNpair with ⟨hsmall, hN⟩
  refine ⟨N, hN, ?_⟩
  simpa [q, δ, deepDonorExponent, deepDonorTolerance] using hsmall.le

/-- The finite pieces cover the exact half-open quarter strip. -/
theorem deep_donor_mesh_piece_partition
    {N : ℕ} (L p : ℝ) (_hN : 0 < N) (hp : 0 < p)
    (hLp : (N : ℝ) * p = L) :
    ∀ t : ℝ, t ∈ Ico (L / 2) (3 * L / 4) ↔
      ∃ i : Fin N, t ∈ deepDonorMeshPiece L p i := by
  have hu : 0 < p / 4 := by positivity
  have huN : (N : ℝ) * (p / 4) = L / 4 := by nlinarith [hLp]
  intro t
  constructor
  · intro ht
    rcases ht with ⟨htlo, hthi⟩
    let u : ℝ := p / 4
    let x : ℝ := (t - L / 2) / u
    have hu' : 0 < u := by dsimp [u]; exact hu
    have hx0 : 0 ≤ x := by
      dsimp [x]
      exact div_nonneg (sub_nonneg.mpr htlo) hu'.le
    have hgap : t - L / 2 < (N : ℝ) * u := by
      dsimp [u]
      rw [huN]
      linarith only [hthi]
    have hxN : x < (N : ℝ) := by
      dsimp [x]
      exact (div_lt_iff₀ hu').2 hgap
    have hfloorlo := Nat.floor_le hx0
    have hfloorhi := Nat.lt_floor_add_one x
    have hfloorN : Nat.floor x < N := by
      exact Nat.cast_lt.mp (lt_of_le_of_lt hfloorlo hxN)
    let i : Fin N := ⟨Nat.floor x, hfloorN⟩
    refine ⟨i, ?_⟩
    change L / 2 + (i.val : ℝ) * p / 4 ≤ t ∧
      t < L / 2 + ((i.val : ℝ) + 1) * p / 4
    have hxmul : x * u = t - L / 2 := by
      dsimp [x]
      field_simp [ne_of_gt hu']
    have hfloormul :
        (i.val : ℝ) * u ≤ x * u :=
      mul_le_mul_of_nonneg_right hfloorlo hu'.le
    have hmulfloor :
        x * u < ((i.val : ℝ) + 1) * u :=
      mul_lt_mul_of_pos_right hfloorhi hu'
    dsimp only [u] at hfloormul hmulfloor hxmul
    constructor <;> nlinarith only [hfloormul, hmulfloor, hxmul]
  · rintro ⟨i, hi⟩
    change L / 2 + (i.val : ℝ) * p / 4 ≤ t ∧
      t < L / 2 + ((i.val : ℝ) + 1) * p / 4 at hi
    rcases hi with ⟨htlo, hthi⟩
    have hiNat : i.val + 1 ≤ N := Nat.succ_le_of_lt i.isLt
    have hiReal : (i.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hiNat
    have hprod := mul_le_mul_of_nonneg_right hiReal (by positivity : 0 ≤ p / 4)
    have hupper : L / 2 + ((i.val : ℝ) + 1) * p / 4 ≤ 3 * L / 4 := by
      nlinarith [hprod, huN]
    have hstart : L / 2 ≤ L / 2 + (i.val : ℝ) * p / 4 :=
      le_add_of_nonneg_right (by positivity)
    exact ⟨hstart.trans htlo, hthi.trans_le hupper⟩

/-- Each half-open time piece sits strictly inside the wider collar around its
assigned donor time. -/
theorem deep_donor_mesh_piece_fits_collar
    {N : ℕ} (L p : ℝ) (hp : 0 < p) (i : Fin N) (t : ℝ)
    (ht : t ∈ deepDonorMeshPiece L p i) :
    deepDonorMeshTime L p i.val - 19 * p / 16 < t ∧
      t < deepDonorMeshTime L p i.val - 13 * p / 16 := by
  change L / 2 + (i.val : ℝ) * p / 4 ≤ t ∧
    t < L / 2 + ((i.val : ℝ) + 1) * p / 4 at ht
  rcases ht with ⟨htlo, hthi⟩
  have hleft :
      deepDonorMeshTime L p i.val - 19 * p / 16 =
        (L / 2 + (i.val : ℝ) * p / 4) - p / 16 := by
    dsimp [deepDonorMeshTime]
    ring
  have hright :
      deepDonorMeshTime L p i.val - 13 * p / 16 =
        (L / 2 + ((i.val : ℝ) + 1) * p / 4) + p / 16 := by
    dsimp [deepDonorMeshTime]
    ring
  constructor
  · rw [hleft]
    linarith
  · rw [hright]
    linarith

/-- Bounds for every assigned donor time. -/
theorem deep_donor_mesh_time_geometry
    {N : ℕ} {L p : ℝ} (hN : 10 ≤ N) (hp : 0 < p)
    (hLp : (N : ℝ) * p = L) :
    ∀ i : Fin N,
      L / 2 ≤ deepDonorMeshTime L p i.val ∧
      deepDonorMeshTime L p i.val < 7 * L / 8 ∧
      3 * p / 2 < deepDonorMeshTime L p i.val := by
  have hNreal : (10 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hNp : 10 * p ≤ L := by
    calc
      10 * p ≤ (N : ℝ) * p :=
        mul_le_mul_of_nonneg_right hNreal hp.le
      _ = L := hLp
  have hpL : p ≤ L / 10 := by nlinarith [hNp]
  intro i
  have hiN : (i.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr i.isLt
  have hiprod : (i.val : ℝ) * p < L := by
    calc
      (i.val : ℝ) * p < (N : ℝ) * p :=
        mul_lt_mul_of_pos_right hiN hp
      _ = L := hLp
  have hiquarter : (i.val : ℝ) * p / 4 < L / 4 := by
    nlinarith [hiprod]
  have hnine : 9 * p / 8 ≤ 9 * L / 80 := by nlinarith [hpL]
  have hbase : 3 * p / 2 < L / 2 := by nlinarith [hNp, hp]
  have htimeLo : L / 2 ≤ deepDonorMeshTime L p i.val := by
    dsimp [deepDonorMeshTime]
    have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hi0 hp.le]
  have htimeHi : deepDonorMeshTime L p i.val < 7 * L / 8 := by
    dsimp [deepDonorMeshTime]
    nlinarith [hiquarter, hnine]
  exact ⟨htimeLo, htimeHi, hbase.trans_le htimeLo⟩

/-- Radius inequalities at the scale L, from one smallness condition on N. -/
theorem deep_donor_mesh_radius_bounds
    {s θ depth ε L : ℝ} (hs : 0 < s) (hθ : 0 < θ)
    (_hdepth : 0 < depth) (_hε : 0 < ε) (hL : 0 < L)
    (N : ℕ) (hN : 0 < N)
    (hNsmall :
      (N : ℝ) ^ (-deepDonorExponent s) ≤ deepDonorTolerance s θ depth ε)
    (x : ℝ) (hx : L / 8 ≤ x) :
    let r : ℝ := (L / (N : ℝ)) ^ deepDonorExponent s
    let ρ : ℝ := r / 8
    ρ ≤ θ * x ^ deepDonorExponent s ∧
      r / 8 + ρ ≤ ε * L ^ deepDonorExponent s ∧
      ρ + 16 * r / 7 ≤ depth * L ^ deepDonorExponent s := by
  let q : ℝ := deepDonorExponent s
  let r : ℝ := (L / (N : ℝ)) ^ q
  let ρ : ℝ := r / 8
  let n : ℝ := (N : ℝ) ^ (-q)
  let Lq : ℝ := L ^ q
  have hq : 0 < q := by dsimp [q, deepDonorExponent]; positivity
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNpow : 0 < (N : ℝ) ^ q := Real.rpow_pos_of_pos hNpos q
  have hLq : 0 < Lq := by dsimp [Lq]; exact Real.rpow_pos_of_pos hL q
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hfactor : r = n * Lq := by
    dsimp [r, n, Lq]
    calc
      (L / (N : ℝ)) ^ q = L ^ q / (N : ℝ) ^ q :=
        Real.div_rpow hL.le (Nat.cast_nonneg N) q
      _ = (N : ℝ) ^ (-q) * L ^ q := by
        rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg N) q]
        ring
  have hNsmall' :
      n ≤ min (θ * (1 / 8 : ℝ) ^ q)
        (min (4 * ε) ((56 / 135 : ℝ) * depth)) := by
    simpa [n, q, deepDonorExponent, deepDonorTolerance] using hNsmall
  have hnθ : n ≤ θ * (1 / 8 : ℝ) ^ q :=
    hNsmall'.trans (min_le_left _ _)
  have hnε : n ≤ 4 * ε :=
    hNsmall'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hndepth : n ≤ (56 / 135 : ℝ) * depth :=
    hNsmall'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hLover8 :
      (L / 8) ^ q = Lq * (1 / 8 : ℝ) ^ q := by
    calc
      (L / 8) ^ q = (L * (1 / 8 : ℝ)) ^ q := by congr 1; ring
      _ = Lq * (1 / 8 : ℝ) ^ q :=
        Real.mul_rpow hL.le (by positivity)
  have hrho : ρ = (n / 8) * Lq := by
    dsimp [ρ]
    rw [hfactor]
    ring
  have hnDiv8 : n / 8 ≤ θ * (1 / 8 : ℝ) ^ q := by
    nlinarith [hn, hnθ]
  have hbase : ρ ≤ θ * (L / 8) ^ q := by
    rw [hrho, hLover8]
    calc
      (n / 8) * Lq ≤ (θ * (1 / 8 : ℝ) ^ q) * Lq :=
        mul_le_mul_of_nonneg_right hnDiv8 hLq.le
      _ = θ * (Lq * (1 / 8 : ℝ) ^ q) := by ring
  have hxPow : (L / 8) ^ q ≤ x ^ q :=
    Real.rpow_le_rpow (by positivity) hx hq.le
  have hfirst : ρ ≤ θ * x ^ q :=
    hbase.trans (mul_le_mul_of_nonneg_left hxPow hθ.le)
  have hnDiv4 : n / 4 ≤ ε := by nlinarith [hn, hnε]
  have hsecondEq : r / 8 + ρ = (n / 4) * Lq := by
    dsimp only [ρ]
    rw [hfactor]
    ring
  have hsecond : r / 8 + ρ ≤ ε * Lq := by
    calc
      r / 8 + ρ = (n / 4) * Lq := hsecondEq
      _ ≤ ε * Lq := mul_le_mul_of_nonneg_right hnDiv4 hLq.le
  have hcoeff : (1 / 8 + 16 / 7 : ℝ) * n ≤ depth := by
    have hconst : (1 / 8 + 16 / 7 : ℝ) = 135 / 56 := by norm_num
    rw [hconst]
    nlinarith [hndepth]
  have hthirdEq : ρ + 16 * r / 7 = ((1 / 8 + 16 / 7 : ℝ) * n) * Lq := by
    dsimp only [ρ]
    rw [hfactor]
    ring
  have hthird : ρ + 16 * r / 7 ≤ depth * Lq := by
    calc
      ρ + 16 * r / 7 = ((1 / 8 + 16 / 7 : ℝ) * n) * Lq := hthirdEq
      _ ≤ depth * Lq := mul_le_mul_of_nonneg_right hcoeff hLq.le
  exact ⟨hfirst, hsecond, hthird⟩

/-- The scale-correct volume ratio has a bound depending on the mesh count,
but not on the interval length or the chosen index. -/
theorem deep_donor_mesh_volume_factor
    {d : ℕ} {s L x : ℝ} (hs : 0 < s) (hL : 0 < L)
    (N : ℕ) (hN : 0 < N)
    (hxlo : L / 8 ≤ x) (hxhi : x ≤ L / 2) :
    x ^ ((d : ℝ) / (2 * s)) /
        ((((L / (N : ℝ)) ^ deepDonorExponent s) / 8) ^ d) ≤
      (8 * (N : ℝ) ^ deepDonorExponent s) ^ d := by
  let q : ℝ := deepDonorExponent s
  let δ : ℝ := (d : ℝ) / (2 * s)
  let ρ : ℝ := ((L / (N : ℝ)) ^ q) / 8
  have hq : 0 < q := by dsimp [q, deepDonorExponent]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNq : 0 < (N : ℝ) ^ q := Real.rpow_pos_of_pos hNpos q
  have hLq : 0 < L ^ q := Real.rpow_pos_of_pos hL q
  have hLδ : 0 < L ^ δ := Real.rpow_pos_of_pos hL δ
  have hfactor : (L / (N : ℝ)) ^ q = L ^ q / (N : ℝ) ^ q :=
    Real.div_rpow hL.le (Nat.cast_nonneg N) q
  have hρ : ρ = L ^ q / (8 * (N : ℝ) ^ q) := by
    dsimp [ρ]
    rw [hfactor]
    field_simp [ne_of_gt hNq]
  have hδeq : δ = q * (d : ℝ) := by
    dsimp [δ, q, deepDonorExponent]
    field_simp [ne_of_gt hs]
  have hpow : (L ^ q) ^ d = L ^ δ := by
    calc
      (L ^ q) ^ d = (L ^ q) ^ (d : ℝ) := by rw [Real.rpow_natCast]
      _ = L ^ (q * (d : ℝ)) :=
        (Real.rpow_mul hL.le q (d : ℝ)).symm
      _ = L ^ δ := by rw [hδeq]
  have hratio : L ^ δ / ρ ^ d = (8 * (N : ℝ) ^ q) ^ d := by
    rw [hρ, div_pow, hpow]
    field_simp [ne_of_gt hLδ, ne_of_gt hNq]
  have hxpos : 0 < x := by linarith [hL, hxlo]
  have hxL : x ≤ L := hxhi.trans (by linarith [hL])
  have hnum : x ^ δ ≤ L ^ δ :=
    Real.rpow_le_rpow hxpos.le hxL hδ
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    positivity
  calc
    x ^ δ / ρ ^ d ≤ L ^ δ / ρ ^ d :=
      div_le_div_of_nonneg_right hnum (pow_nonneg hρpos.le d)
    _ = (8 * (N : ℝ) ^ q) ^ d := hratio

/-- Full pure-geometry adapter. First obtain N from the mesh-count theorem;
this theorem then works for every interval [a,b] with that same N. -/
theorem deep_donor_mesh_at_scale
    {d : ℕ} (_hd : 0 < d) {s θ depth ε : ℝ}
    (hs : 0 < s) (_hs₁ : s < 1) (hθ : 0 < θ)
    (hdepth : 0 < depth) (hε : 0 < ε)
    (N : ℕ) (hN : 10 ≤ N)
    (hNsmall :
      (N : ℝ) ^ (-deepDonorExponent s) ≤ deepDonorTolerance s θ depth ε)
    (a b : ℝ) (hab : a < b) :
    (∀ i : Fin N,
      deepDonorLength a b / 8 ≤ deepDonorMidpoint a b i - a ∧
      deepDonorMidpoint a b i - a ≤ deepDonorLength a b / 2 ∧
      a < deepDonorMidpoint a b i ∧
      deepDonorMidpoint a b i < b ∧
      3 * deepDonorPitch N a b / 2 < deepDonorTau a b i) ∧
    (∀ t : ℝ, t ∈ Ico (deepDonorLength a b / 2)
        (3 * deepDonorLength a b / 4) ↔
      ∃ i : Fin N, t ∈ deepDonorTimePiece a b i) ∧
    (∀ i : Fin N, ∀ t ∈ deepDonorTimePiece a b i,
      deepDonorTau a b i - 19 * deepDonorPitch N a b / 16 < t ∧
        t < deepDonorTau a b i - 13 * deepDonorPitch N a b / 16) ∧
    (∀ i : Fin N,
      deepDonorAverageRadius N s a b ≤
          θ * (deepDonorMidpoint a b i - a) ^ deepDonorExponent s ∧
      deepDonorAverageRadius N s a b + deepDonorAverageRadius N s a b ≤
          ε * deepDonorLength a b ^ deepDonorExponent s ∧
      deepDonorAverageRadius N s a b +
          16 * deepDonorRadius N s a b / 7 ≤
          depth * deepDonorLength a b ^ deepDonorExponent s) ∧
    (∀ i : Fin N,
      (deepDonorMidpoint a b i - a) ^ ((d : ℝ) / (2 * s)) /
          (deepDonorAverageRadius N s a b) ^ d ≤
        (8 * (N : ℝ) ^ deepDonorExponent s) ^ d) := by
  let L : ℝ := b - a
  let p : ℝ := L / (N : ℝ)
  have hL : 0 < L := by dsimp [L]; linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hp : 0 < p := by
    dsimp [p]
    exact div_pos hL hNpos
  have hLp : (N : ℝ) * p = L := by
    dsimp [p]
    field_simp [ne_of_gt hNpos]
  have htime := deep_donor_mesh_time_geometry hN hp hLp
  have hpartition := deep_donor_mesh_piece_partition L p hN0 hp hLp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨htlo, hthi, hgap⟩ := htime i
    have hτ :
        deepDonorTau a b i = deepDonorMeshTime L p i.val := by
      simp [deepDonorTau, deepDonorLength, deepDonorPitch, L, p]
    have hm :
        deepDonorMidpoint a b i - a =
          L - deepDonorMeshTime L p i.val := by
      simp only [deepDonorMidpoint, hτ]
      dsimp [L]
      ring
    have hcenterlo : L / 8 ≤ deepDonorMidpoint a b i - a := by
      rw [hm]
      linarith
    have hcenterhi : deepDonorMidpoint a b i - a ≤ L / 2 := by
      rw [hm]
      linarith
    have hτpos : 0 < deepDonorMeshTime L p i.val :=
      lt_of_lt_of_le (by linarith [hL]) htlo
    have hright : deepDonorMidpoint a b i < b := by
      rw [deepDonorMidpoint, hτ]
      dsimp [L]
      linarith
    have hgap' : 3 * deepDonorPitch N a b / 2 < deepDonorTau a b i := by
      simpa [deepDonorPitch, deepDonorLength, L, p, hτ] using hgap
    exact ⟨by simpa [deepDonorLength, L] using hcenterlo,
      by simpa [deepDonorLength, L] using hcenterhi,
      by linarith [hcenterlo, hL], hright, hgap'⟩
  · intro t
    simpa [deepDonorTimePiece, deepDonorLength, deepDonorPitch, L, p] using
      (hpartition t)
  · intro i t ht
    have hfit := deep_donor_mesh_piece_fits_collar L p hp i t
      (by simpa [deepDonorTimePiece, deepDonorLength, deepDonorPitch, L, p] using ht)
    simpa [deepDonorTau, deepDonorLength, deepDonorPitch, L, p] using hfit
  · intro i
    have hτ :
        deepDonorTau a b i = deepDonorMeshTime L p i.val := by
      simp [deepDonorTau, deepDonorLength, deepDonorPitch, L, p]
    have hm :
        deepDonorMidpoint a b i - a =
          L - deepDonorMeshTime L p i.val := by
      simp only [deepDonorMidpoint, hτ]
      dsimp [L]
      ring
    have hcenterlo : L / 8 ≤ deepDonorMidpoint a b i - a := by
      rw [hm]
      linarith [(htime i).2.1]
    have hradius := deep_donor_mesh_radius_bounds hs hθ hdepth hε hL
      N hN0 hNsmall (deepDonorMidpoint a b i - a) (by
        simpa [deepDonorLength, L] using hcenterlo)
    simpa [deepDonorLength, deepDonorPitch, deepDonorRadius,
      deepDonorAverageRadius, L, p] using hradius
  · intro i
    have hτ :
        deepDonorTau a b i = deepDonorMeshTime L p i.val := by
      simp [deepDonorTau, deepDonorLength, deepDonorPitch, L, p]
    have hm :
        deepDonorMidpoint a b i - a =
          L - deepDonorMeshTime L p i.val := by
      simp only [deepDonorMidpoint, hτ]
      dsimp [L]
      ring
    have hmlo : L / 8 ≤ deepDonorMidpoint a b i - a := by
      rw [hm]
      linarith [(htime i).2.1]
    have hmhi : deepDonorMidpoint a b i - a ≤ L / 2 := by
      rw [hm]
      linarith [(htime i).1]
    have hratio := deep_donor_mesh_volume_factor
      (d := d) hs hL N hN0 hmlo hmhi
    simpa [deepDonorLength, deepDonorPitch, deepDonorRadius,
      deepDonorAverageRadius, deepDonorExponent, L, p] using hratio

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
