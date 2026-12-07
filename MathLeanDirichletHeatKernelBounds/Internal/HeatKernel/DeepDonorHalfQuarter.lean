/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DeepDonorPhysicalStrip
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DeepDonorMesh
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! The exterior integral on the exact half-quarter strip at every interior depth. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
open MeasureTheory Metric Set

/-- Division by the volume of the averaging ball cancels its spatial scale. -/
private theorem donor_integral_le_of_volume {d : ℕ} (hd : 0 < d)
    {ρ I C q H P : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (y : Space d) (hI : volume.real (ball y ρ) * I ≤ C * q * P)
    (hq : q ≤ H * ρ ^ d) :
    I ≤ (C * H / (volume : Measure (Space d)).real (ball 0 1)) * P := by
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hvol := ball_volume_real_eq_radius_pow hd y hρ
  rw [hvol] at hI
  change I ≤ (C * H / V) * P
  apply le_of_mul_le_mul_left (a := ρ ^ d * V) _ (mul_pos (pow_pos hρ _) hV)
  calc
    _ ≤ C * q * P := hI
    _ ≤ C * (H * ρ ^ d) * P := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq hC) hP
    _ = (ρ ^ d * V) * ((C * H / V) * P) := by field_simp [hV.ne']

/-- Estimate the full half-to-three-quarters donor interval on bounded open sets. -/
theorem dirichlet_reversed_kernel_half_quarter_interior_integral_bounded_open_exists
    {d : ℕ} (hd : 0 < d) {s lower upper depth ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hDepth : 0 < depth) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω),
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK
        hlower hupper ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ
        hBounded hK hlower hupper ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b)
          (hb : b ≤ 1) (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x : Ω),
          ∃ w : SpaceTime d → ℝ,
            (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ z : Ω,
              w (t, z.val) = (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2,
                sub_lt_self b ht.1, hb⟩⟩).density (x, z)) ∧
            (∀ z, z ∉ Ioc (0 : ℝ) b ×ˢ Ω → w z = 0) ∧
            ∀ y : Ω, depth * (b - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω y.val →
              let L := b - a
              let T := Ioo (L / 2) (3 * L / 4) ×ˢ (ball y.val (ε * L ^ (1 / (2 * s))))ᶜ
              let F (z : SpaceTime d) := w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)
              IntegrableOn F T ∧ (∫ z in T, F z) ≤
                C * (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
  obtain ⟨C, θ, hC, hθ, hStrip⟩ := dirichlet_deep_donor_physical_strip_bounded_open_exists
    hd hs hs₁ hds hlower hupper hDepth
  obtain ⟨N, hN, hNsmall⟩ := deep_donor_mesh_count hs hs₁ hθ hDepth hε
  have hNpos : 0 < N := by omega
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hNpos
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  let H := (8 * (N : ℝ) ^ deepDonorExponent s) ^ d
  have hH : 0 < H := by dsimp only [H]; positivity
  let c := C * H / V
  have hc : 0 < c := div_pos (mul_pos hC hH) hV
  refine ⟨(N : ℝ) * c, mul_pos hNr hc, ?_⟩
  intro Ω hΩ hBounded K hK S P Q k hComp a b ha hab hb x
  obtain ⟨w, hw, hwZero, hEstimate⟩ := hStrip Ω hΩ hBounded K hK
    k hComp b (ha.trans_lt hab) hb x
  refine ⟨w, hw, hwZero, ?_⟩
  intro y hy L T F
  let e := ε * L ^ (1 / (2 * s))
  let p := deepDonorPitch N a b
  let r := deepDonorRadius N s a b
  let ρ := deepDonorAverageRadius N s a b
  let m := deepDonorMidpoint (N := N) a b
  let τ := deepDonorTau (N := N) a b
  let D := (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y)
  let J (i : Fin N) := Ioo (τ i - (19 / 16) * p) (τ i - (13 / 16) * p)
  let A (i : Fin N) := J i ×ˢ (ball y.val e)ᶜ
  have hD : 0 ≤ D := (k _).nonnegative (x, y)
  have hp : 0 < p := div_pos (sub_pos.mpr hab) hNr
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  have hρ : 0 < ρ := div_pos hr (by norm_num)
  have hpower : r ^ (2 * s) = p := by
    change (p ^ (1 / (2 * s))) ^ (2 * s) = p
    rw [← Real.rpow_mul hp.le, one_div_mul_cancel (by positivity : (2 : ℝ) * s ≠ 0),
      Real.rpow_one]
  obtain ⟨hm, hcover, hcollar, hrad, hvol⟩ := deep_donor_mesh_at_scale hd hs hs₁ hθ
    hDepth hε N hN hNsmall a b hab
  have htime (i : Fin N) : b - m i = τ i := by
    change b - (b - τ i) = τ i
    ring
  have hF (z : SpaceTime d) : 0 ≤ F z := by
    by_cases hz : z ∈ Ioc (0 : ℝ) b ×ˢ Ω
    · let v : Ω := ⟨z.2, hz.2⟩
      have hval := hw z.1 hz.1 v
      change w (z.1, z.2) = _ at hval
      exact div_nonneg (hval.ge.trans' ((k _).nonnegative (x, v)))
        (Real.rpow_nonneg (norm_nonneg _) _)
    · dsimp only [F]
      rw [hwZero z hz, zero_div]
  have hsub : T ⊆ ⋃ i, A i := by
    intro z hz
    obtain ⟨i, hi⟩ := (hcover z.1).mp ⟨hz.1.1.le, hz.1.2⟩
    obtain ⟨hleft, hright⟩ := hcollar i z.1 hi
    apply mem_iUnion.mpr
    refine ⟨i, ⟨?_, ?_⟩, hz.2⟩
    · change τ i - (19 / 16) * p < z.1
      change τ i - 19 * p / 16 < z.1 at hleft
      linarith only [hleft]
    · change z.1 < τ i - (13 / 16) * p
      change z.1 < τ i - 13 * p / 16 at hright
      linarith only [hright]
  have hA (i : Fin N) : IntegrableOn F (A i) ∧ (∫ z in A i, F z) ≤ c * D := by
    obtain ⟨_, _, ham, hmb, hgap⟩ := hm i
    obtain ⟨havg, he, hfit⟩ := hrad i
    have hball : ball y.val (ρ + 16 * r / 7) ⊆ Ω :=
      (ball_subset_ball (hfit.trans hy)).trans
        (ball_boundaryDistance_subset y.property hΩ (boundedDomain_compl_nonempty hd hBounded))
    have hroom : (3 / 2) * r ^ (2 * s) < b - m i := by
      rw [hpower, htime]
      change 3 * p / 2 < τ i at hgap
      linarith only [hgap]
    have hstrip := hEstimate a (m i) ha ham hmb y hy r ρ e hr hρ hroom hball he havg
    dsimp only at hstrip
    rw [hpower, htime] at hstrip
    refine ⟨hstrip.1, ?_⟩
    apply donor_integral_le_of_volume hd hρ hC.le hD y.val hstrip.2
    exact (div_le_iff₀ (pow_pos hρ d)).mp (hvol i)
  obtain ⟨hint, hsum⟩ := positive_integral_le_sum_of_finite_cover volume F hF A hsub
    (fun _ => c * D) hA
  refine ⟨hint, ?_⟩
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc] using hsum

/-- The constant is fixed for any positive interior depth and any positive exterior
radius coefficient. The same reflected transition row is used for the full interval. -/
theorem dirichlet_reversed_kernel_half_quarter_interior_integral_uniform_exists
    {d : ℕ} (hd : 0 < d) {s lower upper depth ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hDepth : 0 < depth) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (α σ : ℝ) (_hα : 0 < α) (_hαs : α < s) (_hσ : 0 < σ) (_hσs : σ < s),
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
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b)
          (hb : b ≤ 1) (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x : Ω),
          ∃ w : SpaceTime d → ℝ,
            (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ z : Ω,
              w (t, z.val) = (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2,
                sub_lt_self b ht.1, hb⟩⟩).density (x, z)) ∧
            (∀ z, z ∉ Ioc (0 : ℝ) b ×ˢ Ω → w z = 0) ∧
            ∀ y : Ω, depth * (b - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω y.val →
              let L := b - a
              let T := Ioo (L / 2) (3 * L / 4) ×ˢ (ball y.val (ε * L ^ (1 / (2 * s))))ᶜ
              let F (z : SpaceTime d) := w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)
              IntegrableOn F T ∧ (∫ z in T, F z) ≤
                C * (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
  obtain ⟨C, hC, h⟩ :=
    dirichlet_reversed_kernel_half_quarter_interior_integral_bounded_open_exists hd hs hs₁ hds
      hlower hupper hDepth hε
  refine ⟨C, hC, ?_⟩
  intro α σ hα hαs hσ hσs Ω Ω' hΩ hBounded hΩ' hSub K hK hKH
  exact h Ω hΩ.1 hBounded K hK

/-- Specialization to fixed domain and coefficient regularity exponents. -/
theorem dirichlet_reversed_kernel_half_quarter_interior_integral_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper depth ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hDepth : 0 < depth) (hε : 0 < ε) :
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
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b)
          (hb : b ≤ 1) (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x : Ω),
          ∃ w : SpaceTime d → ℝ,
            (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ z : Ω,
              w (t, z.val) = (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2,
                sub_lt_self b ht.1, hb⟩⟩).density (x, z)) ∧
            (∀ z, z ∉ Ioc (0 : ℝ) b ×ˢ Ω → w z = 0) ∧
            ∀ y : Ω, depth * (b - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω y.val →
              let L := b - a
              let T := Ioo (L / 2) (3 * L / 4) ×ˢ (ball y.val (ε * L ^ (1 / (2 * s))))ᶜ
              let F (z : SpaceTime d) := w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)
              IntegrableOn F T ∧ (∫ z in T, F z) ≤
                C * (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
  obtain ⟨C, hC, h⟩ := dirichlet_reversed_kernel_half_quarter_interior_integral_uniform_exists
    hd hs hs₁ hds hlower hupper hDepth hε
  exact ⟨C, hC, h α σ hα hαs hσ hσs⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
