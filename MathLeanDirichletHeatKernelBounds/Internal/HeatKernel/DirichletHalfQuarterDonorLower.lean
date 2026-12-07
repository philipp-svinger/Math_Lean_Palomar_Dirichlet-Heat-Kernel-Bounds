/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.KernelDonorLongBridge
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.HalfQuarterDonorLower
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! The actual near-diagonal column supplies the donor in the half-quarter exterior integral. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set Variational

/-- Lower bound on the weighted donor integral on bounded open sets. -/
theorem dirichlet_half_quarter_donor_lower_integral_bounded_open_exists
    {d : ℕ} (hd : 0 < d) {s lower upper depth sep ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hDepth : 0 < depth) (hε : 0 < ε) (hsep : ε < sep) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω),
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) :=
        dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1)
          (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) =
              ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a b : ℝ) (_ha : 0 ≤ a) (_hab : a < b) (hb : b ≤ 1) (x y : Ω),
          let L := b - a
          let ℓ := L ^ (1 / (2 * s))
          let J := Ioo (L / 2) (3 * L / 4)
          let T := J ×ˢ (ball y.val (ε * ℓ))ᶜ
          depth * ℓ ≤ boundaryDistance Ω x.val →
          sep * ℓ ≤ dist x.val y.val →
          ∀ w : SpaceTime d → ℝ,
            (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ z : Ω,
              w (t, z.val) = (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2,
                sub_lt_self b ht.1, hb⟩⟩).density (x, z)) →
            (∀ z, z ∉ Ioc (0 : ℝ) b ×ˢ Ω → w z = 0) →
            IntegrableOn (fun z : SpaceTime d => w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)) T →
            c * L / dist x.val y.val ^ ((d : ℝ) + 2 * s) ≤
              ∫ z : SpaceTime d in T, w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s) := by
  obtain ⟨κ, m, hκ, hm, hnear⟩ := dirichlet_shifted_near_diagonal_lower_bounded_open_exists hd hs
    hs₁ hds
    hlower hupper (depth := depth / 2) (by positivity)
  let p := 1 / (2 * s)
  have hp : 0 < p := by dsimp [p]; positivity
  let θ := min (depth / 4) κ
  have hθ : 0 < θ := lt_min (by positivity) hκ
  let η := min (sep - ε) (θ * (1 / 2 : ℝ) ^ p)
  have hη : 0 < η := lt_min (sub_pos.mpr hsep) (mul_pos hθ (Real.rpow_pos_of_pos (by norm_num) _))
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let c := m * η ^ d * V / (4 * (2 : ℝ) ^ ((d : ℝ) + 2 * s))
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro Ω hΩ hB K hK S P Q k hComp a b ha hab hb x y L ℓ J T hx hxy w hw hzero hInt
  have hL : 0 < L := sub_pos.mpr hab
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hL _
  have hLb : L ≤ b := by dsimp only [L]; linarith only [ha]
  have hrad : η * ℓ + ε * ℓ ≤ dist x.val y.val := by
    apply le_trans _ hxy
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [show η ≤ sep - ε from min_le_left _ _])
      hℓ.le
  have htime (t : ℝ) (ht : t ∈ J) : t ∈ Ioc (0 : ℝ) b ∧ t < L := by
    have h1 := ht.1
    have h2 := ht.2
    change L / 2 < t at h1
    change t < 3 * L / 4 at h2
    exact ⟨⟨by linarith only [h1, hL], by linarith only [h2, hL, hLb]⟩, by linarith only [h2, hL]⟩
  have hnn (t : ℝ) (ht : t ∈ J) (z : Space d) : 0 ≤ w (t,z) := by
    by_cases hz : z ∈ Ω
    · let z' : Ω := ⟨z,hz⟩
      have hh := hw t (htime t ht).1 z'
      exact hh.ge.trans' ((k _).nonnegative (x,z'))
    · rw [hzero (t,z) (fun h => hz h.2)]
  have hdonor (t : ℝ) (ht : t ∈ J) (z : Space d) (hz : z ∈ ball x.val (η * ℓ)) :
      m / ℓ ^ d ≤ w (t, z) := by
    obtain ⟨htb, htL⟩ := htime t ht
    obtain ⟨hX, hball, hpoint⟩ := long_bridge_ball_geometry hd hs hDepth
      (show θ ≤ depth / 4 from min_le_left _ _) (show θ ≤ κ from min_le_right _ _)
      (a := 0) (m := t) (b := L) htb.1 htL Ω hΩ hB x (by simpa only [sub_zero] using hx)
    simp only [sub_zero] at hX hball hpoint
    have htPow : (1 / 2 : ℝ) ^ p * ℓ ≤ t ^ p := by
      rw [show (1 / 2 : ℝ) ^ p * ℓ = (L / 2) ^ p by
        rw [show L / 2 = (1 / 2 : ℝ) * L by ring, Real.mul_rpow (by norm_num) hL.le]]
      exact Real.rpow_le_rpow (by positivity) ht.1.le hp.le
    have hfit : η * ℓ ≤ θ * t ^ p := by
      calc
        _ ≤ (θ * (1 / 2 : ℝ) ^ p) * ℓ := mul_le_mul_of_nonneg_right (min_le_right _ _) hℓ.le
        _ = θ * ((1 / 2 : ℝ) ^ p * ℓ) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left htPow hθ.le
    have hzFit : z ∈ ball x.val (θ * t ^ p) := ball_subset_ball hfit hz
    let z' : Ω := ⟨z, hball hzFit⟩
    obtain ⟨hZ, hdist⟩ := hpoint z hzFit
    have hxt : (depth / 2) * t ^ p ≤ boundaryDistance Ω x.val :=
      (mul_le_mul_of_nonneg_right (by linarith only [hDepth] : depth / 2 ≤ depth)
        (Real.rpow_nonneg htb.1.le _)).trans hX
    have htimeEq : b - (b - t) = t := by ring
    have hNear := hnear Ω hΩ hB K hK k hComp (b - t) b
      (sub_nonneg.mpr htb.2) (sub_lt_self b htb.1) hb x z' (by rw [htimeEq]; exact le_min hxt hZ)
      (by rw [htimeEq]; exact hdist)
    rw [htimeEq] at hNear
    have htp : t ^ p ≤ ℓ := Real.rpow_le_rpow htb.1.le htL.le hp.le
    exact (div_le_div_of_nonneg_left hm.le (pow_pos (Real.rpow_pos_of_pos htb.1 _) d)
      (pow_le_pow_left₀ (Real.rpow_nonneg htb.1.le _) htp d)).trans
      (hNear.trans_eq (hw t htb z').symm)
  exact half_quarter_exterior_integral_ge_of_donor hd hs hL hℓ hη hm.le (mul_pos hε hℓ)
    x.val y.val w hrad
    hnn hdonor hInt

/-- A near-diagonal lower bound for the same kernel family gives the stable-order lower bound on
the weighted integral over the full donor interval. -/
theorem dirichlet_half_quarter_donor_lower_integral_uniform_exists
    {d : ℕ} (hd : 0 < d) {s lower upper depth sep ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hDepth : 0 < depth) (hε : 0 < ε) (hsep : ε < sep) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (α σ : ℝ) (_hα : 0 < α) (_hαs : α < s) (_hσ : 0 < σ) (_hσs : σ < s),
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
        (hBounded : Bornology.IsBounded Ω),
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
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1)
          (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) =
              ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a b : ℝ) (_ha : 0 ≤ a) (_hab : a < b) (hb : b ≤ 1) (x y : Ω),
          let L := b - a
          let ℓ := L ^ (1 / (2 * s))
          let J := Ioo (L / 2) (3 * L / 4)
          let T := J ×ˢ (ball y.val (ε * ℓ))ᶜ
          depth * ℓ ≤ boundaryDistance Ω x.val →
          sep * ℓ ≤ dist x.val y.val →
          ∀ w : SpaceTime d → ℝ,
            (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ z : Ω,
              w (t, z.val) = (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2,
                sub_lt_self b ht.1, hb⟩⟩).density (x, z)) →
            (∀ z, z ∉ Ioc (0 : ℝ) b ×ˢ Ω → w z = 0) →
            IntegrableOn (fun z : SpaceTime d => w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)) T →
            c * L / dist x.val y.val ^ ((d : ℝ) + 2 * s) ≤
              ∫ z : SpaceTime d in T, w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s) := by
  obtain ⟨c, hc, h⟩ := dirichlet_half_quarter_donor_lower_integral_bounded_open_exists hd hs hs₁
    hds hlower hupper hDepth hε hsep
  refine ⟨c, hc, ?_⟩
  intro α σ hα hαs hσ hσs Ω Ω' hΩ hBounded hΩ' hSub K hK hKH
  exact h Ω hΩ.1 hBounded K hK

/-- Specialization to fixed domain and coefficient regularity exponents. -/
theorem dirichlet_half_quarter_donor_lower_integral_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper depth sep ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hDepth : 0 < depth) (hε : 0 < ε) (hsep : ε < sep) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
        (hBounded : Bornology.IsBounded Ω),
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
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1)
          (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) =
              ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a b : ℝ) (_ha : 0 ≤ a) (_hab : a < b) (hb : b ≤ 1) (x y : Ω),
          let L := b - a
          let ℓ := L ^ (1 / (2 * s))
          let J := Ioo (L / 2) (3 * L / 4)
          let T := J ×ˢ (ball y.val (ε * ℓ))ᶜ
          depth * ℓ ≤ boundaryDistance Ω x.val →
          sep * ℓ ≤ dist x.val y.val →
          ∀ w : SpaceTime d → ℝ,
            (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ z : Ω,
              w (t, z.val) = (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2,
                sub_lt_self b ht.1, hb⟩⟩).density (x, z)) →
            (∀ z, z ∉ Ioc (0 : ℝ) b ×ˢ Ω → w z = 0) →
            IntegrableOn (fun z : SpaceTime d => w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)) T →
            c * L / dist x.val y.val ^ ((d : ℝ) + 2 * s) ≤
              ∫ z : SpaceTime d in T, w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s) := by
  obtain ⟨c, hc, h⟩ := dirichlet_half_quarter_donor_lower_integral_uniform_exists
    hd hs hs₁ hds hlower hupper hDepth hε hsep
  exact ⟨c, hc, h α σ hα hαs hσ hσs⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
