/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.KernelDonorLongBridge
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ExteriorTailDonorAverage
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.PositiveFiniteStripCover
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.CanonicalTailIntegralMean

/-! A physical exterior strip bound assembled from the reflected short-time
Harnack mean and the long Chapman bridge. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set
open scoped ENNReal

/-- A physical strip of the reflected row controls the donor integral on a bounded open set. -/
theorem dirichlet_deep_donor_physical_strip_bounded_open_exists
    {d : ℕ} (hd : 0 < d) {s lower upper depth : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hDepth : 0 < depth) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧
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
        ∀ (b : ℝ) (hb₀ : 0 < b) (hb₁ : b ≤ 1) (x : Ω),
          ∃ w : SpaceTime d → ℝ,
            (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ y : Ω,
              w (t, y.val) =
                (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2,
                  sub_lt_self b ht.1, hb₁⟩⟩).density (x, y)) ∧
            (∀ z, z ∉ Ioc (0 : ℝ) b ×ˢ Ω → w z = 0) ∧
            ∀ (a m : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b)
              (y : Ω),
              depth * (b - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω y.val →
              ∀ (r ρ e : ℝ),
                0 < r → 0 < ρ →
                (3 / 2) * r ^ (2 * s) < b - m →
                ball y.val (ρ + 16 * r / 7) ⊆ Ω →
                r / 8 + ρ ≤ e →
                ρ ≤ θ * (m - a) ^ (1 / (2 * s)) →
              let p := r ^ (2 * s)
              let T := b - m
              let J := Ioo (T - (19 / 16) * p) (T - (13 / 16) * p)
              let A := J ×ˢ (ball y.val e)ᶜ
              IntegrableOn
                  (fun z : SpaceTime d =>
                    w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)) A ∧
                volume.real (ball y.val ρ) *
                    (∫ z in A,
                      w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)) ≤
                  C * (m - a) ^ ((d : ℝ) / (2 * s)) *
                    (k ⟨(a, b), ⟨ha, ham.trans hmb, hb₁⟩⟩).density (x, y) := by
  obtain ⟨Cmean, hCmean, hMeanRows⟩ :=
    dirichlet_reversed_kernel_shifted_time_mean_harnack_bounded_open_exists hd hs hs₁ hds
      hlower hupper
  obtain ⟨Cbridge, θ, hCbridge, hθ, hBridgeRows⟩ :=
    dirichlet_long_bridge_pointwise_to_average_bounded_open_exists hd hs hs₁ hds
      hlower hupper hDepth
  let ν : ℝ := (d : ℝ) + 2 * s
  let c := ((3 / 8 : ℝ) * (8 : ℝ) ^ (2 * s)) * Cmean
  have hc : 0 < c := by dsimp only [c]; positivity
  let C : ℝ := ((2 : ℝ) ^ ν * c) * Cbridge
  have hC : 0 < C := by
    dsimp [C, ν]
    positivity
  refine ⟨C, θ, hC, hθ, ?_⟩
  intro Ω hΩ hBounded K hK S P Q k hComp b hb₀ hb₁ x
  obtain ⟨w, hW, hWZero, _⟩ :=
    hMeanRows Ω hΩ hBounded K hK k hComp
      0 b le_rfl hb₀ hb₁ x
  refine ⟨w, hW, hWZero, ?_⟩
  intro a m ha ham hmb y hInterior r ρ e hr hρ htime hBall hroom hρscale
  let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb₁⟩⟩
  let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb₁⟩⟩
  let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb₁⟩⟩
  let p : ℝ := r ^ (2 * s)
  let T : ℝ := b - m
  let J : Set ℝ := Ioo (T - (19 / 16) * p) (T - (13 / 16) * p)
  let A : Set (SpaceTime d) := J ×ˢ (ball y.val e)ᶜ
  let H : Space d → ℝ := fun z => (k mb).row x z
  have hm : 0 ≤ m := ha.trans ham.le
  have hp : 0 < p := Real.rpow_pos_of_pos hr _
  have hT : 0 < T := sub_pos.mpr hmb
  have htime' : (3 / 2) * p < T := by
    simpa only [p, T] using htime
  have hJlower : 0 < T - (19 / 16) * p := by
    nlinarith [htime', hp]
  have hJupper : T - (13 / 16) * p < b := by
    dsimp [T]
    nlinarith [hm, hp]
  have hJtime : J ⊆ Ioc (0 : ℝ) b := fun _ ht =>
    ⟨hJlower.trans ht.1, ht.2.le.trans hJupper.le⟩
  have hJmeas : MeasurableSet J := measurableSet_Ioo
  have hCenterBall (z : Space d) (hz : z ∈ ball y.val ρ) : ball z (16 * r / 7) ⊆ Ω :=
    (ball_subset_ball' (by linarith only [mem_ball.mp hz])).trans hBall
  have hCenterInΩ (z : Space d) (hz : z ∈ ball y.val ρ) : z ∈ Ω := by
    exact hCenterBall z hz (mem_ball_self (by positivity : 0 < 16 * r / 7))
  have hHarmonicRows := hMeanRows Ω hΩ hBounded K hK k hComp
    m b hm hmb hb₁ x
  obtain ⟨wm, hWm, hWmZero, hStripM⟩ := hHarmonicRows
  have hProfileEq : wm = w := by
    funext q
    by_cases hq : q ∈ Ioc (0 : ℝ) b ×ˢ Ω
    · rcases hq with ⟨ht, hz⟩
      let z : Ω := ⟨q.2, hz⟩
      exact (hWm q.1 ht z).trans (hW q.1 ht z).symm
    · rw [hWmZero q hq, hWZero q hq]
  have hHnonneg (z : Space d) : 0 ≤ H z := by
    by_cases hz : z ∈ Ω
    · let z' : Ω := ⟨z, hz⟩
      simpa only [H, ContinuousEndpointKernel.row, kernelSectionZero_of_mem _ hz]
        using (k mb).nonnegative (x, z')
    · simp [H, ContinuousEndpointKernel.row, kernelSectionZero, hz]
  have hWnonneg : ∀ t ∈ J, ∀ z, 0 ≤ w (t, z) := by
    intro t ht z
    by_cases hz : z ∈ Ω
    · let z' : Ω := ⟨z, hz⟩
      rw [hW t (hJtime ht) z']
      exact (k ⟨(b - t, b), ⟨sub_nonneg.mpr (hJtime ht).2,
        sub_lt_self b (hJtime ht).1, hb₁⟩⟩).nonnegative (x, z')
    · have hzout : (t, z) ∉ Ioc (0 : ℝ) b ×ˢ Ω := by
        rintro ⟨_, hzΩ⟩
        exact hz hzΩ
      rw [hWZero (t, z) hzout]
  let μ : Measure (Space d) := volume.restrict Ω
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hBounded.measure_lt_top.ne
  have hHμ : Integrable H μ := ((k mb).row_data x).1.integrable (by norm_num)
  have hHOn : IntegrableOn H Ω := hHμ
  have hHOff : IntegrableOn H Ωᶜ := by
    apply (integrableOn_zero (μ := volume) (s := Ωᶜ)).congr_fun
    · intro z hz
      change z ∉ Ω at hz
      simp [H, ContinuousEndpointKernel.row, kernelSectionZero, hz]
    · exact hΩ.measurableSet.compl
  have hHAll : IntegrableOn H Set.univ := by
    have h := hHOn.union hHOff
    simpa using h
  have hHsmall : IntegrableOn H (ball y.val ρ) :=
    hHAll.mono_set (subset_univ _)
  have hStripAtEveryCenter : ∀ z ∈ ball y.val ρ,
      let B := J ×ˢ (ball z (r / 8))ᶜ
      IntegrableOn
          (fun q : SpaceTime d => w q / ‖q.2 - z‖ ^ ν) B ∧
        (∫ q in B, w q / ‖q.2 - z‖ ^ ν) ≤ c * H z := by
    intro z hz
    let zΩ : Ω := ⟨z, hCenterInΩ z hz⟩
    have hStripZ := hStripM zΩ r hr htime (hCenterBall z hz)
    rw [hProfileEq] at hStripZ
    let Bz : Set (SpaceTime d) := J ×ˢ (ball z (r / 8))ᶜ
    let Iz : ℝ := ∫ q in Bz, w q / ‖q.2 - z‖ ^ ν
    have hIzInt : IntegrableOn
        (fun q : SpaceTime d => w q / ‖q.2 - z‖ ^ ν) Bz := by
      simpa [Bz, J, T, p, ν] using hStripZ.1
    have hIzMean : ((r / 8) ^ (2 * s) * Iz) / ((3 / 8 : ℝ) * r ^ (2 * s)) ≤
        Cmean * H z := by
      simpa only [Iz, Bz, J, T, p, ν, H, ContinuousEndpointKernel.row,
        kernelSectionZero_of_mem _ (hCenterInΩ z hz)] using hStripZ.2
    have hIzBound : Iz ≤ c * H z := by
      simpa only [c, mul_assoc] using positive_tail_strip_remove_time_mean hr hIzMean
    exact ⟨hIzInt, by simpa [Iz, Bz] using hIzBound⟩
  obtain ⟨hFinalInt, hFinalAverage⟩ :=
    positive_exterior_strip_le_donor_ball_integral
      (show 0 ≤ ν by dsimp [ν]; positivity)
      (show 0 < r / 8 by positivity) hρ hroom y.val J hJmeas w hWnonneg
      H hHsmall hStripAtEveryCenter
  have hBridge := hBridgeRows Ω hΩ hBounded K hK k hComp
    a m b ha ham hmb hb₁ x y hInterior
  let Bbridge : Set (Space d) :=
    ball y.val (θ * (m - a) ^ (1 / (2 * s)))
  have hSmallBall : ball y.val ρ ⊆ Bbridge := by
    exact ball_subset_ball hρscale
  have hBridgeInt : IntegrableOn H Bbridge :=
    hHAll.mono_set (subset_univ _)
  have hBallIntegralMono :
      (∫ z in ball y.val ρ, H z) ≤ ∫ z in Bbridge, H z := by
    apply setIntegral_mono_set hBridgeInt
    · exact ae_restrict_of_forall_mem measurableSet_ball
        (fun z _ => hHnonneg z)
    · exact Filter.Eventually.of_forall hSmallBall
  have hBridgeAverage :
      (∫ z in Bbridge, H z) ≤
        Cbridge * (m - a) ^ ((d : ℝ) / (2 * s)) *
          (k ab).density (x, y) := by
    simpa only [Bbridge, H, mb, ab] using hBridge
  have hSmallAverage := hBallIntegralMono.trans hBridgeAverage
  have hCoeff : 0 ≤ (2 : ℝ) ^ ν * c :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) hc.le
  refine ⟨by simpa [A, J, T, p, ν] using hFinalInt, ?_⟩
  calc
    volume.real (ball y.val ρ) *
        (∫ z in A, w z / ‖z.2 - y.val‖ ^ ν) ≤
      ((2 : ℝ) ^ ν * c) * (∫ z in ball y.val ρ, H z) := by
        simpa [A, J, T, p, ν] using hFinalAverage
    _ ≤ ((2 : ℝ) ^ ν * c) *
        (Cbridge * (m - a) ^ ((d : ℝ) / (2 * s)) *
          (k ab).density (x, y)) :=
      mul_le_mul_of_nonneg_left hSmallAverage hCoeff
    _ = C * (m - a) ^ ((d : ℝ) / (2 * s)) *
          (k ab).density (x, y) := by
      dsimp [C]
      ring

/-- One canonical reflected row controls every donor-centered physical strip.
The row is chosen once from `(b,x)`. For each intermediate time, its strip
profile is compared with the canonical column profile on the domain and with
zero off the domain. -/
theorem dirichlet_deep_donor_physical_strip_uniform_exists
    {d : ℕ} (hd : 0 < d) {s lower upper depth : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hDepth : 0 < depth) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧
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
        ∀ (b : ℝ) (hb₀ : 0 < b) (hb₁ : b ≤ 1) (x : Ω),
          ∃ w : SpaceTime d → ℝ,
            (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ y : Ω,
              w (t, y.val) =
                (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2,
                  sub_lt_self b ht.1, hb₁⟩⟩).density (x, y)) ∧
            (∀ z, z ∉ Ioc (0 : ℝ) b ×ˢ Ω → w z = 0) ∧
            ∀ (a m : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b)
              (y : Ω),
              depth * (b - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω y.val →
              ∀ (r ρ e : ℝ),
                0 < r → 0 < ρ →
                (3 / 2) * r ^ (2 * s) < b - m →
                ball y.val (ρ + 16 * r / 7) ⊆ Ω →
                r / 8 + ρ ≤ e →
                ρ ≤ θ * (m - a) ^ (1 / (2 * s)) →
              let p := r ^ (2 * s)
              let T := b - m
              let J := Ioo (T - (19 / 16) * p) (T - (13 / 16) * p)
              let A := J ×ˢ (ball y.val e)ᶜ
              IntegrableOn
                  (fun z : SpaceTime d =>
                    w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)) A ∧
                volume.real (ball y.val ρ) *
                    (∫ z in A,
                      w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)) ≤
                  C * (m - a) ^ ((d : ℝ) / (2 * s)) *
                    (k ⟨(a, b), ⟨ha, ham.trans hmb, hb₁⟩⟩).density (x, y) := by
  obtain ⟨C, θ, hC, hθ, h⟩ := dirichlet_deep_donor_physical_strip_bounded_open_exists hd hs hs₁
    hds hlower hupper hDepth
  refine ⟨C, θ, hC, hθ, ?_⟩
  intro α σ hα hαs hσ hσs Ω Ω' hΩ hBounded hΩ' hSub K hK hKH
  exact h Ω hΩ.1 hBounded K hK

/-- Specialization to fixed domain and coefficient regularity exponents. -/
theorem dirichlet_deep_donor_physical_strip_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper depth : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hDepth : 0 < depth) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧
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
        ∀ (b : ℝ) (hb₀ : 0 < b) (hb₁ : b ≤ 1) (x : Ω),
          ∃ w : SpaceTime d → ℝ,
            (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ y : Ω,
              w (t, y.val) =
                (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2,
                  sub_lt_self b ht.1, hb₁⟩⟩).density (x, y)) ∧
            (∀ z, z ∉ Ioc (0 : ℝ) b ×ˢ Ω → w z = 0) ∧
            ∀ (a m : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b)
              (y : Ω),
              depth * (b - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω y.val →
              ∀ (r ρ e : ℝ),
                0 < r → 0 < ρ →
                (3 / 2) * r ^ (2 * s) < b - m →
                ball y.val (ρ + 16 * r / 7) ⊆ Ω →
                r / 8 + ρ ≤ e →
                ρ ≤ θ * (m - a) ^ (1 / (2 * s)) →
              let p := r ^ (2 * s)
              let T := b - m
              let J := Ioo (T - (19 / 16) * p) (T - (13 / 16) * p)
              let A := J ×ˢ (ball y.val e)ᶜ
              IntegrableOn
                  (fun z : SpaceTime d =>
                    w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)) A ∧
                volume.real (ball y.val ρ) *
                    (∫ z in A,
                      w z / ‖z.2 - y.val‖ ^ ((d : ℝ) + 2 * s)) ≤
                  C * (m - a) ^ ((d : ℝ) / (2 * s)) *
                    (k ⟨(a, b), ⟨ha, ham.trans hmb, hb₁⟩⟩).density (x, y) := by
  obtain ⟨C, θ, hC, hθ, h⟩ := dirichlet_deep_donor_physical_strip_uniform_exists
    hd hs hs₁ hds hlower hupper hDepth
  exact ⟨C, θ, hC, hθ, h α σ hα hαs hσ hσs⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
