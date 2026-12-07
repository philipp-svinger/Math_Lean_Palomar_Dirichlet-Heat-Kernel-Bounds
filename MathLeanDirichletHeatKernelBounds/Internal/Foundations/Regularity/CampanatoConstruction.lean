/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicCampanato

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.ParabolicCampanato

open Set Metric MeasureTheory
open scoped NNReal ENNReal

variable {d : ℕ}

/-- Nearby centers with genuine C6 oscillation have quantitatively close
limiting values. The common cylinder is supplied by the proved backward
cylinder geometry, including the sub-half-order case. -/
theorem nearby_campanato_values
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (t₁ t₂ : ℝ) (x₁ x₂ : Space d) (u : SpaceTime d → ℝ)
    (r c M β C f₁ f₂ : ℝ) (hr : 0 < r) (hc : 0 < c)
    (ht : |t₁ - t₂| ≤ r ^ (2 * s)) (hx : ‖x₁ - x₂‖ ≤ r)
    (hu : IntegrableOn u
      (centeredCylinder s D (max t₁ t₂) x₁ (cylinderEnlargementFactor s * r)) volume)
    (hlower₁ : c * r ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₁ x₁ r))
    (hlower₂ : c * r ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₂ x₂ r))
    (hosc : (∫ z in centeredCylinder s D (max t₁ t₂) x₁
      (cylinderEnlargementFactor s * r),
      |u z - cylinderAverage s D (max t₁ t₂) x₁
        (cylinderEnlargementFactor s * r) u| ∂volume) ≤
        M * (cylinderEnlargementFactor s * r) ^ (d + 2 * s + β))
    (happrox₁ : |f₁ - cylinderAverage s D t₁ x₁ r u| ≤ C * r ^ β)
    (happrox₂ : |f₂ - cylinderAverage s D t₂ x₂ r u| ≤ C * r ^ β) :
    c * r ^ (d + 2 * s) * |f₁ - f₂| ≤
      2 * (c * r ^ (d + 2 * s) * (C * r ^ β)) +
        2 * (M * (cylinderEnlargementFactor s * r) ^ (d + 2 * s + β)) := by
  have hsub := centeredCylinder_nearby_union_subset (D := D) hs hr ht hx
  have h₁ : centeredCylinder s D t₁ x₁ r ⊆
      centeredCylinder s D (max t₁ t₂) x₁ (cylinderEnlargementFactor s * r) :=
    fun _ hz => hsub (Or.inl hz)
  have h₂ : centeredCylinder s D t₂ x₂ r ⊆
      centeredCylinder s D (max t₁ t₂) x₁ (cylinderEnlargementFactor s * r) :=
    fun _ hz => hsub (Or.inr hz)
  have hR : 0 < cylinderEnlargementFactor s * r := by
    have hk := (cylinderEnlargementFactor_bounds hs).1
    exact mul_pos (by linarith) hr
  exact campanato_two_center_limit_bound hd s D t₁ t₂ (max t₁ t₂)
    x₁ x₂ x₁ u r (cylinderEnlargementFactor s * r) c M β C f₁ f₂
    hr hR hc h₁ h₂ hu hlower₁ hlower₂ hosc happrox₁ happrox₂

/-- The same genuine comparison gives an unweighted `r ^ β` estimate. -/
theorem nearby_campanato_holder
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (t₁ t₂ : ℝ) (x₁ x₂ : Space d) (u : SpaceTime d → ℝ)
    (r c M β C f₁ f₂ : ℝ) (hr : 0 < r) (hc : 0 < c)
    (ht : |t₁ - t₂| ≤ r ^ (2 * s)) (hx : ‖x₁ - x₂‖ ≤ r)
    (hu : IntegrableOn u
      (centeredCylinder s D (max t₁ t₂) x₁ (cylinderEnlargementFactor s * r)) volume)
    (hlower₁ : c * r ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₁ x₁ r))
    (hlower₂ : c * r ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₂ x₂ r))
    (hosc : (∫ z in centeredCylinder s D (max t₁ t₂) x₁
      (cylinderEnlargementFactor s * r),
      |u z - cylinderAverage s D (max t₁ t₂) x₁
        (cylinderEnlargementFactor s * r) u| ∂volume) ≤
        M * (cylinderEnlargementFactor s * r) ^ (d + 2 * s + β))
    (happrox₁ : |f₁ - cylinderAverage s D t₁ x₁ r u| ≤ C * r ^ β)
    (happrox₂ : |f₂ - cylinderAverage s D t₂ x₂ r u| ≤ C * r ^ β) :
    |f₁ - f₂| ≤
      (2 * C + 2 * M * cylinderEnlargementFactor s ^ (d + 2 * s + β) / c) *
        r ^ β := by
  have hsub := centeredCylinder_nearby_union_subset (D := D) hs hr ht hx
  have hκ : 0 < cylinderEnlargementFactor s := by
    have := (cylinderEnlargementFactor_bounds hs).1
    linarith
  exact campanato_two_center_holder_bound hd s D t₁ t₂ (max t₁ t₂)
    x₁ x₂ x₁ u r (cylinderEnlargementFactor s) c M β C f₁ f₂
    hr hκ hc (fun _ hz => hsub (Or.inl hz))
    (fun _ hz => hsub (Or.inr hz)) hu hlower₁ hlower₂ hosc happrox₁ happrox₂

/-- With zero oscillation and zero approximation error, nearby limiting
values agree exactly; there is no division by the data size. -/
theorem zero_data_nearby_values
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (t₁ t₂ : ℝ) (x₁ x₂ : Space d) (u : SpaceTime d → ℝ)
    (r c β f₁ f₂ : ℝ) (hr : 0 < r) (hc : 0 < c)
    (ht : |t₁ - t₂| ≤ r ^ (2 * s)) (hx : ‖x₁ - x₂‖ ≤ r)
    (hu : IntegrableOn u
      (centeredCylinder s D (max t₁ t₂) x₁ (cylinderEnlargementFactor s * r)) volume)
    (hlower₁ : c * r ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₁ x₁ r))
    (hlower₂ : c * r ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₂ x₂ r))
    (hosc : (∫ z in centeredCylinder s D (max t₁ t₂) x₁
      (cylinderEnlargementFactor s * r),
      |u z - cylinderAverage s D (max t₁ t₂) x₁
        (cylinderEnlargementFactor s * r) u| ∂volume) ≤ 0)
    (happrox₁ : |f₁ - cylinderAverage s D t₁ x₁ r u| ≤ 0)
    (happrox₂ : |f₂ - cylinderAverage s D t₂ x₂ r u| ≤ 0) :
    f₁ = f₂ := by
  have h := nearby_campanato_values hd s hs D t₁ t₂ x₁ x₂ u
    r c 0 β 0 f₁ f₂ hr hc ht hx hu hlower₁ hlower₂
    (by simpa using hosc) (by simpa using happrox₁) (by simpa using happrox₂)
  have hp : 0 < c * r ^ (d + 2 * s) :=
    mul_pos hc (Real.rpow_pos_of_pos hr _)
  have hzero : |f₁ - f₂| ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))

/-- The finite L¹ size on a larger region controls the fixed-radius mean,
which supplies the supremum term in the eventual full norm. -/
theorem base_mean_from_larger_region
    (hd : 0 < d) (s : ℝ) (D : Set (Space d))
    (t : ℝ) (x : Space d) (u : SpaceTime d → ℝ)
    (L : Set (SpaceTime d)) (R c N : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hsubset : centeredCylinder s D t x R ⊆ L)
    (hu : IntegrableOn u L volume)
    (hlower : c * R ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t x R))
    (hsize : (∫ z in L, |u z| ∂volume) ≤ N) :
    c * R ^ (d + 2 * s) * |cylinderAverage s D t x R u| ≤ N := by
  have hsmall : (∫ z in centeredCylinder s D t x R, |u z| ∂volume) ≤ N := by
    have hmono := setIntegral_mono_set hu.abs
      (Filter.Eventually.of_forall fun z => abs_nonneg (u z))
      hsubset.eventuallySubset
    exact hmono.trans hsize
  exact campanato_base_mean_bound hd s D t x u R c N hR hc
    (hu.mono_set hsubset) hlower hsmall

/-- Genuine oscillation, homogeneous density and one L¹ size on a larger
region produce a uniformly bounded Campanato candidate, including `M = 0`. -/
theorem actual_uniform_candidate_sup
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (A : Set (SpaceTime d)) (L : Set (SpaceTime d))
    (u : SpaceTime d → ℝ) (θ R c M β N : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hR : 0 < R)
    (hc : 0 < c) (hM : 0 ≤ M) (hβ : 0 < β)
    (hsubset : ∀ z : A, centeredCylinder s D z.val.1 z.val.2 R ⊆ L)
    (huL : IntegrableOn u L volume)
    (hlower : ∀ z : A, ∀ ρ, 0 < ρ → ρ ≤ R →
      c * ρ ^ (d + 2 * s) ≤
        (volume : Measure (SpaceTime d)).real
          (centeredCylinder s D z.val.1 z.val.2 ρ))
    (hosc : ∀ z : A, ∀ ρ, 0 < ρ → ρ ≤ R →
      (∫ w in centeredCylinder s D z.val.1 z.val.2 ρ,
        |u w - cylinderAverage s D z.val.1 z.val.2 ρ u| ∂volume) ≤
          M * ρ ^ (d + 2 * s + β))
    (hsize : (∫ w in L, |u w| ∂volume) ≤ N) :
    ∃ f : A → ℝ,
      ∀ z : A, c * R ^ (d + 2 * s) * |f z| ≤
        c * R ^ (d + 2 * s) *
          (((M / (c * θ ^ (d + 2 * s))) * R ^ β) / (1 - θ ^ β)) + N := by
  have hu : ∀ z : A, IntegrableOn u
      (centeredCylinder s D z.val.1 z.val.2 R) volume :=
    fun z => huL.mono_set (hsubset z)
  obtain ⟨f, _, hrate⟩ := campanato_geometric_means_limit
    hd s hs D A u θ R c M β hθ hθ1 hR hc hM hβ hu hlower hosc
  refine ⟨f, ?_⟩
  apply campanato_uniform_sup_bound hd s D A u f R c N
    (((M / (c * θ ^ (d + 2 * s))) * R ^ β) / (1 - θ ^ β))
    hR hc hu (fun z => hlower z R hR le_rfl)
  · intro z
    have hmono := setIntegral_mono_set huL.abs
      (Filter.Eventually.of_forall fun w => abs_nonneg (u w))
      (hsubset z).eventuallySubset
    exact hmono.trans hsize
  · intro z
    simpa using hrate z 0

/-- The Campanato representative satisfies the two-center estimate whenever the enlarged backward
cylinder is admissible. -/
theorem actual_nearby_candidate
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (A : Set (SpaceTime d)) (u : SpaceTime d → ℝ)
    (θ R c M β : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hR : 0 < R) (hc : 0 < c) (hM : 0 ≤ M) (hβ : 0 < β)
    (hu : ∀ z : A, IntegrableOn u
      (centeredCylinder s D z.val.1 z.val.2 R) volume)
    (hlower : ∀ z : A, ∀ ρ, 0 < ρ → ρ ≤ R →
      c * ρ ^ (d + 2 * s) ≤
        (volume : Measure (SpaceTime d)).real
          (centeredCylinder s D z.val.1 z.val.2 ρ))
    (hosc : ∀ z : A, ∀ ρ, 0 < ρ → ρ ≤ R →
      (∫ w in centeredCylinder s D z.val.1 z.val.2 ρ,
        |u w - cylinderAverage s D z.val.1 z.val.2 ρ u| ∂volume) ≤
          M * ρ ^ (d + 2 * s + β)) :
    ∃ f : A → ℝ,
      ∀ z w : A, ∀ r : ℝ, 0 < r →
        |z.val.1 - w.val.1| ≤ r ^ (2 * s) →
        ‖z.val.2 - w.val.2‖ ≤ r →
        cylinderEnlargementFactor s * r ≤ R →
        (max z.val.1 w.val.1, z.val.2) ∈ A →
        |f z - f w| ≤
          (2 * (((M / (c * θ ^ (d + 2 * s))) / (1 - θ ^ β) +
              M / (c * θ ^ (d + 2 * s))) / θ ^ β) +
            2 * M * cylinderEnlargementFactor s ^ (d + 2 * s + β) / c) *
              r ^ β := by
  obtain ⟨f, _, hrate⟩ := campanato_geometric_means_limit
    hd s hs D A u θ R c M β hθ hθ1 hR hc hM hβ hu hlower hosc
  have hall := campanato_geometric_limit_all_radii
    hd s hs D A u θ R c M β hθ hθ1 hR hc hM hβ hu hlower hosc f hrate
  refine ⟨f, ?_⟩
  intro z w r hr ht hx hrR hcommon
  have hk := (cylinderEnlargementFactor_bounds hs).1
  have hrR' : r ≤ R := by
    have : r ≤ cylinderEnlargementFactor s * r := by nlinarith
    exact this.trans hrR
  have hκr : 0 < cylinderEnlargementFactor s * r :=
    mul_pos (by linarith) hr
  have hsize := hu ⟨(max z.val.1 w.val.1, z.val.2), hcommon⟩
  have hsize' : IntegrableOn u
      (centeredCylinder s D (max z.val.1 w.val.1) z.val.2
        (cylinderEnlargementFactor s * r)) volume :=
    hsize.mono_set (centeredCylinder_mono hs hκr hrR)
  let E := (M / (c * θ ^ (d + 2 * s))) / (1 - θ ^ β) +
    M / (c * θ ^ (d + 2 * s))
  have hrate' (a : A) : |f a - cylinderAverage s D a.val.1 a.val.2 r u| ≤
      (E / θ ^ β) * r ^ β := by
    have h := hall a r hr hrR'
    have heq : E * (r / θ) ^ β = (E / θ ^ β) * r ^ β := by
      rw [Real.div_rpow hr.le hθ.le]
      ring
    simpa only [E] using h.trans_eq heq
  exact nearby_campanato_holder hd s hs D z.val.1 w.val.1 z.val.2
    w.val.2 u r c M β (E / θ ^ β) (f z) (f w) hr hc ht hx hsize'
    (hlower z r hr hrR') (hlower w r hr hrR')
    (hosc ⟨(max z.val.1 w.val.1, z.val.2), hcommon⟩
      (cylinderEnlargementFactor s * r) hκr hrR)
    (hrate' z) (hrate' w)

/-- The candidate from actual C6 oscillation is identified with the
original a.e. class by anisotropic L¹ differentiation on a buffered set. -/
theorem actual_ae_candidate
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (hD : MeasurableSet D)
    (Tlo Thi a b ρ Rbox r₀ : ℝ) (X : Space d)
    (hr₀ : 0 < r₀)
    (htpast : Tlo + r₀ ^ (2 * s) < a) (htfuture : b < Thi)
    (hspace : ρ + r₀ < Rbox)
    (K A : Set (SpaceTime d)) (hK : MeasurableSet K)
    (hKfin : (volume : Measure (SpaceTime d)) K ≠ ∞)
    (hKtime₁ : ∀ z ∈ K, a ≤ z.1)
    (hKtime₂ : ∀ z ∈ K, z.1 ≤ b)
    (hKspace : ∀ z ∈ K, dist z.2 X ≤ ρ)
    (hKdomain : ∀ z ∈ K, z.2 ∈ D)
    (hKA : K ⊆ A)
    (θdensity : ℝ≥0∞) (hθdensitypos : θdensity ≠ 0)
    (hθdensityfin : θdensity ≠ ∞)
    (hden : ∀ r : ℝ, 0 < r → r < r₀ → ∀ z ∈ K,
      θdensity * (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) ≤
          (volume : Measure (SpaceTime d))
            (centeredCylinder s D z.1 z.2 r))
    (u : SpaceTime d → ℝ) (hmu : Measurable u)
    (huRect : IntegrableOn u (Ioo Tlo Thi ×ˢ (D ∩ ball X Rbox)) volume)
    (θ R c M β : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hR : 0 < R) (hc : 0 < c) (hM : 0 ≤ M) (hβ : 0 < β)
    (hu : ∀ z : A, IntegrableOn u
      (centeredCylinder s D z.val.1 z.val.2 R) volume)
    (hlower : ∀ z : A, ∀ r, 0 < r → r ≤ R →
      c * r ^ (d + 2 * s) ≤
        (volume : Measure (SpaceTime d)).real
          (centeredCylinder s D z.val.1 z.val.2 r))
    (hosc : ∀ z : A, ∀ r, 0 < r → r ≤ R →
      (∫ w in centeredCylinder s D z.val.1 z.val.2 r,
        |u w - cylinderAverage s D z.val.1 z.val.2 r u| ∂volume) ≤
          M * r ^ (d + 2 * s + β)) :
    ∃ f : A → ℝ,
      u =ᵐ[volume.restrict K] campanatoCandidateExtension A f := by
  obtain ⟨f, _, hrate⟩ := campanato_geometric_means_limit
    hd s hs D A u θ R c M β hθ hθ1 hR hc hM hβ hu hlower hosc
  have hall := campanato_geometric_limit_all_radii
    hd s hs D A u θ R c M β hθ hθ1 hR hc hM hβ hu hlower hosc f hrate
  refine ⟨f, ?_⟩
  apply campanato_candidate_ae_eq_buffered hd s hs D hD
    Tlo Thi a b ρ Rbox r₀ X hr₀ htpast htfuture hspace
    K A hK hKfin hKtime₁ hKtime₂ hKspace hKdomain hKA
    θdensity hθdensitypos hθdensityfin hden u hmu huRect f
    (((M / (c * θ ^ (d + 2 * s))) / (1 - θ ^ β) +
      M / (c * θ ^ (d + 2 * s))) / θ ^ β) β R hβ hR
  intro z r hr hrR
  have h := hall z r hr hrR
  rw [Real.div_rpow hr.le hθ.le] at h
  convert h using 1; ring

/-- Actual C6 data on a buffered smaller region give a public continuous
representative and a full public Hölder norm estimate. The comparison radius
is constructed from the pair separation, not assumed as an analytic bound. -/
theorem full_campanato_representative
    (hd : 0 < d) (s β : ℝ) (hs : 0 < s)
    (hβ : 0 < β) (hβone : β < 1) (hβs : β < 2 * s)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (Tlo Thi a b ρ Rbox r₀ : ℝ) (X : Space d)
    (hr₀ : 0 < r₀) (htpast : Tlo + r₀ ^ (2 * s) < a)
    (htfuture : b < Thi) (hspace : ρ + r₀ < Rbox)
    (A₀ A L : Set (SpaceTime d)) (hA₀open : IsOpen A₀)
    (hA₀meas : MeasurableSet A₀)
    (hA₀fin : (volume : Measure (SpaceTime d)) A₀ ≠ ∞)
    (hA₀time₁ : ∀ z ∈ A₀, a ≤ z.1)
    (hA₀time₂ : ∀ z ∈ A₀, z.1 ≤ b)
    (hA₀space : ∀ z ∈ A₀, dist z.2 X ≤ ρ)
    (hA₀domain : ∀ z ∈ A₀, z.2 ∈ D)
    (hA₀A : A₀ ⊆ A)
    (θdensity : ℝ≥0∞) (hθdensitypos : θdensity ≠ 0)
    (hθdensityfin : θdensity ≠ ∞)
    (hden : ∀ r : ℝ, 0 < r → r < r₀ → ∀ z ∈ A₀,
      θdensity * (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) ≤
          (volume : Measure (SpaceTime d))
            (centeredCylinder s D z.1 z.2 r))
    (θ R c C₀ C₁ η : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hR : 0 < R) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hη : 0 < η)
    (hC₀rate :
      (((1 / (c * θ ^ (d + 2 * s))) / (1 - θ ^ β) +
        1 / (c * θ ^ (d + 2 * s))) / θ ^ β) ≤ C₀)
    (hC₁rate : 2 * C₀ +
      2 * cylinderEnlargementFactor s ^ (d + 2 * s + β) / c ≤ C₁)
    (hηcap : η ≤ (R / cylinderEnlargementFactor s) ^ β)
    (hL : ∀ z : A, centeredCylinder s D z.val.1 z.val.2 R ⊆ L)
    (hcommon : ∀ z w : A₀, (max z.val.1 w.val.1, z.val.2) ∈ A)
    (u : SpaceTime d → ℝ) (hmu : Measurable u)
    (huRect : IntegrableOn u (Ioo Tlo Thi ×ˢ (D ∩ ball X Rbox)) volume)
    (huL : IntegrableOn u L volume)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hlower : ∀ z : A, ∀ r, 0 < r → r ≤ R →
      c * r ^ (d + 2 * s) ≤
        (volume : Measure (SpaceTime d)).real
          (centeredCylinder s D z.val.1 z.val.2 r))
    (hosc : ∀ z : A, ∀ r, 0 < r → r ≤ R →
      (∫ w in centeredCylinder s D z.val.1 z.val.2 r,
        |u w - cylinderAverage s D z.val.1 z.val.2 r u| ∂volume) ≤
          M * r ^ (d + 2 * s + β))
    (hsize : (∫ w in L, |u w| ∂volume) ≤ N) :
    ∃ v : SpaceTime d → ℝ,
      IsContinuousRepresentativeOn A₀ u v ∧
      (∀ z ∈ A₀, ∀ w ∈ A₀,
        (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β) < η →
        |v z - v w| ≤ C₁ * M *
          (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β)) ∧
      parabolicHolderNorm s β A₀ v ≤
        ENNReal.ofReal (C₀ * M * R ^ β + N / (c * R ^ (d + 2 * s))) +
        ENNReal.ofReal
          (max (C₁ * M)
            (2 * (C₀ * M * R ^ β + N / (c * R ^ (d + 2 * s))) / η)) ∧
      (M = 0 → N = 0 → parabolicHolderNorm s β A₀ v = 0) := by
  have hκ : 0 < cylinderEnlargementFactor s := by
    have := (cylinderEnlargementFactor_bounds hs).1
    linarith
  have hpair : ∀ z w : A₀,
      z ≠ w →
      (|z.val.1 - w.val.1| ^ (β / (2 * s)) +
        ‖z.val.2 - w.val.2‖ ^ β) < η →
      ∃ r : ℝ, 0 < r ∧ cylinderEnlargementFactor s * r ≤ R ∧
        |z.val.1 - w.val.1| ≤ r ^ (2 * s) ∧
        ‖z.val.2 - w.val.2‖ ≤ r ∧
        (max z.val.1 w.val.1, z.val.2) ∈ A ∧
        r ^ β ≤ 1 *
          (|z.val.1 - w.val.1| ^ (β / (2 * s)) +
            ‖z.val.2 - w.val.2‖ ^ β) := by
    intro z w hzw hnear
    have hzw' : z.val ≠ w.val := by
      intro heq
      exact hzw (Subtype.ext heq)
    obtain ⟨r, hr, ht, hx, hrδ⟩ := campanato_pair_scale s β hs hβ z.val w.val hzw'
    have hRκ : 0 < R / cylinderEnlargementFactor s := div_pos hR hκ
    have hpow : r ^ β < (R / cylinderEnlargementFactor s) ^ β :=
      lt_of_le_of_lt hrδ (lt_of_lt_of_le hnear hηcap)
    have hrbound := (Real.rpow_lt_rpow_iff hr.le hRκ.le hβ).1 hpow
    have hκr : cylinderEnlargementFactor s * r ≤ R := by
      have h := (lt_div_iff₀ hκ).mp hrbound
      simpa [mul_comm] using h.le
    exact ⟨r, hr, hκr, ht, hx, hcommon z w, by simpa using hrδ⟩
  obtain ⟨v, hrep, hnear, hnorm⟩ :=
    parabolicCampanato_representative hd s β hs hβ hβone hβs D hD
      Tlo Thi a b ρ Rbox r₀ X hr₀ htpast htfuture hspace
      A₀ A L hA₀open hA₀meas hA₀fin hA₀time₁ hA₀time₂
      hA₀space hA₀domain hA₀A θdensity hθdensitypos hθdensityfin hden
      θ R c C₀ C₁ 1 η hθ hθ1 hR hc hC₀ hC₁ (by norm_num) hη
      hC₀rate hC₁rate hL hpair u hmu huRect huL M N hM hN
      hlower hosc hsize
  refine ⟨v, hrep, ?_, ?_, ?_⟩
  · simpa only [mul_one] using hnear
  · simpa only [mul_one] using hnorm
  · intro hM0 hN0
    have hnorm0 : parabolicHolderNorm s β A₀ v ≤ 0 := by
      simpa [hM0, hN0] using hnorm
    exact le_antisymm hnorm0 bot_le

/-- Actual C6 data yield a unique representative with the scale-form full
norm bound. The positive constant is selected before the function and both
size parameters. Zero data give pointwise zero as well as zero full norm. -/
theorem quantitative_unique_representative
    (hd : 0 < d) (s β : ℝ) (hs : 0 < s)
    (hβ : 0 < β) (hβone : β < 1) (hβs : β < 2 * s)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (Tlo Thi a b ρ Rbox r₀ : ℝ) (X : Space d)
    (hr₀ : 0 < r₀) (htpast : Tlo + r₀ ^ (2 * s) < a)
    (htfuture : b < Thi) (hspace : ρ + r₀ < Rbox)
    (A₀ A L : Set (SpaceTime d)) (hA₀open : IsOpen A₀)
    (hA₀meas : MeasurableSet A₀)
    (hA₀fin : (volume : Measure (SpaceTime d)) A₀ ≠ ∞)
    (hA₀time₁ : ∀ z ∈ A₀, a ≤ z.1)
    (hA₀time₂ : ∀ z ∈ A₀, z.1 ≤ b)
    (hA₀space : ∀ z ∈ A₀, dist z.2 X ≤ ρ)
    (hA₀domain : ∀ z ∈ A₀, z.2 ∈ D)
    (hA₀A : A₀ ⊆ A)
    (θdensity : ℝ≥0∞) (hθdensitypos : θdensity ≠ 0)
    (hθdensityfin : θdensity ≠ ∞)
    (hden : ∀ r : ℝ, 0 < r → r < r₀ → ∀ z ∈ A₀,
      θdensity * (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) ≤
          (volume : Measure (SpaceTime d))
            (centeredCylinder s D z.1 z.2 r))
    (θ R c C₀ C₁ η : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hR : 0 < R) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hη : 0 < η)
    (hC₀rate :
      (((1 / (c * θ ^ (d + 2 * s))) / (1 - θ ^ β) +
        1 / (c * θ ^ (d + 2 * s))) / θ ^ β) ≤ C₀)
    (hC₁rate : 2 * C₀ +
      2 * cylinderEnlargementFactor s ^ (d + 2 * s + β) / c ≤ C₁)
    (hηcap : η ≤ (R / cylinderEnlargementFactor s) ^ β)
    (hL : ∀ z : A, centeredCylinder s D z.val.1 z.val.2 R ⊆ L)
    (hcommon : ∀ z w : A₀, (max z.val.1 w.val.1, z.val.2) ∈ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : SpaceTime d → ℝ) (_hmu : Measurable u)
    (_huRect : IntegrableOn u (Ioo Tlo Thi ×ˢ (D ∩ ball X Rbox)) volume)
    (_huL : IntegrableOn u L volume)
    (M N : ℝ) (_hM : 0 ≤ M) (_hN : 0 ≤ N)
    (_hlower : ∀ z : A, ∀ r, 0 < r → r ≤ R →
      c * r ^ (d + 2 * s) ≤
        (volume : Measure (SpaceTime d)).real
          (centeredCylinder s D z.val.1 z.val.2 r))
    (_hosc : ∀ z : A, ∀ r, 0 < r → r ≤ R →
      (∫ w in centeredCylinder s D z.val.1 z.val.2 r,
        |u w - cylinderAverage s D z.val.1 z.val.2 r u| ∂volume) ≤
          M * r ^ (d + 2 * s + β))
    (_hsize : (∫ w in L, |u w| ∂volume) ≤ N),
    ∃ v : SpaceTime d → ℝ,
      IsContinuousRepresentativeOn A₀ u v ∧
      parabolicHolderNorm s β A₀ v ≤ ENNReal.ofReal
        (C * (R ^ (-(d + 2 * s)) * N + M * R ^ β) * (1 + R ^ (-β))) ∧
      (∀ w, IsContinuousRepresentativeOn A₀ u w → Set.EqOn v w A₀) ∧
      (M = 0 → N = 0 → parabolicHolderNorm s β A₀ v = 0 ∧
        ∀ z ∈ A₀, v z = 0) := by
  let C := (C₀ + 1 / c) + C₁ + 2 * (C₀ + 1 / c) * R ^ β / η
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro u hmu huRect huL M N hM hN hlower hosc hsize
  obtain ⟨v, hrep, _, hnorm, hzero⟩ :=
    full_campanato_representative hd s β hs hβ hβone hβs D hD
      Tlo Thi a b ρ Rbox r₀ X hr₀ htpast htfuture hspace
      A₀ A L hA₀open hA₀meas hA₀fin hA₀time₁ hA₀time₂
      hA₀space hA₀domain hA₀A θdensity hθdensitypos hθdensityfin hden
      θ R c C₀ C₁ η hθ hθ1 hR hc hC₀ hC₁ hη
      hC₀rate hC₁rate hηcap hL hcommon u hmu huRect huL M N hM hN
      hlower hosc hsize
  refine ⟨v, hrep, ?_, ?_, ?_⟩
  · have hscale := campanato_full_norm_scale_bound (d := d)
      s β R c C₀ C₁ 1 η hR hc hC₀ hC₁ (by norm_num) hη M N hM hN
    exact hnorm.trans (by simpa only [mul_one, C] using hscale)
  · intro w hw
    exact campanato_representative_unique A₀ hA₀open u v w hrep hw
  · intro hM0 hN0
    have hz := hzero hM0 hN0
    refine ⟨hz, ?_⟩
    intro z hzA
    have hpoint : ENNReal.ofReal |v z| ≤ parabolicHolderNorm s β A₀ v := by
      unfold parabolicHolderNorm
      exact (le_iSup (fun z : A₀ => ENNReal.ofReal |v z|) ⟨z, hzA⟩).trans le_self_add
    rw [hz] at hpoint
    have habs : |v z| ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm hpoint bot_le)
    exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))

end MathLeanDirichletHeatKernelBounds.Internal.ParabolicCampanato
