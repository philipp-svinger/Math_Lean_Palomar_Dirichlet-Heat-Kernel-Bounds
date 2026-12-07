/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderTools
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CampanatoConstruction
/-! Extension of Hölder estimates to closures. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HolderTools

open Set Metric MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- C6 data on an actual smaller cylinder extend the Campanato representative
through its terminal time slice. -/
theorem smaller_cylinder_campanato_closure
    (hd : 0 < d) (s β : ℝ) (hs : 0 < s)
    (hβ : 0 < β) (hβone : β < 1) (hβs : β < 2 * s)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (Tlo Thi a b ρ Rbox r₀ : ℝ) (X : Space d)
    (hr₀ : 0 < r₀) (htpast : Tlo + r₀ ^ (2 * s) < a)
    (htfuture : b < Thi) (hspace : ρ + r₀ < Rbox)
    (A₀ A L : Set (SpaceTime d)) (hA₀open : IsOpen A₀)
    (rSmall : ℝ) (hrSmall : 0 < rSmall)
    (hA₀cyl : A₀ = cylinder s D rSmall)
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
    ∃ (v w : SpaceTime d → ℝ),
      IsContinuousRepresentativeOn A₀ u v ∧
      ContinuousOn w (closure A₀) ∧ Set.EqOn w v A₀ ∧
      parabolicSupNorm (closure A₀) w ≤ parabolicSupNorm A₀ v ∧
      parabolicHolderSeminorm s β (closure A₀) w ≤
        parabolicHolderSeminorm s β A₀ v ∧
      parabolicHolderNorm s β (closure A₀) w ≤
        ENNReal.ofReal (C₀ * M * R ^ β + N / (c * R ^ (d + 2 * s))) +
        ENNReal.ofReal
          (max (C₁ * M)
            (2 * (C₀ * M * R ^ β + N / (c * R ^ (d + 2 * s))) / η)) ∧
      (∀ x ∈ D ∩ ball 0 rSmall,
        (0, x) ∈ closure A₀ ∧
        ENNReal.ofReal |w (0, x)| ≤ parabolicSupNorm A₀ v) := by
  obtain ⟨v, hrep, _, hnorm, _⟩ :=
    ParabolicCampanato.full_campanato_representative hd s β hs hβ hβone hβs D hD
      Tlo Thi a b ρ Rbox r₀ X hr₀ htpast htfuture hspace
      A₀ A L hA₀open hA₀meas hA₀fin hA₀time₁ hA₀time₂
      hA₀space hA₀domain hA₀A θdensity hθdensitypos hθdensityfin hden
      θ R c C₀ C₁ η hθ hθ1 hR hc hC₀ hC₁ hη
      hC₀rate hC₁rate hηcap hL hcommon u hmu huRect huL M N hM hN
      hlower hosc hsize
  have hvfin : parabolicHolderNorm s β A₀ v ≠ ∞ := by
    have hright : ENNReal.ofReal (C₀ * M * R ^ β + N / (c * R ^ (d + 2 * s))) +
        ENNReal.ofReal
          (max (C₁ * M)
            (2 * (C₀ * M * R ^ β + N / (c * R ^ (d + 2 * s))) / η)) ≠ ∞ := by
      finiteness
    exact (lt_of_le_of_lt hnorm (lt_top_iff_ne_top.mpr hright)).ne
  obtain ⟨w, hwcont, hweq, hsupNorm, hsemiNorm, hclosureNorm, _⟩ :=
    parabolicHolder_extend_closure s β hs hβ A₀ v hvfin
  refine ⟨v, w, hrep, hwcont, hweq, hsupNorm, hsemiNorm,
    hclosureNorm.trans hnorm, ?_⟩
  intro x hx
  have hxclosure : (0, x) ∈ closure A₀ := by
    rw [hA₀cyl, cylinder, closure_prod_eq]
    constructor
    · have hpow : 0 < rSmall ^ (2 * s) := Real.rpow_pos_of_pos hrSmall _
      rw [closure_Ioo (by linarith : -(rSmall ^ (2 * s)) ≠ (0 : ℝ))]
      exact ⟨by linarith, le_rfl⟩
    · exact subset_closure hx
  refine ⟨hxclosure, ?_⟩
  have hpoint : ENNReal.ofReal |w (0, x)| ≤ parabolicSupNorm (closure A₀) w := by
    unfold parabolicSupNorm
    exact le_iSup (fun z : closure A₀ => ENNReal.ofReal |w z|) ⟨(0, x), hxclosure⟩
  exact hpoint.trans hsupNorm

/-- A later positivity theorem can supply `m`; finite numerator and denominator
norms then give a genuine quotient estimate. -/
theorem positive_denominator_quotient (s β : ℝ) (hs : 0 < s)
    (hβ : 0 < β) (A : Set (SpaceTime d)) (u v : SpaceTime d → ℝ)
    (hu : parabolicHolderNorm s β A u ≠ ∞)
    (hv : parabolicHolderNorm s β A v ≠ ∞)
    (m : ℝ) (hm : 0 < m) (hpositive : ∀ z ∈ A, m ≤ v z) :
    parabolicHolderNorm s β A (fun z => u z / v z) ≤
      ENNReal.ofReal ((parabolicHolderNorm s β A u).toReal *
        (ENNReal.ofReal (1 / m) +
          ENNReal.ofReal ((parabolicHolderNorm s β A v).toReal / (m * m))).toReal) +
      ENNReal.ofReal (2 * (parabolicHolderNorm s β A u).toReal *
        (ENNReal.ofReal (1 / m) +
          ENNReal.ofReal ((parabolicHolderNorm s β A v).toReal / (m * m))).toReal) := by
  apply parabolicHolderNorm_div s β hs hβ A u v hu hv m hm
  intro z hz
  exact (hpositive z hz).trans (le_abs_self _)


/-- Finite input norms and a positive denominator construct the quotient's
unique continuous boundary values, with a finite norm on the whole closure. -/
theorem positive_denominator_quotient_closure
    (s β : ℝ) (hs : 0 < s) (hβ : 0 < β)
    (A : Set (SpaceTime d)) (u v : SpaceTime d → ℝ)
    (hu : parabolicHolderNorm s β A u ≠ ∞)
    (hv : parabolicHolderNorm s β A v ≠ ∞)
    (m : ℝ) (hm : 0 < m) (hpositive : ∀ z ∈ A, m ≤ v z) :
    ∃ w : SpaceTime d → ℝ,
      ContinuousOn w (closure A) ∧
      Set.EqOn w (fun z => u z / v z) A ∧
      parabolicHolderNorm s β (closure A) w ≠ ∞ ∧
      parabolicSupNorm (closure A) w ≤
        parabolicSupNorm A (fun z => u z / v z) ∧
      parabolicHolderSeminorm s β (closure A) w ≤
        parabolicHolderSeminorm s β A (fun z => u z / v z) ∧
      parabolicHolderNorm s β (closure A) w ≤
        parabolicHolderNorm s β A (fun z => u z / v z) ∧
      (∀ w' : SpaceTime d → ℝ, ContinuousOn w' (closure A) →
        Set.EqOn w' (fun z => u z / v z) A → Set.EqOn w' w (closure A)) := by
  have hbound := positive_denominator_quotient s β hs hβ A u v
    hu hv m hm hpositive
  have hfin : parabolicHolderNorm s β A (fun z => u z / v z) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ hbound
    finiteness
  obtain ⟨w, hwcont, hweq, hsup, hsemi, hnorm, hunique⟩ :=
    parabolicHolder_extend_closure s β hs hβ A (fun z => u z / v z) hfin
  exact ⟨w, hwcont, hweq, ne_top_of_le_ne_top hfin hnorm,
    hsup, hsemi, hnorm, hunique⟩

end MathLeanDirichletHeatKernelBounds.Internal.HolderTools
