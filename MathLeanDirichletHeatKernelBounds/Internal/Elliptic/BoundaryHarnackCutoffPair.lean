/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryHarnackFromFrozenPair
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryHarnackCommonFrozenDecay
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryHarnackCutoffOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryHarnackSharpData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ParabolicPatchFit

/-! The local quotient after the actual cutoff and reconstruction. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The two reconstructed fields use a common frozen profile for all six
components. The two mixed forcing classes retain their separate exponent
conditions, including both allowed equalities in the quotient exponent. -/
theorem boundary_harnack_holder_of_cutoff_pair_exists
    {d : ℕ} {s α σ β lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hβ : 0 < β) (hβσ : β ≤ σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hβqr : β ≤ s - ((d : ℝ) * invExponent r + 2 * s * invExponent q))
    (hβp : β ≤ s - 2 * s * invExponent p)
    (Ω D : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hD : IsC1AlphaDomain α D)
    (h₀ : (0 : Space d) ∈ frontier Ω) (hIn : Ω ∩ ball 0 1 ⊆ D) (hOut : D ⊆ Ω ∩ ball 0 2)
    {N B : ℝ} (hN : 0 < N) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧
    let J := Ioo (-1 : ℝ) 0
    let E := Ω ∩ ball (0 : Space d) 1
    let P := cylinder s Ω (1 / 4)
    let S := cylinder s Ω (1 / 8)
    ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      IsHolderKernelOn s σ upper (J ×ˢ univ) K →
    let Data (p₁ p₂ : ℝ≥0∞) (v f : SpaceTime d → ℝ) :=
      let M := eLpNorm v ∞ (volume.restrict (J ×ˢ univ))
      let F := mixedLpNorm p₁ p₂ J E f
      IsWeakSolution s K J E v f ∧
      v =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 ∧
      M < ∞ ∧ F < ∞ ∧ M.toReal + F.toReal ≤ N
    ∀ (u v w₁ w₂ f g₁ g₂ : Fin 2 → SpaceTime d → ℝ),
      (∀ i, Data q r (v i) (f i)) →
      (∀ i, Data p ∞ (w₁ i) (g₁ i)) → (∀ i, Data p ∞ (w₂ i) (g₂ i)) →
      (∀ i, u i =ᵐ[volume.restrict (J ×ˢ ball (0 : Space d) 1)]
        fun z => v i z + w₁ i z + w₂ i z) →
      (∀ᵐ z ∂volume.restrict P, B * boundaryDistance Ω z.2 ^ s ≤ u 1 z) →
      ∃ V : SpaceTime d → ℝ,
        IsContinuousRepresentativeOn S (fun z => u 0 z / u 1 z) V ∧
        ContinuousOn V (closure S) ∧ parabolicHolderNorm s β (closure S) V ≤ ENNReal.ofReal C := by
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hs₂.trans hds
  have hσ : 0 < σ := hβ.trans_le hβσ
  have hβs : β < s := hβσ.trans_lt hσs
  have hΩc : Ωᶜ.Nonempty := ⟨0, (hΩ.1.frontier_eq ▸ h₀).2⟩
  have hβp' : β ≤ s - ((d : ℝ) * invExponent ∞ + 2 * s * invExponent p) := by
    simpa only [invExponent_top, mul_zero, zero_add] using hβp
  have hGapqr : (d : ℝ) * invExponent r + 2 * s * invExponent q < s := by
    linarith only [hβ, hβqr]
  have hGapp : (d : ℝ) * invExponent ∞ + 2 * s * invExponent p < s := by
    linarith only [hβ, hβp']
  obtain ⟨_, low, high, ψ, hLow, hHigh, _, _, _, _, _, _, hProperties, hDecay⟩ :=
    boundary_harnack_common_frozen_barrier_decay_exists hs hs₁ hds hα hαs hβ hβσ
      hσ hσs hlower hupper Ω D hΩ hD h₀ hIn hOut
  obtain ⟨Cv, Rv, hCv, hRv, _, hDecayV⟩ := hDecay hq hr hβqr
  obtain ⟨Cw, Rw, hCw, hRw, _, hDecayW⟩ := hDecay hp (by simp) hβp'
  obtain ⟨Av, hAv, hHeightV⟩ := boundary_harnack_sharp_height_from_unit_data_exists
    hs hs₁ hds hα hαs hσ hσs hlower hupper hq hr hGapqr Ω hΩ hΩc
  obtain ⟨Aw, hAw, hHeightW⟩ := boundary_harnack_sharp_height_from_unit_data_exists
    hs hs₁ hds hα hαs hσ hσs hlower hupper hp (by simp) hGapp Ω hΩ hΩc
  obtain ⟨Rf, hRf, hFit⟩ := centered_cylinders_fit_inside_origin_patch_exists
    (d := d) (a := 1 / 8) (b := 1 / 4) hs (by norm_num) (by norm_num)
  let R₀ := min Rf (min Rv Rw)
  have hR₀ : 0 < R₀ := lt_min hRf (lt_min hRv hRw)
  let A := Av * N + Aw * N + Aw * N
  let G := Cv * N + Cw * N + Cw * N
  obtain ⟨C, hC, hPair⟩ := boundary_harnack_holder_of_frozen_pair_exists hd hs hβ
    (hβs.trans hs₁) (hβs.trans (by linarith only [hs])) hα hR₀ Ω hΩ hΩc
    (A := A) (B := B) (G := G) (by dsimp only [A]; positivity) hB hLow hHigh
    (by dsimp only [G]; positivity)
  refine ⟨C, hC, ?_⟩
  intro J E P S K hK hKH Data u v w₁ w₂ f g₁ g₂ hV hW₁ hW₂ hRecon hLower
  have hT : (1 / 4 : ℝ) ^ (2 * s) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs₂
  have hPtime : Ioo (-((1 / 4 : ℝ) ^ (2 * s))) 0 ⊆ J :=
    Ioo_subset_Ioo_left (by linarith only [hT])
  have hPspace : Ω ∩ ball (0 : Space d) (1 / 4) ⊆ ball 0 1 :=
    inter_subset_right.trans (ball_subset_ball (by norm_num))
  have hPJ : P ⊆ J ×ˢ ball (0 : Space d) 1 := Set.prod_mono hPtime hPspace
  have hPheight : P ⊆ backwardInterval s 0 (3 / 4) ×ˢ ball (0 : Space d) (1 / 2) := by
    refine Set.prod_mono ?_ (inter_subset_right.trans (ball_subset_ball (by norm_num)))
    rw [backwardInterval, zero_sub]
    exact Ioo_subset_Ioo_left (neg_le_neg (Real.rpow_le_rpow
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hs₂.le))
  have hPjUniv := hPJ.trans (Set.prod_mono Subset.rfl (subset_univ (ball (0 : Space d) 1)))
  have hEq (i : Fin 2) :
      u i =ᵐ[volume.restrict P] fun z => v i z + w₁ i z + w₂ i z :=
    ae_restrict_of_ae_restrict_of_subset hPJ (hRecon i)
  have hStrong (i : Fin 2) : AEStronglyMeasurable (u i) (volume.restrict P) := by
    have hv := ((hV i).1.2.2.2.1).mono_measure (Measure.restrict_mono hPjUniv le_rfl)
    have hw₁ := ((hW₁ i).1.2.2.2.1).mono_measure (Measure.restrict_mono hPjUniv le_rfl)
    have hw₂ := ((hW₂ i).1.2.2.2.1).mono_measure (Measure.restrict_mono hPjUniv le_rfl)
    apply ((hv.add hw₁).add hw₂).congr
    filter_upwards [hEq i] with z hz
    simpa only [Pi.add_apply] using hz.symm
  have hNum : ∀ᵐ z ∂volume.restrict P, |u 0 z| ≤ A * boundaryDistance Ω z.2 ^ s := by
    obtain ⟨hv, hvZero, hvM, hvF, hvN⟩ := hV 0
    obtain ⟨hw₁, hw₁Zero, hw₁M, hw₁F, hw₁N⟩ := hW₁ 0
    obtain ⟨hw₂, hw₂Zero, hw₂M, hw₂F, hw₂N⟩ := hW₂ 0
    filter_upwards [hEq 0,
      ae_restrict_of_ae_restrict_of_subset hPheight (hHeightV K hK hKH _ _ hv hvZero hvM hvF),
      ae_restrict_of_ae_restrict_of_subset hPheight (hHeightW K hK hKH _ _ hw₁ hw₁Zero hw₁M hw₁F),
      ae_restrict_of_ae_restrict_of_subset hPheight (hHeightW K hK hKH _ _ hw₂ hw₂Zero hw₂M hw₂F)]
      with z hz h₁ h₂ h₃
    let e := boundaryDistance Ω z.2 ^ s
    have he : 0 ≤ e := Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _
    have h₁' := h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvN hAv.le) he)
    have h₂' := h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw₁N hAw.le) he)
    have h₃' := h₃.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw₂N hAw.le) he)
    change u 0 z = v 0 z + w₁ 0 z + w₂ 0 z at hz
    rw [hz]
    calc
      _ ≤ |v 0 z| + |w₁ 0 z| + |w₂ 0 z| := (abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (Av * N) * e + (Aw * N) * e + (Aw * N) * e := add_le_add (add_le_add h₁' h₂') h₃'
      _ = _ := by change _ = A * e; dsimp only [A]; ring
  apply hPair (u 0) (u 1) (hStrong 0) (hStrong 1) hNum hLower
  intro z hz
  let barrier := ψ K z.1 z.2
  obtain ⟨_, _, _, _, _, _, _, _, hPowers⟩ := hProperties K hK z.1 z.2
  refine ⟨barrier, hPowers, ?_⟩
  intro R hR hRR Q q₁ q₂
  have hCapV : R ≤ Rv := hRR.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCapW : R ≤ Rw := hRR.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hAmbient : z ∈ cylinder s (univ : Set (Space d)) (1 / 8) :=
    ⟨hz.1, mem_univ _, hz.2.2⟩
  obtain ⟨hTime, hSpace⟩ := hFit z.1 z.2 hAmbient R hR (hRR.trans (min_le_left _ _))
  have hQP : Q ⊆ P := Set.prod_mono
    (by simpa only [backwardInterval, zero_sub] using hTime) (inter_subset_inter_right _ hSpace)
  have hEach (i : Fin 2) : IntegrableOn (fun x => u i x / barrier x.2) Q volume ∧
      barrierQuotientMass s Ω z.1 z.2 barrier (u i) R ≤ G * R ^ ((d : ℝ) + 2 * s + β) := by
    obtain ⟨hv, hvZero, hvM, hvF, hvN⟩ := hV i
    obtain ⟨hw₁, hw₁Zero, hw₁M, hw₁F, hw₁N⟩ := hW₁ i
    obtain ⟨hw₂, hw₂Zero, hw₂M, hw₂F, hw₂N⟩ := hW₂ i
    obtain ⟨hIntV, _, hMassV⟩ := hDecayV K hK hKH z.1 z.2 hz _ _ hv hvZero hvM hvF
    obtain ⟨hIntW₁, _, hMassW₁⟩ := hDecayW K hK hKH z.1 z.2 hz _ _ hw₁ hw₁Zero hw₁M hw₁F
    obtain ⟨hIntW₂, _, hMassW₂⟩ := hDecayW K hK hKH z.1 z.2 hz _ _ hw₂ hw₂Zero hw₂M hw₂F
    have h := boundary_harnack_frozen_mass_of_cutoff_components hd s Ω z.1 z.2 hR
      barrier (u i) (v i) (w₁ i) (w₂ i) (ae_restrict_of_ae_restrict_of_subset hQP (hEq i))
      (hIntV.mono_set (centeredCylinder_mono hs hR hCapV))
      (hIntW₁.mono_set (centeredCylinder_mono hs hR hCapW))
      (hIntW₂.mono_set (centeredCylinder_mono hs hR hCapW))
    refine ⟨h.1, h.2.trans ?_⟩
    let m := R ^ ((d : ℝ) + 2 * s + β)
    have hm : 0 ≤ m := Real.rpow_nonneg hR.le _
    have hvB := (hMassV R hR hCapV).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvN hCv.le) hm)
    have hw₁B := (hMassW₁ R hR hCapW).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw₁N hCw.le) hm)
    have hw₂B := (hMassW₂ R hR hCapW).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw₂N hCw.le) hm)
    exact (add_le_add (add_le_add hvB hw₁B) hw₂B).trans_eq (by
      change _ = G * m
      dsimp only [G]
      ring)
  exact ⟨(hEach 0).1, (hEach 1).1, (hEach 0).2, (hEach 1).2⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
