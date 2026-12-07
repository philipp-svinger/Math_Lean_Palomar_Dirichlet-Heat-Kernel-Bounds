/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryUpperFactorStep
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletRoughColumnWindows
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryUpperDonor
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.UniformBoundaryTerminalGrowth
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! The two sharp upper boundary factors for the canonical Dirichlet density. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set

private theorem boundary_upper_window_geometry {s η a t : ℝ}
    (hs : 0 < s) (hη : 0 < η) (hηTime : η ^ (2 * s) ≤ 1 / 2) (hat : a < t) :
    let ℓ := t - a
    let L := ℓ ^ (1 / (2 * s))
    let R := η * L
    let ρ := R / 8
    let c := t - ρ ^ (2 * s)
    a < c ∧ c < t ∧ ∀ v ∈ Ioc c t, ℓ / 2 ≤ v - a ∧ v - a ≤ ℓ := by
  intro ℓ L R ρ c
  have hℓ : 0 < ℓ := sub_pos.mpr hat
  have hs₂ : 0 < 2 * s := mul_pos zero_lt_two hs
  have hL : 0 < L := Real.rpow_pos_of_pos hℓ _
  have hR : 0 < R := mul_pos hη hL
  have hρ : 0 < ρ := div_pos hR (by norm_num)
  have hρR : ρ ≤ R := by dsimp only [ρ]; linarith
  have hLpow : L ^ (2 * s) = ℓ := by
    dsimp only [L]
    rw [← Real.rpow_mul hℓ.le, div_mul_cancel₀ 1 hs₂.ne', Real.rpow_one]
  have hRTime : R ^ (2 * s) ≤ ℓ / 2 := by
    dsimp only [R]
    rw [Real.mul_rpow hη.le hL.le, hLpow]
    have h := mul_le_mul_of_nonneg_right hηTime hℓ.le
    linarith only [h]
  have hρTime := (Real.rpow_le_rpow hρ.le hρR hs₂.le).trans hRTime
  refine ⟨?_, sub_lt_self _ (Real.rpow_pos_of_pos hρ _), ?_⟩
  · dsimp only [ℓ] at hρTime
    dsimp only [c]
    linarith only [hat, hρTime]
  · intro v hv
    have hcv : t - ρ ^ (2 * s) < v := hv.1
    have hvt : v ≤ t := hv.2
    exact ⟨by dsimp only [ℓ] at *; linarith only [hcv, hρTime],
      sub_le_sub_right hvt _⟩

-- The two actual columns use the same family and different physical time windows.
/-- The full upper shape, including both boundary factors, holds for the
same canonical endpoint density as the representation and lower bound. -/
theorem dirichlet_transition_boundary_upper_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ωbuf : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (hBounded : Bornology.IsBounded Ω) (hΩbuf : IsOpen Ωbuf) (hCompact : closure Ω ⊆ Ωbuf) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ωbuf) K →
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) :=
        dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
          ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1) (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (x y : Ω),
          (k ⟨(a, b), ⟨ha, hab, hb.le⟩⟩).density (x, y) ≤
            C * heatKernelProfile s Ω (b - a) x.val y.val := by
  obtain ⟨R₀, G, hR₀, hG, hGrowth⟩ := uniform_boundary_terminal_growth_exists hd hs hs₁ hds
    hα hαs hσ hσs hlower hupper Ω Ωbuf hΩ hBounded hΩbuf hCompact
  have hΩc := boundedDomain_compl_nonempty hd hBounded
  obtain ⟨η, C₀, hη, hη₁, hηTime, hC₀, hBoundary⟩ :=
    terminal_upper_boundary_factor_of_uniform_growth_exists hd hs hs₁ hlower hupper hΩ.1 hΩc
      hR₀ hG hGrowth
  obtain ⟨Crough, hCrough, hColumns⟩ := dirichlet_rough_column_windows_exist hd hs hs₁ hds
    hα hαs hσ hσs hlower hupper
  let C₁ := C₀ * Crough
  let C := C₀ * C₁ * Real.sqrt 2
  have hC₁ : 0 < C₁ := mul_pos hC₀ hCrough
  have hSqrt : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
  refine ⟨C, mul_pos (mul_pos hC₀ hC₁) hSqrt, ?_⟩
  intro K hK hKH S P Q k hComp
  obtain ⟨hForward, hReverse⟩ := hColumns Ω Ωbuf hΩ hBounded hΩbuf
    (subset_closure.trans hCompact) K hK hKH k hComp
  have hYFactor (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (x y : Ω) :
      (k ⟨(a, b), ⟨ha, hab, hb.le⟩⟩).density (x, y) ≤
        C₁ * heatKernelBoundaryFactor s Ω (b - a) y.val *
          wholeSpaceHeatKernelProfile s (b - a) x.val y.val := by
    have hb₀ : 0 < b := ha.trans_lt hab
    obtain ⟨w, hVal, hZero, hWeak, hRough⟩ := hReverse b hb₀ hb x
    have hStrict (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) b) :
        w (v, y.val) ≤ C₁ * heatKernelBoundaryFactor s Ω v y.val *
          wholeSpaceHeatKernelProfile s v y.val x.val := by
      let R := η * v ^ (1 / (2 * s))
      let ρ := R / 8
      let c := v - ρ ^ (2 * s)
      obtain ⟨hc₀, hcv, _⟩ := boundary_upper_window_geometry (a := 0) (t := v) hs hη hηTime hv.1
      simp only [sub_zero] at hc₀ hcv
      have hc : c ∈ Ioo (0 : ℝ) b := ⟨hc₀, hcv.trans hv.2⟩
      have hSubI : Ioo c v ⊆ Ioo c b := Ioo_subset_Ioo le_rfl hv.2.le
      have hu := IsWeakSolution.restrict_time s (reverseKernel 0 b K) (Ioo c b) (Ioo c v) Ω w 0
        (hWeak c hc).1 isOpen_Ioo hSubI
      have hCont : ContinuousWithinAt w (Ioc c v ×ˢ Ω) (v, y.val) :=
        ((hWeak c hc).2.mono (prod_mono_left (Ioc_subset_Ioc_right hv.2.le))).continuousWithinAt
          ⟨⟨hcv, le_rfl⟩, y.property⟩
      have hWindow : IsHolderKernelOn s σ upper
          (Icc ((0 : ℝ) + b - v) ((0 : ℝ) + b - c) ×ˢ Ωbuf) K := by
        intro t z z' hz hz' hNe
        have hvb : 0 < (0 : ℝ) + b - v := by linarith only [hv.2]
        have hbc : (0 : ℝ) + b - c < 1 := by linarith only [hc.1, hb]
        exact hKH t z z' ⟨⟨hvb.trans_le hz.1.1, hz.1.2.trans_lt hbc⟩, hz.2⟩
          ⟨⟨hvb.trans_le hz'.1.1, hz'.1.2.trans_lt hbc⟩, hz'.2⟩ hNe
      have hEnv (t : ℝ) (ht : t ∈ Ioc c v) :=
        hRough t ⟨hc.1.trans ht.1, ht.2.trans hv.2.le⟩
      have h := hBoundary 0 v hv.1 (by linarith only [hv.2, hb]) (reverseKernel 0 b K)
        (Or.inr ⟨0, b, K, rfl, hK, by simpa only [sub_zero] using hWindow⟩)
        y x.val w Crough hCrough.le (by simpa only [sub_zero] using hu)
        hZero (by simpa only [sub_zero] using hCont)
        (by simpa only [sub_zero] using hEnv)
      simpa only [sub_zero, C₁] using h
    have hClosed (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) b) :
        w (v, y.val) ≤ C₁ * heatKernelBoundaryFactor s Ω v y.val *
          wholeSpaceHeatKernelProfile s v y.val x.val := by
      by_cases hvb : v < b
      · exact hStrict v ⟨hv.1, hvb⟩
      have he : v = b := le_antisymm hv.2 (le_of_not_gt hvb)
      subst v
      have hHalf : b / 2 < b := half_lt_self hb₀
      have hQuarter : b / 4 ∈ Ioo (0 : ℝ) b := ⟨by positivity, by linarith only [hb₀]⟩
      have hClosure : closure (Ioo (b / 2) b) = Icc (b / 2) b := closure_Ioo hHalf.ne
      have hLeft : ContinuousOn (fun t : ℝ => w (t, y.val)) (closure (Ioo (b / 2) b)) := by
        rw [hClosure]
        exact (hWeak (b / 4) hQuarter).2.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun t ht => ⟨⟨by linarith only [ht.1, hb₀], ht.2⟩, y.property⟩)
      have hRight : ContinuousOn (fun t : ℝ => C₁ * heatKernelBoundaryFactor s Ω t y.val *
          wholeSpaceHeatKernelProfile s t y.val x.val) (closure (Ioo (b / 2) b)) := by
        rw [hClosure]
        apply ((continuousOn_const.mul (heatKernelBoundaryFactor_continuousOn hs Ω y.val)).mul
          (wholeSpaceHeatKernelProfile_continuousOn hs y.val x.val)).mono
        exact fun t ht => (half_pos hb₀).trans_le ht.1
      have hbClosure : b ∈ closure (Ioo (b / 2) b) := by
        rw [hClosure]
        exact ⟨hHalf.le, le_rfl⟩
      exact le_on_closure (s := Ioo (b / 2) b)
        (fun t ht => hStrict t ⟨(half_pos hb₀).trans ht.1, ht.2⟩) hLeft hRight hbClosure
    let ℓ := b - a
    have hℓ : ℓ ∈ Ioc (0 : ℝ) b := ⟨sub_pos.mpr hab, sub_le_self _ ha⟩
    let rev : S := ⟨(b - ℓ, b), ⟨sub_nonneg.mpr hℓ.2, sub_lt_self b hℓ.1, hb.le⟩⟩
    let ab : S := ⟨(a, b), ⟨ha, hab, hb.le⟩⟩
    have hEq : rev = ab := by
      apply Subtype.ext
      apply Prod.ext
      · dsimp only [rev, ab, ℓ]; ring
      · rfl
    have h := hClosed ℓ hℓ
    rw [hVal ℓ hℓ y, wholeSpaceHeatKernelProfile_symm hs hℓ.1 y.val x.val] at h
    change (k rev).density (x, y) ≤ _ at h
    rw [hEq] at h
    exact h
  intro a b ha hab hb x y
  let ℓ := b - a
  let R := η * ℓ ^ (1 / (2 * s))
  let ρ := R / 8
  let c := b - ρ ^ (2 * s)
  have hℓ : 0 < ℓ := sub_pos.mpr hab
  have hℓ₁ : ℓ ≤ 1 := by dsimp only [ℓ]; linarith only [ha, hb]
  obtain ⟨hac, hcb, hTime⟩ := boundary_upper_window_geometry hs hη hηTime hab
  obtain ⟨u, hVal, hZero, hWeak, hRough⟩ := hForward a b ha hab hb y
  have hc : c ∈ Ioo a b := ⟨hac, hcb⟩
  have hc₀ : 0 < c := ha.trans_lt hac
  have hKHwin : IsHolderKernelOn s σ upper (Icc c b ×ˢ Ωbuf) K := by
    intro t z z' hz hz' hNe
    exact hKH t z z' ⟨⟨hc₀.trans_le hz.1.1, hz.1.2.trans_lt hb⟩, hz.2⟩
      ⟨⟨hc₀.trans_le hz'.1.1, hz'.1.2.trans_lt hb⟩, hz'.2⟩ hNe
  let A := C₁ * Real.sqrt 2 * heatKernelBoundaryFactor s Ω ℓ y.val
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hC₁.le hSqrt.le)
    (heatKernelBoundaryFactor_nonneg _ _ _ hℓ _)
  have hEnv (t : ℝ) (ht : t ∈ Ioc c b) :
      Measurable (fun z => u (t, z)) ∧
        ∀ z, 0 ≤ u (t, z) ∧ u (t, z) ≤ A * wholeSpaceHeatKernelProfile s (t - a) z y.val := by
    have ht' : t ∈ Ioc a b := ⟨hac.trans ht.1, ht.2⟩
    have htpos : 0 < t - a := sub_pos.mpr ht'.1
    have hMeasured := hRough t ht'
    refine ⟨hMeasured.1, ?_⟩
    intro z
    refine ⟨(hMeasured.2 z).1, ?_⟩
    have hΨ : 0 ≤ wholeSpaceHeatKernelProfile s (t - a) z y.val := by
      rw [wholeSpaceHeatKernelProfile_eq_div_max hs htpos]
      exact div_nonneg htpos.le (Real.rpow_nonneg ((norm_nonneg _).trans (le_max_right _ _)) _)
    by_cases hz : z ∈ Ω
    · have hTimeFactor := boundary_factor_scale_comparison hs hℓ
        (hTime t ht) (boundaryDistance_nonneg Ω y.val)
      have hcFactor : heatKernelBoundaryFactor s Ω (t - a) y.val ≤
          Real.sqrt 2 * heatKernelBoundaryFactor s Ω ℓ y.val := hTimeFactor
      have hkUpper := hYFactor a t ha ht'.1 (ht.2.trans_lt hb) ⟨z, hz⟩ y
      rw [hVal t ht' ⟨z, hz⟩]
      exact hkUpper.trans (by
        dsimp only [A]
        calc
          _ ≤ C₁ * (Real.sqrt 2 * heatKernelBoundaryFactor s Ω ℓ y.val) *
              wholeSpaceHeatKernelProfile s (t - a) z y.val :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcFactor hC₁.le) hΨ
          _ = _ := by ring)
    · rw [hZero t z hz]
      exact mul_nonneg hA hΨ
  have hBound := hBoundary a b hab hℓ₁ K (Or.inl ⟨hK, hKHwin⟩) x y.val u A hA
    (hWeak c hc).1 hZero ((hWeak c hc).2.continuousWithinAt ⟨⟨hcb, le_rfl⟩, x.property⟩)
    hEnv
  rw [hVal b ⟨hab, le_rfl⟩ x] at hBound
  refine hBound.trans_eq ?_
  rw [heatKernelProfile_eq_factors]
  dsimp only [A, C, ℓ]
  ring

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
