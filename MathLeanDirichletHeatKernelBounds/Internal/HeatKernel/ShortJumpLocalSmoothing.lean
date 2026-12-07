/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ShortJumpLocalCutoffEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ShortJumpLocalNormalization
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ShortJumpLocalScale
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.L2TraceUpperBound
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitHomogeneousLocalBound
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpatialTraceRestriction

/-! Local boundedness of the actual truncated evolution, including its closed time trace. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational Interior
open scoped ENNReal

private theorem level_memLp {d : ℕ} {μ : Measure (SpaceTime d)} {u : SpaceTime d → ℝ}
    (hu : MemLp u 2 μ) (k : ℝ) (hk : 0 ≤ k) :
    MemLp (fun z => levelPositivePart k (u z)) 2 μ := by
  apply MemLp.of_le_mul (c := 1) hu
    ((levelPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  filter_upwards [] with z
  simpa only [Real.norm_eq_abs, one_mul] using levelPositivePart_abs_le_abs k (u z) hk

private theorem local_midpoint_mass_budget {d : ℕ} {μ : Measure (SpaceTime d)}
    [IsFiniteMeasure μ] {u : SpaceTime d → ℝ} (hu : MemLp u 2 μ)
    {H k l : ℝ} (hH : 0 ≤ H) (hHk : H ≤ k) (hkl : k < l) :
    let j := (k + l) / 2
    let Y := ∫ z, levelPositivePart k (u z) ^ 2 ∂μ
    (∫ z, levelPositivePart j (u z) ^ 2 ∂μ) +
      H * (∫ z, levelPositivePart j (u z) ∂μ) ≤ (2 * l / (l - k)) * Y := by
  intro j Y
  have hk := hH.trans hHk
  have hkj : k ≤ j := by dsimp only [j]; linarith only [hkl]
  have hj := hk.trans hkj
  have hjp := level_memLp hu j hj
  have hkp := level_memLp hu k hk
  have hY : 0 ≤ Y := integral_nonneg fun _ => sq_nonneg _
  have h1 := hjp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hYj : (∫ z, levelPositivePart j (u z) ^ 2 ∂μ) ≤ Y :=
    integral_mono hjp.integrable_sq hkp.integrable_sq (fun z =>
      pow_le_pow_left₀ (le_max_right _ _) (positiveLevel_mono (u z) k j hkj) 2)
  have hLj : (∫ z, levelPositivePart j (u z) ∂μ) ≤ (2 / (l - k)) * Y := by
    calc
      _ ≤ ∫ z, (2 / (l - k)) * levelPositivePart k (u z) ^ 2 ∂μ :=
        integral_mono h1 (hkp.integrable_sq.const_mul _) (fun z =>
          positiveLevel_midpoint_l1 (u z) k l hkl)
      _ = _ := integral_const_mul _ _
  calc
    _ ≤ Y + H * ((2 / (l - k)) * Y) :=
      add_le_add hYj (mul_le_mul_of_nonneg_left hLj hH)
    _ ≤ Y + j * ((2 / (l - k)) * Y) := by
      exact add_le_add (le_refl Y)
        (mul_le_mul_of_nonneg_right (hHk.trans hkj)
          (mul_nonneg (div_nonneg zero_le_two (sub_pos.mpr hkl).le) hY))
    _ = _ := by
      dsimp only [j]
      field_simp [(sub_pos.mpr hkl).ne']; ring

private theorem local_midpoint_mass_budget_on_cylinder
    {d : ℕ} {a b R : ℝ} {x₀ : Space d} {u : SpaceTime d → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo a b ×ˢ ball x₀ R)))
    {H k l : ℝ} (hH : 0 ≤ H) (hHk : H ≤ k) (hkl : k < l) :
    let j := (k + l) / 2
    let Q := Ioo a b ×ˢ ball x₀ R
    (∫ z in Q, levelPositivePart j (u z) ^ 2) +
      H * (∫ z in Q, levelPositivePart j (u z)) ≤
        (2 * l / (l - k)) * (∫ z in Q, levelPositivePart k (u z) ^ 2) := by
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b ×ˢ ball x₀ R)) :=
    (spacetime_restrict_eq_prod (Ioo a b) (ball x₀ R)).symm ▸ (inferInstance :
      IsFiniteMeasure ((volume.restrict (Ioo a b)).prod (volume.restrict (ball x₀ R))))
  exact local_midpoint_mass_budget hu hH hHk hkl

private theorem normalized_height_le_tail_height
    {d L ρ M : ℝ} (hd : 0 ≤ d) (hL : 0 < L) (hLρ : L ≤ ρ) (hM : 0 ≤ M) :
    L ^ (-d / 2) * M ≤ ρ ^ (d / 2) * L ^ (-d) * M := by
  have hpow := Real.rpow_le_rpow hL.le hLρ (div_nonneg hd zero_le_two)
  have hfactor : L ^ (d / 2) * L ^ (-d) = L ^ (-d / 2) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  rw [← hfactor]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow
    (Real.rpow_nonneg hL.le _)) hM

private theorem local_mass_step_of_coefficient_bounds
    {Z Y B Yj Lj H A P Cs δ k l L s g m near far : ℝ}
    (hY : 0 ≤ Y) (hYj : 0 ≤ Yj) (hLj : 0 ≤ Lj) (hA : 0 ≤ A)
    (hP : 0 ≤ P) (hCs : 0 ≤ Cs) (hL : 0 ≤ L) (hg : 0 ≤ g)
    (hB : B = near * Yj + far * Lj)
    (hNear : near ≤ A * (L ^ (-2 * s) * g ^ (-m)))
    (hFar : far ≤ A * (L ^ (-2 * s) * g ^ (-m)) * H)
    (hBudget : Yj + H * Lj ≤ (2 * l / (l - k)) * Y)
    (hPhysical : Z ≤ Cs * (P * B) * (Y / (l - k) ^ 2) ^ δ) :
    Z ≤ (Cs * (2 * P * A) * g ^ (-m) * (l / (l - k))) * L ^ (-2 * s) *
      (Y / (l - k) ^ 2) ^ δ * Y := by
  let scale := L ^ (-2 * s) * g ^ (-m)
  have hScale : 0 ≤ scale := mul_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg hg _)
  have hBLe : B ≤ A * scale * ((2 * l / (l - k)) * Y) := by
    rw [hB]
    calc
      _ ≤ (A * scale) * Yj + (A * scale * H) * Lj :=
        add_le_add (mul_le_mul_of_nonneg_right hNear hYj)
          (mul_le_mul_of_nonneg_right hFar hLj)
      _ = A * scale * (Yj + H * Lj) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBudget (mul_nonneg hA hScale)
  apply hPhysical.trans
  calc
    _ ≤ Cs * (P * (A * scale * ((2 * l / (l - k)) * Y))) * (Y / (l - k) ^ 2) ^ δ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBLe hP) hCs)
        (Real.rpow_nonneg (div_nonneg hY (sq_nonneg _)) _)
    _ = _ := by dsimp only [scale]; ring

private theorem unit_backward_cylinder_subset {d : ℕ} {s R : ℝ}
    (hs : 0 ≤ s) (hR₀ : 0 ≤ R) (hR : R ≤ 1) :
    Ioo (-R ^ (2 * s)) 0 ×ˢ ball (0 : Space d) R ⊆
      Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1 :=
  Set.prod_mono
    (Ioo_subset_Ioo (neg_le_neg (Real.rpow_le_one hR₀ hR (mul_nonneg zero_le_two hs))) le_rfl)
    (ball_subset_ball hR)

private theorem trace_upper_on_ball {d : ℕ} {a b : ℝ} (hab : a < b)
    (x₀ : Space d) (r : ℝ) (u : SpaceTime d → ℝ)
    (H : ℝ → Lp ℝ 2 (volume : Measure (Space d))) (hH : ContinuousOn H (Icc a b))
    (hRep : ∀ t, (H t : Space d → ℝ) =ᵐ[volume] fun x => u (t, x))
    (M : ℝ) (hBound : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ ball x₀ r), u z ≤ M) :
    ∀ᵐ x ∂volume.restrict (ball x₀ r), H b x ≤ M := by
  let D := ball x₀ r
  have hsub : D ⊆ (univ : Set (Space d)) := subset_univ _
  have htrace (U : ℝ → Lp ℝ 2 (volume.restrict (univ : Set (Space d))))
      (hU : ContinuousOn U (Icc a b))
      (hURep : ∀ t, (U t : Space d → ℝ) =ᵐ[volume.restrict (univ : Set (Space d))]
        fun x => u (t, x)) : ∀ᵐ x ∂volume.restrict D, U b x ≤ M := by
    let V := domainL2RestrictCLM hsub
    have hRepresentation (t : ℝ) :
        (V (U t) : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x) :=
      (domainL2RestrictCLM_ae hsub (U t)).trans
        (ae_restrict_of_ae_restrict_of_subset hsub (hURep t))
    have hu := le_of_continuous_l2_trace_of_spacetime_le hab D isBounded_ball u
      (fun t => V (U t)) (V.continuous.comp_continuousOn hU)
      (ae_of_all _ hRepresentation) M hBound b ⟨hab.le, le_rfl⟩
    filter_upwards [hu, domainL2RestrictCLM_ae hsub (U b)] with x hx hxEq
    exact hxEq ▸ hx
  have hTransport (μ : Measure (Space d)) (hμ : μ = volume) :
      ∃ U : ℝ → Lp ℝ 2 μ, ContinuousOn U (Icc a b) ∧
        ∀ t, (U t : Space d → ℝ) =ᵐ[volume] H t := by
    subst μ
    exact ⟨H, hH, fun _ => Filter.EventuallyEq.rfl⟩
  obtain ⟨U, hU, hUEq⟩ := hTransport (volume.restrict univ) Measure.restrict_univ
  have hUr (t : ℝ) :
      (U t : Space d → ℝ) =ᵐ[volume.restrict (univ : Set (Space d))]
        fun x => u (t, x) := by
    simpa only [Measure.restrict_univ] using (hUEq t).trans (hRep t)
  filter_upwards [htrace U hU hUr,
    (hUEq b).filter_mono (ae_mono Measure.restrict_le_self)] with x hx heq
  exact heq ▸ hx

/-- A uniform local L² mass on the doubled truncation ball gives a terminal
upper bound inside the half ball. The time length of the local cylinder is
the parabolic scale of its radius `L`. -/
theorem wholeSpace_jumpTruncated_local_terminal_le_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
        (ρ : ℝ) (hρ : 0 < ρ) (a b : ℝ) (hab : a < b),
      ∀ (f : Lp ℝ 2 (volume : Measure (Space d))) (x₀ : Space d)
        (L : ℝ), 0 < L → L ≤ ρ / 2 → L ^ (2 * s) ≤ b - a →
      ∀ M : ℝ, 0 ≤ M →
        let T := wholeSpaceEnergyTriple hd s hs hs₁
        let A := jumpTruncatedForm hd hs hs₁ hK hlower hupper hρ
        (∀ᵐ t ∂volume.restrict (Ioo (b - L ^ (2 * s)) b), ∀ ht : a ≤ t,
          Real.sqrt (∫ x in ball x₀ (2 * ρ), (evolution T A a t ht f x) ^ 2) ≤ M) →
        ∀ᵐ x ∂volume.restrict (ball x₀ (L / 2)),
          evolution T A a b hab.le f x ≤ C * (ρ ^ ((d : ℝ) / 2) * L ^ (-(d : ℝ)) * M) := by
  obtain ⟨C, F, hC, hF, hCut⟩ := shortJump_local_cutoff_energy_evolution_exists hd hs hs₁ hlower
    hupper
  obtain ⟨A₀, hA₀, hCoeff⟩ :=
    shortJump_local_coefficient_bounds_exist (d := d) hs hs₁ hC hF
  obtain ⟨Cs, hCs, δ, hδEq, hδ, hδ₁, hMassStep⟩ :=
    positiveLevel_mass_step_of_diagonal_energy_exists hd hs hs₁
  let P := 2 + (lower / 2)⁻¹
  let m : ℝ := (d : ℝ) + 2
  let Cstep := Cs * (2 * P * A₀)
  have hP : 0 < P := add_pos zero_lt_two (inv_pos.mpr (half_pos hlower))
  have hm : 0 ≤ m := add_nonneg (Nat.cast_nonneg d) zero_le_two
  have hCstep : 0 < Cstep := mul_pos hCs (mul_pos (mul_pos zero_lt_two hP) hA₀)
  obtain ⟨Ci, hCi, hIterate⟩ :=
    unit_positive_local_bound_of_mass_step_exists hs (fun _ _ _ => (0 : ℝ≥0∞)) Cstep
      hCstep δ hδ hδ₁ m hm
  have hCi0 : 0 < Ci := zero_lt_one.trans_le hCi
  refine ⟨2 * Ci, mul_pos zero_lt_two hCi0, ?_⟩
  intro K hK ρ hρ a b hab f x₀ L hL hLρ hspan M hM T A hInput
  obtain ⟨u, U, hWeak, hCont, hSec, hEvo, hEnergy⟩ := hCut K hK ρ hρ a b hab f
  let t₀ := b - L ^ (2 * s)
  let I₁ := Ioo t₀ b
  let D₁ := ball x₀ L
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let Φ := spacetimeAffine b x₀ L s hL O
  let v (z : SpaceTime d) := u (Φ z)
  let H := ρ ^ ((d : ℝ) / 2) * L ^ (-(d : ℝ)) * M
  have hH : 0 ≤ H := mul_nonneg (mul_nonneg (Real.rpow_nonneg hρ.le _)
    (Real.rpow_nonneg hL.le _)) hM
  have hat₀ : a ≤ t₀ := by dsimp only [t₀]; linarith only [hspan]
  have huGlobal : ∀ t : ℝ, (U t : Space d → ℝ) =ᵐ[volume] fun x => u (t, x) := by
    intro t
    obtain ⟨h, hEq⟩ := hSec t
    rw [← hEq]
    exact h.coeFn_toLp
  have hMass : ∀ᵐ t ∂volume.restrict I₁,
      Real.sqrt (∫ x in ball x₀ (2 * ρ), u (t, x) ^ 2) ≤ M := by
    filter_upwards [hInput, ae_restrict_mem (measurableSet_Ioo (a := t₀) (b := b))]
      with t ht htime
    have ha : a ≤ t := hat₀.trans htime.1.le
    have hE : U t = evolution T A a t ha f := hEvo t ⟨ha, htime.2.le⟩
    have hInt :
        (∫ x in ball x₀ (2 * ρ), u (t, x) ^ 2) =
          ∫ x in ball x₀ (2 * ρ), (evolution T A a t ha f x) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [(huGlobal t).filter_mono (ae_mono Measure.restrict_le_self)] with x hx
      rw [← hx, hE]
    rw [hInt]
    exact ht ha
  have hL2 : MemLp u 2 (volume.restrict (I₁ ×ˢ D₁)) := by
    have hZero : u =ᵐ[volume.restrict (Ioo a b ×ˢ (D₁ \ D₁))] 0 := by
      simp only [Set.sdiff_self, prod_empty, Measure.restrict_empty, ae_zero]
      exact eventually_bot
    have hWeakD := hWeak D₁ isOpen_ball isBounded_ball
    exact (publicWeak_localZero_regionalData hd hs a b (jumpTruncatedKernel K ρ) D₁ D₁ u 0
      hWeakD measurableSet_ball hZero).1.mono_measure
      (Measure.restrict_mono_set _ (prod_mono_left (Ioo_subset_Ioo hat₀ le_rfl)))
  have hLρ' : L ≤ ρ := by linarith only [hLρ, hρ]
  obtain ⟨hv, hvNorm⟩ :=
    shortJump_normalized_L2_le b x₀ hL (by linarith only [hLρ', hρ] : L ≤ 2 * ρ) O
      u M hM hL2 (fun t => (hSec t).choose) hMass
  have hVtail : L ^ (-(d : ℝ) / 2) * M ≤ H :=
    normalized_height_le_tail_height (Nat.cast_nonneg d) hL hLρ' hM
  have hRecurrence :
      ∀ r R : ℝ, 1 / 2 ≤ r → r < R → R ≤ 1 →
        ∀ k l : ℝ, 0 < k → k < l → H ≤ k →
        let Q := Ioo (-R ^ (2 * s)) 0 ×ˢ ball (0 : Space d) R
        let Q' := Ioo (-r ^ (2 * s)) 0 ×ˢ ball (0 : Space d) r
        let Y := ∫ z in Q, levelPositivePart k (v z) ^ 2
        let Z := ∫ z in Q', levelPositivePart l (v z) ^ 2
        Integrable (fun z => levelPositivePart k (v z) ^ 2) (volume.restrict Q) ∧
          Integrable (fun z => levelPositivePart l (v z) ^ 2) (volume.restrict Q') ∧
          0 ≤ Y ∧ 0 ≤ Z ∧
          Z ≤ Cstep * (R - r) ^ (-m) * (l / (l - k)) *
            (Y / (l - k) ^ 2) ^ δ * Y := by
    intro r R hr hrr hR k l hk hkl hHk Q Q' Y Z
    let R₀ := L * R
    let r₀ := L * r
    let aR := b - R₀ ^ (2 * s)
    let ar := b - r₀ ^ (2 * s)
    let I := Ioo aR b
    let J := Ioo ar b
    let D := ball x₀ R₀
    let E := ball x₀ r₀
    have hrPos : 0 < r := lt_of_lt_of_le (by norm_num) hr
    have hRPos := hrPos.trans hrr
    have hr₀ : 0 < r₀ := mul_pos hL hrPos
    have hR₀ : 0 < R₀ := mul_pos hL hRPos
    have hrg : r₀ < R₀ := mul_lt_mul_of_pos_left hrr hL
    have hR₀L : R₀ ≤ L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hR hL.le
    have hR₀ρ := hR₀L.trans hLρ
    have hPow : 0 ≤ 2 * s := (mul_pos zero_lt_two hs).le
    have ht₀aR : t₀ ≤ aR := sub_le_sub_left (Real.rpow_le_rpow hR₀.le hR₀L hPow) b
    have haRar : aR ≤ ar := sub_le_sub_left (Real.rpow_le_rpow hr₀.le hrg.le hPow) b
    have hI₁ : I ⊆ I₁ := Ioo_subset_Ioo ht₀aR le_rfl
    have hJI : J ⊆ I := Ioo_subset_Ioo haRar le_rfl
    have hED : E ⊆ D := ball_subset_ball hrg.le
    have hD₁ : D ⊆ D₁ := ball_subset_ball hR₀L
    have hL2D := hL2.mono_measure (Measure.restrict_mono_set _ (Set.prod_mono hI₁ hD₁))
    have hL2E := hL2D.mono_measure (Measure.restrict_mono_set _ (Set.prod_mono hJI hED))
    have hMassI := ae_restrict_of_ae_restrict_of_subset hI₁ hMass
    let j := (k + l) / 2
    have hj : 0 ≤ j := by dsimp only [j]; linarith only [hk, hkl]
    let Y₀ := ∫ z in I ×ˢ D, levelPositivePart k (u z) ^ 2
    let Z₀ := ∫ z in J ×ˢ E, levelPositivePart l (u z) ^ 2
    let Yj := ∫ z in I ×ˢ D, levelPositivePart j (u z) ^ 2
    let Lj := ∫ z in I ×ˢ D, levelPositivePart j (u z)
    let B := (1 / (2 * (ar - aR)) + C * (R₀ - r₀) ^ (-2 * s)) * Yj +
      F * (R₀ - r₀) ^ (-((d : ℝ) + 2 * s)) * ρ ^ ((d : ℝ) / 2) * M * Lj
    have hY₀ : 0 ≤ Y₀ := integral_nonneg fun _ => sq_nonneg _
    have hYj : 0 ≤ Yj := integral_nonneg fun _ => sq_nonneg _
    have hLj : 0 ≤ Lj := integral_nonneg fun _ => le_max_right _ _
    obtain ⟨ξ, hξ, hq, hB₀, hqE⟩ :=
      hEnergy x₀ r₀ R₀ hr₀ hrg hR₀ρ (hat₀.trans ht₀aR) M hM hMassI j hj
    let q (z : SpaceTime d) := ξ z.2 * levelPositivePart j (u z)
    have hOne (z : SpaceTime d) (hz : z ∈ J ×ˢ E) : q z = levelPositivePart j (u z) := by
      simp only [q, hξ z.2 hz.2, one_mul]
    have hPhysical : Z₀ ≤ Cs * (P * B) * (Y₀ / (l - k) ^ 2) ^ δ :=
      hMassStep I J J D E measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo
        measurableSet_ball measurableSet_ball measure_Ioo_lt_top measure_Ioo_lt_top
        measure_ball_lt_top Subset.rfl hJI hED u q hL2D hq k l hk.le hkl hOne
        (P * B) (mul_nonneg hP.le hB₀) hqE
    have hdt : ar - aR = R₀ ^ (2 * s) - r₀ ^ (2 * s) := by
      dsimp only [ar, aR]
      ring
    let scale := L ^ (-2 * s) * (R - r) ^ (-m)
    obtain ⟨hNear, hFar⟩ := hCoeff L ρ r R hL hρ hr hrr hR M hM
    have hN : 1 / (2 * (ar - aR)) + C * (R₀ - r₀) ^ (-2 * s) ≤ A₀ * scale := by
      rw [hdt]
      exact hNear
    have hBudget : Yj + H * Lj ≤ (2 * l / (l - k)) * Y₀ :=
      local_midpoint_mass_budget_on_cylinder hL2D hH hHk hkl
    have hStep := local_mass_step_of_coefficient_bounds hY₀ hYj hLj hA₀.le hP.le
      hCs.le hL.le (sub_nonneg.mpr hrr.le) rfl hN hFar hBudget hPhysical
    rw [hδEq] at hStep
    have hNormStep := shortJump_normalized_mass_step hd hs hL
      (Cstep * (R - r) ^ (-m) * (l / (l - k))) (l - k) Y₀ Z₀ hY₀ hStep
    have hYEq : Y = (L ^ ((d : ℝ) + 2 * s))⁻¹ * Y₀ :=
      shortJump_normalized_level_mass_eq b x₀ L s hL O R hRPos.le u hL2D.aestronglyMeasurable k
    have hZEq : Z = (L ^ ((d : ℝ) + 2 * s))⁻¹ * Z₀ :=
      shortJump_normalized_level_mass_eq b x₀ L s hL O r hrPos.le u hL2E.aestronglyMeasurable l
    have hQ : Q ⊆ Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1 :=
      unit_backward_cylinder_subset hs.le hRPos.le hR
    have hQ' : Q' ⊆ Q :=
      Set.prod_mono
        (Ioo_subset_Ioo (neg_le_neg (Real.rpow_le_rpow hrPos.le hrr.le hPow)) le_rfl)
        (ball_subset_ball hrr.le)
    have hvQ := hv.mono_measure (Measure.restrict_mono_set _ hQ)
    have hvQ' := hvQ.mono_measure (Measure.restrict_mono_set _ hQ')
    refine ⟨(level_memLp hvQ k hk.le).integrable_sq,
      (level_memLp hvQ' l (hk.trans hkl).le).integrable_sq,
      integral_nonneg (fun _ => sq_nonneg _), integral_nonneg (fun _ => sq_nonneg _), ?_⟩
    rw [hYEq, hZEq, hδEq]
    exact hNormStep
  have hVsmall := hIterate v hv H hH (ae_of_all _ fun _ => zero_le)
    (fun r R hr hrR hR k l hk hkl hHk _ => hRecurrence r R hr hrR hR k l hk hkl hHk)
  let a' := b - (L / 2) ^ (2 * s)
  let E := ball x₀ (L / 2)
  let S := Ioo a' b ×ˢ E
  have hpre : Φ ⁻¹' S =
      Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ×ˢ ball (0 : Space d) (1 / 2) := by
    simpa only [show L * (1 / 2 : ℝ) = L / 2 by ring] using
      shortJump_local_cylinder_preimage b x₀ L s hL O (1 / 2) (by norm_num)
  have hBound : ∀ᵐ z ∂volume.restrict S, u z ≤ (2 * Ci) * H := by
    have hNormBound : (eLpNorm v 2 (volume.restrict
        (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1))).toReal ≤ H := hvNorm.trans hVtail
    have hvB : ∀ᵐ z ∂volume.restrict (Φ ⁻¹' S), v z ≤ (2 * Ci) * H := by
      rw [hpre]
      filter_upwards [hVsmall] with z hz
      calc
        _ ≤ Ci * (H + H) := hz.trans
          (mul_le_mul_of_nonneg_left (add_le_add hNormBound (le_refl H)) hCi0.le)
        _ = _ := by ring
    have hpush := spacetimeAffine_ae_push b x₀ L s hL O S
      (p := fun z => v z ≤ (2 * Ci) * H) hvB
    filter_upwards [hpush] with z hz
    simpa only [v, Φ, Homeomorph.apply_symm_apply] using hz
  have hab' : a' < b := sub_lt_self _ (Real.rpow_pos_of_pos (half_pos hL) _)
  have haa' : a ≤ a' := hat₀.trans
    (sub_le_sub_left (Real.rpow_le_rpow (half_pos hL).le (by linarith only [hL])
        (mul_pos zero_lt_two hs).le) b)
  have hEnd := trace_upper_on_ball hab' x₀ (L / 2) u U
    (hCont.mono (Icc_subset_Icc haa' le_rfl)) huGlobal ((2 * Ci) * H) hBound
  have he := hEvo b ⟨hab.le, le_rfl⟩
  rw [he] at hEnd
  exact hEnd

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
