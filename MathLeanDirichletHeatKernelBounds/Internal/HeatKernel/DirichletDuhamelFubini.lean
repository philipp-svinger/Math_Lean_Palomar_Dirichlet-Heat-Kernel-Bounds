/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletDuhamelPairing
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.FixedTerminalDualDensity
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! From signed endpoint pairings to the ordinary almost-everywhere kernel formula. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped ENNReal InnerProductSpace

section Fubini

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  {τ : Measure T} {μ : Measure X} [SFinite τ] [IsFiniteMeasure μ]

/-- The two orders used to move the terminal spatial integral past time.
The source-space integral remains innermost in both orders. -/
private theorem integral_time_space_swap {ν : Measure X} [SFinite ν]
    {H : T → X → X → ℝ}
    (hH : Integrable (fun z : (T × X) × X => H z.1.1 z.2 z.1.2)
      ((τ.prod μ).prod ν)) :
    (∫ r, ∫ x, ∫ y, H r x y ∂μ ∂ν ∂τ) =
      ∫ x, ∫ r, ∫ y, H r x y ∂μ ∂τ ∂ν := by
  let G : (T × X) × X → ℝ := fun z => H z.1.1 z.2 z.1.2
  let G' : T × X × X → ℝ := fun z => H z.1 z.2.2 z.2.1
  have hG' : Integrable G' (τ.prod (μ.prod ν)) :=
    ((measurePreserving_prodAssoc τ μ ν).integrable_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding).mp hH
  calc
    (∫ r, ∫ x, ∫ y, H r x y ∂μ ∂ν ∂τ) =
        ∫ r, ∫ w, G' (r, w) ∂μ.prod ν ∂τ := by
      apply integral_congr_ae
      filter_upwards [hG'.prod_right_ae] with r hr
      exact (integral_prod_symm (fun w => G' (r, w)) hr).symm
    _ = ∫ w, G' w ∂τ.prod (μ.prod ν) := (integral_prod G' hG').symm
    _ = ∫ w, G w ∂(τ.prod μ).prod ν :=
      ((measurePreserving_prodAssoc τ μ ν).integral_comp
        MeasurableEquiv.prodAssoc.measurableEmbedding G').symm
    _ = ∫ x, ∫ w, G (w, x) ∂τ.prod μ ∂ν := integral_prod_symm G hH
    _ = ∫ x, ∫ r, ∫ y, H r x y ∂μ ∂τ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hH.prod_left_ae] with x hx
      exact integral_prod (fun w => G (w, x)) hx

omit [IsFiniteMeasure μ] in
private theorem mul_indicatorConstLp_ae {A : Set X} (hA : MeasurableSet A)
    (hfin : μ A ≠ ∞) (v : X → ℝ) :
    (fun x => v x * indicatorConstLp 2 hA hfin (1 : ℝ) x) =ᵐ[μ] A.indicator v := by
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hfin) (c := (1 : ℝ))]
    with x hx
  by_cases hxA : x ∈ A <;> simp [hx, hxA]

/-- A jointly integrable forcing tensor and the signed spatial pairings determine
the ordinary iterated integral almost everywhere on the finite output measure. -/
theorem ae_eq_initial_add_iterated_integral_of_signed_pairing
    (w : Lp ℝ 2 μ) (v : X → ℝ) (hv : Integrable v μ)
    (H : T → X → X → ℝ)
    (hH : Integrable (fun z : (T × X) × X => H z.1.1 z.2 z.1.2)
      ((τ.prod μ).prod μ))
    (hPair : ∀ g : Lp ℝ 2 μ,
      ⟪w, g⟫_ℝ = (∫ x, v x * g x ∂μ) +
        ∫ r, ∫ x, (∫ y, H r x y ∂μ) * g x ∂μ ∂τ) :
    (fun x => w x) =ᵐ[μ] fun x => v x + ∫ r, ∫ y, H r x y ∂μ ∂τ := by
  have hLoad : Integrable (fun x => ∫ r, ∫ y, H r x y ∂μ ∂τ) μ := by
    refine hH.integral_prod_right.congr ?_
    filter_upwards [hH.prod_left_ae] with x hx
    exact integral_prod _ hx
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp w).integrable (by norm_num)) (hv.add hLoad)
  intro A hA hfin
  let g : Lp ℝ 2 μ := indicatorConstLp 2 hA hfin.ne (1 : ℝ)
  have hLeft : ⟪w, g⟫_ℝ = ∫ x in A, w x ∂μ :=
    (real_inner_comm g w).trans (L2.inner_indicatorConstLp_one hA hfin.ne w)
  have hInitial : (∫ x, v x * g x ∂μ) = ∫ x in A, v x ∂μ :=
    (integral_congr_ae (mul_indicatorConstLp_ae hA hfin.ne v)).trans (integral_indicator hA)
  have hTest : (∫ r, ∫ x, (∫ y, H r x y ∂μ) * g x ∂μ ∂τ) =
      ∫ r, ∫ x in A, ∫ y, H r x y ∂μ ∂μ ∂τ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun r =>
      (integral_congr_ae (mul_indicatorConstLp_ae hA hfin.ne
        (fun x => ∫ y, H r x y ∂μ))).trans (integral_indicator hA)
  have hRestricted : Integrable (fun z : (T × X) × X => H z.1.1 z.2 z.1.2)
      ((τ.prod μ).prod (μ.restrict A)) :=
    hH.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  calc
    (∫ x in A, w x ∂μ) = ⟪w, g⟫_ℝ := hLeft.symm
    _ = (∫ x in A, v x ∂μ) + ∫ r, ∫ x in A, ∫ y, H r x y ∂μ ∂μ ∂τ :=
      (hPair g).trans (congrArg₂ (· + ·) hInitial hTest)
    _ = (∫ x in A, v x ∂μ) + ∫ x in A, ∫ r, ∫ y, H r x y ∂μ ∂τ ∂μ :=
      congrArg (_ + ·) (integral_time_space_swap hRestricted)
    _ = ∫ x in A, (v x + ∫ r, ∫ y, H r x y ∂μ ∂τ) ∂μ :=
      (integral_add hv.integrableOn hLoad.integrableOn).symm

omit [SFinite τ] in
/-- The product integrability criterion in the column order. The norm of
each column load has integral at most the absolute source load. -/
private theorem integrable_kernel_mul_of_column_mass
    {p : T → X → X → ℝ} {f : T × X → ℝ}
    (hp : Measurable (fun z : (T × X) × X => p z.1.1 z.2 z.1.2))
    (hf : Integrable f (τ.prod μ))
    (hNonneg : ∀ r x y, 0 ≤ p r x y)
    (hColumn : ∀ r y, Integrable (fun x => p r x y) μ)
    (hMass : ∀ r y, (∫ x, p r x y ∂μ) ≤ 1) :
    Integrable (fun z : (T × X) × X => p z.1.1 z.2 z.1.2 * f z.1)
      ((τ.prod μ).prod μ) := by
  let G : (T × X) × X → ℝ := fun z => p z.1.1 z.2 z.1.2 * f z.1
  have hG : AEStronglyMeasurable G ((τ.prod μ).prod μ) :=
    hp.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst
  refine (integrable_prod_iff hG).mpr ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall fun z => (hColumn z.1 z.2).mul_const (f z)
  · refine hf.norm.mono_nonneg hG.norm.integral_prod_right' ?_ ?_
    · exact Filter.Eventually.of_forall fun z => integral_nonneg (fun x => norm_nonneg (G (z, x)))
    · filter_upwards with z
      change (∫ x, ‖p z.1 x z.2 * f z‖ ∂μ) ≤ ‖f z‖
      simp_rw [norm_mul, fun x => Real.norm_of_nonneg (hNonneg z.1 x z.2)]
      rw [integral_mul_const]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hMass z.1 z.2) (norm_nonneg (f z))

end Fubini

/-- The forced bounded-open Dirichlet solution has the Duhamel formula at
the right endpoint, with an absolutely integrable forcing tensor. The kernels
are the continuous representatives of the original evolution and its adjoint. -/
theorem dirichlet_spacetime_forcing_duhamel_ae
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    {a b : ℝ} (hab : a < b)
    (f : SpaceTime d → ℝ) (hf : MemLp f 2 (volume.restrict (Ioo a b ×ˢ Ω)))
    (u₀ : Lp ℝ 2 (volume.restrict Ω))
    (k : (ab : {ab : ℝ × ℝ // ab.1 < ab.2}) → ContinuousEndpointKernel Ω
      (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.le)
      (dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.le)) :
    let μ := volume.restrict Ω
    let τ := volume.restrict (Ioo a b)
    let p (r : ℝ) (x y : Space d) :=
      if hr : r < b then (k ⟨(r, b), hr⟩).ambientDensity x y else 0
    Integrable (fun z : SpaceTime d × Space d => p z.1.1 z.2 z.1.2 * f z.1)
      ((τ.prod μ).prod μ) ∧
    (∀ᵐ x ∂μ, Integrable (fun z : SpaceTime d => p z.1 x z.2 * f z) (τ.prod μ)) ∧
    (∀ x, Integrable (fun y => p a x y * u₀ y) μ) ∧
    ∃ (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 μ),
      IsWeakSolution s K (Ioo a b) Ω u f ∧
      (∀ r x, x ∉ Ω → u (r, x) = 0) ∧
      ContinuousOn h (Icc a b) ∧ h a = u₀ ∧
      (∀ r ∈ Icc a b, ∃ hm : MemLp (fun x => u (r, x)) 2 μ,
        hm.toLp (fun x => u (r, x)) = h r) ∧
      ∀ᵐ x ∂μ, u (b, x) =
        (∫ y in Ω, p a x y * u₀ y) +
          ∫ r in Ioo a b, ∫ y in Ω, p r x y * f (r, y) := by
  classical
  intro μ τ p
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hBounded.measure_lt_top.ne
  have hfProd : MemLp f 2 (τ.prod μ) := by
    change MemLp f 2 ((volume.restrict (Ioo a b)).prod (volume.restrict Ω))
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hpApply (r : ℝ) (hr : r < b) (x y : Space d) :
      p r x y = (k ⟨(r, b), hr⟩).ambientDensity x y := dite_eq_left hr
  have hpZero (r : ℝ) (x y : Space d) (hxy : x ∉ Ω ∨ y ∉ Ω) :
      p r x y = 0 := by
    by_cases hr : r < b
    · exact (hpApply r hr x y).trans ((k ⟨(r, b), hr⟩).ambientDensity_eq_zero hxy)
    · exact dite_eq_right hr
  obtain ⟨kRev, hDual⟩ :=
    dirichlet_fixed_terminal_dual_density_exists hd hs hs₁ hds hlower hupper Ω hΩ
      hBounded hK b k
  dsimp only at hDual
  let restr : Set (ℝ × Space d × Space d) := Iio b ×ˢ (Ω ×ˢ Ω)
  let q : ℝ × Space d × Space d → ℝ := fun z => p z.1 z.2.2 z.2.1
  have hqOn : ContinuousOn q restr := hDual.2.2.congr (by
    intro z hz
    exact (hpApply z.1 hz.1 z.2.2 z.2.1).trans (hDual.1 z.1 hz.1 z.2.1 z.2.2).symm)
  have hqZero : EqOn q (fun _ => (0 : ℝ)) restrᶜ := by
    intro z hz
    change z ∉ restr at hz
    by_cases hr : z.1 < b
    · by_cases hy : z.2.1 ∈ Ω
      · have hx : z.2.2 ∉ Ω := fun hx => hz ⟨hr, hy, hx⟩
        exact hpZero _ _ _ (Or.inl hx)
      · exact hpZero _ _ _ (Or.inr hy)
    · exact dite_eq_right hr
  have hqMeas : Measurable q := by
    have hpiece : Measurable (restr.piecewise q (fun _ => (0 : ℝ))) :=
      hqOn.measurable_piecewise continuous_const.continuousOn
        (measurableSet_Iio.prod (hΩ.measurableSet.prod hΩ.measurableSet))
    have heq : restr.piecewise q (fun _ => (0 : ℝ)) = q := by
      funext z
      by_cases hz : z ∈ restr
      · exact piecewise_eq_of_mem _ _ _ hz
      · exact (piecewise_eq_of_notMem _ _ _ hz).trans (hqZero hz).symm
    exact heq ▸ hpiece
  have hpMeas : Measurable (fun z : SpaceTime d × Space d => p z.1.1 z.2 z.1.2) :=
    hqMeas.comp MeasurableEquiv.prodAssoc.measurable
  have hpNonneg (r : ℝ) (x y : Space d) : 0 ≤ p r x y := by
    by_cases hr : r < b
    · rw [hpApply r hr]
      exact (k ⟨(r, b), hr⟩).ambientDensity_nonneg x y
    · simpa only [show p r x y = 0 from dite_eq_right hr] using (le_rfl : (0 : ℝ) ≤ 0)
  have hpColumn (r : ℝ) (y : Space d) : Integrable (fun x => p r x y) μ := by
    by_cases hr : r < b
    · by_cases hy : y ∈ Ω
      · simp_rw [hpApply r hr, fun x => (k ⟨(r, b), hr⟩).ambientDensity_column x hy]
        exact ((k ⟨(r, b), hr⟩).column_data ⟨y, hy⟩).1.integrable (by norm_num)
      · simp_rw [fun x => hpZero r x y (Or.inr hy)]
        exact integrable_zero _ _ _
    · simp_rw [show ∀ x, p r x y = 0 from fun _ => dite_eq_right hr]
      exact integrable_zero _ _ _
  have hpMass (r : ℝ) (y : Space d) : (∫ x, p r x y ∂μ) ≤ 1 := by
    by_cases hr : r < b
    · have hEq (x : Space d) := (hpApply r hr x y).trans (hDual.1 r hr y x).symm
      simp_rw [hEq]
      exact hDual.2.1 r hr y
    · simp_rw [show ∀ x, p r x y = 0 from fun _ => dite_eq_right hr, integral_zero]
      exact zero_le_one
  have hProduct := integrable_kernel_mul_of_column_mass hpMeas
    (hfProd.integrable (by norm_num)) hpNonneg hpColumn hpMass
  have hInitialRow (x : Space d) : Integrable (fun y => p a x y * u₀ y) μ := by
    by_cases hx : x ∈ Ω
    · simp_rw [hpApply a hab, (k ⟨(a, b), hab⟩).ambientDensity_row hx]
      exact ((k ⟨(a, b), hab⟩).row_data ⟨x, hx⟩).2.2 u₀ |>.1
    · simp_rw [fun y => hpZero a x y (Or.inl hx), zero_mul]
      exact integrable_zero _ _ _
  obtain ⟨u, h, hu, hZero, hCont, hInit, hTrace, _, hPair⟩ :=
    dirichlet_spacetime_forcing_duhamel_pairing hd hs hs₁ Ω hΩ hBounded hK
      hlower hupper hab f hf u₀ (fun r hr => k ⟨(r, b), hr⟩)
  let v : Space d → ℝ := fun x => ∫ y in Ω, p a x y * u₀ y
  have hv : Integrable v μ := by
    have hfin : μ (univ : Set (Space d)) ≠ ∞ := (measure_lt_top μ univ).ne
    let g : Lp ℝ 2 μ := indicatorConstLp 2 MeasurableSet.univ hfin (1 : ℝ)
    have hvg : Integrable (fun x => v x * g x) μ := by
      simpa only [v, hpApply a hab] using (hPair g).1
    exact hvg.congr ((mul_indicatorConstLp_ae MeasurableSet.univ hfin v).trans
      (Filter.Eventually.of_forall fun x => indicator_of_mem (mem_univ x) v))
  have hSigned (g : Lp ℝ 2 μ) :
      ⟪h b, g⟫_ℝ = (∫ x, v x * g x ∂μ) +
        ∫ r, ∫ x, (∫ y, p r x y * f (r, y) ∂μ) * g x ∂μ ∂τ := by
    refine (hPair g).2.2.2.2.trans (congrArg₂ (· + ·) ?_ ?_)
    · simp only [v, μ, hpApply a hab]
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      simp only [μ, dite_eq_left hr, hpApply r hr.2]
  have hAE := ae_eq_initial_add_iterated_integral_of_signed_pairing (h b) v hv
    (fun r x y => p r x y * f (r, y)) hProduct hSigned
  obtain ⟨hm, hEq⟩ := hTrace b ⟨hab.le, le_rfl⟩
  have hRep := hm.coeFn_toLp
  rw [hEq] at hRep
  exact ⟨hProduct, hProduct.prod_left_ae, hInitialRow, u, h, hu, hZero, hCont, hInit, hTrace,
    hRep.symm.trans hAE⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
