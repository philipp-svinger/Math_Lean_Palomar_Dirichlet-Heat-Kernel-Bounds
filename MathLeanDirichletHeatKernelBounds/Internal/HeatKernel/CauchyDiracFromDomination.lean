/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletCauchyDensityComparison
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletTerminalPointSource
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceRowMass

/-! Transfer of a bounded-open Dirichlet terminal trace to the whole-space
continuous Cauchy density. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Metric Variational
open scoped Topology ENNReal

/-- A bounded test cannot distinguish a subprobability density `v` from a
dominated density `u` whose mass tends to one and whose test pairings have a
Dirac limit.  The pointwise estimate is the quantitative reason:
`|∫ (v-u) ψ| ≤ B * (1 - ∫ u)`. -/
theorem tendsto_integral_of_subprobability_dominance
    {ι α : Type*} [MeasurableSpace α] (μ : Measure α) (l : Filter ι)
    (pole : α) (ψ : α → ℝ) (B : ℝ) (u v : ι → α → ℝ)
    (hB : 0 ≤ B) (hψ : ∀ x, ‖ψ x‖ ≤ B)
    (hψMeas : AEStronglyMeasurable ψ μ)
    (huv : ∀ i, u i ≤ᵐ[μ] v i)
    (huInt : ∀ i, Integrable (u i) μ)
    (hvInt : ∀ i, Integrable (v i) μ)
    (hvMass : ∀ i, (∫ x, v i x ∂μ) ≤ 1)
    (huMass : Tendsto (fun i => ∫ x, u i x ∂μ) l (𝓝 1))
    (huTest : Tendsto (fun i => ∫ x, u i x * ψ x ∂μ) l (𝓝 (ψ pole))) :
    Tendsto (fun i => ∫ x, v i x * ψ x ∂μ) l (𝓝 (ψ pole)) := by
  have hψBound : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ B := Eventually.of_forall hψ
  have huTestInt (i : ι) : Integrable (fun x => u i x * ψ x) μ :=
    (huInt i).mul_bdd hψMeas hψBound
  have hvTestInt (i : ι) : Integrable (fun x => v i x * ψ x) μ :=
    (hvInt i).mul_bdd hψMeas hψBound
  have hGap (i : ι) :
      |(∫ x, v i x * ψ x ∂μ) - ∫ x, u i x * ψ x ∂μ| ≤
        B * (1 - ∫ x, u i x ∂μ) := by
    have hDiffInt : Integrable (fun x => v i x - u i x) μ := (hvInt i).sub (huInt i)
    have hDiffNonneg : 0 ≤ᵐ[μ] fun x => v i x - u i x := by
      filter_upwards [huv i] with x hx
      exact sub_nonneg.mpr hx
    have hDiffMass :
        (∫ x, v i x - u i x ∂μ) ≤ 1 - ∫ x, u i x ∂μ := by
      rw [integral_sub (hvInt i) (huInt i)]
      exact sub_le_sub_right (hvMass i) _
    have hProductInt : Integrable (fun x => (v i x - u i x) * ψ x) μ :=
      hDiffInt.mul_bdd hψMeas hψBound
    have hProductEq :
        (∫ x, v i x * ψ x ∂μ) - ∫ x, u i x * ψ x ∂μ =
          ∫ x, (v i x - u i x) * ψ x ∂μ := by
      rw [← integral_sub (hvTestInt i) (huTestInt i)]
      congr 1
      funext x
      ring
    have hProductBound : ∀ᵐ x ∂μ,
        ‖(v i x - u i x) * ψ x‖ ≤ B * (v i x - u i x) := by
      filter_upwards [hDiffNonneg, hψBound] with x hx hψx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using hψx) hx
    calc
      _ = ‖∫ x, (v i x - u i x) * ψ x ∂μ‖ := by
        rw [Real.norm_eq_abs, hProductEq]
      _ ≤ ∫ x, B * (v i x - u i x) ∂μ :=
        norm_integral_le_of_norm_le (hDiffInt.const_mul B) hProductBound
      _ = B * ∫ x, v i x - u i x ∂μ := by rw [integral_const_mul]
      _ ≤ B * (1 - ∫ x, u i x ∂μ) := mul_le_mul_of_nonneg_left hDiffMass hB
  have hUMassZero :
      Tendsto (fun i => 1 - ∫ x, u i x ∂μ) l (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub huMass
  have hUTestZero :
      Tendsto (fun i => (∫ x, u i x * ψ x ∂μ) - ψ pole) l (𝓝 0) := by
    simpa only [sub_self] using huTest.sub (tendsto_const_nhds (x := ψ pole))
  have hErrorBound : ∀ i : ι,
      |(∫ x, v i x * ψ x ∂μ) - ψ pole| ≤
        |(∫ x, u i x * ψ x ∂μ) - ψ pole| + B * (1 - ∫ x, u i x ∂μ) := by
    intro i
    calc
      _ = |((∫ x, v i x * ψ x ∂μ) - ∫ x, u i x * ψ x ∂μ) +
          ((∫ x, u i x * ψ x ∂μ) - ψ pole)| := by congr 1; ring
      _ ≤ |(∫ x, v i x * ψ x ∂μ) - ∫ x, u i x * ψ x ∂μ| +
          |(∫ x, u i x * ψ x ∂μ) - ψ pole| := abs_add_le _ _
      _ ≤ B * (1 - ∫ x, u i x ∂μ) +
          |(∫ x, u i x * ψ x ∂μ) - ψ pole| := add_le_add (hGap i) le_rfl
      _ = _ := by ring
  have hErrorMajorant :
      Tendsto
        (fun i => |(∫ x, u i x * ψ x ∂μ) - ψ pole| +
          B * (1 - ∫ x, u i x ∂μ)) l (𝓝 0) := by
    simpa [abs_zero] using hUTestZero.abs.add (hUMassZero.const_mul B)
  have hError :
      Tendsto (fun i => |(∫ x, v i x * ψ x ∂μ) - ψ pole|) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hErrorMajorant
      (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall hErrorBound)
  apply (tendsto_iff_norm_sub_tendsto_zero).2
  simpa only [Real.norm_eq_abs] using hError

/-- A bounded-open endpoint row is globally integrable after zero extension.
Its restricted `L²` row is `L¹` because the domain has finite volume; the
ambient row vanishes outside the domain. -/
theorem ContinuousEndpointKernel.ambientDensity_row_integrable_of_bounded
    {d : ℕ} {Ω : Set (Space d)} (hΩ : IsOpen Ω)
    (hBounded : Bornology.IsBounded Ω)
    {P Q : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)}
    (k : ContinuousEndpointKernel Ω P Q) (x : Ω) :
    Integrable (fun y => k.ambientDensity x.val y) (volume : Measure (Space d)) := by
  let μ : Measure (Space d) := (volume : Measure (Space d)).restrict Ω
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hBounded.measure_lt_top.ne
  have hRowOn : Integrable (k.row x) μ :=
    (k.row_data x).1.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hRowIndicator : Integrable (Ω.indicator (k.row x)) (volume : Measure (Space d)) := by
    rw [integrable_indicator_iff hΩ.measurableSet]
    exact hRowOn
  have hRowEq : k.row x = Ω.indicator (k.row x) := by
    funext y
    by_cases hy : y ∈ Ω <;>
      simp [ContinuousEndpointKernel.row, kernelSectionZero, hy]
  have hRowGlobal : Integrable (k.row x) (volume : Measure (Space d)) := by
    rw [hRowEq]
    exact hRowIndicator
  have hEq : (fun y => k.ambientDensity x.val y) = k.row x := by
    funext y
    exact k.ambientDensity_row x.property y
  rw [hEq]
  exact hRowGlobal

/-- The physical terminal row from a bounded-open endpoint kernel transfers
its Dirac trace to any continuous whole-space density of the same evolution.
For an application at a point `x`, take `Ω = ball x 1` in
`bounded_open_dirichlet_terminal_point_source`.  The whole-space row mass is
supplied by `wholeSpace_endpoint_density_pointwise_subunit_row_mass`; the only
local integrability premise is the bounded-domain kernel row on the ball. -/
theorem wholeSpace_terminal_trace_of_bounded_open_terminal_row
    {d : ℕ} (hd : 0 < d) {s lower upper b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hb : b ∈ Ioo (0 : ℝ) 1) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (hBounded : Bornology.IsBounded Ω) {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (x : Ω) :
    let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
    let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK
      hlower hupper ab.val.1 ab.val.2 ab.property.2.1.le
    let Q (ab : S) := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
      hK hlower hupper ab.val.1 ab.val.2 ab.property.2.1.le
    ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab))
    (w : SpaceTime d → ℝ)
    (_hRow : ∀ (t : ℝ) (ht : t ∈ Ico (0 : ℝ) b) (y : Space d),
      w (t,y) =
        (k ⟨(t,b), ⟨ht.1, ht.2, hb.2.le⟩⟩).ambientDensity x.val y)
    (_hOutside : ∀ (t : ℝ) (y : Space d), t ∉ Ico (0 : ℝ) b → w (t,y) = 0)
    (_hTrace : ∀ (ψ : Space d → ℝ), Continuous ψ →
      Tendsto (fun t => ∫ y, w (t,y) * ψ y)
        (𝓝[<] b) (𝓝 (ψ x.val)))
    (ρ : ∀ (t : ℝ) (ht : t < b), ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper t b ht.le)),
    ∀ (ψ : Space d → ℝ), Continuous ψ → ∀ B : ℝ, 0 ≤ B →
      (∀ y, ‖ψ y‖ ≤ B) →
      Tendsto
        (fun t => ∫ y,
          (if ht : t < b then (ρ t ht).density (x.val,y) else 0) * ψ y)
        (𝓝[<] b) (𝓝 (ψ x.val)) := by
  intro S P Q k w hRow hOutside hTrace ρ ψ hψ B hB hψBound
  let u : ℝ → Space d → ℝ := fun t y => w (t,y)
  let v : ℝ → Space d → ℝ := fun t y =>
    if ht : t < b then (ρ t ht).density (x.val,y) else 0
  have huInt (t : ℝ) : Integrable (u t) (volume : Measure (Space d)) := by
    by_cases ht : t ∈ Ico (0 : ℝ) b
    · have hEq : u t = fun y =>
          (k ⟨(t,b), ⟨ht.1, ht.2, hb.2.le⟩⟩).ambientDensity x.val y := by
        funext y
        exact hRow t ht y
      rw [hEq]
      exact ContinuousEndpointKernel.ambientDensity_row_integrable_of_bounded
        hΩ hBounded (k ⟨(t,b), ⟨ht.1, ht.2, hb.2.le⟩⟩) x
    · have hEq : u t = fun _ : Space d => (0 : ℝ) := by
        funext y
        simpa [u] using hOutside t y ht
      rw [hEq]
      exact integrable_zero _ _ _
  have huv : ∀ t, u t ≤ᵐ[(volume : Measure (Space d))] v t := by
    intro t
    by_cases ht : t ∈ Ico (0 : ℝ) b
    · have hCompare (y : Space d) :
          (k ⟨(t,b), ⟨ht.1, ht.2, hb.2.le⟩⟩).ambientDensity x.val y ≤
            (ρ t ht.2).density (x.val,y) :=
        dirichlet_ambientDensity_le_wholeSpace_evolution_density
          hd hs hs₁ ht.2 Ω hΩ hBounded hK hlower hupper
          (k ⟨(t,b), ⟨ht.1, ht.2, hb.2.le⟩⟩) (ρ t ht.2) x.val y
      apply Eventually.of_forall
      intro y
      change w (t,y) ≤ v t y
      rw [hRow t ht y]
      simpa [v, ht.2] using hCompare y
    · apply Eventually.of_forall
      intro y
      change w (t,y) ≤ v t y
      rw [hOutside t y ht]
      by_cases htb : t < b
      · simpa [v, htb] using (ρ t htb).nonnegative x.val y
      · simp [v, htb]
  have hvInt (t : ℝ) : Integrable (v t) (volume : Measure (Space d)) := by
    by_cases ht : t < b
    · simpa [v, ht] using
        (wholeSpace_endpoint_density_pointwise_subunit_row_mass
          hd hs hs₁ hlower hupper hK ht (ρ t ht) x.val).1
    · simp [v, ht]
  have hvMass (t : ℝ) :
      (∫ y, v t y ∂(volume : Measure (Space d))) ≤ 1 := by
    by_cases ht : t < b
    · simpa [v, ht] using
        (wholeSpace_endpoint_density_pointwise_subunit_row_mass
          hd hs hs₁ hlower hupper hK ht (ρ t ht) x.val).2
    · simp [v, ht]
  have huMass :
      Tendsto (fun t => ∫ y, u t y ∂(volume : Measure (Space d)))
        (𝓝[<] b) (𝓝 1) := by
    simpa [u] using hTrace (fun _ => (1 : ℝ)) continuous_const
  have huTest (ψ : Space d → ℝ) (hψ : Continuous ψ) :
      Tendsto (fun t => ∫ y, u t y * ψ y ∂(volume : Measure (Space d)))
        (𝓝[<] b) (𝓝 (ψ x.val)) := by
    simpa [u] using hTrace ψ hψ
  simpa [v] using
    (tendsto_integral_of_subprobability_dominance
      (μ := (volume : Measure (Space d))) (l := 𝓝[<] b)
      x.val ψ B u v hB hψBound hψ.aestronglyMeasurable huv huInt hvInt
      hvMass huMass (huTest ψ hψ))

/-- For every point `x`, the physical terminal trace on the bounded ball
`ball x 1` transfers to any chosen family of whole-space continuous endpoint
densities.  The only test restriction on the conclusion is boundedness, which
is exactly what lets the missing mass control the pairing error. -/
theorem wholeSpace_cauchy_terminal_dirac_trace_on_ball
    {d : ℕ} (hd : 0 < d) {s lower upper b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hb : b ∈ Ioo (0 : ℝ) 1) (x : Space d)
    (ρ : ∀ (t : ℝ) (ht : t < b), ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper t b ht.le)) :
    ∀ (ψ : Space d → ℝ), Continuous ψ → ∀ B : ℝ, 0 ≤ B →
      (∀ y, ‖ψ y‖ ≤ B) →
      Tendsto
        (fun t => ∫ y,
          (if ht : t < b then (ρ t ht).density (x,y) else 0) * ψ y)
        (𝓝[<] b) (𝓝 (ψ x)) := by
  obtain ⟨C_upper, hC_upper, c_lower, hc_lower, hTerminal⟩ :=
    bounded_open_dirichlet_terminal_point_source
      hd hs hs₁ hds hlower hupper
  let Ω : Set (Space d) := ball x 1
  have hΩ : IsOpen Ω := by
    dsimp [Ω]
    exact isOpen_ball
  have hBounded : Bornology.IsBounded Ω := by
    dsimp [Ω]
    exact isBounded_ball
  let xΩ : Ω := ⟨x, by
    dsimp [Ω]
    exact Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1)⟩
  obtain ⟨k, hRows, _, _⟩ := hTerminal Ω hΩ hBounded K hK
  obtain ⟨w, hRow, hOutside, hTrace, _⟩ := hRows b hb xΩ
  have hOutsideTime : ∀ (t : ℝ) (y : Space d),
      t ∉ Ico (0 : ℝ) b → w (t,y) = 0 := by
    intro t y ht
    apply hOutside (t,y)
    intro hProduct
    exact ht hProduct.1
  exact wholeSpace_terminal_trace_of_bounded_open_terminal_row
    hd hs hs₁ hlower hupper hb Ω hΩ hBounded hK xΩ k w hRow hOutsideTime hTrace ρ

/-- The pointwise comparison supplies a whole-space continuous density for
each physical interval.  Choosing those densities and applying the preceding
ball theorem gives an actual global Cauchy terminal Dirac trace. -/
theorem exists_wholeSpace_cauchy_terminal_dirac_trace_on_ball
    {d : ℕ} (hd : 0 < d) {s lower upper b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hb : b ∈ Ioo (0 : ℝ) 1) (x : Space d) :
    ∃ ρ : ∀ (t : ℝ) (ht : t < b), ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper t b ht.le),
      ∀ (ψ : Space d → ℝ), Continuous ψ → ∀ B : ℝ, 0 ≤ B →
        (∀ y, ‖ψ y‖ ≤ B) →
        Tendsto
          (fun t => ∫ y,
            (if ht : t < b then (ρ t ht).density (x,y) else 0) * ψ y)
          (𝓝[<] b) (𝓝 (ψ x)) := by
  classical
  obtain ⟨_, _, hChoose⟩ :=
    dirichlet_cauchy_pointwise_comparison_exists hd hs hs₁ hlower hupper
  let ρ : ∀ (t : ℝ) (ht : t < b), ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper t b ht.le) :=
    fun t ht => Classical.choose (hChoose K hK t b ht)
  exact ⟨ρ,
    wholeSpace_cauchy_terminal_dirac_trace_on_ball
      hd hs hs₁ hds hlower hupper hK hb x ρ⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
