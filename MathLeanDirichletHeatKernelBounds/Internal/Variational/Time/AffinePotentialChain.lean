/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ConvexChain

/-! Potential chain rules with affine growth in the energy space.

The constant part is evaluated against the dual primitive already constructed
from the original weak derivative. No stronger time regularity is assumed.
-/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology Interval RealInnerProductSpace InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Fixed energy vectors pair integrably with the original L² dual path. -/
theorem energy_static_pair_integrable (a b : ℝ)
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (v : V) : Integrable (fun s => g s v)
      ((volume : Measure ℝ).restrict (Ioo a b)) := by
  have hg : Integrable (g : ℝ → V →L[ℝ] ℝ)
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent (by norm_num))
  exact (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hg

/-- The static pairing identity on the same canonical closed-interval trace.
The dual primitive and its increments are consequences of the weak derivative. -/
theorem energy_static_pair_chain_rule (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g) (v : V)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ s in r..t, g s v) =
      ⟪T.inclusion v, energyTraceRep T a b hab ⟨(u, g), hw⟩ t⟫_ℝ -
        ⟪T.inclusion v, energyTraceRep T a b hab ⟨(u, g), hw⟩ r⟫_ℝ := by
  obtain ⟨h, F, hc, hae, _, hF, hinc⟩ := energy_timeTrace T a b hab u g hw
  have heq := energyTrace_unique T a b hab u h
    (energyTraceRep T a b hab ⟨(u, g), hw⟩) hc
    (energyTraceRep_spec T a b hab ⟨(u, g), hw⟩).1 hae
    (energyTraceRep_spec T a b hab ⟨(u, g), hw⟩).2
  have hg1 : IntegrableOn (g : ℝ → V →L[ℝ] ℝ) (Ioo a b) volume :=
    (Lp.memLp g).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hg : IntervalIntegrable (g : ℝ → V →L[ℝ] ℝ) volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).2
      (hg1.mono_set (fun (s : ℝ) (hs : s ∈ Ioo r t) =>
        ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩))
  have hi := congrArg (fun f : V →L[ℝ] ℝ => f v) (hinc r hr t ht)
  rw [ContinuousLinearMap.intervalIntegral_apply hg v] at hi
  rw [← hF t ht, ← hF r hr] at hi
  change ⟪h t, T.inclusion v⟫_ℝ - ⟪h r, T.inclusion v⟫_ℝ = _ at hi
  rw [heq ht, heq hr] at hi
  simpa only [real_inner_comm] using hi.symm

private theorem affine_normalized_norm_le (P : V → V) (v₀ : V)
    (C : ℝ) (hC : 0 < C) (hbound : ∀ v, ‖P v - v₀‖ ≤ C * ‖v‖) :
    ∀ v, ‖C⁻¹ • (P v - v₀)‖ ≤ ‖v‖ := by
  intro v
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC)]
  calc
    C⁻¹ * ‖P v - v₀‖ ≤ C⁻¹ * (C * ‖v‖) :=
      mul_le_mul_of_nonneg_left (hbound v) (inv_nonneg.mpr hC.le)
    _ = ‖v‖ := by rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]

private theorem affine_normalized_reconstruct (P : V → V) (v₀ : V)
    (C : ℝ) (hC : 0 < C) (v : V) :
    C • (C⁻¹ • (P v - v₀)) + v₀ = P v := by
  rw [smul_smul, mul_inv_cancel₀ hC.ne', one_smul, sub_add_cancel]

/-- Actual nonlinear dual pairings are integrable under affine value growth.
This statement concerns the literal representatives of the original paths. -/
theorem affineComposition_pair_integrable
    (P : V → V) (hP : Continuous P) (v₀ : V)
    (C : ℝ) (hC : 0 < C) (hbound : ∀ v, ‖P v - v₀‖ ≤ C * ‖v‖)
    (a b : ℝ)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b))) :
    Integrable (fun s => g s (P (u s)))
      ((volume : Measure ℝ).restrict (Ioo a b)) := by
  let Q : V → V := fun v => C⁻¹ • (P v - v₀)
  have hQ : Continuous Q := (hP.sub continuous_const).const_smul C⁻¹
  have hQbound : ∀ v, ‖Q v‖ ≤ ‖v‖ := affine_normalized_norm_le P v₀ C hC hbound
  have hi := (normDecreasingComposition_pair_integrable Q hQ hQbound u g).const_mul C
  apply (hi.add (energy_static_pair_integrable a b g v₀)).congr
  exact Filter.Eventually.of_forall (fun s => by
    change C * g s (Q (u s)) + g s v₀ = g s (P (u s))
    calc
      _ = g s (C • Q (u s) + v₀) := by simp only [map_add, map_smul, smul_eq_mul]
      _ = _ := congrArg (g s) (affine_normalized_reconstruct P v₀ C hC (u s)))

/-- The genuine weak potential chain rule for continuous affine-growth tests.
The original weak derivative and original canonical trace are retained. -/
theorem energy_affine_potential_chain_rule
    (T : HilbertTriple V H) (P : V → V) (hP : Continuous P)
    (PH : H → H) (J : H → ℝ) (hJcont : Continuous J)
    (hJ : ∀ x, HasFDerivAt J (innerSL ℝ (PH x)) x)
    (hcompat : ∀ v, T.inclusion (P v) = PH (T.inclusion v))
    (v₀ : V) (C : ℝ) (hC : 0 < C)
    (hbound : ∀ v, ‖P v - v₀‖ ≤ C * ‖v‖)
    (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ s in r..t, g s (P (u s))) =
      J (energyTraceRep T a b hab ⟨(u, g), hw⟩ t) -
        J (energyTraceRep T a b hab ⟨(u, g), hw⟩ r) := by
  let Q : V → V := fun v => C⁻¹ • (P v - v₀)
  let QH : H → H := fun x => C⁻¹ • (PH x - T.inclusion v₀)
  let K : H → ℝ := fun x => C⁻¹ * (J x - ⟪T.inclusion v₀, x⟫_ℝ)
  have hQ : Continuous Q := (hP.sub continuous_const).const_smul C⁻¹
  have hQbound : ∀ v, ‖Q v‖ ≤ ‖v‖ := affine_normalized_norm_le P v₀ C hC hbound
  have hKcont : Continuous K :=
    (hJcont.sub (innerSL ℝ (T.inclusion v₀)).continuous).const_mul C⁻¹
  have hK : ∀ x, HasFDerivAt K (innerSL ℝ (QH x)) x := by
    intro x
    have hd := ((hJ x).sub (innerSL ℝ (T.inclusion v₀)).hasFDerivAt).const_smul C⁻¹
    have hgrad : C⁻¹ • (innerSL ℝ (PH x) - innerSL ℝ (T.inclusion v₀)) =
        innerSL ℝ (QH x) := by
      ext y
      simp only [QH, smul_apply, sub_apply,
        innerSL_apply_apply, real_inner_smul_left, inner_sub_left, smul_eq_mul]
    simpa only [hgrad, K, Pi.smul_def, Pi.sub_def, smul_eq_mul,
      innerSL_apply_apply] using hd
  have hQcompat : ∀ v, T.inclusion (Q v) = QH (T.inclusion v) := by
    intro v
    simp only [Q, QH, map_smul, map_sub, hcompat]
  have hi := energy_potential_chain_rule T Q hQ hQbound QH K hKcont hK hQcompat
    a b hab u g hw r t hr ht hrt
  have hs := energy_static_pair_chain_rule T a b hab u g hw v₀ r t hr ht hrt
  have hsub : Ioo r t ⊆ Ioo a b :=
    fun s hs => ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hQi : IntervalIntegrable (fun s => g s (Q (u s))) volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).2
      ((show IntegrableOn (fun s => g s (Q (u s))) (Ioo a b) volume from
        normDecreasingComposition_pair_integrable Q hQ hQbound u g).mono_set hsub)
  have hsi : IntervalIntegrable (fun s => g s v₀) volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).2
      ((show IntegrableOn (fun s => g s v₀) (Ioo a b) volume from
        energy_static_pair_integrable a b g v₀).mono_set hsub)
  have hpoint : (fun s => g s (P (u s))) =
      (fun s => C * g s (Q (u s)) + g s v₀) := by
    funext s
    calc
      _ = g s (C • Q (u s) + v₀) :=
        congrArg (g s) (affine_normalized_reconstruct P v₀ C hC (u s)).symm
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
  rw [hpoint, intervalIntegral.integral_add (hQi.const_mul C) hsi,
    intervalIntegral.integral_const_mul, hi, hs]
  dsimp only [K]
  field_simp [hC.ne']
  ring

end MathLeanDirichletHeatKernelBounds.Internal.Variational
