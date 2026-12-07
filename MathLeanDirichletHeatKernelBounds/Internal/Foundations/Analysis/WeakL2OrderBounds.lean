/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic.NormNum

/-! Weak limits in real `L²` preserve order intervals whose endpoints are themselves in `L²`. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory
open scoped ENNReal Topology

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- A weak limit of a sequence in a closed convex set belongs to that set.

The weak convergence hypothesis is expressed by convergence against every continuous real linear
functional. -/
theorem weakLimit_mem_of_forall_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {u : ℕ → E} {v : E}
    (hs : Convex ℝ s) (hclosed : IsClosed s)
    (hweak : ∀ ℓ : E →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v)))
    (hu : ∀ n, u n ∈ s) : v ∈ s := by
  by_contra hv
  obtain ⟨ℓ, c, hsep, hvsep⟩ := geometric_hahn_banach_closed_point hs hclosed hv
  have hupper : ∀ n, ℓ (u n) ≤ c := fun n => (hsep (u n) (hu n)).le
  have hvupper : ℓ v ≤ c :=
    le_of_tendsto (hweak ℓ) (Eventually.of_forall hupper)
  exact (not_le_of_gt hvsep) hvupper

private theorem realLp_Icc_convex {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a b : Lp ℝ 2 μ) : Convex ℝ (Set.Icc a b) := by
  intro f hf g hg r s hr hs hrs
  change a ≤ r • f + s • g ∧ r • f + s • g ≤ b
  constructor
  · have hAE : ∀ᵐ x ∂μ, a x ≤ (r • f + s • g) x := by
      filter_upwards [Lp.coeFn_add (r • f) (s • g), Lp.coeFn_smul r f, Lp.coeFn_smul s g,
        (Lp.coeFn_le a f).mpr hf.1, (Lp.coeFn_le a g).mpr hg.1] with x hadd hrf hsg haf hag
      simp only [hadd, Pi.add_apply, hrf, hsg, Pi.smul_apply]
      calc
        a x = (r + s) • a x := by rw [hrs, one_smul]
        _ = r • a x + s • a x := by rw [add_smul]
        _ ≤ r • f x + s • g x :=
          add_le_add (smul_le_smul_of_nonneg_left haf hr) (smul_le_smul_of_nonneg_left hag hs)
    exact (Lp.coeFn_le a (r • f + s • g)).mp hAE
  · have hAE : ∀ᵐ x ∂μ, (r • f + s • g) x ≤ b x := by
      filter_upwards [Lp.coeFn_add (r • f) (s • g), Lp.coeFn_smul r f, Lp.coeFn_smul s g,
        (Lp.coeFn_le f b).mpr hf.2, (Lp.coeFn_le g b).mpr hg.2] with x hadd hrf hsg hfb hgb
      simp only [hadd, Pi.add_apply, hrf, hsg, Pi.smul_apply]
      calc
        r • f x + s • g x ≤ r • b x + s • b x :=
          add_le_add (smul_le_smul_of_nonneg_left hfb hr) (smul_le_smul_of_nonneg_left hgb hs)
        _ = (r + s) • b x := by rw [add_smul]
        _ = b x := by rw [hrs, one_smul]
    exact (Lp.coeFn_le (r • f + s • g) b).mp hAE

/-- If a sequence in real `L²` lies between two `L²` elements, every weak limit lies between
those same elements. -/
theorem weakLimit_order_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a b : Lp ℝ 2 μ) (u : ℕ → Lp ℝ 2 μ) (v : Lp ℝ 2 μ)
    (hweak : ∀ ℓ : Lp ℝ 2 μ →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v)))
    (hbound : ∀ n, a ≤ u n ∧ u n ≤ b) : a ≤ v ∧ v ≤ b := by
  have hconvex : Convex ℝ (Set.Icc a b) := realLp_Icc_convex μ a b
  have hclosed : IsClosed (Set.Icc a b) := isClosed_Icc
  have hmem : v ∈ Set.Icc a b :=
    weakLimit_mem_of_forall_mem hconvex hclosed hweak fun n => by
      simpa only [Set.mem_Icc] using hbound n
  simpa only [Set.mem_Icc] using hmem

/-- The order bounds on a weak `L²` limit hold almost everywhere for the representatives supplied
by the `Lp` coercions. -/
theorem weakLimit_ae_order_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a b : Lp ℝ 2 μ) (u : ℕ → Lp ℝ 2 μ) (v : Lp ℝ 2 μ)
    (hweak : ∀ ℓ : Lp ℝ 2 μ →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v)))
    (hbound : ∀ n, a ≤ u n ∧ u n ≤ b) :
    (∀ᵐ x ∂μ, a x ≤ v x) ∧ (∀ᵐ x ∂μ, v x ≤ b x) := by
  obtain ⟨hav, hvb⟩ := weakLimit_order_bounds μ a b u v hweak hbound
  exact ⟨(Lp.coeFn_le a v).mpr hav, (Lp.coeFn_le v b).mpr hvb⟩

end MathLeanDirichletHeatKernelBounds.Internal
