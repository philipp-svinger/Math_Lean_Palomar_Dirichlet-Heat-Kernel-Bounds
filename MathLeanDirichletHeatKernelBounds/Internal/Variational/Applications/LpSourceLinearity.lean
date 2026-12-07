/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.DimensionSafeLpSource
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceLinearity

/-! Constructed zero-data source solutions and their real linear dependence. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

/-- Construct solutions for two actual finite mixed sources before choosing
the coefficients. Every real linear combination is the unique public solution
in the natural zero exterior and compact initial-trace class. Its continuous
trace and all closed-time sections are constructed from those same solutions.
This includes infinite time exponents and every `0 < s < 1` in dimension one. -/
theorem finiteLpTimeSup_publicSolution_linear_exists
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 2 ≤ p₁) (hp₂ : 2 ≤ p₂)
    (f₁ f₂ : SpaceTime d → ℝ)
    (hf₁ : AEStronglyMeasurable f₁ (volume.restrict (Ioo a b ×ˢ D)))
    (hf₂ : AEStronglyMeasurable f₂ (volume.restrict (Ioo a b ×ˢ D)))
    (hfin₁ : mixedLpNorm p₁ ∞ (Ioo a b) D f₁ < ∞)
    (hfin₂ : mixedLpNorm p₂ ∞ (Ioo a b) D f₂ < ∞) :
    ∃ (u₁ u₂ : SpaceTime d → ℝ)
      (h₁ h₂ : ℝ → Lp ℝ 2 (volume.restrict D)),
      IsWeakSolution s K (Ioo a b) D u₁ f₁ ∧
      IsWeakSolution s K (Ioo a b) D u₂ f₂ ∧
      (∀ t x, x ∉ D → u₁ (t, x) = 0 ∧ u₂ (t, x) = 0) ∧
      ContinuousOn h₁ (Icc a b) ∧ ContinuousOn h₂ (Icc a b) ∧
      h₁ a = 0 ∧ h₂ a = 0 ∧
      (∀ t ∈ Icc a b,
        ∃ hm₁ : MemLp (fun x => u₁ (t, x)) 2 (volume.restrict D),
        ∃ hm₂ : MemLp (fun x => u₂ (t, x)) 2 (volume.restrict D),
          hm₁.toLp (fun x => u₁ (t, x)) = h₁ t ∧
          hm₂.toLp (fun x => u₂ (t, x)) = h₂ t) ∧
      ∀ c₁ c₂ : ℝ,
        IsWeakSolution s K (Ioo a b) D
          (fun z => c₁ * u₁ z + c₂ * u₂ z)
          (fun z => c₁ * f₁ z + c₂ * f₂ z) ∧
        ContinuousOn (fun t => c₁ • h₁ t + c₂ • h₂ t) (Icc a b) ∧
        (∀ t ∈ Icc a b,
          ∃ hm : MemLp (fun x => c₁ * u₁ (t, x) + c₂ * u₂ (t, x)) 2
            (volume.restrict D),
            hm.toLp (fun x => c₁ * u₁ (t, x) + c₂ * u₂ (t, x)) =
              c₁ • h₁ t + c₂ • h₂ t) ∧
        (∀ A : Set (Space d), A ⊆ D →
          Tendsto (fun t => eLpNorm (fun x => c₁ * u₁ (t, x) + c₂ * u₂ (t, x)) 2
            (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0)) ∧
        ∀ v : SpaceTime d → ℝ,
          IsWeakSolution s K (Ioo a b) D v (fun z => c₁ * f₁ z + c₂ * f₂ z) →
          v =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0 →
          (∀ A : Set (Space d), IsCompact A → A ⊆ D →
            Tendsto (fun t => eLpNorm (fun x => v (t, x)) 2 (volume.restrict A))
              (nhdsWithin a (Ioi a)) (𝓝 0)) →
          v =ᵐ[volume.restrict (Ioo a b ×ˢ univ)]
            (fun z => c₁ * u₁ z + c₂ * u₂ z) := by
  have hzero : MemLp (fun _ : Space d => (0 : ℝ)) 2 (volume.restrict D) := MemLp.zero
  obtain ⟨u₁, h₁, hu₁, hz₁, hh₁, hi₁, hsec₁, _, _, _⟩ :=
    finiteLpTimeSup_publicSolution_exists hd hs0 hs1 hab D hD hbD hK hlower hupper hp₁
      f₁ hf₁ hfin₁ (fun _ => 0) hzero
  obtain ⟨u₂, h₂, hu₂, hz₂, hh₂, hi₂, hsec₂, _, _, _⟩ :=
    finiteLpTimeSup_publicSolution_exists hd hs0 hs1 hab D hD hbD hK hlower hupper hp₂
      f₂ hf₂ hfin₂ (fun _ => 0) hzero
  have hinit₁ : h₁ a = 0 := hi₁.trans hzero.toLp_zero
  have hinit₂ : h₂ a = 0 := hi₂.trans hzero.toLp_zero
  refine ⟨u₁, u₂, h₁, h₂, hu₁, hu₂, ?_, hh₁, hh₂, hinit₁, hinit₂, ?_, ?_⟩
  · intro t x hx
    exact ⟨hz₁ t x hx, hz₂ t x hx⟩
  · intro t ht
    obtain ⟨hm₁, heq₁⟩ := hsec₁ t ht
    obtain ⟨hm₂, heq₂⟩ := hsec₂ t ht
    exact ⟨hm₁, hm₂, heq₁, heq₂⟩
  · intro c₁ c₂
    have hsol := publicWeakSolution_linear_sources hu₁ hu₂ c₁ c₂
    have hcont := (hh₁.const_smul c₁).add (hh₂.const_smul c₂)
    have hsections : ∀ t ∈ Icc a b,
        ∃ hm : MemLp (fun x => c₁ * u₁ (t, x) + c₂ * u₂ (t, x)) 2
          (volume.restrict D),
          hm.toLp (fun x => c₁ * u₁ (t, x) + c₂ * u₂ (t, x)) =
            c₁ • h₁ t + c₂ • h₂ t := by
      intro t ht
      obtain ⟨hm₁, heq₁⟩ := hsec₁ t ht
      obtain ⟨hm₂, heq₂⟩ := hsec₂ t ht
      have hm₁' := hm₁.const_smul c₁
      have hm₂' := hm₂.const_smul c₂
      refine ⟨hm₁'.add hm₂', ?_⟩
      change (hm₁'.add hm₂').toLp
        ((c₁ • fun x => u₁ (t, x)) + (c₂ • fun x => u₂ (t, x))) = _
      rw [MemLp.toLp_add hm₁' hm₂', MemLp.toLp_const_smul c₁ hm₁,
        MemLp.toLp_const_smul c₂ hm₂, heq₁, heq₂]
    have hpath : hzero.toLp (fun _ : Space d => (0 : ℝ)) =
        c₁ • h₁ a + c₂ • h₂ a := by
      rw [hinit₁, hinit₂, smul_zero, smul_zero, add_zero]
      exact hzero.toLp_zero
    have htrace : ∀ A : Set (Space d), A ⊆ D →
        Tendsto (fun t => eLpNorm (fun x => c₁ * u₁ (t, x) + c₂ * u₂ (t, x)) 2
          (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0) := by
      intro A hAD
      simpa only [sub_zero] using energyRepresentative_shiftedInitialTrace D hab
        (fun z => c₁ * u₁ z + c₂ * u₂ z) (fun t => c₁ • h₁ t + c₂ • h₂ t)
        hcont hsections (fun _ => 0) hzero hpath A hAD
    have hz : (fun z => c₁ * u₁ z + c₂ * u₂ z) =ᵐ[
        volume.restrict (Ioo a b ×ˢ Dᶜ)] 0 := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet.compl)]
        with z hz
      simp only [hz₁ z.1 z.2 hz.2, hz₂ z.1 z.2 hz.2, mul_zero, add_zero, Pi.zero_apply]
    refine ⟨hsol, hcont, hsections, htrace, ?_⟩
    intro v hv hvz hvi
    apply finiteLpTimeSup_publicSolution_unique hd hs0 hs1 hab hK hlower hupper
      (fun _ => 0) hzero hsol hz (fun A _ hAD => ?_) hv hvz (fun A hA hAD => ?_)
    · simpa only [sub_zero] using htrace A hAD
    · simpa only [sub_zero] using hvi A hA hAD

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
