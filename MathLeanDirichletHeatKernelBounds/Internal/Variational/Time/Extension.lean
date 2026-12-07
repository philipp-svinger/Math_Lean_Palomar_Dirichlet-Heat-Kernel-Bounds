/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Primitive

/-! Reflection of Bochner time paths on bounded intervals. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set

/-- Reflection about `c / 2` preserves Lebesgue measure between the corresponding
open intervals. -/
theorem energyTime_reflect_measurePreserving (a b c : ℝ) :
    MeasurePreserving (fun t : ℝ => c - t)
      ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a)))
      ((volume : Measure ℝ).restrict (Ioo a b)) := by
  have hf : Measurable (fun t : ℝ => c - t) := measurable_const.sub measurable_id
  have hp : MeasurePreserving (fun t : ℝ => c - t)
      (volume : Measure ℝ) volume := volume.measurePreserving_sub_left c
  refine ⟨hf, ?_⟩
  have hpre : (fun t : ℝ => c - t) ⁻¹' Ioo a b = Ioo (c - b) (c - a) := by
    ext t
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  calc
    ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a))).map (fun t : ℝ => c - t) =
        ((volume : Measure ℝ).map (fun t : ℝ => c - t)).restrict (Ioo a b) := by
          rw [Measure.restrict_map hf measurableSet_Ioo, hpre]
    _ = (volume : Measure ℝ).restrict (Ioo a b) := by rw [hp.map_eq]

/-- A reflected Bochner L² path has the same L² norm on the reflected interval. -/
theorem energyTime_reflect_memLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a b c : ℝ) (f : ℝ → E)
    (hf : MemLp f 2 ((volume : Measure ℝ).restrict (Ioo a b))) :
    MemLp (fun t => f (c - t)) 2
      ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a))) ∧
    eLpNorm (fun t => f (c - t)) 2
      ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a))) =
      eLpNorm f 2 ((volume : Measure ℝ).restrict (Ioo a b)) := by
  have hp := energyTime_reflect_measurePreserving a b c
  exact ⟨hf.comp_measurePreserving hp,
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hp⟩

/-- Reflection of an actual W pair produces L² paths with the derivative's
orientation reversed. Both component L² norms are unchanged. -/
theorem energyTime_reflect_pair
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b c : ℝ)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (_hw : HasEnergyTimeDerivative T (Ioo a b) u g) :
    ∃ (ur : Lp V 2 ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a))))
      (gr : Lp (V →L[ℝ] ℝ) 2
        ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a)))),
      (ur : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo (c - b) (c - a))]
        (fun t => u (c - t)) ∧
      (gr : ℝ → V →L[ℝ] ℝ) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo (c - b) (c - a))]
        (fun t => -(g (c - t))) ∧
      eLpNorm (ur : ℝ → V) 2
        ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a))) =
        eLpNorm (u : ℝ → V) 2 ((volume : Measure ℝ).restrict (Ioo a b)) ∧
      eLpNorm (gr : ℝ → V →L[ℝ] ℝ) 2
        ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a))) =
        eLpNorm (g : ℝ → V →L[ℝ] ℝ) 2
          ((volume : Measure ℝ).restrict (Ioo a b)) := by
  obtain ⟨hu, hunorm⟩ := energyTime_reflect_memLp a b c (u : ℝ → V) (Lp.memLp u)
  obtain ⟨hg, hgnorm⟩ := energyTime_reflect_memLp a b c
    (g : ℝ → V →L[ℝ] ℝ) (Lp.memLp g)
  let ur := hu.toLp (fun t => u (c - t))
  let gr := hg.neg.toLp (fun t => -(g (c - t)))
  refine ⟨ur, gr, hu.coeFn_toLp, hg.neg.coeFn_toLp, ?_, ?_⟩
  · exact (eLpNorm_congr_ae hu.coeFn_toLp).trans hunorm
  · exact (eLpNorm_congr_ae hg.neg.coeFn_toLp).trans
      ((eLpNorm_neg _ _ _).trans hgnorm)

/-- The V* representative reflects continuously and agrees almost everywhere
with the reflected pivot path, without requiring any H trace. -/
theorem energyTime_reflect_dual_representative
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b c : ℝ) (hab : a ≤ b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g) :
    ∃ F : ℝ → V →L[ℝ] ℝ,
      ContinuousOn F (Icc (c - b) (c - a)) ∧
      (fun t => T.pivot (T.inclusion (u (c - t)))) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo (c - b) (c - a))] F := by
  obtain ⟨F, hF, hae, _⟩ :=
    HasEnergyTimeDerivative.dual_representative T a b hab u g hw
  refine ⟨fun t => F (c - t), ?_, ?_⟩
  · have hm : Set.MapsTo (fun t : ℝ => c - t) (Icc (c - b) (c - a)) (Icc a b) := by
      intro t ht
      simp only [mem_Icc] at ht ⊢
      constructor <;> linarith [ht.1, ht.2]
    have hcont : ContinuousOn F (Icc a b) := by
      simpa [uIcc_of_le hab] using hF.continuousOn
    exact hcont.comp (continuous_const.sub continuous_id).continuousOn hm
  · exact (energyTime_reflect_measurePreserving a b c).quasiMeasurePreserving.ae_eq_comp hae

/-- Reflection reverses the weak time derivative. The V* primitive supplies
the reflected representative, so the result does not depend on H traces. -/
theorem energyTime_reflect_W
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b c : ℝ) (hab : a ≤ b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g) :
    ∃ (ur : Lp V 2 ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a))))
      (gr : Lp (V →L[ℝ] ℝ) 2
        ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a)))),
      HasEnergyTimeDerivative T (Ioo (c - b) (c - a)) ur gr ∧
      (ur : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo (c - b) (c - a))]
        (fun t => u (c - t)) ∧
      (gr : ℝ → V →L[ℝ] ℝ) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo (c - b) (c - a))]
        (fun t => -(g (c - t))) ∧
      eLpNorm (ur : ℝ → V) 2
        ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a))) =
        eLpNorm (u : ℝ → V) 2 ((volume : Measure ℝ).restrict (Ioo a b)) ∧
      eLpNorm (gr : ℝ → V →L[ℝ] ℝ) 2
        ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a))) =
        eLpNorm (g : ℝ → V →L[ℝ] ℝ) 2
          ((volume : Measure ℝ).restrict (Ioo a b)) := by
  obtain ⟨ur, gr, hur, hgr, hunorm, hgnorm⟩ :=
    energyTime_reflect_pair T a b c u g hw
  obtain ⟨F, _hAC, hae, hinc⟩ :=
    HasEnergyTimeDerivative.dual_representative T a b hab u g hw
  have hFae : (fun t => T.pivot (T.inclusion ((ur : ℝ → V) t))) =ᵐ[
      (volume : Measure ℝ).restrict (Ioo (c - b) (c - a))]
      (fun t => F (c - t)) := by
    have href := (energyTime_reflect_measurePreserving a b c).quasiMeasurePreserving.ae_eq_comp hae
    filter_upwards [hur, href] with t ht htF
    simpa only [ht, Function.comp_def] using htF
  have hgrIcc : (gr : ℝ → V →L[ℝ] ℝ) =ᵐ[
      (volume : Measure ℝ).restrict (Icc (c - b) (c - a))]
      (fun t => -(g (c - t))) := by
    exact (Measure.restrict_congr_set (Ioo_ae_eq_Icc :
      Ioo (c - b) (c - a) =ᵐ[(volume : Measure ℝ)]
        Icc (c - b) (c - a))) ▸ hgr
  have hincR : ∀ s ∈ Icc (c - b) (c - a), ∀ t ∈ Icc (c - b) (c - a),
      F (c - t) - F (c - s) = ∫ τ in s..t, (gr τ : V →L[ℝ] ℝ) := by
    intro s hs t ht
    have hs' : c - s ∈ Icc a b := by
      simp only [mem_Icc] at hs ⊢
      constructor <;> linarith [hs.1, hs.2]
    have ht' : c - t ∈ Icc a b := by
      simp only [mem_Icc] at ht ⊢
      constructor <;> linarith [ht.1, ht.2]
    calc
      F (c - t) - F (c - s) = ∫ τ in (c - s)..(c - t), (g τ : V →L[ℝ] ℝ) :=
        hinc (c - s) hs' (c - t) ht'
      _ = ∫ τ in s..t, -(g (c - τ) : V →L[ℝ] ℝ) := by
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left]
        exact intervalIntegral.integral_symm (c - t) (c - s)
      _ = ∫ τ in s..t, (gr τ : V →L[ℝ] ℝ) := by
        apply intervalIntegral.integral_congr_ae_restrict
        apply ae_restrict_of_ae_restrict_of_subset _ hgrIcc.symm
        intro x hx
        rcases (mem_uIoc).mp hx with hx | hx
        · exact ⟨hs.1.trans hx.1.le, hx.2.trans ht.2⟩
        · exact ⟨ht.1.trans hx.1.le, hx.2.trans hs.2⟩
  refine ⟨ur, gr, ?_, hur, hgr, hunorm, hgnorm⟩
  exact energyDerivative_of_dual_representative T (c - b) (c - a)
    (by linarith) ur gr (fun t => F (c - t)) hFae hincR

/-- Every absolutely continuous dual representative of a reflected path has
the endpoint values of every representative of the original W path. -/
theorem energyTime_reflect_dual_endpoints
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b c : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g)
    (ur : Lp V 2 ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a))))
    (hur : (ur : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo (c - b) (c - a))]
      (fun t => u (c - t)))
    (Fref Forig : ℝ → V →L[ℝ] ℝ)
    (hACref : AbsolutelyContinuousOnInterval Fref (c - b) (c - a))
    (hACorig : AbsolutelyContinuousOnInterval Forig a b)
    (haeref : (fun t => T.pivot (T.inclusion ((ur : ℝ → V) t))) =ᵐ[(volume : Measure ℝ).restrict
      (Ioo (c - b) (c - a))] Fref)
    (haeorig : (fun t => T.pivot (T.inclusion ((u : ℝ → V) t))) =ᵐ[(volume : Measure ℝ).restrict
      (Ioo a b)] Forig) :
    Fref (c - b) = Forig b ∧ Fref (c - a) = Forig a := by
  obtain ⟨F, hAC, hae, _⟩ :=
    HasEnergyTimeDerivative.dual_representative T a b hab.le u g hw
  have hForig : EqOn Forig F (Icc a b) :=
    dualTrace_unique a b hab Forig F hACorig hAC (haeorig.symm.trans hae)
  have hreflect : (fun t => T.pivot (T.inclusion ((ur : ℝ → V) t))) =ᵐ[
      (volume : Measure ℝ).restrict (Ioo (c - b) (c - a))]
      (fun t => F (c - t)) := by
    have href := (energyTime_reflect_measurePreserving a b c).quasiMeasurePreserving.ae_eq_comp hae
    filter_upwards [hur, href] with t ht htF
    simpa only [ht, Function.comp_def] using htF
  have hcont : ContinuousOn (fun t => F (c - t)) (Icc (c - b) (c - a)) := by
    have hmap : MapsTo (fun t : ℝ => c - t) (Icc (c - b) (c - a)) (Icc a b) := by
      intro t ht
      simp only [mem_Icc] at ht ⊢
      constructor <;> linarith [ht.1, ht.2]
    have hFcont : ContinuousOn F (Icc a b) := by
      simpa [uIcc_of_le hab.le] using hAC.continuousOn
    exact hFcont.comp (continuous_const.sub continuous_id).continuousOn hmap
  have hFref : EqOn Fref (fun t => F (c - t)) (Icc (c - b) (c - a)) := by
    apply Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) (by linarith : c - b ≠ c - a)
    · exact ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc
        (haeref.symm.trans hreflect)
    · simpa [uIcc_of_le (by linarith : c - b ≤ c - a)] using hACref.continuousOn
    · exact hcont
  constructor
  · rw [hFref ⟨le_rfl, by linarith⟩, hForig ⟨hab.le, le_rfl⟩]
    simp
  · rw [hFref ⟨by linarith, le_rfl⟩, hForig ⟨le_rfl, hab.le⟩]
    simp

/-- Reflection across the left endpoint can be joined to the original W path
using only its continuous dual primitive. -/
theorem energyTime_reflect_left_extension
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g) :
    ∃ (ul : Lp V 2 ((volume : Measure ℝ).restrict (Ioo (2*a-b) b)))
      (gl : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo (2*a-b) b))),
      HasEnergyTimeDerivative T (Ioo (2*a-b) b) ul gl ∧
      (ul : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (u : ℝ → V) ∧
      (gl : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (g : ℝ → V →L[ℝ] ℝ) ∧
      (ul : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo (2*a-b) a)]
        (fun t => u (2*a-t)) ∧
      (gl : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo (2*a-b) a)]
        (fun t => -(g (2*a-t))) := by
  have ha : 2*a-a = a := by ring
  have href : ∃ (ur : Lp V 2 ((volume : Measure ℝ).restrict (Ioo (2*a-b) a)))
      (gr : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo (2*a-b) a))),
      HasEnergyTimeDerivative T (Ioo (2*a-b) a) ur gr ∧
      (ur : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo (2*a-b) a)]
        (fun t => u (2*a-t)) ∧
      (gr : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo (2*a-b) a)]
        (fun t => -(g (2*a-t))) ∧
      eLpNorm (ur : ℝ → V) 2 ((volume : Measure ℝ).restrict (Ioo (2*a-b) a)) =
        eLpNorm (u : ℝ → V) 2 ((volume : Measure ℝ).restrict (Ioo a b)) ∧
      eLpNorm (gr : ℝ → V →L[ℝ] ℝ) 2
        ((volume : Measure ℝ).restrict (Ioo (2*a-b) a)) =
        eLpNorm (g : ℝ → V →L[ℝ] ℝ) 2
          ((volume : Measure ℝ).restrict (Ioo a b)) := by
    have h := energyTime_reflect_W T a b (2*a) hab.le u g hw
    rw [ha] at h
    exact h
  obtain ⟨ur, gr, hwR, hur, hgr, _, _⟩ := href
  have htrace : ∀ F₁ F₂ : ℝ → V →L[ℝ] ℝ,
      (fun t => T.pivot (T.inclusion ((ur : ℝ → V) t))) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo (2*a-b) a)] F₁ →
      (fun t => T.pivot (T.inclusion ((u : ℝ → V) t))) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo a b)] F₂ →
      AbsolutelyContinuousOnInterval F₁ (2*a-b) a →
      AbsolutelyContinuousOnInterval F₂ a b → F₁ a = F₂ a := by
    intro F₁ F₂ hae₁ hae₂ hAC₁ hAC₂
    have hendpoint := energyTime_reflect_dual_endpoints T a b (2*a) hab u g hw
    rw [ha] at hendpoint
    have h : F₁ (2*a-b) = F₂ b ∧ F₁ a = F₂ a :=
      hendpoint ur hur F₁ F₂ hAC₁ hAC₂ hae₁ hae₂
    simpa [ha] using h.2
  obtain ⟨ul, gl, hW, huR, hu, hgR, hg⟩ :=
    HasEnergyTimeDerivative.glue T (2*a-b) a b (by linarith) hab
      ur u gr g hwR hw htrace
  refine ⟨ul, gl, hW, hu, hg, ?_, ?_⟩
  · exact huR.trans hur
  · exact hgR.trans hgr

/-- A W path extends by reflection across both endpoints. The derivative has
the reversed sign on each reflected piece, and the original pair is recovered
almost everywhere in the middle. No H-valued endpoint trace is used. -/
theorem energyTime_reflect_extension
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g) :
    ∃ (ue : Lp V 2 ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))))
      (ge : Lp (V →L[ℝ] ℝ) 2
        ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a)))),
      HasEnergyTimeDerivative T (Ioo (2*a-b) (2*b-a)) ue ge ∧
      (ue : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (u : ℝ → V) ∧
      (ge : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (g : ℝ → V →L[ℝ] ℝ) ∧
      (ue : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo (2*a-b) a)]
        (fun t => u (2*a-t)) ∧
      (ge : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo (2*a-b) a)]
        (fun t => -(g (2*a-t))) ∧
      (ue : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo b (2*b-a))]
        (fun t => u (2*b-t)) ∧
      (ge : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo b (2*b-a))]
        (fun t => -(g (2*b-t))) := by
  obtain ⟨ul, gl, hWl, hu, hg, huL, hgL⟩ :=
    energyTime_reflect_left_extension T a b hab u g hw
  have hb : 2*b-b = b := by ring
  have href := energyTime_reflect_W T a b (2*b) hab.le u g hw
  rw [hb] at href
  obtain ⟨ur, gr, hWr, huR, hgR, _, _⟩ := href
  have htrace : ∀ F₁ F₂ : ℝ → V →L[ℝ] ℝ,
      (fun t => T.pivot (T.inclusion ((ul : ℝ → V) t))) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo (2*a-b) b)] F₁ →
      (fun t => T.pivot (T.inclusion ((ur : ℝ → V) t))) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo b (2*b-a))] F₂ →
      AbsolutelyContinuousOnInterval F₁ (2*a-b) b →
      AbsolutelyContinuousOnInterval F₂ b (2*b-a) → F₁ b = F₂ b := by
    intro F₁ F₂ hae₁ hae₂ hAC₁ hAC₂
    obtain ⟨Forig, hACorig, haeorig, _⟩ :=
      HasEnergyTimeDerivative.dual_representative T a b hab.le u g hw
    have hsub : Ioo a b ⊆ Ioo (2*a-b) b := by
      intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩
    have hae₁' : (fun t => T.pivot (T.inclusion ((u : ℝ → V) t))) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo a b)] F₁ := by
      have hlocal := ae_restrict_of_ae_restrict_of_subset hsub hae₁
      filter_upwards [hu.symm, hlocal] with t ht hF
      simpa only [ht] using hF
    have hsubcc : uIcc a b ⊆ uIcc (2*a-b) b := by
      simp only [uIcc_of_le hab.le, uIcc_of_le (by linarith : 2*a-b ≤ b)]
      intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩
    have hAC₁' : AbsolutelyContinuousOnInterval F₁ a b := hAC₁.mono hsubcc
    have hEq := dualTrace_unique a b hab F₁ Forig hAC₁' hACorig
      (hae₁'.symm.trans haeorig)
    have hendpoint := energyTime_reflect_dual_endpoints T a b (2*b) hab u g hw
    rw [hb] at hendpoint
    have hr : F₂ b = Forig b :=
      (hendpoint ur huR F₂ Forig hAC₂ hACorig hae₂ haeorig).1
    exact (hEq ⟨hab.le, le_rfl⟩).trans hr.symm
  obtain ⟨ue, ge, hWe, hueL, hueR, hgeL, hgeR⟩ :=
    HasEnergyTimeDerivative.glue T (2*a-b) b (2*b-a)
      (by linarith) (by linarith) ul ur gl gr hWl hWr htrace
  have hmid : Ioo a b ⊆ Ioo (2*a-b) b := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hleft : Ioo (2*a-b) a ⊆ Ioo (2*a-b) b := by
    intro t ht
    exact ⟨ht.1, ht.2.trans hab⟩
  refine ⟨ue, ge, hWe, ?_, ?_, ?_, ?_, hueR.trans huR, hgeR.trans hgR⟩
  · have hloc : (ue : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (ul : ℝ → V) := ae_restrict_of_ae_restrict_of_subset hmid hueL
    exact hloc.trans hu
  · have hloc : (ge : ℝ → V →L[ℝ] ℝ) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo a b)] (gl : ℝ → V →L[ℝ] ℝ) :=
        ae_restrict_of_ae_restrict_of_subset hmid hgeL
    exact hloc.trans hg
  · have hloc : (ue : ℝ → V) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo (2*a-b) a)] (ul : ℝ → V) :=
        ae_restrict_of_ae_restrict_of_subset hleft hueL
    exact hloc.trans huL
  · have hloc : (ge : ℝ → V →L[ℝ] ℝ) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo (2*a-b) a)]
        (gl : ℝ → V →L[ℝ] ℝ) :=
        ae_restrict_of_ae_restrict_of_subset hleft hgeL
    exact hloc.trans hgL

/-- The two-sided reflected extension has finite global L² norms. Its norm on
each of the three pieces equals the norm of the original path (respectively
derivative) on the original interval. -/
theorem energyTime_extension_bounds
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g) :
    ∃ (ue : Lp V 2 ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))))
      (ge : Lp (V →L[ℝ] ℝ) 2
        ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a)))),
      HasEnergyTimeDerivative T (Ioo (2*a-b) (2*b-a)) ue ge ∧
      (ue : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (u : ℝ → V) ∧
      (ge : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (g : ℝ → V →L[ℝ] ℝ) ∧
      eLpNorm (ue : ℝ → V) 2
        ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))) < ⊤ ∧
      eLpNorm (ge : ℝ → V →L[ℝ] ℝ) 2
        ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))) < ⊤ ∧
      (∀ c d : ℝ,
        (c = 2*a-b ∧ d = a) ∨ (c = a ∧ d = b) ∨ (c = b ∧ d = 2*b-a) →
        eLpNorm (ue : ℝ → V) 2 ((volume : Measure ℝ).restrict (Ioo c d)) =
          eLpNorm (u : ℝ → V) 2 ((volume : Measure ℝ).restrict (Ioo a b)) ∧
        eLpNorm (ge : ℝ → V →L[ℝ] ℝ) 2
            ((volume : Measure ℝ).restrict (Ioo c d)) =
          eLpNorm (g : ℝ → V →L[ℝ] ℝ) 2
            ((volume : Measure ℝ).restrict (Ioo a b))) := by
  obtain ⟨ue, ge, hWe, hu, hg, huL, hgL, huR, hgR⟩ :=
    energyTime_reflect_extension T a b hab u g hw
  refine ⟨ue, ge, hWe, hu, hg, (Lp.memLp ue).eLpNorm_lt_top,
    (Lp.memLp ge).eLpNorm_lt_top, ?_⟩
  intro c d hcd
  rcases hcd with ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩
  · rw [hc, hd]
    have ha : 2*a-a = a := by ring
    have hNu := (energyTime_reflect_memLp a b (2*a) (u : ℝ → V) (Lp.memLp u)).2
    have hNg := (energyTime_reflect_memLp a b (2*a)
      (g : ℝ → V →L[ℝ] ℝ) (Lp.memLp g)).2
    rw [ha] at hNu hNg
    exact ⟨(eLpNorm_congr_ae huL).trans hNu,
      (eLpNorm_congr_ae hgL).trans ((eLpNorm_neg _ _ _).trans hNg)⟩
  · rw [hc, hd]
    exact ⟨eLpNorm_congr_ae hu, eLpNorm_congr_ae hg⟩
  · rw [hc, hd]
    have hb : 2*b-b = b := by ring
    have hNu := (energyTime_reflect_memLp a b (2*b) (u : ℝ → V) (Lp.memLp u)).2
    have hNg := (energyTime_reflect_memLp a b (2*b)
      (g : ℝ → V →L[ℝ] ℝ) (Lp.memLp g)).2
    rw [hb] at hNu hNg
    exact ⟨(eLpNorm_congr_ae huR).trans hNu,
      (eLpNorm_congr_ae hgR).trans ((eLpNorm_neg _ _ _).trans hNg)⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
