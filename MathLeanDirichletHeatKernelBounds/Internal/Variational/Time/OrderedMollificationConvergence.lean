/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedMollification
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedSpacetimeConvergence

import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ScalarMollificationProductL2
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.InteractionEnergyL2
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.InteractionPublicPairing
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Physical time regularizations produce strongly convergent positive-part
paths in `L²(time; Hˢ₀)`, with no global `L²` or `Hˢ` assumption on the
untruncated original function. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Filter Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

private def orderedTimeZeroExtend {X : Type*} [MeasurableSpace X]
    (I : Set ℝ) (v : ℝ × X → ℝ) : ℝ × X → ℝ :=
  (I ×ˢ (Set.univ : Set X)).indicator v

private theorem orderedTime_product_restrict {X : Type*} [MeasurableSpace X]
    (I : Set ℝ) (ν : Measure X) [SFinite ν] :
    (volume.prod ν).restrict (I ×ˢ (Set.univ : Set X)) =
      (volume.restrict I).prod ν := by
  rw [← Measure.prod_restrict]
  simp

private theorem orderedTimeZeroExtend_aestronglyMeasurable
    {X : Type*} [MeasurableSpace X] (I : Set ℝ) (hI : MeasurableSet I)
    (ν : Measure X) [SFinite ν] {v : ℝ × X → ℝ}
    (hv : AEStronglyMeasurable v ((volume.restrict I).prod ν)) :
    AEStronglyMeasurable (orderedTimeZeroExtend I v) (volume.prod ν) := by
  change AEStronglyMeasurable
    ((I ×ˢ (Set.univ : Set X)).indicator v) (volume.prod ν)
  rw [aestronglyMeasurable_indicator_iff (hI.prod MeasurableSet.univ)]
  rw [orderedTime_product_restrict]
  exact hv

private theorem orderedTimeZeroExtend_memLp
    {X : Type*} [MeasurableSpace X] (I : Set ℝ) (hI : MeasurableSet I)
    (ν : Measure X) [SFinite ν] {v : ℝ × X → ℝ}
    (hv : MemLp v 2 ((volume.restrict I).prod ν)) :
    MemLp (orderedTimeZeroExtend I v) 2 (volume.prod ν) := by
  change MemLp ((I ×ˢ (Set.univ : Set X)).indicator v) 2 (volume.prod ν)
  rw [memLp_indicator_iff_restrict (hI.prod MeasurableSet.univ).nullMeasurableSet]
  rw [orderedTime_product_restrict]
  exact hv

private theorem orderedTime_ae_prod_of_section_ae
    {X : Type*} [MeasurableSpace X] {μ : Measure ℝ} {ν : Measure X} [SFinite ν]
    {f g : ℝ × X → ℝ}
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν))
    (hsec : ∀ t, ∀ᵐ x ∂ν, f (t, x) = g (t, x)) :
    f =ᵐ[μ.prod ν] g := by
  have hfsec : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, f (t, x) = hf.mk f (t, x) :=
    Measure.ae_ae_of_ae_prod hf.ae_eq_mk
  have hgsec : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, g (t, x) = hg.mk g (t, x) :=
    Measure.ae_ae_of_ae_prod hg.ae_eq_mk
  have hrep : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν,
      hf.mk f (t, x) = hg.mk g (t, x) := by
    filter_upwards [hfsec, hgsec] with t hft hgt
    filter_upwards [hft, hsec t, hgt] with x hfx hfg hgx
    exact hfx.symm.trans (hfg.trans hgx)
  have hmeas : MeasurableSet {z : ℝ × X | hf.mk f z = hg.mk g z} :=
    measurableSet_eq_fun hf.measurable_mk hg.measurable_mk
  have hprod : hf.mk f =ᵐ[μ.prod ν] hg.mk g :=
    (Measure.ae_prod_iff_ae_ae hmeas).2 hrep
  exact hf.ae_eq_mk.trans (hprod.trans hg.ae_eq_mk.symm)

private theorem orderedTime_interaction_spacetime_projections {d : ℕ}
    (I : Set ℝ) :
    QuasiMeasurePreserving
      (fun z : ℝ × (Space d × Space d) => (z.1, z.2.1))
      (volume.restrict (I ×ˢ (Set.univ : Set (Space d × Space d))))
      (volume.restrict (I ×ˢ (Set.univ : Set (Space d)))) ∧
    QuasiMeasurePreserving
      (fun z : ℝ × (Space d × Space d) => (z.1, z.2.2))
      (volume.restrict (I ×ˢ (Set.univ : Set (Space d × Space d))))
      (volume.restrict (I ×ˢ (Set.univ : Set (Space d)))) := by
  have htriple :
      (volume : Measure (ℝ × (Space d × Space d))).restrict
          (I ×ˢ (Set.univ : Set (Space d × Space d))) =
        (volume.restrict I).prod (volume : Measure (Space d × Space d)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [htriple, spacetime_restrict_eq_prod, Measure.restrict_univ,
    space_pair_volume_eq_prod]
  exact ⟨QuasiMeasurePreserving.prodMap (MeasureTheory.QuasiMeasurePreserving.id _)
      quasiMeasurePreserving_fst,
    QuasiMeasurePreserving.prodMap (MeasureTheory.QuasiMeasurePreserving.id _)
      quasiMeasurePreserving_snd⟩

private theorem orderedTime_spacetime_nonpos_of_sections {d : ℕ}
    (I : Set ℝ) (D : Set (Space d)) (v : SpaceTime d → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ (Set.univ : Set (Space d)))))
    (horder : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
      ∀ t, v (t, x) ≤ 0) :
    v ≤ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0 := by
  let μ : Measure ℝ := volume.restrict I
  let νDc : Measure (Space d) := volume.restrict Dᶜ
  let v₀ : SpaceTime d → ℝ := hv.mk v
  have hμuniv :
      (volume : Measure (SpaceTime d)).restrict
          (I ×ˢ (Set.univ : Set (Space d))) = μ.prod volume := by
    dsimp [μ]
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
  have hvEq : v =ᵐ[μ.prod volume] v₀ := by
    rw [← hμuniv]
    exact hv.ae_eq_mk
  have hvSections : ∀ᵐ t ∂μ, ∀ᵐ x ∂volume, v (t, x) = v₀ (t, x) :=
    Measure.ae_ae_of_ae_prod hvEq
  have hvSectionsD : ∀ᵐ t ∂μ, ∀ᵐ x ∂νDc, v (t, x) = v₀ (t, x) := by
    filter_upwards [hvSections] with t ht
    exact ae_restrict_of_ae ht
  have horder' : ∀ t, ∀ᵐ x ∂νDc, v (t, x) ≤ 0 := by
    intro t
    filter_upwards [horder] with x hx
    exact hx t
  have hv₀order : ∀ᵐ t ∂μ, ∀ᵐ x ∂νDc, v₀ (t, x) ≤ 0 := by
    filter_upwards [hvSectionsD] with t ht
    filter_upwards [ht, horder' t] with x hx ho
    rw [← hx]
    exact ho
  have hmeas : MeasurableSet {z : ℝ × Space d | v₀ z ≤ 0} :=
    measurableSet_le hv.measurable_mk measurable_const
  have hv₀orderProd : v₀ ≤ᵐ[μ.prod νDc] 0 :=
    (Measure.ae_prod_iff_ae_ae hmeas).2 hv₀order
  have hμDc :
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ) = μ.prod νDc := by
    dsimp [μ, νDc]
    exact spacetime_restrict_eq_prod I Dᶜ
  have hμDcLe : μ.prod νDc ≤ μ.prod volume := by
    calc
      μ.prod νDc = (volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ) := hμDc.symm
      _ ≤ (volume : Measure (SpaceTime d)).restrict
          (I ×ˢ (Set.univ : Set (Space d))) :=
        Measure.restrict_mono (prod_mono_right (subset_univ Dᶜ)) le_rfl
      _ = μ.prod volume := hμuniv
  have hvEqD : v =ᵐ[μ.prod νDc] v₀ := hvEq.filter_mono (ae_mono hμDcLe)
  rw [hμDc]
  filter_upwards [hvEqD, hv₀orderProd] with z hz ho
  rw [hz]
  exact ho

private theorem orderedTime_product_norm_tendsto_zero
    {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {I : Set ℝ}
    {f g : ℕ → ℝ × X → ℝ}
    (heq : ∀ n, f n =ᵐ[(volume.restrict I).prod ν] g n)
    (hconv : Tendsto (fun n => eLpNorm (g n) 2 (volume.prod ν)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 ((volume.restrict I).prod ν)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hconv (fun _ => bot_le)
  intro n
  exact (eLpNorm_congr_ae (heq n)).trans_le
    (eLpNorm_mono_measure _ (Measure.prod_mono Measure.restrict_le_self le_rfl))

private theorem orderedTime_gagliardoDifference_sub {d : ℕ} (s : ℝ)
    (v w : Space d → ℝ) :
    gagliardoDifference s (v - w) =
      gagliardoDifference s v - gagliardoDifference s w := by
  funext z
  simp only [gagliardoDifference, Pi.sub_apply]
  ring

/-- The actual ordered scalar regularizations have strongly convergent
positive parts in `L²(time; Hˢ₀)`. The proof constructs both product-L²
convergences from the literal zero-extended scalar convolutions, obtains the
averaged energy from its actual interaction field, and then applies the
physical spacetime path producer. -/
theorem orderedTimeMollify_positivePart_spacetime {d : ℕ}
    (s : ℝ) (I : Set ℝ) (hI : MeasurableSet I)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ (Set.univ : Set (Space d)))))
    (hL2 : MemLp u 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)))
    (hEnergy : (∫⁻ t in I,
      fractionalEnergy s D univ (fun x => u (t, x))) < ∞)
    (hTail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞)
    (hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∃ P : ℕ → Lp (HsZero d s D) 2 (volume.restrict I),
      ∃ P₀ : Lp (HsZero d s D) 2 (volume.restrict I),
        (∀ n, ∀ᵐ t ∂(volume.restrict I),
          (Hs.toL2 s ((P n t : HsZero d s D) : Hs d s) : Space d → ℝ) =ᵐ[volume]
            (fun x => positivePart
              (orderedTimeMollify I (timeMollifyRadius n)
                (timeMollifyRadius_pos n) u t x))) ∧
        (∀ᵐ t ∂(volume.restrict I),
          (Hs.toL2 s ((P₀ t : HsZero d s D) : Hs d s) : Space d → ℝ) =ᵐ[volume]
            (fun x => positivePart (u (t, x)))) ∧
        Tendsto P atTop (𝓝 P₀) := by
  classical
  let μ : Measure ℝ := volume.restrict I
  let νD : Measure (Space d) := volume.restrict D
  let νE : Measure (Space d × Space d) :=
    volume.restrict (energyInteraction D univ)
  have : MeasurableSpace.CountablyGenerated (Space d × Space d) := inferInstance
  have : SFinite νD := inferInstance
  have : SFinite νE := inferInstance
  have hμD :
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ D) = μ.prod νD :=
    spacetime_restrict_eq_prod I D
  have hμE :
      (volume : Measure (ℝ × (Space d × Space d))).restrict
          (I ×ˢ energyInteraction D univ) = μ.prod νE := by
    dsimp [μ, νE]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hμuniv :
      (volume : Measure (SpaceTime d)).restrict
          (I ×ˢ (Set.univ : Set (Space d))) = μ.prod volume := by
    dsimp [μ]
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
  have hDle : μ.prod νD ≤ volume.prod νD := Measure.prod_mono Measure.restrict_le_self le_rfl
  have hEle : μ.prod νE ≤ volume.prod νE := Measure.prod_mono Measure.restrict_le_self le_rfl
  have huProd : AEStronglyMeasurable u (μ.prod volume) := hμuniv ▸ hu
  let uExt : SpaceTime d → ℝ := orderedTimeZeroExtend I u
  have huExtStrong : AEStronglyMeasurable uExt (volume.prod volume) :=
    orderedTimeZeroExtend_aestronglyMeasurable I hI volume huProd
  have huProdL2 : MemLp u 2 (μ.prod νD) := hμD ▸ hL2
  have huExtL2 : MemLp uExt 2 (volume.prod νD) :=
    orderedTimeZeroExtend_memLp I hI νD huProdL2
  have huProductTendsto := scalarTimeMollifyProduct_tendsto νD uExt huExtL2
  let ureg : ℕ → SpaceTime d → ℝ := fun n z =>
    orderedTimeMollify I (timeMollifyRadius n) (timeMollifyRadius_pos n)
      u z.1 z.2
  have hureg (n : ℕ) : ureg n = scalarTimeMollifyProduct n uExt := by
    funext z
    change timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (I.indicator (fun τ => u (τ, z.2))) z.1 =
      timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (fun τ => uExt (τ, z.2)) z.1
    congr 1
    funext τ
    simp [uExt, orderedTimeZeroExtend, Set.indicator]
  have huAvgStrong (n : ℕ) :
      AEStronglyMeasurable (scalarTimeMollifyProduct n uExt) (volume.prod volume) :=
    scalarTimeMollifyProduct_aestronglyMeasurable volume n uExt huExtStrong
  have huRegStrong (n : ℕ) :
      AEStronglyMeasurable (ureg n)
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ (Set.univ : Set (Space d)))) := by
    rw [hμuniv]
    have hle : μ.prod (volume : Measure (Space d)) ≤ volume.prod volume :=
      Measure.prod_mono Measure.restrict_le_self le_rfl
    have havg := (huAvgStrong n).mono_measure hle
    have heq : ureg n =ᵐ[μ.prod volume] scalarTimeMollifyProduct n uExt :=
      Filter.Eventually.of_forall (fun z => congrFun (hureg n) z)
    exact havg.congr heq.symm
  have huRegL2 (n : ℕ) :
      MemLp (ureg n) 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
    rw [hμD]
    have havg := (scalarTimeMollifyProduct_memLp νD n uExt huExtL2).mono_measure hDle
    have heq : ureg n =ᵐ[μ.prod νD] scalarTimeMollifyProduct n uExt :=
      Filter.Eventually.of_forall (fun z => congrFun (hureg n) z)
    exact (memLp_congr_ae heq).2 havg
  have htimeID {X : Type} [MeasurableSpace X] (ν : Measure X) [SFinite ν] :
      ∀ᵐ z ∂μ.prod ν, z.1 ∈ I := by
    rw [← orderedTime_product_restrict I ν]
    filter_upwards [ae_restrict_mem (hI.prod MeasurableSet.univ)] with z hz
    exact hz.1
  have huL2conv : Tendsto
      (fun n => eLpNorm (ureg n - u) 2
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)))
      atTop (𝓝 0) := by
    rw [hμD]
    apply orderedTime_product_norm_tendsto_zero _ huProductTendsto
    intro n
    filter_upwards [htimeID νD] with z hz
    simp [hureg, uExt, orderedTimeZeroExtend, Set.indicator, hz]
  let G : ℝ × (Space d × Space d) → ℝ := fun z =>
    gagliardoDifference s (fun x => u (z.1, x)) z.2
  let GExt : ℝ × (Space d × Space d) → ℝ := orderedTimeZeroExtend I G
  have hGmem : MemLp G 2 (μ.prod νE) := by
    rw [← hμE]
    exact memLp_spacetime_interaction_gagliardo s I D u hu hEnergy
  have hGExtMem : MemLp GExt 2 (volume.prod νE) :=
    orderedTimeZeroExtend_memLp I hI νE hGmem
  have hGProductTendsto := scalarTimeMollifyProduct_tendsto νE GExt hGExtMem
  let GAvg : ℕ → ℝ × (Space d × Space d) → ℝ :=
    fun n => scalarTimeMollifyProduct n GExt
  have hGAvgMem (n : ℕ) : MemLp (GAvg n) 2 (μ.prod νE) := by
    exact (scalarTimeMollifyProduct_memLp νE n GExt hGExtMem).mono_measure hEle
  let GReg : ℕ → ℝ × (Space d × Space d) → ℝ := fun n z =>
    gagliardoDifference s (fun x => ureg n (z.1, x)) z.2
  have hGRegStrong (n : ℕ) : AEStronglyMeasurable (GReg n) (μ.prod νE) := by
    have hp := orderedTime_interaction_spacetime_projections (d := d) I
    have hall : AEStronglyMeasurable (GReg n)
        ((volume : Measure (ℝ × (Space d × Space d))).restrict
          (I ×ˢ (Set.univ : Set (Space d × Space d)))) := by
      dsimp [GReg]
      exact
        ((((huRegStrong n).comp_quasiMeasurePreserving hp.1).sub
          ((huRegStrong n).comp_quasiMeasurePreserving hp.2)).div₀
          ((by fun_prop : Measurable (fun z : ℝ × (Space d × Space d) =>
            ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) / 2 + s))).aestronglyMeasurable))
    have hrestr := hall.mono_measure (Measure.restrict_mono
      (prod_mono_right (subset_univ (energyInteraction D univ))) le_rfl)
    rw [← hμE]
    exact hrestr
  have hGRegEq (n : ℕ) : GReg n =ᵐ[μ.prod νE] GAvg n := by
    apply orderedTime_ae_prod_of_section_ae (hGRegStrong n) (hGAvgMem n).aestronglyMeasurable
    intro t
    have hcomm := orderedTimeMollify_gagliardoDifference s I hI
      (timeMollifyRadius n) (timeMollifyRadius_pos n) u hu hTail t
    have hcommE : ∀ᵐ z ∂νE,
        gagliardoDifference s
            (fun x => orderedTimeMollify I (timeMollifyRadius n)
              (timeMollifyRadius_pos n) u t x) z =
          timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
            (I.indicator (fun τ => G (τ, z))) t := by
      exact ae_restrict_of_ae hcomm
    filter_upwards [hcommE] with z hz
    change gagliardoDifference s
        (fun x => orderedTimeMollify I (timeMollifyRadius n)
          (timeMollifyRadius_pos n) u t x) z =
      timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (fun τ => GExt (τ, z)) t
    rw [hz]
    congr 1
    funext τ
    simp [GExt, orderedTimeZeroExtend, Set.indicator]
  have hGExtEq : G =ᵐ[μ.prod νE] GExt := by
    filter_upwards [htimeID νE] with z hz
    simp [GExt, orderedTimeZeroExtend, hz]
  have hEnergyReg (n : ℕ) :
      (∫⁻ t in I, fractionalEnergy s D univ (fun x => ureg n (t, x))) < ∞ := by
    have hGRegMem : MemLp (GReg n) 2 (μ.prod νE) :=
      (memLp_congr_ae (hGRegEq n)).2 (hGAvgMem n)
    have hGRegMem' : MemLp (GReg n) 2
        ((volume : Measure (ℝ × (Space d × Space d))).restrict
          (I ×ˢ energyInteraction D univ)) := by
      rw [hμE]
      exact hGRegMem
    exact integrated_fractionalEnergy_lt_top_of_memLp_gagliardo
      s I D (ureg n) hGRegMem'
  have hInteractionConv : Tendsto
      (fun n => eLpNorm
        (fun z : ℝ × (Space d × Space d) =>
          gagliardoDifference s
            (fun x => ureg n (z.1, x) - u (z.1, x)) z.2)
        2 ((volume : Measure (ℝ × (Space d × Space d))).restrict
          (I ×ˢ energyInteraction D univ)))
      atTop (𝓝 0) := by
    have hfield (n : ℕ) :
        (fun z : ℝ × (Space d × Space d) =>
          gagliardoDifference s
            (fun x => ureg n (z.1, x) - u (z.1, x)) z.2) =ᵐ[μ.prod νE]
          GAvg n - GExt := by
      filter_upwards [hGRegEq n, hGExtEq] with z hreg horig
      calc
        _ = GReg n z - G z := by
          exact congrFun (orderedTime_gagliardoDifference_sub s
            (fun x => ureg n (z.1, x)) (fun x => u (z.1, x))) z.2
        _ = GAvg n z - GExt z := by rw [hreg, horig]
    rw [hμE]
    exact orderedTime_product_norm_tendsto_zero hfield hGProductTendsto
  have hExteriorReg (n : ℕ) :
      ureg n ≤ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0 := by
    have hsections := orderedTimeMollify_nonpos_outside s I hI D
      (timeMollifyRadius n) (timeMollifyRadius_pos n) u hu hTail hExterior
    exact orderedTime_spacetime_nonpos_of_sections I D (ureg n)
      (huRegStrong n) hsections
  exact orderedExterior_positivePart_spacetime s I D hD ureg u
    huRegStrong hu (by intro n; exact huRegL2 n) hL2
    hEnergyReg hEnergy hExteriorReg hExterior huL2conv hInteractionConv

end MathLeanDirichletHeatKernelBounds.Internal.Variational
