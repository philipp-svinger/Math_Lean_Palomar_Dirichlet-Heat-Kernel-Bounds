/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergySpaceComplete
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Translation on the Gagliardo graph space. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Filter
open scoped DomAddAct
open scoped ENNReal

variable {d : ℕ}

/-- Express the global Gagliardo energy in displacement coordinates `(x,z)`,
    with the second spatial point equal to `x + z`. -/
theorem fractionalEnergy_shear (s : ℝ) (v : Space d → ℝ)
    (hv : MemHs s v) :
    (∫⁻ p : Space d × Space d,
      fractionalEnergyIntegrand s v (p.1, p.1 + p.2)
        ∂(volume : Measure (Space d × Space d))) =
      fractionalEnergy s Set.univ Set.univ v := by
  have hmeasure : MeasurePreserving
      (fun p : Space d × Space d => (p.1, p.1 + p.2))
      (volume : Measure (Space d × Space d))
      (volume : Measure (Space d × Space d)) := by
    rw [space_pair_volume_eq_prod]
    exact measurePreserving_prod_add
      (μ := (volume : Measure (Space d))) (ν := (volume : Measure (Space d)))
  have hm : AEMeasurable (fractionalEnergyIntegrand s v)
      (volume : Measure (Space d × Space d)) :=
    aemeasurable_fractionalEnergyIntegrand s hv.1.aestronglyMeasurable.aemeasurable
  change (∫⁻ p, (fractionalEnergyIntegrand s v ∘
    (fun p : Space d × Space d => (p.1, p.1 + p.2))) p) = _
  rw [MeasureTheory.lintegral_comp' (by simpa only [hmeasure.map_eq] using hm)
    hmeasure.measurable.aemeasurable, hmeasure.map_eq]
  simp [fractionalEnergy, fractionalEnergyIntegrand]

/-- Tonelli's identity for the translation difference at every displacement. -/
theorem fractionalEnergy_shear_fubini (s : ℝ) (v : Space d → ℝ)
    (hv : MemHs s v) :
    (∫⁻ x : Space d, ∫⁻ z : Space d,
      fractionalEnergyIntegrand s v (x, x + z)) =
      fractionalEnergy s Set.univ Set.univ v := by
  have hmeasure : MeasurePreserving
      (fun p : Space d × Space d => (p.1, p.1 + p.2))
      (volume : Measure (Space d × Space d))
      (volume : Measure (Space d × Space d)) := by
    rw [space_pair_volume_eq_prod]
    exact measurePreserving_prod_add
      (μ := (volume : Measure (Space d))) (ν := (volume : Measure (Space d)))
  have hm : AEMeasurable (fractionalEnergyIntegrand s v)
      (volume : Measure (Space d × Space d)) :=
    aemeasurable_fractionalEnergyIntegrand s hv.1.aestronglyMeasurable.aemeasurable
  have hshear : AEMeasurable
      (fun p : Space d × Space d => fractionalEnergyIntegrand s v (p.1, p.1 + p.2))
      (volume : Measure (Space d × Space d)) := by
    exact hm.comp_quasiMeasurePreserving hmeasure.quasiMeasurePreserving
  rw [space_pair_volume_eq_prod] at hshear
  rw [← lintegral_prod _ hshear, ← space_pair_volume_eq_prod]
  exact fractionalEnergy_shear s v hv

/-- The displacement-first form of the shear identity used for averaging shifts. -/
theorem fractionalEnergy_shear_fubini_swap (s : ℝ) (v : Space d → ℝ)
    (hv : MemHs s v) :
    (∫⁻ z : Space d, ∫⁻ x : Space d,
      fractionalEnergyIntegrand s v (x, x + z)) =
      fractionalEnergy s Set.univ Set.univ v := by
  have hmeasure : MeasurePreserving
      (fun p : Space d × Space d => (p.1, p.1 + p.2))
      (volume : Measure (Space d × Space d))
      (volume : Measure (Space d × Space d)) := by
    rw [space_pair_volume_eq_prod]
    exact measurePreserving_prod_add
      (μ := (volume : Measure (Space d))) (ν := (volume : Measure (Space d)))
  have hm : AEMeasurable (fractionalEnergyIntegrand s v)
      (volume : Measure (Space d × Space d)) :=
    aemeasurable_fractionalEnergyIntegrand s hv.1.aestronglyMeasurable.aemeasurable
  have hshear : AEMeasurable
      (fun p : Space d × Space d => fractionalEnergyIntegrand s v (p.1, p.1 + p.2))
      (volume : Measure (Space d × Space d)) := by
    exact hm.comp_quasiMeasurePreserving hmeasure.quasiMeasurePreserving
  rw [space_pair_volume_eq_prod] at hshear
  rw [← lintegral_prod_symm _ hshear, ← space_pair_volume_eq_prod]
  exact fractionalEnergy_shear s v hv

/-- The energy is the weighted integral of squared L² translation differences. -/
theorem fractionalEnergy_displacement (s : ℝ) (v : Space d → ℝ)
    (hv : MemHs s v) :
    (∫⁻ z : Space d, ∫⁻ x : Space d,
      ENNReal.ofReal (((v (x + z) - v x) ^ 2) /
        ‖z‖ ^ ((d : ℝ) + 2 * s))) =
      fractionalEnergy s Set.univ Set.univ v := by
  convert fractionalEnergy_shear_fubini_swap s v hv using 1
  congr 1
  funext z
  congr 1
  funext x
  unfold fractionalEnergyIntegrand
  have hsub : x - (x + z) = -z := by abel
  rw [hsub, norm_neg]
  congr 1
  ring

/-- Restricting the displacement average to a ball costs no more than the full energy. -/
theorem fractionalEnergy_displacement_ball_le (s : ℝ) (v : Space d → ℝ)
    (hv : MemHs s v) (R : ℝ) :
    (∫⁻ z in Metric.ball (0 : Space d) R, ∫⁻ x : Space d,
      ENNReal.ofReal (((v (x + z) - v x) ^ 2) /
        ‖z‖ ^ ((d : ℝ) + 2 * s))) ≤
      fractionalEnergy s Set.univ Set.univ v := by
  rw [← fractionalEnergy_displacement s v hv]
  simpa only [Measure.restrict_univ] using
    (lintegral_mono_set (Set.subset_univ (Metric.ball (0 : Space d) R)) :
      (∫⁻ z in Metric.ball (0 : Space d) R, ∫⁻ x : Space d,
        ENNReal.ofReal (((v (x + z) - v x) ^ 2) /
          ‖z‖ ^ ((d : ℝ) + 2 * s))) ≤
      (∫⁻ z in Set.univ, ∫⁻ x : Space d,
        ENNReal.ofReal (((v (x + z) - v x) ^ 2) /
          ‖z‖ ^ ((d : ℝ) + 2 * s))))

instance instSpacePairVAddInvariantMeasure : VAddInvariantMeasure (Space d × Space d)
    (Space d × Space d) (volume : Measure (Space d × Space d)) := by
  rw [space_pair_volume_eq_prod]
  constructor
  intro c s hs
  have hmp : MeasurePreserving (fun z : Space d × Space d => c +ᵥ z)
      ((volume : Measure (Space d)).prod volume)
      ((volume : Measure (Space d)).prod volume) := by
    convert (measurePreserving_vadd c.1 (volume : Measure (Space d))).prod
      (measurePreserving_vadd c.2 (volume : Measure (Space d))) using 1
    ext z <;> rfl
  exact hmp.measure_preimage hs.nullMeasurableSet

/-- Translate both components of a Gagliardo graph by the same spatial vector. -/
def Hs.translate (s : ℝ) (h : Space d) (u : Hs d s) : Hs d s := by
  let f := DomAddAct.mk h +ᵥ Hs.toL2 s u
  let g : Lp ℝ 2 (volume : Measure (Space d × Space d)) :=
    (DomAddAct.mk (h, h) : (Space d × Space d)ᵈᵃᵃ) +ᵥ u.val.snd
  refine ⟨WithLp.toLp 2 (f, g), ?_⟩
  change HsGraphRel s (f : Space d → ℝ) g
  have hgraph := Hs.graph s u
  have hshift := ((measurePreserving_vadd (h, h)
    (volume : Measure (Space d × Space d))).quasiMeasurePreserving.tendsto_ae.eventually hgraph)
  filter_upwards [DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (h, h)) u.val.snd,
    hshift, ae_pair_of_ae
      (DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk h) (Hs.toL2 s u))
      (DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk h) (Hs.toL2 s u))] with z hg hG hf
  change g z = gagliardoDifference s (f : Space d → ℝ) z
  have hg' : g z = (u.val.snd : Space d × Space d → ℝ) ((h, h) +ᵥ z) := by
    simpa only [g, Equiv.symm_apply_apply] using hg
  rw [hg', hG]
  simp only [gagliardoDifference, Prod.fst_vadd, Prod.snd_vadd] at *
  have hf1 : f z.1 = (Hs.toL2 s u : Space d → ℝ) (h +ᵥ z.1) := by
    simpa only [Equiv.symm_apply_apply] using hf.1
  have hf2 : f z.2 = (Hs.toL2 s u : Space d → ℝ) (h +ᵥ z.2) := by
    simpa only [Equiv.symm_apply_apply] using hf.2
  rw [hf1, hf2]
  simp only [vadd_eq_add, add_sub_add_left_eq_sub]

/-- Translation is an isometry on the graph norm. -/
theorem Hs.norm_translate (s : ℝ) (h : Space d) (u : Hs d s) :
    ‖Hs.translate s h u‖ = ‖u‖ := by
  have h1 : Hs.toL2 s (Hs.translate s h u) =
      DomAddAct.mk h +ᵥ Hs.toL2 s u := by
    unfold Hs.translate Hs.toL2
    rfl
  have h2 : (Hs.translate s h u).val.snd =
      (DomAddAct.mk (h, h) : (Space d × Space d)ᵈᵃᵃ) +ᵥ u.val.snd := by
    unfold Hs.translate
    rfl
  have hsq := Hs.norm_sq s (Hs.translate s h u)
  rw [h1, h2, DomAddAct.norm_vadd_Lp, DomAddAct.norm_vadd_Lp] at hsq
  have heq : ‖Hs.translate s h u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [hsq, Hs.norm_sq]
  nlinarith [norm_nonneg (Hs.translate s h u), norm_nonneg u]

/-- Translation commutes with differences in the graph space. -/
theorem Hs.translate_sub (s : ℝ) (h : Space d) (u v : Hs d s) :
    Hs.translate s h (u - v) = Hs.translate s h u - Hs.translate s h v := by
  apply Hs.toL2_injective s
  change DomAddAct.mk h +ᵥ (Hs.toL2 s u - Hs.toL2 s v) =
    (DomAddAct.mk h +ᵥ Hs.toL2 s u) -
      (DomAddAct.mk h +ᵥ Hs.toL2 s v)
  exact DomAddAct.vadd_Lp_sub _ _ _

/-- Every fixed spatial translation preserves Hˢ distance. -/
theorem Hs.dist_translate (s : ℝ) (h : Space d) (u v : Hs d s) :
    dist (Hs.translate s h u) (Hs.translate s h v) = dist u v := by
  rw [dist_eq_norm, ← Hs.translate_sub, Hs.norm_translate, dist_eq_norm]

/-- The real Gagliardo energy is invariant under simultaneous translation. -/
theorem Hs.energy_translate (s : ℝ) (h : Space d) (u : Hs d s) :
    (fractionalEnergy s Set.univ Set.univ
      (Hs.toL2 s (Hs.translate s h u) : Space d → ℝ)).toReal =
    (fractionalEnergy s Set.univ Set.univ (Hs.toL2 s u : Space d → ℝ)).toReal := by
  rw [Hs.energy_eq_snd_norm_sq, Hs.energy_eq_snd_norm_sq]
  change ‖(DomAddAct.mk (h, h) : (Space d × Space d)ᵈᵃᵃ) +ᵥ u.val.snd‖ ^ 2 = _
  rw [DomAddAct.norm_vadd_Lp]

/-- The zero shift fixes every graph element. -/
theorem Hs.translate_zero (s : ℝ) (u : Hs d s) :
    Hs.translate s 0 u = u := by
  apply Hs.toL2_injective s
  change DomAddAct.mk (0 : Space d) +ᵥ Hs.toL2 s u = Hs.toL2 s u
  simp

/-- Spatial translation depends continuously on its parameter in the full Hˢ norm. -/
theorem Hs.continuous_translate (s : ℝ) (u : Hs d s) :
    Continuous (fun h : Space d => Hs.translate s h u) := by
  apply continuous_iff_continuousAt.mpr
  intro h₀
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hfirst : Continuous (fun h : Space d => DomAddAct.mk h +ᵥ Hs.toL2 s u) :=
    DomAddAct.continuous_mk.vadd continuous_const
  have hpair : Continuous (fun h : Space d => (h, h)) :=
    continuous_id.prodMk continuous_id
  have hsecond : Continuous (fun h : Space d =>
      (DomAddAct.mk (h, h) : (Space d × Space d)ᵈᵃᵃ) +ᵥ u.val.snd) := by
    let : ContinuousVAdd (Space d × Space d)ᵈᵃᵃ
      (Lp ℝ 2 (volume : Measure (Space d × Space d))) :=
        MeasureTheory.Lp.instContinuousVAddDomAddAct
    exact (DomAddAct.continuous_mk.comp hpair).vadd continuous_const
  have hambient : Continuous (fun h : Space d =>
      WithLp.toLp 2 (DomAddAct.mk h +ᵥ Hs.toL2 s u,
        (DomAddAct.mk (h, h) : (Space d × Space d)ᵈᵃᵃ) +ᵥ u.val.snd)) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp (hfirst.prodMk hsecond)
  apply (tendsto_subtype_rng).2
  convert hambient.tendsto h₀ using 1
  · ext h
    rfl
  · rfl


/-- Translations converge in the full Gagliardo graph norm at zero shift. -/
theorem Hs.tendsto_translate_zero (s : ℝ) (u : Hs d s) :
    Tendsto (fun h : Space d => Hs.translate s h u) (nhds 0) (nhds u) := by
  simpa only [Hs.translate_zero] using (Hs.continuous_translate s u).tendsto (0 : Space d)

/-- The first graph component represents the translated concrete function. -/
theorem Hs.translate_toL2_ae (s : ℝ) (h : Space d) (u : Hs d s) :
    (Hs.toL2 s (Hs.translate s h u) : Space d → ℝ) =ᵐ[volume]
      (fun x => (Hs.toL2 s u : Space d → ℝ) (h + x)) := by
  change (DomAddAct.mk h +ᵥ Hs.toL2 s u : Lp ℝ 2 (volume : Measure (Space d)))
    =ᵐ[volume] (fun x => (Hs.toL2 s u : Space d → ℝ) (h + x))
  simpa only [vadd_eq_add, Equiv.symm_apply_apply] using
    (DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk h) (Hs.toL2 s u))

/-- Concrete finite-energy functions remain in the Gagliardo space after translation. -/
theorem MemHs.translate (s : ℝ) (h : Space d) (v : Space d → ℝ)
    (hv : MemHs s v) : MemHs s (fun x => v (h + x)) := by
  apply (Hs.memHs_iff_exists_graph s _).2
  refine ⟨Hs.translate s h (Hs.ofMemHs s v hv), ?_⟩
  have hrep := Hs.ofMemHs_ae s v hv
  have hshift := ((measurePreserving_vadd h
    (volume : Measure (Space d))).quasiMeasurePreserving.tendsto_ae.eventually hrep)
  exact (Hs.translate_toL2_ae s h _).trans (by
    filter_upwards [hshift] with x hx
    exact hx)

/-- Translation preserves the finite concrete Gagliardo energy as a real number. -/
theorem fractionalEnergy_translate_toReal (s : ℝ) (h : Space d)
    (v : Space d → ℝ) (hv : MemHs s v) :
    (fractionalEnergy s Set.univ Set.univ (fun x => v (h + x))).toReal =
      (fractionalEnergy s Set.univ Set.univ v).toReal := by
  let u := Hs.ofMemHs s v hv
  have hrep := Hs.ofMemHs_ae s v hv
  have hshift := ((measurePreserving_vadd h
    (volume : Measure (Space d))).quasiMeasurePreserving.tendsto_ae.eventually hrep)
  have htrans : (Hs.toL2 s (Hs.translate s h u) : Space d → ℝ) =ᵐ[volume]
      (fun x => v (h + x)) :=
    (Hs.translate_toL2_ae s h u).trans (by
      filter_upwards [hshift] with x hx
      exact hx)
  rw [← fractionalEnergy_congr_ae s Set.univ Set.univ htrans,
    Hs.energy_translate, fractionalEnergy_congr_ae s Set.univ Set.univ hrep]

/-- The L² displacement modulus satisfies the triangle inequality in the shift. -/
theorem translation_L2_triangle (u : Lp ℝ 2 (volume : Measure (Space d)))
    (h z : Space d) :
    ‖(DomAddAct.mk h +ᵥ u) - u‖ ≤
      ‖(DomAddAct.mk (h - z) +ᵥ u) - u‖ +
        ‖(DomAddAct.mk z +ᵥ u) - u‖ := by
  have hdecomp : (DomAddAct.mk h +ᵥ u) - u =
      (DomAddAct.mk z +ᵥ ((DomAddAct.mk (h - z) +ᵥ u) - u)) +
        ((DomAddAct.mk z +ᵥ u) - u) := by
    rw [DomAddAct.vadd_Lp_sub]
    have hadd : (h - z) + z = h := by abel
    rw [vadd_vadd, show DomAddAct.mk z + DomAddAct.mk (h - z) =
      DomAddAct.mk h from congrArg DomAddAct.mk hadd]
    abel
  rw [hdecomp]
  exact (norm_add_le _ _).trans_eq (by rw [DomAddAct.norm_vadd_Lp])

/-- Squared shift triangle inequality, in the form used before averaging shifts. -/
theorem translation_L2_triangle_sq (u : Lp ℝ 2 (volume : Measure (Space d)))
    (h z : Space d) :
    ‖(DomAddAct.mk h +ᵥ u) - u‖ ^ 2 ≤
      2 * ‖(DomAddAct.mk (h - z) +ᵥ u) - u‖ ^ 2 +
        2 * ‖(DomAddAct.mk z +ᵥ u) - u‖ ^ 2 := by
  have ht := translation_L2_triangle u h z
  have hn₁ : 0 ≤ ‖(DomAddAct.mk h +ᵥ u) - u‖ := norm_nonneg _
  have hn₂ : 0 ≤ ‖(DomAddAct.mk (h - z) +ᵥ u) - u‖ := norm_nonneg _
  have hn₃ : 0 ≤ ‖(DomAddAct.mk z +ᵥ u) - u‖ := norm_nonneg _
  nlinarith [mul_nonneg (sub_nonneg.mpr ht)
    (add_nonneg hn₁ (add_nonneg hn₂ hn₃)),
    sq_nonneg (‖(DomAddAct.mk (h - z) +ᵥ u) - u‖ -
      ‖(DomAddAct.mk z +ᵥ u) - u‖)]

/-- The squared triangle inequality after conversion to nonnegative extended reals. -/
theorem translation_L2_triangle_sq_enreal
    (u : Lp ℝ 2 (volume : Measure (Space d))) (h z : Space d) :
    ENNReal.ofReal (‖(DomAddAct.mk h +ᵥ u) - u‖ ^ 2) ≤
      2 * ENNReal.ofReal (‖(DomAddAct.mk (h - z) +ᵥ u) - u‖ ^ 2) +
        2 * ENNReal.ofReal (‖(DomAddAct.mk z +ᵥ u) - u‖ ^ 2) := by
  have ht := ENNReal.ofReal_le_ofReal (translation_L2_triangle_sq u h z)
  convert ht using 1
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- A translated L² difference has squared norm equal to its squared integral. -/
theorem translation_L2_integral_sq (u : Lp ℝ 2 (volume : Measure (Space d)))
    (h : Space d) :
    (∫ x : Space d, (((DomAddAct.mk h +ᵥ u) - u :
      Lp ℝ 2 (volume : Measure (Space d))) x) ^ 2) =
      ‖(DomAddAct.mk h +ᵥ u) - u‖ ^ 2 := by
  let f : Lp ℝ 2 (volume : Measure (Space d)) := (DomAddAct.mk h +ᵥ u) - u
  calc
    (∫ x : Space d, (f x) ^ 2) =
        ∫ x : Space d, inner ℝ (f x) (f x) := by
          congr 1
          funext x
          simp [Real.norm_eq_abs, sq_abs]
    _ = inner ℝ f f := (MeasureTheory.L2.inner_def f f).symm
    _ = ‖f‖ ^ 2 := real_inner_self_eq_norm_sq f

/-- The concrete translation difference is represented by the L² graph difference. -/
theorem translation_L2_integral_sq_concrete (s : ℝ) (v : Space d → ℝ)
    (hv : MemHs s v) (h : Space d) :
    (∫ x : Space d, (v (h + x) - v x) ^ 2) =
      ‖Hs.toL2 s (Hs.translate s h (Hs.ofMemHs s v hv)) -
        Hs.toL2 s (Hs.ofMemHs s v hv)‖ ^ 2 := by
  let u := Hs.ofMemHs s v hv
  have hrep := Hs.ofMemHs_ae s v hv
  have hshift := ((measurePreserving_vadd h
    (volume : Measure (Space d))).quasiMeasurePreserving.tendsto_ae.eventually hrep)
  have htrans := Hs.translate_toL2_ae s h u
  have hae : (fun x : Space d =>
      ((Hs.toL2 s (Hs.translate s h u) - Hs.toL2 s u :
        Lp ℝ 2 (volume : Measure (Space d))) x) ^ 2) =ᵐ[volume]
      (fun x => (v (h + x) - v x) ^ 2) := by
    filter_upwards [Lp.coeFn_sub (Hs.toL2 s (Hs.translate s h u))
      (Hs.toL2 s u), htrans, hrep, hshift] with x hx ht hr hs
    simp only [Pi.sub_apply] at hx ⊢
    rw [hx, ht, hr]
    simpa only [vadd_eq_add] using congrArg (fun a : ℝ => (a - v x) ^ 2) hs
  rw [← integral_congr_ae hae]
  exact translation_L2_integral_sq (Hs.toL2 s u) h

/-- The same concrete L² increment identity in extended nonnegative integral form. -/
theorem translation_L2_lintegral_sq_concrete (s : ℝ) (v : Space d → ℝ)
    (hv : MemHs s v) (h : Space d) :
    (∫⁻ x : Space d, ENNReal.ofReal ((v (h + x) - v x) ^ 2)) =
      ENNReal.ofReal (‖Hs.toL2 s (Hs.translate s h (Hs.ofMemHs s v hv)) -
        Hs.toL2 s (Hs.ofMemHs s v hv)‖ ^ 2) := by
  have hmem : MemLp (fun x : Space d => v (h + x) - v x) 2 volume :=
    (hv.translate s h v).1.sub hv.1
  rw [← ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
    (Filter.Eventually.of_forall (fun x => sq_nonneg (v (h + x) - v x))),
    translation_L2_integral_sq_concrete s v hv h]

/-- At a fixed displacement, the weighted fiber integral is the L² increment mass. -/
theorem translation_L2_weighted_fiber (s : ℝ) (v : Space d → ℝ)
    (hv : MemHs s v) (z : Space d) :
    (∫⁻ x : Space d,
      ENNReal.ofReal (((v (x + z) - v x) ^ 2) /
        ‖z‖ ^ ((d : ℝ) + 2 * s))) =
      ENNReal.ofReal (‖Hs.toL2 s (Hs.translate s z (Hs.ofMemHs s v hv)) -
        Hs.toL2 s (Hs.ofMemHs s v hv)‖ ^ 2) /
          ENNReal.ofReal (‖z‖ ^ ((d : ℝ) + 2 * s)) := by
  by_cases hz : z = 0
  · subst z
    simp [Hs.translate_zero]
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hden : 0 < ‖z‖ ^ ((d : ℝ) + 2 * s) := Real.rpow_pos_of_pos hzn _
    simp_rw [ENNReal.ofReal_div_of_pos hden, div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (by simpa using hden)]
    congr 1
    simpa only [add_comm] using translation_L2_lintegral_sq_concrete s v hv z

/-- The Gagliardo energy is the weighted average of squared L² shift norms. -/
theorem fractionalEnergy_translation_L2 (s : ℝ) (v : Space d → ℝ)
    (hv : MemHs s v) :
    (∫⁻ z : Space d,
      ENNReal.ofReal (‖Hs.toL2 s (Hs.translate s z (Hs.ofMemHs s v hv)) -
        Hs.toL2 s (Hs.ofMemHs s v hv)‖ ^ 2) /
          ENNReal.ofReal (‖z‖ ^ ((d : ℝ) + 2 * s))) =
      fractionalEnergy s Set.univ Set.univ v := by
  rw [← fractionalEnergy_displacement s v hv]
  congr 1
  funext z
  exact (translation_L2_weighted_fiber s v hv z).symm

/-- Unweighted L² shift mass on a displacement ball is controlled by the energy. -/
theorem translation_L2_ball_integral_le (hd : 0 < d) (hs : 0 < s)
    (v : Space d → ℝ) (hv : MemHs s v) {R : ℝ} (_hR : 0 < R) :
    (∫⁻ z in Metric.ball (0 : Space d) R,
      ENNReal.ofReal (‖Hs.toL2 s (Hs.translate s z (Hs.ofMemHs s v hv)) -
        Hs.toL2 s (Hs.ofMemHs s v hv)‖ ^ 2)) ≤
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
        fractionalEnergy s Set.univ Set.univ v := by
  let F : Space d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖Hs.toL2 s (Hs.translate s z (Hs.ofMemHs s v hv)) -
      Hs.toL2 s (Hs.ofMemHs s v hv)‖ ^ 2)
  let W : Space d → ℝ≥0∞ := fun z =>
    F z / ENNReal.ofReal (‖z‖ ^ ((d : ℝ) + 2 * s))
  have ha : 0 < (d : ℝ) + 2 * s := by positivity
  have hpoint (z : Space d) (hz : z ∈ Metric.ball (0 : Space d) R) :
      F z ≤ ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * W z := by
    by_cases hz0 : z = 0
    · subst z
      simp [F, Hs.translate_zero]
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hzR : ‖z‖ ≤ R := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
      have hden : 0 < ‖z‖ ^ ((d : ℝ) + 2 * s) := Real.rpow_pos_of_pos hzn _
      have hdenle : ENNReal.ofReal (‖z‖ ^ ((d : ℝ) + 2 * s)) ≤
          ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) := by
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hzR ha.le)
      calc
        F z = W z * ENNReal.ofReal (‖z‖ ^ ((d : ℝ) + 2 * s)) := by
          exact (ENNReal.div_mul_cancel (by simpa using hden) ENNReal.ofReal_ne_top).symm
        _ ≤ W z * ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) := by
          gcongr
        _ = _ := mul_comm _ _
  calc
    (∫⁻ z in Metric.ball (0 : Space d) R, F z) ≤
        ∫⁻ z in Metric.ball (0 : Space d) R,
          ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * W z := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
            exact hpoint z hz
    _ = ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
          (∫⁻ z in Metric.ball (0 : Space d) R, W z) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
          fractionalEnergy s Set.univ Set.univ v := by
            gcongr
            rw [← fractionalEnergy_translation_L2 s v hv]
            change (∫⁻ z in Metric.ball (0 : Space d) R, W z) ≤ ∫⁻ z, W z
            simpa only [Measure.restrict_univ] using
              (lintegral_mono_set (Set.subset_univ (Metric.ball (0 : Space d) R)) :
                (∫⁻ z in Metric.ball (0 : Space d) R, W z) ≤
                  (∫⁻ z in Set.univ, W z))

/-- Reflection about `h` sends a ball of shifts into the doubled displacement ball. -/
theorem translation_L2_reflected_ball_integral_le (hd : 0 < d) (hs : 0 < s)
    (v : Space d → ℝ) (hv : MemHs s v) (h : Space d)
    {R : ℝ} (hR : 0 < R) (hh : ‖h‖ ≤ R) :
    (∫⁻ z in Metric.ball (0 : Space d) R,
      ENNReal.ofReal (‖Hs.toL2 s (Hs.translate s (h - z) (Hs.ofMemHs s v hv)) -
        Hs.toL2 s (Hs.ofMemHs s v hv)‖ ^ 2)) ≤
      ENNReal.ofReal ((2 * R) ^ ((d : ℝ) + 2 * s)) *
        fractionalEnergy s Set.univ Set.univ v := by
  let u := Hs.ofMemHs s v hv
  let F : Space d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖Hs.toL2 s (Hs.translate s z u) - Hs.toL2 s u‖ ^ 2)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hcont : Continuous (fun z : Space d =>
      (DomAddAct.mk z +ᵥ Hs.toL2 s u) - Hs.toL2 s u) :=
    (DomAddAct.continuous_mk.vadd continuous_const).sub continuous_const
  have hF : Measurable F := by
    exact ENNReal.measurable_ofReal.comp (hcont.norm.pow 2).measurable
  have hpre : (fun z : Space d => h - z) ⁻¹' Metric.ball h R =
      Metric.ball (0 : Space d) R := by
    ext z
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
    simp [sub_sub_cancel_left]
  have hsubset : Metric.ball h R ⊆ Metric.ball (0 : Space d) (2 * R) := by
    intro w hw
    have hwR : dist w h < R := Metric.mem_ball.mp hw
    apply Metric.mem_ball.mpr
    calc
      dist w 0 ≤ dist w h + dist h 0 := dist_triangle _ _ _
      _ < R + R := add_lt_add_of_lt_of_le hwR (by simpa only [dist_zero_right] using hh)
      _ = 2 * R := by ring
  calc
    (∫⁻ z in Metric.ball (0 : Space d) R, F (h - z)) =
        ∫⁻ z in Metric.ball h R, F z := by
          rw [← hpre]
          exact ((volume : Measure (Space d)).measurePreserving_sub_left
            h).setLIntegral_comp_preimage
            Metric.isOpen_ball.measurableSet hF
    _ ≤ ∫⁻ z in Metric.ball (0 : Space d) (2 * R), F z :=
      lintegral_mono_set hsubset
    _ ≤ ENNReal.ofReal ((2 * R) ^ ((d : ℝ) + 2 * s)) *
          fractionalEnergy s Set.univ Set.univ v :=
      translation_L2_ball_integral_le hd hs v hv (by positivity)

/-- Averaging the shift triangle inequality over a ball. -/
theorem translation_L2_ball_average_le (s : ℝ) (v : Space d → ℝ)
    (hv : MemHs s v) (h : Space d) (R : ℝ) :
    (volume : Measure (Space d)) (Metric.ball (0 : Space d) R) *
      ENNReal.ofReal (‖Hs.toL2 s (Hs.translate s h (Hs.ofMemHs s v hv)) -
        Hs.toL2 s (Hs.ofMemHs s v hv)‖ ^ 2) ≤
      2 * (∫⁻ z in Metric.ball (0 : Space d) R,
        ENNReal.ofReal (‖Hs.toL2 s (Hs.translate s (h - z) (Hs.ofMemHs s v hv)) -
          Hs.toL2 s (Hs.ofMemHs s v hv)‖ ^ 2)) +
      2 * (∫⁻ z in Metric.ball (0 : Space d) R,
        ENNReal.ofReal (‖Hs.toL2 s (Hs.translate s z (Hs.ofMemHs s v hv)) -
          Hs.toL2 s (Hs.ofMemHs s v hv)‖ ^ 2)) := by
  let u := Hs.ofMemHs s v hv
  let F : Space d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖Hs.toL2 s (Hs.translate s z u) - Hs.toL2 s u‖ ^ 2)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hcont : Continuous (fun z : Space d =>
      (DomAddAct.mk z +ᵥ Hs.toL2 s u) - Hs.toL2 s u) :=
    (DomAddAct.continuous_mk.vadd continuous_const).sub continuous_const
  have hF : Measurable F :=
    ENNReal.measurable_ofReal.comp (hcont.norm.pow 2).measurable
  have hFref : Measurable (fun z : Space d => F (h - z)) :=
    hF.comp (measurable_const.sub measurable_id)
  have hpoint (z : Space d) : F h ≤ 2 * F (h - z) + 2 * F z :=
    translation_L2_triangle_sq_enreal (Hs.toL2 s u) h z
  calc
    (volume : Measure (Space d)) (Metric.ball (0 : Space d) R) * F h =
        ∫⁻ z in Metric.ball (0 : Space d) R, F h := by simp [mul_comm]
    _ ≤ ∫⁻ z in Metric.ball (0 : Space d) R,
        (2 * F (h - z) + 2 * F z) := lintegral_mono (fun z => hpoint z)
    _ = 2 * (∫⁻ z in Metric.ball (0 : Space d) R, F (h - z)) +
        2 * (∫⁻ z in Metric.ball (0 : Space d) R, F z) := by
          rw [lintegral_add_left (μ := (volume : Measure (Space d)).restrict
            (Metric.ball (0 : Space d) R))
            (f := fun z => 2 * F (h - z)) (g := fun z => 2 * F z)
            (measurable_const.mul hFref)]
          rw [lintegral_const_mul' _ _ (by norm_num),
            lintegral_const_mul' _ _ (by norm_num)]

/-- The averaged squared shift is bounded by the Gagliardo energy. -/
theorem translation_L2_ball_average_energy_le (hd : 0 < d) (hs : 0 < s)
    (v : Space d → ℝ) (hv : MemHs s v) (h : Space d) (hh : h ≠ 0) :
    (volume : Measure (Space d)) (Metric.ball (0 : Space d) ‖h‖) *
      ENNReal.ofReal (‖Hs.toL2 s (Hs.translate s h (Hs.ofMemHs s v hv)) -
        Hs.toL2 s (Hs.ofMemHs s v hv)‖ ^ 2) ≤
      4 * ENNReal.ofReal ((2 * ‖h‖) ^ ((d : ℝ) + 2 * s)) *
        fractionalEnergy s Set.univ Set.univ v := by
  let F : Space d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖Hs.toL2 s (Hs.translate s z (Hs.ofMemHs s v hv)) -
      Hs.toL2 s (Hs.ofMemHs s v hv)‖ ^ 2)
  let E := fractionalEnergy s Set.univ Set.univ v
  let C := ENNReal.ofReal ((2 * ‖h‖) ^ ((d : ℝ) + 2 * s))
  have hR : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have href : (∫⁻ z in Metric.ball (0 : Space d) ‖h‖, F (h - z)) ≤ C * E :=
    translation_L2_reflected_ball_integral_le hd hs v hv h hR le_rfl
  have hball : (∫⁻ z in Metric.ball (0 : Space d) ‖h‖, F z) ≤ C * E := by
    calc
      (∫⁻ z in Metric.ball (0 : Space d) ‖h‖, F z) ≤
          ∫⁻ z in Metric.ball (0 : Space d) (2 * ‖h‖), F z :=
        lintegral_mono_set (Metric.ball_subset_ball (by linarith [norm_nonneg h]))
      _ ≤ C * E := translation_L2_ball_integral_le hd hs v hv (by positivity)
  calc
    (volume : Measure (Space d)) (Metric.ball (0 : Space d) ‖h‖) * F h ≤
        2 * (∫⁻ z in Metric.ball (0 : Space d) ‖h‖, F (h - z)) +
        2 * (∫⁻ z in Metric.ball (0 : Space d) ‖h‖, F z) :=
      translation_L2_ball_average_le s v hv h ‖h‖
    _ ≤ 2 * (C * E) + 2 * (C * E) := by gcongr
    _ = 4 * C * E := by ring

/-- Quantitative L² translation continuity, with a constant depending only on `d,s`. -/
theorem translation_L2_bound (hd : 0 < d) (hs : 0 < s) (_hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Space d → ℝ) (hv : MemHs s v) (h : Space d),
      ‖Hs.toL2 s (Hs.translate s h (Hs.ofMemHs s v hv)) -
        Hs.toL2 s (Hs.ofMemHs s v hv)‖ ^ 2 ≤
        C * ‖h‖ ^ (2 * s) *
          (fractionalEnergy s Set.univ Set.univ v).toReal := by
  let V : ℝ := (volume : Measure (Space d)).real (Metric.ball 0 1)
  let C : ℝ := 4 * 2 ^ ((d : ℝ) + 2 * s) / V
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro v hv h
  by_cases hh : h = 0
  · subst h
    have h2s : 0 < 2 * s := by positivity
    simp [Hs.translate_zero, Real.zero_rpow (ne_of_gt h2s)]
  · have hR : 0 < ‖h‖ := norm_pos_iff.mpr hh
    have hpos : 0 < ‖h‖ ^ d * V := mul_pos (pow_pos hR _) hV
    have havg := translation_L2_ball_average_energy_le hd hs v hv h hh
    have hrhs : 4 * ENNReal.ofReal ((2 * ‖h‖) ^ ((d : ℝ) + 2 * s)) *
        fractionalEnergy s Set.univ Set.univ v < ∞ := by
      exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (by norm_num) (by exact ENNReal.ofReal_lt_top)) hv.2
    have hreal := ENNReal.toReal_mono hrhs.ne havg
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ← Measure.real_def, ball_volume_real_eq_radius_pow hd (0 : Space d) hR,
      ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)] at hreal
    norm_num at hreal
    have hscale : (‖h‖ ^ d * V) *
        (C * ‖h‖ ^ (2 * s) *
          (fractionalEnergy s Set.univ Set.univ v).toReal) =
        4 * (2 * ‖h‖) ^ ((d : ℝ) + 2 * s) *
          (fractionalEnergy s Set.univ Set.univ v).toReal := by
      dsimp [C]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le,
        Real.rpow_add hR (d : ℝ) (2 * s), Real.rpow_natCast]
      field_simp
    rw [← hscale] at hreal
    exact le_of_mul_le_mul_left hreal hpos

end MathLeanDirichletHeatKernelBounds.Internal
