/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The Gagliardo difference operator as a linear graph in an L² product. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory MeasureTheory.Measure

variable {d : ℕ}

/-- The ambient Hilbert product with the square-sum norm. -/
abbrev HsAmbient (d : ℕ) := WithLp 2
  (Lp ℝ 2 (volume : Measure (Space d)) ×
    Lp ℝ 2 (volume : Measure (Space d × Space d)))

/-- Agreement of a field with the difference quotient of a concrete representative. -/
def HsGraphRel (s : ℝ) (f : Space d → ℝ)
    (g : Lp ℝ 2 (volume : Measure (Space d × Space d))) : Prop :=
  (g : Space d × Space d → ℝ) =ᵐ[(volume : Measure (Space d × Space d))]
    gagliardoDifference s f

theorem gagliardoDifference_congr_ae (s : ℝ) {f h : Space d → ℝ}
    (heq : f =ᵐ[(volume : Measure (Space d))] h) :
    gagliardoDifference s f =ᵐ[(volume : Measure (Space d × Space d))]
      gagliardoDifference s h := by
  rw [space_pair_volume_eq_prod]
  filter_upwards [ae_pair_of_ae heq heq] with z hz
  simp [gagliardoDifference, hz.1, hz.2]

/-- Graph membership depends only on the first L² class. -/
theorem HsGraphRel_congr_ae (s : ℝ) {f h : Space d → ℝ}
    (heq : f =ᵐ[(volume : Measure (Space d))] h)
    (g : Lp ℝ 2 (volume : Measure (Space d × Space d))) :
    HsGraphRel s f g ↔ HsGraphRel s h g := by
  exact ⟨fun hg => hg.trans (gagliardoDifference_congr_ae s heq),
    fun hg => hg.trans (gagliardoDifference_congr_ae s heq.symm)⟩

theorem gagliardoDifference_add (s : ℝ) (v w : Space d → ℝ) :
    gagliardoDifference s (v + w) = gagliardoDifference s v +
      gagliardoDifference s w := by
  funext z
  simp only [gagliardoDifference, Pi.add_apply]
  ring

theorem gagliardoDifference_smul (s c : ℝ) (v : Space d → ℝ) :
    gagliardoDifference s (c • v) = c • gagliardoDifference s v := by
  funext z
  simp only [gagliardoDifference, Pi.smul_apply, smul_eq_mul]
  ring

/-- Finite-energy concrete functions are closed under addition. -/
theorem MemHs.add (s : ℝ) {v w : Space d → ℝ}
    (hv : MemHs s v) (hw : MemHs s w) : MemHs s (v + w) := by
  apply (memHs_iff_memLp_gagliardo s _).2
  obtain ⟨hvL, hvG⟩ := (memHs_iff_memLp_gagliardo s v).1 hv
  obtain ⟨hwL, hwG⟩ := (memHs_iff_memLp_gagliardo s w).1 hw
  exact ⟨hvL.add hwL, by rw [gagliardoDifference_add]; exact hvG.add hwG⟩

/-- Finite-energy concrete functions are closed under scalar multiplication. -/
theorem MemHs.smul (s c : ℝ) {v : Space d → ℝ}
    (hv : MemHs s v) : MemHs s (c • v) := by
  apply (memHs_iff_memLp_gagliardo s _).2
  obtain ⟨hvL, hvG⟩ := (memHs_iff_memLp_gagliardo s v).1 hv
  exact ⟨hvL.const_smul c, by rw [gagliardoDifference_smul]; exact hvG.const_smul c⟩

/-- The linear graph of the Gagliardo difference quotient. -/
def hsGraph (d : ℕ) (s : ℝ) : Submodule ℝ (HsAmbient d) where
  carrier := {p | HsGraphRel s (p.fst : Space d → ℝ) p.snd}
  zero_mem' := by
    change HsGraphRel s (⇑(0 : Lp ℝ 2 (volume : Measure (Space d))))
      (0 : Lp ℝ 2 (volume : Measure (Space d × Space d)))
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2)
      (μ := (volume : Measure (Space d × Space d))),
      gagliardoDifference_congr_ae s (Lp.coeFn_zero (E := ℝ) (p := 2)
        (μ := (volume : Measure (Space d))))] with z hz hG
    simp [gagliardoDifference]
  add_mem' := by
    intro p q hp hq
    change HsGraphRel s (⇑(p.fst + q.fst)) (p.snd + q.snd)
    have hfirst : (⇑(p.fst + q.fst) : Space d → ℝ) =ᵐ[(volume : Measure (Space d))]
        (fun x => p.fst x + q.fst x) := Lp.coeFn_add _ _
    apply (HsGraphRel_congr_ae s hfirst _).2
    filter_upwards [Lp.coeFn_add p.snd q.snd, hp, hq] with z hsum hpz hqz
    simpa only [Pi.add_apply] using (by
      rw [hsum, Pi.add_apply, hpz, hqz]
      simp only [gagliardoDifference]
      ring)
  smul_mem' := by
    intro c p hp
    change HsGraphRel s (⇑(c • p.fst)) (c • p.snd)
    have hfirst : (⇑(c • p.fst) : Space d → ℝ) =ᵐ[(volume : Measure (Space d))]
        (fun x => c * p.fst x) := by
      filter_upwards [Lp.coeFn_smul c p.fst] with x hx
      simpa only [Pi.smul_apply, smul_eq_mul] using hx
    apply (HsGraphRel_congr_ae s hfirst _).2
    filter_upwards [Lp.coeFn_smul c p.snd, hp] with z hsmul hpz
    simpa only [Pi.smul_apply, smul_eq_mul] using (by
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hpz]
      simp only [gagliardoDifference]
      ring)

/-- Fractional energy space, with the inherited L² product norm. -/
abbrev Hs (d : ℕ) (s : ℝ) := hsGraph d s

namespace Hs

/-- First projection to L². -/
def toL2 (s : ℝ) (u : Hs d s) : Lp ℝ 2 (volume : Measure (Space d)) := u.val.fst

/-- The defining graph relation. -/
theorem graph (s : ℝ) (u : Hs d s) :
    HsGraphRel s (toL2 s u : Space d → ℝ) u.val.snd := u.property

/-- The second coordinate is determined by the first. -/
theorem second_unique (s : ℝ) (u v : Hs d s)
    (h : toL2 s u = toL2 s v) : u.val.snd = v.val.snd := by
  apply Lp.ext
  exact (graph s u).trans (h ▸ (graph s v).symm)

/-- The first projection is injective. -/
theorem toL2_injective (s : ℝ) : Function.Injective (toL2 (d := d) s) := by
  intro u v h
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext h (second_unique s u v h)

/-- Construct a graph element from a concrete function of finite energy. -/
def ofMemHs (s : ℝ) (v : Space d → ℝ) (hv : MemHs s v) : Hs d s := by
  let hvG := (memHs_iff_memLp_gagliardo s v).1 hv |>.2
  let f := hv.1.toLp v
  let g := hvG.toLp (gagliardoDifference s v)
  refine ⟨WithLp.toLp 2 (f, g), ?_⟩
  change HsGraphRel s (f : Space d → ℝ) g
  exact ((MemLp.coeFn_toLp hvG).trans
    (gagliardoDifference_congr_ae s (MemLp.coeFn_toLp hv.1).symm))

/-- The first component recovers the original function almost everywhere. -/
theorem ofMemHs_ae (s : ℝ) (v : Space d → ℝ) (hv : MemHs s v) :
    toL2 s (ofMemHs s v hv) =ᵐ[(volume : Measure (Space d))] v := by
  exact MemLp.coeFn_toLp hv.1

/-- A concrete representative determines its graph element uniquely. -/
theorem ofMemHs_eq_iff (s : ℝ) (v : Space d → ℝ) (hv : MemHs s v)
    (u : Hs d s) :
    ofMemHs s v hv = u ↔
      (toL2 s u : Space d → ℝ) =ᵐ[(volume : Measure (Space d))] v := by
  constructor
  · rintro rfl
    exact ofMemHs_ae s v hv
  · intro hu
    apply toL2_injective s
    exact Lp.ext ((ofMemHs_ae s v hv).trans hu.symm)

/-- Every graph element has a concrete representative of finite Gagliardo energy. -/
theorem memHs_rep (s : ℝ) (u : Hs d s) :
    MemHs s (toL2 s u : Space d → ℝ) := by
  apply (memHs_iff_memLp_gagliardo s _).2
  exact ⟨Lp.memLp _, MemLp.ae_eq (graph s u) (Lp.memLp _)⟩

/-- The graph space and the concrete finite-energy predicate agree for L² representatives. -/
theorem memHs_iff_exists_graph (s : ℝ) (v : Space d → ℝ) :
    MemHs s v ↔ ∃ u : Hs d s,
      (toL2 s u : Space d → ℝ) =ᵐ[(volume : Measure (Space d))] v := by
  constructor
  · intro hv
    exact ⟨ofMemHs s v hv, ofMemHs_ae s v hv⟩
  · rintro ⟨u, hu⟩
    have hmem := memHs_rep s u
    have hL := MemLp.ae_eq hu hmem.1
    have hE : fractionalEnergy s Set.univ Set.univ
        (toL2 s u : Space d → ℝ) = fractionalEnergy s Set.univ Set.univ v :=
      fractionalEnergy_congr_ae s Set.univ Set.univ hu
    exact ⟨hL, hE ▸ hmem.2⟩

/-- The first projection commutes with addition. -/
theorem toL2_add (s : ℝ) (u v : Hs d s) :
    toL2 s (u + v) = toL2 s u + toL2 s v := rfl

/-- The first projection commutes with scalar multiplication. -/
theorem toL2_smul (s c : ℝ) (u : Hs d s) :
    toL2 s (c • u) = c • toL2 s u := rfl

/-- Addition of concrete finite-energy functions agrees with graph addition. -/
theorem ofMemHs_add (s : ℝ) (v w : Space d → ℝ)
    (hv : MemHs s v) (hw : MemHs s w) :
    ofMemHs s (v + w) (hv.add s hw) = ofMemHs s v hv + ofMemHs s w hw := by
  apply toL2_injective s
  exact MemLp.toLp_add hv.1 hw.1

/-- Scalar multiplication of concrete finite-energy functions agrees with the graph. -/
theorem ofMemHs_smul (s c : ℝ) (v : Space d → ℝ) (hv : MemHs s v) :
    ofMemHs s (c • v) (hv.smul s c) = c • ofMemHs s v hv := by
  apply toL2_injective s
  rw [toL2_smul]
  apply Lp.ext
  filter_upwards [ofMemHs_ae s (c • v) (hv.smul s c),
    Lp.coeFn_smul c (toL2 s (ofMemHs s v hv)), ofMemHs_ae s v hv] with x hleft hsmul hright
  calc
    _ = (c • v) x := hleft
    _ = (c • (toL2 s (ofMemHs s v hv) : Space d → ℝ)) x := by
      simp [Pi.smul_apply, hright]
    _ = _ := hsmul.symm

/-- The graph norm is the square-sum norm. -/
theorem norm_sq (s : ℝ) (u : Hs d s) :
    ‖u‖ ^ 2 = ‖toL2 s u‖ ^ 2 + ‖u.val.snd‖ ^ 2 := by
  exact WithLp.prod_norm_sq_eq_of_L2 u.val

/-- The inherited graph norm is the concrete L²-plus-energy square norm. -/
theorem norm_sq_eq_energy (s : ℝ) (u : Hs d s) :
    ‖u‖ ^ 2 = ‖toL2 s u‖ ^ 2 +
      (fractionalEnergy s Set.univ Set.univ
        (toL2 s u : Space d → ℝ)).toReal := by
  rw [norm_sq]
  congr 1
  have hnorm : ‖u.val.snd‖ ^ 2 =
      (∫⁻ z, ‖u.val.snd z‖ₑ ^ (2 : ℕ)
        ∂(volume : Measure (Space d × Space d))).toReal := by
    rw [Lp.norm_def, ← ENNReal.toReal_pow]
    congr 1
    simpa [ENNReal.rpow_natCast] using
      (eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure (Space d × Space d)))
        (p := (2 : NNReal)) (by norm_num) (Lp.aestronglyMeasurable u.val.snd))
  rw [hnorm]
  congr 1
  calc
    (∫⁻ z, ‖u.val.snd z‖ₑ ^ (2 : ℕ)
      ∂(volume : Measure (Space d × Space d))) =
      ∫⁻ z, ‖gagliardoDifference s (toL2 s u : Space d → ℝ) z‖ₑ ^ (2 : ℕ)
        ∂(volume : Measure (Space d × Space d)) := by
        apply lintegral_congr_ae
        filter_upwards [graph s u] with z hz
        rw [hz]
    _ = fractionalEnergy s Set.univ Set.univ
        (toL2 s u : Space d → ℝ) := by
      calc
        _ = ∫⁻ z, fractionalEnergyIntegrand s (toL2 s u : Space d → ℝ) z
          ∂(volume : Measure (Space d × Space d)) := by
            apply lintegral_congr
            intro z
            exact (fractionalEnergyIntegrand_eq_gagliardo s _ z).symm
        _ = _ := by simp [fractionalEnergy, fractionalEnergyIntegrand]

/-- The graph norm of a concrete function is exactly its L² norm plus its energy. -/
theorem norm_sq_ofMemHs (s : ℝ) (v : Space d → ℝ) (hv : MemHs s v) :
    ‖ofMemHs s v hv‖ ^ 2 = ‖hv.1.toLp v‖ ^ 2 +
      (fractionalEnergy s Set.univ Set.univ v).toReal := by
  rw [norm_sq_eq_energy]
  change ‖hv.1.toLp v‖ ^ 2 +
      (fractionalEnergy s Set.univ Set.univ (hv.1.toLp v : Space d → ℝ)).toReal = _
  rw [fractionalEnergy_congr_ae s Set.univ Set.univ (MemLp.coeFn_toLp hv.1)]

end Hs

end MathLeanDirichletHeatKernelBounds.Internal
