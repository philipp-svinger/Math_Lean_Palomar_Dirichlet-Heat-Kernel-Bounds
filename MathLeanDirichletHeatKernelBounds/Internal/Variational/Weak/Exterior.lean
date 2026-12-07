/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing

/-! The interaction energy of exterior data defines a bounded functional on zero-exterior tests. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MathLeanDirichletHeatKernelBounds.Internal MeasureTheory Set
open scoped ENNReal

/-- Exterior data need only have interior L², full interaction energy, and a finite tail. -/
structure InteractionLift (d : ℕ) (s : ℝ) (D : Set (Space d)) where
  toFun : Space d → ℝ
  localEnergy : MemLocalEnergy s D univ toFun
  tail : weightedTailNorm s toFun < ∞

instance {d : ℕ} {s : ℝ} {D : Set (Space d)} :
    CoeFun (InteractionLift d s D) (fun _ => Space d → ℝ) := ⟨InteractionLift.toFun⟩

private theorem lift_test_integrable {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (t : ℝ)
    {D : Set (Space d)} (g : InteractionLift d s D) (w : HsZero d s D) :
    Integrable (energyIntegrand K t g (Hs.toL2 s (w : Hs d s)))
      (volume : Measure (Space d × Space d)) := by
  simpa using localEnergy_near_ambient_integrable hd hK hlambda hΛ t D univ g
    (Hs.toL2 s (w : Hs d s)) g.localEnergy (Hs.memHs_rep s (w : Hs d s))
    (HsZero.exterior_ae_zero s D w)

/-- Absolute integrability of the full pair integrand, including both cross orientations. -/
theorem interactionLift_pair_integrable {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (t : ℝ)
    {D : Set (Space d)} (g : InteractionLift d s D) (w : HsZero d s D) :
    Integrable (energyIntegrand K t g (Hs.toL2 s (w : Hs d s)))
      (volume : Measure (Space d × Space d)) :=
  lift_test_integrable hd hK hlambda hΛ t g w

private theorem lift_pair_eq_integral {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (t : ℝ)
    {D : Set (Space d)} (g : InteractionLift d s D) (w : HsZero d s D) :
    energyForm K t g (Hs.toL2 s (w : Hs d s)) =
      (1 / 2 : ℝ) * ∫ z : Space d × Space d,
        energyIntegrand K t g (Hs.toL2 s (w : Hs d s)) z := by
  unfold energyForm
  rw [integral_space_pair_eq_iterated _ (lift_test_integrable hd hK hlambda hΛ t g w)]
  rfl

/-- Cauchy–Schwarz on precisely the pairs touching `D`. -/
theorem interactionLiftFunctional_bound {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (t : ℝ)
    {D : Set (Space d)} (g : InteractionLift d s D) (w : HsZero d s D) :
    |energyForm K t g (Hs.toL2 s (w : Hs d s))| ≤
      (Λ / 2) * (fractionalEnergy s D univ g).toReal ^ (1 / 2 : ℝ) * ‖w‖ := by
  have hpair := localEnergy_near_ambient_bound hd hK hlambda hΛ t D univ g
    (Hs.toL2 s (w : Hs d s)) g.localEnergy (Hs.memHs_rep s (w : Hs d s))
    (HsZero.exterior_ae_zero s D w)
  have hnorm :
      (fractionalEnergy s univ univ (Hs.toL2 s (w : Hs d s) : Space d → ℝ)).toReal ^
        (1 / 2 : ℝ) ≤ ‖w‖ := by
    have he : 0 ≤ (fractionalEnergy s univ univ
        (Hs.toL2 s (w : Hs d s) : Space d → ℝ)).toReal := ENNReal.toReal_nonneg
    have hle : (fractionalEnergy s univ univ
        (Hs.toL2 s (w : Hs d s) : Space d → ℝ)).toReal ≤ ‖w‖ ^ 2 := by
      rw [← Submodule.norm_coe (x := w), Hs.norm_sq_eq_energy]
      exact le_add_of_nonneg_left (sq_nonneg _)
    rw [← Real.sqrt_eq_rpow]
    have hroot := Real.sqrt_le_sqrt hle
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg w)] using hroot
  rw [lift_pair_eq_integral hd hK hlambda hΛ t g w]
  have hΛ0 : 0 ≤ Λ := le_trans hlambda.le hΛ
  have hE : 0 ≤ (fractionalEnergy s D univ g).toReal ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  calc
    |(1 / 2 : ℝ) * ∫ z : Space d × Space d,
        energyIntegrand K t g (Hs.toL2 s (w : Hs d s)) z| ≤
      (Λ / 2) * (fractionalEnergy s D univ g).toReal ^ (1 / 2 : ℝ) *
        (fractionalEnergy s univ univ
          (Hs.toL2 s (w : Hs d s) : Space d → ℝ)).toReal ^ (1 / 2 : ℝ) := by
      simpa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (mul_le_mul_of_nonneg_left hpair (by norm_num : (0 : ℝ) ≤ 1 / 2))
    _ ≤ _ := by gcongr

/-- The full interaction pairing is linear in its supported test. -/
theorem interactionLift_add_right {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (t : ℝ)
    {D : Set (Space d)} (g : InteractionLift d s D)
    (v w : HsZero d s D) :
    energyForm K t g (Hs.toL2 s ((v + w : HsZero d s D) : Hs d s)) =
      energyForm K t g (Hs.toL2 s (v : Hs d s)) +
        energyForm K t g (Hs.toL2 s (w : Hs d s)) := by
  let v' : Space d → ℝ := Hs.toL2 s (v : Hs d s)
  let w' : Space d → ℝ := Hs.toL2 s (w : Hs d s)
  have heq : (Hs.toL2 s ((v + w : HsZero d s D) : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (fun x => v' x + w' x) := by
    change (⇑(Hs.toL2 s ((v : Hs d s) + (w : Hs d s))) : Space d → ℝ) =ᵐ[volume] _
    rw [Hs.toL2_add]
    exact Lp.coeFn_add _ _
  have hpair : energyIntegrand K t g (Hs.toL2 s ((v + w : HsZero d s D) : Hs d s)) =ᵐ[volume]
      (fun z => energyIntegrand K t g v' z + energyIntegrand K t g w' z) := by
    have hp := ae_pair_of_ae heq heq
    rw [← space_pair_volume_eq_prod] at hp
    filter_upwards [hp] with z hz
    simp only [energyIntegrand, hz.1, hz.2]
    ring
  rw [lift_pair_eq_integral hd hK hlambda hΛ t g (v + w),
    lift_pair_eq_integral hd hK hlambda hΛ t g v,
    lift_pair_eq_integral hd hK hlambda hΛ t g w]
  rw [integral_congr_ae hpair,
    integral_add (lift_test_integrable hd hK hlambda hΛ t g v)
      (lift_test_integrable hd hK hlambda hΛ t g w)]
  ring

theorem interactionLift_smul_right {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (t c : ℝ)
    {D : Set (Space d)} (g : InteractionLift d s D) (w : HsZero d s D) :
    energyForm K t g (Hs.toL2 s ((c • w : HsZero d s D) : Hs d s)) =
      c * energyForm K t g (Hs.toL2 s (w : Hs d s)) := by
  let w' : Space d → ℝ := Hs.toL2 s (w : Hs d s)
  have heq : (Hs.toL2 s ((c • w : HsZero d s D) : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (fun x => c * w' x) := by
    change (⇑(Hs.toL2 s (c • (w : Hs d s))) : Space d → ℝ) =ᵐ[volume] _
    rw [Hs.toL2_smul]
    filter_upwards [Lp.coeFn_smul c (Hs.toL2 s (w : Hs d s))] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  have hpair : energyIntegrand K t g (Hs.toL2 s ((c • w : HsZero d s D) : Hs d s)) =ᵐ[volume]
      (fun z => c * energyIntegrand K t g w' z) := by
    have hp := ae_pair_of_ae heq heq
    rw [← space_pair_volume_eq_prod] at hp
    filter_upwards [hp] with z hz
    simp only [energyIntegrand, hz.1, hz.2]
    ring
  rw [lift_pair_eq_integral hd hK hlambda hΛ t g (c • w),
    lift_pair_eq_integral hd hK hlambda hΛ t g w]
  rw [integral_congr_ae hpair, integral_const_mul]
  ring

/-- The exterior interaction energy gives a continuous dual functional on `HsZero`. -/
def interactionLiftFunctional {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (t : ℝ)
    {D : Set (Space d)} (g : InteractionLift d s D) :
    HsZero d s D →L[ℝ] ℝ := by
  letI : NormedAddCommGroup (HsZero d s D) := inferInstance
  let f : HsZero d s D →ₗ[ℝ] ℝ := {
    toFun := fun w => energyForm K t g (Hs.toL2 s (w : Hs d s))
    map_add' := interactionLift_add_right hd hK hlambda hΛ t g
    map_smul' := fun c w => by
      simpa only [RingHom.id_apply, smul_eq_mul] using
        interactionLift_smul_right hd hK hlambda hΛ t c g w
  }
  apply f.mkContinuous ((Λ / 2) * (fractionalEnergy s D univ g).toReal ^ (1 / 2 : ℝ))
  intro w
  change |energyForm K t g (Hs.toL2 s (w : Hs d s))| ≤
    ((Λ / 2) * (fractionalEnergy s D univ g).toReal ^ (1 / 2 : ℝ)) * ‖w‖
  simpa only [mul_assoc] using interactionLiftFunctional_bound hd hK hlambda hΛ t g w

@[simp] theorem interactionLiftFunctional_apply {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (t : ℝ)
    {D : Set (Space d)} (g : InteractionLift d s D) (w : HsZero d s D) :
    interactionLiftFunctional hd hK hlambda hΛ t g w =
      energyForm K t g (Hs.toL2 s (w : Hs d s)) := rfl

/-- Adding a global-energy correction to an admissible lift adds their pairings
against every zero-exterior test, without requiring the lift to lie in global `Hs`. -/
theorem interactionLift_energyForm_add {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (t : ℝ)
    {D : Set (Space d)} (g : InteractionLift d s D)
    (u : Hs d s) (w : HsZero d s D) :
    energyForm K t (fun x => g x + Hs.toL2 s u x)
      (Hs.toL2 s (w : Hs d s)) =
      energyForm K t g (Hs.toL2 s (w : Hs d s)) +
        energyForm K t (Hs.toL2 s u) (Hs.toL2 s (w : Hs d s)) := by
  let f := energyIntegrand K t g (Hs.toL2 s (w : Hs d s))
  let h := energyIntegrand K t (Hs.toL2 s u) (Hs.toL2 s (w : Hs d s))
  have hf : Integrable f (volume : Measure (Space d × Space d)) :=
    interactionLift_pair_integrable hd hK hlambda hΛ t g w
  have hh : Integrable h (volume : Measure (Space d × Space d)) :=
    energyIntegrand_integrable hd hK hlambda hΛ t _ _
      (Hs.memHs_rep s u) (Hs.memHs_rep s (w : Hs d s))
  have hp : energyIntegrand K t (fun x => g x + Hs.toL2 s u x)
      (Hs.toL2 s (w : Hs d s)) = f + h := by
    funext z
    simp only [energyIntegrand, Pi.add_apply, f, h]
    ring
  have hsum : Integrable
      (energyIntegrand K t (fun x => g x + Hs.toL2 s u x)
        (Hs.toL2 s (w : Hs d s)))
      (volume : Measure (Space d × Space d)) := by
    rw [hp]
    exact hf.add hh
  have hg := lift_pair_eq_integral hd hK hlambda hΛ t g w
  have hu := energyForm_eq_productIntegral hd hK hlambda hΛ t
    (Hs.toL2 s u) (Hs.toL2 s (w : Hs d s))
    (Hs.memHs_rep s u) (Hs.memHs_rep s (w : Hs d s))
  calc
    _ = (1 / 2 : ℝ) * ∫ z : Space d × Space d,
          energyIntegrand K t (fun x => g x + Hs.toL2 s u x)
            (Hs.toL2 s (w : Hs d s)) z := by
        unfold energyForm
        rw [integral_space_pair_eq_iterated _ hsum]
        rfl
    _ = (1 / 2 : ℝ) * (∫ z : Space d × Space d, f z) +
        (1 / 2 : ℝ) * (∫ z : Space d × Space d, h z) := by
          rw [hp]
          simp only [Pi.add_apply]
          rw [integral_add hf hh]
          ring
    _ = _ := by
      dsimp only [f, h]
      rw [← hg, ← hu]

/-- The difference of matching exterior lifts has global L² and energy. -/
theorem interactionLift_sub_memHs {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (hD : MeasurableSet D) (g h : InteractionLift d s D)
    (hext : g =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] h) :
    MemHs s (fun x => g x - h x) := by
  classical
  let v : Space d → ℝ := fun x => g x - h x
  have hz : v =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0 := by
    filter_upwards [hext] with x hx
    simp only [v, Pi.zero_apply, hx, sub_self]
  have hgm : AEMeasurable g (volume : Measure (Space d)) := by
    simpa using g.localEnergy.1
  have hhm : AEMeasurable h (volume : Measure (Space d)) := by
    simpa using h.localEnergy.1
  have hLpD : MemLp v 2 ((volume : Measure (Space d)).restrict D) :=
    g.localEnergy.2.1.sub h.localEnergy.2.1
  have hLp0 : MemLp (0 : Space d → ℝ) 2
      ((volume : Measure (Space d)).restrict Dᶜ) := by simp
  have hpiece : MemLp (D.piecewise v 0) 2 (volume : Measure (Space d)) :=
    MemLp.piecewise hD.nullMeasurableSet hLpD hLp0
  have hEq : D.piecewise v 0 =ᵐ[(volume : Measure (Space d))] v := by
    apply ae_of_ae_restrict_of_ae_restrict_compl D
    · filter_upwards [ae_restrict_mem hD] with x hx
      simp [Set.piecewise, hx]
    · filter_upwards [ae_restrict_mem hD.compl, hz] with x hx hz'
      simp [Set.piecewise, hz']
  have hLp : MemLp v 2 (volume : Measure (Space d)) :=
    (memLp_congr_ae hEq).1 hpiece
  have hneg : fractionalEnergy s D univ (-(h : Space d → ℝ)) =
      fractionalEnergy s D univ h := by
    unfold fractionalEnergy
    congr 1
    funext z
    simp only [Pi.neg_apply]
    congr 1
    ring
  have hsum := fractionalEnergy_add_le_ae s D univ hgm hhm.neg
  have hbound : fractionalEnergy s D univ v ≤
      2 * fractionalEnergy s D univ g + 2 * fractionalEnergy s D univ h := by
    change fractionalEnergy s D univ (g + -h) ≤ _
    rw [← hneg]
    exact hsum
  have hfin : fractionalEnergy s D univ v < ∞ :=
    lt_of_le_of_lt hbound (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) g.localEnergy.2.2,
       ENNReal.mul_lt_top (by norm_num) h.localEnergy.2.2⟩)
  have hglobal : fractionalEnergy s univ univ v < ∞ := by
    rw [← fractionalEnergy_zeroExterior_ae_eq_global s D hD v hz]
    exact hfin
  exact ⟨hLp, hglobal⟩

/-- Two finite-interaction lifts with the same exterior values differ by a
zero-exterior global-energy vector. -/
def interactionLift_sub_HsZero {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (hD : MeasurableSet D) (g h : InteractionLift d s D)
    (hext : g =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] h) :
    HsZero d s D := by
  apply HsZero.ofMemHs s D (fun x => g x - h x)
    (interactionLift_sub_memHs hD g h hext)
  filter_upwards [hext] with x hx
  simp only [Pi.zero_apply, hx, sub_self]

/-- The zero-exterior difference has the expected concrete representative. -/
theorem interactionLift_sub_HsZero_ae {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (hD : MeasurableSet D) (g h : InteractionLift d s D)
    (hext : g =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] h) :
    Hs.toL2 s ((interactionLift_sub_HsZero hD g h hext) : Hs d s)
      =ᵐ[volume] (fun x => g x - h x) := by
  exact Hs.ofMemHs_ae s (fun x => g x - h x)
    (interactionLift_sub_memHs hD g h hext)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
