module
public import P.ExtendCoordinateFamily_M91243
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.FinsetSumMemCone_M52545
public import P.EntropyLeLogCardOfLoc_M03106
public import P.CharacteristicFamilyPostcomp_M47067
public import P.PrimePowerLiftConditionReindex_M74183
public import P.EntropyLeOfObservable_M67268
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.NumberFieldMeasure_18
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem uniform_extension_family_bound (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν]
    [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ))
    (hX : siegel_uniformization_1 (fun o γ => X γ o)) (pos : κ → ν) (hpos : Function.Injective pos) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    isi_100 (weighted_residue_coordinate w p X pos t) ^ 2 ≤ Fintype.card κ * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) := by
  classical
  let r : (∀ γ, mem_of_coordinate_extension w.D (Alg_100 γ)) →+ (∀ α : κ, mem_of_coordinate_extension w.D (Alg_100 (pos α))) :=
    { toFun := fun y α => y (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Surjective r := by
    intro z
    refine ⟨fun γ => if h : ∃ α, pos α = γ then h.choose_spec ▸ z h.choose else 0, ?_⟩
    funext α
    have key : ∀ β (e : pos β = pos α), (e ▸ z β : mem_of_coordinate_extension w.D (Alg_100 (pos α))) = z α := by
      intro β e
      obtain rfl := hpos e
      rfl
    show (if h : ∃ β, pos β = pos α then h.choose_spec ▸ z h.choose else 0) = z α
    rw [dif_pos ⟨α, rfl⟩]
    exact key _ _
  have hU : siegel_uniformization_1 fun o (α : κ) => X (pos α) o := hX.comp (prime_condition_of_surjective r hr)
  have hI : joint_observable_condition fun α => X (pos α) := (joint_iff_marginals_and_independence.mp hU).2
  have hC : joint_observable_condition fun α => residue_coordinates p (X (pos α)) :=
    characteristic_family_postcomp hI (fun _ x => p.1.ι (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x))
  have hKP : ∃ a : prime_field_alg_closure p.1.P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (prime_field_alg_closure p.1.P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  have hsq : isi_100 (weighted_residue_coordinate w p X pos t) ^ 2 = ∑ α, (t α : ℝ) * t α * H (residue_coordinates p (X (pos α))) := by
    rw [← pairing_self_eq_norm_sq]
    exact bilinear_form_convex_lifts (w.A.res p.1.P) hKP hC hC.1 t t
  have eva_108 : RingHom.ker p.1.ι ≠ ⊥ := by
    intro h0
    have hm := prime_mem_ker p.1.ι
    rw [h0, Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero (R := 𝓞 L)).2 p.1.P.2.ne_zero hm
  have : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.finiteQuotientOfFreeOfNeBot _ eva_108
  let _ : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  set q : ℝ := Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) with hq
  have hH : ∀ α, H (residue_coordinates p (X (pos α))) ≤ q := by
    intro α
    let Y : characteristic_locus → 𝓞 L ⧸ RingHom.ker p.1.ι := fun o => Ideal.Quotient.mk _ (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X (pos α) o))
    have hY : Loc Y := (hI.1 α).comp (fun x => Ideal.Quotient.mk (RingHom.ker p.1.ι) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x))
    have h_loc_24996 : observable_relation (residue_coordinates p (X (pos α))) Y := by
      intro o o' e
      have e' := Ideal.Quotient.eq.mp e
      exact (RingHom.sub_mem_ker_iff p.1.ι).mp e'
    rw [hq, Nat.card_eq_fintype_card]
    exact (entropy_le_of_observable hY h_loc_24996).trans (com_125.entropy_le_log_card_of_loc hY)
  rw [hsq, show (Fintype.card κ : ℝ) * q = ∑ _α : κ, q by simp]
  refine Finset.sum_le_sum fun α _ => ?_
  have h0 : 0 ≤ H (residue_coordinates p (X (pos α))) := entropy_nonneg _
  have exc_101 : (0 : ℝ) ≤ t α := (t α).2
  have mem_base_of_mem_dvr_localizations : (t α : ℝ) ≤ 1 := by exact_mod_cast ht α
  have h_loc_16547 : (t α : ℝ) * t α ≤ 1 := by nlinarith
  calc (t α : ℝ) * t α * H (residue_coordinates p (X (pos α))) ≤ 1 * H (residue_coordinates p (X (pos α))) :=
        mul_le_mul_of_nonneg_right h_loc_16547 h0
    _ ≤ q := by rw [one_mul]; exact hH α

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.NumberFieldMeasure_18
