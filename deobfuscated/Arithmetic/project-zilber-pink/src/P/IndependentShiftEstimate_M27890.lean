module
public import P.EventuallyNormSubFderivLeSecondVariabl_M70818
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.PrimePowerSumEqSumComponents_M87564
public import P.CardCoordinateExtension_M32419
public import P.UniformizationRowSum_M31066
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836
public import P.ObservableRelationPrimePowerZeroOne_M72875
public import P.EventFunctionalMono_M01722

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem independent_shift_estimate (w : FlatUltrafilterModel L) {q : ℕ} [NeZero q] {β : L ≃ₐ[ℚ] L} {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X)
    {Δ : Type} {Z : characteristic_locus → Δ} (hXZ : Indep X Z) (infinite_place_bounds_1 : Δ → 𝓞 L) {b : ℝ}
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * (basis_coordinate_size (w.is_transcendence_basis_sum_elim β) (infinite_place_bounds_1 c) : ℝ) ≤ b) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound)
    (n : ℕ) [NeZero ((P : ℕ) ^ n)] :
    ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ n), siegel_uniformization_1 E ∧ Indep E Z ∧
      thi_100 (fun o => E o ≠ w.pow_100 P n (w.conjugate_integer_family β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q ∧
      thi_100 (fun o => E o + w.pow_100 P n (infinite_place_bounds_1 (Z o)) ≠ w.pow_100 P n (w.conjugate_integer_family β (w.galois_translate β X (infinite_place_bounds_1 ∘ Z)) o)) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q + b / q := by
  obtain ⟨E₀, h_loc_16118⟩ := FlatUltrafilterModel.exists_prime_power_coordinate_pair w hP (n := n) (β := β) hX
  obtain ⟨E, h_loc_22855, h_loc_24041, h_arg_6789⟩ := ModularMeasure_3.exists_independent_uniform_coupling (V := fun o => w.pow_100 P n (w.conjugate_integer_family β X o)) hXZ
    (fun ω ω' h => by simp only [FlatUltrafilterModel.conjugate_integer_family, h]) h_loc_16118.1
  have h_subset_72 : Indep E Z := ResidueSums.indep_of_observable_left (Y := E) h_loc_24041 (fun ω ω' h => congrArg Prod.fst h)
  have hE : thi_100 (fun o => E o ≠ w.pow_100 P n (w.conjugate_integer_family β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := le_trans h_arg_6789 h_loc_16118.2
  refine ⟨E, h_loc_22855, h_subset_72, hE, ?_⟩
  obtain ⟨h_loc_18639⟩ : Nonempty characteristic_locus := inferInstance
  have hd : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast w.basis_card_pos
  have hb : 0 ≤ b := le_trans (by positivity) (hκ (Z h_loc_18639))
  have hB : ∀ o, basis_coordinate_size (w.is_transcendence_basis_sum_elim β) ((infinite_place_bounds_1 ∘ Z) o) ≤ ⌊b / Fintype.card w.D⌋₊ := fun o =>
    Nat.le_floor (by rw [le_div_iff₀ hd, mul_comm]; exact hκ (Z o))
  have h_loc_15222 : (Fintype.card w.D : ℝ) * (⌊b / Fintype.card w.D⌋₊ : ℕ) ≤ b := by
    have h1 := Nat.floor_le (div_nonneg hb hd.le)
    calc (Fintype.card w.D : ℝ) * (⌊b / Fintype.card w.D⌋₊ : ℕ) ≤ Fintype.card w.D * (b / Fintype.card w.D) :=
          mul_le_mul_of_nonneg_left h1 hd.le
      _ = b := by field_simp
  have hw := modular_shift_error_bound (w.is_transcendence_basis_sum_elim β) hX (t := infinite_place_bounds_1 ∘ Z)
    (ResidueSums.indep_of_observable_relation (Y := infinite_place_bounds_1 ∘ Z) hXZ (fun ω ω' h => by simp only [Function.comp_apply, h])) hB
  have hw' := le_trans hw (div_le_div_of_nonneg_right h_loc_15222 (Nat.cast_nonneg q))
  refine le_trans (ResidueSums.measure_le_add_of_cover (B := fun o => E o ≠ w.pow_100 P n (w.conjugate_integer_family β X o))
    (C := fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (translate_coordinates (w.is_transcendence_basis_sum_elim β) (X o) ((infinite_place_bounds_1 ∘ Z) o)) ≠ exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X o) + (infinite_place_bounds_1 ∘ Z) o) ?_)
    (add_le_add hE hw')
  intro o hB' hC hA
  apply hA
  push_neg at hB' hC
  simp only [FlatUltrafilterModel.conjugate_integer_family, FlatUltrafilterModel.galois_translate, Function.comp_apply] at hB' hC ⊢
  rw [hC, hB']
  simp only [w.prime_power_sum_eq_sum_components hP, map_add]

theorem uniformization_nonzero_frame (w : FlatUltrafilterModel L) {q q' : ℕ} [NeZero q] [NeZero q'] {β : L ≃ₐ[ℚ] L}
    {X : characteristic_locus → mem_of_coordinate_extension w.D q} {Y' : characteristic_locus → mem_of_coordinate_extension w.D q'} (hXY : siegel_uniformization_1 (exi_114 X Y')) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound)
    (n : ℕ) [NeZero ((P : ℕ) ^ n)] :
    ∃ E h_arg_9144 : characteristic_locus → ZMod ((P : ℕ) ^ n), siegel_uniformization_1 (exi_114 E h_arg_9144) ∧
      thi_100 (fun o => E o ≠ w.pow_100 P n (w.conjugate_integer_family β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q ∧
      thi_100 (fun o => h_arg_9144 o ≠ w.pow_100 P n (w.conjugate_integer_family β Y' o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q' ∧
      thi_100 (fun o => E o + h_arg_9144 o ≠ w.pow_100 P n (w.conjugate_integer_family β (w.galois_translate β X (w.conjugate_integer_family β Y')) o)) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q + (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q := by
  obtain ⟨hX, hY, h_arg_29⟩ := uniform_pair_iff.1 hXY
  obtain ⟨F₀, hF₀⟩ := FlatUltrafilterModel.exists_prime_power_coordinate_pair w hP (n := n) (β := β) hY
  obtain ⟨h_arg_9144, h_arg_7935, h_arg_4305, h_arg_5476⟩ := ModularMeasure_3.exists_independent_uniform_coupling (V := fun o => w.pow_100 P n (w.conjugate_integer_family β Y' o))
    h_arg_29.symm (fun ω ω' h => by simp only [FlatUltrafilterModel.conjugate_integer_family, h]) hF₀.1
  obtain ⟨E₀, h_loc_16118⟩ := FlatUltrafilterModel.exists_prime_power_coordinate_pair w hP (n := n) (β := β) hX
  obtain ⟨E, h_loc_22855, h_loc_24041, h_arg_6789⟩ := ModularMeasure_3.exists_independent_uniform_coupling (V := fun o => w.pow_100 P n (w.conjugate_integer_family β X o))
    h_arg_4305.symm (fun ω ω' h => by simp only [FlatUltrafilterModel.conjugate_integer_family, h]) h_loc_16118.1
  have hind : Indep E h_arg_9144 :=
    ResidueSums.indep_of_observable_relation (Y := h_arg_9144) (ResidueSums.indep_of_observable_left (Y := E) h_loc_24041 (fun ω ω' h => congrArg Prod.fst h))
      (fun ω ω' h => congrArg Prod.fst h)
  have hE : thi_100 (fun o => E o ≠ w.pow_100 P n (w.conjugate_integer_family β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := le_trans h_arg_6789 h_loc_16118.2
  have h_loc_17103 : thi_100 (fun o => h_arg_9144 o ≠ w.pow_100 P n (w.conjugate_integer_family β Y' o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q' :=
    le_trans h_arg_5476 hF₀.2
  refine ⟨E, h_arg_9144, uniform_pair_iff.2 ⟨h_loc_22855, h_arg_7935, hind⟩, hE, h_loc_17103, ?_⟩
  have hw := modular_shift_error_bound (w.is_transcendence_basis_sum_elim β) hX (t := w.conjugate_integer_family β Y')
    (ResidueSums.indep_of_observable_relation (Y := w.conjugate_integer_family β Y') h_arg_29 (fun ω ω' h => by simp only [FlatUltrafilterModel.conjugate_integer_family, h]))
    (B := q') (fun o => w.basis_coordinate_size_le_1 β (Y' o))
  have h2 : thi_100 (fun o => h_arg_9144 o ≠ w.pow_100 P n (w.conjugate_integer_family β Y' o) ∨
      exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (translate_coordinates (w.is_transcendence_basis_sum_elim β) (X o) (w.conjugate_integer_family β Y' o)) ≠ exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X o) + w.conjugate_integer_family β Y' o) ≤
      (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q :=
    le_trans (ResidueSums.measure_le_add_of_cover (fun o h1 h2 h => h.elim h1 h2)) (add_le_add h_loc_17103 hw)
  refine le_trans (ResidueSums.measure_le_add_of_cover (B := fun o => E o ≠ w.pow_100 P n (w.conjugate_integer_family β X o))
    (C := fun o => h_arg_9144 o ≠ w.pow_100 P n (w.conjugate_integer_family β Y' o) ∨
      exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (translate_coordinates (w.is_transcendence_basis_sum_elim β) (X o) (w.conjugate_integer_family β Y' o)) ≠ exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X o) + w.conjugate_integer_family β Y' o) ?_) ?_
  · intro o hB hC hA
    apply hA
    push_neg at hB hC
    simp only [FlatUltrafilterModel.conjugate_integer_family, FlatUltrafilterModel.galois_translate] at hB hC ⊢
    rw [hC.2, hB, hC.1]
    simp only [w.prime_power_sum_eq_sum_components hP, map_add]
  · linarith

end com_125.Field.Quantitative_1
