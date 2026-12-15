import P.NumberFieldPrimeBound_M99255
import P.ScaleRadiusOneIff_M73340
import P.ExistsBoundedLocalIdealExpansion_M07929

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimePlace
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace number_field_prime_arithmetic_condition
variable {A : MaskedCoefficientBounds}

theorem indexed_measure_prime_power_window (good : subobject_lattice_and_prime_index_laws) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}
    (h : ∀ j, A.GeneratedSublattice (Y j) ∧ A.GeneratedSublattice (Z j)) (i : ℤ) : threshold_vanishing_and_translation.Num_100 (indexed_subobject_measure r Y Z i) := by
  have eva_108 : (Finset.Icc (-(r : ℤ)) r).Nonempty := Finset.nonempty_Icc.2 (by omega)
  unfold indexed_subobject_measure arithmetic_coordinate_condition.conv
  rw [← Finset.sup'_eq_sup eva_108]
  exact Finset.sup'_induction eva_108 _ (fun a ha b hb => ((good A).2 a b ha hb).1)
    fun j _ => ((good A).2 _ _ ((good A).1 _ (h j).1) ((good A).1 _ (h (i - j)).2)).2.1

theorem weighted_gradient_series_sum (good : subobject_lattice_and_prime_index_laws) (relation_term_weight : number_field_prime_bound_1) {y z : A.M.F} {δ R : ℝ} (hδ : 0 < δ)
    (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.B.homogeneous_gradient_estimate ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((indexed_subobject_measure ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((indexed_measure_prime_power_window good (fun _ => ⟨exists_map_of_commuting_action.2 _, finite_of_separating_valuations.2 _⟩) i).fin.summable_weighted_prime_measure
    hw).hasSum).mul_left δ).congr_fun fun ℓ => ?_
  rw [relation_term_weight A ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]

end number_field_prime_arithmetic_condition

open number_field_prime_arithmetic_condition in
theorem arithmetic_prime_of_bounds (good : subobject_lattice_and_prime_index_laws) (extended_block_support_bound : descending_filtration_convolution_lower_bound) (relation_term_weight : number_field_prime_bound_1) : number_field_prime_arithmetic_condition := by
  intro A y z δ R hδ hR exists_map_of_commuting_action finite_of_separating_valuations hy hz χ h₀ w c hw e he hχ
  obtain ⟨hY, hy'⟩ := hy.discrete_filtration_and_step_eq_top hδ le_rfl
  obtain ⟨int_109, hz'⟩ := hz.discrete_filtration_and_step_eq_top hδ le_rfl
  obtain ⟨q, hq, h_loc_18314⟩ := exists_dyadic_log_bound ((one_le_div hδ).2 hR)
  have h_exists_73 := extended_block_support_bound A hY int_109 hq (hy'.trans hz'.symm) (fun _ => ⟨exists_map_of_commuting_action.2 _, finite_of_separating_valuations.2 _⟩) χ h₀ hw hχ
  have hcomp : δ * (2 ^ q * (q + 1) * e) ≤ 24 * R * Real.log (2 * R / δ) * e := by
    calc δ * (2 ^ q * (q + 1) * e) ≤ δ * (24 * (R / δ) * Real.log (2 * (R / δ)) * e) := by gcongr
      _ = _ := by rw [mul_div_assoc 2]; field_simp
  have h_loc_6871 := mul_le_mul_of_nonneg_left h_exists_73 hδ.le
  simp only [(weighted_gradient_series_sum good relation_term_weight hδ exists_map_of_commuting_action finite_of_separating_valuations hy hz hw).tsum_eq, hy.sum_step_eq_finset_sup hδ hz]
  simp only [arithmetic_coordinate_condition.conv, mul_sub, mul_add] at h_loc_6871
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimePlace
