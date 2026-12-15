import P.ConjugateTorusForms_M84160

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition Ari_102.Pri_101.PolynomialElimination_2 w_arith.E.ConstantFamily_1
open Fin_101

namespace has_nonzero_specialization
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem local_parameter_submodule_bound (h_arg_10717 : witt_filtration_controlled_product_bound) (h_arg_11840 : pair_compatibility) (h_arg_8769 : fractional_transform_condition) (S : LocalMatrixApproximation dep) (hS : S.P.ε ≤ 1)
    {C₀ : ℝ} {t : RelationTerm dep → ℕ} (ht : S.GeneralPosition_1 t C₀) {Z : S.Ω.Sub Unit}
    {b : Submodule (preserves_product_and_polynomial S.p) (height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N)} (pair : ConjugateTorusForms S Z b) :
    (S.X.Pol_101 S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      Con_101.is_term_conditional_prod (S.exists_compact_nonvanishing_control_1 t Z) (S.subobject_of_weighted_submodule t b) ≤ max (pairing_growth_constant (o097893 dep) C₀) (real_growth_factor (o097893 dep) C₀) * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  rcases pair with ⟨y, T, Y, θ, hT, hY, rfl, rfl⟩ | pair
  · exact ⟨⟨le_sup_right, sup_le inf_le_left S.polynomial_atlas_le⟩,
      (h_arg_10717 dep C₀ S hS t ht y T Y θ hT hY).trans (local_matrix_approximation_bound S (le_max_left _ _))⟩
  · exact elimination_height_bound_1 h_arg_11840 h_arg_8769 dep C₀ S hS t ht Z b pair

end has_nonzero_specialization

theorem finite_submodule_polynomial_bound : homogeneous_system_condition := by
  intro h_arg_6977 h_arg_10717 h_arg_11840 h_arg_8769 h_arg_2244 h_arg_4805 ι _ _ dep S hS α Z b x y hx hy
  have hD : pairing_bound_1 (o097893 dep) = 6 * max (max (max (pairing_growth_constant (o097893 dep) (annihilate_creation_prod_of_vanish (o097893 dep))) (real_growth_factor (o097893 dep) (annihilate_creation_prod_of_vanish (o097893 dep))))
      (real_growth_constant (o097893 dep) (annihilate_creation_prod_of_vanish (o097893 dep)))) (fueter_polya_bound_1 (o097893 dep) (annihilate_creation_prod_of_vanish (o097893 dep))) := rfl
  show _ ≤ pairing_bound_1 (o097893 dep) * (matrix_list_prod_bound x + matrix_list_prod_bound y) * S.P.ε * S.X.analytic_at_of_local_condition S.P
  rw [hD]
  set C := max (max (max (pairing_growth_constant (o097893 dep) (annihilate_creation_prod_of_vanish (o097893 dep))) (real_growth_factor (o097893 dep) (annihilate_creation_prod_of_vanish (o097893 dep))))
      (real_growth_constant (o097893 dep) (annihilate_creation_prod_of_vanish (o097893 dep)))) (fueter_polya_bound_1 (o097893 dep) (annihilate_creation_prod_of_vanish (o097893 dep)))
  obtain ⟨t, ht⟩ := h_arg_6977 dep S hS
  have derivation_minor_term : ∀ a, ConjugateTorusForms S (Z a) (b a) → (S.X.Pol_101 S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      Con_101.is_term_conditional_prod (S.exists_compact_nonvanishing_control_1 t (Z a)) (S.subobject_of_weighted_submodule t (b a)) ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P := fun a pa =>
    have mab_100 := has_nonzero_specialization.local_parameter_submodule_bound h_arg_10717 h_arg_11840 h_arg_8769 S hS ht pa
    ⟨mab_100.1, mab_100.2.trans (local_matrix_approximation_bound S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have auxiliary_scale_bounds_1 : ∀ Z', S.X.Pol_101 S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |eta_100 (S.exists_compact_nonvanishing_control_1 t Z') - (eta_100 Z' - eta_100 (S.X.Pol_101 S.P))| ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P := fun Z' low high =>
    (h_arg_2244 dep _ S hS t ht Z' low high).trans (local_matrix_approximation_bound S (le_max_of_le_left (le_max_right _ _)))
  have mass := (h_arg_4805 dep _ S hS t ht).trans (local_matrix_approximation_bound S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P)
  have differential_membership_iff := lattice_evaluation_error_bound (f := S.exists_compact_nonvanishing_control_1 t) (b := fun a => S.subobject_of_weighted_submodule t (b a)) (fun Z _ => S.compact_control_inf t Z) auxiliary_scale_bounds_1
    (hx.mono fun a => derivation_minor_term a) (hy.mono fun a => derivation_minor_term a)
  have finrank_and_independence_of_span := analytic_multiplier_difference S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P := (abs_nonneg _).trans finrank_and_independence_of_span
  have size : (1 : ℝ) ≤ matrix_list_prod_bound x + matrix_list_prod_bound y := by exact_mod_cast (one_le_list_prod_bound x).trans (Nat.le_add_right ..)
  rw [S.local_matrix_evaluation_distance] at differential_membership_iff
  calc _ ≤ _ := abs_sub_le _ (subspace_distance_3 (x.eval b) (y.eval b) * eta_100 (S.one_le_valuation_of_integral_ratios t)) _
    _ ≤ 5 * (matrix_list_prod_bound x + matrix_list_prod_bound y) * (C * S.P.ε * S.X.analytic_at_of_local_condition S.P) + (matrix_list_prod_bound x + matrix_list_prod_bound y) * (C * S.P.ε * S.X.analytic_at_of_local_condition S.P) :=
      add_le_add differential_membership_iff (finrank_and_independence_of_span.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end w_arith.AllDegreesForm_1
