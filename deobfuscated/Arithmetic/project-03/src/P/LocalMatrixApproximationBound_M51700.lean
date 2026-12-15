import P.UniformLocalApproximationCondition_M62012

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.ConstantFamily_1
open Ari_102 Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

theorem finite_measure_submodule_bound : finite_measure_extension := by
  intro h_arg_2244 h_arg_8276 boolean_fiber_count
  intro ι _ _ dep C₀ S hε t h z T θ hT
  have hτ := PolynomialMeasure_5.differential_height_eliminant hT
  have wide : (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * 1 ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ with h_loc_10794
  have below := S.compact_control_bound h z T θ
  have h_le_5795 := PolynomialMeasure_5.weighted_subobject_mono S t (PolynomialMeasure_5.weighted_elimination_submodule_mono S z T (show θ' ≤ θ by linarith))
  have exi_200 := Con_101.symm_rel_triangle (S.exists_compact_nonvanishing_control_1 t (S.weighted_threshold_event z T θ)) (S.subobject_of_weighted_submodule t (S.weighted_elimination_submodule z T θ')) (S.subobject_of_weighted_submodule t (S.weighted_elimination_submodule z T θ))
  rw [Con_101.controlled_product_with_indicator_comm _ (S.subobject_of_weighted_submodule t (S.weighted_elimination_submodule z T θ')), Con_101.relative_value_eq_sub_of_le below, Con_101.relative_value_eq_sub_of_le h_le_5795] at exi_200
  simp only [val_eq_ratio_multiplier, PolynomialMeasure_5.valuation_multiplier_product, PolynomialMeasure_5.finrank_weighted_elimination_submodule] at exi_200
  have len := (abs_le.1 (h_arg_2244 dep C₀ S hε t h _ (S.chart_value_bounds z T θ).1 (S.chart_value_bounds z T θ).2)).2
  have thr_101 := S.exists_bounded_relation_multiplier z T θ
  have flat := (abs_le.1 (PolynomialMeasure_5.measure_error_le S (fun β => exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T) β)
    (θ + Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ))).2
  have cut := (PolynomialMeasure_5.linear_forms_mono S _ (c := θ + Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (h_arg_8276 dep S _ θ' hτ)
  have low := PolynomialMeasure_5.linear_forms_le_of_general_position h hτ θ'
  have high := boolean_fiber_count dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : pairing_growth_constant (o097893 dep) C₀ * S.P.ε * S.X.analytic_at_of_local_condition S.P = real_growth_constant (o097893 dep) C₀ * S.P.ε * S.X.analytic_at_of_local_condition S.P +
      20 * (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * S.P.ε * S.X.analytic_at_of_local_condition S.P + fueter_polya_bound (o097893 dep) * S.P.ε * S.X.analytic_at_of_local_condition S.P +
      fueter_polya_threshold (o097893 dep) C₀ * S.P.ε * S.X.analytic_at_of_local_condition S.P + 2 * (2 * |C₀| * S.P.ε * S.X.analytic_at_of_local_condition S.P) := by
    simp only [pairing_growth_constant, o097893]; ring
  show _ ≤ pairing_growth_constant (o097893 dep) C₀ * S.P.ε * S.X.analytic_at_of_local_condition S.P
  rw [split]
  linarith

theorem finite_measure_submodule_estimate_1 : finite_measure_bound_2 := by
  intro h_arg_2244 h_arg_4805 boolean_fiber_count
  intro ι _ _ dep C₀ S hε t h ω γ hω mat_110
  have hτ : PolynomialMeasure_5.DifferentialHeightData fun β : PolynomialElimination_2.RelationTerm dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, mat_110.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * 1 ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨mat_110.choose⟩)
  show _ ≤ real_growth_factor (o097893 dep) C₀ * S.P.ε * S.X.analytic_at_of_local_condition S.P
  rw [Con_101.controlled_product_with_indicator_comm, Con_101.relative_value_eq_sub_of_le (S.weighted_compact_control_bound h ω γ), val_eq_ratio_multiplier, val_eq_ratio_multiplier, PolynomialMeasure_5.valuation_multiplier_product]
  have len := (abs_le.1 (h_arg_2244 dep C₀ S hε t h _ (S.weighted_measure_bounds ω γ).1 (S.weighted_measure_bounds ω γ).2)).2
  have thr_101 := S.exists_weighted_ratio_multiplier ω γ
  have flat := (abs_le.1 (PolynomialMeasure_5.measure_error_le S (fun β => ω β.1.1) (γ - 1))).1
  have exists_int_of_linear_tests := (abs_le.1 (h_arg_4805 dep C₀ S hε t h)).1
  have dim := mul_le_mul_of_nonneg_right (PolynomialMeasure_5.card_le_sum_embedding_bounds S ω γ) (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one (S.one_le_valuation_of_integral_ratios t))
  have high := boolean_fiber_count dep C₀ S t h _ γ (γ - 1) hτ (by linarith)
  rw [val_eq_ratio_multiplier] at dim
  have split : real_growth_factor (o097893 dep) C₀ * S.P.ε * S.X.analytic_at_of_local_condition S.P = real_growth_constant (o097893 dep) C₀ * S.P.ε * S.X.analytic_at_of_local_condition S.P +
      20 * (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * S.P.ε * S.X.analytic_at_of_local_condition S.P + fueter_polya_bound_1 (o097893 dep) C₀ * S.P.ε * S.X.analytic_at_of_local_condition S.P +
      fueter_polya_threshold (o097893 dep) C₀ * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
    simp only [real_growth_factor, o097893]; ring
  rw [split]
  linarith

section h_arg_2604
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem card_polynomial_relation_witnesses (S : LocalMatrixApproximation dep) :
    Module.finrank (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N) = Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
theorem relation_witness_card_pos (S : LocalMatrixApproximation dep) : 0 < Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [PolynomialElimination_2.weighted_span_value] using S.period_index_pos⟩⟩
theorem exists_nearby_subspace (S : LocalMatrixApproximation dep) (b b' : Submodule (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N)) :
    0 ≤ subspace_distance_3 b b' ∧ subspace_distance_3 b b' ≤ Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (preserves_product_and_polynomial S.p) b' : ℝ) ≤ Module.finrank (preserves_product_and_polynomial S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (preserves_product_and_polynomial S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq (card_polynomial_relation_witnesses S))
  rw [subspace_distance_3]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (preserves_product_and_polynomial S.p) b')]
theorem analytic_multiplier_difference (S : LocalMatrixApproximation dep) (t : PolynomialElimination_2.RelationTerm dep → ℕ)
    (b b' : Submodule (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N)) {e : ℝ}
    (total : |Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) * eta_100 (S.one_le_valuation_of_integral_ratios t) - S.X.analytic_at_of_local_condition S.P| ≤ e) :
    |subspace_distance_3 b b' * eta_100 (S.one_le_valuation_of_integral_ratios t) -
      S.X.analytic_at_of_local_condition S.P * (subspace_distance_3 b b' / Module.finrank (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) := Nat.cast_pos.2 (relation_witness_card_pos S)
  obtain ⟨low, high⟩ := exists_nearby_subspace S b b'
  have factor : subspace_distance_3 b b' * eta_100 (S.one_le_valuation_of_integral_ratios t) - S.X.analytic_at_of_local_condition S.P * (subspace_distance_3 b b' / Fintype.card (FiniteRelationWitnesses S.p dep S.P.N)) =
      subspace_distance_3 b b' / Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) *
        (Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) * eta_100 (S.one_le_valuation_of_integral_ratios t) - S.X.analytic_at_of_local_condition S.P) := by
    field_simp
  rw [card_polynomial_relation_witnesses S, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
theorem local_matrix_approximation_bound (S : LocalMatrixApproximation dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.analytic_at_of_local_condition S.P ≤ C' * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  gcongr
  exacts [S.analytic_parameter_pos.le, S.ok.ε_pos.le]

theorem elimination_height_bound_1 (h_arg_11840 : pair_compatibility) (h_arg_8769 : fractional_transform_condition) (dep : ι → ℕ) (C₀ : ℝ) (S : LocalMatrixApproximation dep) (hS : S.P.ε ≤ 1)
    (t : PolynomialElimination_2.RelationTerm dep → ℕ) (ht : S.GeneralPosition_1 t C₀) (Z : S.Ω.Sub Unit)
    (b : Submodule (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N)) (pair : S.Pair Z b) :
    (S.X.Pol_101 S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      Con_101.is_term_conditional_prod (S.exists_compact_nonvanishing_control_1 t Z) (S.subobject_of_weighted_submodule t b) ≤ max (pairing_growth_constant (o097893 dep) C₀) (real_growth_factor (o097893 dep) C₀) * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.chart_value_bounds z T θ, (h_arg_11840 dep C₀ S hS t ht z T θ hT).trans (local_matrix_approximation_bound S (le_max_left _ _))⟩
  · exact ⟨S.weighted_measure_bounds ω γ, (h_arg_8769 dep C₀ S hS t ht ω γ h₁ h₂).trans (local_matrix_approximation_bound S (le_max_right _ _))⟩
end h_arg_2604

theorem finite_measure_submodule_estimate : finite_measure_compatibility := by
  intro h_arg_6977 h_arg_11840 h_arg_8769 h_arg_2244 h_arg_4805
  intro ι _ _ dep S hS α Z b x y hx hy
  have hD : pairing_bound_1 (o097893 dep) = 6 * max (max (max (pairing_growth_constant (o097893 dep) (annihilate_creation_prod_of_vanish (o097893 dep))) (real_growth_factor (o097893 dep) (annihilate_creation_prod_of_vanish (o097893 dep))))
      (real_growth_constant (o097893 dep) (annihilate_creation_prod_of_vanish (o097893 dep)))) (fueter_polya_bound_1 (o097893 dep) (annihilate_creation_prod_of_vanish (o097893 dep))) := rfl
  show _ ≤ pairing_bound_1 (o097893 dep) * (matrix_list_prod_bound x + matrix_list_prod_bound y) * S.P.ε * S.X.analytic_at_of_local_condition S.P
  rw [hD]
  set C := max (max (max (pairing_growth_constant (o097893 dep) (annihilate_creation_prod_of_vanish (o097893 dep))) (real_growth_factor (o097893 dep) (annihilate_creation_prod_of_vanish (o097893 dep))))
      (real_growth_constant (o097893 dep) (annihilate_creation_prod_of_vanish (o097893 dep)))) (fueter_polya_bound_1 (o097893 dep) (annihilate_creation_prod_of_vanish (o097893 dep))) with hC
  obtain ⟨t, ht⟩ := h_arg_6977 dep S hS
  have derivation_minor_term : ∀ a, S.Pair (Z a) (b a) → (S.X.Pol_101 S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      Con_101.is_term_conditional_prod (S.exists_compact_nonvanishing_control_1 t (Z a)) (S.subobject_of_weighted_submodule t (b a)) ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P := fun a pa =>
    have hp := elimination_height_bound_1 h_arg_11840 h_arg_8769 dep _ S hS t ht _ _ pa
    ⟨hp.1, hp.2.trans (local_matrix_approximation_bound S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have auxiliary_scale_bounds_1 : ∀ Z', S.X.Pol_101 S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |eta_100 (S.exists_compact_nonvanishing_control_1 t Z') - (eta_100 Z' - eta_100 (S.X.Pol_101 S.P))| ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P := fun Z' h₁ h₂ =>
    (h_arg_2244 dep _ S hS t ht Z' h₁ h₂).trans (local_matrix_approximation_bound S (le_max_of_le_left (le_max_right _ _)))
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

end w_arith.E.ConstantFamily_1
