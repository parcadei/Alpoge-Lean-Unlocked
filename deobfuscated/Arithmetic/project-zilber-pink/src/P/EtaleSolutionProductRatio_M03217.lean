import P.PadicComplexValuation_M64480

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.P
open SiegelGeometry Matrix Complex
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison weight_submonoid lifted_complex_coordinate lattice_theta_summand)
variable {g : ℕ}

abbrev ConjugatePeriodLattice (g : ℕ) := Fin g → ℂ
def bounded_correction_condition (F : ConjugatePeriodLattice g → ℂ) : Prop := ∃ C : ℝ, ∀ u : Fin g → ℝ, ‖F fun i => u i‖ ≤ C * Real.exp (C * ‖u‖)
def cont_diff_at_smul_fderiv_apply (Λ : ℕ) (a b : Fin g → ℝ) (F : ConjugatePeriodLattice g → ℂ) (v : invariant_forms_submodule g) : ℂ :=
  ∑' n : Fin g → ℤ, let u : ConjugatePeriodLattice g := fun j => a j + Λ * n j
    F u * ex (u ⬝ᵥ sym v *ᵥ u / 2 + u ⬝ᵥ fun j => (b j : ℂ))
def relation_witness_compatible (M : ℕ) (c : FiniteRelationWitnesses g M) (F : ConjugatePeriodLattice g → ℂ) (v : invariant_forms_submodule g) : ℂ :=
  ex ((∑ j, ((c (.inr j) : ℕ) : ℂ) * (c (.inl j) : ℕ)) / (2 * M ^ 2)) *
    cont_diff_at_smul_fderiv_apply 1 (fun j => -((c (.inr j) : ℕ) : ℝ) / M) (fun j => ((c (.inl j) : ℕ) : ℝ) / M) F v
def EvenAutomorphicFunctionConditions (M : ℕ) (k : Fin g → ℤ) (c : power_series_order_ideal g → ℕ) (F : ConjugatePeriodLattice g → ℂ) (v : invariant_forms_submodule g) : ℂ :=
  cont_diff_at_smul_fderiv_apply (M / 2) (fun j => k j - (c (.inr j) % 2 : ℕ) / M) (fun j => (c (.inl j) % 2 : ℕ) / M) F v
structure AnalyticLinearTransform (μ : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ) : Prop where
  add : ∀ F F', bounded_correction_condition F → bounded_correction_condition F' → ∀ v ∈ weight_submonoid g, μ (F + F') v = μ F v + μ F' v
  smul : ∀ (z : ℂ) F v, μ (z • F) v = z * μ F v
  ana_103 : ∀ F, bounded_correction_condition F → AnalyticOnNhd ℂ (μ F) (weight_submonoid g)
  fderiv_eq_quadratic_integral : ∀ F, bounded_correction_condition F → ∀ v ∈ weight_submonoid g, ∀ Δ, fderiv ℂ (μ F) v Δ = Real.pi * I * μ (fun u => u ⬝ᵥ sym Δ *ᵥ u * F u) v
  gen : ∀ (w : ConjugatePeriodLattice g) (k : ℕ), ∀ v ∈ weight_submonoid g, ∀ x : ℂ, HasDerivAt (fun x => μ (fun u => (u ⬝ᵥ w) ^ k * exp (u ⬝ᵥ x • w)) v)
    (μ (fun u => (u ⬝ᵥ w) ^ (k + 1) * exp (u ⬝ᵥ x • w)) v) x
def eval_product_coeff_relation (i : Option (Fin g)) : Fin g → ℤ := i.elim 0 fun i => Pi.single i 1
variable (M : ℕ)
def adjoint_relation_of_local_coordinates (v : invariant_forms_submodule g) : ℂ := EvenAutomorphicFunctionConditions M 0 0 1 v
def transpose_pair_matrix_mul_self (v : invariant_forms_submodule g) : WittCoordinateLift g := of fun i j => EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some i)) 0 (fun u => u j) v / EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some i)) 0 1 v
def local_number_field_estimate (v : invariant_forms_submodule g) : WittCoordinateLift g := of fun i j => EvenAutomorphicFunctionConditions M 0 0 (fun u => u i * u j) v / adjoint_relation_of_local_coordinates M v
def transfer_derivation_bounds (v : invariant_forms_submodule g) : WittCoordinateLift g := (transpose_pair_matrix_mul_self M v)⁻¹ᵀ * local_number_field_estimate M v * (transpose_pair_matrix_mul_self M v)⁻¹
def eta_100 (k : Fin g → ℤ) (v : invariant_forms_submodule g) : ℂ :=
  log (EvenAutomorphicFunctionConditions M k 0 1 v / ex ((fun j => (k j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (k j : ℂ)) / 2)) / (2 * Real.pi * I)
def exists_bounded_degree_map (v : invariant_forms_submodule g) : invariant_forms_submodule g := fun p => eta_100 M (eval_product_coeff_relation (some p.1.1) + eval_product_coeff_relation (some p.1.2)) v - eta_100 M (eval_product_coeff_relation (some p.1.1)) v -
  eta_100 M (eval_product_coeff_relation (some p.1.2)) v + eta_100 M 0 v
def configuration_permutation_subgroup (v : invariant_forms_submodule g) : upper_half_plane_relation g ℂ := (fromBlocks 1 (sym v) 0 1 : upper_half_plane_relation g ℂ) *
  (fromBlocks 1 0 ((2 * Real.pi * I : ℂ) • local_number_field_estimate M v) 1 : upper_half_plane_relation g ℂ) *
  fromBlocks (transpose_pair_matrix_mul_self M v)⁻¹ 0 0 (transpose_pair_matrix_mul_self M v)ᵀ
def vector_action_mul_apply (p : right_index_finset g) (v : invariant_forms_submodule g) : invariant_forms_submodule g := scalar_tower_polynomial_comparison ((transpose_pair_matrix_mul_self M v)⁻¹ * sym (Pi.single p 1) * (transpose_pair_matrix_mul_self M v)⁻¹ᵀ)
def invariant_form_matrix (v : invariant_forms_submodule g) : Matrix (right_index_finset g) (right_index_finset g) ℂ := of fun p k => (vector_action_mul_apply M p v + fderiv ℂ (exists_bounded_degree_map M) v (vector_action_mul_apply M p v)) k
def invariant_form_period (v : invariant_forms_submodule g) (i : Fin g) (u : ConjugatePeriodLattice g) : ℂ := (u ᵥ* (transpose_pair_matrix_mul_self M v)⁻¹) i
abbrev is_compatible_lie_extension (g M : ℕ) := FiniteRelationWitnesses g M ⊕ FiniteRelationWitnesses g M × Fin g ⊕ (Option (Fin g) × Option (Fin g)) × FiniteRelationWitnesses g M
def normalized_coordinate_ratio : is_compatible_lie_extension g M → invariant_forms_submodule g → ℂ
  | .inl c => fun v => relation_witness_compatible M c 1 v / adjoint_relation_of_local_coordinates M v
  | .inr (.inl (c, i)) => fun v => relation_witness_compatible M c (invariant_form_period M v i) v / adjoint_relation_of_local_coordinates M v
  | .inr (.inr (k, c)) => fun v => adjoint_relation_of_local_coordinates M v / EvenAutomorphicFunctionConditions M (eval_product_coeff_relation k.1 + eval_product_coeff_relation k.2) (fun i => c i) 1 v
def twm_100 (v : invariant_forms_submodule g) (i j : Fin g) (u : ConjugatePeriodLattice g) : ℂ := invariant_form_period M v i u * invariant_form_period M v j u - transfer_derivation_bounds M v i j
def analytic_tensor_entry (v : invariant_forms_submodule g) (i j k : Fin g) (u : ConjugatePeriodLattice g) : ℂ := invariant_form_period M v i u * invariant_form_period M v j u * invariant_form_period M v k u -
  (transfer_derivation_bounds M v i j * invariant_form_period M v k u + transfer_derivation_bounds M v i k * invariant_form_period M v j u + transfer_derivation_bounds M v j k * invariant_form_period M v i u)
def invariant_period_coefficient (v : invariant_forms_submodule g) (i j k l : Fin g) (u : ConjugatePeriodLattice g) : ℂ := twm_100 M v i j u * twm_100 M v k l u -
  (transfer_derivation_bounds M v i k * twm_100 M v j l u + transfer_derivation_bounds M v i l * twm_100 M v j k u + transfer_derivation_bounds M v j k * twm_100 M v i l u + transfer_derivation_bounds M v j l * twm_100 M v i k u) -
  (transfer_derivation_bounds M v i k * transfer_derivation_bounds M v j l + transfer_derivation_bounds M v i l * transfer_derivation_bounds M v j k)
def RationalMatrixFamilyBounds (g M : ℕ) : Prop := exists_ring_maps_with_nilpotent_images 3 (g + 8) ≤ M ∧ 4 ∣ M

def analytic_polynomial_data_condition : Prop := ∀ g, (∀ z : ℂ, bounded_correction_condition fun _ : ConjugatePeriodLattice g => z) ∧ (∀ w : ConjugatePeriodLattice g, bounded_correction_condition (fun u => u ⬝ᵥ w) ∧ bounded_correction_condition fun u => exp (u ⬝ᵥ w)) ∧
  (∀ F F' : ConjugatePeriodLattice g → ℂ, bounded_correction_condition F → bounded_correction_condition F' → bounded_correction_condition (F + F') ∧ bounded_correction_condition (F * F')) ∧ ReductionCompatible g ⊆ weight_submonoid g ∧ IsOpen (ReductionCompatible g) ∧ Convex ℝ (ReductionCompatible g) ∧
  (∀ Λ (a b : Fin g → ℝ), 0 < Λ → AnalyticLinearTransform (cont_diff_at_smul_fderiv_apply Λ a b)) ∧ ∀ M (c : FiniteRelationWitnesses g M) (v : invariant_forms_submodule g), AnalyticLinearTransform (relation_witness_compatible M c) ∧
    relation_witness_compatible M c 1 v = number_field_evaluation_estimate M (sym v) c ∧ ∀ j, relation_witness_compatible M c (fun u => u j) v = lifted_complex_coordinate (sym v) (fun i => ((c i : ℕ) : ℂ) / M) j
def number_field_analytic_bound_criterion : Prop := ∀ g M (k : Fin g → ℤ) (c : power_series_order_ideal g → ℕ), 0 < M → 2 ∣ M → ∃ z : FiniteRelationWitnesses g M → ℂ,
  (∀ d, z d ≠ 0 → ∀ i, (d i : ℕ) % 2 = c i % 2) ∧ ∀ F, bounded_correction_condition F → ∀ v ∈ weight_submonoid g, EvenAutomorphicFunctionConditions M k c F v = ∑ d, z d * relation_witness_compatible M d F v
def specialize_integer_variables (z u : ConjugatePeriodLattice g) : ℂ := exp (u ⬝ᵥ z)
def analytic_polynomial_condition_12 : Prop := ∀ g M (c : Fin 4 → FiniteRelationWitnesses g M), 0 < M → 2 ∣ M → (∀ i, 2 ∣ ∑ r, (c r i : ℕ)) → ∃ z : (Fin 4 → FiniteRelationWitnesses g M) → ℂ,
  ∀ v ∈ weight_submonoid g, ∀ s t : ConjugatePeriodLattice g, relation_witness_compatible M (c 0) (specialize_integer_variables s) v * relation_witness_compatible M (c 1) (specialize_integer_variables t) v * relation_witness_compatible M (c 2) 1 v * relation_witness_compatible M (c 3) 1 v =
    ∑ d, z d * (relation_witness_compatible M (d 0) (specialize_integer_variables ((1 / 2 : ℂ) • (s + t))) v * relation_witness_compatible M (d 1) (specialize_integer_variables ((1 / 2 : ℂ) • (s + t))) v *
      (relation_witness_compatible M (d 2) (specialize_integer_variables ((1 / 2 : ℂ) • (s - t))) v * relation_witness_compatible M (d 3) (specialize_integer_variables ((1 / 2 : ℂ) • (s - t))) v))
def TM : Prop := ∀ g (w w' : invariant_forms_submodule g → ℝ) (f f' : invariant_forms_submodule g → ℂ), (∀ z : ℂ, IsTerm (fun _ : invariant_forms_submodule g => ‖z‖) fun _ => z) ∧
  (∀ i j, IsTerm (fun v : invariant_forms_submodule g => 3 * o153732 g ^ 2 * analytic_jet_coordinates v j j ^ 2) fun v => sym v i j) ∧ (IsTerm w f → ((∀ v ∈ ReductionCompatible g, w v ≤ w' v) → IsTerm w' f) ∧
    (Set.EqOn f f' (ReductionCompatible g) → IsTerm w f') ∧ (IsTerm w' f' → IsTerm (w + w') (f + f') ∧ IsTerm (2 * (w * w')) (f * f')) ∧
    ((∀ v ∈ ReductionCompatible g, w v ≤ 1 / 2) → IsTerm 2 (fun v => (1 + f v)⁻¹) ∧ IsTerm (2 * w) fun v => log (1 + f v))) ∧
  ∀ D : invariant_forms_submodule g → WittCoordinateLift g, (∀ i j, IsTerm (fun _ => 1 / (o153732 g : ℝ)) fun v => D v i j) →
    (∀ v ∈ ReductionCompatible g, (1 + D v).det ≠ 0) ∧ ∀ i j, IsTerm 2 fun v => (1 + D v)⁻¹ i j
def analytic_polynomial_family_condition_2 : Prop := ∀ g Λ (a b : Fin g → ℝ) (l : List (Fin g)), exists_ring_maps_with_nilpotent_images 2 (g + 8) ≤ Λ → (∀ j, |a j| ≤ 3) → l.length ≤ 2 →
  IsTerm (fun v => (l.map fun j => (analytic_jet_coordinates v j j ^ 2)⁻¹).prod / Λ) fun v => cont_diff_at_smul_fderiv_apply Λ a b (fun u => (l.map fun j => u j - a j).prod) v /
    ex ((fun j => (a j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (a j : ℂ)) / 2 + ∑ j, (a j : ℂ) * b j) - if l = [] then 1 else 0
def ratio_multiplier_analytic_polynomial_condition : Prop := ∀ g M, RationalMatrixFamilyBounds g M → (∀ p, IsTerm (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v : invariant_forms_submodule g => exists_bounded_degree_map M v p) ∧
  (∀ i j, IsTerm (fun _ => 4) fun v : invariant_forms_submodule g => (configuration_permutation_subgroup M v * (fromBlocks 1 (-sym (v + exists_bounded_degree_map M v)) 0 1 : upper_half_plane_relation g ℂ)) i j) ∧ ∀ v ∈ ReductionCompatible g,
    (∀ i j c, EvenAutomorphicFunctionConditions M (eval_product_coeff_relation i + eval_product_coeff_relation j) c 1 v ≠ 0) ∧ (transpose_pair_matrix_mul_self M v).det ≠ 0 ∧ (invariant_form_matrix M v).det ≠ 0 ∧
    (∀ p, ex (v p + exists_bounded_degree_map M v p) = EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some p.1.1) + eval_product_coeff_relation (some p.1.2)) 0 1 v * adjoint_relation_of_local_coordinates M v /
      (EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some p.1.1)) 0 1 v * EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some p.1.2)) 0 1 v))
def analytic_extension_condition_7 : Prop := analytic_polynomial_data_condition → TM → analytic_polynomial_family_condition_2 → ratio_multiplier_analytic_polynomial_condition
def normalized_witness_ratio_conditions : Prop := ∀ g M, RationalMatrixFamilyBounds g M → ∀ (c : FiniteRelationWitnesses g M) i j k l, PadicComplexValuation (normalized_coordinate_ratio M) 90 (fun v => relation_witness_compatible M c (twm_100 M v i j) v / adjoint_relation_of_local_coordinates M v) ∧
  PadicComplexValuation (normalized_coordinate_ratio M) 90 (fun v => relation_witness_compatible M c (analytic_tensor_entry M v i j k) v / adjoint_relation_of_local_coordinates M v) ∧ PadicComplexValuation (normalized_coordinate_ratio M) 90 fun v => relation_witness_compatible M c (invariant_period_coefficient M v i j k l) v / adjoint_relation_of_local_coordinates M v
def analytic_growth_condition_22 : Prop := analytic_polynomial_data_condition → number_field_analytic_bound_criterion → analytic_polynomial_condition_12 → ratio_multiplier_analytic_polynomial_condition → normalized_witness_ratio_conditions
def coordinate_ratio_analyticity_and_matrix_ode : Prop := ∀ g M, RationalMatrixFamilyBounds g M → (∀ a, AnalyticOnNhd ℂ (normalized_coordinate_ratio M a) (ReductionCompatible g)) ∧ ∀ p : right_index_finset g,
  (∀ a, PadicComplexValuation (normalized_coordinate_ratio M) 200 fun v => fderiv ℂ (normalized_coordinate_ratio M a) v (vector_action_mul_apply M p v)) ∧ (∀ k, PadicComplexValuation (normalized_coordinate_ratio M) 200 fun v => invariant_form_matrix M v p k) ∧
  ∃ Ω : invariant_forms_submodule g → upper_half_plane_relation g ℂ, (∀ i j, PadicComplexValuation (normalized_coordinate_ratio M) 200 fun v => Ω v i j) ∧
    ∀ v ∈ ReductionCompatible g, ∀ i j, fderiv ℂ (fun u => configuration_permutation_subgroup M u i j) v (vector_action_mul_apply M p v) = (configuration_permutation_subgroup M v * Ω v) i j
def analytic_polynomial_bound_of_conditions : Prop := analytic_polynomial_data_condition → number_field_analytic_bound_criterion → ratio_multiplier_analytic_polynomial_condition → normalized_witness_ratio_conditions → coordinate_ratio_analyticity_and_matrix_ode
def exists_bounded_relation_for_ratio_and_exp : Prop := ∀ g M b, Num_100 g M b → ∀ f f' : invariant_forms_submodule g → ℂ, PadicComplexValuation (normalized_coordinate_ratio M) b f → PadicComplexValuation (normalized_coordinate_ratio M) b f' → (∀ v ∈ ReductionCompatible g, f' v ≠ 0) →
  ∃ P : MvPolynomial (Option (right_index_finset g)) ℂ, P ≠ 0 ∧ P.totalDegree ≤ E 1 b ∧
    ∀ v ∈ ReductionCompatible g, MvPolynomial.eval (fun o => o.elim (f v / f' v) fun p => ex (v p + exists_bounded_degree_map M v p)) P = 0
def analytic_mv_polynomial_condition_1 : Prop := analytic_polynomial_data_condition → number_field_analytic_bound_criterion → ratio_multiplier_analytic_polynomial_condition → exists_bounded_relation_for_ratio_and_exp
def number_field_bound_of_analytic_polynomial_bound : Prop := analytic_polynomial_data_condition → ratio_multiplier_analytic_polynomial_condition → coordinate_ratio_analyticity_and_matrix_ode → exists_bounded_relation_for_ratio_and_exp → number_field_analytic_bound

end PolynomialMatrix_4.P
