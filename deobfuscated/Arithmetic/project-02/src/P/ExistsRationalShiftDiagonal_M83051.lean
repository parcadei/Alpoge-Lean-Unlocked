import P.ResidueCongrMul_M50120

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

noncomputable def element_cartier_divisor (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (x : F) :
    CartierDivisor k F :=
  CartierDivisor.witt_vector_of_family fun P : Place_1 k F => max 0 (-(P.valuation_pow_degree_le_of_total_degree_le x))

noncomputable def place_function_submodule (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (Place_1 k F → F) :=
  Submodule.span k {α | {P : Place_1 k F | ¬ P.finrank_le_sum_local_contributions 0 (α P)}.Finite}

noncomputable def divisor_section_space {k F : Type} [Field k] [Field F] [Algebra k F] (E : CartierDivisor k F) :
    Submodule k (Place_1 k F → F) :=
  Submodule.span k {α | ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (-(E P)) (α P)}

noncomputable def exists_rational_shift_diagonal (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (Place_1 k F → F) :=
  LinearMap.range (LinearMap.pi fun _ : Place_1 k F => (LinearMap.id : F →ₗ[k] F))

abbrev divisor_section_space_1 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : CartierDivisor k F) : Type :=
  ↥(place_function_submodule k F) ⧸ Submodule.comap (place_function_submodule k F).subtype (divisor_section_space E ⊔ exists_rational_shift_diagonal k F)

noncomputable def divisor_degree (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : CartierDivisor k F) : ℕ :=
  Module.finrank k (divisor_section_space_1 k E)

def endomorphism_condition_1 {k V : Type} [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V) : Prop :=
  ∃ n : ℕ, FiniteDimensional k (LinearMap.range (φ ^ n))

noncomputable def endomorphism_scalar {k V : Type} [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V) : k :=
  if h : endomorphism_condition_1 φ then
    LinearMap.trace k _ (φ.restrict (p := LinearMap.range (φ ^ Nat.find h))
      (q := LinearMap.range (φ ^ Nat.find h)) (fun x hx => by
        obtain ⟨y, rfl⟩ := hx
        exact ⟨φ y, by rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]⟩))
  else 0

noncomputable def projected_endomorphism_scalar {k V : Type} [Field k] [AddCommGroup V] [Module k V] (π f g : V →ₗ[k] V) : k :=
  endomorphism_scalar (π ∘ₗ f ∘ₗ π ∘ₗ g - π ∘ₗ g ∘ₗ π ∘ₗ f)

def nonconstant_transcendental_and_finite_extension : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) →
    Transcendental k x ∧ FiniteDimensional (IntermediateField.adjoin k {x}) F

def valuation_field_condition_2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (P : Place_1 k F),
  IsDiscreteValuationRing P.R

def valuation_restriction_condition_8 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) → ∃ P : Place_1 k F, 0 < P.valuation_pow_degree_le_of_total_degree_le x

def distinct_places_order_separation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (P Q : Place_1 k F),
  P ≠ Q → ∃ z : F, z ≠ 0 ∧ 0 < P.valuation_pow_degree_le_of_total_degree_le z ∧ Q.valuation_pow_degree_le_of_total_degree_le z ≤ 0

def valuation_condition_on_intermediate_fields : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (S : Finset (Place_1 k F)) (P : Place_1 k F), P ∈ S →
    ∃ u : F, u ≠ 0 ∧ 0 < P.valuation_pow_degree_le_of_total_degree_le u ∧ ∀ Q ∈ S, Q ≠ P → Q.valuation_pow_degree_le_of_total_degree_le u < 0

def valuation_descent_property_2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (x : F)
  (S : Finset (Place_1 k F)), (∀ c : k, x ≠ algebraMap k F c) →
    ∑ P ∈ S, max 0 (P.valuation_pow_degree_le_of_total_degree_le x) ≤ (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)

def valued_field_condition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (A B : CartierDivisor k F), A ≤ B →
    (Module.finrank k (galois_double_theta_translate k B) : ℤ) ≤ Module.finrank k (galois_double_theta_translate k A) + (B - A).finrank_adjoin_le_card_of_galois_labels

def valuation_lifting_property_2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) → ∃ c : ℤ, ∀ r : ℕ,
    (r : ℤ) * Module.finrank (IntermediateField.adjoin k {x}) F - c ≤
      Module.finrank k (galois_double_theta_translate k ((r : ℤ) • element_cartier_divisor k x))

def valued_field_comparison_2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F],
  ∃ γ : ℤ, ∀ E : CartierDivisor k F, E.finrank_adjoin_le_card_of_galois_labels + 1 - γ ≤ Module.finrank k (galois_double_theta_translate k E)

def divisor_space_finrank_difference_formula : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (A B : CartierDivisor k F), A ≤ B → FiniteDimensional k (divisor_section_space_1 k A) →
    FiniteDimensional k (divisor_section_space_1 k B) ∧ (divisor_degree k A : ℤ) - divisor_degree k B =
      (B - A).finrank_adjoin_le_card_of_galois_labels - ((Module.finrank k (galois_double_theta_translate k B) : ℤ) - Module.finrank k (galois_double_theta_translate k A))

def divisor_riemann_roch_formula : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F],
  ∃ γ : ℤ, ∀ E : CartierDivisor k F, FiniteDimensional k (divisor_section_space_1 k E) ∧
    (Module.finrank k (galois_double_theta_translate k E) : ℤ) - divisor_degree k E = E.finrank_adjoin_le_card_of_galois_labels + 1 - γ

def place_functional_mul_representation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (lam mu : (Place_1 k F → F) →ₗ[k] k) (E E' : CartierDivisor k F),
    (∀ α ∈ divisor_section_space E ⊔ exists_rational_shift_diagonal k F, lam α = 0) → (∀ α ∈ divisor_section_space E' ⊔ exists_rational_shift_diagonal k F, mu α = 0) →
    (∃ α ∈ place_function_submodule k F, lam α ≠ 0) → ∃ f : F, ∀ α ∈ place_function_submodule k F, mu α = lam (fun P => f * α P)

def valuation_subfield_condition_1 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (Φ : Frame k F),
  ∃ lam : (Place_1 k F → F) →ₗ[k] k,
    (∀ α ∈ place_function_submodule k F, ∀ S : Finset (Place_1 k F), (∀ P ∉ S, P.finrank_le_sum_local_contributions (-(Φ.K P)) (α P)) →
      lam α = ∑ P ∈ S, Φ.exists_residue_specialization P (α P)) ∧ ∀ α ∈ exists_rational_shift_diagonal k F, lam α = 0

def divisor_degree_eq_complement_finrank : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (E : CartierDivisor k F), divisor_degree k E = Module.finrank k (galois_double_theta_translate k (Φ.K - E))

def valuation_compatibility_property : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F), Module.finrank k (differential_submodule k F) = Module.finrank k (galois_double_theta_translate k Φ.K)

def finite_support_frame_derivative_orders : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (Φ : Frame k F),
  (Function.support fun P : Place_1 k F => -(P.valuation_pow_degree_le_of_total_degree_le (Φ.D P.exists_bounded_homogeneous_reduction))).Finite

def derivation_place_order_shift : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place_1 k F) (a : Derivation ℤ F F) (b : Derivation ℤ k k),
    (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    ∃ c : ℤ, ∀ f : F, P.finrank_le_sum_local_contributions 0 f → P.finrank_le_sum_local_contributions (-c) (a f)

def valuation_base_change_property : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], IsCurveFunctionField k (RatFunc k)

def valuation_compatibility_3 : Prop := ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V)
  (W : Submodule k V) (n : ℕ) (h : ∀ v ∈ W, φ v ∈ W), FiniteDimensional k W →
    (∀ v, (φ ^ n) v ∈ W) → endomorphism_condition_1 φ ∧ endomorphism_scalar φ = LinearMap.trace k W (φ.restrict h)

def projected_endomorphism_scalar_vanishes : Prop := ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
  (A B : Submodule k V) (π f g : V →ₗ[k] V), (∀ v, π v ∈ A) → (∀ v ∈ A, π v = v) →
    FiniteDimensional k ↥(A ⊓ B) → FiniteDimensional k (V ⧸ (A ⊔ B)) →
    (∀ v ∈ B, f v ∈ B) → (∀ v ∈ B, g v ∈ B) → f ∘ₗ g = g ∘ₗ f →
    (∃ W : Submodule k V, FiniteDimensional k W ∧ ∀ a ∈ A, f a ∈ A ⊔ W) →
    (∃ W : Submodule k V, FiniteDimensional k W ∧ ∀ a ∈ A, g a ∈ A ⊔ W) →
    endomorphism_condition_1 (π ∘ₗ f ∘ₗ π ∘ₗ g - π ∘ₗ g ∘ₗ π ∘ₗ f) ∧ projected_endomorphism_scalar π f g = 0

def projected_mul_scalar_residue_formula : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (P : Place_1 k F) (f g : F) (π : F →ₗ[k] F), (∀ v, π v ∈ P.R) → (∀ v ∈ P.R, π v = v) →
    endomorphism_condition_1 (π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) ∧
    projected_endomorphism_scalar π (LinearMap.mulLeft k f) (LinearMap.mulLeft k g) = Φ.exists_residue_specialization P (f * Φ.D g)

def valuation_field_condition_19 : Prop := nonconstant_transcendental_and_finite_extension

def valuation_extension_condition_67 : Prop := intermediate_polynomial_condition_1

def valuation_field_condition_30 : Prop := subfield_polynomial_condition_2

def valuation_ring_condition_4 : Prop := valuation_base_change_property

def valuation_integrality_condition_24 : Prop := nonconstant_transcendental_and_finite_extension → valuation_field_condition_2

def valuation_restriction_condition_73 : Prop := valuation_field_condition_2 → intermediate_field_polynomial_condition_52 ∧ place_level_closed_under_add ∧ place_order_of_nonzero_constant_eq_zero ∧ intermediate_field_polynomial_principle ∧ polynomial_extension_condition_13

def valued_extension_integrality_condition : Prop := valuation_field_condition_2 → nonconstant_transcendental_and_finite_extension → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → intermediate_polynomial_condition_4

def valuation_restriction_property_2 : Prop := valuation_field_condition_2 → nonconstant_transcendental_and_finite_extension → intermediate_field_polynomial_condition_52 → intermediate_field_polynomial_principle → valuation_restriction_condition_8

def intermediate_field_valuation_condition_51 : Prop := valuation_restriction_condition_8 → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → curve_function_field_infinite_places

def valued_extension_condition_8 : Prop := valuation_field_condition_2 → intermediate_field_polynomial_condition_52 → intermediate_field_polynomial_principle → distinct_places_order_separation

def valuation_field_extension_condition_3 : Prop := distinct_places_order_separation → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → valuation_condition_on_intermediate_fields

def valuation_field_condition_3 : Prop := valuation_condition_on_intermediate_fields → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → polynomial_extension_condition_13 → intermediate_polynomial_condition

def valuation_residue_condition_4 : Prop := intermediate_polynomial_condition → nonconstant_transcendental_and_finite_extension → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → polynomial_extension_condition_13 → intermediate_polynomial_condition_4 →
  valuation_descent_property_2

def valuation_index_condition : Prop := valuation_descent_property_2 → intermediate_field_polynomial_condition_52 → place_order_of_nonzero_constant_eq_zero → finite_place_support

def valuation_field_condition_21 : Prop := valuation_restriction_condition_8 → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → constant_of_place_condition

def intermediate_field_valuation_hypothesis_3 : Prop := intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_property

def intermediate_valuation_condition_30 : Prop := intermediate_field_polynomial_property → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → polynomial_extension_condition_13 → intermediate_polynomial_condition_4 → constant_of_place_condition →
  polynomial_extension_condition_10 ∧ valued_field_condition

def valuation_extension_condition_174 : Prop := nonconstant_transcendental_and_finite_extension → intermediate_field_polynomial_property → polynomial_extension_condition_10 → valued_field_condition → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → finite_place_support →
  intermediate_polynomial_condition → valuation_lifting_property_2

def valuation_extension_condition_28 : Prop := valuation_lifting_property_2 → valuation_descent_property_2 → polynomial_extension_condition_10 → valued_field_condition → nonconstant_transcendental_and_finite_extension → finite_place_support → intermediate_field_polynomial_condition_52 → intermediate_field_polynomial_condition_13

def intermediate_field_valuation_condition_63 : Prop := intermediate_field_polynomial_condition_13 → finite_place_support → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → principal_divisor_degree_eq_zero

def valuation_extension_condition_52 : Prop := valuation_lifting_property_2 → intermediate_field_polynomial_condition_13 → principal_divisor_degree_eq_zero → polynomial_extension_condition_10 → valued_field_condition → intermediate_field_polynomial_property → finite_place_support → intermediate_field_polynomial_condition_52 → place_level_closed_under_add →
  place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → intermediate_polynomial_condition → valued_field_comparison_2

def valuation_extension_condition_188 : Prop := intermediate_polynomial_condition → polynomial_extension_condition_10 → valued_field_condition → intermediate_field_polynomial_property → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle →
  polynomial_extension_condition_13 → intermediate_polynomial_condition_4 → divisor_space_finrank_difference_formula

def valuation_dimension_hypothesis : Prop := divisor_space_finrank_difference_formula → valued_field_comparison_2 → polynomial_extension_condition_10 → valued_field_condition → principal_divisor_degree_eq_zero → intermediate_field_polynomial_property → intermediate_polynomial_condition → intermediate_field_polynomial_condition_52 → place_level_closed_under_add →
  place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → intermediate_polynomial_condition_4 → polynomial_extension_condition_13 → divisor_riemann_roch_formula

def valuation_specialization_condition_13 : Prop := divisor_riemann_roch_formula → polynomial_extension_condition_10 → valued_field_condition → intermediate_field_polynomial_property → principal_divisor_degree_eq_zero → finite_place_support → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero →
  intermediate_field_polynomial_principle → place_functional_mul_representation

def valuation_field_condition_9 : Prop := intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → intermediate_polynomial_condition_4 → polynomial_extension_condition_13 → interpolation_intermediate_polynomial_condition ∧ polynomial_condition_over_intermediate_field

def intermediate_field_valuation_hypothesis_4 : Prop := interpolation_intermediate_polynomial_condition → polynomial_condition_over_intermediate_field → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → intermediate_polynomial_condition_4 → field_polynomial_condition_3

def valuation_uniformizer_condition_1 : Prop := valuation_field_condition_2 → distinct_places_order_separation → valuation_restriction_condition_8 → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → nonconstant_transcendental_and_finite_extension → integral_closure_iff_place_condition

def intermediate_valuation_condition_57 : Prop := nonconstant_transcendental_and_finite_extension → intermediate_polynomial_condition_1 → subfield_polynomial_condition_2 → frame_nonempty_of_pos

def intermediate_valuation_condition_62 : Prop := nonconstant_transcendental_and_finite_extension → intermediate_polynomial_condition_1 → interpolation_polynomial_extension_condition

def intermediate_field_valuation_condition_15 : Prop := integral_closure_iff_place_condition → nonconstant_transcendental_and_finite_extension → frame_nonempty_of_pos → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → intermediate_polynomial_condition_4 →
  distinct_places_order_separation → derivation_place_order_shift

def valuation_basis_condition_2 : Prop := derivation_place_order_shift → interpolation_intermediate_polynomial_condition → polynomial_condition_over_intermediate_field → field_polynomial_condition_3 → frame_nonempty_of_pos → interpolation_polynomial_extension_condition → intermediate_field_polynomial_condition_52 →
  place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → intermediate_polynomial_condition_4 → extension_polynomial_criterion

def valuation_extension_property_35 : Prop := finite_place_support → intermediate_field_polynomial_condition_13 → extension_polynomial_criterion → field_polynomial_condition_3 → interpolation_polynomial_extension_condition → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle →
  polynomial_extension_condition_13 → finite_support_frame_derivative_orders

def valuation_span_condition : Prop := extension_polynomial_criterion → field_polynomial_condition_3 → interpolation_polynomial_extension_condition → intermediate_field_polynomial_condition_52 → polynomial_extension_condition_13 → finite_support_frame_derivative_orders → frame_nonempty_of_pos → place_level_closed_under_add →
  place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → interpolation_polynomial_descent_condition

def valuation_extension_property_26 : Prop := field_polynomial_condition_3 → polynomial_condition_over_intermediate_field → interpolation_intermediate_polynomial_condition → extension_polynomial_criterion → interpolation_polynomial_extension_condition → frame_nonempty_of_pos → intermediate_field_polynomial_condition_52 →
  place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → intermediate_polynomial_condition_4 → residue_coeff_independent_of_uniformizer

def valuation_extension_condition_178 : Prop := interpolation_polynomial_extension_condition → polynomial_extension_condition_31

def valuation_dimension_condition_1 : Prop := field_polynomial_condition_3 → interpolation_intermediate_polynomial_condition → polynomial_condition_over_intermediate_field → residue_coeff_independent_of_uniformizer → interpolation_polynomial_descent_condition → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero →
  intermediate_field_polynomial_principle → intermediate_polynomial_condition_4 → polynomial_extension_condition_13 → polynomial_descent_condition_1 ∧ polynomial_condition_over_intermediate_fields ∧ polynomial_extension_condition_7

def valuation_descent_condition_31 : Prop := field_polynomial_condition_3 → interpolation_intermediate_polynomial_condition → extension_polynomial_criterion → residue_coeff_independent_of_uniformizer → interpolation_polynomial_extension_condition → intermediate_field_polynomial_condition_52 → polynomial_extension_condition_13 → place_level_closed_under_add →
  place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → polynomial_generator_bound_1

def core_hypothesis_1 : Prop := valuation_compatibility_3

def valuation_extension_condition_112 : Prop := valuation_compatibility_3 → projected_endomorphism_scalar_vanishes

def intermediate_field_valuation_condition_29 : Prop := valuation_compatibility_3 → field_polynomial_condition_3 → interpolation_intermediate_polynomial_condition → polynomial_condition_over_intermediate_field → extension_polynomial_criterion → interpolation_polynomial_extension_condition → intermediate_field_polynomial_condition_52 →
  place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → intermediate_polynomial_condition_4 → polynomial_extension_condition_13 → projected_mul_scalar_residue_formula

def valuation_extension_condition_126 : Prop := projected_endomorphism_scalar_vanishes → projected_mul_scalar_residue_formula → valuation_compatibility_3 → divisor_riemann_roch_formula → constant_of_place_condition → intermediate_field_polynomial_property → polynomial_extension_condition_10 → intermediate_field_polynomial_condition_52 →
  place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → polynomial_extension_condition_13 → intermediate_polynomial_condition → polynomial_extension_condition_31 → finite_support_and_sum_residues_eq_zero

def place_extension_condition_7 : Prop := finite_support_and_sum_residues_eq_zero → polynomial_descent_condition_1 → polynomial_condition_over_intermediate_fields → finite_support_frame_derivative_orders → interpolation_polynomial_descent_condition → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle →
  valuation_subfield_condition_1

def valuation_extension_hypothesis_12 : Prop := place_functional_mul_representation → valuation_subfield_condition_1 → divisor_riemann_roch_formula → polynomial_descent_condition_1 → polynomial_condition_over_intermediate_fields → polynomial_extension_condition_7 → interpolation_polynomial_descent_condition → intermediate_field_polynomial_property →
  intermediate_polynomial_condition → interpolation_intermediate_polynomial_condition → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → polynomial_extension_condition_13 → intermediate_polynomial_condition_4 → dedekind_arithmetic_condition

def place_extension_condition : Prop := dedekind_arithmetic_condition → divisor_riemann_roch_formula → valuation_subfield_condition_1 → intermediate_field_polynomial_property → polynomial_extension_condition_10 → polynomial_descent_condition_1 → polynomial_condition_over_intermediate_fields → polynomial_extension_condition_7 → interpolation_polynomial_descent_condition →
  intermediate_polynomial_condition → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → polynomial_extension_condition_13 → divisor_degree_eq_complement_finrank

def valuation_extension_hypothesis_6 : Prop := frame_nonempty_of_pos → interpolation_polynomial_extension_condition → interpolation_polynomial_descent_condition → intermediate_field_polynomial_property → finite_support_frame_derivative_orders → extension_polynomial_criterion → intermediate_field_polynomial_condition_52 → place_level_closed_under_add →
  place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → polynomial_extension_condition_13 → valuation_compatibility_property

def valuation_descent_property_1 : Prop := divisor_riemann_roch_formula → divisor_degree_eq_complement_finrank → valuation_compatibility_property → constant_of_place_condition → intermediate_field_polynomial_property → polynomial_extension_condition_10 → place_order_of_nonzero_constant_eq_zero →
  simple_extension_condition

def valuation_comparison_property_2 : Prop := simple_extension_condition → constant_of_place_condition → intermediate_field_polynomial_property → polynomial_extension_condition_10 → place_order_of_nonzero_constant_eq_zero → polynomial_shift_condition

def valuation_restriction_condition_12 : Prop := principal_divisor_degree_eq_zero → finite_place_support → intermediate_field_polynomial_property → intermediate_field_polynomial_condition_52 → divisor_space_eq_bot_of_neg

def valuation_subextension_criterion : Prop := simple_extension_condition → polynomial_shift_condition → divisor_space_eq_bot_of_neg → polynomial_extension_condition_10 → valued_field_condition → intermediate_field_polynomial_property → principal_divisor_degree_eq_zero → finite_place_support → intermediate_field_polynomial_condition_52 →
  frame_nonempty_of_pos → curve_function_field_infinite_places → riemann_roch_large_degree_formula ∧ riemann_roch_dim_drop_of_degree_ge_twice_genus ∧ intermediate_polynomial_condition_48

def valued_subfield_condition_15 : Prop := simple_extension_condition → riemann_roch_large_degree_formula → intermediate_polynomial_condition → intermediate_field_polynomial_property → divisor_space_eq_bot_of_neg → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero →
  intermediate_field_polynomial_principle → frame_nonempty_of_pos → strong_approximation_away_from_place

def valued_field_extension_condition_9 : Prop := simple_extension_condition → polynomial_shift_condition → riemann_roch_large_degree_formula → intermediate_field_polynomial_condition_13 → intermediate_field_polynomial_property → principal_divisor_degree_eq_zero → finite_place_support → intermediate_field_polynomial_condition_52 → frame_nonempty_of_pos →
  place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → polynomial_trace_bound

def valuation_integrality_condition_18 : Prop := intermediate_field_polynomial_property → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → BoundedCurveFrames

def valuation_local_condition : Prop := BoundedCurveFrames → simple_extension_condition → riemann_roch_large_degree_formula → divisor_space_eq_bot_of_neg → intermediate_field_polynomial_property → polynomial_extension_condition_10 → intermediate_field_polynomial_condition_52 → frame_nonempty_of_pos →
  polynomial_norm_condition_1

def valuation_global_condition : Prop := valuation_base_change_property → valuation_field_condition_2 → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → field_polynomial_property_1

def intermediate_valuation_condition_13 : Prop := valuation_base_change_property → field_polynomial_property_1 → polynomial_shift_condition → interpolation_polynomial_descent_condition → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → polynomial_extension_condition_13 →
  frame_nonempty_of_pos → rat_func_curve_field_with_zero_invariant

def valuation_descent_condition_24 : Prop := nonconstant_transcendental_and_finite_extension → algebraic_generator_condition

def valuation_extension_condition_76 : Prop := nonconstant_transcendental_and_finite_extension → polynomial_lifting_condition_26

def valuation_comparison_condition_14 : Prop := intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → polynomial_extension_condition_13 → valuation_scaling_in_finite_extensions

def function_field_place_condition_1 : Prop := valuation_scaling_in_finite_extensions → intermediate_field_polynomial_condition_13 → strong_approximation_away_from_place → finite_place_support → constant_of_place_condition → valuation_restriction_condition_8 → intermediate_field_polynomial_condition_52 → place_level_closed_under_add →
  place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → interpolation_intermediate_field_poly_condition

def intermediate_field_valuation_condition_21 : Prop := valuation_scaling_in_finite_extensions → interpolation_intermediate_field_poly_condition → intermediate_field_polynomial_property → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → polynomial_extension_condition_13 → divisor_membership_under_scalar_extension

def valuation_extension_criterion_19 : Prop := interpolation_intermediate_field_poly_condition → valuation_scaling_in_finite_extensions → integral_closure_iff_place_condition → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → polynomial_extension_condition_13 → intermediate_polynomial_condition_4 →
  intermediate_polynomial_condition → order_norm_eq_sum_orders_above

def valuation_basis_condition_7 : Prop := interpolation_intermediate_field_poly_condition → valuation_scaling_in_finite_extensions → order_norm_eq_sum_orders_above → integral_closure_iff_place_condition → intermediate_polynomial_condition_4 → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle →
  intermediate_polynomial_condition → specialized_mul_charpoly_factorization

def valuation_comparison_condition_51 : Prop := interpolation_intermediate_field_poly_condition → valuation_scaling_in_finite_extensions → polynomial_shift_condition → interpolation_polynomial_descent_condition → frame_nonempty_of_pos → intermediate_polynomial_condition_1 → finite_support_frame_derivative_orders → extension_polynomial_criterion →
  field_polynomial_condition_3 → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → polynomial_extension_condition_13 → finite_place_support → analytic_regularity_condition_8

def local_extension_condition_1 : Prop := interpolation_intermediate_field_poly_condition → valuation_scaling_in_finite_extensions → intermediate_polynomial_condition → polynomial_extension_condition_11 → order_norm_eq_sum_orders_above → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero →
  intermediate_field_polynomial_principle → galois_transitive_on_places_above

def place_stabilizer_condition : Prop := galois_transitive_on_places_above → interpolation_intermediate_field_poly_condition → valuation_scaling_in_finite_extensions → polynomial_extension_condition_11 → field_polynomial_condition_3 → polynomial_condition_over_intermediate_field → interpolation_intermediate_polynomial_condition →
  intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → intermediate_polynomial_condition_4 → valuation_subfield_of_inertia_fixed

def valuation_specialization_condition_2 : Prop := simple_extension_condition → polynomial_shift_condition → riemann_roch_large_degree_formula → riemann_roch_dim_drop_of_degree_ge_twice_genus → polynomial_lifting_condition_26 → interpolation_intermediate_field_poly_condition → valuation_scaling_in_finite_extensions → analytic_regularity_condition_8 →
  intermediate_field_polynomial_condition_13 → intermediate_field_polynomial_property → finite_place_support → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → simple_extension_degree_bound

def intermediate_valuation_bound_5 : Prop := nonconstant_transcendental_and_finite_extension → curve_function_field_tensor_self_is_domain

def valuation_base_change_condition_3 : Prop := nonconstant_transcendental_and_finite_extension → intermediate_field_polynomial_condition_53

def valuation_extension_condition_207 : Prop := valuation_field_condition_2 → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → polynomial_extension_condition_13 → integral_closure_iff_place_condition → valuation_restriction_condition_8 →
  valuation_scaling_in_finite_extensions → field_extension_polynomial_condition_1

def valuation_restriction_condition_16 : Prop := intermediate_polynomial_condition_1 → subfield_polynomial_condition_2 → bifiltered_polynomial_condition

def valuation_transfer_condition_8 : Prop := field_extension_polynomial_condition_1 → intermediate_field_polynomial_property → polynomial_extension_condition_10 → simple_extension_condition → polynomial_shift_condition → riemann_roch_large_degree_formula → valued_field_condition →
  frame_nonempty_of_pos → polynomial_descent_condition_15

def valuation_extension_condition_163 : Prop := polynomial_descent_condition_15 → bifiltered_polynomial_condition → field_extension_polynomial_condition_1 → interpolation_polynomial_descent_condition → simple_extension_condition → finite_support_frame_derivative_orders →
  frame_nonempty_of_pos → intermediate_polynomial_descent

def intermediate_field_valuation_condition_5 : Prop := intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → intermediate_field_polynomial_principle → polynomial_extension_condition_11

def intermediate_valuation_property_3 : Prop := polynomial_extension_condition_11 → nonconstant_transcendental_and_finite_extension → polynomial_basis_condition

end w_arith.IntermediateFieldIndependence_2
