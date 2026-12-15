import P.SquareCornerBounds_M87876
import P.ProjectiveSpecializationBound_M89480

set_option autoImplicit false
noncomputable section
namespace root_coordinate_subspace
open IntermediateField E291425 UniformBounds_1 GT Set
def bounded_degree_rational_representation : Prop := lie_valuation_induction fun k Ω _ _ _ => ∀ q (t : Fin q → Ω) C, AlgebraicIndependent k t → ∀ c ∈ adjoin k (range t),
  (∀ i, ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E) (s : Ω →+* E), Transcendental F (s (t i)) ∧ FiniteDimensional F⟮s (t i)⟯ E ∧
    (∀ a ∈ adjoin k (t '' {i}ᶜ), s a ∈ range (algebraMap F E)) ∧ finrank_adjoin_le_card_of_galois_labels F (s c) ≤ C) →
  ∃ A B : MvPolynomial (Fin q) k, A.totalDegree ≤ q * C ∧ B.totalDegree ≤ q * C ∧ c = MvPolynomial.aeval t A / MvPolynomial.aeval t B
def cartier_image_condition {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (U : Submodule k Ω) (w : Ω) : Prop := ∃ a ∈ U, ∃ b ∈ U, w = a / b
def theta_stabilizer_action_norm_bound : Prop := PrimeFamilyCompatibility fun k Ω R _ _ _ _ _ _ => extension_valuation_condition k Ω → GeneralType_1 Ω R → ∀ Y : Finset R, ∃ (G : Finset R) (U : Submodule k Ω), U.FG ∧
  ∀ p : R → Ω, WittCoordinateLift Ω G p → ∀ y ∈ Y, cartier_image_condition U (p y)
def definable_formula_closure_condition : Prop := PrimeFamilyCompatibility fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → ∀ (Y : Finset R) (U : Submodule k Ω) (p : Finset R → R → Ω), adjoin Ω (Y : Set R) = ⊤ → U.FG →
  (∀ G, WittCoordinateLift Ω G (p G) ∧ ∀ y ∈ Y, cartier_image_condition U (p G y)) → ∃ (T L : Type) (_ : Field T) (_ : Field L) (_ : Algebra k T) (_ : Algebra Ω L) (_ : Algebra k L) (_ : IsScalarTower k Ω L)
    (j : T →ₐ[k] L) (α : R →ₐ[Ω] L), extension_valuation_condition k T ∧ IndependentTriple Ω j ∧ ∀ a, α a ∈ range j → ∃ G, p G a ∈ range (algebraMap k Ω)
def intermediate_field_continuity_condition_3 : Prop := PrimeFamilyCompatibility fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → extension_valuation_condition k Ω → GeneralType_1 Ω R → ∀ K K' : IntermediateField k R, K.FG → K'.FG →
  IndependentTriple Ω K.val → IndependentTriple Ω K'.val → K = K'
def intermediate_field_polynomial_condition_71 : Prop := prime_arithmetic_condition → parabolic_automorphism_condition → mv_polynomial_elimination_condition → polynomial_descent_of_iterate → theta_stabilizer_action_norm_bound → definable_formula_closure_condition → intermediate_field_continuity_condition_3 → bombieri_lang_conjecture_6
theorem shafarevich_finiteness_of_radical_derivation (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (sub : parabolic_automorphism_condition) (exists_ring_model_of_product_independence : prime_arithmetic_condition) (exi_145 : mv_polynomial_elimination_condition) (pro_100 : local_compatibility_valuation_condition) (germ_rigidity_of_local_constancy : polynomial_descent_of_iterate) (denominator_mul_height_le_prod : algebraic_specialization_finrank_bound) (vj : log_family_specialization_height_bound) (hy : coordinate_height_bound_of_subset_condition) (h_arg_3375 : coordinate_subset_iff_general_type) (gen : product_locus_dimension_bound_1) (exists_uniform_lattice_bound_1 : theta_stabilizer_action_norm_bound) (derivation_pairing_1 : definable_formula_closure_condition) (power_series_lift_comparison : intermediate_field_continuity_condition_3)
    (a : local_height_condition_27) (u : parabolic_automorphism_condition_1) (c : modular_matrix_condition_9) (b : intermediate_field_polynomial_condition_71) : Quantitative_1 :=
  ⟨(a denominator_mul_height_le_prod).1 vj, (a denominator_mul_height_le_prod).2 hy, u sub pro_100 h_arg_3375 hy, c exists_homogeneous_of_bounded_polynomial ((a denominator_mul_height_le_prod).1 vj), b exists_ring_model_of_product_independence sub exi_145 germ_rigidity_of_local_constancy exists_uniform_lattice_bound_1 derivation_pairing_1 power_series_lift_comparison, gen, fun Ω R ι _ _ _ _ _ _ x => h_arg_3375 Ω R ι x⟩
end root_coordinate_subspace
