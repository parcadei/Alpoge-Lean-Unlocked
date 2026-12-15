import P.TrdegOfIndependentCoordinatePolynomial_M30023
import P.PolynomialExpressionBoundMapOfMonomial_M88561
import P.FieldRangeLeOfRatiosGenerate_M76016

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.PolynomialSubstitution_15
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S PeriodDomainRepresentation
open SiegelGeometry (power_series_order_ideal upper_half_plane_relation WittCoordinateLift PlaceSpecialization derivation_to_triples stacked_period_matrix)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound is_projective_tensor_power IteratedIdealBounds block_coordinate_linearity_and_recovery matrix_translation_half_bound exists_action_period_matrix_bound upper_half_plane_action_laws spe_100 exists_nonzero_twisted_power_sum)

variable {n g r k : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ x y s s' : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲)
theorem algebraic_independent_of_adjoin_eq_top {P : complex_coordinate_condition n ℂ → Prop} (h : ∀ x, P (derivation_valuation_bound_mono ℂ x)) (a : ∀ x y (t : ℂ), P x → P y → P (x + t • y)) (x : complex_coordinate_condition n ℂ) : P x := by
  have z : P 0 := by convert h 0; ext; simp [derivation_valuation_bound_mono]
  rw [pi_eq_sum_univ' x]
  refine Finset.sum_induction _ _ (fun x y p q => by simpa using a x y 1 p q) z fun i _ => ?_
  have := a 0 _ (x i) z (h (Pi.single i 1))
  rw [zero_add] at this
  convert this; ext j; simp [derivation_valuation_bound_mono, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
def eval_comp_const : complex_coordinate_condition n ℂ →ₗ[ℂ] upper_half_plane_relation (g + r) ℂ := Fintype.linearCombination ℂ fun i => is_admissible_matrix.toC (e.ρ (Pi.single i 1))
theorem map_linear_functional_eval (φ : ℂ →ₗ[ℚ] ℚ) (x : complex_coordinate_condition n ℂ) : (eval_comp_const e x).map φ = e.ρ (φ ∘ x) := by
  conv_rhs => rw [pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext a b
  simp [eval_comp_const, Fintype.linearCombination_apply, Matrix.sum_apply, is_admissible_matrix.toC, mul_comm (x _), ← Rat.smul_def, mul_comm (φ _)]
theorem representation_base_change (x : complex_coordinate_condition n ℚ) : eval_comp_const e (derivation_valuation_bound_mono ℂ x) = minpoly_eq_of_monic_irreducible ℂ (e.ρ x) := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext a b; simp [eval_comp_const, Fintype.linearCombination_apply, Matrix.sum_apply, is_admissible_matrix.toC, minpoly_eq_of_monic_irreducible, derivation_valuation_bound_mono]
theorem eval_bracket_eq_commutator (x y : complex_coordinate_condition n ℂ) : eval_comp_const e (ad D.L ℂ x *ᵥ y) = eval_comp_const e x * eval_comp_const e y - eval_comp_const e y * eval_comp_const e x := by
  induction x using algebraic_independent_of_adjoin_eq_top with
  | h x =>
    refine eq_of_rat_linear_forms fun φ => ?_
    rw [map_linear_functional_eval, show ad D.L ℂ (derivation_valuation_bound_mono ℂ x) = minpoly_eq_of_monic_irreducible ℂ (ad D.L ℚ x) from (map_matrix_ad (Rat.castHom ℂ) x).symm, map_sum_mul_of_mem_subfield, (e.exists_integral_commutator_expansion x).2.2,
      Matrix.map_sub _ (map_sub φ), representation_base_change, map_mul_rational, map_mul_algebra_map_matrix, map_linear_functional_eval]
  | a x z t p q =>
    rw [ad_add_3, ad_smul_of_comm_ring, add_mulVec, smul_mulVec, map_add, map_smul, p, q, map_add, map_smul]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
theorem adjoint_matrix_intertwines (x : complex_coordinate_condition n ℂ) : minpoly_eq_of_monic_irreducible ℂ e.α * ad D.L ℂ x = ad B.D.L ℂ (minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ x) * minpoly_eq_of_monic_irreducible ℂ e.α :=
  eq_of_rat_linear_forms fun φ => by rw [map_mul_rational, map_mul_algebra_map_matrix, S.linear_map_ad_mul_vec, S.linear_map_ad_mul_vec, map_sum_mul_of_mem_subfield, (e.exists_integral_commutator_expansion _).2.1]
theorem map_ad_action (x y : complex_coordinate_condition n ℂ) : minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ ad D.L ℂ x *ᵥ y = ad B.D.L ℂ (minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ x) *ᵥ minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ y := by
  rw [mulVec_mulVec, adjoint_matrix_intertwines, mulVec_mulVec]
theorem exp_continuous_at_zero_and_local_left_inv (h : eval_comp_const e x = 0) (h' : minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ x = 0) : x = 0 := eq_zero_of_dual_vanishes fun φ => e.inj.2.1 _
  (by rw [← map_linear_functional_eval, h]; exact Matrix.map_zero _ (map_zero φ)) (by rw [← map_sum_mul_of_mem_subfield, h']; exact funext fun _ => map_zero φ)
theorem inj (h : eval_comp_const e x = eval_comp_const e y) (h' : minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ x = minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ y) : x = y :=
  sub_eq_zero.1 (exp_continuous_at_zero_and_local_left_inv e (by rw [map_sub, h, sub_self]) (by rw [mulVec_sub, h', sub_self]))
theorem elimination_on_chart_overlap (x : complex_coordinate_condition n ℂ) : PlaceSpecialization (eval_comp_const e x) ∧ ∃ c : ℂ, ∀ j, eval_comp_const e x *ᵥ is_admissible_matrix.low ℂ g j = -c • is_admissible_matrix.low ℂ g j := by
  induction x using algebraic_independent_of_adjoin_eq_top with
  | h x =>
    obtain ⟨a, c, b⟩ := (e.exists_integral_commutator_expansion x).1
    rw [representation_base_change]
    refine ⟨finite_span_of_bounded_images (Rat.castHom ℂ) a, -c, fun j => funext fun i => ?_⟩
    have := congrFun (b j) i
    simp [is_admissible_matrix.low, minpoly_eq_of_monic_irreducible, Pi.single_apply] at this ⊢
    rw [this]; split_ifs <;> simp
  | a x z t p q =>
    obtain ⟨p, c, p'⟩ := p
    obtain ⟨q, c', q'⟩ := q
    rw [map_add, map_smul]
    refine ⟨?_, c + t * c', fun j => by rw [add_mulVec, smul_mulVec, p', q']; module⟩
    rw [PlaceSpecialization, transpose_add, transpose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_add_add_comm, ← smul_add,
      show _ + _ = _ from p, show _ + _ = _ from q, smul_zero, add_zero]
theorem exists_matrix_right_inverse : ∃ β : Matrix (Fin n) (Fin B.D.n) ℂ, minpoly_eq_of_monic_irreducible ℂ e.α * β = 1 :=
  (representation_mul_inv (e.inj.1.trans (Fintype.card_fin _).symm)).elim fun β b => ⟨minpoly_eq_of_monic_irreducible ℂ β, by rw [← map_rational_matrix_mul_1, b, matrix_invariant_one]⟩
theorem mul_vec_eq_zero_of_mem_succ (h : x ∈ G D ℂ (k + 1)) : minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ x = 0 := by
  obtain ⟨β, b⟩ := exists_matrix_right_inverse e
  have key : ∀ j, ∀ u ∈ G D ℂ j, (minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration B.D.L ℂ *ᵥ minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ u = 0 := fun j u m => by
    have := ad_skew_adjoint (L := B.D.L) (minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ derivation_valuation_bound_mono ℂ D.w) (minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ x) (minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ u)
    rw [← map_ad_action, ← map_ad_action, show ad D.L ℂ (derivation_valuation_bound_mono ℂ D.w) *ᵥ x = _ from h, show ad D.L ℂ (derivation_valuation_bound_mono ℂ D.w) *ᵥ u = _ from m] at this
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 (by push_cast at this ⊢; linear_combination this)).resolve_left
      (Nat.cast_ne_zero.2 (by omega) : ((k + 1 + j : ℕ) : ℂ) ≠ 0)
  refine eq_zero_of_mulVec_eq_zero (killing_det_ne_zero B.D.mem) (funext fun i => ?_)
  rw [← single_one_dotProduct i (_ *ᵥ _), scaled_pairing_comm, ← one_mulVec (Pi.single i 1), ← b, ← mulVec_mulVec, ← exists_approx_of_decomposition_invariant (D := D) (β *ᵥ _)]
  simp only [mulVec_add, dotProduct_add, key _ _ (local_matrix_mul_vec_mem _), key _ _ (supported_monomial_degree_bound _), key _ _ (dot_product_singleton_words _), add_zero, Pi.zero_apply]
theorem ad_sq_sub_two_i_smul_ad_eq_zero (a : ad D.L ℂ μ *ᵥ x = -x) (h : minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ x = 0) : local_matrix_subgroup D ℂ *ᵥ x = 0 := by
  rw [← exists_approx_of_decomposition_invariant (D := D) x, mulVec_add, mulVec_add, mul_vec_eq_zero_of_mem_succ e (supported_monomial_degree_bound x), mul_vec_eq_zero_of_mem_succ e (dot_product_singleton_words x), add_zero, add_zero] at h
  have : ad D.L ℂ (local_matrix_subgroup D ℂ *ᵥ x) * minpoly_eq_of_monic_irreducible ℂ (local_matrix_subgroup D ℚ) = 0 := eq_of_rat_linear_forms fun φ => by
    rw [map_mul_algebra_map_matrix, S.linear_map_ad_mul_vec, Matrix.map_zero _ (map_zero φ)]
    refine matrix_ext_of_eval_eq fun v => ?_
    rw [← mulVec_mulVec, zero_mulVec]
    exact e.inj.2.2.2 _ (by rw [← local_matrix_base_change, map_sum_mul_of_mem_subfield]; exact local_matrix_mul_vec_mem _) (by rw [← map_sum_mul_of_mem_subfield, h]; exact funext fun _ => map_zero φ) _ (local_matrix_mul_vec_mem v)
  rw [local_matrix_base_change] at this
  rw [← neg_eq_zero, ← mulVec_neg, ← a, (exists_uniform_witnesses μ x).1, ad_mul_vec_eq_neg_swap, mulVec_mulVec, this, zero_mulVec, neg_zero]
section
variable (M : block_coordinate_linearity_and_recovery)
include M
theorem exists_bounded_integral_realization (x : complex_coordinate_condition n ℂ) : ∃ c a v S, PlaceSpecialization a ∧ eval_comp_const e x = bounded_aeval_of_common_denominator c a v S := by
  obtain ⟨p, c, q⟩ := elimination_on_chart_overlap e x
  obtain ⟨a, v, S, h, -, h'⟩ := ((M g r).2.1 ℂ _ c).1 ⟨p, q⟩
  exact ⟨c, a, v, S, h, h'⟩
theorem coordinates_of_weight_operator {c a v S} (p : PlaceSpecialization a) (h : eval_comp_const e x = bounded_aeval_of_common_denominator c a v S) : eval_comp_const e (W D ℂ *ᵥ x) = bounded_aeval_of_common_denominator 0 0 v ((2 : ℂ) • S) := by
  have : eval_comp_const e (derivation_valuation_bound_mono ℂ D.w) = bounded_aeval_of_common_denominator (-1) 0 0 0 := by
    rw [representation_base_change, e.inj.2.2.1, minpoly_eq_of_monic_irreducible, Matrix.map_neg _ Rat.cast_neg, ← neg_one_smul ℂ, is_admissible_matrix.quotient_curve_label,
      show Matrix.map _ Rat.cast = _ from map_block_construction_1 (Rat.castHom ℂ) _ _ _ _, scale_common_denominator _ _ _ _ M]
    simp
  rw [W, eval_bracket_eq_commutator, this, h, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 span_products_eq_prod_span p]
  simp [bilinear_operation_bound]
theorem pow_ratio_bounds_of_mul_eq (h : x ∈ G D ℂ 1) : ∃ v S, eval_comp_const e x = bounded_aeval_of_common_denominator 0 0 v S := by
  obtain ⟨c, a, v, S, p, q⟩ := exists_bounded_integral_realization e M x
  exact ⟨_, _, by rw [← coordinates_of_weight_operator e M p q, mem_weight_space_iff.1 h, Nat.cast_one, one_smul]⟩
theorem prod_ratio_le_of_pointwise_le (h : x ∈ G D ℂ 2) : ∃ S, eval_comp_const e x = bounded_aeval_of_common_denominator 0 0 0 S := by
  obtain ⟨c, a, v, S, p, q⟩ := exists_bounded_integral_realization e M x
  have b := coordinates_of_weight_operator e M p q
  rw [mem_weight_space_iff.1 h, map_smul, Nat.cast_ofNat] at b
  obtain rfl : v = 0 := Matrix.ext fun i j => by
    have := congrFun (congrFun b (spe_100 g r (.inl i))) (spe_100 g r (.inr (.inr j)))
    rw [Matrix.smul_apply, q, specialize_rename_apply, specialize_rename_apply, smul_eq_mul] at this
    rw [Matrix.zero_apply]; linear_combination this
  exact ⟨S, smul_right_injective _ (two_ne_zero' ℂ) (b.trans (by simp [scale_common_denominator _ _ _ _ M]))⟩
end
theorem sigma_mem_and_identities (h : μ ∈ prime_quotient_substitution_relations D μ₀) : (e.σ μ).1 ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r ∧ (e.σ μ).2 ∈ B.D.X ∧ minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ μ = -I • block_mem_lie_algebra_iff (e.σ μ).2 ∧
    is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ).1 = (2 * I) • eval_comp_const e μ := by
  obtain ⟨a, b, c⟩ := (e.pt μ _).1 ⟨h, rfl⟩
  exact ⟨a.1, a.2, by rw [b, smul_smul]; simp [minpoly_eq_of_monic_irreducible], c⟩
theorem specialization_lift_identity (l : SiegelGeometry.coefficientNorm_1) (h : μ ∈ prime_quotient_substitution_relations D μ₀) : PlaceSpecialization (exists_nonzero_twisted_power_sum (SiegelGeometry.complex_of_rooted_direction_system (is_admissible_matrix.local_component_lifting (e.σ μ).1))) :=
  finite_span_of_bounded_images ofRealHom ((l g).1 _ (sigma_mem_and_identities e h).1.2).2.1
theorem two_mul_I_ne_zero : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
theorem adjoint_coordinate_identity (h : μ ∈ prime_quotient_substitution_relations D μ₀) (x : complex_coordinate_condition n ℂ) :
    is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ).1 * eval_comp_const e x - eval_comp_const e x * is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ).1 = (2 * I) • eval_comp_const e (ad D.L ℂ μ *ᵥ x) := by
  rw [(sigma_mem_and_identities e h).2.2.2, eval_bracket_eq_commutator, smul_mul_assoc, mul_smul_comm, smul_sub]
def Y (T : WittCoordinateLift (g + r)) : complex_coordinate_condition n ℂ →ₗ[ℂ] WittCoordinateLift (g + r) where
  toFun x := derivation_to_triples T * eval_comp_const e x * stacked_period_matrix T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' t x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem matrix_eq_period_product (T : WittCoordinateLift (g + r)) (x : complex_coordinate_condition n ℂ) : Y e T x = derivation_to_triples T * eval_comp_const e x * stacked_period_matrix T := rfl
section
variable (M : upper_half_plane_action_laws) (h : μ ∈ prime_quotient_substitution_relations D μ₀)
include M h
theorem complex_structure_sq_eq_neg_one : is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ).1 * is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ).1 = -1 := by
  have u := (M g r _ (sigma_mem_and_identities e h).1).1.isUnit
  have d : (fromBlocks (I • 1) 0 0 (-I • 1) * fromBlocks (I • 1) 0 0 (-I • 1) : upper_half_plane_relation (g + r) ℂ) = -1 := by
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]; simp [smul_smul]
  rw [is_admissible_matrix.transfer_invariant_valuation_predicate, mul_assoc, mul_assoc (is_admissible_matrix.exists_homogeneous_of_bounded_polynomial _) _ (is_admissible_matrix.exists_homogeneous_of_bounded_polynomial _)⁻¹, nonsing_inv_mul_cancel_left _ _ u, mul_assoc, ← mul_assoc (fromBlocks _ _ _ _), d,
    neg_mul, one_mul, mul_neg, mul_nonsing_inv _ u]
theorem derivation_action_eq_neg_i_smul : is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ).1 * stacked_period_matrix (e.σ μ).1 = I • stacked_period_matrix (e.σ μ).1 := (((M g r _ (sigma_mem_and_identities e h).1).2.1 _).2 rfl).1
include e in
theorem split (x : complex_coordinate_condition n ℂ) : ∃ x' z, ad D.L ℂ μ *ᵥ x' = -x' ∧ x = x' + (ad D.L ℂ μ + 1) *ᵥ z := by
  have c : ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x = ad D.L ℂ μ *ᵥ x := by
    refine inj e ?_ ?_
    · have q := complex_structure_sq_eq_neg_one e M h
      rw [(sigma_mem_and_identities e h).2.2.2, smul_mul_smul_comm, show 2 * I * (2 * I) = -4 by linear_combination 4 * I_mul_I, neg_smul, neg_inj,
        ← eq_inv_smul_iff₀ (by norm_num)] at q
      simp only [eval_bracket_eq_commutator]
      generalize eval_comp_const e μ = X at q ⊢
      generalize eval_comp_const e x = Z
      calc _ = X * X * (X * Z) - 3 • (X * X * (Z * X)) + 3 • (X * Z * (X * X)) - Z * X * (X * X) := by noncomm_ring
        _ = _ := by simp only [q, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
    · have q := ad_cube_eq_neg (RationalBoxApproximation.field_range_le_of_ratios_generate (sigma_mem_and_identities e h).2.1)
      simp only [map_ad_action, (sigma_mem_and_identities e h).2.2.1, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, smul_smul]
      rw [mulVec_mulVec, mulVec_mulVec, ← pow_three' (ad _ _ _), q, neg_mulVec, smul_neg, ← neg_smul]
      congr 1; linear_combination I * I_mul_I
  refine ⟨(2 : ℂ)⁻¹ • (ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x - ad D.L ℂ μ *ᵥ x), x - (2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ x, ?_, ?_⟩ <;>
    simp only [mulVec_smul, mulVec_sub, add_mulVec, one_mulVec, c] <;> module
theorem eval_ad_add_one_eq_zero (z : complex_coordinate_condition n ℂ) : Y e (e.σ μ).1 ((ad D.L ℂ μ + 1) *ᵥ z) = 0 := by
  have s : PlaceSpecialization (is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ).1) := by rw [(sigma_mem_and_identities e h).2.2.2, ← map_smul]; exact (elimination_on_chart_overlap e _).1
  have l := derivation_matrix_mul_eq_neg_transpose (sigma_mem_and_identities e h).1.1 s
  rw [derivation_action_eq_neg_i_smul e M h, transpose_smul, Matrix.smul_mul, ← period_derivation_eq_transpose_mul_symplectic (sigma_mem_and_identities e h).1.1] at l
  refine (smul_eq_zero.1 ?_).resolve_left two_mul_I_ne_zero
  rw [add_mulVec, one_mulVec, map_add, smul_add, ← map_smul, matrix_eq_period_product, map_smul, ← adjoint_coordinate_identity e h, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.mul_assoc _ (is_admissible_matrix.transfer_invariant_valuation_predicate _), derivation_action_eq_neg_i_smul e M h, matrix_eq_period_product]
  simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul]; module
theorem eval_eq_zero_of_neg_eigenvector (a : ad D.L ℂ μ *ᵥ x = -x) (b : Y e (e.σ μ).1 x = 0) : eval_comp_const e x = 0 := by
  have p := adjoint_coordinate_identity e h x
  have q := complex_structure_sq_eq_neg_one e M h
  have o := derivation_action_eq_neg_i_smul e M h
  have l := derivation_matrix_mul_eq_neg_transpose (sigma_mem_and_identities e h).1.1 (elimination_on_chart_overlap e x).1
  rw [a, map_neg] at p
  rw [matrix_eq_period_product] at b
  generalize eval_comp_const e x = Z at *
  generalize is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ).1 = X at *
  have c : X * Z = -I • Z := by
    have : (2 * I) • (X * Z + Z * X) = 0 := by
      calc _ = -(X * ((2 * I) • -Z) + ((2 * I) • -Z) * X) := by
            simp only [smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul]; module
        _ = Z * (X * X) - X * X * Z := by rw [← p]; noncomm_ring
        _ = 0 := by rw [q]; noncomm_ring
    linear_combination (norm := module) (2 : ℂ)⁻¹ • p + (2 : ℂ)⁻¹ • (smul_eq_zero.1 this).resolve_left two_mul_I_ne_zero
  have k : ∀ u, derivation_to_triples (e.σ μ).1 *ᵥ Z *ᵥ u = 0 → Z *ᵥ u = 0 := fun u => imaginary_eigenvector_eq_zero_of_kernel o (by rw [mulVec_mulVec, c, smul_mulVec])
  have z : Z * stacked_period_matrix (e.σ μ).1 = 0 := matrix_ext_of_eval_eq fun u => by
    rw [← mulVec_mulVec, zero_mulVec]; exact k _ (by rw [mulVec_mulVec, mulVec_mulVec, b, zero_mulVec])
  exact matrix_ext_of_eval_eq fun u => (k u (by rw [mulVec_mulVec, l, z]; simp)).trans (zero_mulVec u).symm
include e in
theorem valuation_le_of_power_ratio_mem (M' : block_coordinate_linearity_and_recovery) (l : SiegelGeometry.coefficientNorm_1) (m : s ∈ G D ℂ 2) : ad D.L ℂ μ *ᵥ s = -s := by
  obtain ⟨S, q⟩ := prod_ratio_le_of_pointwise_le e M' m
  refine inj e (smul_right_injective _ two_mul_I_ne_zero ((adjoint_coordinate_identity e h s).symm.trans ?_)) (by rw [map_ad_action, mulVec_neg, mul_vec_eq_zero_of_mem_succ e m]; simp)
  rw [(M g r _ (sigma_mem_and_identities e h).1).2.2.1, q, ((M' g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (specialization_lift_identity e l h) span_products_eq_prod_span]
  beta_reduce
  rw [map_neg, q, smul_neg, ← neg_smul, scale_common_denominator _ _ _ _ M']
  simp [bilinear_operation_bound]
end
section
variable {ControlledFiberMap : finite_scale_index.DifferentialGeneratingSystem B.D.L B.D.y₀} (h : μ ∈ prime_quotient_substitution_relations D μ₀) (f : finite_scale_index.IntegralDifferentialBasis B.D.L B.D.y₀ (e.σ μ).2 ControlledFiberMap)
include h f
theorem filtration_product_ad_add_one_eq_zero : (of ControlledFiberMap)ᵀ * scaled_mul_mem_filtration B.D.L ℂ * minpoly_eq_of_monic_irreducible ℂ e.α * (ad D.L ℂ μ + 1) = 0 := by
  have a := congrArg (fun Z => Zᵀ * scaled_mul_mem_filtration B.D.L ℂ * minpoly_eq_of_monic_irreducible ℂ e.α) f.2.1
  simp only [← ad_complexification, transpose_mul, transpose_smul, Matrix.smul_mul, Matrix.mul_assoc (of ControlledFiberMap)ᵀ, transpose_ad_mul_eq_neg_mul_ad, Matrix.neg_mul,
    Matrix.mul_neg, neg_eq_iff_eq_neg] at a
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc _ _ (ad D.L ℂ μ), adjoint_matrix_intertwines, (sigma_mem_and_identities e h).2.2.1, ad_smul_of_comm_ring, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (scaled_mul_mem_filtration _ _), a, Matrix.mul_assoc, smul_neg, smul_smul]
  simp
theorem mul_vec_eq_zero_of_product_eq_zero (hc : Lie.bounded_convex_lie_chart_laws) (a : ad D.L ℂ μ *ᵥ x = -x) (b : ((of ControlledFiberMap)ᵀ * scaled_mul_mem_filtration B.D.L ℂ * minpoly_eq_of_monic_irreducible ℂ e.α) *ᵥ x = 0) : minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ x = 0 := by
  have p := RationalBoxApproximation.projection_eq_gram_formula (RationalBoxApproximation.adjoint_intertwining_criterion hc f.1) (RationalBoxApproximation.field_range_le_of_ratios_generate f.1) f.2.1 f.2.2
  have c := map_ad_action e μ x
  rw [a, mulVec_neg, (sigma_mem_and_identities e h).2.2.1, ad_smul_of_comm_ring, neg_smul, neg_mulVec, neg_inj, smul_mulVec] at c
  rw [← mulVec_mulVec] at b
  generalize minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ x = z at *
  have d : ad B.D.L ℂ (block_mem_lie_algebra_iff (e.σ μ).2) *ᵥ z = -I • z := by
    conv_rhs => rw [c, smul_smul]
    simp
  have q : ((B.D.exi_101 (e.σ μ).2)ᵀ * scaled_mul_mem_filtration B.D.L ℂ) *ᵥ z = 0 := by
    rw [p, transpose_mul, Matrix.mul_assoc, ← mulVec_mulVec, b, mulVec_zero]
  refine eq_zero_of_mulVec_eq_zero (killing_det_ne_zero B.D.mem) (Eq.trans ?_ q)
  simp only [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.complex_structure_intertwine, transpose_neg, transpose_smul, transpose_add, pow_two, transpose_mul, neg_mul, smul_mul_assoc, add_mul,
    mul_assoc, transpose_ad_mul_eq_neg_mul_ad, mul_neg]
  rw [← mul_assoc _ᵀ, transpose_ad_mul_eq_neg_mul_ad]
  simp only [neg_mul, neg_mulVec, smul_mulVec, add_mulVec, ← mulVec_mulVec, d, mulVec_smul, neg_neg, smul_neg, smul_smul]
  simp only [mul_neg, I_mul_I, neg_neg]; module
end
section
variable {R : Type} [Field R] [CharZero R] {s s' : complex_coordinate_condition n R}
theorem abs_add_abs_le_pow_succ (h : s ∈ G D R 2) (v : complex_coordinate_condition n R) : ad D.L R s *ᵥ v ∈ G D R 2 := by
  rw [← exists_approx_of_decomposition_invariant (D := D) v, mulVec_add, mulVec_add, adjoint_mul_vec_zero h (supported_monomial_degree_bound v), ad_mul_vec_eq_zero_of_grade_two h (dot_product_singleton_words v), add_zero, add_zero]; simpa only [add_zero] using ad_mem_add_grade h (local_matrix_mul_vec_mem v)
theorem ad_mul_ad_eq_zero (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : ad D.L R s * ad D.L R s' = 0 :=
  matrix_ext_of_eval_eq fun v => by rw [← mulVec_mulVec, ad_mul_vec_eq_zero_of_grade_two h (abs_add_abs_le_pow_succ h' v), zero_mulVec]
theorem one_add_ad_automorphism (h : s ∈ G D R 2) : SurjectiveParabolicLieEndomorphism D.L (1 + ad D.L R s) ∧ (1 + ad D.L R s) * (1 + ad D.L R (-s)) = 1 := ⟨fun x => by
    rw [add_mulVec, one_mulVec, ad_add_3, add_mul (ad D.L R x), mul_add (ad D.L R (_ *ᵥ _)), ad_mul_ad_eq_zero (abs_add_abs_le_pow_succ h x) h, ad_mul_vec_eq_commutator]
    noncomm_ring, by
  rw [add_mul, mul_add (ad D.L R s), ad_mul_ad_eq_zero h (neg_mem h), ad_neg_2]; noncomm_ring⟩
end
theorem fixed_real_and_imag (x : complex_coordinate_condition n ℂ) : x = block_mem_lie_algebra_iff (re ∘ x) + I • block_mem_lie_algebra_iff (im ∘ x) := funext fun i => by simp [block_mem_lie_algebra_iff, mul_comm I]
theorem of_real_matrix_mul_2 {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (A' : Matrix b c ℝ) : (A * A').map ofReal = A.map ofReal * A'.map ofReal :=
  Matrix.map_mul (f := ofRealHom)
theorem complexified_lie_automorphism_and_inverse {a : transform_compatible n ℝ} (h : real_matrix_condition D μ₀ a) : SurjectiveParabolicLieEndomorphism D.L (a.map ofReal) ∧ a.map ofReal * a⁻¹.map ofReal = 1 := ⟨fun x => by
    have e : ∀ u, a.map ofReal * ad D.L ℂ (block_mem_lie_algebra_iff u) = ad D.L ℂ (a.map ofReal *ᵥ block_mem_lie_algebra_iff u) * a.map ofReal := fun u => by
      rw [← complexify_mul_vec_1, ad_complexification, ad_complexification, ← of_real_matrix_mul_2, ← of_real_matrix_mul_2, h.2.1]
    rw [fixed_real_and_imag x]
    simp only [mulVec_add, mulVec_smul, ad_add_3, ad_smul_of_comm_ring, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, e], by
  rw [← of_real_matrix_mul_2, mul_nonsing_inv _ h.1.isUnit]; exact Matrix.map_one _ ofReal_zero ofReal_one⟩
theorem rank_ad_add_one_invariant {c c' : transform_compatible n ℂ} (h : SurjectiveParabolicLieEndomorphism D.L c ∧ c * c' = 1) : (ad D.L ℂ (c *ᵥ μ) + 1).rank = (ad D.L ℂ μ + 1).rank := by
  rw [← rank_mul_eq_right_of_isUnit_det c (ad D.L ℂ μ + 1) (isUnit_det_of_right_inverse h.2),
    ← rank_mul_eq_left_of_isUnit_det c' (c * _) (isUnit_det_of_left_inverse h.2), h.1.adjoint_matrix_eq h.2, mul_add, add_mul, mul_one, h.2]
theorem exi_111 (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) (h : μ ∈ prime_quotient_substitution_relations D μ₀) : (ad D.L ℂ μ + 1).rank + mollify_support_and_fderiv D μ₀ = n := by
  obtain ⟨a, s, p, q, rfl⟩ := ((weighted_projectors_mul_inverse n D μ₀ h₀).2.1 μ h).2.1
  rw [← mulVec_mulVec, rank_ad_add_one_invariant (complexified_lie_automorphism_and_inverse p), rank_ad_add_one_invariant (one_add_ad_automorphism q), mollify_support_and_fderiv, Nat.add_sub_cancel' (rank_le_width _)]
theorem transpose_kernel_iff_mem_ad_range (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) {F : DifferentialGeneratingSystem D μ₀} (f : IntegralDifferentialBasis D μ₀ μ F) :
    (of F)ᵀ *ᵥ x = 0 ↔ ∃ z, (ad D.L ℂ μ + 1) *ᵥ z = x := by
  have : LinearMap.range (ad D.L ℂ μ + 1).mulVecLin = LinearMap.ker (of F)ᵀ.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨z, rfl⟩
      have := congrArg transpose f.2.1
      rw [transpose_mul, transpose_transpose, transpose_neg] at this
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.mul_add, this, Matrix.mul_one,
        neg_add_cancel, zero_mulVec]
    · have a := (of F)ᵀ.mulVecLin.finrank_range_add_finrank_ker
      have b := exi_111 weighted_projectors_mul_inverse h₀ f.1
      have c := (rank_transpose (of F)).trans f.2.2
      rw [Module.finrank_fin_fun] at a
      unfold rank at b c
      omega
  exact (SetLike.ext_iff.1 this x).symm
theorem lifted_field_basis_transform_1 {c c' : transform_compatible n ℂ} (h : SurjectiveParabolicLieEndomorphism D.L c ∧ c * c' = 1) {F : DifferentialGeneratingSystem D μ₀} (f : IntegralDifferentialBasis D μ₀ μ F) (m : c *ᵥ μ ∈ prime_quotient_substitution_relations D μ₀) :
    IntegralDifferentialBasis D μ₀ (c *ᵥ μ) (c'ᵀ * of F :) := by
  refine ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (by rw [det_transpose]; exact isUnit_det_of_left_inverse h.2)).trans f.2.2⟩
  change _ * (c'ᵀ * of F) = -(c'ᵀ * of F)
  rw [h.1.adjoint_matrix_eq h.2, ← Matrix.mul_assoc, ← transpose_mul, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 h.2, one_mul, transpose_mul,
    Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
end ArithmeticMatrix.PolynomialSubstitution_15
