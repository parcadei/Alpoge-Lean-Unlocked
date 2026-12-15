import P.ActionAndInverseUniformBounds_M34976
import P.ReducedPeriodMatrixHeightBounds_M70019
import P.FgAdjoinAndIsTranscendenceBasis_M19245
import P.NormalizedInverseOfReducedPeriod_M38650
import P.NormalizedInverseMono_M55979
import P.OrthogonalTripotentDecomposition_M19053
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.N
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility)
open MvPolynomial (eval)
open is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3 (exists_bounded_eval_multiple block_matrix_data analytic_specialization_bound period_action_inverse_data_bounds)
variable {g r : ℕ}

def weighted_norm_bound {ι E : Type} [Norm E] (k : ℕ) (B : ι → ℝ) (f : ι → E) : Prop := ∀ i, ‖f i‖ ≤ B i ^ k
def theta_conjugation_relation {ι m n E : Type} [Norm E] (k : ℕ) (B : ι → ℝ) (F : ι → Matrix m n E) : Prop := ∀ p q, weighted_norm_bound k B fun i => F i p q
def finite_feature_condition {ι : Type} (R : ℕ) (B : ι → ℝ) : Prop := ∀ i, 2 ≤ B i ∧ (R : ℝ) ≤ B i
section
variable {ι E E' m n l k : Type} {B : ι → ℝ} [NormedRing E] [NormedRing E'] {f f' : ι → E} {a b c d R : ℕ}
theorem weighted_norm_bound.hei_100 {f' : ι → E'} (h : weighted_norm_bound a B f) (e : ∀ i, ‖f' i‖ ≤ ‖f i‖) : weighted_norm_bound a B f' := fun i => (e i).trans (h i)
theorem weighted_norm_bound.self (h : ∀ i, ‖f i‖ ≤ B i) : weighted_norm_bound 1 B f := fun i => by simpa using h i
theorem weighted_norm_bound.mul (h : weighted_norm_bound a B f) (h' : weighted_norm_bound b B f') : weighted_norm_bound (a + b) B fun i => f i * f' i := fun i => (norm_mul_le _ _).trans (by
  rw [pow_add]; exact mul_le_mul (h i) (h' i) (norm_nonneg _) ((norm_nonneg _).trans (h i)))
theorem weighted_norm_bound.pow {f : ι → ℝ} (h : weighted_norm_bound a B f) (c : ℕ) : weighted_norm_bound (a * c) B fun i => f i ^ c := fun i => by
  rw [norm_pow, pow_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (h i) c
theorem weighted_norm_bound.exists_adjoin_coeffs_of_valuation_cover {x : E} (h : ‖x‖ ≤ 1) : weighted_norm_bound 0 B fun _ => x := fun _ => by rwa [pow_zero]
theorem theta_conjugation_relation.congr {F F' : ι → Matrix m n E} (h : theta_conjugation_relation a B F) (e : ∀ i, F' i = F i) : theta_conjugation_relation a B F' := by rwa [funext e]
theorem theta_conjugation_relation.exi_106 {F : ι → Matrix m n E} (h : theta_conjugation_relation a B F) : theta_conjugation_relation a B fun i => -F i := fun p q =>
  (h p q).hei_100 fun _ => (norm_neg _).le
theorem theta_conjugation_relation.trdeg_of_independent_coordinate_polynomials {F : ι → Matrix m n E} (h : theta_conjugation_relation a B F) : theta_conjugation_relation a B fun i => (F i)ᵀ := fun p q => h q p
theorem theta_conjugation_relation.sub' {F : ι → Matrix m n E} (h : theta_conjugation_relation a B F) (x : l → m) (y : k → n) : theta_conjugation_relation a B fun i => (F i).submatrix x y :=
  fun _ _ => h _ _
theorem theta_conjugation_relation.map {F : ι → Matrix m n E} (h : theta_conjugation_relation a B F) {φ : E → E'} (e : ∀ x, ‖φ x‖ ≤ ‖x‖) : theta_conjugation_relation a B fun i => (F i).map φ :=
  fun p q => (h p q).hei_100 fun _ => e _
theorem theta_conjugation_relation.exists_bounded_local_ideal_expansion : theta_conjugation_relation 0 B fun _ => (0 : Matrix m n E) := fun _ _ => weighted_norm_bound.exists_adjoin_coeffs_of_valuation_cover (norm_zero.trans_le zero_le_one)
theorem theta_conjugation_relation.tendsto_of_flat_valuation_transfer [DecidableEq m] [NormOneClass E] : theta_conjugation_relation 0 B fun _ => (1 : Matrix m m E) := fun p q => weighted_norm_bound.exists_adjoin_coeffs_of_valuation_cover (by
  rw [Matrix.one_apply]; split_ifs <;> simp)
theorem theta_conjugation_relation.sec_103 {E : Type} [NormedCommRing E] [NormOneClass E] : theta_conjugation_relation 0 B fun _ => J (Fin g) E := by
  rintro (p | p) (q | q)
  exacts [theta_conjugation_relation.exists_bounded_local_ideal_expansion p q, theta_conjugation_relation.tendsto_of_flat_valuation_transfer.exi_106 p q, theta_conjugation_relation.tendsto_of_flat_valuation_transfer p q, theta_conjugation_relation.exists_bounded_local_ideal_expansion p q]
theorem theta_conjugation_relation.smul {F : ι → Matrix m n E} (h : theta_conjugation_relation a B F) {x : E} (e : ‖x‖ ≤ 1) : theta_conjugation_relation (0 + a) B fun i => x • F i := fun p q =>
  (weighted_norm_bound.exists_adjoin_coeffs_of_valuation_cover e).mul (h p q)
theorem theta_conjugation_relation.theta_relation_of_weighted_norm {F : ι → Matrix m n E} {K : ι → ℝ} (h : weighted_norm_bound a B K) (e : ∀ i, has_normalized_inverse_data (K i) (F i)) :
    theta_conjugation_relation a B F := fun p q => h.hei_100 fun i => (e i p q).trans (le_abs_self _)
theorem theta_conjugation_relation.chain_of_injective_reindexing {F : ι → Matrix m n ℂ} (h : theta_conjugation_relation a B F) : theta_conjugation_relation a B fun i => (F i).map re := h.map abs_re_le_norm
theorem theta_conjugation_relation.res_100 {F : ι → Matrix m n ℂ} (h : theta_conjugation_relation a B F) : theta_conjugation_relation a B fun i => (F i).map im := h.map abs_im_le_norm
theorem theta_conjugation_relation.exists_nonzero_twisted_power_sum {F : ι → Matrix m n ℝ} (h : theta_conjugation_relation a B F) : theta_conjugation_relation a B fun i => exists_nonzero_twisted_power_sum (F i) := h.map fun x => (norm_real x).le
theorem theta_conjugation_relation.norm_sq_mul_pow_le_sum_of_squares {F : ι → Matrix m n E} (h : theta_conjugation_relation a B F) (e : a ≤ 65536 := by decide) :
    ∃ c ≤ 65536, ∀ i, has_normalized_inverse_data (B i ^ c) (F i) := ⟨a, e, fun i p q => h p q i⟩
variable (hB : finite_feature_condition R B)
include hB
theorem weighted_norm_bound.mono (h : weighted_norm_bound a B f) (e : a ≤ b) : weighted_norm_bound b B f := fun i =>
  (h i).trans (pow_le_pow_right₀ (one_le_two.trans (hB i).1) e)
theorem weighted_norm_bound.linear_differential_operator_identity (x : E) (c : ℕ) (h : ‖x‖ ≤ c := by norm_num) : weighted_norm_bound c B fun _ => x := fun i =>
  h.trans (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (hB i).1 c))
theorem weighted_norm_bound.const (x : ℝ) (h0 : 0 ≤ x) (h : x ≤ R) : weighted_norm_bound 1 B fun _ => x := weighted_norm_bound.self fun i =>
  (Real.norm_of_nonneg h0).trans_le (h.trans (hB i).2)
theorem weighted_norm_bound.analytic_at_matrix_of : weighted_norm_bound 1 B B := weighted_norm_bound.self fun i => (Real.norm_of_nonneg (zero_le_two.trans (hB i).1)).le
theorem weighted_norm_bound.add (h : weighted_norm_bound a B f) (h' : weighted_norm_bound b B f') : weighted_norm_bound (a + b + 1) B fun i => f i + f' i := fun i => by
  have a1 := h.mono hB (Nat.le_add_right a b) i
  have a2 := h'.mono hB (Nat.le_add_left b a) i
  refine (norm_add_le _ _).trans ?_
  rw [pow_succ]
  nlinarith [(hB i).1, (norm_nonneg _).trans a1]
theorem theta_conjugation_relation.auxiliary_polynomial_bounds_pow {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} {F₃ : ι → Matrix l n E} {F₄ : ι → Matrix l k E}
    (h₁ : theta_conjugation_relation a B F₁) (h₂ : theta_conjugation_relation b B F₂) (h₃ : theta_conjugation_relation c B F₃) (h₄ : theta_conjugation_relation d B F₄) :
    theta_conjugation_relation (a + b + c + d) B fun i => fromBlocks (F₁ i) (F₂ i) (F₃ i) (F₄ i) := by
  rintro (p | p) (q | q)
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega), (h₃ p q).mono hB (by omega), (h₄ p q).mono hB (by omega)]
theorem theta_conjugation_relation.exists_independent_test_columns {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} (h₁ : theta_conjugation_relation a B F₁) (h₂ : theta_conjugation_relation b B F₂) :
    theta_conjugation_relation (a + b) B fun i => fromCols (F₁ i) (F₂ i) := by
  rintro p (q | q)
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega)]
theorem theta_conjugation_relation.exists_complementary_rank_minor {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix k n E} (h₁ : theta_conjugation_relation a B F₁) (h₂ : theta_conjugation_relation b B F₂) :
    theta_conjugation_relation (a + b) B fun i => fromRows (F₁ i) (F₂ i) := by
  rintro (p | p) q
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega)]
theorem theta_conjugation_relation.add {F F' : ι → Matrix m n E} (h : theta_conjugation_relation a B F) (h' : theta_conjugation_relation b B F') : theta_conjugation_relation (a + b + 1) B fun i => F i + F' i :=
  fun p q => weighted_norm_bound.add hB (h p q) (h' p q)
theorem theta_conjugation_relation.fg_adjoin_and_is_transcendence_basis {F F' : ι → Matrix m n E} (h : theta_conjugation_relation a B F) (h' : theta_conjugation_relation b B F') : theta_conjugation_relation (a + b + 1) B fun i => F i - F' i :=
  (theta_conjugation_relation.add hB h h'.exi_106).congr fun _ => sub_eq_add_neg _ _
theorem theta_conjugation_relation.mul [Fintype n] {F : ι → Matrix m n E} {F' : ι → Matrix n k E} (h : theta_conjugation_relation a B F) (h' : theta_conjugation_relation b B F')
    (e : Fintype.card n ≤ R := by simp only [Fintype.card_sum, Fintype.card_fin]; omega) :
    theta_conjugation_relation (a + b + 1) B fun i => F i * F' i := fun p q i => by
  refine (norm_sum_le_of_le Finset.univ fun x _ => (h p x).mul (h' x q) i).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_succ', Finset.card_univ]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 e).trans (hB i).2) (pow_nonneg (zero_le_two.trans (hB i).1) _)
theorem theta_conjugation_relation.complex_of_rooted_direction_system {τ : ι → WittCoordinateLift g} (h : theta_conjugation_relation a B τ) (h' : theta_conjugation_relation b B fun i => ((τ i).map Complex.im)⁻¹) (e : g + 1 ≤ R := by omega) :
    theta_conjugation_relation (5 * (a + b + 1)) B fun i => complex_of_rooted_direction_system (τ i) := fun p q => (theta_conjugation_relation.auxiliary_polynomial_bounds_pow hB (h.chain_of_injective_reindexing.mul hB h')
  (h.res_100.add hB ((h.chain_of_injective_reindexing.mul hB h').mul hB h.chain_of_injective_reindexing)).exi_106 h' (h'.mul hB h.chain_of_injective_reindexing).exi_106 p q).mono hB (by omega)
theorem theta_conjugation_relation.homogeneous_triple_comparison {x : ι → ℂ} (h : weighted_norm_bound a B x) : theta_conjugation_relation (0 + 0 + 0 + (a + 0)) B fun i => idempotent_glue_mul g (x i • (1 : WittCoordinateLift r)) :=
  (theta_conjugation_relation.auxiliary_polynomial_bounds_pow hB theta_conjugation_relation.exists_bounded_local_ideal_expansion theta_conjugation_relation.exists_bounded_local_ideal_expansion theta_conjugation_relation.exists_bounded_local_ideal_expansion fun p q => h.mul (theta_conjugation_relation.tendsto_of_flat_valuation_transfer p q)).sub' _ _
theorem theta_conjugation_relation.exists_algebraic_specialization_unit {τ : ι → WittCoordinateLift g} (h : ∀ i, τ i ∈ exi_130 g ∧ has_normalized_inverse_data (B i) (SiegelGeometry.complex_of_rooted_direction_system (τ i))) (e : g + 1 ≤ R := by omega) :
    theta_conjugation_relation (1 + 1 * 2) B τ := theta_conjugation_relation.theta_relation_of_weighted_norm ((weighted_norm_bound.const hB ((g : ℝ) + 1) (by positivity) (by exact_mod_cast e)).mul
  ((weighted_norm_bound.analytic_at_matrix_of hB).pow 2)) fun i => normalized_inverse_of_bound _ (h i).1 _ (one_le_two.trans (hB i).1) (h i).2
end
theorem nor_101 : ‖(2 : ℂ)⁻¹‖ ≤ 1 := by norm_num
theorem norm_inv_two_mul_i_le_one : ‖(2 * I)⁻¹‖ ≤ 1 := by norm_num
theorem rea_104 : ‖(2 : ℝ)⁻¹‖ ≤ 1 := by norm_num
theorem rat_norm_inv_two_le_one : ‖(2 : ℚ)⁻¹‖ ≤ 1 := by rw [← Rat.norm_cast_real]; norm_num
theorem exponent_bounds_of_two_le {B : ℝ} {R : ℕ} (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (h : 2 ≤ B) : B ≤ B ^ R ∧ 2 ≤ B ^ R ∧ (R : ℝ) ≤ B ^ R :=
  have a := le_self_pow₀ (one_le_two.trans h) (lt_of_lt_of_le (by norm_num) hR).ne'
  ⟨a, h.trans a, le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h R)⟩
theorem finite_log_norm_support {R c : ℕ} (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (h : c ≤ 65536) : R * c ≤ PolynomialMatrix_4.E 1 R :=
  PolynomialMatrix_4.valuation_comparison_of_relations hR (PolynomialMatrix_4.Le.mul (PolynomialMatrix_4.Le.measure_singleton_eq_zero le_rfl) (PolynomialMatrix_4.Le.bounded_projection_nat_cast h))

theorem analytic_polynomial_of_continuation (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) : analytic_specialization_bound := by
  intro g r R₀ hF₀
  have hl := hF₀.lin
  let ι := {x : ℝ × invariant_forms_submodule (g + r) × ℝ // x.2.1 ∈ weight_submonoid (g + r) ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧ |x.1| ≤ x.2.2 ∧ has_normalized_inverse_data x.2.2 (lift_paired_indices x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : finite_feature_condition R₀ B := fun i => i.2.2.1
  let T : ι → WittCoordinateLift (g + r) := fun i => exists_bounded_eval_multiple i.1.1 i.1.2.1
  have p1 : theta_conjugation_relation _ B T := (theta_conjugation_relation.exists_algebraic_specialization_unit hB fun i : ι => ⟨i.2.1, i.2.2.2.2⟩).add hB
    (theta_conjugation_relation.homogeneous_triple_comparison hB (weighted_norm_bound.self fun i => by simpa using i.2.2.2.1))
  have p2 : theta_conjugation_relation _ B fun i => local_component_lifting (T i) := p1.sub' _ _
  have projection_eq_of_bracket_eq_zero : theta_conjugation_relation _ B fun i => ((local_component_lifting (T i)).map im)⁻¹ := theta_conjugation_relation.theta_relation_of_weighted_norm (weighted_norm_bound.analytic_at_matrix_of hB) fun i => by
    rw [show local_component_lifting (T i) = local_component_lifting (sym i.1.2.1) from local_component_add_block _ _]
    refine exists_bounded_inverse_1 (cone_subset_transform_domain i.2.1).2.2 (zero_le_two.trans (hB i).1) fun x a => ?_
    have := coordinate_sq_le_imaginary_form l1 i.2.1 i.2.2.2.2 (Fin.append x 0) (Fin.castAdd r a)
    rwa [imaginary_quadratic_form_append_zero, Fin.append_left] at this
  have transpose_mul_form_eq_form_mul : theta_conjugation_relation _ B fun i => adjoint_conjugate_bracket_coordinates (T i) := p1.sub' _ _
  have closed_pair_orbit_bound : theta_conjugation_relation _ B fun i => elliptic_quotient_parameter (T i) := theta_conjugation_relation.exists_complementary_rank_minor hB (transpose_mul_form_eq_form_mul.chain_of_injective_reindexing.fg_adjoin_and_is_transcendence_basis hB (p2.chain_of_injective_reindexing.mul hB (projection_eq_of_bracket_eq_zero.mul hB transpose_mul_form_eq_form_mul.res_100))) (projection_eq_of_bracket_eq_zero.mul hB transpose_mul_form_eq_form_mul.res_100).exi_106
  have mul_vec_mem : theta_conjugation_relation _ B fun i => exists_nonzero_twisted_power_sum (elliptic_quotient_parameter (T i)).toRows₂ := theta_conjugation_relation.exists_nonzero_twisted_power_sum fun p q => closed_pair_orbit_bound (.inr p) q
  have meromorphic_data : theta_conjugation_relation _ B fun i => is_semisimple_ad_of_commuting (T i) := (p1.sub' _ _).add hB (((mul_vec_mem.trdeg_of_independent_coordinate_polynomials.mul hB transpose_mul_form_eq_form_mul).add hB (transpose_mul_form_eq_form_mul.trdeg_of_independent_coordinate_polynomials.mul hB mul_vec_mem)).smul nor_101)
  obtain ⟨c, k₁, hc⟩ := (theta_conjugation_relation.auxiliary_polynomial_bounds_pow hB (theta_conjugation_relation.auxiliary_polynomial_bounds_pow hB p1 theta_conjugation_relation.exists_bounded_local_ideal_expansion theta_conjugation_relation.exists_bounded_local_ideal_expansion meromorphic_data) theta_conjugation_relation.exists_bounded_local_ideal_expansion theta_conjugation_relation.exists_bounded_local_ideal_expansion
    (theta_conjugation_relation.exists_independent_test_columns hB (p2.complex_of_rooted_direction_system hB projection_eq_of_bracket_eq_zero).exists_nonzero_twisted_power_sum closed_pair_orbit_bound.exists_nonzero_twisted_power_sum)).norm_sq_mul_pow_le_sum_of_squares
  refine ⟨R₀ * c, finite_log_norm_support hF₀.exi_138 k₁, fun lam w hw => ⟨add_symmetric_glue_mem (cone_subset_transform_domain hw) (scalar_identity_is_symm _), fun γ hγ => ?_, fun B h1 h2 h3 => ?_⟩⟩
  · rw [exists_bounded_eval_multiple, exists_bounded_eval_multiple, sym_action_eq deriv_eq_sub_base_value γ w hw, (arithmetic_action_mem_and_projection exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply hγ (cone_subset_transform_domain hw)).2.2 _ (scalar_identity_is_symm _)]
  · have b := exponent_bounds_of_two_le hF₀.exi_138 h1
    have := hc ⟨(lam, w, B ^ R₀), hw, b.2, h2.trans b.1, normalized_inverse_mono h3 b.1⟩
    rw [pow_mul]
    exact ⟨fun p q => this (.inl (.inl p)) (.inl (.inl q)), fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inl q))),
      fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inr q))), fun p q => this (.inl (.inr p)) (.inl (.inr q))⟩

theorem normalized_inverse_transfer (l1 : coefficientNorm_1) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (g r R₀ : ℕ) (hF₀ : OrthogonalTripotentDecomposition (g + r) R₀) : ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧
    ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ lam B : ℝ, 2 ≤ B → |lam + 1| ≤ B →
    scaled_lift_condition lam T → has_normalized_inverse_data B (transfer_invariant_valuation_predicate T) → has_normalized_inverse_data (B ^ c) (complex_of_rooted_direction_system (up (lam + 1) T)) := by
  have hl := hF₀.lin
  let ι := {x : ℝ × WittCoordinateLift (g + r) × ℝ // x.2.1 ∈ theta_coordinate_value_pow_four_transform g r ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧
    |x.1 + 1| ≤ x.2.2 ∧ scaled_lift_condition x.1 x.2.1 ∧ has_normalized_inverse_data x.2.2 (transfer_invariant_valuation_predicate x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : finite_feature_condition R₀ B := fun i => i.2.2.1
  let T : ι → WittCoordinateLift (g + r) := fun i => i.1.2.1
  have hg : ∀ i : ι, has_normalized_inverse_data (B i) (bounded_aeval_of_common_denominator I (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting (T i)))) (I • exists_nonzero_twisted_power_sum (elliptic_quotient_parameter (T i)) - exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting (T i)) * elliptic_quotient_parameter (T i)))
      ((2 * I) • is_semisimple_ad_of_commuting (T i) - (2 : ℂ)⁻¹ • exists_nonzero_twisted_power_sum (bilinear_operation_bound (elliptic_quotient_parameter (T i)) (complex_of_rooted_direction_system (local_component_lifting (T i)) * elliptic_quotient_parameter (T i))))) := fun i =>
    (number_field_polynomial_data_2 g r _ i.2.1).2.2.1 ▸ i.2.2.2.2.2
  have evr_100 : ∀ i, has_normalized_inverse_data (B i) (complex_of_rooted_direction_system (local_component_lifting (T i))) := fun i p q => by
    have := hg i (spe_100 g r (.inl p)) (spe_100 g r (.inl q))
    rw [(lie_block_matrix_entries _ _ _ _).1] at this
    exact (norm_real _).ge.trans this
  have p1 : theta_conjugation_relation _ B fun i => complex_of_rooted_direction_system (local_component_lifting (T i)) := theta_conjugation_relation.theta_relation_of_weighted_norm (weighted_norm_bound.analytic_at_matrix_of hB) evr_100
  have p2 : theta_conjugation_relation _ B fun i => local_component_lifting (T i) := theta_conjugation_relation.exists_algebraic_specialization_unit hB fun i => ⟨i.2.1.2, evr_100 i⟩
  have projection_eq_of_bracket_eq_zero : theta_conjugation_relation _ B fun i => elliptic_quotient_parameter (T i) := theta_conjugation_relation.theta_relation_of_weighted_norm (weighted_norm_bound.analytic_at_matrix_of hB) fun i p q => by
    have := (abs_im_le_norm _).trans (hg i (spe_100 g r (.inl p)) (spe_100 g r (.inr (.inr q))))
    rw [(lie_block_matrix_entries _ _ _ _).2.1] at this
    simpa [exists_nonzero_twisted_power_sum] using this
  have transpose_mul_form_eq_form_mul : theta_conjugation_relation _ B fun i => (2 * I) • is_semisimple_ad_of_commuting (T i) - (2 : ℂ)⁻¹ • exists_nonzero_twisted_power_sum (bilinear_operation_bound (elliptic_quotient_parameter (T i)) (complex_of_rooted_direction_system (local_component_lifting (T i)) * elliptic_quotient_parameter (T i))) :=
    theta_conjugation_relation.theta_relation_of_weighted_norm (weighted_norm_bound.analytic_at_matrix_of hB) fun i p q => by
      have := hg i (spe_100 g r (.inr (.inl p))) (spe_100 g r (.inr (.inr q)))
      rwa [(lie_block_matrix_entries _ _ _ _).2.2] at this
  have closed_pair_orbit_bound := p1.mul hB projection_eq_of_bracket_eq_zero
  have mul_vec_mem : theta_conjugation_relation _ B fun i => bilinear_operation_bound (elliptic_quotient_parameter (T i)) (complex_of_rooted_direction_system (local_component_lifting (T i)) * elliptic_quotient_parameter (T i)) :=
    ((closed_pair_orbit_bound.trdeg_of_independent_coordinate_polynomials.mul hB theta_conjugation_relation.sec_103).mul hB projection_eq_of_bracket_eq_zero).fg_adjoin_and_is_transcendence_basis hB ((projection_eq_of_bracket_eq_zero.trdeg_of_independent_coordinate_polynomials.mul hB theta_conjugation_relation.sec_103).mul hB closed_pair_orbit_bound)
  have meromorphic_data : theta_conjugation_relation _ B fun i => is_semisimple_ad_of_commuting (T i) := ((transpose_mul_form_eq_form_mul.add hB (mul_vec_mem.exists_nonzero_twisted_power_sum.smul nor_101)).smul norm_inv_two_mul_i_le_one).congr fun i => by
    rw [sub_add_cancel, inv_smul_smul₀ (mul_ne_zero two_ne_zero I_ne_zero)]
  have eip_100 : theta_conjugation_relation _ B fun i => derivation_to_triples (local_component_lifting (T i)) * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter (T i)) := (theta_conjugation_relation.exists_independent_test_columns hB theta_conjugation_relation.tendsto_of_flat_valuation_transfer p2.exi_106).mul hB projection_eq_of_bracket_eq_zero.exists_nonzero_twisted_power_sum
  have h_loc_6805 : theta_conjugation_relation _ B fun i => exists_nonzero_twisted_power_sum (elliptic_quotient_parameter (T i)).toRows₂ := theta_conjugation_relation.exists_nonzero_twisted_power_sum fun p q => projection_eq_of_bracket_eq_zero (.inr p) q
  have bracket_quadratic_form_le : theta_conjugation_relation _ B fun i => field_range_le_of_ratios_generate (local_component_lifting (T i)) (elliptic_quotient_parameter (T i)) (is_semisimple_ad_of_commuting (T i)) :=
    (theta_conjugation_relation.auxiliary_polynomial_bounds_pow hB p2 eip_100 eip_100.trdeg_of_independent_coordinate_polynomials (meromorphic_data.fg_adjoin_and_is_transcendence_basis hB (((h_loc_6805.trdeg_of_independent_coordinate_polynomials.mul hB eip_100).add hB (eip_100.trdeg_of_independent_coordinate_polynomials.mul hB h_loc_6805)).smul nor_101))).sub' _ _
  have definable_formula_exists_arrays : theta_conjugation_relation _ B fun i => up (i.1.1 + 1) (T i) := (bracket_quadratic_form_le.congr fun i => ((ad_cube_apply_eq_ad_apply g r).1 _ i.2.1).1.symm).add hB
    (theta_conjugation_relation.homogeneous_triple_comparison hB (weighted_norm_bound.self fun i => by rw [norm_mul, norm_I, mul_one, norm_real]; exact i.2.2.2.1))
  have n1 := weighted_norm_bound.const hB ((g + r : ℕ) : ℝ) (Nat.cast_nonneg _) (Nat.cast_le.2 hF₀.s)
  have eva_104 : theta_conjugation_relation _ B fun i => ((up (i.1.1 + 1) (T i)).map im)⁻¹ := theta_conjugation_relation.theta_relation_of_weighted_norm
    ((weighted_norm_bound.linear_differential_operator_identity hB 1 1).add hB ((weighted_norm_bound.analytic_at_matrix_of hB).mul ((weighted_norm_bound.linear_differential_operator_identity hB 2 2).add hB ((weighted_norm_bound.linear_differential_operator_identity hB 2 2).mul (n1.mul
      (n1.mul ((weighted_norm_bound.analytic_at_matrix_of hB).pow _))))))) fun i =>
    normalized_inverse_bound l1 i.2.1 i.2.2.2.2.1 (zero_le_two.trans (hB i).1) (pow_nonneg (zero_le_two.trans (hB i).1) _) (evr_100 i)
      fun p q => definable_formula_exists_arrays.res_100 p q i
  obtain ⟨c', k₁, hc'⟩ := (definable_formula_exists_arrays.complex_of_rooted_direction_system hB eva_104).norm_sq_mul_pow_le_sum_of_squares
  refine ⟨R₀ * c', finite_log_norm_support hF₀.exi_138 k₁, fun T h1 lam B h2 h3 h4 h5 => ?_⟩
  have b := exponent_bounds_of_two_le hF₀.exi_138 h2
  rw [pow_mul]
  exact hc' ⟨(lam, T, B ^ R₀), h1, b.2, h3.trans b.1, h4, normalized_inverse_mono h5 b.1⟩

theorem exists_uniform_transform_bound_1 (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (g r R₀ : ℕ) (hF₀ : OrthogonalTripotentDecomposition (g + r) R₀) :
    ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ (lam B : ℝ)
    (γ : GermExpressionBound (g + r)), laurent_series_compatible γ → 2 ≤ B → |lam + 1| ≤ B → up lam T ∈ exi_130 (g + r) → has_normalized_inverse_data B (transfer_invariant_valuation_predicate (arithmeticAction_1 γ.1 T)) →
    has_normalized_inverse_data (B ^ c) (complex_of_rooted_direction_system (arithmeticAction_1 γ.1 (up (lam + 1) T))) := by
  obtain ⟨c, k₁, H⟩ := normalized_inverse_transfer l1 ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 g r R₀ hF₀
  refine ⟨c, k₁, fun T hT lam B γ hγ h1 h2 h3 h4 => ?_⟩
  obtain ⟨a1, -, a3⟩ := arithmetic_action_mem_and_projection exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply hγ hT
  have := (arithmetic_action_inv_cancel_2 exists_square_decomposition_of_quartic γ h3).1
  rw [up, a3 _ (scalar_identity_is_symm _)] at this ⊢
  exact H _ a1 lam B h1 h2 (coordinate_condition_of_lift_mem this) h4

theorem hypersurface_polynomial_bound (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (determinant_product_equations_of_pos : reduced_period_matrix_height_bounds) (g : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hR₀ : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀)
    (hg₀ : g ≤ R₀) (hc₀ : c⁻¹ ≤ R₀) : ∃ K : ℝ, K ≤ PolynomialMatrix_4.E 3 R₀ ∧ 1 ≤ K ∧ ∀ τ ∈ exi_130 g,
    ∀ (γ : GermExpressionBound g) (B : ℝ), 1 ≤ B → has_normalized_inverse_data B (complex_of_rooted_direction_system τ) → Med_100 c (arithmeticAction_1 γ.1 τ) → has_normalized_inverse_data (K * B) (integral_matrix_over_ring ℝ γ) := by
  obtain ⟨c', k₁, h', determinant_product_equations_of_pos⟩ := determinant_product_equations_of_pos g c hc R₀ hR₀ hg₀ hc₀
  have shifted_commutator_sandwich_eq_zero : 0 < c⁻¹ / c' := by positivity
  have mul_106 : 0 < c'⁻¹ / c' := by positivity
  refine ⟨1 + c⁻¹ / c' + c'⁻¹ / c', (by
    have exi_122 := fun j => PolynomialMatrix_4.abs_le_iterate.measure_singleton_eq_zero (j := j) (inv_nonneg.2 h'.le) (PolynomialMatrix_4.le_exp_bound_of_le (k := 2) k₁)
    have evr_100 := fun j => PolynomialMatrix_4.abs_le_iterate.measure_singleton_eq_zero (j := j) (inv_nonneg.2 hc.le) (PolynomialMatrix_4.le_iterated_bound 2 hc₀)
    refine PolynomialMatrix_4.le_exp_bound_of_le (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 2) hR₀ ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.hol_100
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), by linarith, fun τ hτ γ B hB hb hr => ?_⟩
  clear k₁ hc₀ hg₀ hR₀
  obtain ⟨⟨-, -, analytic_tensor_entry, -⟩, -⟩ := determinant_product_equations_of_pos _ hr
  have frame_residual : ∀ i, 0 < (arithmeticAction_1 γ.1 τ i i).im := fun i => hc.trans_le (hr.2.1 i)
  have yb : ∀ i, (arithmeticAction_1 γ.1 τ i i).im ≤ c'⁻¹ * B := fun i => by
    have e : integral_matrix_over_ring ℝ γ *ᵥ integral_matrix_over_ring ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = Pi.single (.inl i) 1 := by
      rw [mulVec_mulVec, ← integral_matrix_mul_2, mul_inv_cancel, real_matrix_map_one, one_mulVec]
    obtain ⟨a, ha⟩ : ∃ a, γ⁻¹.1 a (.inl i) ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [show integral_matrix_over_ring ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = 0 from funext fun a => by simp only [mulVec_single_one, col_apply, integral_matrix_over_ring, map_apply, h0, Int.cast_zero, Pi.zero_apply], mulVec_zero] at e
      simpa using congrFun e (.inl i)
    have a1 := (coordinate_sq_le_kernel l1 τ hτ B hb (integral_matrix_over_ring ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1) a).2
    rw [← norm_kernel_action_invariant exists_square_decomposition_of_quartic γ τ hτ, e, norm_kernel_single, mulVec_single_one] at a1
    have a2 : (1 : ℝ) ≤ (γ⁻¹.1 a (.inl i) : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs ha)
    have a3 : c' * finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ) (.inl i) (.inl i) ≤ (arithmeticAction_1 γ.1 τ i i).im⁻¹ :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) h'.le).trans (analytic_tensor_entry (.inl i) (.inl i))
    have le_one_sub_inv_mul : c' ≤ B * (arithmeticAction_1 γ.1 τ i i).im⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_left (a2.trans a1) h'.le, mul_le_mul_of_nonneg_left a3 (zero_le_one.trans hB)]
    rw [← div_eq_mul_inv, le_div_iff₀ (frame_residual i)] at le_one_sub_inv_mul
    rwa [le_inv_mul_iff₀ h']
  have bracket_quadratic_form_le : has_normalized_inverse_data ((1 + c⁻¹ / c' + c'⁻¹ / c') * B) (finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ)) := by
    rintro (i | i) j
    · have := (le_div_iff₀' h').2 ((analytic_tensor_entry (.inl i) j).trans (inv_anti₀ hc (hr.2.1 i)))
      exact this.trans (by nlinarith)
    · have := (le_div_iff₀' h').2 ((analytic_tensor_entry (.inr i) j).trans (yb i))
      exact this.trans (by rw [mul_div_right_comm]; nlinarith)
  have definable_formula_exists_arrays := normalized_inverse_mul_symplectic _ _ bracket_quadratic_form_le
  rw [finite_type_of_open_fiber_point, mul_neg, ← mul_assoc, J_squared, neg_one_mul, neg_neg] at definable_formula_exists_arrays
  have := quadratic_norm_descent_bound l1 τ _ hr.1 _ 1 (integral_matrix_over_ring ℝ γ) zero_le_one (fun p q => (hb p q).trans (by nlinarith)) definable_formula_exists_arrays
    (fun x => by rw [norm_kernel_action_invariant exists_square_decomposition_of_quartic γ τ hτ, one_pow, one_mul]) 1 le_rfl
  rwa [one_mul, mul_one] at this

theorem analytic_polynomial_of_matrix_data (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (determinant_product_equations_of_pos : reduced_period_matrix_height_bounds) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) : period_action_inverse_data_bounds := by
  intro g r c hc R₁ hF₁ hc₁
  obtain ⟨K, k₀, hK, H⟩ := hypersurface_polynomial_bound l1 exists_square_decomposition_of_quartic determinant_product_equations_of_pos g hc R₁ hF₁.exi_138 hF₁.matrix_evaluations_eq_on_domain hc₁
  have hF₀ := hF₁.up 3
  rw [← PolynomialMatrix_4.exp_iterate_add 1 3]
  generalize PolynomialMatrix_4.E 3 R₁ = R₀ at k₀ hF₀ ⊢
  have hl := hF₀.lin
  let ι := {x : WittCoordinateLift (g + r) × GermExpressionBound (g + r) × ℝ // x.1 ∈ theta_coordinate_value_pow_four_transform g r ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧ block_matrix_data x.2.2 x.1 ∧ laurent_series_compatible x.2.1 ∧
    period_matrix_bound_3 c (arithmeticAction_1 x.2.1.1 x.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : finite_feature_condition R₀ B := fun i => i.2.2.1
  choose γ₀ b s e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff using fun i : ι => exists_tensor_derivation_of_nondegenerate exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply i.2.2.2.2.1 i.2.1
  have p1 : theta_conjugation_relation _ B fun i => integral_matrix_over_ring ℝ (γ₀ i) := theta_conjugation_relation.theta_relation_of_weighted_norm ((weighted_norm_bound.const hB K (by linarith) k₀).mul (weighted_norm_bound.analytic_at_matrix_of hB)) fun i =>
    H _ i.2.1.2 _ _ (one_le_two.trans (hB i).1) i.2.2.2.1.1 (by have := i.2.2.2.2.2.2.1; rwa [e2 i] at this)
  have p2 := p1.mul hB (theta_conjugation_relation.theta_relation_of_weighted_norm (weighted_norm_bound.analytic_at_matrix_of hB) fun i : ι => i.2.2.2.1.2.1)
  have projection_eq_of_bracket_eq_zero : theta_conjugation_relation _ B fun i => exists_positive_trace_ratio (b i) := ((theta_conjugation_relation.theta_relation_of_weighted_norm (F := fun i : ι => elliptic_quotient_parameter (arithmeticAction_1 i.1.2.1.1 i.1.1)) (weighted_norm_bound.linear_differential_operator_identity hB 1 1)
    fun i => i.2.2.2.2.2.2.2.1).fg_adjoin_and_is_transcendence_basis hB p2).congr spe_100
  have transpose_mul_form_eq_form_mul : theta_conjugation_relation _ B fun i => (is_semisimple_ad_of_commuting (arithmeticAction_1 i.1.2.1.1 i.1.1)).map re := theta_conjugation_relation.theta_relation_of_weighted_norm (weighted_norm_bound.linear_differential_operator_identity hB 1 1) fun i => i.2.2.2.2.2.2.2.2
  have closed_pair_orbit_bound : theta_conjugation_relation _ B fun i => exists_positive_trace_ratio (s i) := ((transpose_mul_form_eq_form_mul.fg_adjoin_and_is_transcendence_basis hB (theta_conjugation_relation.theta_relation_of_weighted_norm (weighted_norm_bound.analytic_at_matrix_of hB) fun i : ι => i.2.2.2.1.2.2).chain_of_injective_reindexing).fg_adjoin_and_is_transcendence_basis hB
    ((((p2.trdeg_of_independent_coordinate_polynomials.mul hB theta_conjugation_relation.sec_103).mul hB projection_eq_of_bracket_eq_zero).fg_adjoin_and_is_transcendence_basis hB ((projection_eq_of_bracket_eq_zero.trdeg_of_independent_coordinate_polynomials.mul hB theta_conjugation_relation.sec_103).mul hB p2)).smul rea_104)).congr finite_prime_condition_of_max_valuation_diff
  have bracket_quadratic_form_le : theta_conjugation_relation _ B fun i => exists_derivation_over_algebraic_extension (γ₀ i).1 := fun p q => (p1 p q).hei_100 fun i =>
    ((Int.norm_cast_rat _).trans (Int.norm_cast_real _).symm).le
  have eva_104 : theta_conjugation_relation _ B b := fun p q => (projection_eq_of_bracket_eq_zero p q).hei_100 fun i => (Rat.norm_cast_real _).ge
  have normal_level_polynomial_bound : theta_conjugation_relation _ B s := fun p q => (closed_pair_orbit_bound p q).hei_100 fun i => (Rat.norm_cast_real _).ge
  have definable_determinant_product_equations := eva_104.trdeg_of_independent_coordinate_polynomials.mul hB (theta_conjugation_relation.sec_103 (g := g) (E := ℚ))
  have h_loc_15742 : theta_conjugation_relation _ B fun i => rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension (γ₀ i).1) (b i) (s i) := theta_conjugation_relation.sub' (theta_conjugation_relation.auxiliary_polynomial_bounds_pow hB bracket_quadratic_form_le (theta_conjugation_relation.exists_independent_test_columns hB theta_conjugation_relation.exists_bounded_local_ideal_expansion eva_104)
    (theta_conjugation_relation.exists_complementary_rank_minor hB (definable_determinant_product_equations.mul hB bracket_quadratic_form_le).exi_106 theta_conjugation_relation.exists_bounded_local_ideal_expansion)
    (theta_conjugation_relation.auxiliary_polynomial_bounds_pow hB theta_conjugation_relation.tendsto_of_flat_valuation_transfer (normal_level_polynomial_bound.fg_adjoin_and_is_transcendence_basis hB ((definable_determinant_product_equations.mul hB eva_104).smul rat_norm_inv_two_le_one)) theta_conjugation_relation.exists_bounded_local_ideal_expansion theta_conjugation_relation.tendsto_of_flat_valuation_transfer)) _ _
  have definable_exists_det_product : theta_conjugation_relation _ B fun i => i.1.2.1.1 := fun p q => ((h_loc_15742.congr e1) p q).hei_100 fun i => (Int.norm_cast_rat _).ge
  have h_loc_2431 : theta_conjugation_relation _ B fun i => i.1.2.1⁻¹.1 := (theta_conjugation_relation.sec_103.exi_106.mul hB definable_exists_det_product.trdeg_of_independent_coordinate_polynomials).mul hB theta_conjugation_relation.sec_103
  obtain ⟨e, k₁, he⟩ := (theta_conjugation_relation.exists_independent_test_columns hB definable_exists_det_product h_loc_2431).norm_sq_mul_pow_le_sum_of_squares
  refine ⟨R₀ * e, finite_log_norm_support hF₀.exi_138 k₁, fun T h1 γ B h2 h3 h4 h5 => ?_⟩
  have x := exponent_bounds_of_two_le hF₀.exi_138 h2
  have := he ⟨(T, γ, B ^ R₀), h1, x.2, ⟨normalized_inverse_mono h3.1 x.1, normalized_inverse_mono h3.2.1 x.1, normalized_inverse_mono h3.2.2 x.1⟩, h4, h5⟩
  rw [pow_mul]
  exact ⟨fun p q => this p (.inl q), fun p q => this p (.inr q)⟩

theorem valuation_of_arithmetic_action (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (valuation_aeval_eq_one_map : action_and_inverse_uniform_bounds) (G R₀ : ℕ) (hF₀ : OrthogonalTripotentDecomposition G R₀) : ∃ C : ℝ, C ≤ PolynomialMatrix_4.E 1 R₀ ∧
    1 ≤ C ∧ ∀ τ ∈ exi_130 G, ∀ τ' ∈ exi_130 G, ∀ (α α' κ : GermExpressionBound G) (B K : ℝ),
    1 ≤ K → has_normalized_inverse_data B (complex_of_rooted_direction_system (arithmeticAction_1 α.1 τ)) → has_normalized_inverse_data B (complex_of_rooted_direction_system (arithmeticAction_1 α'.1 τ')) → Eqv K τ' (arithmeticAction_1 κ.1 τ) → has_normalized_inverse_data (C * B * K) (α' * κ * α⁻¹).1 := by
  obtain ⟨C, k₁, hC, E⟩ := valuation_aeval_eq_one_map G R₀ hF₀.exi_138 hF₀.s
  have am : ∀ (γ : GermExpressionBound G), ∀ τ ∈ exi_130 G, arithmeticAction_1 γ.1 τ ∈ exi_130 G := fun γ τ h => by
    rw [(exists_square_decomposition_of_quartic G).1]; exact (((exists_square_decomposition_of_quartic G).2.2.2 _ ((exists_square_decomposition_of_quartic G).2.1 γ).1).2 τ h).1
  refine ⟨C, k₁, hC, fun τ h τ' h' α α' κ B K hK evr_100 blm_100 e p q => ?_⟩
  have := ((E _ (am α τ h)).2.2.2 _ (am α' τ' h')).1 B K (integral_matrix_over_ring ℝ (α' * κ * α⁻¹)) (by linarith) evr_100 blm_100 (fun x => ?_) p q
  · rw [Int.norm_eq_abs]; exact this
  have a1 := (E τ h).1 α (integral_matrix_over_ring ℝ α⁻¹ *ᵥ x)
  rw [mulVec_mulVec, ← integral_matrix_mul_2, mul_inv_cancel, real_matrix_map_one, one_mulVec] at a1
  rw [integral_matrix_mul_2, integral_matrix_mul_2, ← mulVec_mulVec, ← mulVec_mulVec, (E τ' h').1, a1]
  have a2 : norm_kernel_descent τ' _ ≤ K * norm_kernel_descent (arithmeticAction_1 κ.1 τ) _ := (e (integral_matrix_over_ring ℝ κ *ᵥ integral_matrix_over_ring ℝ α⁻¹ *ᵥ x)).2
  rw [(E τ h).1] at a2
  exact a2.trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_kernel_nonneg τ h _))

theorem exists_bounded_growth_exponent (c₀ c₁ c₂ c₄ : ℕ) (C : ℝ) (R₀ : ℕ) (hR₀ : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (k₀ : c₀ ≤ R₀) (k₁ : c₁ ≤ R₀) (k₂ : c₂ ≤ R₀)
    (k₄ : c₄ ≤ R₀) (h0 : 0 ≤ C) (hle_110 : C ≤ R₀) : ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧ ∀ X Y : ℝ, 2 ≤ X →
    Y = c₂ * ((X + X ^ c₁) ^ c₀ + X * X ^ c₁ + 1) + 4 * (X ^ c₁ + 2 * X + 2) + C → 2 * (Y + Y ^ c₄) ≤ X ^ c := by
  have hB : finite_feature_condition 0 fun i : {X : ℝ // 2 ≤ X} => i.1 := fun i => ⟨i.2, Nat.cast_zero.trans_le (zero_le_two.trans i.2)⟩
  have x := weighted_norm_bound.analytic_at_matrix_of hB
  have w := x.pow c₁
  have y := (((weighted_norm_bound.linear_differential_operator_identity hB (c₂ : ℝ) c₂).mul (((((x.add hB w).pow c₀).add hB (x.mul w))).add hB (weighted_norm_bound.linear_differential_operator_identity hB 1 1))).add hB
    ((weighted_norm_bound.linear_differential_operator_identity hB 4 4).mul ((w.add hB ((weighted_norm_bound.linear_differential_operator_identity hB 2 2).mul x)).add hB (weighted_norm_bound.linear_differential_operator_identity hB 2 2)))).add hB
    (weighted_norm_bound.linear_differential_operator_identity hB C R₀ ((Real.norm_of_nonneg h0).trans_le hle_110))
  have hc := (weighted_norm_bound.linear_differential_operator_identity hB 2 2).mul (y.add hB (y.pow c₄))
  refine ⟨_, ?_, fun X Y hX e =>
    (congrArg (fun Y => 2 * (Y + Y ^ c₄)) e).trans_le ((le_abs_self _).trans (hc ⟨X, hX⟩))⟩
  exact (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 k₀)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 k₁)
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 k₂)
    have def_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 k₄)
    have par_102 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 (le_refl R₀))
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible exact def_100 _
      | with_reducible exact par_102 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done))

end is_admissible_matrix.galois_equivariant_correspondence_growth.N
