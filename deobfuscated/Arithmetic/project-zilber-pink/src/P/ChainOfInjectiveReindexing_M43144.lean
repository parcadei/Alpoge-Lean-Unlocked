import P.MulVecMemIdeal_M34291
import P.ConstantProdPowPredEqOne_M78394
import P.ValuationAevalEqOneMap_M30243
import P.ExistsBallEventuallyRegular_M33608
import P.TrdegOfIndependentCoordinatePolynomial_M14916
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility)
open MvPolynomial (eval)
open is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3 (exists_bounded_eval_multiple block_matrix_data theta_stabilizer_action_norm_bound)
variable {g r : ℕ}

def up (lam : ℝ) (T : WittCoordinateLift (g + r)) : WittCoordinateLift (g + r) := T + idempotent_glue_mul g (((lam : ℂ) * I) • (1 : WittCoordinateLift r))
@[simp] theorem glue_mul_cast_add_left (S : WittCoordinateLift r) (i : Fin g) (b : Fin (g + r)) : idempotent_glue_mul g S (Fin.castAdd r i) b = 0 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> simp [idempotent_glue_mul]
@[simp] theorem glue_mul_cast_add_right (S : WittCoordinateLift r) (i : Fin g) (b : Fin (g + r)) : idempotent_glue_mul g S b (Fin.castAdd r i) = 0 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> simp [idempotent_glue_mul]
@[simp] theorem glue_mul_nat_add (S : WittCoordinateLift r) (i j : Fin r) : idempotent_glue_mul g S (Fin.natAdd g i) (Fin.natAdd g j) = S i j := by simp [idempotent_glue_mul]
theorem matrix_ext_blocks_1 {R : Type} {A B : Matrix (Fin (g + r)) (Fin (g + r)) R}
    (h1 : ∀ i b, A (Fin.castAdd r i) b = B (Fin.castAdd r i) b) (h2 : ∀ i b, A b (Fin.castAdd r i) = B b (Fin.castAdd r i))
    (h3 : ∀ i j, A (Fin.natAdd g i) (Fin.natAdd g j) = B (Fin.natAdd g i) (Fin.natAdd g j)) : A = B := by
  ext a b
  refine Fin.addCases (fun i => h1 i b) (fun i => ?_) a
  exact Fin.addCases (fun j => h2 j _) (fun j => h3 i j) b
theorem idempotent_glue_add (S S' : WittCoordinateLift r) : idempotent_glue_mul g S + idempotent_glue_mul g S' = idempotent_glue_mul g (S + S') := matrix_ext_blocks_1 (by simp) (by simp) (by simp)
theorem idempotent_glue_zero : idempotent_glue_mul g (0 : WittCoordinateLift r) = 0 := matrix_ext_blocks_1 (by simp) (by simp) (by simp)
theorem symmetric_block_extension {S : WittCoordinateLift r} (h : S.IsSymm) : (idempotent_glue_mul g S).IsSymm :=
  matrix_ext_blocks_1 (by simp) (by simp) fun i j => by simp [h.apply]
theorem scalar_identity_is_symm (c : ℂ) : (c • (1 : WittCoordinateLift r)).IsSymm := isSymm_one.smul c
theorem local_component_add_block (T : WittCoordinateLift (g + r)) (S : WittCoordinateLift r) : local_component_lifting (T + idempotent_glue_mul g S) = local_component_lifting T := by ext i j; simp [local_component_lifting]
theorem add_symmetric_glue_mem {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) {S : WittCoordinateLift r} (hS : S.IsSymm) : T + idempotent_glue_mul g S ∈ theta_coordinate_value_pow_four_transform g r :=
  ⟨h.1.add (symmetric_block_extension hS), by have := local_component_add_block T S; unfold local_component_lifting at this; rw [this]; exact h.2⟩
theorem submatrix_mem_cone {G G' : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) {τ : WittCoordinateLift G} (h : τ ∈ exi_130 G) :
    τ.submatrix ι ι ∈ exi_130 G' := ⟨h.1.submatrix ι, h.2.submatrix hι⟩
theorem cone_subset_transform_domain {T : WittCoordinateLift (g + r)} (h : T ∈ exi_130 (g + r)) : T ∈ theta_coordinate_value_pow_four_transform g r :=
  ⟨h.1, submatrix_mem_cone (Fin.castAdd_injective _ _) h⟩
theorem up_mem_transform {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) (lam : ℝ) : up lam T ∈ theta_coordinate_value_pow_four_transform g r := add_symmetric_glue_mem h (scalar_identity_is_symm _)
theorem up_add_glue_neg_eq_self (lam : ℝ) (T : WittCoordinateLift (g + r)) : up lam T + idempotent_glue_mul g (-((lam : ℂ) * I) • (1 : WittCoordinateLift r)) = T := by
  rw [up, add_assoc, idempotent_glue_add, neg_smul, add_neg_cancel, idempotent_glue_zero, add_zero]

theorem arithmetic_action_mem_and_projection (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) {γ : GermExpressionBound (g + r)} (hγ : laurent_series_compatible γ) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    arithmeticAction_1 γ.1 T ∈ theta_coordinate_value_pow_four_transform g r ∧ local_component_lifting (arithmeticAction_1 γ.1 T) = arithmeticAction_1 (algebraic_descent_of_valuation_tests γ.1) (local_component_lifting T) ∧
      ∀ S : WittCoordinateLift r, S.IsSymm → arithmeticAction_1 γ.1 (T + idempotent_glue_mul g S) = arithmeticAction_1 γ.1 T + idempotent_glue_mul g S := by
  obtain ⟨γ₀, h0, b, c, hc, e⟩ := (((dot_product_singleton_words g r).1 ℚ).1 _).1 ((dot_product_singleton_words g r).2.2.1 γ hγ).1
  have e0 : exists_derivation_over_algebraic_extension (algebraic_descent_of_valuation_tests γ.1) = γ₀ := (congrArg algebraic_descent_of_valuation_tests e).trans (((dot_product_singleton_words g r).1 ℚ).2.2 γ₀ h0 b c).1
  obtain ⟨t1, t2, -, integral_base_of_positive_level⟩ := (ad_cube_apply_eq_ad_apply g r).1 T hT
  have h_lt_532 : upper_half_plane_action γ₀ (local_component_lifting T) ∈ exi_130 g := (((exists_square_decomposition_of_quartic g).2.2.2 γ₀ h0).2 _ hT.2).1
  have s0 : (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (toR γ₀ * elliptic_quotient_parameter T))).IsSymm := by
    refine IsSymm.map (IsSymm.add (hc.map _) (IsSymm.smul ?_ _)) _
    simp only [IsSymm, bilinear_operation_bound, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  have key : ∀ s : WittCoordinateLift r, s.IsSymm → arithmeticAction_1 γ.1 (field_range_le_of_ratios_generate (local_component_lifting T) (elliptic_quotient_parameter T) s) = field_range_le_of_ratios_generate (upper_half_plane_action γ₀ (local_component_lifting T)) (toR γ₀ * elliptic_quotient_parameter T + exists_positive_trace_ratio b)
      (s + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (toR γ₀ * elliptic_quotient_parameter T))) := fun s hs => by
    rw [(exists_square_decomposition_of_quartic _).1, e]; exact ((ad_cube_apply_eq_ad_apply g r).2.1 _ hT.2 _ s hs).2.2.2.2 γ₀ h0 b c hc
  have shifted_commutator_sandwich_eq_zero := key _ t2
  rw [t1] at shifted_commutator_sandwich_eq_zero
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 _ h_lt_532 (toR γ₀ * elliptic_quotient_parameter T + exists_positive_trace_ratio b) _ (t2.add s0)
  rw [← shifted_commutator_sandwich_eq_zero] at u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero u4
  refine ⟨u1, by rw [mem_subfield_of_algebraic_sequence, (exists_square_decomposition_of_quartic g).1, e0], fun S hS => ?_⟩
  rw [integral_base_of_positive_level, key _ (t2.add hS), ((ad_cube_apply_eq_ad_apply g r).1 _ u1).2.2.2, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, add_right_comm]

theorem exists_upper_left_block_representation (dot_product_singleton_words : matrix_translation_half_bound) {Γ : Type} [Group Γ] (ρ : Γ →* GermExpressionBound (g + r)) (h : ∀ γ, laurent_series_compatible (ρ γ)) :
    ∃ π : Γ →* GermExpressionBound g, ∀ γ, (π γ).1 = algebraic_descent_of_valuation_tests (ρ γ).1 := by
  choose π b c h1 h2 using fun γ => ((dot_product_singleton_words g r).2.2.1 _ (h γ)).2
  have tm : ∀ {G : ℕ} (A B : upper_half_plane_relation G ℤ), exists_derivation_over_algebraic_extension (A * B) = exists_derivation_over_algebraic_extension A * exists_derivation_over_algebraic_extension B := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
  have sp : ∀ δ : GermExpressionBound g, exists_derivation_over_algebraic_extension δ.1 ∈ symplecticGroup (Fin g) ℚ := fun δ => SymplecticGroup.map_mem δ.2 (Int.castRingHom ℚ)
  refine ⟨MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_), h1⟩
  have e1 : exists_derivation_over_algebraic_extension (ρ (γ * δ)).1 = exists_derivation_over_algebraic_extension (ρ γ).1 * exists_derivation_over_algebraic_extension (ρ δ).1 := by rw [map_mul]; exact tm _ _
  rw [h2, h2, h2, (((dot_product_singleton_words g r).1 ℚ).2.2 _ (sp _) _ _).2.1] at e1
  have e2 := congrArg algebraic_descent_of_valuation_tests e1
  rw [(((dot_product_singleton_words g r).1 ℚ).2.2 _ (sp _) _ _).1, (((dot_product_singleton_words g r).1 ℚ).2.2 _ (mul_mem (sp _) (sp _)) _ _).1, ← tm] at e2
  exact e2

theorem padic_subfield_iff_matrix_identities (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (lam : ℝ) :
    up lam T ∈ exi_130 (g + r) ↔ ((is_semisimple_ad_of_commuting T).map im + lam • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  obtain ⟨-, t2, -, integral_base_of_positive_level⟩ := (ad_cube_apply_eq_ad_apply g r).1 T hT
  rw [((ad_cube_apply_eq_ad_apply g r).1 _ (up_mem_transform hT lam)).2.2.1, up, integral_base_of_positive_level, ((ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting T) hT.2 _ _ (t2.add (scalar_identity_is_symm _))).2.2.2.1]
  congr! 1
  ext i j
  by_cases e : i = j <;> simp [e]

theorem coordinate_sq_le_imaginary_form (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) {B : ℝ} (hB : has_normalized_inverse_data B (complex_of_rooted_direction_system τ)) (x : Fin g → ℝ) (a : Fin g) :
    x a ^ 2 ≤ B * (x ⬝ᵥ τ.map im *ᵥ x) := by
  have := (coordinate_sq_le_kernel l1 τ h B hB (Sum.elim (τ.map re *ᵥ x) x) (.inr a)).2
  rwa [period_quadratic_form_decomposition τ h.1, sub_self, zero_dotProduct, zero_add] at this
theorem imaginary_quadratic_form_append_zero (T : WittCoordinateLift (g + r)) (x : Fin g → ℝ) :
    Fin.append x (0 : Fin r → ℝ) ⬝ᵥ T.map im *ᵥ Fin.append x 0 = x ⬝ᵥ (local_component_lifting T).map im *ᵥ x := by
  simp [dotProduct, mulVec, Fin.sum_univ_add, local_component_lifting]
theorem imaginary_form_up_add_one (lam : ℝ) (T : WittCoordinateLift (g + r)) (x : Fin (g + r) → ℝ) : x ⬝ᵥ (up (lam + 1) T).map im *ᵥ x =
    x ⬝ᵥ (up lam T).map im *ᵥ x + ∑ j, x (Fin.natAdd g j) ^ 2 := by
  have : (up (lam + 1) T).map im = (up lam T).map im + diagonal (Fin.append (0 : Fin g → ℝ) fun _ => 1) := by
    refine matrix_ext_blocks_1 (fun i b => by simp [up, diagonal_apply]) (fun i b => ?_) fun i j => ?_
    · by_cases e : b = Fin.castAdd r i <;> simp [up, diagonal_apply, e]
    · by_cases e : i = j <;> simp [up, diagonal_apply, e, add_assoc]
  rw [this, add_mulVec, dotProduct_add]
  simp [dotProduct, mulVec_diagonal, Fin.sum_univ_add, sq]
def scaled_lift_condition (lam : ℝ) (T : WittCoordinateLift (g + r)) : Prop := ∀ x : Fin (g + r) → ℝ, 0 ≤ x ⬝ᵥ (up lam T).map im *ᵥ x
theorem coordinate_condition_of_lift_mem {lam : ℝ} {T : WittCoordinateLift (g + r)} (h : up lam T ∈ exi_130 (g + r)) : scaled_lift_condition lam T := fun x => by
  simpa using h.2.posSemidef.dotProduct_mulVec_nonneg x
theorem append_zero_eq_sub_tail (x : Fin (g + r) → ℝ) : Fin.append (fun i => x (Fin.castAdd r i)) (0 : Fin r → ℝ) =
    x - Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j) := by
  funext a
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp
theorem lift_mem_polynomial_cone {lam : ℝ} {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (h : scaled_lift_condition lam T) : up (lam + 1) T ∈ exi_130 (g + r) := by
  have hs := (up_mem_transform hT (lam + 1)).1
  refine ⟨hs, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (hs.map im)) fun x hx => ?_⟩
  rw [star_trivial]
  by_cases e : ∀ j, x (Fin.natAdd g j) = 0
  · have e1 : Fin.append (fun i => x (Fin.castAdd r i)) (0 : Fin r → ℝ) = x := by
      funext a
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp [e]
    rw [← e1, imaginary_quadratic_form_append_zero, up, local_component_add_block]
    have := hT.2.2.dotProduct_mulVec_pos (x := fun i => x (Fin.castAdd r i)) fun e2 => hx (by
      funext a
      exact Fin.addCases (fun i => congrFun e2 i) (fun i => e i) a)
    rwa [star_trivial] at this
  · push Not at e
    obtain ⟨j, hj⟩ := e
    rw [imaginary_form_up_add_one]
    exact add_pos_of_nonneg_of_pos (h x)
      (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by positivity⟩)
theorem normalized_inverse_bound (l1 : coefficientNorm_1) {lam B M : ℝ} {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (h : scaled_lift_condition lam T) (h0 : 0 ≤ B) (h1 : 0 ≤ M)
    (hB : has_normalized_inverse_data B (complex_of_rooted_direction_system (local_component_lifting T))) (hM : has_normalized_inverse_data M ((up (lam + 1) T).map im)) :
    has_normalized_inverse_data (1 + B * (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M)))) ((up (lam + 1) T).map im)⁻¹ := by
  have hQ := lift_mem_polynomial_cone hT h
  refine exists_bounded_inverse_1 hQ.2 (by positivity) fun x a => ?_
  have q0 := coordinate_condition_of_lift_mem hQ
  have a1 : ∀ j, x (Fin.natAdd g j) ^ 2 ≤ x ⬝ᵥ (up (lam + 1) T).map im *ᵥ x := fun j => by
    rw [imaginary_form_up_add_one]
    exact le_add_of_nonneg_of_le (h x)
      (Finset.single_le_sum (f := fun j => x (Fin.natAdd g j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have a2 := gram_form_of_unit_bounds hM (x := Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j)) fun b =>
    Fin.addCases (fun i => by simpa using q0 x) (fun j => by simpa using a1 j) b
  have a3 := imaginary_quadratic_form_append_zero (up (lam + 1) T) fun i => x (Fin.castAdd r i)
  have le_one_sub_inv_mul := q0 (x + Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j))
  have iterate_two_pow_le_ack := q0 x
  rw [append_zero_eq_sub_tail, show local_component_lifting (up (lam + 1) T) = local_component_lifting T from local_component_add_block _ _] at a3
  rw [Fintype.card_fin] at a2
  generalize (up (lam + 1) T).map im = Q at a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack ⊢
  generalize (Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j)) = y at a2 a3 le_one_sub_inv_mul
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a3 le_one_sub_inv_mul
  have iterate_ack_le_higher_ack : 0 ≤ B * (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M))) * (x ⬝ᵥ Q *ᵥ x) := by positivity
  refine Fin.addCases (fun i => ?_) (fun j => by linarith [a1 j]) a
  have a7 := coordinate_sq_le_imaginary_form l1 (show local_component_lifting T ∈ exi_130 g from hT.2) hB (fun i => x (Fin.castAdd r i)) i
  have iterate_ack_six_le_ack_eight := mul_le_mul_of_nonneg_left (show (fun i => x (Fin.castAdd r i)) ⬝ᵥ (local_component_lifting T).map im *ᵥ (fun i => x (Fin.castAdd r i))
    ≤ (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M))) * (x ⬝ᵥ Q *ᵥ x) by linarith) h0
  linarith

section
variable {ι : Type} {B : ι → ℝ} (hB : ∀ i, 2 ≤ B i)
theorem theta_conjugation_relation.theta_relation_of_weighted_norm {m n E : Type} [NormedRing E] {F : ι → Matrix m n E} {K : ι → ℝ} (h : weighted_norm_bound B K) (e : ∀ i, has_normalized_inverse_data (K i) (F i)) :
    theta_conjugation_relation B F := fun p q => h.hei_100 fun i => (e i p q).trans (le_abs_self _)
theorem theta_conjugation_relation.chain_of_injective_reindexing {m n : Type} {F : ι → Matrix m n ℂ} (h : theta_conjugation_relation B F) : theta_conjugation_relation B fun i => (F i).map re := h.map abs_re_le_norm
theorem theta_conjugation_relation.res_100 {m n : Type} {F : ι → Matrix m n ℂ} (h : theta_conjugation_relation B F) : theta_conjugation_relation B fun i => (F i).map im := h.map abs_im_le_norm
theorem theta_conjugation_relation.exists_nonzero_twisted_power_sum {m n : Type} {F : ι → Matrix m n ℝ} (h : theta_conjugation_relation B F) : theta_conjugation_relation B fun i => exists_nonzero_twisted_power_sum (F i) := h.map fun x => (norm_real x).le
include hB
theorem weighted_norm_bound.analytic_at_matrix_of : weighted_norm_bound B B := weighted_norm_bound.self fun i => (Real.norm_of_nonneg (zero_le_two.trans (hB i))).le
theorem theta_conjugation_relation.complex_of_rooted_direction_system {τ : ι → WittCoordinateLift g} (h : theta_conjugation_relation B τ) (h' : theta_conjugation_relation B fun i => ((τ i).map Complex.im)⁻¹) : theta_conjugation_relation B fun i => complex_of_rooted_direction_system (τ i) :=
  theta_conjugation_relation.auxiliary_polynomial_bounds_pow (h.chain_of_injective_reindexing.mul hB h') (h.res_100.add hB ((h.chain_of_injective_reindexing.mul hB h').mul hB h.chain_of_injective_reindexing)).exi_106 h' (h'.mul hB h.chain_of_injective_reindexing).exi_106
theorem theta_conjugation_relation.homogeneous_triple_comparison {c : ι → ℂ} (h : weighted_norm_bound B c) : theta_conjugation_relation B fun i => idempotent_glue_mul g (c i • (1 : WittCoordinateLift r)) :=
  (theta_conjugation_relation.auxiliary_polynomial_bounds_pow (theta_conjugation_relation.const hB 0) (theta_conjugation_relation.const hB 0) (theta_conjugation_relation.const hB 0) fun p q => h.mul (weighted_norm_bound.const hB ((1 : WittCoordinateLift r) p q))).sub' _ _
theorem theta_conjugation_relation.exists_algebraic_specialization_unit {τ : ι → WittCoordinateLift g} (h : ∀ i, τ i ∈ exi_130 g ∧ has_normalized_inverse_data (B i) (SiegelGeometry.complex_of_rooted_direction_system (τ i))) : theta_conjugation_relation B τ :=
  theta_conjugation_relation.theta_relation_of_weighted_norm ((weighted_norm_bound.const hB ((g : ℝ) + 1)).mul ((weighted_norm_bound.analytic_at_matrix_of hB).pow hB 2)) fun i =>
    normalized_inverse_of_bound _ (h i).1 _ (one_le_two.trans (hB i)) (h i).2
end

theorem exists_uniform_lattice_bound_1 (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) : theta_stabilizer_action_norm_bound := by
  intro g r
  let ι := {x : ℝ × invariant_forms_submodule (g + r) × ℝ // x.2.1 ∈ weight_submonoid (g + r) ∧ 2 ≤ x.2.2 ∧ |x.1| ≤ x.2.2 ∧ has_normalized_inverse_data x.2.2 (lift_paired_indices x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  let T : ι → WittCoordinateLift (g + r) := fun i => exists_bounded_eval_multiple i.1.1 i.1.2.1
  have p1 : theta_conjugation_relation B T := (theta_conjugation_relation.exists_algebraic_specialization_unit hB fun i : ι => ⟨i.2.1, i.2.2.2.2⟩).add hB
    (theta_conjugation_relation.homogeneous_triple_comparison hB (weighted_norm_bound.self fun i => by simpa using i.2.2.2.1))
  have p2 : theta_conjugation_relation B fun i => local_component_lifting (T i) := p1.sub' _ _
  have projection_eq_of_bracket_eq_zero : theta_conjugation_relation B fun i => ((local_component_lifting (T i)).map im)⁻¹ := theta_conjugation_relation.theta_relation_of_weighted_norm (weighted_norm_bound.analytic_at_matrix_of hB) fun i => by
    rw [show local_component_lifting (T i) = local_component_lifting (sym i.1.2.1) from local_component_add_block _ _]
    refine exists_bounded_inverse_1 (cone_subset_transform_domain i.2.1).2.2 (zero_le_two.trans (hB i)) fun x a => ?_
    have := coordinate_sq_le_imaginary_form l1 i.2.1 i.2.2.2.2 (Fin.append x 0) (Fin.castAdd r a)
    rwa [imaginary_quadratic_form_append_zero, Fin.append_left] at this
  have transpose_mul_form_eq_form_mul : theta_conjugation_relation B fun i => adjoint_conjugate_bracket_coordinates (T i) := p1.sub' _ _
  have closed_pair_orbit_bound : theta_conjugation_relation B fun i => elliptic_quotient_parameter (T i) := by
    rintro (p | p) q
    exacts [(transpose_mul_form_eq_form_mul.chain_of_injective_reindexing.fg_adjoin_and_is_transcendence_basis hB (p2.chain_of_injective_reindexing.mul hB (projection_eq_of_bracket_eq_zero.mul hB transpose_mul_form_eq_form_mul.res_100))) p q, (projection_eq_of_bracket_eq_zero.mul hB transpose_mul_form_eq_form_mul.res_100).exi_106 p q]
  have mul_vec_mem : theta_conjugation_relation B fun i => exists_nonzero_twisted_power_sum (elliptic_quotient_parameter (T i)).toRows₂ := theta_conjugation_relation.exists_nonzero_twisted_power_sum fun p q => closed_pair_orbit_bound (.inr p) q
  have meromorphic_data : theta_conjugation_relation B fun i => is_semisimple_ad_of_commuting (T i) := (p1.sub' _ _).add hB (((mul_vec_mem.trdeg_of_independent_coordinate_polynomials.mul hB transpose_mul_form_eq_form_mul).add hB (transpose_mul_form_eq_form_mul.trdeg_of_independent_coordinate_polynomials.mul hB mul_vec_mem)).smul hB _)
  obtain ⟨c, hc⟩ := (theta_conjugation_relation.auxiliary_polynomial_bounds_pow (theta_conjugation_relation.auxiliary_polynomial_bounds_pow p1 (theta_conjugation_relation.const hB 0) (theta_conjugation_relation.const hB 0) meromorphic_data) (theta_conjugation_relation.const hB 0) (theta_conjugation_relation.const hB 0)
    (theta_conjugation_relation.exists_independent_test_columns (p2.complex_of_rooted_direction_system hB projection_eq_of_bracket_eq_zero).exists_nonzero_twisted_power_sum closed_pair_orbit_bound.exists_nonzero_twisted_power_sum)).norm_sq_mul_pow_le_sum_of_squares hB
  refine ⟨c, fun lam w hw => ⟨add_symmetric_glue_mem (cone_subset_transform_domain hw) (scalar_identity_is_symm _), fun γ hγ => ?_, fun B h1 h2 h3 => ?_⟩⟩
  · rw [exists_bounded_eval_multiple, exists_bounded_eval_multiple, sym_action_eq deriv_eq_sub_base_value γ w hw, (arithmetic_action_mem_and_projection exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply hγ (cone_subset_transform_domain hw)).2.2 _ (scalar_identity_is_symm _)]
  · have := hc ⟨(lam, w, B), hw, h1, h2, h3⟩
    exact ⟨fun p q => this (.inl (.inl p)) (.inl (.inl q)), fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inl q))),
      fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inr q))), fun p q => this (.inl (.inr p)) (.inl (.inr q))⟩

theorem lie_block_matrix_entries {R : Type} [Field R] (c : R) (a : upper_half_plane_relation g R) (v : is_admissible_matrix.is_projective_tensor_power g r R) (S : IteratedIdealBounds r R) :
    (∀ p q, bounded_aeval_of_common_denominator c a v S (spe_100 g r (.inl p)) (spe_100 g r (.inl q)) = a p q) ∧
    (∀ p q, bounded_aeval_of_common_denominator c a v S (spe_100 g r (.inl p)) (spe_100 g r (.inr (.inr q))) = v p q) ∧
    ∀ p q, bounded_aeval_of_common_denominator c a v S (spe_100 g r (.inr (.inl p))) (spe_100 g r (.inr (.inr q))) = S p q := by
  refine ⟨fun p q => ?_, fun p q => ?_, fun p q => ?_⟩ <;> simp [bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul]

theorem inverse_data_height_bound (l1 : coefficientNorm_1) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (g r : ℕ) : ∃ c : ℕ, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ lam B : ℝ, 2 ≤ B → |lam + 1| ≤ B →
    scaled_lift_condition lam T → has_normalized_inverse_data B (transfer_invariant_valuation_predicate T) → has_normalized_inverse_data (B ^ c) (complex_of_rooted_direction_system (up (lam + 1) T)) := by
  let ι := {x : ℝ × WittCoordinateLift (g + r) × ℝ // x.2.1 ∈ theta_coordinate_value_pow_four_transform g r ∧ 2 ≤ x.2.2 ∧ |x.1 + 1| ≤ x.2.2 ∧ scaled_lift_condition x.1 x.2.1 ∧ has_normalized_inverse_data x.2.2 (transfer_invariant_valuation_predicate x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  let T : ι → WittCoordinateLift (g + r) := fun i => i.1.2.1
  have hg : ∀ i : ι, has_normalized_inverse_data (B i) (bounded_aeval_of_common_denominator I (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting (T i)))) (I • exists_nonzero_twisted_power_sum (elliptic_quotient_parameter (T i)) - exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting (T i)) * elliptic_quotient_parameter (T i)))
      ((2 * I) • is_semisimple_ad_of_commuting (T i) - (2 : ℂ)⁻¹ • exists_nonzero_twisted_power_sum (bilinear_operation_bound (elliptic_quotient_parameter (T i)) (complex_of_rooted_direction_system (local_component_lifting (T i)) * elliptic_quotient_parameter (T i))))) := fun i =>
    (number_field_polynomial_data_2 g r _ i.2.1).2.2.1 ▸ i.2.2.2.2.2
  have evr_100 : ∀ i, has_normalized_inverse_data (B i) (complex_of_rooted_direction_system (local_component_lifting (T i))) := fun i p q => by
    have := hg i (spe_100 g r (.inl p)) (spe_100 g r (.inl q))
    rw [(lie_block_matrix_entries _ _ _ _).1] at this
    exact (norm_real _).ge.trans this
  have p1 : theta_conjugation_relation B fun i => complex_of_rooted_direction_system (local_component_lifting (T i)) := theta_conjugation_relation.theta_relation_of_weighted_norm (weighted_norm_bound.analytic_at_matrix_of hB) evr_100
  have p2 : theta_conjugation_relation B fun i => local_component_lifting (T i) := theta_conjugation_relation.exists_algebraic_specialization_unit hB fun i => ⟨i.2.1.2, evr_100 i⟩
  have projection_eq_of_bracket_eq_zero : theta_conjugation_relation B fun i => elliptic_quotient_parameter (T i) := theta_conjugation_relation.theta_relation_of_weighted_norm (weighted_norm_bound.analytic_at_matrix_of hB) fun i p q => by
    have := (abs_im_le_norm _).trans (hg i (spe_100 g r (.inl p)) (spe_100 g r (.inr (.inr q))))
    rw [(lie_block_matrix_entries _ _ _ _).2.1] at this
    simpa [exists_nonzero_twisted_power_sum] using this
  have transpose_mul_form_eq_form_mul : theta_conjugation_relation B fun i => (2 * I) • is_semisimple_ad_of_commuting (T i) - (2 : ℂ)⁻¹ • exists_nonzero_twisted_power_sum (bilinear_operation_bound (elliptic_quotient_parameter (T i)) (complex_of_rooted_direction_system (local_component_lifting (T i)) * elliptic_quotient_parameter (T i))) :=
    theta_conjugation_relation.theta_relation_of_weighted_norm (weighted_norm_bound.analytic_at_matrix_of hB) fun i p q => by
      have := hg i (spe_100 g r (.inr (.inl p))) (spe_100 g r (.inr (.inr q)))
      rwa [(lie_block_matrix_entries _ _ _ _).2.2] at this
  have closed_pair_orbit_bound := p1.mul hB projection_eq_of_bracket_eq_zero
  have mul_vec_mem : theta_conjugation_relation B fun i => bilinear_operation_bound (elliptic_quotient_parameter (T i)) (complex_of_rooted_direction_system (local_component_lifting (T i)) * elliptic_quotient_parameter (T i)) :=
    ((closed_pair_orbit_bound.trdeg_of_independent_coordinate_polynomials.mul hB (theta_conjugation_relation.const hB _)).mul hB projection_eq_of_bracket_eq_zero).fg_adjoin_and_is_transcendence_basis hB ((projection_eq_of_bracket_eq_zero.trdeg_of_independent_coordinate_polynomials.mul hB (theta_conjugation_relation.const hB _)).mul hB closed_pair_orbit_bound)
  have meromorphic_data : theta_conjugation_relation B fun i => is_semisimple_ad_of_commuting (T i) := ((transpose_mul_form_eq_form_mul.add hB (mul_vec_mem.exists_nonzero_twisted_power_sum.smul hB (2 : ℂ)⁻¹)).smul hB (2 * I)⁻¹).congr fun i => by
    rw [sub_add_cancel, inv_smul_smul₀ (mul_ne_zero two_ne_zero I_ne_zero)]
  have eip_100 : theta_conjugation_relation B fun i => derivation_to_triples (local_component_lifting (T i)) * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter (T i)) := (theta_conjugation_relation.exists_independent_test_columns (theta_conjugation_relation.const hB 1) p2.exi_106).mul hB projection_eq_of_bracket_eq_zero.exists_nonzero_twisted_power_sum
  have h_loc_6805 : theta_conjugation_relation B fun i => exists_nonzero_twisted_power_sum (elliptic_quotient_parameter (T i)).toRows₂ := theta_conjugation_relation.exists_nonzero_twisted_power_sum fun p q => projection_eq_of_bracket_eq_zero (.inr p) q
  have bracket_quadratic_form_le : theta_conjugation_relation B fun i => field_range_le_of_ratios_generate (local_component_lifting (T i)) (elliptic_quotient_parameter (T i)) (is_semisimple_ad_of_commuting (T i)) :=
    (theta_conjugation_relation.auxiliary_polynomial_bounds_pow p2 eip_100 eip_100.trdeg_of_independent_coordinate_polynomials (meromorphic_data.fg_adjoin_and_is_transcendence_basis hB (((h_loc_6805.trdeg_of_independent_coordinate_polynomials.mul hB eip_100).add hB (eip_100.trdeg_of_independent_coordinate_polynomials.mul hB h_loc_6805)).smul hB _))).sub' _ _
  have definable_formula_exists_arrays : theta_conjugation_relation B fun i => up (i.1.1 + 1) (T i) := (bracket_quadratic_form_le.congr fun i => ((ad_cube_apply_eq_ad_apply g r).1 _ i.2.1).1.symm).add hB
    (theta_conjugation_relation.homogeneous_triple_comparison hB (weighted_norm_bound.self fun i => by rw [norm_mul, norm_I, mul_one, norm_real]; exact i.2.2.2.1))
  obtain ⟨c, hc⟩ := definable_formula_exists_arrays.res_100.norm_sq_mul_pow_le_sum_of_squares hB
  have eva_104 : theta_conjugation_relation B fun i => ((up (i.1.1 + 1) (T i)).map im)⁻¹ := theta_conjugation_relation.theta_relation_of_weighted_norm
    ((weighted_norm_bound.const hB 1).add hB ((weighted_norm_bound.analytic_at_matrix_of hB).mul ((weighted_norm_bound.const hB 2).add hB ((weighted_norm_bound.const hB 2).mul ((weighted_norm_bound.const hB _).mul
      ((weighted_norm_bound.const hB _).mul ((weighted_norm_bound.analytic_at_matrix_of hB).pow hB c))))))) fun i =>
    normalized_inverse_bound l1 i.2.1 i.2.2.2.2.1 (zero_le_two.trans (hB i)) (pow_nonneg (zero_le_two.trans (hB i)) c) (evr_100 i) (hc i)
  obtain ⟨c', hc'⟩ := (definable_formula_exists_arrays.complex_of_rooted_direction_system hB eva_104).norm_sq_mul_pow_le_sum_of_squares hB
  exact ⟨c', fun T h1 lam B h2 h3 h4 h5 => hc' ⟨(lam, T, B), h1, h2, h3, h4, h5⟩⟩

end is_admissible_matrix.galois_equivariant_correspondence_growth
