import P.IsIntegralOfPrimeLocalTests_M48721
import P.EmbeddingWeightHypotheses_M35156

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.ProjectiveVarieties_1
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S
open SiegelGeometry (power_series_order_ideal PlaceSpecialization upper_half_plane_relation complex_of_rooted_direction_system exists_derivation_over_algebraic_extension)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound eval_sum_elim_eq_algebra_map_mul rel_index_bound_and_finite_cover spe_100 is_projective_tensor_power IteratedIdealBounds)
variable {n g r : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r}

def submatrix_linear_map_1 {a b c d : Type} (f : c → a) (f' : d → b) : Matrix a b ℚ →ₗ[ℚ] Matrix c d ℚ :=
  ⟨⟨fun A => A.submatrix f f', fun _ _ => rfl⟩, fun _ _ => rfl⟩
def ex (R : Type) [Field R] {a b : Type} (f : complex_coordinate_condition n ℚ →ₗ[ℚ] Matrix a b ℚ) : complex_coordinate_condition n R →ₗ[R] Matrix a b R :=
  Fintype.linearCombination R fun i => minpoly_eq_of_monic_irreducible R (f (Pi.single i 1))
theorem map_extended_matrix {R : Type} [Field R] [CharZero R] {a b : Type} (f : complex_coordinate_condition n ℚ →ₗ[ℚ] Matrix a b ℚ) (φ : R →ₗ[ℚ] ℚ) (x : complex_coordinate_condition n R) :
    (ex R f x).map φ = f (φ ∘ x) := by
  rw [pi_eq_sum_univ' (φ ∘ x), map_sum, ex, Fintype.linearCombination_apply]
  refine (map_sum (φ.mapMatrix (m := a) (n := b)) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul f]
  exact map_smul_rat_matrix φ _ _
section
variable {R : Type} [Field R] (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) (v' : Matrix (Fin r) (power_series_order_ideal g) R) (S c d : IteratedIdealBounds r R)
theorem specialize_sum_coordinates : (eval_sum_elim_eq_algebra_map_mul a v v' S c d).submatrix (spe_100 g r ∘ .inl) (spe_100 g r ∘ .inr ∘ .inr) = v := by ext; simp [eval_sum_elim_eq_algebra_map_mul]
theorem specialize_rename_recover : (eval_sum_elim_eq_algebra_map_mul a v v' S c d).submatrix (spe_100 g r ∘ .inr ∘ .inl) (spe_100 g r ∘ .inr ∘ .inr) = S := by ext; simp [eval_sum_elim_eq_algebra_map_mul]
theorem zero_off_diagonal_block_formula (t : R) (j : Fin r) : bounded_aeval_of_common_denominator t a v S (spe_100 g r (.inr (.inr j))) (spe_100 g r (.inr (.inr j))) = t := by simp [bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul]
theorem bilinear_zero_and_self : bilinear_operation_bound 0 v = 0 ∧ bilinear_operation_bound v 0 = 0 ∧ bilinear_operation_bound v v = 0 := by simp [bilinear_operation_bound]
end
theorem block_matrix_entries_mem_algebra {q : ℚ} {γ : upper_half_plane_relation g ℚ} {b : is_projective_tensor_power g r ℚ} {c : IteratedIdealBounds r ℚ} (h : GeneratedFunctionAlgebra q (γ - 1)) (h' : GeneratedFunctionAlgebra q b) (k : GeneratedFunctionAlgebra q (bᵀ * J (Fin g) ℚ * γ))
    (k' : GeneratedFunctionAlgebra q (c - (2 : ℚ)⁻¹ • (bᵀ * J (Fin g) ℚ * b))) : GeneratedFunctionAlgebra q (rel_index_bound_and_finite_cover γ b c - 1) := fun i j => by
  obtain ⟨i, rfl⟩ := (spe_100 g r).surjective i
  obtain ⟨j, rfl⟩ := (spe_100 g r).surjective j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul, Matrix.sub_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, one_apply, EmbeddingLike.apply_eq_iff_eq]
  exacts [by simpa [one_apply] using h i j, by simp, by simpa using h' i j, by simpa using k i j, by simp [one_apply],
    by simpa using k' i j, by simp, by simp, by simp [one_apply]]
theorem symplectic_matrix_mem_generated_algebra : GeneratedFunctionAlgebra 1 (J (Fin g) ℚ) := .eval_sum_elim_eq_algebra_map_mul generated_algebra_zero exists_bounded_weight_map.exi_106 exists_bounded_weight_map generated_algebra_zero
theorem rat_cast_symplectic_matrix {R : Type} [Field R] [CharZero R] : minpoly_eq_of_monic_irreducible R (J (Fin g) ℚ) = J (Fin g) R := by
  ext (i | i) (j | j) <;> simp [minpoly_eq_of_monic_irreducible, J, one_apply, apply_ite]
theorem symplectic_mul_transpose_eq_neg {R : Type} [CommRing R] {A : upper_half_plane_relation g R} (h : PlaceSpecialization A) : J (Fin g) R * Aᵀ = -(A * J (Fin g) R) := by
  have j := J_squared (Fin g) R
  unfold PlaceSpecialization at h
  linear_combination (norm := noncomm_ring) -(J (Fin g) R * h * J (Fin g) R) + J (Fin g) R * Aᵀ * j + j * A * J (Fin g) R

variable (e : TaggedMatrixPreservation D μ₀ r B 𝔲)
def theta_polynomial_criterion : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ := submatrix_linear_map_1 (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) ∘ₗ e.ρ
def complex_coordinate_components : complex_coordinate_condition n ℚ →ₗ[ℚ] is_projective_tensor_power g r ℚ := submatrix_linear_map_1 (spe_100 g r ∘ .inl) (spe_100 g r ∘ .inr ∘ .inr) ∘ₗ e.ρ
def zero_free_polydisc_iff_ring_bifiltration : complex_coordinate_condition n ℚ →ₗ[ℚ] IteratedIdealBounds r ℚ := submatrix_linear_map_1 (spe_100 g r ∘ .inr ∘ .inl) (spe_100 g r ∘ .inr ∘ .inr) ∘ₗ e.ρ
def is_algebraic_of_mem_adjoin_1 (j : Fin r) : Matrix (power_series_order_ideal g) (Fin n) ℚ :=
  LinearMap.toMatrix' (⟨⟨fun A i => A i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ complex_coordinate_components e)
def compatible_presentation_maps (F : Fin r → Matrix (Fin n) (power_series_order_ideal g) ℚ) : Prop := ∑ j, is_algebraic_of_mem_adjoin_1 e j * F j = 1 ∧ (∀ j v, F j *ᵥ v ∈ G D ℚ 1) ∧
  ∀ i j, F i * is_algebraic_of_mem_adjoin_1 e j = if i = j then scaled_corrections_mem_valuation_subring D ℚ else 0
theorem closed_translate_of_normal (j : Fin r) (x : complex_coordinate_condition n ℚ) : is_algebraic_of_mem_adjoin_1 e j *ᵥ x = fun i => complex_coordinate_components e x i j := by rw [← toLin'_apply, is_algebraic_of_mem_adjoin_1, toLin'_toMatrix']; rfl
theorem saturation_of_divisor_data {A : upper_half_plane_relation g ℚ} {x y : complex_coordinate_condition n ℚ} : A * complex_coordinate_components e x = complex_coordinate_components e y ↔ ∀ j, A *ᵥ is_algebraic_of_mem_adjoin_1 e j *ᵥ x = is_algebraic_of_mem_adjoin_1 e j *ᵥ y := by
  simp only [closed_translate_of_normal]
  exact ⟨fun h j => funext fun i => congrFun (congrFun h i) j, fun h => Matrix.ext fun i j => congrFun (h j) i⟩
theorem inj {x y : complex_coordinate_condition n ℚ} (h : e.ρ x = e.ρ y) (h' : e.α *ᵥ x = e.α *ᵥ y) : x = y :=
  sub_eq_zero.1 (e.inj.2.1 _ (by rw [map_sub, h, sub_self]) (by rw [mulVec_sub, h', sub_self]))
theorem valuation_bound_of_derivation_stability : ∃ s : Matrix (Fin n) (Fin B.D.n) ℚ, e.α * s = 1 := by
  obtain ⟨s, h⟩ := (toLin' e.α).exists_rightInverse_of_surjective
    (Submodule.eq_top_of_finrank_eq (e.inj.1.trans (Module.finrank_fin_fun ℚ).symm))
  exact ⟨LinearMap.toMatrix' s, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', h, toLin'_one])⟩
theorem complex_embedding_intertwines_ad (x y : complex_coordinate_condition n ℚ) : e.α *ᵥ ad D.L ℚ x *ᵥ y = ad B.D.L ℚ (e.α *ᵥ x) *ᵥ e.α *ᵥ y := by
  rw [mulVec_mulVec, (e.exists_integral_commutator_expansion x).2.1, mulVec_mulVec]
variable {x y : complex_coordinate_condition n ℚ} {k : ℕ}
theorem mul_vec_eq_zero_of_higher_grade (h : x ∈ G D ℚ (k + 1)) : e.α *ᵥ x = 0 := by
  obtain ⟨s, hs⟩ := valuation_bound_of_derivation_stability e
  have z : ∀ j, ∀ y ∈ G D ℚ j, (e.α *ᵥ y) ⬝ᵥ scaled_mul_mem_filtration B.D.L ℚ *ᵥ e.α *ᵥ x = 0 := fun j y m => by
    have := ad_skew_adjoint (L := B.D.L) (e.α *ᵥ D.w) (e.α *ᵥ y) (e.α *ᵥ x)
    rw [← complex_embedding_intertwines_ad, ← complex_embedding_intertwines_ad, show ad D.L ℚ D.w *ᵥ y = _ from m, show ad D.L ℚ D.w *ᵥ x = _ from h, mulVec_smul, mulVec_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by positivity)
  refine eq_zero_of_mulVec_eq_zero (killing_det_ne_zero B.D.mem) (funext fun i => ?_)
  have := exists_approx_of_decomposition_invariant (D := D) (s *ᵥ Pi.single i 1)
  rw [← one_mul ((_ *ᵥ _) i), ← single_dotProduct, ← one_mulVec (Pi.single i 1), ← hs, ← mulVec_mulVec, ← this, mulVec_add, mulVec_add,
    add_dotProduct, add_dotProduct, z _ _ (local_matrix_mul_vec_mem _), z _ _ (supported_monomial_degree_bound _), z _ _ (dot_product_singleton_words _)]
  simp
theorem mul_vec_projection (x : complex_coordinate_condition n ℚ) : e.α *ᵥ local_matrix_subgroup D ℚ *ᵥ x = e.α *ᵥ x := by
  conv_rhs => rw [← exists_approx_of_decomposition_invariant (D := D) x, mulVec_add, mulVec_add, mul_vec_eq_zero_of_higher_grade e (k := 0) (supported_monomial_degree_bound x), mul_vec_eq_zero_of_higher_grade e (k := 1) (dot_product_singleton_words x), add_zero, add_zero]
theorem rational_kernel_iff_ad_zero : e.α *ᵥ x = 0 ↔ local_matrix_subgroup D ℚ * ad D.L ℚ x = 0 := by
  obtain ⟨s, hs⟩ := valuation_bound_of_derivation_stability e
  refine ⟨fun h => matrix_ext_of_eval_eq fun v => ?_, fun h => eq_zero_of_ad_eq_zero B.D.mem (matrix_ext_of_eval_eq fun v => ?_)⟩
  · rw [local_matrix_intertwines_ad, ← mulVec_mulVec, e.inj.2.2.2 _ (local_matrix_mul_vec_mem x) ((mul_vec_projection e x).trans h) _ (local_matrix_mul_vec_mem v), zero_mulVec]
  · rw [← one_mulVec v, ← hs, ← mulVec_mulVec, ← complex_embedding_intertwines_ad, ← mul_vec_projection, mulVec_mulVec _ (local_matrix_subgroup D ℚ), h, zero_mulVec, mulVec_zero, zero_mulVec]
theorem localize_at_element : e.α *ᵥ D.w = 0 := (rational_kernel_iff_ad_zero e).2 (matrix_ext_of_eval_eq fun v => by
  rw [local_matrix_intertwines_ad, ← mulVec_mulVec, show local_matrix_subgroup D ℚ *ᵥ D.w = D.w from (zero_grade_matrix_actions wei_121).1, show ad D.L ℚ D.w *ᵥ _ = _ from local_matrix_mul_vec_mem v]; simp)
variable (a : EmbeddingWeightHypotheses)
include a
theorem commuting_nilpotent_derivation_reduction {t A v S} (h : e.ρ x = bounded_aeval_of_common_denominator t A v S) : theta_polynomial_criterion e x = A ∧ complex_coordinate_components e x = v ∧ zero_free_polydisc_iff_ring_bifiltration e x = S :=
  ⟨(congrArg is_admissible_matrix.algebraic_descent_of_valuation_tests h).trans ((a.l.scalar_field_condition g r).1 ℚ t t t A A v v S S).2.2.1, (congrArg (submatrix_linear_map_1 _ _) h).trans (specialize_sum_coordinates ..),
    (congrArg (submatrix_linear_map_1 _ _) h).trans (specialize_rename_recover ..)⟩
theorem translated_form_symmetric (x : complex_coordinate_condition n ℚ) : (∃ t, e.ρ x = bounded_aeval_of_common_denominator t (theta_polynomial_criterion e x) (complex_coordinate_components e x) (zero_free_polydisc_iff_ring_bifiltration e x)) ∧ PlaceSpecialization (theta_polynomial_criterion e x) ∧ (zero_free_polydisc_iff_ring_bifiltration e x).IsSymm := by
  obtain ⟨s, c, h⟩ := (e.exists_integral_commutator_expansion x).1
  obtain ⟨A, v, S, i, j, h⟩ := ((a.l.scalar_field_condition g r).2.1 ℚ _ (-c)).1 ⟨s, by simpa using h⟩
  obtain ⟨rfl, rfl, rfl⟩ := commuting_nilpotent_derivation_reduction e a h
  exact ⟨⟨_, h⟩, i, j⟩
theorem scale_common_denominator (c t : ℚ) (A : upper_half_plane_relation g ℚ) (v : is_projective_tensor_power g r ℚ) (S) : c • bounded_aeval_of_common_denominator t A v S = bounded_aeval_of_common_denominator (c * t) (c • A) (c • v) (c • S) := by
  have := ((a.l.scalar_field_condition g r).1 ℚ t t (c - 1) A A v v S S).1
  simpa [sub_smul, sub_mul] using this
theorem weighted_coloring_bound : e.ρ D.w = bounded_aeval_of_common_denominator (-1) 0 0 0 := by rw [e.inj.2.2.1, is_admissible_matrix.quotient_curve_label, ← neg_one_smul ℚ, scale_common_denominator a]; simp
theorem representation_commutator_formula {t t'} (h : e.ρ x = bounded_aeval_of_common_denominator t (theta_polynomial_criterion e x) (complex_coordinate_components e x) (zero_free_polydisc_iff_ring_bifiltration e x)) (h' : e.ρ y = bounded_aeval_of_common_denominator t' (theta_polynomial_criterion e y) (complex_coordinate_components e y) (zero_free_polydisc_iff_ring_bifiltration e y)) :
    e.ρ (ad D.L ℚ x *ᵥ y) = bounded_aeval_of_common_denominator 0 (theta_polynomial_criterion e x * theta_polynomial_criterion e y - theta_polynomial_criterion e y * theta_polynomial_criterion e x) (theta_polynomial_criterion e x * complex_coordinate_components e y - theta_polynomial_criterion e y * complex_coordinate_components e x + t' • complex_coordinate_components e x - t • complex_coordinate_components e y)
      (bilinear_operation_bound (complex_coordinate_components e x) (complex_coordinate_components e y) + (2 * t') • zero_free_polydisc_iff_ring_bifiltration e x - (2 * t) • zero_free_polydisc_iff_ring_bifiltration e y) := by
  rw [(e.exists_integral_commutator_expansion x).2.2, h, h']
  exact ((a.l.scalar_field_condition g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 (translated_form_symmetric e a x).2.1 (translated_form_symmetric e a y).2.1
theorem exi_111 (h : x ∈ G D ℚ k) : e.ρ ((k : ℚ) • x) = bounded_aeval_of_common_denominator 0 0 (complex_coordinate_components e x) ((2 : ℚ) • zero_free_polydisc_iff_ring_bifiltration e x) := by
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := commuting_nilpotent_derivation_reduction e a (weighted_coloring_bound e a)
  obtain ⟨t, ht⟩ := (translated_form_symmetric e a x).1
  rw [← show ad D.L ℚ D.w *ᵥ x = _ from h, representation_commutator_formula e a (t := -1) (by rw [p1, p2, projection_eq_of_bracket_eq_zero, weighted_coloring_bound e a]) ht, p1, p2, projection_eq_of_bracket_eq_zero]
  simp [bilinear_operation_bound]
theorem symmetric_shear_conjugation (h : x ∈ G D ℚ 0) : complex_coordinate_components e x = 0 ∧ zero_free_polydisc_iff_ring_bifiltration e x = 0 := by
  obtain ⟨-, p, q⟩ := commuting_nilpotent_derivation_reduction e a (exi_111 e a h)
  exact ⟨by simpa using p.symm, by simpa using q.symm⟩
theorem pow_ratio_bounds_of_mul_eq (h : x ∈ G D ℚ 1) : e.ρ x = bounded_aeval_of_common_denominator 0 0 (complex_coordinate_components e x) 0 := by
  have := exi_111 e a h
  rw [Nat.cast_one, one_smul] at this
  rw [this, show zero_free_polydisc_iff_ring_bifiltration e x = 0 by linear_combination (norm := module) -(commuting_nilpotent_derivation_reduction e a this).2.2, smul_zero]
theorem prod_ratio_le_of_pointwise_le (h : x ∈ G D ℚ 2) : e.ρ x = bounded_aeval_of_common_denominator 0 0 0 (zero_free_polydisc_iff_ring_bifiltration e x) := by
  have := exi_111 e a h
  have p := (commuting_nilpotent_derivation_reduction e a this).2.1
  rw [map_smul, Nat.cast_ofNat] at p this
  rw [show complex_coordinate_components e x = 0 by linear_combination (norm := module) p] at this
  simpa [scale_common_denominator a, smul_smul] using congrArg ((2 : ℚ)⁻¹ • ·) this
theorem coordinate_components_invariant_1 (x : complex_coordinate_condition n ℚ) : theta_polynomial_criterion e (local_matrix_subgroup D ℚ *ᵥ x) = theta_polynomial_criterion e x ∧ complex_coordinate_components e (scaled_corrections_mem_valuation_subring D ℚ *ᵥ x) = complex_coordinate_components e x ∧ zero_free_polydisc_iff_ring_bifiltration e (BinaryPolynomial_1 D ℚ *ᵥ x) = zero_free_polydisc_iff_ring_bifiltration e x := by
  have h0 := symmetric_shear_conjugation e a (local_matrix_mul_vec_mem x)
  have h1 := commuting_nilpotent_derivation_reduction e a (pow_ratio_bounds_of_mul_eq e a (supported_monomial_degree_bound x))
  have h2 := commuting_nilpotent_derivation_reduction e a (prod_ratio_le_of_pointwise_le e a (dot_product_singleton_words x))
  refine ⟨?_, ?_, ?_⟩ <;> conv_rhs => rw [← exists_approx_of_decomposition_invariant (D := D) x, map_add, map_add]
  exacts [by rw [h1.1, h2.1]; simp, by rw [h0.1, h2.2.1]; simp, by rw [h0.2, h1.2.2]; simp]
theorem correction_mul_eq_intertwiner (j : Fin r) : is_algebraic_of_mem_adjoin_1 e j * scaled_corrections_mem_valuation_subring D ℚ = is_algebraic_of_mem_adjoin_1 e j := matrix_ext_of_eval_eq fun v => by rw [← mulVec_mulVec, closed_translate_of_normal, closed_translate_of_normal, (coordinate_components_invariant_1 e a v).2.1]
theorem mk (t : ℚ) (x y z : complex_coordinate_condition n ℚ) : ∃ u, e.ρ u = bounded_aeval_of_common_denominator t (theta_polynomial_criterion e x) (complex_coordinate_components e y) (zero_free_polydisc_iff_ring_bifiltration e z) ∧ e.α *ᵥ u = e.α *ᵥ x := by
  obtain ⟨c, h⟩ := (translated_form_symmetric e a (local_matrix_subgroup D ℚ *ᵥ x)).1
  refine ⟨local_matrix_subgroup D ℚ *ᵥ x + (c - t) • D.w + (1 : ℚ) • scaled_corrections_mem_valuation_subring D ℚ *ᵥ y + (1 : ℚ) • BinaryPolynomial_1 D ℚ *ᵥ z, ?_, ?_⟩
  · simp only [map_add, map_smul]
    rw [h, weighted_coloring_bound e a, pow_ratio_bounds_of_mul_eq e a (supported_monomial_degree_bound y), prod_ratio_le_of_pointwise_le e a (dot_product_singleton_words z), (symmetric_shear_conjugation e a (local_matrix_mul_vec_mem x)).1, (symmetric_shear_conjugation e a (local_matrix_mul_vec_mem x)).2, (coordinate_components_invariant_1 e a x).1, (coordinate_components_invariant_1 e a y).2.1, (coordinate_components_invariant_1 e a z).2.2]
    simp only [((a.l.scalar_field_condition g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    simp
  · simp only [mulVec_add, mulVec_smul, mul_vec_projection, localize_at_element, mul_vec_eq_zero_of_higher_grade e (k := 0) (supported_monomial_degree_bound y), mul_vec_eq_zero_of_higher_grade e (k := 1) (dot_product_singleton_words z), smul_zero, add_zero]
theorem ordered_iso_mul_inv : ∃ F, compatible_presentation_maps e F := by
  have c : ∀ v : Fin r → complex_coordinate_condition n ℚ, (fun i => ∑ j, e.ρ (v j) (spe_100 g r (.inl i)) (spe_100 g r (.inr (.inr j)))) = ∑ j, is_algebraic_of_mem_adjoin_1 e j *ᵥ v j :=
    fun v => funext fun i => by simp only [Finset.sum_apply, closed_translate_of_normal]; rfl
  choose v m h using fun k : power_series_order_ideal g => e.col.surjOn (Set.mem_univ (Pi.single k 1))
  have h1 : ∑ j, is_algebraic_of_mem_adjoin_1 e j * (of fun l k => v k j l) = 1 := Matrix.ext fun i k => by
    have := congrFun ((c _).symm.trans (h k)) i
    rw [Finset.sum_apply] at this
    rw [Matrix.sum_apply, one_apply, ← Pi.single_apply k (1 : ℚ) i, ← this]; rfl
  have h2 : ∀ j u, (of fun l k => v k j l) *ᵥ u ∈ G D ℚ 1 := fun j u => by
    rw [mulVec_eq_sum]
    exact sum_mem fun k _ => by rw [op_smul_eq_smul]; exact (G D ℚ 1).smul_mem _ (m k j)
  refine ⟨_, h1, h2, fun i j => matrix_ext_of_eval_eq fun x => ?_⟩
  refine (congrFun (e.col.injOn (x₁ := fun i => ((of fun l k => v k i l) * is_algebraic_of_mem_adjoin_1 e j) *ᵥ x) (x₂ := fun i => (if i = j then scaled_corrections_mem_valuation_subring D ℚ else 0) *ᵥ x)
    (fun i => by simp only [← mulVec_mulVec]; exact h2 i _) (fun i => ?_) ((c _).trans (.trans ?_ (c _).symm))) i)
  · by_cases h : i = j <;> simp only [h, if_true, if_false, zero_mulVec]
    exacts [supported_monomial_degree_bound x, (G D ℚ 1).zero_mem]
  · simp only [mulVec_mulVec, ← sum_mulVec, ← Matrix.mul_assoc, ← Matrix.sum_mul, h1, Matrix.one_mul]
    rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp), if_pos rfl, correction_mul_eq_intertwiner e a]
variable (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D)
include h₀
omit a in
theorem iterated_derivation_property : iterated_twisted_derivation D := let ⟨_, _, _, p, _⟩ := h₀; nhds_within_eq_of_generation_bounds p
theorem gram_form_eq_quadratic_of_sum (x : complex_coordinate_condition n ℚ) : e.ρ x = bounded_aeval_of_common_denominator (-exists_ring_maps_with_nilpotent_images D ℚ x) (theta_polynomial_criterion e x) (complex_coordinate_components e x) (zero_free_polydisc_iff_ring_bifiltration e x) := by
  obtain ⟨t, h⟩ := (translated_form_symmetric e a x).1
  refine h.trans (((a.l.scalar_field_condition g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.2 ⟨?_, rfl, rfl, rfl⟩)
  by_cases z : BinaryPolynomial_1 D ℚ = 0
  · obtain ⟨J, -, -, p, -⟩ := id h₀
    obtain ⟨χ, p1⟩ := p.2.2.1
    have map_zeta_ratio_inv_action : scaled_corrections_mem_valuation_subring D ℚ = 0 := base_change_injective_1 (R := ℝ) (correction_base_change.trans (matrix_ext_of_eval_eq fun v => by
      by_contra c
      have := (p1 _ (supported_monomial_degree_bound v)).2 (by simpa [minpoly_eq_of_monic_irreducible] using c)
      rw [← (exists_evaluation_multiplier (ad_mem_add_grade (supported_monomial_degree_bound v) (ad_mem_add_grade p.1 (supported_monomial_degree_bound v)))).2.2, ← base_change_binary_polynomial, z] at this
      simp [minpoly_eq_of_monic_irreducible] at this))
    have w : D.w = 0 := (nhds_within_eq_of_generation_bounds p).resolve_right (by
      rw [multilinear_map_list_sum, dot_killing_mul_vec_eq_trace_2 D.w, show ad D.L ℚ D.w = 0 from matrix_ext_of_eval_eq fun v => by
        have := local_matrix_mul_vec_mem (D := D) v
        rw [show local_matrix_subgroup D ℚ *ᵥ v = v by simpa [z, map_zeta_ratio_inv_action] using exists_approx_of_decomposition_invariant (D := D) v] at this
        simpa using (show ad D.L ℚ D.w *ᵥ v = _ from this)]
      simp)
    have := weighted_coloring_bound e a
    rw [w, map_zero, ← zero_smul ℚ (bounded_aeval_of_common_denominator 0 0 0 0), scale_common_denominator a] at this
    exact .inl ((((a.l.scalar_field_condition g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 this).1.resolve_right (by simp))
  · obtain ⟨v, c⟩ := not_forall.1 (mt matrix_ext_of_eval_eq z)
    have m := dot_product_singleton_words (D := D) v
    have p := commuting_nilpotent_derivation_reduction e a (prod_ratio_le_of_pointwise_le e a m)
    have := (commuting_nilpotent_derivation_reduction e a (representation_commutator_formula e a h (t' := 0) (by rw [p.1, p.2.1, prod_ratio_le_of_pointwise_le e a m, p.2.2]))).2.2
    rw [refinement_smul_identity (iterated_derivation_property h₀) x m, map_smul, p.2.1, (bilinear_zero_and_self _).2.1, mul_zero, zero_smul, add_zero, zero_sub, eq_neg_iff_add_eq_zero, ← add_smul] at this
    refine .inr (by linear_combination 2⁻¹ * (smul_eq_zero.1 this).resolve_right fun s => c (e.inj.2.1 _ ?_ (mul_vec_eq_zero_of_higher_grade e m) ▸ by simp))
    rw [prod_ratio_le_of_pointwise_le e a m, s, ← zero_smul ℚ (bounded_aeval_of_common_denominator 0 0 0 0), scale_common_denominator a]; simp
theorem coordinate_components_linear_combination (x y : complex_coordinate_condition n ℚ) : theta_polynomial_criterion e (ad D.L ℚ x *ᵥ y) = theta_polynomial_criterion e x * theta_polynomial_criterion e y - theta_polynomial_criterion e y * theta_polynomial_criterion e x ∧
    complex_coordinate_components e (ad D.L ℚ x *ᵥ y) = theta_polynomial_criterion e x * complex_coordinate_components e y - theta_polynomial_criterion e y * complex_coordinate_components e x + -exists_ring_maps_with_nilpotent_images D ℚ y • complex_coordinate_components e x - -exists_ring_maps_with_nilpotent_images D ℚ x • complex_coordinate_components e y ∧
    zero_free_polydisc_iff_ring_bifiltration e (ad D.L ℚ x *ᵥ y) = bilinear_operation_bound (complex_coordinate_components e x) (complex_coordinate_components e y) + (2 * -exists_ring_maps_with_nilpotent_images D ℚ y) • zero_free_polydisc_iff_ring_bifiltration e x - (2 * -exists_ring_maps_with_nilpotent_images D ℚ x) • zero_free_polydisc_iff_ring_bifiltration e y :=
  commuting_nilpotent_derivation_reduction e a (representation_commutator_formula e a (gram_form_eq_quadratic_of_sum e a h₀ x) (gram_form_eq_quadratic_of_sum e a h₀ y))
omit a h₀ in
theorem exists_primitive_root_decomposition (h : local_matrix_subgroup D ℚ *ᵥ y = 0) : exists_ring_maps_with_nilpotent_images D ℚ y = 0 := by
  rw [← exists_approx_of_decomposition_invariant (D := D) y, h, zero_add, exists_ring_maps_with_nilpotent_images, add_dotProduct, ← exists_ring_maps_with_nilpotent_images, ← exists_ring_maps_with_nilpotent_images, refinement_vanishes_on_successor (k := 0) (supported_monomial_degree_bound y), refinement_vanishes_on_successor (k := 1) (dot_product_singleton_words y), add_zero]
theorem measure_estimate_of_continuous_graph (x : complex_coordinate_condition n ℚ) (h : local_matrix_subgroup D ℚ *ᵥ y = 0) : theta_polynomial_criterion e x * complex_coordinate_components e y = complex_coordinate_components e (ad D.L ℚ x *ᵥ y - exists_ring_maps_with_nilpotent_images D ℚ x • y) := by
  rw [map_sub, map_smul, (coordinate_components_linear_combination e a h₀ x y).2.1, exists_primitive_root_decomposition h, ← (coordinate_components_invariant_1 e a y).1, h]; simp
theorem abs_sum_le_of_forall_le (h' : local_matrix_subgroup D ℚ *ᵥ x = 0) (h : local_matrix_subgroup D ℚ *ᵥ y = 0) : bilinear_operation_bound (complex_coordinate_components e x) (complex_coordinate_components e y) = zero_free_polydisc_iff_ring_bifiltration e (ad D.L ℚ x *ᵥ y) := by
  rw [(coordinate_components_linear_combination e a h₀ x y).2.2, exists_primitive_root_decomposition h, exists_primitive_root_decomposition h']; simp
end ArithmeticMatrix.ProjectiveVarieties_1
