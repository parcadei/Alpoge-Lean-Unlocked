import P.SplitSystemBounds_M61294

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V PolynomialSubstitution_12

namespace weighted_row_factorization

variable {s r : ℕ} {φ : Type} [Fintype φ] [DecidableEq φ]

theorem prod_pow_add_single_1 {α : Type} [CommMonoid α] (F : polynomial_variable_type_1 s r φ → α) (a : polynomial_variable_type_1 s r φ)
    (n : ℕ) : ∏ x, F x ^ parametrization_of_codim_one a n x = F a ^ n := by
  simp [parametrization_of_codim_one, pow_ite]

theorem coordinate_exponent_eq_product {α : Type} [CommMonoid α] (P : SplitIndexSystem s r φ) (j : Fin (s + 1)) (f : φ)
    (F : polynomial_variable_type_1 s r φ → α) :
    ∏ x, F x ^ coordinate_exponent_1 P j f x = F (branch_index (P.shape f).real) * ∏ i, F (level_variable j f i) := by
  simp only [coordinate_exponent_1, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum, prod_pow_add_single_1]
  rw [Finset.prod_comm]
  simp only [prod_pow_add_single_1, pow_one]

omit [Fintype φ] in
theorem coordinate_exponent_le (P : SplitIndexSystem s r φ) (j : Fin (s + 1)) (f : φ) (x : polynomial_variable_type_1 s r φ) :
    coordinate_exponent_1 P j f x ≤ 1 + (s + r) := by
  have h1 : ∀ a : polynomial_variable_type_1 s r φ, parametrization_of_codim_one a 1 x ≤ 1 := fun a => by
    unfold parametrization_of_codim_one; split_ifs <;> simp
  simp only [coordinate_exponent_1, Pi.add_apply, Finset.sum_apply]
  calc _ ≤ 1 + ∑ _i : Fin (s + r), 1 := add_le_add (h1 _) (Finset.sum_le_sum fun i _ => h1 _)
    _ = 1 + (s + r) := by simp

end weighted_row_factorization

open weighted_row_factorization in
theorem weighted_row_factorization_holds : weighted_row_factorization := by
  intro h_loc_6525 h_le_5518 s r D W T θ e t g φ _ _ P 𝓛 h_loc_4613 R _ c x E hden
  dsimp only
  intro f j
  refine ⟨fun hk i => ?_, fun q hq => ?_, fun l k => ?_⟩
  · have hk' : (P.shape f).kind ≠ 1 := hk
    show E * eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g 0 (split_coordinate_poly P j f i)) = 0
    simp [exists_affine_germ_fraction, split_coordinate_poly, hk']
  · show eval_nested_mv_polynomial c x (matrix_entry_poly j f q) = 0
    simp [matrix_entry_poly, not_le.mpr hq]
  set F : polynomial_variable_type_1 s r φ → R := fun i => eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i)
  have hE : E * ∏ i, F i ^ place_degree_bound g = 1 := by
    rw [← hden, mul_comm]
    simp [exists_denominator_of_polynomial_relation, F, map_prod, map_pow]
  have hsr : s + r ≤ g := by obtain ⟨-, -, h⟩ := h_loc_4613; omega
  have hk : ∀ i, coordinate_exponent_1 P j f i ≤ place_degree_bound g := fun i =>
    (coordinate_exponent_le P j f i).trans (by unfold place_degree_bound; nlinarith)
  have hfr : ∀ (k : polynomial_variable_type_1 s r φ → ℕ) a,
      eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g k a) = eval_nested_mv_polynomial c x a * ∏ i, F i ^ (place_degree_bound g - k i) := by
    intro k a
    simp only [exists_affine_germ_fraction, map_mul, map_prod, map_pow, F]
  set B : Matrix (Fin (s + r)) (Fin (s + r)) R := (polynomial_block_matrix 𝓛 j f).map (eval_nested_mv_polynomial c x)
  set M := (infinite_place_theta_matrix P 𝓛 j f).map (eval_nested_mv_polynomial c x)
  have dif_105 : B.det = ∏ i, B i i := Matrix.det_of_isUpperTriangular fun i k hki => by
    show eval_nested_mv_polynomial c x (matrix_entry_poly j f (i, k)) = 0
    have hki' : ¬ i ≤ k := not_le.mpr hki
    simp [matrix_entry_poly, hki']
  have h_loc_15074 : ∏ i, F i ^ coordinate_exponent_1 P j f i = eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) * B.det := by
    rw [coordinate_exponent_eq_product, dif_105]; rfl
  set w := E * ∏ i, F i ^ (place_degree_bound g - coordinate_exponent_1 P j f i) with hw
  have hwu : w * (eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) * B.det) = 1 := by
    have := h_loc_6525 R (polynomial_variable_type_1 s r φ) F (place_degree_bound g) (coordinate_exponent_1 P j f) E 1 hk hE
    rwa [one_mul, h_loc_15074] at this
  have h_mem_252 : (infinite_place_theta_matrix P 𝓛 j f * (polynomial_block_matrix 𝓛 j f).adjugate).map (eval_nested_mv_polynomial c x) =
      M * B.adjugate := by
    rw [Matrix.map_mul]
    congr 1
    exact RingHom.map_adjugate (eval_nested_mv_polynomial c x) _
  have hcol : ∀ i, eval_nested_mv_polynomial c x (split_index_coordinate_polynomial P 𝓛 j f l i) =
      (M * B.adjugate) l i - ((P.shape f).e l : R) * eval_nested_mv_polynomial c x (split_coordinate_poly P j f i) * B.det := by
    intro i
    rw [split_index_coordinate_polynomial, map_sub, map_mul, map_mul, map_intCast, map_prod, dif_105, ← h_mem_252]
    rfl
  have hY : ∀ i, E * eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g (coordinate_exponent_1 P j f) (split_index_coordinate_polynomial P 𝓛 j f l i)) =
      w * eval_nested_mv_polynomial c x (split_index_coordinate_polynomial P 𝓛 j f l i) := by
    intro i; rw [hfr, hw]; ring
  have h_loc_1568 : ∀ i, E * eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g 0 (split_coordinate_poly P j f i)) =
      eval_nested_mv_polynomial c x (split_coordinate_poly P j f i) := by
    intro i
    have := h_loc_6525 R (polynomial_variable_type_1 s r φ) F (place_degree_bound g) 0 E (eval_nested_mv_polynomial c x (split_coordinate_poly P j f i))
      (fun _ => Nat.zero_le _) hE
    simpa [hfr] using this
  have h_loc_20227 : M l k = eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) * eval_nested_mv_polynomial c x (size (P.shape f).real) ^
      P.σ j k * P.valuation_comparison_of_linear_forms (weighted_level_of_coordinates P 𝓛 D W T e t g c x E) j l k := by
    show eval_nested_mv_polynomial c x (infinite_place_theta_matrix P 𝓛 j f l k) = _
    simp only [infinite_place_theta_matrix, map_mul, map_pow]
    rw [(h_le_5518 s r φ 𝓛.γ R P c x (weighted_level_of_coordinates P 𝓛 D W T e t g c x E) fun _ _ => rfl).1]
  show eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) * eval_nested_mv_polynomial c x (size (P.shape f).real) ^ P.σ j k *
      P.valuation_comparison_of_linear_forms (weighted_level_of_coordinates P 𝓛 D W T e t g c x E) j l k =
    ∑ i, (eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) *
      (E * eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g (coordinate_exponent_1 P j f) (split_index_coordinate_polynomial P 𝓛 j f l i))) +
      ((P.shape f).e l : R) * (E * eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g 0 (split_coordinate_poly P j f i)))) * B i k
  simp only [hY, h_loc_1568, hcol, ← h_loc_20227]
  have key : ∀ i, (eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) * (w * ((M * B.adjugate) l i -
      ((P.shape f).e l : R) * eval_nested_mv_polynomial c x (split_coordinate_poly P j f i) * B.det)) +
      ((P.shape f).e l : R) * eval_nested_mv_polynomial c x (split_coordinate_poly P j f i)) * B i k =
      eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) * w * ((M * B.adjugate) l i * B i k) := fun i => by
    linear_combination (-(((P.shape f).e l : R) * eval_nested_mv_polynomial c x (split_coordinate_poly P j f i) * B i k)) * hwu
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, ← Matrix.mul_apply,
    Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination (-(M l k)) * hwu

end w_arith.FixedDegree_1
