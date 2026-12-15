import P.SplitSystemBounds_M61294

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

namespace variable_substitution_eval_div_eq_coordinate
variable {s r : ℕ} {φ γ F : Type}

theorem eval_upper_entry_poly [CommRing F] (c : γ → F) (z : WeightedLevelRepresentation s r φ F) (j : Fin (s + 1)) (f : φ)
    (i k : Fin (s + r)) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (matrix_entry_poly j f (i, k)) = if i ≤ k then z.b j f (i, k) else 0 := by
  unfold matrix_entry_poly
  split_ifs <;> simp [eval_nested_mv_polynomial, filtered_witt_construction]

theorem eval_filtered_witt [CommRing F] (c : γ → F) (z : WeightedLevelRepresentation s r φ F) (a : Bool) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (eventually_norm_sub_fderiv_le_second_variable a) = z.u a := by
  simp [eventually_norm_sub_fderiv_le_second_variable, eval_nested_mv_polynomial, filtered_witt_construction]

theorem eval_filtered_witt_coordinate [CommRing F] (c : γ → F) (z : WeightedLevelRepresentation s r φ F) (wed_100 : z.v false = 1) (a : Bool) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (size a) = z.v a := by
  cases a <;> simp [size, eval_nested_mv_polynomial, filtered_witt_construction, wed_100]

theorem eval_split_coordinate_poly [CommRing F] (c : γ → F) (P : SplitIndexSystem s r φ) (z : WeightedLevelRepresentation s r φ F)
    (j : Fin (s + 1)) (f : φ) (i : Fin (s + r))
    (h : (P.shape f).kind ≠ 1 → z.y j f (none, i) = 0) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (split_coordinate_poly P j f i) = z.y j f (none, i) := by
  unfold split_coordinate_poly
  split_ifs with hk
  · simp [eval_nested_mv_polynomial, filtered_witt_construction]
  · simp [h hk]

variable [DecidableEq φ]

theorem prod_pow_add_single_1 [Fintype φ] {R : Type} [CommMonoid R] (E : polynomial_variable_type_1 s r φ → R)
    (a : polynomial_variable_type_1 s r φ) : ∏ i, E i ^ parametrization_of_codim_one a 1 i = E a := by
  simp [parametrization_of_codim_one, pow_ite]

theorem coordinate_exponent_eq_product [Fintype φ] {R : Type} [CommMonoid R] (P : SplitIndexSystem s r φ)
    (E : polynomial_variable_type_1 s r φ → R) (j : Fin (s + 1)) (f : φ) :
    ∏ i, E i ^ coordinate_exponent_1 P j f i = E (branch_index (P.shape f).real) * ∏ k, E (level_variable j f k) := by
  simp only [coordinate_exponent_1, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum]
  rw [prod_pow_add_single_1, Finset.prod_comm]
  simp only [prod_pow_add_single_1]

theorem coordinate_exponent_le [Fintype φ] (P : SplitIndexSystem s r φ) (j : Fin (s + 1)) (f : φ) (i : polynomial_variable_type_1 s r φ) :
    coordinate_exponent_1 P j f i ≤ 1 + (s + r) := by
  have h1 : ∀ a b : polynomial_variable_type_1 s r φ, parametrization_of_codim_one a 1 b ≤ 1 := fun a b => by
    unfold parametrization_of_codim_one; split_ifs <;> omega
  calc coordinate_exponent_1 P j f i
      = parametrization_of_codim_one (branch_index (P.shape f).real) 1 i + ∑ k, parametrization_of_codim_one (level_variable j f k) 1 i := by
        simp [coordinate_exponent_1, Finset.sum_apply]
    _ ≤ 1 + ∑ _k : Fin (s + r), 1 := add_le_add (h1 _ _) (Finset.sum_le_sum fun k _ => h1 _ _)
    _ = 1 + (s + r) := by simp

end variable_substitution_eval_div_eq_coordinate

open variable_substitution_eval_div_eq_coordinate in
theorem polynomial_expansion_property : variable_substitution_eval_div_eq_coordinate := by
  intro hF h_le_5518 blo_104 hD s r D W T θ e t g φ _ _ P 𝓛 hS F _ c z h_loc_15316 hU h_loc_2086 ev δ j f l i
  have hδ : δ ≠ 0 := hD h_le_5518 blo_104 s r D W T θ e t g φ P 𝓛 hS F c z hU h_loc_2086
  obtain ⟨wed_100, h_loc_8030⟩ := h_loc_15316
  obtain ⟨-, -, hj⟩ := h_loc_8030 f
  obtain ⟨h_loc_1568, h_loc_16003, hfr, -⟩ := hj j
  obtain ⟨-, hlo_105, h_loc_3583⟩ := hU
  set κ := P.shape f
  set u := z.u κ.real
  let pair_indexed_matrix : Matrix (Fin (s + r)) (Fin (s + r)) F := Matrix.of fun i k => z.b j f (i, k)
  let fin_100 : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
    Matrix.of fun l i => u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)
  have hframe := (h_le_5518 s r φ 𝓛.γ F P c (filtered_witt_construction z) z fun l k => by
    simp [distance_sq_extrapolation_bound, eval_nested_mv_polynomial, filtered_witt_construction]).1 j
  have hM : (infinite_place_theta_matrix P 𝓛 j f).map ev = fin_100 * pair_indexed_matrix := by
    ext l k
    simp only [Matrix.map_apply, infinite_place_theta_matrix, map_mul, map_pow, eval_filtered_witt, eval_filtered_witt_coordinate c z wed_100,
      hframe, Matrix.mul_apply, Matrix.of_apply, fin_100, pair_indexed_matrix, ev]
    exact hfr l k
  have hB : (polynomial_block_matrix 𝓛 j f).map ev = pair_indexed_matrix := by
    ext i k
    simp only [Matrix.map_apply, polynomial_block_matrix, Matrix.of_apply, ev, eval_upper_entry_poly, pair_indexed_matrix]
    split_ifs with hik
    · rfl
    · exact (h_loc_16003 (i, k) (lt_of_not_ge hik)).symm
  have dif_105 : pair_indexed_matrix.det = ∏ i, z.b j f (i, i) :=
    Matrix.det_of_isUpperTriangular fun i k hki => h_loc_16003 (i, k) hki
  have hadj := RingHom.map_adjugate ev (polynomial_block_matrix 𝓛 j f)
  simp only [RingHom.mapMatrix_apply] at hadj
  have key : (infinite_place_theta_matrix P 𝓛 j f * (polynomial_block_matrix 𝓛 j f).adjugate).map ev = pair_indexed_matrix.det • fin_100 := by
    rw [Matrix.map_mul, hadj, hB, hM, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one]
  have hnum : ev (split_index_coordinate_polynomial P 𝓛 j f l i) = u * (∏ k, z.b j f (k, k)) * z.y j f (some l, i) := by
    have hli := congrFun (congrFun key l) i
    simp only [Matrix.map_apply] at hli
    simp only [split_index_coordinate_polynomial, map_sub, map_mul, map_intCast, map_prod, hli, ev,
      eval_split_coordinate_poly c P z j f i (h_loc_1568 · i), eval_upper_entry_poly, le_refl, ite_true]
    simp only [Matrix.smul_apply, fin_100, Matrix.of_apply, dif_105, smul_eq_mul]
    ring
  have hN : ∀ k, coordinate_exponent_1 P j f k ≤ place_degree_bound g := fun k => by
    have h2 : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    have := coordinate_exponent_le P j f k
    unfold place_degree_bound
    obtain ⟨-, -, hg⟩ := hS
    omega
  have hinv : δ⁻¹ * ∏ k, ev (split_index_polynomial P 𝓛 k) ^ place_degree_bound g = 1 := by
    have h_loc_7871 : δ = ∏ k, ev (split_index_polynomial P 𝓛 k) ^ place_degree_bound g := by
      simp only [δ, ev, exists_denominator_of_polynomial_relation, map_prod, map_pow]
    rw [← h_loc_7871]
    exact inv_mul_cancel₀ hδ
  have h_loc_19293 := hF F _ (fun k => ev (split_index_polynomial P 𝓛 k)) (place_degree_bound g) (coordinate_exponent_1 P j f) δ⁻¹
    (ev (split_index_coordinate_polynomial P 𝓛 j f l i)) hN hinv
  rw [coordinate_exponent_eq_product, hnum] at h_loc_19293
  have hdiag : ∀ k, ev (split_index_polynomial P 𝓛 (level_variable j f k)) = z.b j f (k, k) := fun k => by
    simp [split_index_polynomial, level_variable, ev, eval_upper_entry_poly]
  have hunif : ev (split_index_polynomial P 𝓛 (branch_index (P.shape f).real)) = u := by
    simp [split_index_polynomial, branch_index, ev, eval_filtered_witt, u, κ]
  simp only [hdiag, hunif] at h_loc_19293
  have eva_108 : u * ∏ k, z.b j f (k, k) ≠ 0 :=
    mul_ne_zero (hlo_105 _).1 (Finset.prod_ne_zero_iff.2 fun k _ => (h_loc_3583 j).2 f k)
  show ev (exists_affine_germ_fraction P 𝓛 g (coordinate_exponent_1 P j f) (split_index_coordinate_polynomial P 𝓛 j f l i)) / δ = _
  have exi_115 : ev (exists_affine_germ_fraction P 𝓛 g (coordinate_exponent_1 P j f) (split_index_coordinate_polynomial P 𝓛 j f l i)) =
      ev (split_index_coordinate_polynomial P 𝓛 j f l i) * ∏ k, ev (split_index_polynomial P 𝓛 k) ^ (place_degree_bound g - coordinate_exponent_1 P j f k) := by
    simp [exists_affine_germ_fraction, ev]
  rw [div_eq_inv_mul, exi_115, hnum]
  apply mul_right_cancel₀ eva_108
  linear_combination h_loc_19293

end w_arith.FixedDegree_1
