import P.ValuedDerivationCondition_M73788

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations
open Classical w_arith.BaseValGeom Equiv

namespace valuation_field_condition_holds_2

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem generic_fiber_relations_perm {u : Fin 4 → F} (h : w_arith.LevelSeven_1.Com_101 D u) (σ : Equiv.Perm (Fin 4)) :
    w_arith.LevelSeven_1.Com_101 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (fun e => hij (σ.injective e))
  mat_109 := by
    obtain ⟨i, j, hij⟩ := h.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem seventh_weight_comp_perm (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E : F) :
    exists_fixed_tripotent_of_idempotent w (u ∘ σ) E = w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ^ 7 := by
  unfold exists_fixed_tripotent_of_idempotent
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ u]

theorem tripotent_independent_of_choice (w : Valuation F Γ) (v : Fin 4 → F) (E E' : F)
    (h : exists_fixed_tripotent_of_idempotent w v (E - E') < exists_fixed_tripotent_of_idempotent w v E) : exists_fixed_tripotent_of_idempotent w v E' = exists_fixed_tripotent_of_idempotent w v E := by
  have key : ∀ X, exists_fixed_tripotent_of_idempotent w v X = (w ((∏ i, v i) ^ 2 / v 0) * w X ^ 7) ^ 7 := by
    intro X
    unfold exists_fixed_tripotent_of_idempotent
    simp only [map_pow, map_mul, div_eq_mul_inv, mul_pow]
    ac_rfl
  have hlt : w (E - E') < w E := by
    by_contra hc
    push Not at hc
    rw [key, key] at h
    exact absurd h (not_lt.2 (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hc 7)) 7))
  have hE : w E' = w E := by
    have := Valuation.map_sub_eq_of_lt_left w hlt
    rwa [sub_sub_cancel] at this
  rw [key, key, hE]

theorem dyadic_quadratic_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hF : QuadraticValuationEstimates w δ q) (hN : number_field_tuple_bound) (hS : valuation_extension_hypothesis)
    (k : Fin 4) (hr : valued_derivation_condition_1 D w δ q u k) (σ : Equiv.Perm (Fin 4)) (E : F) (hσ : σ 0 = k)
    (hE : valuation_constraint D w δ q (u ∘ σ) E) : exists_fixed_tripotent_of_idempotent w (u ∘ σ) E = arithmetic_compatibility_of_three_comparisons D w δ u := by
  obtain ⟨τ, inverse_matrix_relations, hτ, h_loc_1940, h_loc_6260⟩ := hr
  have wed_100 := generic_fiber_relations_perm hu τ
  obtain ⟨-, hN2⟩ := hN K F D (u ∘ τ) wed_100 w δ q h2 hA hF
  obtain ⟨hlo_118, h_lt_366, -⟩ := hS K F D u hu w δ q h2 hA hF
  have hcomp : (u ∘ τ) ∘ (τ⁻¹ * σ) = u ∘ σ := by
    funext i
    simp
  have h0 : (τ⁻¹ * σ) 0 = 0 := by
    simp [Equiv.Perm.mul_apply, hσ, ← hτ]
  have hle := (hN2 inverse_matrix_relations h_loc_1940).2 (τ⁻¹ * σ) E h0 (by rwa [hcomp])
  rw [h_lt_366 τ] at hle
  have h_lt_205 : 0 < arithmetic_compatibility_of_three_comparisons D w δ u := zero_lt_iff.2 hlo_118
  have eval2_smul_of_is_homogeneous : w 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D w δ u < arithmetic_compatibility_of_three_comparisons D w δ u :=
    mul_lt_of_lt_one_left h_lt_205 (pow_lt_one₀ zero_le h2 (by norm_num))
  have heq := tripotent_independent_of_choice w (u ∘ τ) inverse_matrix_relations E (lt_of_le_of_lt hle (by rw [h_loc_6260]; exact eval2_smul_of_is_homogeneous))
  calc exists_fixed_tripotent_of_idempotent w (u ∘ σ) E = exists_fixed_tripotent_of_idempotent w (u ∘ τ) E := by rw [seventh_weight_comp_perm, seventh_weight_comp_perm, hσ, hτ]
    _ = arithmetic_compatibility_of_three_comparisons D w δ u := heq.trans h_loc_6260

theorem log_deriv_div_explicit {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : exists_integral_adjoint_separator D (a / b) = D a / a - D b / b := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem seventh_pow_le_of_scaled_le {N X Y m c m' : Γ} (hN : N ≠ 0) (h : N * X ≤ c * Y)
    (hm : m * c ^ 7 ≤ m' * N ^ 7) : m * X ^ 7 ≤ m' * Y ^ 7 := by
  have h7 : (N * X) ^ 7 ≤ (c * Y) ^ 7 := pow_le_pow_left' h 7
  have key : m * X ^ 7 * N ^ 7 ≤ m' * Y ^ 7 * N ^ 7 := by
    calc m * X ^ 7 * N ^ 7 = m * (N * X) ^ 7 := by rw [mul_pow]; ac_rfl
      _ ≤ m * (c * Y) ^ 7 := mul_le_mul_right h7 m
      _ = m * c ^ 7 * Y ^ 7 := by rw [mul_pow, mul_assoc]
      _ ≤ m' * N ^ 7 * Y ^ 7 := mul_le_mul_left hm _
      _ = m' * Y ^ 7 * N ^ 7 := by rw [mul_right_comm]
  have polynomial_data_11 : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  have := mul_le_mul_left key (N ^ 7)⁻¹
  rwa [mul_inv_cancel_right₀ polynomial_data_11, mul_inv_cancel_right₀ polynomial_data_11] at this

theorem weighted_seventh_max_bound {N X AnalyticPolynomials_1 DedekindArithmetic_10 m c1 c2 m1 dot_product_singleton_words : Γ} (hN : N ≠ 0)
    (h : N * X ≤ max (c1 * AnalyticPolynomials_1) (c2 * DedekindArithmetic_10)) (hm1 : m * c1 ^ 7 ≤ m1 * N ^ 7)
    (par_101 : m * c2 ^ 7 ≤ dot_product_singleton_words * N ^ 7) : m * X ^ 7 ≤ max (m1 * AnalyticPolynomials_1 ^ 7) (dot_product_singleton_words * DedekindArithmetic_10 ^ 7) := by
  rcases le_max_iff.1 h with h | h
  · exact le_max_of_le_left (seventh_pow_le_of_scaled_le hN h hm1)
  · exact le_max_of_le_right (seventh_pow_le_of_scaled_le hN h par_101)

theorem mul_seventh_pow_le {p a c N : Γ} (ha : a ≤ N) (hc : c ≤ N) :
    p * a * c ^ 7 ≤ p * c * N ^ 7 := by
  calc p * a * c ^ 7 = p * c * (a * c ^ 6) := by
        rw [show (7 : ℕ) = 6 + 1 from rfl, pow_succ]; ac_rfl
    _ ≤ p * c * (N * N ^ 6) := mul_le_mul_right (mul_le_mul' ha (pow_le_pow_left' hc 6)) _
    _ = p * c * N ^ 7 := by rw [← pow_succ']

theorem valuation_expression_bound {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} (hN : N ≠ 0)
    {s small_range_measure_transfer general_position_polynomial_transform transform_germ_index ub X P Q : F} (e : s * X = -(transform_germ_index * P + ub * Q)) (hs : N ≤ w s)
    (hi : w small_range_measure_transfer ≤ N) (hj : w general_position_polynomial_transform ≤ N) (ha : w transform_germ_index ≤ N) (hb : w ub ≤ N) :
    w small_range_measure_transfer * w general_position_polynomial_transform * w X ^ 7 ≤ max (w small_range_measure_transfer * w transform_germ_index * w P ^ 7) (w general_position_polynomial_transform * w ub * w Q ^ 7) := by
  have h1 : N * w X ≤ max (w transform_germ_index * w P) (w ub * w Q) := by
    calc N * w X ≤ w s * w X := mul_le_mul_left hs _
      _ = w (transform_germ_index * P + ub * Q) := by rw [← map_mul, e, Valuation.map_neg]
      _ ≤ max (w (transform_germ_index * P)) (w (ub * Q)) := Valuation.map_add _ _ _
      _ = max (w transform_germ_index * w P) (w ub * w Q) := by rw [map_mul, map_mul]
  exact weighted_seventh_max_bound hN h1 (mul_seventh_pow_le hj ha)
    (by rw [mul_comm (w small_range_measure_transfer) (w general_position_polynomial_transform)]; exact mul_seventh_pow_le hi hb)

theorem maximal_first_of_height_gap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ)
    (hn : w_arith.LevelSeven_1.o153732 D w u < w_arith.LevelSeven_1.f670928 D w u) (h0 : w (u 0) = n746359 w u) :
    w (u 0 + u 1) < n746359 w u := by
  by_contra hc
  rw [not_lt] at hc
  have hW : ∀ k, w (u k) ≤ n746359 w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  have hN : n746359 w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 (hu.ne 0)
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → F, ∀ i, x i = D (u i) / u i := ⟨_, fun _ => rfl⟩
  have hom : ∀ i j, exists_integral_adjoint_separator D (u i / u j) = x i - x j := fun i j => by
    rw [hx, hx]
    exact log_deriv_div_explicit D (hu.ne i) (hu.ne j)
  have h_loc_24253 : ∀ i, u i * x i = D (u i) := fun i => by
    rw [hx]
    exact mul_div_cancel₀ _ (hu.ne i)
  have h_loc_18517 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hsum : u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 = 0 := by
    rw [h_loc_24253 0, h_loc_24253 1, h_loc_24253 2, h_loc_24253 3]
    simpa using congrArg D h_loc_18517
  obtain ⟨T, hT⟩ : ∃ T : Fin 4 → Fin 4 → Γ,
      ∀ i j, T i j = w (u i) * w (u j) * w (x i - x j) ^ 7 := ⟨_, fun _ _ => rfl⟩
  have hTs : ∀ i j, T j i = T i j := fun i j => by
    rw [hT, hT, mul_comm (w (u j)), Valuation.map_sub_swap]
  have hpp : ∀ i j, w_arith.LevelSeven_1.pp D w u i j = T i j / n746359 w u ^ 2 := fun i j => by
    rw [w_arith.LevelSeven_1.pp, hom, map_mul, map_mul, map_pow, hT]
  have h_loc_20796 : (u 0 + u 1) * (x 1 - x 2) = -(u 0 * (x 0 - x 1) + u 3 * (x 3 - x 2)) := by
    linear_combination hsum - x 2 * h_loc_18517
  have h_loc_12645 : (u 0 + u 1) * (x 1 - x 3) = -(u 0 * (x 0 - x 1) + u 2 * (x 2 - x 3)) := by
    linear_combination hsum - x 3 * h_loc_18517
  have h_loc_7068 : (u 0 + u 1) * (x 0 - x 2) = -(u 1 * (x 1 - x 0) + u 3 * (x 3 - x 2)) := by
    linear_combination hsum - x 2 * h_loc_18517
  have h_loc_24590 : (u 0 + u 1) * (x 0 - x 3) = -(u 1 * (x 1 - x 0) + u 2 * (x 2 - x 3)) := by
    linear_combination hsum - x 3 * h_loc_18517
  have h12 : T 1 2 ≤ max (T 0 1) (T 2 3) := by
    have := valuation_expression_bound w hN h_loc_20796 hc (hW 1) (hW 2) (hW 0) (hW 3)
    rw [mul_comm (w (u 1)) (w (u 0)), Valuation.map_sub_swap w (x 3) (x 2)] at this
    simpa only [hT] using this
  have h13 : T 1 3 ≤ max (T 0 1) (T 2 3) := by
    have := valuation_expression_bound w hN h_loc_12645 hc (hW 1) (hW 3) (hW 0) (hW 2)
    rw [mul_comm (w (u 1)) (w (u 0)), mul_comm (w (u 3)) (w (u 2))] at this
    simpa only [hT] using this
  have h_ne_143 : T 0 2 ≤ max (T 0 1) (T 2 3) := by
    have := valuation_expression_bound w hN h_loc_7068 hc (hW 0) (hW 2) (hW 1) (hW 3)
    rw [Valuation.map_sub_swap w (x 1) (x 0), Valuation.map_sub_swap w (x 3) (x 2)] at this
    simpa only [hT] using this
  have h_loc_5483 : T 0 3 ≤ max (T 0 1) (T 2 3) := by
    have := valuation_expression_bound w hN h_loc_24590 hc (hW 0) (hW 3) (hW 1) (hW 2)
    rw [Valuation.map_sub_swap w (x 1) (x 0), mul_comm (w (u 3)) (w (u 2))] at this
    simpa only [hT] using this
  have hd : ∀ i, T i i ≤ max (T 0 1) (T 2 3) := fun i => by simp [hT]
  have key : ∀ i j, T i j ≤ max (T 0 1) (T 2 3) := by
    intro i j
    have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl
    all_goals first
      | exact hd _
      | exact le_max_left _ _
      | exact le_max_right _ _
      | exact h12 | exact h13 | exact h_ne_143 | exact h_loc_5483
      | (rw [hTs 0 1]; exact le_max_left _ _)
      | (rw [hTs 2 3]; exact le_max_right _ _)
      | (rw [hTs 1 2]; exact h12) | (rw [hTs 1 3]; exact h13)
      | (rw [hTs 0 2]; exact h_ne_143) | (rw [hTs 0 3]; exact h_loc_5483)
  have height_ratio_le : ∀ a b : Γ, a ≤ b → a / n746359 w u ^ 2 ≤ b / n746359 w u ^ 2 := fun a b h => by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left h _
  have hle : w_arith.LevelSeven_1.f670928 D w u ≤ w_arith.LevelSeven_1.o153732 D w u := by
    refine Finset.sup_le fun c _ => ?_
    simp only [w_arith.LevelSeven_1.o153732, hpp]
    rcases le_max_iff.1 (key c.1 c.2) with h | h
    · exact le_max_of_le_left (height_ratio_le _ _ h)
    · exact le_max_of_le_right (height_ratio_le _ _ h)
  exact absurd hn (not_lt.2 hle)

theorem tuple_norm_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem log_deriv_inverse {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) (hx : x ≠ 0) : exists_integral_adjoint_separator D x⁻¹ = -exists_integral_adjoint_separator D x := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem pair_value_symm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    w_arith.LevelSeven_1.pp D w u j i = w_arith.LevelSeven_1.pp D w u i j := by
  unfold w_arith.LevelSeven_1.pp
  rw [show u j / u i = (u i / u j)⁻¹ from (inv_div _ _).symm,
    log_deriv_inverse D _ (div_ne_zero hi hj), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem pair_weight_reindex_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    w_arith.LevelSeven_1.pp D w (u ∘ σ) i j = w_arith.LevelSeven_1.pp D w u (σ i) (σ j) := by
  unfold w_arith.LevelSeven_1.pp
  rw [tuple_norm_comp_perm]
  rfl

theorem height_perm_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    w_arith.LevelSeven_1.f670928 D w (u ∘ σ) = w_arith.LevelSeven_1.f670928 D w u := by
  unfold w_arith.LevelSeven_1.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pair_weight_reindex_1]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [pair_weight_reindex_1] using this

theorem not_square_corner_of_lt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (h : w (v 1) < w (v 0)) : ¬ SquareCornerBounds D w v := by
  intro hN
  have := hN.2.1
  rw [Valuation.map_add_eq_of_lt_left w h] at this
  exact absurd h (not_lt.2 this.le)

theorem not_square_corner_transform {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hN : ¬ SquareCornerBounds D w v) (h2 : w (v 2) < w (v 0))
    (h3 : w (v 3) < w (v 0)) : ∀ i, ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq i v) := by
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl
  · have e : mul_eq_map_inv_of_inv_eq 0 v = v := by
      funext k
      simp [mul_eq_map_inv_of_inv_eq]
    rwa [e]
  · exact not_square_corner_of_lt D w _ (by simpa [mul_eq_map_inv_of_inv_eq, Equiv.swap_apply_of_ne_of_ne] using h2)
  · exact not_square_corner_of_lt D w _ (by simpa [mul_eq_map_inv_of_inv_eq, Equiv.swap_apply_of_ne_of_ne] using h3)

theorem height_gap_first_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ)
    (hn : w_arith.LevelSeven_1.o153732 D w u < w_arith.LevelSeven_1.f670928 D w u) (h0 : w (u 0) = n746359 w u)
    (hei_103 : w (u 0 + u 1) < n746359 w u) (δ q : F → F) :
    w (u 1) = n746359 w u ∧
    ((SquareCornerBounds D w u ∧ w (u 2) = w (u 3) ∧ valuation_constraint D w δ q u (valuation_test_element D δ q u / u 0) ∧
        valuation_constraint D w δ q (u ∘ swap 0 1) (valuation_test_element D δ q (u ∘ swap 0 1) / u 1)) ∨
      (¬ SquareCornerBounds D w u ∧ w (u 2) < n746359 w u ∧ w (u 3) < n746359 w u ∧ w (u 0 + u 1) = scaled_from_cols_weight_le w u * n746359 w u ∧
        valuation_constraint D w δ q u (transfer_derivation_bounds D δ q u / u 0) ∧
        valuation_constraint D w δ q (u ∘ swap 0 1) (transfer_derivation_bounds D δ q (u ∘ swap 0 1) / u 1))) := by
  have eva_108 := hu.ne
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have h_ne_zero_861 : n746359 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 (eva_108 0)
  have h1 : w (u 1) = n746359 w u := by
    refine le_antisymm (hle 1) ?_
    by_contra hc
    push Not at hc
    have e := Valuation.map_add_eq_of_lt_left w (show w (u 1) < w (u 0) by rwa [h0])
    rw [e, h0] at hei_103
    exact lt_irrefl _ hei_103
  have hsum : u 2 = -(u 0 + u 1) - u 3 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    linear_combination e
  have hsum' : u 0 + u 1 = -(u 2 + u 3) := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    linear_combination e
  have height_cons_one_le_sum : (u ∘ swap 0 1) 0 = u 1 := by simp
  have hv1 : (u ∘ swap 0 1) 1 = u 0 := by simp
  have polynomial_span_condition_holds : (u ∘ swap 0 1) 2 = u 2 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have h_le_6051 : (u ∘ swap 0 1) 3 = u 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have hnA : n746359 w (u ∘ swap 0 1) = n746359 w u := tuple_norm_comp_perm w u _
  have hep : w_arith.LevelSeven_1.f670928 D w (u ∘ swap 0 1) = w_arith.LevelSeven_1.f670928 D w u := height_perm_invariant D w u _
  have hnn : w_arith.LevelSeven_1.o153732 D w (u ∘ swap 0 1) = w_arith.LevelSeven_1.o153732 D w u := by
    unfold w_arith.LevelSeven_1.o153732
    have e2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
    have spe_100 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
    rw [pair_weight_reindex_1, pair_weight_reindex_1, swap_apply_left, swap_apply_right, e2, spe_100,
      pair_value_symm D w u 0 1 (eva_108 0) (eva_108 1)]
  refine ⟨h1, ?_⟩
  rcases lt_or_ge (w (u 0 + u 1)) (w (u 3)) with h3 | h3
  · left
    have hN : SquareCornerBounds D w u := ⟨hn, by rwa [h1], h3⟩
    have h_loc_15339 : SquareCornerBounds D w (u ∘ swap 0 1) := by
      refine ⟨by rw [hnn, hep]; exact hn, ?_, ?_⟩
      · rw [height_cons_one_le_sum, hv1, add_comm, h0]; exact hei_103
      · rw [height_cons_one_le_sum, hv1, h_le_6051, add_comm]; exact h3
    refine ⟨hN, ?_, Or.inl ⟨hN, rfl⟩, Or.inl ⟨h_loc_15339, by rw [height_cons_one_le_sum]⟩⟩
    rw [hsum, sub_eq_add_neg, Valuation.map_add_eq_of_lt_right w
      (by rwa [Valuation.map_neg, Valuation.map_neg]), Valuation.map_neg]
  · right
    have hN : ¬ SquareCornerBounds D w u := fun h => absurd h.2.2 (not_lt.2 h3)
    have h_loc_24669 : w (u 3) < n746359 w u := lt_of_le_of_lt h3 hei_103
    have h_le_4976 : w (u 2) ≤ w (u 0 + u 1) := by
      rw [hsum]
      refine (Valuation.map_sub w _ _).trans ?_
      rw [Valuation.map_neg]
      exact max_le le_rfl h3
    have h2' : w (u 2) < n746359 w u := lt_of_le_of_lt h_le_4976 hei_103
    have hM : w (u 0 + u 1) = max (w (u 2)) (w (u 3)) := by
      refine le_antisymm ?_ (max_le h_le_4976 h3)
      rw [hsum', Valuation.map_neg]
      exact Valuation.map_add w _ _
    have aev_102 : scaled_from_cols_weight_le w u * n746359 w u = max (w (u 2)) (w (u 3)) := by
      unfold scaled_from_cols_weight_le
      rw [h0, h1, max_self, min_eq_right (max_le h2'.le h_loc_24669.le), div_mul_cancel₀ _ h_ne_zero_861]
    have h_loc_15339 : ¬ SquareCornerBounds D w (u ∘ swap 0 1) := fun h => by
      have := h.2.2
      rw [height_cons_one_le_sum, hv1, h_le_6051, add_comm] at this
      exact absurd this (not_lt.2 h3)
    refine ⟨hN, h2', h_loc_24669, by rw [aev_102, hM], Or.inr ⟨?_, Or.inl ⟨h0, rfl⟩⟩,
      Or.inr ⟨?_, Or.inl ⟨by rw [height_cons_one_le_sum, hnA, h1], by rw [height_cons_one_le_sum]⟩⟩⟩
    · exact not_square_corner_transform D w u hN (by rwa [h0]) (by rwa [h0])
    · exact not_square_corner_transform D w _ h_loc_15339 (by rwa [height_cons_one_le_sum, polynomial_span_condition_holds, h1]) (by rwa [height_cons_one_le_sum, h_le_6051, h1])

theorem valuation_half_le {F : Type} [Field F] (w : Valuation F Γ) (x : F) (y : Γ)
    (h : w x ≤ w 2 * y) : w (x / 2) ≤ y := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, div_zero, map_zero]
    exact zero_le
  · have hw : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
    rw [map_div₀, div_le_iff₀ hw, mul_comm]
    exact h

theorem weighted_delta_zero {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : WeightedFiberEstimate 2 w δ) : δ 0 = 0 := by
  have h := hA.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem valuation_operator_one_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : WeightedFiberEstimate 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hA.mul 1 1
  simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one, Nat.cast_ofNat] at h
  exact h

theorem weighted_delta_neg_one_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : WeightedFiberEstimate 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hA.add 1 (-1)
  simp only [add_neg_cancel, weighted_delta_zero hA, Valuation.map_neg, map_one, max_self,
    mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) (valuation_operator_one_le hA)

theorem factor_eq_log_deriv_cross {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : symbol D δ g h = δ g / g * exists_integral_adjoint_separator D h - δ h / h * exists_integral_adjoint_separator D g := by
  simp only [symbol, exists_integral_adjoint_separator]
  ring

theorem automorphy_factor_mul_defect {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) :
    (∀ g g' h : F, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h) ≤ w (exists_integral_adjoint_separator D h)) ∧
    (∀ g h : F, sec_103 D δ g h = -sec_103 D δ h g) ∧
    (∀ g : F, w (sec_103 D δ g 1) ≤ w (exists_integral_adjoint_separator D g) ∧ w (sec_103 D δ g (-1)) ≤ w (exists_integral_adjoint_separator D g)) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 → 1 + h ≠ 0 →
      w ((1 + h) * sec_103 D δ g (1 + h) - h * sec_103 D δ g h) ≤ max 1 (w h) * w (exists_integral_adjoint_separator D g)) ∧
    (∀ g : F, g ≠ 0 → g ≠ 1 → w (g - 1) * w (sec_103 D δ g (g - 1)) ≤ max (w g) 1 * w (exists_integral_adjoint_separator D g)) := by
  have exists_norm_reduction : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g g' h hg hg' hh
    have e : sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h =
        ((δ (g * g') - g * δ g' - g' * δ g) / (g * g') * exists_integral_adjoint_separator D h) / 2 := by
      simp only [sec_103, factor_eq_log_deriv_cross, exists_integral_adjoint_separator, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e]
    apply valuation_half_le
    have hm := hA.mul g g'
    rw [exists_norm_reduction] at hm
    have hpos : (0 : Γ) < w (g * g') :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (mul_ne_zero hg hg'))
    rw [map_mul]
    refine mul_le_mul_left ?_ _
    rw [map_div₀, div_le_iff₀ hpos, map_mul]
    exact hm
  · intro g h
    simp only [sec_103, symbol]
    ring
  · intro g
    constructor
    · have e : sec_103 D δ g 1 = (-(δ 1) * exists_integral_adjoint_separator D g) / 2 := by
        simp only [sec_103, symbol, exists_integral_adjoint_separator, Derivation.map_one_eq_zero, mul_zero, zero_sub, mul_one]
        ring
      rw [e]
      apply valuation_half_le
      rw [map_mul, Valuation.map_neg]
      exact mul_le_mul_left (valuation_operator_one_le hA) _
    · have e : sec_103 D δ g (-1) = (δ (-1) * exists_integral_adjoint_separator D g) / 2 := by
        simp only [sec_103, symbol, exists_integral_adjoint_separator, map_neg, Derivation.map_one_eq_zero, neg_zero, mul_zero,
          zero_sub, mul_neg, mul_one]
        ring
      rw [e]
      apply valuation_half_le
      rw [map_mul]
      exact mul_le_mul_left (weighted_delta_neg_one_le hA) _
  · intro g h hg hh h1
    have e : (1 + h) * sec_103 D δ g (1 + h) - h * sec_103 D δ g h = (-(δ (1 + h) - δ h) * exists_integral_adjoint_separator D g) / 2 := by
      simp only [sec_103, symbol, exists_integral_adjoint_separator, map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
      ring
    rw [e]
    apply valuation_half_le
    have ha := hA.add 1 h
    rw [exists_norm_reduction, map_one] at ha
    have hb : w (δ (1 + h) - δ h) ≤ w 2 * max 1 (w h) := by
      have e2 : δ (1 + h) - δ h = (δ (1 + h) - δ 1 - δ h) + δ 1 := by ring
      rw [e2]
      exact Valuation.map_add_le w ha
        ((valuation_operator_one_le hA).trans (le_mul_of_one_le_right zero_le (le_max_left _ _)))
    rw [map_mul, Valuation.map_neg, ← mul_assoc]
    exact mul_le_mul_left hb _
  · intro g hg hg1
    have h_loc_6483 : g - 1 ≠ 0 := sub_ne_zero.2 hg1
    have e : (g - 1) * sec_103 D δ g (g - 1) = ((δ g - δ (g - 1)) * exists_integral_adjoint_separator D g) / 2 := by
      simp only [sec_103, symbol, exists_integral_adjoint_separator, map_sub, Derivation.map_one_eq_zero, sub_zero]
      field_simp
    rw [← map_mul, e]
    apply valuation_half_le
    have ha := hA.add (g - 1) 1
    rw [exists_norm_reduction, map_one, sub_add_cancel] at ha
    have hm : max (w (g - 1)) 1 ≤ max (w g) 1 := by
      refine max_le ?_ (le_max_right _ _)
      have := Valuation.map_sub w g 1
      rwa [map_one] at this
    have hb : w (δ g - δ (g - 1)) ≤ w 2 * max (w g) 1 := by
      have e2 : δ g - δ (g - 1) = (δ g - δ (g - 1) - δ 1) + δ 1 := by ring
      rw [e2]
      exact Valuation.map_add_le w (ha.trans (mul_le_mul_right hm _))
        ((valuation_operator_one_le hA).trans (le_mul_of_one_le_right zero_le (le_max_right _ _)))
    rw [map_mul, ← mul_assoc]
    exact mul_le_mul_left hb _

theorem normalized_log_deriv_square_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (h0 : w (u 0) = n746359 w u) :
    exists_fixed_tripotent_of_idempotent w u (exists_integral_adjoint_separator D (u 2 / u 3) ^ 2 / u 0) ≤ w_arith.LevelSeven_1.o153732 D w u ^ 14 := by
  unfold exists_fixed_tripotent_of_idempotent
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  apply pow_le_pow_left' _ 7
  by_cases hu0 : u 0 = 0
  · simp [hu0]
  have hX : (∏ i, u i) ^ 2 * (exists_integral_adjoint_separator D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
      (u 1 / u 0) ^ 2 * ((u 2 * u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7) ^ 2 / u 0 ^ 4) := by
    rw [Fin.prod_univ_four]
    field_simp
  have hb : w (u 1) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1)
  have hA : n746359 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 hu0
  have h23 : w_arith.LevelSeven_1.pp D w u 2 3 ≤ w_arith.LevelSeven_1.o153732 D w u := le_max_right _ _
  rw [hX]
  simp only [map_mul, map_div₀, map_pow, h0]
  calc (w (u 1) / n746359 w u) ^ 2 * ((w (u 2) * w (u 3) * w (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7) ^ 2 / n746359 w u ^ 4)
      ≤ 1 * ((w (u 2) * w (u 3) * w (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7) ^ 2 / n746359 w u ^ 4) := by
        gcongr ?_ * _
        exact pow_le_one' ((div_le_one₀ (zero_lt_iff.2 hA)).2 hb) 2
    _ = w_arith.LevelSeven_1.pp D w u 2 3 ^ 2 := by
        unfold w_arith.LevelSeven_1.pp
        rw [one_mul, div_pow, ← pow_mul, map_mul, map_mul, map_pow]
    _ ≤ w_arith.LevelSeven_1.o153732 D w u ^ 2 := pow_le_pow_left' h23 2

theorem fiber_gap_of_maximal_first {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F)
    (hn : w_arith.LevelSeven_1.o153732 D w u < w_arith.LevelSeven_1.f670928 D w u) (h0 : w (u 0) = n746359 w u)
    (int_109 : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u = w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u) (hR : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u ≠ 0) :
    exists_fixed_tripotent_of_idempotent w u (exists_integral_adjoint_separator D (u 2 / u 3) ^ 2 / u 0) < w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
  have hle := normalized_log_deriv_square_le D u w h0
  rw [int_109] at hR ⊢
  by_cases form_nonneg_of_mem : w_arith.LevelSeven_1.o153732 D w u = 0
  · rw [form_nonneg_of_mem, zero_pow (by norm_num)] at hle
    exact lt_of_le_of_lt hle (zero_lt_iff.2 hR)
  · refine lt_of_le_of_lt hle (lt_of_lt_of_le ?_ (le_max_of_le_left (le_max_left _ _)))
    rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul, sq]
    exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hn (zero_lt_iff.2 form_nonneg_of_mem)) zero_le
      (by norm_num)

theorem rational_square_identity {F : Type} [Field F]
    (b h h_arg_10224 fU transformed_component f1 h_arg_12548 h_arg_12372 j logarithmic_error_bound h_loc_16640 permuted_coordinate_valuation_gap h_loc_6176 h_le_3729 : F) (hb1 : 1 + b ≠ 0) (h_le_3732 : 1 + h ≠ 0)
    (ho : h_le_3729 ^ 2 = b ^ 2 * permuted_coordinate_valuation_gap ^ 2 / (1 + b) ^ 2) :
    (b ^ 2 * h_arg_10224 + b * (logarithmic_error_bound + h_loc_16640) * (permuted_coordinate_valuation_gap - (logarithmic_error_bound + h_loc_16640))) / (1 + b) ^ 2
        - (b ^ 2 * fU + b * logarithmic_error_bound * (permuted_coordinate_valuation_gap - logarithmic_error_bound)) / (1 + b) ^ 2 - h_le_3729 ^ 2
        - (b * h_loc_16640 * (permuted_coordinate_valuation_gap - 2 * logarithmic_error_bound - h_loc_16640)
          + b ^ 2 * (h ^ 2 * (h_arg_12372 - j ^ 2) + h * permuted_coordinate_valuation_gap * (h_loc_6176 - permuted_coordinate_valuation_gap)) / (1 + h) ^ 2) / (1 + b) ^ 2
        - b ^ 2 * h ^ 2 * j ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) =
      b ^ 2 / (1 + b) ^ 2 * ((h_arg_10224 - fU - transformed_component) + (transformed_component - f1 - h_arg_12548) + (f1 - permuted_coordinate_valuation_gap ^ 2)
        + ((1 + h) ^ 2 * h_arg_12548 - h ^ 2 * h_arg_12372 - h * permuted_coordinate_valuation_gap * (h_loc_6176 - permuted_coordinate_valuation_gap)) / (1 + h) ^ 2) := by
  rw [ho]
  field_simp
  ring

theorem gram_comm_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : gram_form_eq_quadratic_of_sum D δ q g h = gram_form_eq_quadratic_of_sum D δ q h g := by
  unfold gram_form_eq_quadratic_of_sum sec_103 symbol
  ring

theorem log_deriv_mul_nonzero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : exists_integral_adjoint_separator D (g * g') = exists_integral_adjoint_separator D g + exists_integral_adjoint_separator D g' := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem log_deriv_neg_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem log_deriv_square_ratio {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b : F) (hx : x ≠ 0) (hb : b ≠ 0) (hbx : 1 + b = -x) :
    exists_integral_adjoint_separator D x ^ 2 = b ^ 2 * exists_integral_adjoint_separator D b ^ 2 / (1 + b) ^ 2 := by
  have hb' : b = -x - 1 := by linear_combination hbx
  have hD : D b = -D x := by rw [hb', map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  unfold exists_integral_adjoint_separator
  rw [hbx, hD]
  field_simp


theorem dyadic_factor_estimate_1 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hF : QuadraticValuationEstimates w δ q) (hL : EquivariantRadialContraction)
    (hN : SquareCornerBounds D w u) (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    w (valuation_test_element D δ q (u ∘ swap 0 1) - valuation_test_element D δ q u - exists_integral_adjoint_separator D (u 2 / u 3) ^ 2
        - (b * exists_integral_adjoint_separator D (u 0 / u 1) * (exists_integral_adjoint_separator D b - 2 * exists_integral_adjoint_separator D U - exists_integral_adjoint_separator D (u 0 / u 1))
          + b ^ 2 * (h ^ 2 * (gram_form_eq_quadratic_of_sum D δ q b h - sec_103 D δ b h ^ 2) + h * exists_integral_adjoint_separator D b * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D b))
            / (1 + h) ^ 2) / (1 + b) ^ 2
        - b ^ 2 * h ^ 2 * sec_103 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2)) ≤
      w 2 * w b ^ 2 * max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
        (max (size D w δ (-1) b) (max (w (sec_103 D δ b (1 + h))) (w (exists_integral_adjoint_separator D b)))) ^ 2 := by
  obtain ⟨-, hN1, size_le_theta_pow⟩ := hN
  have eva_108 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hei_103 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hu0 := eva_108 0
  have hu1 := eva_108 1
  have hu2 := eva_108 2
  have hu3 := eva_108 3
  have hp : ∀ i, 0 < w (u i) := fun i => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (eva_108 i))
  set A := u 0 / u 1 with h_arg_14139
  have h_ne_zero_861 : A ≠ 0 := div_ne_zero (eva_108 0) (eva_108 1)
  have h_loc_10578 : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 (eva_108 1)) (eva_108 3)
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by rw [hb]; exact div_ne_zero hei_103 (eva_108 3)
  have log_height_linear_family : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hei_103) (eva_108 1)
  have hA1 : 1 + h = -A := by rw [hH, h_arg_14139]; field_simp; ring
  have h_lt_62 : w A = 1 := by
    rw [h_arg_14139, map_div₀, h0, h1]; exact div_self (by rw [← h1]; exact (hp 1).ne')
  have h_loc_16498 : w (1 + h) = 1 := by rw [hA1, Valuation.map_neg, h_lt_62]
  have h_loc_7383 : w h < 1 := by
    rw [hH, map_div₀, Valuation.map_neg, div_lt_one₀ (hp 1)]; exact hN1
  have hwb : w b < 1 := by
    rw [hb, map_div₀, div_lt_one₀ (hp 3)]; exact size_le_theta_pow
  have h_loc_7133 : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hwb
  have hb1 : 1 + b ≠ 0 := fun e => by rw [e, map_zero] at h_loc_7133; exact zero_ne_one h_loc_7133
  have h_le_3732 : 1 + h ≠ 0 := fun e => by rw [e, map_zero] at h_loc_16498; exact zero_ne_one h_loc_16498
  have hbx : 1 + b = -(u 2 / u 3) := by
    have e : u 0 + u 1 = -u 2 - u 3 := by linear_combination hsum
    rw [hb, e]; field_simp; ring
  have hme_110 : -u 0 / u 3 = U * A := by
    rw [hU, h_arg_14139]; field_simp
  have hAn : (-1) * (1 + h) = A := by rw [hA1]; ring
  have h_loc_512 := log_deriv_square_ratio D (u 2 / u 3) b (div_ne_zero (eva_108 2) (eva_108 3)) analytic_polynomial_condition_of_special_linear hbx
  have hom := log_deriv_mul_nonzero D U A h_loc_10578 h_ne_zero_861
  have h_loc_1940 : valuation_test_element D δ q u =
      (b ^ 2 * gram_form_eq_quadratic_of_sum D δ q U b + b * exists_integral_adjoint_separator D U * (exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D U)) / (1 + b) ^ 2 := by
    rw [hb, hU]; rfl
  have number_field_polynomial_4 : valuation_test_element D δ q (u ∘ swap 0 1) =
      (b ^ 2 * gram_form_eq_quadratic_of_sum D δ q (U * A) b + b * exists_integral_adjoint_separator D (U * A) * (exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D (U * A)))
        / (1 + b) ^ 2 := by
    rw [← hme_110, hb, add_comm (u 0)]; rfl
  obtain h_loc_19450 := hL K F D u hu w δ q h2 hA hF
  have L1 := (h_loc_19450 U b A h_loc_10578 analytic_polynomial_condition_of_special_linear h_ne_zero_861).1
  have L2 := (h_loc_19450 (-1) b (1 + h) (by norm_num) analytic_polynomial_condition_of_special_linear h_le_3732).1
  rw [hAn] at L2
  have period_coordinate_list := (h_loc_19450 U b U h_loc_10578 analytic_polynomial_condition_of_special_linear h_loc_10578).2.1
  have exponential_coordinate_list := (h_loc_19450 b h b analytic_polynomial_condition_of_special_linear log_height_linear_family analytic_polynomial_condition_of_special_linear).2.2.2 h_loc_7383.le h_loc_16498
  have key : valuation_test_element D δ q (u ∘ swap 0 1) - valuation_test_element D δ q u - exists_integral_adjoint_separator D (u 2 / u 3) ^ 2
        - (b * exists_integral_adjoint_separator D (u 0 / u 1) * (exists_integral_adjoint_separator D b - 2 * exists_integral_adjoint_separator D U - exists_integral_adjoint_separator D (u 0 / u 1))
          + b ^ 2 * (h ^ 2 * (gram_form_eq_quadratic_of_sum D δ q b h - sec_103 D δ b h ^ 2) + h * exists_integral_adjoint_separator D b * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D b))
            / (1 + h) ^ 2) / (1 + b) ^ 2
        - b ^ 2 * h ^ 2 * sec_103 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) =
      b ^ 2 / (1 + b) ^ 2 * ((gram_form_eq_quadratic_of_sum D δ q (U * A) b - gram_form_eq_quadratic_of_sum D δ q U b - gram_form_eq_quadratic_of_sum D δ q A b)
        + (gram_form_eq_quadratic_of_sum D δ q A b - gram_form_eq_quadratic_of_sum D δ q (-1) b - gram_form_eq_quadratic_of_sum D δ q (1 + h) b)
        + (gram_form_eq_quadratic_of_sum D δ q (-1) b - exists_integral_adjoint_separator D b ^ 2)
        + ((1 + h) ^ 2 * gram_form_eq_quadratic_of_sum D δ q b (1 + h) - h ^ 2 * gram_form_eq_quadratic_of_sum D δ q b h
          - h * exists_integral_adjoint_separator D b * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D b)) / (1 + h) ^ 2) := by
    rw [number_field_polynomial_4, h_loc_1940, hom, gram_comm_1 D δ q (1 + h) b]
    exact rational_square_identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb1 h_le_3732 h_loc_512
  set M := max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
    (max (size D w δ (-1) b) (max (w (sec_103 D δ b (1 + h))) (w (exists_integral_adjoint_separator D b)))) with hM
  have sU : size D w δ U b ≤ M := le_max_of_le_left (le_max_left _ _)
  have coordinate_row_pairing : size D w δ A b ≤ M := le_max_of_le_left (le_max_right _ _)
  have s1 : size D w δ (-1) b ≤ M := le_max_of_le_right (le_max_left _ _)
  have sj : w (sec_103 D δ b (1 + h)) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have subgroup_image_eq_orbit : w (exists_integral_adjoint_separator D b) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have h_le_5752 : size D w δ (1 + h) b ≤ M := by
    have hj : sec_103 D δ (1 + h) b = -sec_103 D δ b (1 + h) := by unfold sec_103 symbol; ring
    have ho : exists_integral_adjoint_separator D (1 + h) = exists_integral_adjoint_separator D A := by rw [hA1, log_deriv_neg_8]
    unfold size
    rw [hj, Valuation.map_neg, ho]
    refine max_le sj (max_le ?_ subgroup_image_eq_orbit)
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) coordinate_row_pairing
  have decode_assignment : w (gram_form_eq_quadratic_of_sum D δ q (U * A) b - gram_form_eq_quadratic_of_sum D δ q U b - gram_form_eq_quadratic_of_sum D δ q A b) ≤ w 2 * M ^ 2 :=
    L1.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le sU coordinate_row_pairing) 2))
  have E2 : w (gram_form_eq_quadratic_of_sum D δ q A b - gram_form_eq_quadratic_of_sum D δ q (-1) b - gram_form_eq_quadratic_of_sum D δ q (1 + h) b) ≤ w 2 * M ^ 2 :=
    L2.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le s1 h_le_5752) 2))
  have indexed_polynomial_row : w (gram_form_eq_quadratic_of_sum D δ q (-1) b - exists_integral_adjoint_separator D b ^ 2) ≤ w 2 * M ^ 2 :=
    period_coordinate_list.trans (mul_le_mul' le_rfl (pow_le_pow_left' subgroup_image_eq_orbit 2))
  have finitary_prime_condition : w (((1 + h) ^ 2 * gram_form_eq_quadratic_of_sum D δ q b (1 + h) - h ^ 2 * gram_form_eq_quadratic_of_sum D δ q b h
      - h * exists_integral_adjoint_separator D b * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D b)) / (1 + h) ^ 2) ≤ w 2 * M ^ 2 := by
    rw [map_div₀, map_pow, h_loc_16498, one_pow, div_one]
    refine exponential_coordinate_list.trans ?_
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl (max_le sj subgroup_image_eq_orbit)) subgroup_image_eq_orbit
  rw [key, map_mul, map_div₀, map_pow, map_pow, h_loc_7133, one_pow, div_one]
  have hS := Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w decode_assignment E2) indexed_polynomial_row) finitary_prime_condition
  calc w b ^ 2 * _ ≤ w b ^ 2 * (w 2 * M ^ 2) := mul_le_mul' le_rfl hS
    _ = w 2 * w b ^ 2 * M ^ 2 := by rw [mul_left_comm, mul_assoc]

theorem weight_div_first_eq (w : Valuation F Γ) (u : Fin 4 → F) (X : F) :
    exists_fixed_tripotent_of_idempotent w u (X / u 0) = (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w X ^ 7) ^ 7 := by
  unfold exists_fixed_tripotent_of_idempotent
  congr 1
  rw [← map_pow, ← map_mul]
  congr 1
  ring

theorem factor_le_of_neg_product {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) (g b h : F) (hg : g ≠ 0) (hb : b ≠ 0)
    (hh : h ≠ 0) (e : g * h = -1 * b) :
    w (sec_103 D δ b h) ≤ max (w (sec_103 D δ g b)) (w (exists_integral_adjoint_separator D b)) := by
  obtain ⟨C1, card_common_zeros_le_of_not_dvd, vanishing_of_many_curve_points_2, -, -⟩ := automorphy_factor_mul_defect D w δ hA
  have e1 := C1 g h b hg hh hb
  have e2 := C1 (-1) b b (neg_ne_zero.2 one_ne_zero) hb hb
  have spe_100 := (vanishing_of_many_curve_points_2 b).2
  have h_ne_zero_1195 : sec_103 D δ b b = 0 := by
    unfold sec_103 symbol
    simp
  rw [e] at e1
  have key : sec_103 D δ b h = -(-sec_103 D δ g b + (sec_103 D δ (-1 * b) b - sec_103 D δ (-1) b - sec_103 D δ b b)
      + sec_103 D δ (-1) b + sec_103 D δ b b - (sec_103 D δ (-1 * b) b - sec_103 D δ g b - sec_103 D δ h b)) := by
    rw [card_common_zeros_le_of_not_dvd b h]
    ring
  have hm : w (exists_integral_adjoint_separator D b) ≤ max (w (sec_103 D δ g b)) (w (exists_integral_adjoint_separator D b)) := le_max_right _ _
  rw [key, Valuation.map_neg]
  refine w.map_sub_le (w.map_add_le (w.map_add_le
    (w.map_add_le ?_ (e2.trans hm)) ?_) ?_) (e1.trans hm)
  · rw [Valuation.map_neg]
    exact le_max_left _ _
  · rw [card_common_zeros_le_of_not_dvd (-1) b, Valuation.map_neg]
    exact spe_100.trans hm
  · rw [h_ne_zero_1195, Valuation.map_zero]
    exact zero_le

theorem square_corner_first_max_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ) (δ : F → F)
    (hA : WeightedFiberEstimate 2 w δ) (hN : SquareCornerBounds D w u) (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u)
    (int_109 : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u = w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u) (hR : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u ≠ 0)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    exists_fixed_tripotent_of_idempotent w u (b ^ 2 * h ^ 2 * sec_103 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) / u 0) <
      w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
  obtain ⟨hn, level_ne_one, h_loc_12444⟩ := hN
  have h_loc_25078 : SquareCornerBounds D w u := ⟨hn, level_ne_one, h_loc_12444⟩
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hei_103 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 = -(u 2 + u 3) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  have hw0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have hw1 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hu1
  have h_le_4175 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by rw [hb]; exact div_ne_zero hei_103 hu3
  have log_height_linear_family : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hei_103) hu1
  have he : u 1 / u 3 * h = -1 * b := by
    rw [hH, hb]
    field_simp
  have blo_104 := factor_le_of_neg_product D w δ hA (u 1 / u 3) b h (div_ne_zero hu1 hu3) analytic_polynomial_condition_of_special_linear log_height_linear_family he
  have h23 : w (u 2) = w (u 3) := by
    have hlt : w (u 2 + u 3) < w (u 3) := by
      rw [← Valuation.map_neg, ← hsum]
      exact h_loc_12444
    have := Valuation.map_sub_eq_of_lt_left w hlt
    rwa [show u 3 - (u 2 + u 3) = -u 2 by ring, Valuation.map_neg] at this
  have h_loc_16498 : w (1 + h) = 1 := by
    rw [show 1 + h = -(u 0 / u 1) by rw [hH]; field_simp; ring, Valuation.map_neg, map_div₀,
      h0, h1, div_self (by rw [← h1]; exact hw1)]
  have h_loc_7133 : w (1 + b) = 1 := by
    rw [show 1 + b = -(u 2 / u 3) by rw [hb, hsum]; field_simp; ring, Valuation.map_neg,
      map_div₀, h23, div_self h_le_4175]
  have h_mem_432 : w (b ^ 2 * h ^ 2 * sec_103 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2)) =
      w (b * h * sec_103 D δ b h) ^ 2 := by
    rw [show b ^ 2 * h ^ 2 * sec_103 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) =
      (b * h * sec_103 D δ b h) ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) by ring, map_div₀, map_mul,
      map_pow, map_pow, map_pow, h_loc_16498, h_loc_7133, one_pow, one_mul, div_one]
  rw [weight_div_first_eq]
  rcases le_max_iff.1 blo_104 with blo_104 | blo_104
  ·
    have h_loc_8063 : w (b * h * sec_103 D δ (u 1 / u 3) b) = w ((u 0 + u 1) * distinguished_field_element_5 D δ u) := by
      have e : ∀ J : F, (u 0 + u 1) / u 3 * (-(u 0 + u 1) / u 1) * J =
          -((u 0 + u 1) * ((u 0 + u 1) * J / (u 1 * u 3))) := by
        intro J
        field_simp
      unfold distinguished_field_element_5
      rw [hb, hH, e, Valuation.map_neg]
    have hX : w (b * h * sec_103 D δ b h) ^ 2 ≤ w ((u 0 + u 1) * distinguished_field_element_5 D δ u) ^ 2 := by
      refine pow_le_pow_left' ?_ 2
      rw [← h_loc_8063, map_mul, map_mul (w) (b * h)]
      exact mul_le_mul' le_rfl blo_104
    have hjs : w_arith.LevelSeven_1.valuation_threshold_1 D w δ u = w ((∏ i, u i) * distinguished_field_element_5 D δ u ^ 7) * n746359 w u ^ 3 := by
      unfold w_arith.LevelSeven_1.valuation_threshold_1
      rw [if_pos h_loc_25078]
    have exists_square_parameter_configuration : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w (b * h * sec_103 D δ b h) ^ 2) ^ 7 ≤
        w_arith.LevelSeven_1.valuation_threshold_1 D w δ u ^ 2 * w ((u 0 + u 1) / u 0) ^ 14 := by
      calc _ ≤ w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w ((u 0 + u 1) * distinguished_field_element_5 D δ u) ^ 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hX 7)
        _ = _ := by
          rw [hjs, ← h0]
          simp only [← map_pow, ← map_mul]
          congr 1
          field_simp
    have ht : w ((u 0 + u 1) / u 0) < 1 := by
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 hw0), h0, ← h1]
      exact level_ne_one
    have h_le_8174 : w_arith.LevelSeven_1.valuation_threshold_1 D w δ u ^ 14 ≤ w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
      rw [int_109]
      unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
      exact le_max_of_le_right (le_max_right _ _)
    rw [h_mem_432]
    refine lt_of_le_of_lt (pow_le_pow_left' exists_square_parameter_configuration 7) ?_
    by_cases hj : w_arith.LevelSeven_1.valuation_threshold_1 D w δ u = 0
    · rw [hj, zero_pow two_ne_zero, zero_mul, zero_pow (by norm_num)]
      exact zero_lt_iff.2 hR
    · rw [mul_pow, ← pow_mul, ← pow_mul]
      refine lt_of_lt_of_le (mul_lt_of_lt_one_right (pow_pos (zero_lt_iff.2 hj) _)
        (pow_lt_one₀ zero_le ht (by norm_num))) ?_
      exact h_le_8174
  ·
    have hbe : b = -(u 2 / u 3) - 1 := by
      rw [hb, hsum]
      field_simp
      ring
    have h_loc_20842 : D b = -D (u 2 / u 3) := by
      rw [hbe, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    have h_loc_7383 : w h ≤ 1 := by
      rw [hH, map_div₀, Valuation.map_neg, div_le_one₀ (zero_lt_iff.2 hw1)]
      exact level_ne_one.le
    have h_loc_20288 : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self h_le_4175]
    have hom : w (b * h * exists_integral_adjoint_separator D b) ≤ w (exists_integral_adjoint_separator D (u 2 / u 3)) := by
      have e : b * h * exists_integral_adjoint_separator D b = -(h * (u 2 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3)) := by
        unfold exists_integral_adjoint_separator
        rw [h_loc_20842]
        field_simp
      rw [e, Valuation.map_neg, map_mul, map_mul, h_loc_20288, mul_one]
      exact mul_le_of_le_one_left zero_le h_loc_7383
    have hX : w (b ^ 2 * h ^ 2 * sec_103 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2)) ≤
        w (exists_integral_adjoint_separator D (u 2 / u 3) ^ 2) := by
      rw [h_mem_432, map_pow]
      refine pow_le_pow_left' (le_trans ?_ hom) 2
      rw [map_mul, map_mul (w) (b * h)]
      exact mul_le_mul' le_rfl blo_104
    refine lt_of_le_of_lt ?_ (fiber_gap_of_maximal_first D u w δ hn h0 int_109 hR)
    rw [weight_div_first_eq]
    exact pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hX 7)) 7

theorem weight_div_first_expanded (w : Valuation F Γ) (u : Fin 4 → F) (Y : F) :
    exists_fixed_tripotent_of_idempotent w u (Y / u 0) = w ((u 0 * u 1 * u 2 * u 3) ^ 2 * Y ^ 7 / u 0 ^ 8) ^ 7 := by
  unfold exists_fixed_tripotent_of_idempotent
  rw [Fin.prod_univ_four]
  congr 2
  ring

theorem normalized_add_lt (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) (R : Γ)
    (hX : exists_fixed_tripotent_of_idempotent w u (X / u 0) < R) (hY : exists_fixed_tripotent_of_idempotent w u (Y / u 0) < R) : exists_fixed_tripotent_of_idempotent w u ((X + Y) / u 0) < R := by
  have key : ∀ Z, exists_fixed_tripotent_of_idempotent w u (Z / u 0) = (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w Z ^ 7) ^ 7 := by
    intro Z
    unfold exists_fixed_tripotent_of_idempotent
    congr 1
    rw [← map_pow, ← map_mul]
    congr 1
    ring
  rw [key] at hX hY ⊢
  rcases le_total (w X) (w Y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' ((w.map_add X Y).trans (max_le h le_rfl)) 7)) 7) hY
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' ((w.map_add X Y).trans (max_le le_rfl h)) 7)) 7) hX

theorem seventh_weight_lt_of_bound (w : Valuation F Γ) (u : Fin 4 → F) (Y : F) (c R : Γ)
    (hY : w ((u 0 * u 1 * u 2 * u 3) ^ 2 * Y ^ 7 / u 0 ^ 8) ≤ c) (hc : c ^ 7 < R) :
    exists_fixed_tripotent_of_idempotent w u (Y / u 0) < R := by
  rw [weight_div_first_expanded]
  exact lt_of_le_of_lt (pow_le_pow_left' hY 7) hc

theorem weighted_quotient_lt (w : Valuation F Γ) (u : Fin 4 → F) (Y : F) (c R : Γ)
    (hY : w ((u 0 * u 1 * u 2 * u 3) ^ 2 * Y ^ 7 / u 0 ^ 8) < c) (hc : c ^ 7 ≤ R) :
    exists_fixed_tripotent_of_idempotent w u (Y / u 0) < R := by
  rw [weight_div_first_expanded]
  exact lt_of_lt_of_le (pow_lt_pow_left₀ hY zero_le (by norm_num)) hc

theorem valuation_le_of_unit_factor (w : Valuation F Γ) (V W M : F) (c : Γ) (e : V = W * M) (hW : w W ≤ 1)
    (hM : w M ≤ c) : w V ≤ c := by
  rw [e, map_mul]
  exact (mul_le_of_le_one_left' hW).trans hM

theorem valuation_triple_product_lt (w : Valuation F Γ) (V W M K : F) (c : Γ) (e : V = W * M * K)
    (hW : w W ≤ 1) (hM : w M < c) (hK : 0 < w K) : w V < c * w K := by
  rw [e, map_mul, map_mul]
  exact lt_of_le_of_lt (mul_le_mul' (mul_le_of_le_one_left' hW) le_rfl)
    (mul_lt_mul_of_pos_right hM hK)

theorem valuation_seventh_pow_mul_le (w : Valuation F Γ) (q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2) (V g N : F)
    (e : V = q g ^ 7 * N) : w V ≤ w (g ^ 14 * N) := by
  rw [e, map_mul, map_mul, map_pow, map_pow, show 14 = 2 * 7 from rfl, pow_mul]
  exact mul_le_mul' (pow_le_pow_left' (hq g) 7) le_rfl

theorem square_corner_quadratic_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (hF : QuadraticValuationEstimates w δ q) (hN : SquareCornerBounds D w u) (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u)
    (int_109 : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u = w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u) (hR : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u ≠ 0)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    exists_fixed_tripotent_of_idempotent w u ((b * exists_integral_adjoint_separator D (u 0 / u 1) * (exists_integral_adjoint_separator D b - 2 * exists_integral_adjoint_separator D U - exists_integral_adjoint_separator D (u 0 / u 1))
          + b ^ 2 * (h ^ 2 * (gram_form_eq_quadratic_of_sum D δ q b h - sec_103 D δ b h ^ 2) + h * exists_integral_adjoint_separator D b * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D b))
            / (1 + h) ^ 2) / (1 + b) ^ 2 / u 0) < w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have power_growth_estimate_of_le_pow := hu.ne 2
  have polynomial_bound_by_sixth_power := hu.ne 3
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  obtain ⟨h_le_2085, hb1, h_mem_2364⟩ := hN
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff w).2 hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < w x := fun hx => zero_lt_iff.2 (hw hx)
  have h_le_6874 : w (u 3) ≤ w (u 0) :=
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)).trans_eq h0.symm
  have h_loc_2189 : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) + -u 3 := by linear_combination hsum
    have h' : w (-(u 0 + u 1)) < w (-u 3) := by
      rw [Valuation.map_neg, Valuation.map_neg]
      exact h_mem_2364
    rw [e, Valuation.map_add_eq_of_lt_right w h', Valuation.map_neg]
  have h_loc_4870 : w (u 2 / u 3) = 1 := by rw [map_div₀, h_loc_2189, div_self (hw polynomial_bound_by_sixth_power)]
  have h_loc_6800 : w (u 0 / u 1) = 1 := by rw [map_div₀, h0, ← h1, div_self (hw n1)]
  have transform_compatible_subspace : w (u 1 / u 0) = 1 := by rw [map_div₀, h0, ← h1, div_self (hw n1)]
  have h_le_8581 : w (u 3 / u 0) ≤ 1 := by
    rw [map_div₀]
    exact (div_le_one₀ (hpos n0)).2 h_le_6874
  have h_lt_1108 : w ((u 0 + u 1) / u 3) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (hpos polynomial_bound_by_sixth_power)).2 h_mem_2364
  have h_lt_792 : w ((u 0 + u 1) / u 0) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (hpos n0)).2 (hb1.trans_eq (h1.trans h0.symm))
  have exists_diagonalizing_matrix : w b < 1 := hb ▸ h_lt_1108
  have exists_compatible_valuation_family : w h < 1 := by
    rw [hH, neg_div, Valuation.map_neg, map_div₀]
    exact (div_lt_one₀ (hpos n1)).2 hb1
  have h_loc_16573 : w ((1 + b)⁻¹) = 1 := by rw [map_inv₀, Valuation.map_one_add_of_lt w exists_diagonalizing_matrix, inv_one]
  have h_loc_22394 : w ((1 + h)⁻¹) = 1 := by rw [map_inv₀, Valuation.map_one_add_of_lt w exists_compatible_valuation_family, inv_one]
  have twm_100 : w (2 : F) ≤ 1 := by
    have := w.map_add 1 1
    rwa [map_one, max_self, one_add_one_eq_two] at this
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
    rw [hb]
    exact div_ne_zero hs0 polynomial_bound_by_sixth_power
  have h_loc_10578 : U ≠ 0 := by
    rw [hU]
    exact div_ne_zero (neg_ne_zero.2 n1) polynomial_bound_by_sixth_power
  have log_height_linear_family : h ≠ 0 := by
    rw [hH]
    exact div_ne_zero (neg_ne_zero.2 hs0) n1
  have h1b : 1 + b ≠ 0 := fun e => by
    have := h_loc_16573
    rw [e, inv_zero, map_zero] at this
    exact zero_ne_one this
  have h_loc_5968 : 1 + h ≠ 0 := fun e => by
    have := h_loc_22394
    rw [e, inv_zero, map_zero] at this
    exact zero_ne_one this
  have h_loc_20842 : D b = -(u 2 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) := by
    have e : b = -(u 2 / u 3) - 1 := by
      rw [hb]
      field_simp
      linear_combination hsum
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold exists_integral_adjoint_separator
    field_simp
  have h_loc_17854 : D h = -(u 0 / u 1) * exists_integral_adjoint_separator D (u 0 / u 1) := by
    have e : h = -(u 0 / u 1) - 1 := by
      rw [hH]
      field_simp
      ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold exists_integral_adjoint_separator
    field_simp
  have hUo : exists_integral_adjoint_separator D U = exists_integral_adjoint_separator D (u 1 / u 3) := by
    simp only [exists_integral_adjoint_separator, hU, neg_div, map_neg, div_neg, neg_neg]
  have h_loc_24060 : ∀ g k : F, g ≠ 0 → k ≠ 0 → exists_integral_adjoint_separator D (g / k) = exists_integral_adjoint_separator D g - exists_integral_adjoint_separator D k := by
    intro g k hg hk
    simp only [exists_integral_adjoint_separator, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have h_loc_13043 : exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D b = -exists_integral_adjoint_separator D (u 1 / u 3) := by
    have e : h = b / U := by
      rw [hH, hb, hU]
      field_simp
    rw [e, h_loc_24060 b U analytic_polynomial_condition_of_special_linear h_loc_10578, hUo]
    ring
  have complex_function_pairing : gram_form_eq_quadratic_of_sum D δ q b h - sec_103 D δ b h ^ 2 =
      q b / b ^ 2 * exists_integral_adjoint_separator D h ^ 2 + q h / h ^ 2 * exists_integral_adjoint_separator D b ^ 2 + exists_integral_adjoint_separator D b * exists_integral_adjoint_separator D h := by
    unfold gram_form_eq_quadratic_of_sum
    ring
  have h_loc_25128 : exists_integral_adjoint_separator D b = -(u 2 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) / b := by
    rw [show exists_integral_adjoint_separator D b = D b / b from rfl, h_loc_20842]
  have h_le_5712 : exists_integral_adjoint_separator D h = -(u 0 / u 1) * exists_integral_adjoint_separator D (u 0 / u 1) / h := by
    rw [show exists_integral_adjoint_separator D h = D h / h from rfl, h_loc_17854]
  rw [complex_function_pairing, h_loc_13043, hUo, h_loc_25128, h_le_5712]
  have h_le_693 : w (u 2 / u 0) ≤ 1 := by
    rw [map_div₀, h_loc_2189]
    exact (div_le_one₀ (hpos n0)).2 h_le_6874
  have hp : ∀ i j, w_arith.LevelSeven_1.pp D w u i j = w (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7 / u 0 ^ 2) := by
    intro i j
    unfold w_arith.LevelSeven_1.pp
    rw [← h0, map_div₀, map_pow]
  have h_ne_zero_926 : w (u 0 * u 1 * exists_integral_adjoint_separator D (u 0 / u 1) ^ 7 / u 0 ^ 2) ≤ w_arith.LevelSeven_1.o153732 D w u := by
    rw [← hp]
    exact le_max_left _ _
  have h_le_3124 : w (u 2 * u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7 / u 0 ^ 2) ≤ w_arith.LevelSeven_1.o153732 D w u := by
    rw [← hp]
    exact le_max_right _ _
  have h_le_551 : w (u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / u 0 ^ 2) ≤ w_arith.LevelSeven_1.f670928 D w u := by
    rw [← hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w u c.1 c.2)
      (Finset.mem_univ (1, 3))
  have h_loc_24282 := h_ne_zero_926.trans_lt h_le_2085
  have h_loc_17923 := h_le_3124.trans_lt h_le_2085
  have h_lt_475 : 0 < w_arith.LevelSeven_1.f670928 D w u := lt_of_le_of_lt zero_le h_le_2085
  have coordinate_height_bound_one : (w_arith.LevelSeven_1.o153732 D w u * w_arith.LevelSeven_1.o153732 D w u) ^ 7 < w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
    have hle : (w_arith.LevelSeven_1.f670928 D w u * w_arith.LevelSeven_1.o153732 D w u) ^ 7 ≤ w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
      rw [int_109]
      exact le_max_of_le_left (le_max_left _ _)
    rcases eq_or_ne (w_arith.LevelSeven_1.o153732 D w u) 0 with e | e
    · rw [e, mul_zero, zero_pow (by norm_num)]
      exact zero_lt_iff.2 hR
    · exact lt_of_lt_of_le (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right h_le_2085 (zero_lt_iff.2 e))
        zero_le (by norm_num)) hle
  have aev_102 : scaled_from_cols_weight_le w u = w (u 3) / w (u 0) := by
    unfold scaled_from_cols_weight_le
    rw [h1, ← h0, max_self, h_loc_2189, max_self, min_eq_right h_le_6874]
  obtain ⟨paired_coordinate_map_1, h_le_7507⟩ : ∃ paired_coordinate_map_1 : F, paired_coordinate_map_1 = ((u 0 + u 1) / u 0) ^ 7 / (u 3 / u 0) ^ 5 := ⟨_, rfl⟩
  have hz2 : (w_arith.LevelSeven_1.f670928 D w u * w_arith.LevelSeven_1.f670928 D w u * w paired_coordinate_map_1) ^ 7 ≤ w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
    have hle : ((w (u 0 + u 1) / n746359 w u) ^ 7 * w_arith.LevelSeven_1.f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7 ≤
        w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
      rw [int_109]
      exact le_max_of_le_left (le_max_right _ _)
    have e : (w (u 0 + u 1) / n746359 w u) ^ 7 * w_arith.LevelSeven_1.f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5 =
        w_arith.LevelSeven_1.f670928 D w u * w_arith.LevelSeven_1.f670928 D w u * w paired_coordinate_map_1 := by
      rw [aev_102, ← h0, h_le_7507, sq]
      simp only [div_eq_mul_inv, map_mul, map_pow, map_inv₀]
      ac_rfl
    rwa [e] at hle
  have hK1 : w paired_coordinate_map_1 ≤ 1 := by
    rw [h_le_7507, show ((u 0 + u 1) / u 0) ^ 7 / (u 3 / u 0) ^ 5 =
      ((u 0 + u 1) / u 3) ^ 5 * ((u 0 + u 1) / u 0) ^ 2 by field_simp, map_mul, map_pow,
      map_pow]
    exact mul_le_one' (pow_le_one₀ zero_le h_lt_1108.le) (pow_le_one₀ zero_le h_lt_792.le)
  have hK0 : 0 < w paired_coordinate_map_1 := by
    rw [h_le_7507]
    exact hpos (div_ne_zero (pow_ne_zero _ (div_ne_zero hs0 n0))
      (pow_ne_zero _ (div_ne_zero polynomial_bound_by_sixth_power n0)))
  suffices hS : exists_fixed_tripotent_of_idempotent w u ((-(u 2 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) * (1 + b)⁻¹ ^ 2
      + -(2 * b * exists_integral_adjoint_separator D (u 0 / u 1) * exists_integral_adjoint_separator D (u 1 / u 3)) * (1 + b)⁻¹ ^ 2
      + -(b * exists_integral_adjoint_separator D (u 0 / u 1) ^ 2) * (1 + b)⁻¹ ^ 2
      + q b * (u 0 / u 1) ^ 2 * exists_integral_adjoint_separator D (u 0 / u 1) ^ 2 * (1 + h)⁻¹ ^ 2 * (1 + b)⁻¹ ^ 2
      + q h * (u 2 / u 3) ^ 2 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 2 * (1 + h)⁻¹ ^ 2 * (1 + b)⁻¹ ^ 2
      + b * h * (u 2 / u 3) * (u 0 / u 1) * exists_integral_adjoint_separator D (u 2 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) * (1 + h)⁻¹ ^ 2
        * (1 + b)⁻¹ ^ 2
      + b * h * (u 2 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) * exists_integral_adjoint_separator D (u 1 / u 3) * (1 + h)⁻¹ ^ 2
        * (1 + b)⁻¹ ^ 2) / u 0) < w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u by
    convert hS using 3
    field_simp
    ring
  generalize (1 + b)⁻¹ = valuation_det_le_of_span at h_loc_16573 ⊢
  generalize (1 + h)⁻¹ = ch at h_loc_22394 ⊢
  generalize exists_integral_adjoint_separator D (u 0 / u 1) = h_ne_zero_217 at h_ne_zero_926 h_loc_24282 ⊢
  generalize exists_integral_adjoint_separator D (u 2 / u 3) = h_le_3729 at h_le_3124 h_loc_17923 ⊢
  generalize exists_integral_adjoint_separator D (u 1 / u 3) = first_threshold_lower_bound at h_le_551 ⊢
  subst hb hH
  refine normalized_add_lt w u _ _ _ (normalized_add_lt w u _ _ _ (normalized_add_lt w u _ _ _
    (normalized_add_lt w u _ _ _ (normalized_add_lt w u _ _ _
      (normalized_add_lt w u _ _ _ ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · refine seventh_weight_lt_of_bound w u _ _ _ (valuation_le_of_unit_factor w _
      (-((u 2 / u 3) ^ 7 * valuation_det_le_of_span ^ 14 * (u 1 / u 0) * (u 2 / u 0) * (u 3 / u 0)))
      (u 0 * u 1 * h_ne_zero_217 ^ 7 / u 0 ^ 2 * (u 2 * u 3 * h_le_3729 ^ 7 / u 0 ^ 2)) _ ?_ ?_ ?_) coordinate_height_bound_one
    · field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, h_loc_4870, h_loc_16573, transform_compatible_subspace, one_pow, one_mul, mul_one]
      exact mul_le_one' h_le_693 h_le_8581
    · rw [map_mul]
      exact mul_le_mul' h_ne_zero_926 h_le_3124
  · refine weighted_quotient_lt w u _ _ _ (valuation_triple_product_lt w _
      (-(2 ^ 7 * valuation_det_le_of_span ^ 14 * (u 2 / u 3) ^ 2 * (u 3 / u 0)))
      (u 0 * u 1 * h_ne_zero_217 ^ 7 / u 0 ^ 2 * (u 1 * u 3 * first_threshold_lower_bound ^ 7 / u 0 ^ 2)) paired_coordinate_map_1 _ ?_ ?_ ?_ hK0) hz2
    · rw [h_le_7507]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, h_loc_4870, h_loc_16573, one_pow, mul_one]
      exact mul_le_one' (pow_le_one₀ zero_le twm_100) h_le_8581
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl h_le_551) (mul_lt_mul_of_pos_right h_loc_24282 h_lt_475)
  · refine weighted_quotient_lt w u _ _ _ (valuation_triple_product_lt w _
      (-(valuation_det_le_of_span ^ 14 * (u 2 / u 3) ^ 2 * (u 3 / u 0) ^ 2))
      (u 0 * u 1 * h_ne_zero_217 ^ 7 / u 0 ^ 2 * (u 0 * u 1 * h_ne_zero_217 ^ 7 / u 0 ^ 2)) paired_coordinate_map_1 _ ?_ ?_ ?_ hK0) hz2
    · rw [h_le_7507]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, h_loc_4870, h_loc_16573, one_pow, one_mul, mul_one]
      exact pow_le_one₀ zero_le h_le_8581
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl h_loc_24282.le) (mul_lt_mul_of_pos_right h_loc_24282 h_lt_475)
  · refine weighted_quotient_lt w u _ _ _ (lt_of_le_of_lt (valuation_seventh_pow_mul_le w q hF.bound _ ((u 0 + u 1) / u 3)
      ((u 0 / u 1) ^ 14 * h_ne_zero_217 ^ 14 * ch ^ 14 * valuation_det_le_of_span ^ 14 * (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) ?_)
      (valuation_triple_product_lt w _ ((u 0 / u 1) ^ 14 * ch ^ 14 * valuation_det_le_of_span ^ 14 * (u 2 / u 3) ^ 2 * paired_coordinate_map_1)
      (u 0 * u 1 * h_ne_zero_217 ^ 7 / u 0 ^ 2 * (u 0 * u 1 * h_ne_zero_217 ^ 7 / u 0 ^ 2)) paired_coordinate_map_1 _ ?_ ?_ ?_ hK0)) hz2
    · ring
    · rw [h_le_7507]
      field_simp
    · simp only [map_mul, map_pow, h_loc_6800, h_loc_4870, h_loc_16573, h_loc_22394, one_pow, one_mul]
      exact hK1
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl h_loc_24282.le) (mul_lt_mul_of_pos_right h_loc_24282 h_lt_475)
  · refine seventh_weight_lt_of_bound w u _ _ _ (le_trans (valuation_seventh_pow_mul_le w q hF.bound _ (-(u 0 + u 1) / u 1)
      ((u 2 / u 3) ^ 14 * h_le_3729 ^ 14 * ch ^ 14 * valuation_det_le_of_span ^ 14 * (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) ?_)
      (valuation_le_of_unit_factor w _ ((u 2 / u 3) ^ 14 * ch ^ 14 * valuation_det_le_of_span ^ 14 * ((u 0 + u 1) / u 0) ^ 14
        * (u 0 / u 1) ^ 12)
      (u 2 * u 3 * h_le_3729 ^ 7 / u 0 ^ 2 * (u 2 * u 3 * h_le_3729 ^ 7 / u 0 ^ 2)) _ ?_ ?_ ?_)) coordinate_height_bound_one
    · ring
    · field_simp
    · simp only [map_mul, map_pow, h_loc_6800, h_loc_4870, h_loc_16573, h_loc_22394, one_pow, one_mul, mul_one]
      exact pow_le_one₀ zero_le h_lt_792.le
    · rw [map_mul]
      exact mul_le_mul' h_le_3124 h_le_3124
  · refine seventh_weight_lt_of_bound w u _ _ _ (valuation_le_of_unit_factor w _
      (-((u 2 / u 3) ^ 8 * (u 0 / u 1) ^ 13 * ch ^ 14 * valuation_det_le_of_span ^ 14 * ((u 0 + u 1) / u 3) ^ 5
        * ((u 0 + u 1) / u 0) ^ 9))
      (u 0 * u 1 * h_ne_zero_217 ^ 7 / u 0 ^ 2 * (u 2 * u 3 * h_le_3729 ^ 7 / u 0 ^ 2)) _ ?_ ?_ ?_) coordinate_height_bound_one
    · field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, h_loc_6800, h_loc_4870, h_loc_16573, h_loc_22394, one_pow, one_mul]
      exact mul_le_one' (pow_le_one₀ zero_le h_lt_1108.le) (pow_le_one₀ zero_le h_lt_792.le)
    · rw [map_mul]
      exact mul_le_mul' h_ne_zero_926 h_le_3124
  · refine weighted_quotient_lt w u _ _ _ (valuation_triple_product_lt w _
      (-((u 2 / u 3) ^ 8 * (u 0 / u 1) ^ 6 * ch ^ 14 * valuation_det_le_of_span ^ 14 * ((u 0 + u 1) / u 3)
        * ((u 0 + u 1) / u 0) ^ 6))
      (u 2 * u 3 * h_le_3729 ^ 7 / u 0 ^ 2 * (u 1 * u 3 * first_threshold_lower_bound ^ 7 / u 0 ^ 2)) paired_coordinate_map_1 _ ?_ ?_ ?_ hK0) hz2
    · rw [h_le_7507]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, h_loc_6800, h_loc_4870, h_loc_16573, h_loc_22394, one_pow, one_mul]
      exact mul_le_one' h_lt_1108.le (pow_le_one₀ zero_le h_lt_792.le)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl h_le_551) (mul_lt_mul_of_pos_right h_loc_17923 h_lt_475)

theorem scaled_pow_lt_of_two_lt_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (c x R : Γ)
    (hR : R ≠ 0) (hx : (c * x ^ 14) ^ 7 ≤ R) : (c * (w 2 * x ^ 2) ^ 7) ^ 7 < R := by
  have e : (c * (w 2 * x ^ 2) ^ 7) ^ 7 = w 2 ^ 49 * (c * x ^ 14) ^ 7 := by
    rw [mul_pow (w 2), ← pow_mul, mul_left_comm, mul_pow (w 2 ^ 7), ← pow_mul]
  rw [e]
  by_cases hy : (c * x ^ 14) ^ 7 = 0
  · rw [hy, mul_zero]
    exact zero_lt_iff.2 hR
  · exact lt_of_lt_of_le
      (mul_lt_of_lt_one_left (zero_lt_iff.2 hy) (pow_lt_one₀ zero_le h2 (by norm_num))) hx

theorem valuation_add_three_le_1 {F : Type} [Field F] (w : Valuation F Γ) (a x y z : F) (m : Γ)
    (e : a = x + y + z) (hx : w x ≤ m) (hy : w y ≤ m) (hz : w z ≤ m) : w a ≤ m := by
  rw [e]
  exact w.map_add_le (w.map_add_le hx hy) hz

theorem valuation_mul_unit_pow {F : Type} [Field F] (w : Valuation F Γ) (X Y Z : F) (n : ℕ)
    (int_109 : w Z = 1) (e : X = Y * Z ^ n) : w X = w Y := by
  rw [e, map_mul, map_pow, int_109, one_pow, mul_one]

theorem dyadic_square_corner_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hN : SquareCornerBounds D w u) (h0 : w (u 0) = n746359 w u)
    (h1 : w (u 1) = n746359 w u)
    (int_109 : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u = w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u) (hR : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u ≠ 0)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    (w ((∏ i, u i) ^ 2 / u 0 ^ 8) *
      (w 2 * w b ^ 2 * max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
        (max (size D w δ (-1) b) (max (w (sec_103 D δ b (1 + h))) (w (exists_integral_adjoint_separator D b)))) ^ 2) ^ 7) ^ 7 <
      w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
  obtain ⟨hmul, hanti, bounded_field_representation_one, hshift, -⟩ := automorphy_factor_mul_defect D w δ hA
  have hN' := hN
  obtain ⟨hnn, h_arg_3110, h_arg_4463⟩ := hN'
  have hu0 : u 0 ≠ 0 := hu.ne 0
  have hu1 : u 1 ≠ 0 := hu.ne 1
  have hu2 : u 2 ≠ 0 := hu.ne 2
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have hs : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hpos : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx =>
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) - u 3 := by linear_combination hsum
    rw [e, Valuation.map_sub_eq_of_lt_right w (by rwa [Valuation.map_neg])]
  have hle : ∀ i, w (u i / u 0) ≤ 1 := by
    intro i
    rw [map_div₀, div_le_one₀ (hpos _ hu0), h0]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hlo_156 : w (u 1 / u 0) = 1 := by
    rw [map_div₀, h0, h1, div_self (h0 ▸ (Valuation.ne_zero_iff w).2 hu0)]
  have h32 : w (u 2 / u 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 hu3)]
  have hb1 : w b < 1 := by
    rw [hb, map_div₀, div_lt_one₀ (hpos _ hu3)]
    exact h_arg_4463
  have h_le_3732 : w h < 1 := by
    rw [hH, map_div₀, Valuation.map_neg, div_lt_one₀ (hpos _ hu1)]
    exact h_arg_3110
  have hne_101 : b ≠ 0 := by rw [hb]; exact div_ne_zero hs hu3
  have hUne : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 hu1) hu3
  have h_ne_zero_782 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hs) hu1
  have h_loc_11006 : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; try ring
  have h_loc_5968 : 1 + h ≠ 0 := by rw [h_loc_11006]; exact neg_ne_zero.2 (div_ne_zero hu0 hu1)
  have h_subset_15 : b = h * U := by rw [hb, hH, hU]; field_simp; try ring
  set j := sec_103 D δ (u 1 / u 3) b with hj
  set m := max (w j) (w (exists_integral_adjoint_separator D b)) with hm
  have h_ne_zero_1195 : sec_103 D δ b b = 0 := by simp [w_arith.LevelSeven_1.sec_103, w_arith.PolyValuations.symbol]
  have hm1 : w (sec_103 D δ (-1) b) ≤ w (exists_integral_adjoint_separator D b) := by
    rw [hanti, Valuation.map_neg]
    exact (bounded_field_representation_one b).2
  have h_lt_414 : w (sec_103 D δ U b) ≤ m := by
    have e : U = u 1 / u 3 * (-1) := by rw [hU]; ring
    have hx := hmul (u 1 / u 3) (-1) b (div_ne_zero hu1 hu3) (by norm_num) hne_101
    rw [← e] at hx
    exact valuation_add_three_le_1 w _ j (sec_103 D δ (-1) b) _ m (by ring) (le_max_left _ _)
      (hm1.trans (le_max_right _ _)) (hx.trans (le_max_right _ _))
  have h_loc_23651 : w (sec_103 D δ b h) ≤ m := by
    have hx := hmul h U b h_ne_zero_782 hUne hne_101
    rw [← h_subset_15] at hx
    rw [hanti, Valuation.map_neg]
    refine valuation_add_three_le_1 w _ (sec_103 D δ b b) (-sec_103 D δ U b)
      (-(sec_103 D δ b b - sec_103 D δ h b - sec_103 D δ U b))
      m (by ring) (by rw [h_ne_zero_1195, map_zero]; exact zero_le) (by rw [Valuation.map_neg]; exact h_lt_414)
      (by rw [Valuation.map_neg]; exact hx.trans (le_max_right _ _))
  have h_le_4444 : w (sec_103 D δ b (1 + h)) ≤ m := by
    have hx := hshift b h hne_101 h_ne_zero_782 h_loc_5968
    rw [max_eq_left h_le_3732.le, one_mul] at hx
    have e : w (sec_103 D δ b (1 + h)) = w ((1 + h) * sec_103 D δ b (1 + h)) := by
      rw [map_mul, Valuation.map_one_add_of_lt w h_le_3732, one_mul]
    rw [e]
    refine valuation_add_three_le_1 w _ (h * sec_103 D δ b h) ((1 + h) * sec_103 D δ b (1 + h) - h * sec_103 D δ b h) 0 m
      (by ring) ?_ (hx.trans (le_max_right _ _)) (by rw [map_zero]; exact zero_le)
    rw [map_mul]
    exact (mul_le_of_le_one_left' h_le_3732.le).trans h_loc_23651
  have h_le_8760 : w (sec_103 D δ (u 0 / u 1) b) ≤ m := by
    have e : u 0 / u 1 = -1 * (1 + h) := by rw [h_loc_11006]; ring
    have hx := hmul (-1) (1 + h) b (by norm_num) h_loc_5968 hne_101
    rw [← e] at hx
    refine valuation_add_three_le_1 w _ (sec_103 D δ (-1) b) (sec_103 D δ (1 + h) b) _ m (by ring)
      (hm1.trans (le_max_right _ _)) ?_ (hx.trans (le_max_right _ _))
    rw [hanti, Valuation.map_neg]
    exact h_le_4444
  set Y := max (max (w (b * j)) (w (exists_integral_adjoint_separator D (u 2 / u 3))))
    (max (w (b * exists_integral_adjoint_separator D U)) (w (exists_integral_adjoint_separator D (u 0 / u 1)))) with hY
  have h_loc_20585 : b = -(u 2 / u 3) - 1 := by rw [hb]; field_simp; linear_combination hsum
  have h_loc_12235 : w (b * exists_integral_adjoint_separator D b) = w (exists_integral_adjoint_separator D (u 2 / u 3)) := by
    have e1 : b * exists_integral_adjoint_separator D b = -D (u 2 / u 3) := by
      unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator
      rw [mul_div_cancel₀ _ hne_101]
      rw [h_loc_20585, map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, sub_zero]
    have e2 : exists_integral_adjoint_separator D (u 2 / u 3) * (u 2 / u 3) = D (u 2 / u 3) := by
      unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator
      field_simp
    rw [e1, Valuation.map_neg, ← e2, map_mul, h32, mul_one]
  have h_loc_22842 : ∀ x, x ≤ m → w b * x ≤ Y := by
    intro x hx
    refine (mul_le_mul_right hx (w b)).trans ?_
    rw [hm, Monotone.map_max (fun _ _ h => mul_le_mul_right h (w b)), ← map_mul, ← map_mul,
      h_loc_12235]
    exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
  have h_loc_13606 : w b * w (exists_integral_adjoint_separator D U) ≤ Y := by
    rw [← map_mul]
    exact le_max_of_le_right (le_max_left _ _)
  have h_le_1492 : w b * w (exists_integral_adjoint_separator D (u 0 / u 1)) ≤ Y :=
    (mul_le_of_le_one_left' hb1.le).trans (le_max_of_le_right (le_max_right _ _))
  have h_loc_8739 : w b * w (exists_integral_adjoint_separator D (-1 : F)) ≤ Y := by
    have : exists_integral_adjoint_separator D (-1 : F) = 0 := by simp [w_arith.LevelSeven_1.exists_integral_adjoint_separator]
    rw [this, map_zero, mul_zero]
    exact zero_le
  have h_le_8669 : ∀ x y : Γ, w b * max x y = max (w b * x) (w b * y) :=
    fun x y => Monotone.map_max (fun _ _ h => mul_le_mul_right h (w b))
  set M := max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
    (max (size D w δ (-1) b) (max (w (sec_103 D δ b (1 + h))) (w (exists_integral_adjoint_separator D b)))) with h_arg_5284
  have hM : w b * M ≤ Y := by
    rw [h_arg_5284]
    simp only [w_arith.LevelSeven_1.size, h_le_8669, max_le_iff]
    and_intros
    all_goals first
      | exact h_loc_22842 _ ‹_›
      | exact h_loc_13606
      | exact h_le_1492
      | exact h_loc_8739
      | exact h_loc_22842 _ (le_max_right _ _)
      | exact h_loc_22842 _ (hm1.trans (le_max_right _ _))
  set c := w ((∏ i, u i) ^ 2 / u 0 ^ 8) with hc
  have hpp : ∀ i k, w_arith.LevelSeven_1.pp D w u i k = w (u i * u k * exists_integral_adjoint_separator D (u i / u k) ^ 7 / u 0 ^ 2) := by
    intro i k
    rw [w_arith.LevelSeven_1.pp, map_div₀, map_pow, h0]
  have hpn : ∀ i k, w_arith.LevelSeven_1.pp D w u i k ≤ w_arith.LevelSeven_1.f670928 D w u := fun i k =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w u c.1 c.2)
      (Finset.mem_univ (i, k))
  have hA' : (c * w (b * j) ^ 14) ^ 7 ≤ w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
    have hjs : w_arith.LevelSeven_1.valuation_threshold_1 D w δ u =
        w ((∏ i, u i) * w_arith.LevelSeven_1.distinguished_field_element_5 D δ u ^ 7 * u 0 ^ 3) := by
      rw [w_arith.LevelSeven_1.valuation_threshold_1, ite_cond_eq_true _ _ (eq_true hN), ← h0]
      simp only [map_mul, map_pow]
    have e : c * w (b * j) ^ 14 = w_arith.LevelSeven_1.valuation_threshold_1 D w δ u ^ 2 := by
      rw [hjs, hc, ← map_pow, ← map_mul, ← map_pow]
      refine valuation_mul_unit_pow w _ _ (u 1 / u 0) 14 hlo_156 ?_
      rw [w_arith.LevelSeven_1.distinguished_field_element_5, ← hb, ← hj, hb]
      field_simp
      try ring
    rw [e, ← pow_mul, int_109, w_arith.LevelSeven_1.strict_valuation_product_bounds]
    exact le_max_of_le_right (le_max_right _ _)
  have hB' : (c * w (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 14) ^ 7 ≤ w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
    have e : c * w (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 14 = w_arith.LevelSeven_1.pp D w u 2 3 ^ 2 := by
      rw [hpp, hc, ← map_pow, ← map_mul, ← map_pow]
      refine valuation_mul_unit_pow w _ _ (u 1 / u 0) 2 hlo_156 ?_
      rw [Fin.prod_univ_four]
      field_simp
      try ring
    have hp : w_arith.LevelSeven_1.pp D w u 2 3 ^ 2 ≤ w_arith.LevelSeven_1.f670928 D w u * w_arith.LevelSeven_1.o153732 D w u := by
      have h_loc_21736 : w_arith.LevelSeven_1.pp D w u 2 3 ≤ w_arith.LevelSeven_1.o153732 D w u := le_max_right _ _
      rw [sq]
      exact mul_le_mul' (h_loc_21736.trans hnn.le) h_loc_21736
    rw [e, int_109, w_arith.LevelSeven_1.strict_valuation_product_bounds]
    exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left' hp 7))
  have hD' : (c * w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 14) ^ 7 ≤ w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
    have e : c * w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 14 ≤ w_arith.LevelSeven_1.pp D w u 0 1 ^ 2 := by
      rw [hpp, hc, ← map_pow, ← map_mul, ← map_pow]
      have e' : (∏ i, u i) ^ 2 / u 0 ^ 8 * exists_integral_adjoint_separator D (u 0 / u 1) ^ 14 =
          (u 0 * u 1 * exists_integral_adjoint_separator D (u 0 / u 1) ^ 7 / u 0 ^ 2) ^ 2 *
            ((u 2 / u 0) ^ 2 * (u 3 / u 0) ^ 2) := by
        rw [Fin.prod_univ_four]
        field_simp
        try ring
      rw [e', map_mul]
      refine mul_le_of_le_one_right' ?_
      rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_right' (pow_le_one' (hle 3) 2)).trans (pow_le_one' (hle 2) 2)
    have hp : w_arith.LevelSeven_1.pp D w u 0 1 ^ 2 ≤ w_arith.LevelSeven_1.f670928 D w u * w_arith.LevelSeven_1.o153732 D w u := by
      have h_loc_21736 : w_arith.LevelSeven_1.pp D w u 0 1 ≤ w_arith.LevelSeven_1.o153732 D w u := le_max_left _ _
      rw [sq]
      exact mul_le_mul' (h_loc_21736.trans hnn.le) h_loc_21736
    rw [int_109, w_arith.LevelSeven_1.strict_valuation_product_bounds]
    exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left' (e.trans hp) 7))
  have aev_102 : scaled_from_cols_weight_le w u = w (u 3 / u 0) := by
    have hmax : max (w (u 0)) (w (u 1)) = n746359 w u := by rw [h0, h1, max_self]
    have h_loc_2275 : w (u 3) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)
    rw [w_arith.PolyValuations.scaled_from_cols_weight_le, hmax, h23, max_self, min_eq_right h_loc_2275, map_div₀, h0]
  have hC' : (c * w (b * exists_integral_adjoint_separator D U) ^ 14) ^ 7 ≤ w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
    have h_loc_24371 : exists_integral_adjoint_separator D U = exists_integral_adjoint_separator D (u 1 / u 3) := by
      rw [hU, neg_div]
      unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator
      rw [Derivation.map_neg, neg_div_neg_eq]
    have e1 : c * w (b * exists_integral_adjoint_separator D U) ^ 14 ≤ w (((u 0 + u 1) / u 0) ^ 7 *
        (u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 / (u 3 / u 0) ^ 5) := by
      rw [hc, ← map_pow, ← map_mul, h_loc_24371]
      have e' : (∏ i, u i) ^ 2 / u 0 ^ 8 * (b * exists_integral_adjoint_separator D (u 1 / u 3)) ^ 14 =
          ((u 0 + u 1) / u 0) ^ 7 * (u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 /
            (u 3 / u 0) ^ 5 * ((u 2 / u 3) ^ 2 * b ^ 7) := by
        rw [Fin.prod_univ_four, hb]
        field_simp
        try ring
      rw [e', map_mul w _ ((u 2 / u 3) ^ 2 * b ^ 7), map_mul w ((u 2 / u 3) ^ 2),
        map_pow w (u 2 / u 3),
        h32, one_pow, one_mul, map_pow w b]
      exact mul_le_of_le_one_right' (pow_le_one' hb1.le 7)
    have e2 : w (((u 0 + u 1) / u 0) ^ 7 * (u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 /
        (u 3 / u 0) ^ 5) ≤
          (w (u 0 + u 1) / n746359 w u) ^ 7 * w_arith.LevelSeven_1.f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5 := by
      rw [map_div₀, map_mul, map_pow, map_pow, map_pow, ← hpp, aev_102, map_div₀ w (u 0 + u 1),
        h0]
      simp only [div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hpn 1 3) 2) _) _
    rw [int_109, w_arith.LevelSeven_1.strict_valuation_product_bounds]
    exact le_max_of_le_left (le_max_of_le_right (pow_le_pow_left' (e1.trans e2) 7))
  have hlt : ∀ x y : Γ, (c * (w 2 * x ^ 2) ^ 7) ^ 7 < w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u →
      (c * (w 2 * y ^ 2) ^ 7) ^ 7 < w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u →
      (c * (w 2 * max x y ^ 2) ^ 7) ^ 7 < w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
    intro x y hx hy
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right hxy]; exact hy
    · rw [max_eq_left hxy]; exact hx
  calc (c * (w 2 * w b ^ 2 * M ^ 2) ^ 7) ^ 7 = (c * (w 2 * (w b * M) ^ 2) ^ 7) ^ 7 := by
        rw [mul_pow (w b) M, ← mul_assoc]
    _ ≤ (c * (w 2 * Y ^ 2) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left'
          (mul_le_mul_right (pow_le_pow_left' hM 2) _) 7) _) 7
    _ < w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
      rw [hY]
      exact hlt _ _ (hlt _ _ (scaled_pow_lt_of_two_lt_one w h2 c _ _ hR hA') (scaled_pow_lt_of_two_lt_one w h2 c _ _ hR hB'))
        (hlt _ _ (scaled_pow_lt_of_two_lt_one w h2 c _ _ hR hC') (scaled_pow_lt_of_two_lt_one w h2 c _ _ hR hD'))

theorem log_deriv_neg_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem gram_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : gram_form_eq_quadratic_of_sum D δ q g h = gram_form_eq_quadratic_of_sum D δ q h g := by
  unfold gram_form_eq_quadratic_of_sum sec_103 symbol
  ring

theorem valuation_factor_symm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (sec_103 D δ g h) = w (sec_103 D δ h g) := by
  rw [show sec_103 D δ g h = -sec_103 D δ h g by unfold sec_103 symbol; ring, Valuation.map_neg]

theorem dyadic_corner_estimate_1 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hF : QuadraticValuationEstimates w δ q) (hL : EquivariantRadialContraction)
    (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u) (hei_103 : w (u 0 + u 1) < n746359 w u)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    w (transfer_derivation_bounds D δ q (u ∘ swap 0 1) - transfer_derivation_bounds D δ q u - exists_integral_adjoint_separator D (u 2 / u 3) ^ 2
        - (h ^ 2 * (gram_form_eq_quadratic_of_sum D δ q B h - sec_103 D δ B h ^ 2) + h * exists_integral_adjoint_separator D B * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D B)) / (1 + h) ^ 2
        - h ^ 2 * sec_103 D δ B h ^ 2 / (1 + h) ^ 2) ≤
      w 2 * max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (sec_103 D δ B (1 + h))) (w (exists_integral_adjoint_separator D B)))) ^ 2 := by
  have hL' := hL K F D u hu w δ q h2 hA hF
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hoff : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hUne : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 hu1) hu3
  have h_exists_12 : B ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.2 hu2) hu3
  have h_ne_zero_782 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hoff) hu1
  have h_ne_zero_421 : u 0 / u 1 ≠ 0 := div_ne_zero hu0 hu1
  have h_loc_5968 : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
  have h_ne_zero_59 : 1 + h ≠ 0 := by rw [h_loc_5968]; exact neg_ne_zero.2 h_ne_zero_421
  have hA1 : u 0 / u 1 = -1 * (1 + h) := by rw [h_loc_5968]; ring
  have hme_110 : -u 0 / u 3 = U * (u 0 / u 1) := by rw [hU]; field_simp
  have hw1 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hu1
  have h_loc_16498 : w (1 + h) = 1 := by
    rw [h_loc_5968, Valuation.map_neg, Valuation.map_div, h0, ← h1, div_self hw1]
  have h_loc_7383 : w h ≤ 1 := by
    rw [hH, Valuation.map_div, Valuation.map_neg]
    exact div_le_one_of_le₀ (hei_103.trans_eq h1.symm).le zero_le
  have hom : exists_integral_adjoint_separator D (u 2 / u 3) = exists_integral_adjoint_separator D B := by rw [hB, neg_div, log_deriv_neg_6]
  have h_loc_297 : exists_integral_adjoint_separator D (1 + h) = exists_integral_adjoint_separator D (u 0 / u 1) := by rw [h_loc_5968, log_deriv_neg_6]
  have h_loc_3445 : transfer_derivation_bounds D δ q (u ∘ swap 0 1) = gram_form_eq_quadratic_of_sum D δ q (-u 0 / u 3) B := by
    rw [hB]; unfold transfer_derivation_bounds; simp [Equiv.swap_apply_def]
  have h_le_3400 : transfer_derivation_bounds D δ q u = gram_form_eq_quadratic_of_sum D δ q U B := by rw [hU, hB]; rfl
  obtain ⟨e1, -, -, -⟩ := hL' U B (u 0 / u 1) hUne h_exists_12 h_ne_zero_421
  obtain ⟨e2, spe_100, -, -⟩ := hL' (-1) B (1 + h) (neg_ne_zero.2 one_ne_zero) h_exists_12 h_ne_zero_59
  obtain ⟨-, -, -, finite_prime_condition_of_max_valuation_diff⟩ := hL' B h 1 h_exists_12 h_ne_zero_782 one_ne_zero
  have h_loc_12115 := finite_prime_condition_of_max_valuation_diff h_loc_7383 h_loc_16498
  set M := max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
    (max (size D w δ (-1) B) (max (w (sec_103 D δ B (1 + h))) (w (exists_integral_adjoint_separator D B)))) with hM
  have hMU : size D w δ U B ≤ M := le_max_of_le_left (le_max_left _ _)
  have h_mem_252 : size D w δ (u 0 / u 1) B ≤ M := le_max_of_le_left (le_max_right _ _)
  have h_monic_27 : size D w δ (-1) B ≤ M := le_max_of_le_right (le_max_left _ _)
  have h_loc_17493 : w (sec_103 D δ B (1 + h)) ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h_loc_189 : w (exists_integral_adjoint_separator D B) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have h_le_713 : size D w δ (1 + h) B ≤ M := by
    have h_loc_3083 : w (exists_integral_adjoint_separator D (u 0 / u 1)) ≤ M :=
      le_trans (by unfold size; exact le_max_of_le_right (le_max_left _ _)) h_mem_252
    unfold size
    rw [valuation_factor_symm, h_loc_297]
    exact max_le h_loc_17493 (max_le h_loc_3083 h_loc_189)
  have evr_100 : w (gram_form_eq_quadratic_of_sum D δ q (U * (u 0 / u 1)) B - gram_form_eq_quadratic_of_sum D δ q U B - gram_form_eq_quadratic_of_sum D δ q (u 0 / u 1) B) ≤
      w 2 * M ^ 2 :=
    e1.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hMU h_mem_252) 2))
  have blm_100 : w (gram_form_eq_quadratic_of_sum D δ q (-1 * (1 + h)) B - gram_form_eq_quadratic_of_sum D δ q (-1) B - gram_form_eq_quadratic_of_sum D δ q (1 + h) B) ≤
      w 2 * M ^ 2 :=
    e2.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le h_monic_27 h_le_713) 2))
  have def_100 : w (gram_form_eq_quadratic_of_sum D δ q (-1) B - exists_integral_adjoint_separator D B ^ 2) ≤ w 2 * M ^ 2 :=
    spe_100.trans (mul_le_mul' le_rfl (pow_le_pow_left' h_loc_189 2))
  have par_102 : w (((1 + h) ^ 2 * gram_form_eq_quadratic_of_sum D δ q B (1 + h) - h ^ 2 * gram_form_eq_quadratic_of_sum D δ q B h
      - h * exists_integral_adjoint_separator D B * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D B)) / (1 + h) ^ 2) ≤ w 2 * M ^ 2 := by
    rw [Valuation.map_div, map_pow, h_loc_16498, one_pow, div_one]
    refine h_loc_12115.trans ?_
    rw [mul_assoc, sq]
    exact mul_le_mul' le_rfl (mul_le_mul' (max_le h_loc_17493 h_loc_189) h_loc_189)
  have hc : (1 + h) ^ 2 * gram_form_eq_quadratic_of_sum D δ q B (1 + h) / (1 + h) ^ 2 = gram_form_eq_quadratic_of_sum D δ q B (1 + h) := by
    field_simp
  rw [h_loc_3445, hme_110, h_le_3400, hom]
  refine le_trans (le_of_eq (congrArg w ?_))
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w evr_100 blm_100) def_100) par_102)
  rw [← hA1, gram_swap D δ q (1 + h) B]
  linear_combination (-1 : F) * hc

theorem seventh_pow_lt_of_contraction (a b c z : Γ) (hab : a ≤ c * b) (hc : c < 1) (hb : b ^ 7 ≤ z) (hz : z ≠ 0) :
    a ^ 7 < z := by
  by_cases analytic_polynomial_condition_of_special_linear : b = 0
  · have ha : a = 0 := le_antisymm (by simpa [analytic_polynomial_condition_of_special_linear] using hab) zero_le
    rw [ha, zero_pow (by norm_num)]
    exact zero_lt_iff.2 hz
  · have hlt : a < b := lt_of_le_of_lt hab (mul_lt_of_lt_one_left (zero_lt_iff.2 analytic_polynomial_condition_of_special_linear) hc)
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hb

theorem valuation_div_le_one_1 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (hy : y ≠ 0)
    (h : w x ≤ w y) : w (x / y) ≤ 1 := by
  rw [map_div₀]
  by_contra hc
  have hc' := not_le.1 hc
  have hy' : 0 < w y := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)
  have := mul_lt_mul_of_pos_right hc' hy'
  rw [one_mul, div_mul_cancel₀ _ hy'.ne'] at this
  exact absurd h (not_le.2 this)

theorem valuation_bound_of_ratio_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hbc : b + c ≠ 0) (hB1 : w (-b / c - 1) = max (w (-b / c)) 1) :
    w (sec_103 D δ (-b / c) ((-b / c - 1) * (-a / c)⁻¹)) ≤
      max (w (sec_103 D δ (a / c) (b / c))) (max (w (exists_integral_adjoint_separator D (a / c))) (w (exists_integral_adjoint_separator D (b / c)))) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := automorphy_factor_mul_defect D w δ hA
  have hB0 : -b / c ≠ 0 := div_ne_zero (neg_ne_zero.2 hb) hc
  have h_loc_10578 : -a / c ≠ 0 := div_ne_zero (neg_ne_zero.2 ha) hc
  have h_loc_391 : -b / c - 1 ≠ 0 := by
    rw [div_sub_one hc]
    exact div_ne_zero (fun e => hbc (by linear_combination -e)) hc
  have h_loc_20682 : -b / c ≠ 1 := fun e => h_loc_391 (by rw [e, sub_self])
  have hac : a / c ≠ 0 := div_ne_zero ha hc
  have hbc' : b / c ≠ 0 := div_ne_zero hb hc
  have hom : exists_integral_adjoint_separator D (-b / c) = exists_integral_adjoint_separator D (b / c) := by
    rw [neg_div]
    unfold exists_integral_adjoint_separator
    rw [map_neg, neg_div_neg_eq]
  have adm_100 : w (exists_integral_adjoint_separator D (-b / c)) ≤
      max (w (sec_103 D δ (a / c) (b / c))) (max (w (exists_integral_adjoint_separator D (a / c))) (w (exists_integral_adjoint_separator D (b / c)))) := by
    rw [hom]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have h_le_1159 : w (exists_integral_adjoint_separator D (a / c)) ≤
      max (w (sec_103 D δ (a / c) (b / c))) (max (w (exists_integral_adjoint_separator D (a / c))) (w (exists_integral_adjoint_separator D (b / c)))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h_loc_9014 : w (sec_103 D δ (a / c) (b / c)) ≤
      max (w (sec_103 D δ (a / c) (b / c))) (max (w (exists_integral_adjoint_separator D (a / c))) (w (exists_integral_adjoint_separator D (b / c)))) :=
    le_max_left _ _
  have harnack_imaginary_part : w (sec_103 D δ (-b / c - 1) (-b / c)) ≤
      max (w (sec_103 D δ (a / c) (b / c))) (max (w (exists_integral_adjoint_separator D (a / c))) (w (exists_integral_adjoint_separator D (b / c)))) := by
    have h_le_825 := h5 (-b / c) hB0 h_loc_20682
    rw [hB1] at h_le_825
    have hpos : (0 : Γ) < max (w (-b / c)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [h2, Valuation.map_neg]
    exact (le_of_mul_le_mul_left h_le_825 hpos).trans adm_100
  have polynomial_differentiation : w (sec_103 D δ 1 (-b / c)) ≤
      max (w (sec_103 D δ (a / c) (b / c))) (max (w (exists_integral_adjoint_separator D (a / c))) (w (exists_integral_adjoint_separator D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).1.trans adm_100
  have analytic_germ_condition_holds : w (sec_103 D δ (-1) (-b / c)) ≤
      max (w (sec_103 D δ (a / c) (b / c))) (max (w (exists_integral_adjoint_separator D (a / c))) (w (exists_integral_adjoint_separator D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).2.trans adm_100
  have ha4 : w (sec_103 D δ (-1) (a / c)) ≤
      max (w (sec_103 D δ (a / c) (b / c))) (max (w (exists_integral_adjoint_separator D (a / c))) (w (exists_integral_adjoint_separator D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).2.trans h_le_1159
  have h_le_7462 : w (sec_103 D δ (b / c) (a / c)) ≤
      max (w (sec_103 D δ (a / c) (b / c))) (max (w (exists_integral_adjoint_separator D (a / c))) (w (exists_integral_adjoint_separator D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact h_loc_9014
  have e1 := (h1 (-b / c - 1) (-a / c)⁻¹ (-b / c) h_loc_391 (inv_ne_zero h_loc_10578) hB0).trans adm_100
  have e2 := (h1 (-a / c)⁻¹ (-a / c) (-b / c) (inv_ne_zero h_loc_10578) h_loc_10578 hB0).trans adm_100
  have spe_100 := (h1 (-1) (a / c) (-b / c) (by norm_num) hac hB0).trans adm_100
  have finite_prime_condition_of_max_valuation_diff := (h1 (-1) (b / c) (a / c) (by norm_num) hbc' hac).trans h_le_1159
  rw [inv_mul_cancel₀ h_loc_10578] at e2
  rw [show -1 * (a / c) = -a / c by ring] at spe_100
  rw [show -1 * (b / c) = -b / c by ring] at finite_prime_condition_of_max_valuation_diff
  have key : sec_103 D δ (-b / c) ((-b / c - 1) * (-a / c)⁻¹) =
      -((sec_103 D δ ((-b / c - 1) * (-a / c)⁻¹) (-b / c) - sec_103 D δ (-b / c - 1) (-b / c)
          - sec_103 D δ (-a / c)⁻¹ (-b / c)) + sec_103 D δ (-b / c - 1) (-b / c)
        + (sec_103 D δ 1 (-b / c) - (sec_103 D δ 1 (-b / c) - sec_103 D δ (-a / c)⁻¹ (-b / c)
            - sec_103 D δ (-a / c) (-b / c))
          - ((sec_103 D δ (-a / c) (-b / c) - sec_103 D δ (-1) (-b / c) - sec_103 D δ (a / c) (-b / c))
            + sec_103 D δ (-1) (-b / c)
            - ((sec_103 D δ (-b / c) (a / c) - sec_103 D δ (-1) (a / c) - sec_103 D δ (b / c) (a / c))
              + sec_103 D δ (-1) (a / c) + sec_103 D δ (b / c) (a / c))))) := by
    rw [h2 (-b / c) ((-b / c - 1) * (-a / c)⁻¹), h2 (a / c) (-b / c)]
    ring
  rw [key, Valuation.map_neg]
  exact w.map_add_le (w.map_add_le e1 harnack_imaginary_part) (w.map_sub_le (w.map_sub_le polynomial_differentiation e2)
    (w.map_sub_le (w.map_add_le spe_100 analytic_germ_condition_holds) (w.map_add_le (w.map_add_le finite_prime_condition_of_max_valuation_diff ha4) h_le_7462)))


theorem fiber_bound_of_strict_gap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ) (δ : F → F)
    (hA : WeightedFiberEstimate 2 w δ) (hn : w_arith.LevelSeven_1.o153732 D w u < w_arith.LevelSeven_1.f670928 D w u) (hN : ¬ SquareCornerBounds D w u)
    (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u) (h2' : w (u 2) < n746359 w u)
    (h_loc_24669 : w (u 3) < n746359 w u) (aev_102 : w (u 0 + u 1) = scaled_from_cols_weight_le w u * n746359 w u)
    (int_109 : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u = w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u) (hR : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u ≠ 0)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    exists_fixed_tripotent_of_idempotent w u (h ^ 2 * sec_103 D δ B h ^ 2 / (1 + h) ^ 2 / u 0) < w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hei_103 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_loc_25007 : n746359 w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 hu0
  have hm : max (w (u 2)) (w (u 3)) < n746359 w u := max_lt h2' h_loc_24669
  have hsN : scaled_from_cols_weight_le w u * n746359 w u = max (w (u 2)) (w (u 3)) := by
    unfold w_arith.PolyValuations.scaled_from_cols_weight_le
    rw [h0, h1, max_self, min_eq_right hm.le, div_mul_cancel₀ _ h_loc_25007]
  have h_loc_7383 : w h = scaled_from_cols_weight_le w u := by
    rw [hH, map_div₀, Valuation.map_neg, aev_102, h1, mul_div_cancel_right₀ _ h_loc_25007]
  have log_height_linear_family : h ≠ 0 := by
    rw [hH]
    exact div_ne_zero (neg_ne_zero.2 hei_103) hu1
  have hs1 : w h < 1 := by
    rw [h_loc_7383]
    by_contra hc
    have := mul_le_mul' (not_lt.1 hc) (le_refl (n746359 w u))
    rw [one_mul, hsN] at this
    exact absurd hm (not_lt.2 this)
  have h_loc_5968 : w (1 + h) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rw [map_one]; exact hs1), map_one]
  have weight_le : B - 1 = (u 0 + u 1) / u 3 := by
    rw [hB, div_sub_one hu3]
    congr 1
    linear_combination -hsum
  have hB1 : w (B - 1) = max (w B) 1 := by
    have h_le_4175 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
    apply mul_right_cancel₀ h_le_4175
    rw [weight_le, map_div₀, div_mul_cancel₀ _ h_le_4175, aev_102, hsN, ← max_mul_mul_right, one_mul, hB,
      map_div₀, Valuation.map_neg, div_mul_cancel₀ _ h_le_4175]
  have h_loc_16671 : h = (B - 1) * U⁻¹ := by
    rw [weight_le, hH, hU, inv_div]
    field_simp
  have h_loc_15441 : w (sec_103 D δ B h) ≤ max (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) := by
    have := valuation_bound_of_ratio_max D w δ hA (u 1) (u 2) (u 3) hu1 hu2 hu3 (hu.off 2 3 (by decide))
      (by rw [← hB]; exact hB1)
    rw [h_loc_16671, hB, hU]
    exact this
  rw [int_109]
  have h_loc_8439 : w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u ≠ 0 := int_109 ▸ hR
  have hjs : w_arith.LevelSeven_1.valuation_threshold_1 D w δ u = w_arith.LevelSeven_1.jacobian_matrix_identity D w δ u := by
    unfold w_arith.LevelSeven_1.valuation_threshold_1
    simp only [hN, h0, ↓reduceIte]
  have hzJ : (w_arith.LevelSeven_1.jacobian_matrix_identity D w δ u ^ 2) ^ 7 ≤ w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u := by
    rw [← pow_mul, ← hjs]
    unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have coordinate_height_bound_one : (w_arith.LevelSeven_1.f670928 D w u * w_arith.LevelSeven_1.o153732 D w u) ^ 7 ≤ w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u := by
    unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hs0 : scaled_from_cols_weight_le w u ≠ 0 := by
    rw [← h_loc_7383]
    exact (Valuation.ne_zero_iff w).2 log_height_linear_family
  have hz2 : (w h ^ 2 * w_arith.LevelSeven_1.f670928 D w u ^ 2) ^ 7 ≤ w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u := by
    have e : (w (u 0 + u 1) / n746359 w u) ^ 7 * w_arith.LevelSeven_1.f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5 =
        w h ^ 2 * w_arith.LevelSeven_1.f670928 D w u ^ 2 := by
      rw [aev_102, mul_div_cancel_right₀ _ h_loc_25007, h_loc_7383,
        show scaled_from_cols_weight_le w u ^ 7 = scaled_from_cols_weight_le w u ^ 2 * scaled_from_cols_weight_le w u ^ 5 by rw [← pow_add],
        mul_right_comm (scaled_from_cols_weight_le w u ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero 5 hs0)]
    unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
    rw [e]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h_loc_6260 : exists_fixed_tripotent_of_idempotent w u (h ^ 2 * sec_103 D δ B h ^ 2 / (1 + h) ^ 2 / u 0) =
      (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) * (w h ^ 2 * w (sec_103 D δ B h) ^ 2) ^ 7) ^ 7 := by
    unfold exists_fixed_tripotent_of_idempotent
    rw [Fin.prod_univ_four]
    congr 1
    rw [show (u 0 * u 1 * u 2 * u 3) ^ 2 * (h ^ 2 * sec_103 D δ B h ^ 2 / (1 + h) ^ 2 / u 0) ^ 7 / u 0 =
      (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * sec_103 D δ B h ^ 2 / (1 + h) ^ 2) ^ 7 by ring,
      map_mul]
    congr 1
    simp only [map_pow, map_div₀, map_mul, h_loc_5968, one_pow, div_one]
  rw [h_loc_6260]
  have hle : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) * (w h ^ 2 * w (sec_103 D δ B h) ^ 2) ^ 7) ^ 7 ≤
      (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
        (w h ^ 2 * max (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)))
        (max (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) ^ 2) ^ 7) ^ 7 :=
    pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' h_loc_15441 2)) 7)) 7
  refine lt_of_le_of_lt hle ?_
  have key : ∀ z : F, w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) * (w h ^ 2 * w z ^ 2) ^ 7 =
      w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * z ^ 2) ^ 7) := by
    intro z
    simp only [map_mul, map_pow]
  have blo_104 : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
      (w h ^ 2 * w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) ^ 2) ^ 7) ^ 7 < w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u := by
    rw [key]
    refine seventh_pow_lt_of_contraction _ (w_arith.LevelSeven_1.jacobian_matrix_identity D w δ u ^ 2) (w h ^ 14) _ (le_of_eq ?_)
      (pow_lt_one₀ zero_le hs1 (by norm_num)) hzJ h_loc_8439
    have hk : w_arith.LevelSeven_1.jacobian_matrix_identity D w δ u =
        w (u 0 * u 1 * u 2 * u 3 * sec_103 D δ (u 1 / u 3) (u 2 / u 3) ^ 7 / u 0 ^ 4) := by
      unfold w_arith.LevelSeven_1.jacobian_matrix_identity
      rw [Fin.prod_univ_four, map_div₀ w _ (u 0 ^ 4), map_pow w (u 0), h0]
    rw [hk, show (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 *
        (h ^ 2 * sec_103 D δ (u 1 / u 3) (u 2 / u 3) ^ 2) ^ 7 =
        h ^ 14 * (u 0 * u 1 * u 2 * u 3 * sec_103 D δ (u 1 / u 3) (u 2 / u 3) ^ 7 / u 0 ^ 4) ^ 2 by
      ring]
    simp only [map_mul, map_pow]
  have h13 : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
      (w h ^ 2 * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2) ^ 7) ^ 7 < w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u := by
    rw [key]
    have hp : w_arith.LevelSeven_1.pp D w u 1 3 = w (u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / u 0 ^ 2) := by
      unfold w_arith.LevelSeven_1.pp
      rw [map_div₀ w _ (u 0 ^ 2), map_pow w (u 0), h0]
    have hpe : w_arith.LevelSeven_1.pp D w u 1 3 ≤ w_arith.LevelSeven_1.f670928 D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w u c.1 c.2)
        (Finset.mem_univ (1, 3))
    have h_le_6587 : w (u 2 / u 0) ≤ 1 := valuation_div_le_one_1 w _ _ hu0 (by rw [h0]; exact h2'.le)
    refine seventh_pow_lt_of_contraction _ (w h ^ 2 * w_arith.LevelSeven_1.f670928 D w u ^ 2) (w h ^ 12) _ ?_
      (pow_lt_one₀ zero_le hs1 (by norm_num)) hz2 h_loc_8439
    rw [show (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 2) ^ 7 =
        (u 2 / u 0) ^ 2 * h ^ 12 * (h ^ 2 * (u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2) by
      field_simp]
    simp only [map_mul, map_pow]
    rw [← hp]
    calc w (u 2 / u 0) ^ 2 * w h ^ 12 * (w h ^ 2 * w_arith.LevelSeven_1.pp D w u 1 3 ^ 2)
        ≤ 1 * w h ^ 12 * (w h ^ 2 * w_arith.LevelSeven_1.f670928 D w u ^ 2) :=
          mul_le_mul' (mul_le_mul' (pow_le_one₀ zero_le h_le_6587) le_rfl)
            (mul_le_mul' le_rfl (pow_le_pow_left' hpe 2))
      _ = w h ^ 12 * (w h ^ 2 * w_arith.LevelSeven_1.f670928 D w u ^ 2) := by rw [one_mul]
  have h23 : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
      (w h ^ 2 * w (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 2) ^ 7) ^ 7 < w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u := by
    rw [key]
    have hp : w_arith.LevelSeven_1.pp D w u 2 3 = w (u 2 * u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7 / u 0 ^ 2) := by
      unfold w_arith.LevelSeven_1.pp
      rw [map_div₀ w _ (u 0 ^ 2), map_pow w (u 0), h0]
    have hpn : w_arith.LevelSeven_1.pp D w u 2 3 ≤ w_arith.LevelSeven_1.o153732 D w u := le_max_right _ _
    have hlo_156 : w (u 1 / u 0) = 1 := by rw [map_div₀, h0, h1, div_self h_loc_25007]
    refine seventh_pow_lt_of_contraction _ (w_arith.LevelSeven_1.f670928 D w u * w_arith.LevelSeven_1.o153732 D w u) (w h ^ 14) _ ?_
      (pow_lt_one₀ zero_le hs1 (by norm_num)) coordinate_height_bound_one h_loc_8439
    rw [show (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 2) ^ 7 =
        (u 1 / u 0) ^ 2 * h ^ 14 * (u 2 * u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 by
      field_simp]
    simp only [map_mul, map_pow]
    rw [← hp, hlo_156, one_pow, one_mul]
    exact mul_le_mul' le_rfl (by rw [sq]; exact mul_le_mul' (hpn.trans hn.le) hpn)
  rcases max_choice (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) with e | e
  · rw [e]
    exact blo_104
  · rcases max_choice (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) with e' | e'
    · rw [e, e']
      exact h13
    · rw [e, e']
      exact h23

theorem log_deriv_neg_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) : exists_integral_adjoint_separator D (-x / y) = exists_integral_adjoint_separator D (x / y) := by
  unfold exists_integral_adjoint_separator
  rw [neg_div, map_neg, neg_div_neg_eq]

theorem div_le_one_of_le_1 (x y : Γ) (h : x ≤ y) : x / y ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (div_le_one₀ (zero_lt_iff.2 hy)).2 h

theorem valuation_scaled_product_le_sq {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (m : Γ) (hc : w c ≤ 1)
    (hx : w x ≤ m) (hy : w y ≤ m) : w (c * (x * y)) ≤ m ^ 2 := by
  rw [map_mul, map_mul]
  calc w c * (w x * w y) ≤ 1 * (m * m) := mul_le_mul' hc (mul_le_mul' hx hy)
    _ = m ^ 2 := by rw [one_mul, sq]

theorem quadratic_bound_of_strict_gap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (hF : QuadraticValuationEstimates w δ q) (hn : w_arith.LevelSeven_1.o153732 D w u < w_arith.LevelSeven_1.f670928 D w u) (hN : ¬ SquareCornerBounds D w u)
    (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u) (h2' : w (u 2) < n746359 w u)
    (h_loc_24669 : w (u 3) < n746359 w u) (aev_102 : w (u 0 + u 1) = scaled_from_cols_weight_le w u * n746359 w u)
    (int_109 : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u = w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u) (hR : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u ≠ 0)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    exists_fixed_tripotent_of_idempotent w u ((h ^ 2 * (gram_form_eq_quadratic_of_sum D δ q B h - sec_103 D δ B h ^ 2) + h * exists_integral_adjoint_separator D B * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D B))
      / (1 + h) ^ 2 / u 0) < w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
  have eva_108 := hu.ne
  have hu0 := eva_108 0
  have hu1 := eva_108 1
  have hu2 := eva_108 2
  have hu3 := eva_108 3
  have hnA : n746359 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 (eva_108 0)
  have h_lt_257 : 0 < n746359 w u := zero_lt_iff.2 hnA
  have log_height_linear_family : h ≠ 0 := by
    rw [hH]; exact div_ne_zero (neg_ne_zero.2 (hu.off 0 1 (by decide))) (eva_108 1)
  have hB0 : B ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.2 (eva_108 2)) (eva_108 3)
  have hw01 : w (u 0 * u 1) = n746359 w u ^ 2 := by rw [map_mul, h0, h1, sq]
  have hs : w h ≤ 1 := by
    rw [hH, map_div₀, Valuation.map_neg]
    exact div_le_one_of_le_1 _ _ ((w.map_add _ _).trans (max_le (h0.trans h1.symm).le le_rfl))
  have h_loc_5968 : w (1 + h) = 1 := by
    have e : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
    rw [e, Valuation.map_neg, map_div₀, h0, h1, div_self hnA]
  have h_loc_17854 : w (h * exists_integral_adjoint_separator D h) = w (exists_integral_adjoint_separator D (u 0 / u 1)) := by
    have complex_linear_part_basis : h * exists_integral_adjoint_separator D h = D h := by unfold exists_integral_adjoint_separator; field_simp
    have hq : u 0 / u 1 ≠ 0 := div_ne_zero (eva_108 0) (eva_108 1)
    have aeval_tower_eq_eval_map : exists_integral_adjoint_separator D (u 0 / u 1) * (u 0 / u 1) = D (u 0 / u 1) := by unfold exists_integral_adjoint_separator; field_simp
    have antilinear_part_eq : D h = -(exists_integral_adjoint_separator D (u 0 / u 1) * (u 0 / u 1)) := by
      have e1 : h = -(u 0 / u 1) - 1 := by rw [hH]; field_simp; ring
      rw [aeval_tower_eq_eval_map, e1, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    rw [complex_linear_part_basis, antilinear_part_eq, Valuation.map_neg, map_mul, map_div₀ w (u 0), h0, h1, div_self hnA, mul_one]
  have h_le_1937 : w (exists_integral_adjoint_separator D B) = w (exists_integral_adjoint_separator D (u 2 / u 3)) := by rw [hB, log_deriv_neg_div]
  have h_loc_18040 : w (q B / B ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow]; exact div_le_one_of_le_1 _ _ (hF.bound B)
  have h_le_3097 : w (q h / h ^ 2 * h ^ 2) ≤ 1 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 log_height_linear_family)]
    exact (hF.bound h).trans (pow_le_one' hs 2)
  have lie_adjoint_matrix : h ^ 2 * (gram_form_eq_quadratic_of_sum D δ q B h - sec_103 D δ B h ^ 2) + h * exists_integral_adjoint_separator D B * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D B) =
      q B / B ^ 2 * ((h * exists_integral_adjoint_separator D h) * (h * exists_integral_adjoint_separator D h)) + (q h / h ^ 2 * h ^ 2) * (exists_integral_adjoint_separator D B * exists_integral_adjoint_separator D B)
      + h * ((h * exists_integral_adjoint_separator D h) * exists_integral_adjoint_separator D B) + 1 * ((h * exists_integral_adjoint_separator D h) * exists_integral_adjoint_separator D B)
      - h * (exists_integral_adjoint_separator D B * exists_integral_adjoint_separator D B) := by
    unfold gram_form_eq_quadratic_of_sum; ring
  have h_mem_432 : w ((h ^ 2 * (gram_form_eq_quadratic_of_sum D δ q B h - sec_103 D δ B h ^ 2) + h * exists_integral_adjoint_separator D B * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D B))
      / (1 + h) ^ 2) ≤ max (w (exists_integral_adjoint_separator D (u 0 / u 1))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) ^ 2 := by
    rw [map_div₀, map_pow, h_loc_5968, one_pow, div_one, lie_adjoint_matrix]
    have hx : w (h * exists_integral_adjoint_separator D h) ≤ max (w (exists_integral_adjoint_separator D (u 0 / u 1))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) := by
      rw [h_loc_17854]; exact le_max_left _ _
    have hy : w (exists_integral_adjoint_separator D B) ≤ max (w (exists_integral_adjoint_separator D (u 0 / u 1))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) := by
      rw [h_le_1937]; exact le_max_right _ _
    refine w.map_sub_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_) ?_
    · exact valuation_scaled_product_le_sq w _ _ _ _ h_loc_18040 hx hx
    · exact valuation_scaled_product_le_sq w _ _ _ _ h_le_3097 hy hy
    · exact valuation_scaled_product_le_sq w _ _ _ _ hs hx hy
    · exact valuation_scaled_product_le_sq w _ _ _ _ (by rw [map_one]) hx hy
    · exact valuation_scaled_product_le_sq w _ _ _ _ hs hy hy
  generalize (h ^ 2 * (gram_form_eq_quadratic_of_sum D δ q B h - sec_103 D δ B h ^ 2) + h * exists_integral_adjoint_separator D B * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D B))
      / (1 + h) ^ 2 = X at h_mem_432 ⊢
  have split_variable_equiv : (∏ i, u i) ^ 2 * (X / u 0) ^ 7 / u 0 =
      (u 2 * u 3 / (u 0 * u 1)) ^ 2 * (u 1 / u 0) ^ 4 * X ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  have hρ : w (u 1 / u 0) = 1 := by rw [map_div₀, h0, h1, div_self hnA]
  have hc : w (u 2 * u 3 / (u 0 * u 1)) ≤ 1 := by
    rw [map_div₀]
    refine div_le_one_of_le_1 _ _ ?_
    rw [map_mul, map_mul, h0, h1]
    exact mul_le_mul' h2'.le h_loc_24669.le
  have h_loc_387 : w_arith.LevelSeven_1.pp D w u 0 1 = w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7 := by
    unfold w_arith.LevelSeven_1.pp
    rw [← hw01, ← map_div₀, ← map_pow]
    congr 1
    field_simp
  have h_loc_21005 : w_arith.LevelSeven_1.pp D w u 2 3 =
      w (u 2 * u 3 / (u 0 * u 1)) * w (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7 := by
    unfold w_arith.LevelSeven_1.pp
    rw [← hw01, ← map_div₀, ← map_pow, ← map_mul]
    congr 1
    ring
  have hY : w ((∏ i, u i) ^ 2 * (X / u 0) ^ 7 / u 0) ≤ w_arith.LevelSeven_1.o153732 D w u ^ 2 := by
    rw [split_variable_equiv, map_mul, map_mul, map_pow, map_pow, map_pow, hρ, one_pow, mul_one]
    have h_le_7131 : w_arith.LevelSeven_1.pp D w u 0 1 ≤ w_arith.LevelSeven_1.o153732 D w u := le_max_left _ _
    have h_le_8518 : w_arith.LevelSeven_1.pp D w u 2 3 ≤ w_arith.LevelSeven_1.o153732 D w u := le_max_right _ _
    refine (mul_le_mul' le_rfl (pow_le_pow_left' h_mem_432 7)).trans ?_
    rcases le_total (w (exists_integral_adjoint_separator D (u 2 / u 3))) (w (exists_integral_adjoint_separator D (u 0 / u 1))) with hab | hab
    · rw [max_eq_left hab]
      calc w (u 2 * u 3 / (u 0 * u 1)) ^ 2 * (w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 2) ^ 7
          ≤ 1 * (w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7) ^ 2 := by
            refine mul_le_mul' (pow_le_one' hc 2) (le_of_eq ?_)
            rw [← pow_mul, ← pow_mul]
        _ ≤ w_arith.LevelSeven_1.o153732 D w u ^ 2 := by
            rw [one_mul, ← h_loc_387]; exact pow_le_pow_left' h_le_7131 2
    · rw [max_eq_right hab]
      calc w (u 2 * u 3 / (u 0 * u 1)) ^ 2 * (w (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 2) ^ 7
          = w_arith.LevelSeven_1.pp D w u 2 3 ^ 2 := by
            rw [h_loc_21005, mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ w_arith.LevelSeven_1.o153732 D w u ^ 2 := pow_le_pow_left' h_le_8518 2
  have hz : (w_arith.LevelSeven_1.f670928 D w u * w_arith.LevelSeven_1.o153732 D w u) ^ 7 ≤ w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
    rw [int_109]; unfold w_arith.LevelSeven_1.strict_valuation_product_bounds; exact le_trans (le_max_left _ _) (le_max_left _ _)
  unfold exists_fixed_tripotent_of_idempotent
  refine lt_of_le_of_lt (pow_le_pow_left' hY 7) ?_
  rcases eq_or_ne (w_arith.LevelSeven_1.o153732 D w u) 0 with form_nonneg_of_mem | form_nonneg_of_mem
  · rw [form_nonneg_of_mem]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact zero_lt_iff.2 hR
  · have hlt : w_arith.LevelSeven_1.o153732 D w u ^ 2 < w_arith.LevelSeven_1.f670928 D w u * w_arith.LevelSeven_1.o153732 D w u := by
      rw [sq]; exact mul_lt_mul_of_pos_right hn (zero_lt_iff.2 form_nonneg_of_mem)
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hz

theorem valuation_factor_neg_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (sec_103 D δ (-x) y) ≤ max (w (sec_103 D δ x y)) (w (exists_integral_adjoint_separator D y)) := by
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, -, -⟩ := automorphy_factor_mul_defect D w δ hA
  have e1 := c1 (-1) x y (by norm_num) hx hy
  have e2 : w (sec_103 D δ (-1) y) ≤ w (exists_integral_adjoint_separator D y) := by
    rw [c2 (-1) y, Valuation.map_neg]
    exact (curve_point_vanishing_of_fiber_hypotheses y).2
  rw [neg_one_mul] at e1
  have e : sec_103 D δ (-x) y =
      (sec_103 D δ (-x) y - sec_103 D δ (-1) y - sec_103 D δ x y) + sec_103 D δ (-1) y + sec_103 D δ x y := by ring
  rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact e1.trans (le_max_right _ _)
  · exact e2.trans (le_max_right _ _)
  · exact le_max_left _ _

theorem log_deriv_neg_eq_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem fiber_bound_of_two_maxima {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ) (δ : F → F)
    (hA : WeightedFiberEstimate 2 w δ) (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u)
    (h2' : w (u 2) < n746359 w u) (h_loc_24669 : w (u 3) < n746359 w u) (aev_102 : w (u 0 + u 1) = scaled_from_cols_weight_le w u * n746359 w u)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (sec_103 D δ B (1 + h))) (w (exists_integral_adjoint_separator D B)))) ≤
      max (max (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3))) (w (exists_integral_adjoint_separator D (u 1 / u 3))))
        (max (w (exists_integral_adjoint_separator D (u 2 / u 3))) (w (exists_integral_adjoint_separator D (u 0 / u 1)))) := by
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩ := automorphy_factor_mul_defect D w δ hA
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have power_growth_estimate_of_le_pow := hu.ne 2
  have polynomial_bound_by_sixth_power := hu.ne 3
  have h_ne_zero_399 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_ne_zero_1183 : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have lie_103 : n746359 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 n0
  have hm : w (u 0 + u 1) = max (w (u 2)) (w (u 3)) := by
    rw [aev_102, w_arith.PolyValuations.scaled_from_cols_weight_le, h0, h1, max_self, min_eq_right (max_le h2'.le h_loc_24669.le),
      div_mul_cancel₀ _ lie_103]
  have eB : B = -(u 2 / u 3) := by rw [hB, neg_div]
  have log_104 : U = -(u 1 / u 3) := by rw [hU, neg_div]
  have power_bounds_of_rank_le : B ≠ 0 := by rw [eB]; exact neg_ne_zero.2 (div_ne_zero power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power)
  have h_ne_zero_607 : u 1 / u 3 ≠ 0 := div_ne_zero n1 polynomial_bound_by_sixth_power
  have h_loc_13910 : u 2 / u 3 ≠ 0 := div_ne_zero power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power
  have arithmetic_lie_lift : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 h_ne_zero_399) n1
  have h_loc_11006 : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
  have h_ne_zero_892 : 1 + h ≠ 0 := by rw [h_loc_11006]; exact neg_ne_zero.2 (div_ne_zero n0 n1)
  have h_loc_22394 : w (1 + h) = 1 := by
    rw [h_loc_11006, Valuation.map_neg, map_div₀, h0, h1, div_self lie_103]
  have exists_compatible_valuation_family : w h ≤ 1 := by
    have e : h = (1 + h) - 1 := by ring
    rw [e]
    exact (Valuation.map_sub w _ _).trans (max_le (le_of_eq h_loc_22394) (le_of_eq (map_one w)))
  have h_loc_11509 : w (exists_integral_adjoint_separator D B) = w (exists_integral_adjoint_separator D (u 2 / u 3)) := by rw [eB, log_deriv_neg_eq_7]
  have logarithmic_error_bound : w (exists_integral_adjoint_separator D U) = w (exists_integral_adjoint_separator D (u 1 / u 3)) := by rw [log_104, log_deriv_neg_eq_7]
  have characteristic_locus_compatibility : exists_integral_adjoint_separator D (-1 : F) = 0 := by unfold exists_integral_adjoint_separator; simp
  have jx : w (sec_103 D δ (u 1 / u 3) B) ≤
      max (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3))) (w (exists_integral_adjoint_separator D (u 1 / u 3))) := by
    rw [c2 (u 1 / u 3) B, Valuation.map_neg, eB]
    have := valuation_factor_neg_le D w δ hA (u 2 / u 3) (u 1 / u 3) h_loc_13910 h_ne_zero_607
    rwa [c2 (u 2 / u 3), Valuation.map_neg] at this
  have h_loc_14244 : B - 1 = (u 0 + u 1) / u 3 := by
    rw [hB, eq_div_iff polynomial_bound_by_sixth_power, sub_mul, div_mul_cancel₀ _ polynomial_bound_by_sixth_power]
    linear_combination -hsum
  have h_ne_90 : B ≠ 1 := by
    intro e
    have e' : B - 1 = 0 := by rw [e, sub_self]
    rw [h_loc_14244] at e'
    exact div_ne_zero h_ne_zero_399 polynomial_bound_by_sixth_power e'
  have h_le_4175 : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 polynomial_bound_by_sixth_power)
  have hmax : max (w B) 1 ≤ w (B - 1) := by
    rw [h_loc_14244, map_div₀, hm, eB, Valuation.map_neg, map_div₀]
    refine max_le ((div_le_div_iff_of_pos_right h_le_4175).2 (le_max_left _ _)) ?_
    rw [← div_self h_le_4175.ne']
    exact (div_le_div_iff_of_pos_right h_le_4175).2 (le_max_right _ _)
  have h_le_5013 : w (sec_103 D δ B (B - 1)) ≤ w (exists_integral_adjoint_separator D B) := by
    have hpos : 0 < w (B - 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (sub_ne_zero.2 h_ne_90))
    have := (curve_point_bound_of_auxiliary_bounds B power_bounds_of_rank_le h_ne_90).trans (mul_le_mul_left hmax _)
    by_contra hc
    exact absurd this (not_le.2 (mul_lt_mul_of_pos_left (not_le.1 hc) hpos))
  have h_le_756 : w (sec_103 D δ h B) ≤ max (max (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)))
      (w (exists_integral_adjoint_separator D (u 1 / u 3)))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) := by
    have h_loc_2059 : h * (u 1 / u 3) = -(B - 1) := by
      rw [hH, h_loc_14244]
      field_simp
    have d1 := c1 h (u 1 / u 3) B arithmetic_lie_lift h_ne_zero_607 power_bounds_of_rank_le
    rw [h_loc_2059] at d1
    have a1 : w (sec_103 D δ (-(B - 1)) B) ≤ w (exists_integral_adjoint_separator D B) := by
      refine (valuation_factor_neg_le D w δ hA (B - 1) B (sub_ne_zero.2 h_ne_90) power_bounds_of_rank_le).trans (max_le ?_ le_rfl)
      rw [c2, Valuation.map_neg]
      exact h_le_5013
    have e : sec_103 D δ h B = sec_103 D δ (-(B - 1)) B - sec_103 D δ (u 1 / u 3) B -
        (sec_103 D δ (-(B - 1)) B - sec_103 D δ h B - sec_103 D δ (u 1 / u 3) B) := by ring
    rw [e, ← h_loc_11509]
    refine (Valuation.map_sub w _ _).trans (max_le ((Valuation.map_sub w _ _).trans
      (max_le ?_ ?_)) ?_)
    · exact a1.trans (le_max_right _ _)
    · exact jx.trans (le_max_left _ _)
    · exact d1.trans (le_max_right _ _)
  have h_le_6241 : w (sec_103 D δ B (1 + h)) ≤ max (max (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)))
      (w (exists_integral_adjoint_separator D (u 1 / u 3)))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) := by
    have d := integer_ring_criterion_of_saturation B h power_bounds_of_rank_le arithmetic_lie_lift h_ne_zero_892
    rw [max_eq_left exists_compatible_valuation_family, one_mul, h_loc_11509] at d
    have h_loc_23651 : w (h * sec_103 D δ B h) ≤ w (sec_103 D δ h B) := by
      rw [map_mul, c2 B h, Valuation.map_neg]
      exact mul_le_of_le_one_left zero_le exists_compatible_valuation_family
    have e : (1 + h) * sec_103 D δ B (1 + h) =
        ((1 + h) * sec_103 D δ B (1 + h) - h * sec_103 D δ B h) + h * sec_103 D δ B h := by ring
    calc w (sec_103 D δ B (1 + h)) = w ((1 + h) * sec_103 D δ B (1 + h)) := by rw [map_mul, h_loc_22394, one_mul]
      _ ≤ _ := by
        rw [e]
        exact (w.map_add _ _).trans (max_le (d.trans (le_max_right _ _))        (h_loc_23651.trans h_le_756))
  have h_le_4619 : w (sec_103 D δ (u 0 / u 1) B) ≤ max (max (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)))
      (w (exists_integral_adjoint_separator D (u 1 / u 3)))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) := by
    have e : u 0 / u 1 = -(1 + h) := by rw [h_loc_11006, neg_neg]
    rw [e]
    refine (valuation_factor_neg_le D w δ hA (1 + h) B h_ne_zero_892 power_bounds_of_rank_le).trans (max_le ?_ ?_)
    · rw [c2 (1 + h) B, Valuation.map_neg]
      exact h_le_6241
    · rw [h_loc_11509]
      exact le_max_right _ _
  have witt_lift_unit : w (sec_103 D δ U B) ≤ max (max (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)))
      (w (exists_integral_adjoint_separator D (u 1 / u 3)))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) := by
    rw [log_104]
    refine (valuation_factor_neg_le D w δ hA (u 1 / u 3) B h_ne_zero_607 power_bounds_of_rank_le).trans
      (max_le (jx.trans (le_max_left _ _)) ?_)
    rw [h_loc_11509]
    exact le_max_right _ _
  have h_le_1218 : w (sec_103 D δ (-1) B) ≤ w (exists_integral_adjoint_separator D (u 2 / u 3)) := by
    rw [c2 (-1) B, Valuation.map_neg, ← h_loc_11509]
    exact (curve_point_vanishing_of_fiber_hypotheses B).2
  have up : max (max (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3))) (w (exists_integral_adjoint_separator D (u 1 / u 3))))
      (w (exists_integral_adjoint_separator D (u 2 / u 3))) ≤
      max (max (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3))) (w (exists_integral_adjoint_separator D (u 1 / u 3))))
        (max (w (exists_integral_adjoint_separator D (u 2 / u 3))) (w (exists_integral_adjoint_separator D (u 0 / u 1)))) :=
    max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _))
  unfold size
  rw [h_loc_11509, logarithmic_error_bound, characteristic_locus_compatibility, map_zero]
  refine max_le (max_le (max_le (witt_lift_unit.trans up) (max_le ?_ ?_))
      (max_le (h_le_4619.trans up) (max_le ?_ ?_)))
    (max_le (max_le (h_le_1218.trans ?_) (max_le zero_le ?_)) (max_le (h_le_6241.trans up) ?_))
  all_goals simp only [le_max_iff, le_refl, true_or, or_true]

theorem nested_seventh_power_lt (c x T t R : Γ) (ht : t < 1) (hR : R ≠ 0) (hT : c * x ^ 14 ≤ T)
    (hTR : T ^ 7 ≤ R) : (c * (t * x ^ 2) ^ 7) ^ 7 < R := by
  have e : c * (t * x ^ 2) ^ 7 = t ^ 7 * (c * x ^ 14) := by
    rw [mul_pow, ← pow_mul, mul_left_comm]
  rcases eq_or_ne T 0 with h0 | h0
  · have hc : c * x ^ 14 = 0 := le_antisymm (h0 ▸ hT) zero_le
    rw [e, hc, mul_zero, zero_pow (by norm_num)]
    exact zero_lt_iff.2 hR
  · have h_loc_18580 : 0 < T := zero_lt_iff.2 h0
    have hlt : c * (t * x ^ 2) ^ 7 < T := by
      rw [e]
      calc t ^ 7 * (c * x ^ 14) ≤ t ^ 7 * T := mul_le_mul_right hT _
        _ < T := mul_lt_of_lt_one_left h_loc_18580 (pow_lt_one₀ zero_le ht (by norm_num))
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hTR

theorem dyadic_bound_of_strict_gap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hn : w_arith.LevelSeven_1.o153732 D w u < w_arith.LevelSeven_1.f670928 D w u)
    (hN : ¬ SquareCornerBounds D w u) (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u)
    (h2' : w (u 2) < n746359 w u) (h_loc_24669 : w (u 3) < n746359 w u) (aev_102 : w (u 0 + u 1) = scaled_from_cols_weight_le w u * n746359 w u)
    (int_109 : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u = w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u) (hR : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u ≠ 0)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    (w ((∏ i, u i) ^ 2 / u 0 ^ 8) *
      (w 2 * max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (sec_103 D δ B (1 + h))) (w (exists_integral_adjoint_separator D B)))) ^ 2) ^ 7) ^ 7 <
      w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := by
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have power_growth_estimate_of_le_pow := hu.ne 2
  have polynomial_bound_by_sixth_power := hu.ne 3
  have lie_103 : n746359 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 n0
  have h_le_1119 : 0 < n746359 w u := zero_lt_iff.2 lie_103
  have hscv : scaled_from_cols_weight_le w u = max (w (u 2)) (w (u 3)) / n746359 w u := by
    rw [w_arith.PolyValuations.scaled_from_cols_weight_le, h0, h1, max_self, min_eq_right (max_le h2'.le h_loc_24669.le)]
  have hne_108 : scaled_from_cols_weight_le w u ≠ 0 := by
    intro e
    rw [e, zero_mul] at aev_102
    exact hu.off 0 1 (by decide) ((Valuation.zero_iff w).1 aev_102)
  have hpe : ∀ i j, w_arith.LevelSeven_1.pp D w u i j ≤ w_arith.LevelSeven_1.f670928 D w u := fun i j => by
    unfold w_arith.LevelSeven_1.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))
  have hpn : ∀ x, x ≤ w_arith.LevelSeven_1.o153732 D w u → x ≤ w_arith.LevelSeven_1.f670928 D w u →
      x ^ 2 ≤ w_arith.LevelSeven_1.f670928 D w u * w_arith.LevelSeven_1.o153732 D w u := fun x a b => by
    rw [pow_two]
    exact mul_le_mul' b a
  have exists_homogeneous_auxiliary_family : ∀ i, w (u i) ≤ n746359 w u → w (u i / u 0) ≤ 1 := fun i hi => by
    rw [map_div₀, h0, ← div_self lie_103]
    exact (div_le_div_iff_of_pos_right h_le_1119).2 hi
  have hb := fiber_bound_of_two_maxima D u hu w δ hA h0 h1 h2' h_loc_24669 aev_102 U B h hU hB hH
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (mul_le_mul_right (pow_le_pow_left₀ zero_le
    (mul_le_mul_right (pow_le_pow_left₀ zero_le hb 2) _) 7) _) 7) ?_
  have fin : ∀ X T : Γ, w ((∏ i, u i) ^ 2 / u 0 ^ 8) * X ^ 14 ≤ T →
      T ^ 7 ≤ w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u →
      (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w 2 * X ^ 2) ^ 7) ^ 7 < w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u :=
    fun X T hT hTR => nested_seventh_power_lt _ X T _ _ h2 hR hT (by rw [int_109]; exact hTR)
  have upper_half_plane_value_1 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) ^ 14 ≤
      w_arith.LevelSeven_1.valuation_threshold_1 D w δ u ^ 2 := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * sec_103 D δ (u 1 / u 3) (u 2 / u 3) ^ 14 =
      ((∏ i, u i) * sec_103 D δ (u 1 / u 3) (u 2 / u 3) ^ 7 / u 0 ^ 4) ^ 2 by ring)
    simp only [w_arith.LevelSeven_1.valuation_threshold_1, hN, h0, ↓reduceIte]
    rw [w_arith.LevelSeven_1.jacobian_matrix_identity, ← h0]
    simp only [map_mul, map_pow, map_div₀] at e ⊢
    exact e.le
  have analytic_index_matrix : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 14 ≤
      w_arith.LevelSeven_1.f670928 D w u * w_arith.LevelSeven_1.o153732 D w u := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 14 =
      (u 1 / u 0) ^ 2 * (u 2 * u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 14 =
        w (u 1 / u 0) ^ 2 * w_arith.LevelSeven_1.pp D w u 2 3 ^ 2 := by
      rw [w_arith.LevelSeven_1.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    rw [e2, map_div₀, h0, h1, div_self lie_103, one_pow, one_mul]
    exact hpn _ (le_max_right _ _) (hpe 2 3)
  have extract_matrix_block : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 14 ≤
      w_arith.LevelSeven_1.f670928 D w u * w_arith.LevelSeven_1.o153732 D w u := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * exists_integral_adjoint_separator D (u 0 / u 1) ^ 14 =
      (u 2 / u 0 * (u 3 / u 0)) ^ 2 * (u 0 * u 1 * exists_integral_adjoint_separator D (u 0 / u 1) ^ 7 / u 0 ^ 2) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 14 =
        w (u 2 / u 0 * (u 3 / u 0)) ^ 2 * w_arith.LevelSeven_1.pp D w u 0 1 ^ 2 := by
      rw [w_arith.LevelSeven_1.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    have hq : w (u 2 / u 0 * (u 3 / u 0)) ≤ 1 := by
      rw [map_mul]
      exact mul_le_one' (exists_homogeneous_auxiliary_family 2 h2'.le) (exists_homogeneous_auxiliary_family 3 h_loc_24669.le)
    rw [e2]
    calc w (u 2 / u 0 * (u 3 / u 0)) ^ 2 * w_arith.LevelSeven_1.pp D w u 0 1 ^ 2
        ≤ 1 * w_arith.LevelSeven_1.pp D w u 0 1 ^ 2 := mul_le_mul_left (pow_le_one₀ zero_le hq) _
      _ = w_arith.LevelSeven_1.pp D w u 0 1 ^ 2 := one_mul _
      _ ≤ _ := hpn _ (le_max_left _ _) (hpe 0 1)
  have index_matrix : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 14 ≤
      (scaled_from_cols_weight_le w u * w_arith.LevelSeven_1.f670928 D w u) ^ 2 := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 14 =
      (u 2 / u 0) ^ 2 * (u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 14 =
        w (u 2 / u 0) ^ 2 * w_arith.LevelSeven_1.pp D w u 1 3 ^ 2 := by
      rw [w_arith.LevelSeven_1.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    have h_le_6089 : w (u 2 / u 0) ≤ scaled_from_cols_weight_le w u := by
      rw [map_div₀, h0, hscv]
      exact (div_le_div_iff_of_pos_right h_le_1119).2 (le_max_left _ _)
    rw [e2, mul_pow]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le h_le_6089 2) (pow_le_pow_left₀ zero_le (hpe 1 3) 2)
  have symplectic_matrix_satisfies_system : (w_arith.LevelSeven_1.valuation_threshold_1 D w δ u ^ 2) ^ 7 ≤ w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u := by
    rw [← pow_mul]
    unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
    exact le_max_of_le_right (le_max_right _ _)
  have h_le_963 : (w_arith.LevelSeven_1.f670928 D w u * w_arith.LevelSeven_1.o153732 D w u) ^ 7 ≤ w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u := by
    unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
    exact le_max_of_le_left (le_max_left _ _)
  have h_le_5429 : ((scaled_from_cols_weight_le w u * w_arith.LevelSeven_1.f670928 D w u) ^ 2) ^ 7 ≤ w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u := by
    have e : (w (u 0 + u 1) / n746359 w u) ^ 7 * w_arith.LevelSeven_1.f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5 =
        (scaled_from_cols_weight_le w u * w_arith.LevelSeven_1.f670928 D w u) ^ 2 := by
      rw [aev_102, mul_div_cancel_right₀ _ lie_103, div_eq_iff (pow_ne_zero 5 hne_108), mul_pow,
        mul_right_comm, ← pow_add]
    unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
    rw [← e]
    exact le_max_of_le_left (le_max_right _ _)
  rcases max_choice (max (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3))) (w (exists_integral_adjoint_separator D (u 1 / u 3))))
      (max (w (exists_integral_adjoint_separator D (u 2 / u 3))) (w (exists_integral_adjoint_separator D (u 0 / u 1)))) with e | e <;> rw [e]
  · rcases max_choice (w (sec_103 D δ (u 1 / u 3) (u 2 / u 3))) (w (exists_integral_adjoint_separator D (u 1 / u 3))) with e' | e' <;>
      rw [e']
    · exact fin _ _ upper_half_plane_value_1 symplectic_matrix_satisfies_system
    · exact fin _ _ index_matrix h_le_5429
  · rcases max_choice (w (exists_integral_adjoint_separator D (u 2 / u 3))) (w (exists_integral_adjoint_separator D (u 0 / u 1))) with e' | e' <;> rw [e']
    · exact fin _ _ analytic_index_matrix h_le_963
    · exact fin _ _ extract_matrix_block h_le_963

theorem normalized_tuple_value (w : Valuation F Γ) (u : Fin 4 → F) (X : F) :
    exists_fixed_tripotent_of_idempotent w u (X / u 0) = (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w X ^ 7) ^ 7 := by
  unfold exists_fixed_tripotent_of_idempotent
  congr 1
  rw [← map_pow, ← map_mul]
  congr 1
  ring

theorem seventh_weight_add_lt (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) (R : Γ)
    (hX : exists_fixed_tripotent_of_idempotent w u (X / u 0) < R) (hY : exists_fixed_tripotent_of_idempotent w u (Y / u 0) < R) : exists_fixed_tripotent_of_idempotent w u ((X + Y) / u 0) < R := by
  rw [normalized_tuple_value] at hX hY ⊢
  rcases le_total (w X) (w Y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' ((w.map_add X Y).trans (max_le h le_rfl)) 7)) 7) hY
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' ((w.map_add X Y).trans (max_le le_rfl h)) 7)) 7) hX

theorem scaled_height_lt_of_power_lt (w : Valuation F Γ) (u : Fin 4 → F) (X : F) (x R : Γ) (hX : w X ≤ x)
    (hx : (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * x ^ 7) ^ 7 < R) : exists_fixed_tripotent_of_idempotent w u (X / u 0) < R := by
  rw [normalized_tuple_value]
  exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hX 7)) 7) hx

theorem valuation_remainder_estimate_1 (w : Valuation F Γ) (u : Fin 4 → F) (Δ a X J : F) (x R : Γ)
    (ha : exists_fixed_tripotent_of_idempotent w u (a / u 0) < R) (hX : exists_fixed_tripotent_of_idempotent w u (X / u 0) < R) (blo_104 : exists_fixed_tripotent_of_idempotent w u (J / u 0) < R)
    (hE : w (Δ - a - X - J) ≤ x) (hx : (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * x ^ 7) ^ 7 < R) :
    exists_fixed_tripotent_of_idempotent w u (Δ / u 0) < R := by
  have e : Δ = ((a + X) + J) + (Δ - a - X - J) := by ring
  rw [e]
  exact seventh_weight_add_lt w u _ _ R (seventh_weight_add_lt w u _ _ R (seventh_weight_add_lt w u _ _ R ha hX) blo_104)
    (scaled_height_lt_of_power_lt w u _ x R hE hx)

theorem generic_fiber_valuation_bound_1 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hF : QuadraticValuationEstimates w δ q) (hN : number_field_tuple_bound) (hS : valuation_extension_hypothesis)
    (hr : valued_derivation_condition_1 D w δ q u 0) (H0 H1 : F) (hei_103 : w (u 0) = w (u 1))
    (h_loc_1940 : valuation_constraint D w δ q u (H0 / u 0)) (number_field_polynomial_4 : valuation_constraint D w δ q (u ∘ swap 0 1) (H1 / u 1))
    (hlt : exists_fixed_tripotent_of_idempotent w u ((H1 - H0) / u 0) < w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u) : valued_derivation_condition_1 D w δ q u 1 := by
  have hlo_118 : exists_fixed_tripotent_of_idempotent w u (H0 / u 0) = w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u :=
    dyadic_quadratic_estimate D u hu w δ q h2 hA hF hN hS 0 hr (Equiv.refl _) (H0 / u 0) rfl h_loc_1940
  have hneg : exists_fixed_tripotent_of_idempotent w u (H0 / u 0 - H1 / u 0) = exists_fixed_tripotent_of_idempotent w u ((H1 - H0) / u 0) := by
    rw [show H0 / u 0 - H1 / u 0 = -((H1 - H0) / u 0) by ring]
    unfold exists_fixed_tripotent_of_idempotent
    rw [Odd.neg_pow ⟨3, by norm_num⟩, mul_neg, neg_div, Valuation.map_neg]
  have hR1 := tripotent_independent_of_choice w u (H0 / u 0) (H1 / u 0) (by rw [hneg, hlo_118]; exact hlt)
  refine ⟨swap 0 1, H1 / u 1, by simp, number_field_polynomial_4, ?_⟩
  rw [seventh_weight_comp_perm, ← hlo_118, ← hR1]
  unfold exists_fixed_tripotent_of_idempotent
  simp only [swap_apply_left, map_div₀, map_mul, map_pow, hei_103]

end valuation_field_condition_holds_2

theorem valuation_field_condition_holds_2 : valued_derivation_transfer_zero_to_one := by
  intro h_loc_20694 K F _ _ _ _ _ D u hu w δ q h2 hA hF hn h0 hr
  obtain ⟨⟨-, hL, -, -⟩, hS, -, h_loc_4797, -, -⟩ := h_loc_20694
  have hS' := hS K F D u hu w δ q h2 hA hF
  have hR := hS'.1
  have int_109 := hS'.2.2 hn
  have hei_103 := valuation_field_condition_holds_2.maximal_first_of_height_gap D u hu w hn h0
  obtain ⟨h1, hc⟩ := valuation_field_condition_holds_2.height_gap_first_coordinate_bound D u hu w hn h0 hei_103 δ q
  have he : w (u 0) = w (u 1) := h0.trans h1.symm
  rcases hc with ⟨hN, -, h_loc_1940, number_field_polynomial_4⟩ | ⟨hN, h2', h_loc_24669, aev_102, h_loc_1940, number_field_polynomial_4⟩
  · refine valuation_field_condition_holds_2.generic_fiber_valuation_bound_1 D u hu w δ q h2 hA hF h_loc_4797 hS hr _ _ he h_loc_1940 number_field_polynomial_4 ?_
    exact valuation_field_condition_holds_2.valuation_remainder_estimate_1 w u _ _ _ _ _ _
      (valuation_field_condition_holds_2.fiber_gap_of_maximal_first D u w δ hn h0 int_109 hR)
      (valuation_field_condition_holds_2.square_corner_quadratic_bound D u hu w δ q hF hN h0 h1 int_109 hR _ _ _ rfl rfl rfl)
      (valuation_field_condition_holds_2.square_corner_first_max_bound D u hu w δ hA hN h0 h1 int_109 hR _ _ _ rfl rfl rfl)
      (valuation_field_condition_holds_2.dyadic_factor_estimate_1 D u hu w δ q h2 hA hF hL hN h0 h1 _ _ _ rfl rfl rfl)
      (valuation_field_condition_holds_2.dyadic_square_corner_bound D u hu w δ h2 hA hN h0 h1 int_109 hR _ _ _ rfl rfl rfl)
  · refine valuation_field_condition_holds_2.generic_fiber_valuation_bound_1 D u hu w δ q h2 hA hF h_loc_4797 hS hr _ _ he h_loc_1940 number_field_polynomial_4 ?_
    exact valuation_field_condition_holds_2.valuation_remainder_estimate_1 w u _ _ _ _ _ _
      (valuation_field_condition_holds_2.fiber_gap_of_maximal_first D u w δ hn h0 int_109 hR)
      (valuation_field_condition_holds_2.quadratic_bound_of_strict_gap D u hu w δ q hF hn hN h0 h1 h2' h_loc_24669 aev_102 int_109 hR _ _ _ rfl rfl rfl)
      (valuation_field_condition_holds_2.fiber_bound_of_strict_gap D u hu w δ hA hn hN h0 h1 h2' h_loc_24669 aev_102 int_109 hR _ _ _ rfl rfl rfl)
      (valuation_field_condition_holds_2.dyadic_corner_estimate_1 D u hu w δ q h2 hA hF hL h0 h1 hei_103 _ _ _ rfl rfl rfl)
      (valuation_field_condition_holds_2.dyadic_bound_of_strict_gap D u hu w δ h2 hA hn hN h0 h1 h2' h_loc_24669 aev_102 int_109 hR _ _ _ rfl rfl rfl)

end w_arith.LevelSeven_1
