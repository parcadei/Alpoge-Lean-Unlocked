module
public import P.FractionalLinearDifference_M62941
public import P.PolynomialPairCondition_M17750
public import P.HeightMulLe_M99787

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open Polynomial w_arith.V.EffectiveForm_1 AbcStatement_1 IntegralPolynomialModules

variable {F : Type} [Field F]

private def polynomial_of_bounded_coefficients {k : ℕ} (x : Fin (k + 1) → F) : F[X] := ∑ j, C (x j) * X ^ (j : ℕ)

private theorem nat_degree_polynomial_of_bounded_coefficients_le {k : ℕ} (x : Fin (k + 1) → F) :
    (polynomial_of_bounded_coefficients x).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)

private theorem coeff_of_bounded_coefficients {k : ℕ} (x : Fin (k + 1) → F) (j : Fin (k + 1)) :
    (polynomial_of_bounded_coefficients x).coeff j = x j := by
  simp [polynomial_of_bounded_coefficients, finsetSum_coeff, Fin.val_inj]

private theorem coeff_eq_zero_or_exists {k : ℕ} (x : Fin (k + 1) → F) (n : ℕ) :
    (polynomial_of_bounded_coefficients x).coeff n = 0 ∨ ∃ j, (polynomial_of_bounded_coefficients x).coeff n = x j := by
  by_cases h : n < k + 1
  · exact Or.inr ⟨⟨n, h⟩, coeff_of_bounded_coefficients x ⟨n, h⟩⟩
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by have := nat_degree_polynomial_of_bounded_coefficients_le x; omega))

private theorem polynomial_of_coefficients_eq {k : ℕ} {p : F[X]} (hp : p.natDegree ≤ k) :
    polynomial_of_bounded_coefficients (fun j : Fin (k + 1) ↦ p.coeff j) = p := by
  rw [polynomial_of_bounded_coefficients, Fin.sum_univ_eq_sum_range (fun j ↦ C (p.coeff j) * X ^ j) (k + 1)]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

private def augmented_coordinate_matrix (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11) :
    Matrix (Option (Fin 20)) (Fin 11 ⊕ Fin 11) F :=
  fun r ↦ Option.elim r (Pi.single j 1)
    fun i ↦ Sum.elim (fun k ↦ x i * y i ^ (k : ℕ)) fun k ↦ y i ^ (k : ℕ)

private def extended_coefficients : Option (Fin 20) → F := fun r ↦ Option.elim r 1 fun _ ↦ 0

private theorem matrix_mul_vec_none (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11)
    (v : Fin 11 ⊕ Fin 11 → F) : (augmented_coordinate_matrix x y j).mulVec v none = v j := by
  simp [augmented_coordinate_matrix, Matrix.mulVec]

private theorem matrix_mul_vec_some (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11)
    (v : Fin 11 ⊕ Fin 11 → F) (i : Fin 20) :
    (augmented_coordinate_matrix x y j).mulVec v (some i) =
      polynomial_pair_eval_1 (polynomial_of_bounded_coefficients (v ∘ Sum.inl)) (polynomial_of_bounded_coefficients (v ∘ Sum.inr)) (x i) (y i) := by
  simp only [augmented_coordinate_matrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Option.elim,
    Sum.elim_inl, Sum.elim_inr, polynomial_pair_eval_1, polynomial_of_bounded_coefficients, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, Function.comp_apply, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring

section NumberField

variable [NumberField F]

private theorem polynomial_index_of_bounded_coefficients {k b : ℕ} (x : Fin (k + 1) → F) (hk : k ≤ b)
    (hx : ∀ j, ht (x j) ≤ b) : polynomial_growth_in_rational_combinations b (polynomial_of_bounded_coefficients x) := by
  refine ⟨(nat_degree_polynomial_of_bounded_coefficients_le x).trans hk, fun n ↦ ?_⟩
  rcases coeff_eq_zero_or_exists x n with h | ⟨j, h⟩ <;> rw [h]
  · simp
  · exact hx j

private theorem matrix_entry_height_le_1 {g : ℕ} {x y : Fin 20 → F} (hx : ∀ i, ht (x i) ≤ g)
    (hy : ∀ i, ht (y i) ≤ g) (j : Fin 11 ⊕ Fin 11) (r : Option (Fin 20))
    (k : Fin 11 ⊕ Fin 11) : ht (augmented_coordinate_matrix x y j r k) ≤ 11 * g := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have ten_101 (i : Fin 20) (k : Fin 11) : ht (y i ^ (k : ℕ)) ≤ 10 * g := by
    rw [ht_pow]
    exact mul_le_mul (by exact_mod_cast Nat.lt_succ_iff.1 k.2) (hy i) (ht_nonneg_of_number_field _)
      (by norm_num)
  rcases r with _ | i
  · by_cases hk : k = j <;> simp [augmented_coordinate_matrix, hk, hg]
  · rcases k with k | k
    · exact (height_mul_le_2 _ _).trans (by linarith [hx i, ten_101 i k])
    · exact (ten_101 i k).trans (by linarith)

private theorem sixfold_iterate_lower_bound {G : ℕ → ℕ} (h : Num_100 G) (g : ℕ) :
    184 ^ 21 * (11 * g + 1) ≤ G^[5] g := by
  have h₃ : g + 1000 ≤ G^[3] g := h.lev_100 (h.le_iterate_of_growth 2 g) (h.thousand_le_majorant g)
  have h₄ : 184 ^ 21 ≤ G^[4] g := h.pow_le_span_bounded_monomials (le_trans (by omega) h₃) (le_trans (by omega) h₃)
  have h_le_5040 : 11 * g + 1 ≤ G^[4] g := le_trans (by nlinarith) (h.mat_101 h₃ h₃)
  exact h.mat_101 h₄ h_le_5040

theorem number_field_polynomial_condition_150 : field_norm_condition := by
  intro G G' hG h_loc_10605 g F _ _ x y hx hy
  obtain ⟨A₀, B₀, hAB₀, hA₀, hB₀, h₀⟩ :=
    IntegralPolynomialModules.polynomial_pair_condition F 20 10 (fun i ↦ (x i, y i)) (by norm_num)
  set v₀ : Fin 11 ⊕ Fin 11 → F := Sum.elim (fun k ↦ A₀.coeff k) fun k ↦ B₀.coeff k
  obtain ⟨j, hj⟩ : ∃ j, v₀ j ≠ 0 := by
    by_contra! wed_100
    refine hAB₀.elim (fun h ↦ h ?_) fun h ↦ h ?_
    · rw [← polynomial_of_coefficients_eq hA₀]
      simp [polynomial_of_bounded_coefficients, show ∀ k : Fin 11, A₀.coeff k = 0 from fun k ↦ wed_100 (Sum.inl k)]
    · rw [← polynomial_of_coefficients_eq hB₀]
      simp [polynomial_of_bounded_coefficients, show ∀ k : Fin 11, B₀.coeff k = 0 from fun k ↦ wed_100 (Sum.inr k)]
  obtain ⟨v, wed_100, hvb⟩ := h_loc_10605 F _ _ (augmented_coordinate_matrix x y j) extended_coefficients
    (11 * g) (by positivity) (matrix_entry_height_le_1 hx hy j) (fun r ↦ by
      rcases r with _ | i <;> simp [extended_coefficients])
    ⟨(v₀ j)⁻¹ • v₀, funext fun r ↦ by
      rcases r with _ | i
      · simp [matrix_mul_vec_none, hj, extended_coefficients]
      · rw [Matrix.mulVec_smul, Pi.smul_apply, matrix_mul_vec_some]
        simp only [v₀, Sum.elim_comp_inl, Sum.elim_comp_inr, polynomial_of_coefficients_eq hA₀,
          polynomial_of_coefficients_eq hB₀]
        simp [h₀ i, extended_coefficients]⟩
  have hN := hG.le (sixfold_iterate_lower_bound hG.1 g) (by norm_num)
  have h_le_902 : 10 ≤ G' g := hG.le (le_trans (by norm_num) (hG.1.thousand_le_majorant g)) (by norm_num)
  have hbound (k) : ht (v k) ≤ G' g := by
    refine (hvb k).trans ?_
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    calc (8 * (((11 + 11 : ℕ) : ℝ) + 1)) ^ (20 + 1) * (11 * (g : ℝ) + 1)
        = ((184 ^ 21 * (11 * g + 1) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast hN
  have h_loc_9170 : v j = 1 := by
    simpa [matrix_mul_vec_none, extended_coefficients] using congrFun wed_100 none
  refine ⟨polynomial_of_bounded_coefficients (v ∘ Sum.inl), polynomial_of_bounded_coefficients (v ∘ Sum.inr), ?_, nat_degree_polynomial_of_bounded_coefficients_le _,
    nat_degree_polynomial_of_bounded_coefficients_le _, polynomial_index_of_bounded_coefficients _ h_le_902 fun k ↦ hbound _,
    polynomial_index_of_bounded_coefficients _ h_le_902 fun k ↦ hbound _, fun i ↦ ?_⟩
  · rcases j with k | k
    · refine Or.inl fun h ↦ ?_
      simpa [h, h_loc_9170] using coeff_of_bounded_coefficients (v ∘ Sum.inl) k
    · refine Or.inr fun h ↦ ?_
      simpa [h, h_loc_9170] using coeff_of_bounded_coefficients (v ∘ Sum.inr) k
  · rw [← matrix_mul_vec_some x y j, wed_100]
    rfl

end NumberField

end Corollaries_1.NumberFieldPolynomials_4
