module
public import P.IsDedekindBound_M41487

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open Polynomial w_arith.V.EffectiveForm_1 AbcStatement_1

variable {F : Type} [Field F]

private def polynomial_of_bounded_coefficients {k : ℕ} (x : Fin (k + 1) → F) : F[X] := ∑ j, C (x j) * X ^ (j : ℕ)

private theorem nat_degree_polynomial_of_bounded_coefficients_le {k : ℕ} (x : Fin (k + 1) → F) :
    (polynomial_of_bounded_coefficients x).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)

private theorem coeff_eq_zero_or_exists {k : ℕ} (x : Fin (k + 1) → F) (n : ℕ) :
    (polynomial_of_bounded_coefficients x).coeff n = 0 ∨ ∃ j, (polynomial_of_bounded_coefficients x).coeff n = x j := by
  simp only [polynomial_of_bounded_coefficients, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases h : n < k + 1
  · refine Or.inr ⟨⟨n, h⟩, ?_⟩
    rw [Finset.sum_eq_single ⟨n, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp
    · simp only [ite_eq_right_iff]
      exact fun e => absurd (Fin.ext e.symm) hj
  · refine Or.inl (Finset.sum_eq_zero fun j _ => ?_)
    simp only [ite_eq_right_iff]
    intro e
    have := j.2
    omega

private theorem polynomial_of_coefficients_eq {k : ℕ} {p : F[X]} (hp : p.natDegree ≤ k) :
    polynomial_of_bounded_coefficients (fun j : Fin (k + 1) => p.coeff j) = p := by
  rw [polynomial_of_bounded_coefficients, Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j) (k + 1)]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

private theorem coeff_mul_eq_sum_shifted_coeffs {k : ℕ} (x : Fin (k + 1) → F) (A : F[X]) (i : ℕ) :
    (polynomial_of_bounded_coefficients x * A).coeff i =
      ∑ j : Fin (k + 1), (if (j : ℕ) ≤ i then A.coeff (i - j) else 0) * x j := by
  simp only [polynomial_of_bounded_coefficients, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul']
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private def polynomial_pair_matrix (g k : ℕ) (A B : F[X]) :
    Matrix (Fin (2 * g + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) F :=
  fun i => Sum.elim (fun j => if (j : ℕ) ≤ i then A.coeff (i - j) else 0)
    (fun j => if (j : ℕ) ≤ i then B.coeff (i - j) else 0)

private theorem coeff_bounded_polynomial_combination (g k : ℕ) (A B : F[X])
    (x : Fin (k + 1) ⊕ Fin (k + 1) → F) (i : Fin (2 * g + 1)) :
    (polynomial_pair_matrix g k A B).mulVec x i =
      (polynomial_of_bounded_coefficients (x ∘ Sum.inl) * A + polynomial_of_bounded_coefficients (x ∘ Sum.inr) * B).coeff i := by
  simp [Matrix.mulVec, dotProduct, polynomial_pair_matrix, Fintype.sum_sum_type, coeff_mul_eq_sum_shifted_coeffs]

section NumberField

variable [NumberField F]

private theorem polynomial_index_of_bounded_coefficients {k b : ℕ} (x : Fin (k + 1) → F) (hk : k ≤ b)
    (hx : ∀ j, ht (x j) ≤ b) : polynomial_growth_in_rational_combinations b (polynomial_of_bounded_coefficients x) := by
  refine ⟨(nat_degree_polynomial_of_bounded_coefficients_le x).trans hk, fun n => ?_⟩
  rcases coeff_eq_zero_or_exists x n with h | ⟨j, h⟩ <;> rw [h]
  · simp
  · exact hx j

private theorem matrix_entry_height_le {g k : ℕ} {A B : F[X]} (hA : polynomial_growth_in_rational_combinations g A)
    (hB : polynomial_growth_in_rational_combinations g B) (i : Fin (2 * g + 1)) (j : Fin (k + 1) ⊕ Fin (k + 1)) :
    ht (polynomial_pair_matrix g k A B i j) ≤ g := by
  rcases j with j | j <;> simp only [polynomial_pair_matrix, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs <;> simp [hA.2, hB.2]

private theorem sixfold_iterate_lower_bound {G : ℕ → ℕ} (h : Num_100 G) (g : ℕ) :
    (8 * (2 * g + 3)) ^ (2 * g + 1) * (g + 1) ≤ G^[6] g := by
  have h₃ : g + 1000 ≤ G^[3] g := h.lev_100 (h.le_iterate_of_growth 2 g) (h.thousand_le_majorant g)
  have h₄ : 8 * (2 * g + 3) ≤ G^[4] g := le_trans (by nlinarith) (h.mat_101 h₃ h₃)
  have h_le_5040 : 2 * g + 1 ≤ G^[4] g := le_trans (by nlinarith) (h.mat_101 h₃ h₃)
  have h₅ : g + 1 ≤ G^[5] g := h.up (le_trans (by omega) h₃) (by norm_num)
  exact h.mat_101 (h.pow_le_span_bounded_monomials h₄ h_le_5040) h₅

theorem polynomial_dedekind_condition : dedekind_sequence_condition := by
  intro G G' hG h_loc_10605 g k F _ _ A B D hk hA hB hD ⟨u₀, v₀, h_mem_1062, hv₀, h₀⟩
  obtain ⟨x, hx, hxb⟩ := h_loc_10605 F _ _ (polynomial_pair_matrix g k A B) (fun i => D.coeff i) g
    (Nat.cast_nonneg g) (matrix_entry_height_le hA hB) (fun i => hD.2 i)
    ⟨Sum.elim (fun j => u₀.coeff j) (fun j => v₀.coeff j), funext fun i => by
      rw [coeff_bounded_polynomial_combination, Sum.elim_comp_inl, Sum.elim_comp_inr, polynomial_of_coefficients_eq h_mem_1062,
        polynomial_of_coefficients_eq hv₀, h₀]⟩
  have hN := hG.le (sixfold_iterate_lower_bound hG.1 g) (by norm_num)
  have h_loc_213 : k ≤ G' g := hk.trans (hG.le (hG.1.le_iterate_of_growth 0 g) (by norm_num))
  have hbound (j) : ht (x j) ≤ G' g := by
    refine (hxb j).trans ?_
    have h_loc_23798 : (k : ℝ) ≤ g := by exact_mod_cast hk
    simp only [Fintype.card_sum, Fintype.card_fin]
    calc (8 * (((k + 1 + (k + 1) : ℕ) : ℝ) + 1)) ^ (2 * g + 1) * ((g : ℝ) + 1)
        ≤ (8 * (2 * g + 3)) ^ (2 * g + 1) * ((g : ℝ) + 1) := by
          gcongr (8 * ?_) ^ _ * _
          push_cast
          linarith
      _ ≤ G' g := by exact_mod_cast hN
  refine ⟨polynomial_of_bounded_coefficients (x ∘ Sum.inl), polynomial_of_bounded_coefficients (x ∘ Sum.inr), nat_degree_polynomial_of_bounded_coefficients_le _,
    nat_degree_polynomial_of_bounded_coefficients_le _, polynomial_index_of_bounded_coefficients _ h_loc_213 fun j => hbound _,
    polynomial_index_of_bounded_coefficients _ h_loc_213 fun j => hbound _, ?_⟩
  ext n
  by_cases hn : n < 2 * g + 1
  · have := congrFun hx ⟨n, hn⟩
    rwa [coeff_bounded_polynomial_combination] at this
  · have exists_weighted_homogeneous_monic_relation : (polynomial_of_bounded_coefficients (x ∘ Sum.inl) * A + polynomial_of_bounded_coefficients (x ∘ Sum.inr) * B).natDegree < n := by
      refine lt_of_le_of_lt (natDegree_add_le_of_degree_le ?_ ?_) (by omega : 2 * g < n) <;>
        refine natDegree_mul_le.trans ?_
      · have := nat_degree_polynomial_of_bounded_coefficients_le (x ∘ Sum.inl); have := hA.1; omega
      · have := nat_degree_polynomial_of_bounded_coefficients_le (x ∘ Sum.inr); have := hB.1; omega
    rw [coeff_eq_zero_of_natDegree_lt exists_weighted_homogeneous_monic_relation, coeff_eq_zero_of_natDegree_lt (by have := hD.1; omega)]

end NumberField

end Corollaries_1.NumberFieldPolynomials_4
