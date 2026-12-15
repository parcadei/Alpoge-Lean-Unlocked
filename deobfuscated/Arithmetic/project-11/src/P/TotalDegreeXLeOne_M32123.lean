import P.IntegralMatrixCoefficientBound_M53779
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open MvPolynomial

theorem total_degree_x_le_one {σ R : Type*} [CommSemiring R] (s : σ) :
    (X s : MvPolynomial σ R).totalDegree ≤ 1 :=
  (totalDegree_monomial_le _ _).trans (by simp)

theorem total_degree_int_cast {σ R : Type*} [CommRing R] (n : ℤ) :
    (n : MvPolynomial σ R).totalDegree = 0 := by
  rw [← map_intCast (C : R →+* MvPolynomial σ R) n, totalDegree_C]

section
variable {R : Type} [CommRing R] {N q d : ℕ}

theorem auxiliary_matrix_polynomial_entry_1 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (auxiliary_matrix_polynomial (d := d) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact total_degree_x_le_one _)

theorem auxiliary_coordinate_degree_bound (j : Fin N) : (signed_maximal_minor_polynomial (q := q) (d := d) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (auxiliary_variable_index_1 N q d) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [total_degree_int_cast, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => total_degree_x_le_one _
    _ = N - 1 := by simp

theorem auxiliary_parameter_degree_bound (f : Fin q) :
    (auxiliary_coordinate_polynomial (d := d) R f : MvPolynomial (auxiliary_variable_index_1 N q d) R).totalDegree ≤ q * N := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _f' ∈ Finset.univ.erase f, N := Finset.sum_le_sum fun f' _ =>
         (totalDegree_finsetProd _ _).trans
        ((Finset.sum_le_sum fun i _ => total_degree_x_le_one _).trans (by simp))
    _ ≤ ∑ _f' : Fin q, N := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ = q * N := by simp

theorem auxiliary_product_total_degree_le (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ)
    (sec_103 : ℕ) (j₁ j₂ : Fin N) (e G r : ℕ) (x : polynomial_block_index_type N q d) :
    (auxiliary_variable_relation R B h_loc_13883 M M₀ sec_103 j₁ j₂ e G r x).totalDegree ≤ q * N * G + e + r + q * N + N + 2 := by
  have hX : ∀ l : auxiliary_variable_index_1 N q d, (X l : MvPolynomial (auxiliary_variable_index_1 N q d)
      R).totalDegree ≤ 1 := total_degree_x_le_one
  have h_loc_12064 : ∀ l l' : auxiliary_variable_index_1 N q d, (X l * X l' : MvPolynomial (auxiliary_variable_index_1 N q d)
      R).totalDegree ≤ 2 := fun l l' =>
    (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (auxiliary_variable_index_1 N q d) R).totalDegree = 0 := fun a => totalDegree_C a
  have hxi : ∀ j : Fin N, (signed_maximal_minor_polynomial (q := q) (d := d) R j).totalDegree ≤ N - 1 := auxiliary_coordinate_degree_bound
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨f, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (auxiliary_variable_index_1.f670928 ρ); have := auxiliary_matrix_polynomial_entry_1 (d := d) B (h_loc_13883 ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((h_loc_12064 _ _).trans (by
      omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (auxiliary_variable_index_1.f670928 ρ) : MvPolynomial (auxiliary_variable_index_1 N q d) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (auxiliary_variable_index_1.f670928 ρ) : MvPolynomial (auxiliary_variable_index_1 N q d) R))
          e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hp : (∏ f : Fin q, ∏ i : Fin N, (X (auxiliary_variable_index_1.u f i) : MvPolynomial (auxiliary_variable_index_1 N q d) R) ^
          G).totalDegree ≤
          q * N * G := by
        refine (totalDegree_finsetProd _ _).trans ?_
        calc _ ≤ ∑ _f : Fin q, N * G := Finset.sum_le_sum fun f _ =>
               (totalDegree_finsetProd _ _).trans
              ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
                (Nat.mul_le_mul_left G (hX _))).trans (by simp))
          _ = q * N * G := by simp [mul_assoc]
      have := hX auxiliary_variable_index_1.exists_bounded_degree_map
      omega
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have hp := totalDegree_pow (C (M : R) : MvPolynomial (auxiliary_variable_index_1 N q d) R) r
      rw [hC, mul_zero] at hp
      have := auxiliary_matrix_polynomial_entry_1 (d := d) B f i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (auxiliary_variable_index_1.u f i) : MvPolynomial (auxiliary_variable_index_1 N q d) R) r).trans
        (Nat.mul_le_mul_left r (hX _))
      have := hX (auxiliary_variable_index_1.y' f i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      refine totalDegree_finsetSum_le fun f _ => (totalDegree_mul _ _).trans ?_
      have := hX (auxiliary_variable_index_1.A f); have := auxiliary_parameter_degree_bound (R := R) (N := N) (d := d) f; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((h_loc_12064 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((h_loc_12064 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      rw [hC, zero_add]
      refine (totalDegree_add _ _).trans (max_le ((hxi j₂).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      exact (totalDegree_add _ _).trans (max_le ((h_loc_12064 _ _).trans (by omega)) ((h_loc_12064 _ _).trans (by
          omega)))

end

theorem recursive_search_bound_monotone (N q d t u : ℕ) : Monotone (recursive_search_bound N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [recursive_search_bound]
  · show recursive_search_bound N q d t u (j + 1) ≤ recursive_search_bound N q d t u (j + 1) + iterated_power_plus_linear_term N q d t +
      (d - 1) * (4 * (recursive_search_bound N q d t u (j + 1) + iterated_power_plus_linear_term N q d t) + 2 + final_degree_bound N q d t u)
    omega

theorem search_constants_le (N q d t u : ℕ) : ∃ S : ℕ, trace_projected_ad_mul_ad N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
    mem_iff_mul_vec_eq N q t ≤ S ∧ packing_parameter_bound_1 N q t ≤ S ∧ packing_polynomial_bound N q d t ≤ S ∧ scaled_pairing_coeff_square_bound N q d t ≤ S ∧ prime_weight_term N q t ≤ S ∧
    packing_step_bound N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by
      omega, by omega⟩

theorem le_eighth_pow_of_le_nine_mul_cube {x S : ℕ} (hS : 10 ≤ S) (hx : x ≤ 9 * S ^ 3) : x ≤ S ^ 8 :=
  calc x ≤ 9 * S ^ 3 := hx
    _ ≤ S * S ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = S ^ 4 := by ring
    _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)

theorem finite_matrix_polynomial_identity : field_specialization_property := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hg⟩ := search_constants_le N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have h_loc_10654 : q * N ≤ S ^ 3 := (Nat.mul_le_mul hq hN).trans h2
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have h_le_2391 : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have h_le_6498 : q * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hq hNN').trans (by rw [pow_three])
  rw [hk]
  refine ⟨le_eighth_pow_of_le_nine_mul_cube hS ?_, le_eighth_pow_of_le_nine_mul_cube hS ?_, le_eighth_pow_of_le_nine_mul_cube hS (by omega),
    le_eighth_pow_of_le_nine_mul_cube hS (by omega), fun j hj => le_eighth_pow_of_le_nine_mul_cube hS ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · rcases j with _ | j
    · simp only [packing_bound_sequence]; omega
    · have hj' : recursive_search_bound N q d t u (j + 1) ≤ recursive_search_bound N q d t u d := recursive_search_bound_monotone N q d t u (by omega)
      have : packing_bound_sequence N q d t u (j + 1) ≤ packing_step_bound N q d t u (d + 1) := by
        simp only [packing_bound_sequence, packing_step_bound, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B h_loc_13883 M M₀ sec_103 j₁ j₂ x
    refine (auxiliary_product_total_degree_le B h_loc_13883 M M₀ sec_103 j₁ j₂ _ _ _ x).trans (le_eighth_pow_of_le_nine_mul_cube hS ?_)
    have h_le_1803 : q * N * prime_weight_term N q t ≤ S ^ 3 :=
      (Nat.mul_le_mul (Nat.mul_le_mul hq hN) hG).trans (by rw [pow_three, mul_assoc])
    omega

end ExplicitBounds_1.EffectiveSubspace_1
