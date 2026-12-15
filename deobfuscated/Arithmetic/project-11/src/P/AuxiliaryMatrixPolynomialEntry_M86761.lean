import P.IntegralAuxiliarySolution_M42423
import P.TotalDegreeXLeOne_M32123

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open MvPolynomial _root_.NumberField

section
variable {R : Type} [CommRing R] {N q d : ℕ}

theorem auxiliary_matrix_polynomial_entry (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (auxiliary_matrix_polynomial (d := d) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact total_degree_x_le_one _)

theorem auxiliary_coordinate_polynomial_apply (j : Fin N) :
    (signed_maximal_minor_polynomial (q := q) (d := d) R j).totalDegree ≤ N - 1 := by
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

theorem coordinate_polynomial_prod (G : ℕ) (s : Finset (Fin q)) :
    (∏ f ∈ s, auxiliary_variable_polynomial_1 (N := N) (d := d) R G f).totalDegree ≤ q * N * G := by
  have h : ∀ f : Fin q, (auxiliary_variable_polynomial_1 (N := N) (d := d) R G f).totalDegree ≤ N * G := fun f =>
    (totalDegree_finsetProd _ _).trans <| (Finset.sum_le_card_nsmul _ _ G fun i _ =>
        (totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ (total_degree_x_le_one _)).trans_eq (mul_one G))).trans_eq (by simp)
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun f _ =>
      h f).trans ?_)
  rw [smul_eq_mul, mul_assoc]
  exact Nat.mul_le_mul_right _ (card_finset_fin_le s)

theorem total_degree_section_le (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ)
    (sec_103 : ℕ) (j₁ j₂ : Fin N) (e G IndependentResidueFamily r : ℕ) (x : polynomial_block_index_type N q d) :
    (auxiliary_matrix_equations R B h_loc_13883 M M₀ sec_103 j₁ j₂ e G IndependentResidueFamily r x).totalDegree ≤ q * N * G + e + r + N + 3 := by
  have hX : ∀ l : auxiliary_variable_index_1 N q d, (X l : MvPolynomial (auxiliary_variable_index_1 N q d) R).totalDegree ≤ 1 :=
    total_degree_x_le_one
  have h_loc_12064 : ∀ l l' : auxiliary_variable_index_1 N q d, (X l * X l' : MvPolynomial (auxiliary_variable_index_1 N q d) R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (auxiliary_variable_index_1 N q d) R).totalDegree = 0 := fun a => totalDegree_C a
  have h_loc_5678 : ∀ (a : R) (n : ℕ), ((C a) ^ n : MvPolynomial (auxiliary_variable_index_1 N q d) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (signed_maximal_minor_polynomial (q := q) (d := d) R j).totalDegree ≤ N - 1 :=
    auxiliary_coordinate_polynomial_apply
  have hP := coordinate_polynomial_prod (R := R) (N := N) (q := q) (d := d) G
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (auxiliary_variable_index_1.f670928 ρ); have := auxiliary_matrix_polynomial_entry (d := d) B (h_loc_13883 ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((h_loc_12064 _ _).trans (by omega)))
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
      have := hP Finset.univ
      have := hX auxiliary_variable_index_1.exists_bounded_degree_map
      omega
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := h_loc_5678 (M : R) r
      have := auxiliary_matrix_polynomial_entry (d := d) B g i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (auxiliary_variable_index_1.u g i) : MvPolynomial (auxiliary_variable_index_1 N q d) R) r).trans
        (Nat.mul_le_mul_left r (hX _))
      have := hX (auxiliary_variable_index_1.y' g i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [h_loc_5678]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (auxiliary_variable_index_1.A g)
      have hw : (auxiliary_variable_polynomial (N := N) (d := d) R G g).totalDegree ≤ q * N * G := hP _
      omega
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
      exact (totalDegree_add _ _).trans (max_le ((h_loc_12064 _ _).trans (by omega))
          ((h_loc_12064 _ _).trans (by omega)))

end

theorem recursive_growth_bound_monotone (N q d t u : ℕ) : Monotone (recursive_packing_growth_bound N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [recursive_packing_growth_bound]
  · show recursive_packing_growth_bound N q d t u (j + 1) ≤ recursive_packing_growth_bound N q d t u (j + 1) + packing_polynomial_dimension_bound N q d t +
      (d - 1) * (4 * (recursive_packing_growth_bound N q d t u (j + 1) + packing_polynomial_dimension_bound N q d t) + 2 + model_complexity_bound N q d t u)
    omega

theorem exists_common_eighth_power_bound (N q d t u : ℕ) : ∃ S : ℕ, self_pairing_eq_one_of_not_isomorphic N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
    packing_count N q t ≤ S ∧ lie_representation_prod N q t ≤ S ∧ packing_degree_bound_1 N q d t ≤ S ∧ lie_derivation_defects N q d t ≤ S ∧ pairing_count N q t ≤ S ∧
    packing_scale N q t ≤ S ∧ pairing_polynomial_bound N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by
      omega, by
        omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

theorem finite_matrix_condition_70 : number_field_polynomial_condition_12 := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := exists_common_eighth_power_bound N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have h_le_2391 : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have hq : q ≤ S := (Nat.le_mul_of_pos_right q (by omega)).trans hT
  have h_le_886 : q * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hq hNN').trans (by rw [pow_three])
  have hL : Fintype.card (auxiliary_variable_index_1 N q d) = (N - 1) * N + d + d * (N * (N - 1)) + d +
      packing_scale N q t + q * (N * (N - 1)) + q + 8 := by
    simp only [auxiliary_variable_index_1, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, packing_scale]
    ring
  have hR : Fintype.card (polynomial_block_index_type N q d) = d * (N * (N - 1)) + d + 2 +
      q * (N * (N - 1)) + 4 := by
    simp only [polynomial_block_index_type, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hk]
  refine ⟨le_eighth_pow_of_le_nine_mul_cube hS ?_, le_eighth_pow_of_le_nine_mul_cube hS ?_, le_eighth_pow_of_le_nine_mul_cube hS (by omega),
    le_eighth_pow_of_le_nine_mul_cube hS (by omega), fun j hj => le_eighth_pow_of_le_nine_mul_cube hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [iterated_packing_bound]; omega
    · have hj' : recursive_packing_growth_bound N q d t u (j + 1) ≤ recursive_packing_growth_bound N q d t u d := recursive_growth_bound_monotone N q d t u (by omega)
      have : iterated_packing_bound N q d t u (j + 1) ≤ pairing_polynomial_bound N q d t u (d + 1) := by
        simp only [iterated_packing_bound, pairing_polynomial_bound, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B h_loc_13883 M M₀ sec_103 j₁ j₂ x
    refine (total_degree_section_le B h_loc_13883 M M₀ sec_103 j₁ j₂ _ _ _ _ x).trans
      (le_eighth_pow_of_le_nine_mul_cube hS ?_)
    have hle_120 : q * N * fueter_polya_count N q t ≤ S ^ 3 := (Nat.mul_le_mul hT
        ((fueter_polya_count_le_pairing_count q t (by omega)).trans hG)).trans h2
    omega

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
