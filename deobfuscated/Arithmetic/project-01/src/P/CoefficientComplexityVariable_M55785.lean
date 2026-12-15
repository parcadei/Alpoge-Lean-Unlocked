import Mathlib
import P.ExistsBoundedEliminantOfInvariantFamil_M41171
import P.PolynomialNormMulLe_M72770

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.ArithmeticPolynomials_3

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.A residue_matrix_condition_6.G MvPolynomial

noncomputable section

lemma coefficient_complexity_variable_1 {σ : Type} (s : σ) : coefficient_complexity (X s : MvPolynomial σ ℤ) = 1 := by
  rw [X, WeierstrassCoordinates_2.coefficient_complexity_monomial]; rfl

lemma coefficient_complexity_mul_three {σ : Type} (a b c : MvPolynomial σ ℤ) : coefficient_complexity (a * b * c) ≤ coefficient_complexity a * coefficient_complexity b * coefficient_complexity c :=
  (WeierstrassCoordinates_2.polynomial_norm_mul_le _ _).trans (Nat.mul_le_mul_right _ (WeierstrassCoordinates_2.polynomial_norm_mul_le _ _))

lemma coefficient_complexity_quadratic_coordinate_le (i : Fin 4) : coefficient_complexity (finite_of_separating_valuations i) ≤ 6 := by
  have h1 : coefficient_complexity (C 3 * hermitian_lie_family i ^ 2) ≤ 3 := by
    refine (WeierstrassCoordinates_2.polynomial_norm_mul_le _ _).trans ?_
    rw [WeierstrassCoordinates_2.coefficient_complexity_constant]
    have := WeierstrassCoordinates_2.coefficient_complexity_pow_le (hermitian_lie_family i) 2
    rw [hermitian_lie_family, coefficient_complexity_variable_1, one_pow] at this
    rw [hermitian_lie_family]; simpa using Nat.mul_le_mul_left 3 this
  have h2 : coefficient_complexity (C 2 * hermitian_lie_basis_element (matrix_pair_compatibility_1 i) * hermitian_lie_family i) ≤ 2 := by
    refine (coefficient_complexity_mul_three _ _ _).trans ?_
    rw [WeierstrassCoordinates_2.coefficient_complexity_constant, hermitian_lie_basis_element, hermitian_lie_family, coefficient_complexity_variable_1, coefficient_complexity_variable_1]; simp
  have h3 : coefficient_complexity (hermitian_lie_basis_element (four_to_nine_index i)) ≤ 1 := by rw [hermitian_lie_basis_element, coefficient_complexity_variable_1]
  unfold finite_of_separating_valuations
  refine (WeierstrassCoordinates_2.coefficient_complexity_add_le_2 _ _).trans ?_
  refine (Nat.add_le_add_right (WeierstrassCoordinates_2.coefficient_complexity_add_le_2 _ _) _).trans ?_
  omega

lemma total_degree_quadratic_coordinate_le (i : Fin 4) : (finite_of_separating_valuations i).totalDegree ≤ 2 := by
  unfold finite_of_separating_valuations hermitian_lie_family hermitian_lie_basis_element
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C]
    refine (Nat.zero_add _).le.trans ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
    rw [totalDegree_C, totalDegree_X, totalDegree_X]
  · rw [totalDegree_X]; omega

lemma integer_direction_derivation_eq_sum (v : Fin 4 → ℤ) (P : HermitianLieRepresentation) :
    integer_direction_derivation v P = ∑ i, C (v i) * (C 2 * coordinate_hermitian_representation i * pderiv (Sum.inl (Fin.castAdd 4 i)) P +
      finite_of_separating_valuations i * pderiv (Sum.inl (Fin.natAdd 4 i)) P) := by
  simp only [integer_direction_derivation, finset_sum_derivation_apply, Derivation.smul_apply, hermitian_coordinate_derivation, Derivation.add_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_eq_mul, ← eq_intCast C]

lemma integer_direction_derivation_bounds (v : Fin 4 → ℤ) (P : HermitianLieRepresentation) :
    coefficient_complexity (integer_direction_derivation v P) ≤ 8 * (∑ i, (v i).natAbs) * P.totalDegree * coefficient_complexity P ∧
      (integer_direction_derivation v P).totalDegree ≤ P.totalDegree + 2 := by
  have hp := residue_matrix_condition_6.G.polynomial_derivative_property
  rw [integer_direction_derivation_eq_sum]
  constructor
  · refine (WeierstrassCoordinates_2.coefficient_complexity_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (WeierstrassCoordinates_2.polynomial_norm_mul_le _ _).trans ?_
    rw [WeierstrassCoordinates_2.coefficient_complexity_constant]
    have ha : coefficient_complexity (C 2 * coordinate_hermitian_representation i * pderiv (Sum.inl (Fin.castAdd 4 i)) P) ≤
        2 * (P.totalDegree * coefficient_complexity P) := by
      refine (coefficient_complexity_mul_three _ _ _).trans ?_
      rw [WeierstrassCoordinates_2.coefficient_complexity_constant, coordinate_hermitian_representation, coefficient_complexity_variable_1]
      simpa using Nat.mul_le_mul_left 2 (hp _ (Sum.inl (Fin.castAdd 4 i)) P).1
    have hb : coefficient_complexity (finite_of_separating_valuations i * pderiv (Sum.inl (Fin.natAdd 4 i)) P) ≤
        6 * (P.totalDegree * coefficient_complexity P) :=
      (WeierstrassCoordinates_2.polynomial_norm_mul_le _ _).trans
        (Nat.mul_le_mul (coefficient_complexity_quadratic_coordinate_le i) (hp _ (Sum.inl (Fin.natAdd 4 i)) P).1)
    have := Nat.mul_le_mul_left (v i).natAbs ((WeierstrassCoordinates_2.coefficient_complexity_add_le_2 _ _).trans (Nat.add_le_add ha hb))
    calc (v i).natAbs * coefficient_complexity _ ≤ (v i).natAbs * (2 * (P.totalDegree * coefficient_complexity P) +
          6 * (P.totalDegree * coefficient_complexity P)) := this
      _ = 8 * (v i).natAbs * P.totalDegree * coefficient_complexity P := by ring
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, Nat.zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
      rw [totalDegree_C, coordinate_hermitian_representation, totalDegree_X]
      have := (hp _ (Sum.inl (Fin.castAdd 4 i)) P).2
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have := (hp _ (Sum.inl (Fin.natAdd 4 i)) P).2
      have := total_degree_quadratic_coordinate_le i
      omega

lemma coefficient_complexity_iterate_le (v : Fin 4 → ℤ) (P : HermitianLieRepresentation) (j : ℕ) :
    ((⇑(integer_direction_derivation v))^[j] P).totalDegree ≤ P.totalDegree + 2 * j ∧
      coefficient_complexity ((⇑(integer_direction_derivation v))^[j] P) ≤
        coefficient_complexity P * (8 * (∑ i, (v i).natAbs) * (P.totalDegree + 2 * j)) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := integer_direction_derivation_bounds v ((⇑(integer_direction_derivation v))^[j] P)
    refine ⟨by omega, h1.trans ?_⟩
    set S := 8 * ∑ i, (v i).natAbs
    set Q := (⇑(integer_direction_derivation v))^[j] P
    have hc : S * (P.totalDegree + 2 * j) ≤ S * (P.totalDegree + 2 * (j + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    calc S * Q.totalDegree * coefficient_complexity Q
        ≤ S * (P.totalDegree + 2 * j) * (coefficient_complexity P * (S * (P.totalDegree + 2 * j)) ^ j) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ih.1) ih.2
      _ = coefficient_complexity P * (S * (P.totalDegree + 2 * j)) ^ (j + 1) := by ring
      _ ≤ coefficient_complexity P * (S * (P.totalDegree + 2 * (j + 1))) ^ (j + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)

lemma admissible_form_complexity_and_degree {s : MvPolynomial (Fin 9) ℤ} (h : is_admissible_form s) : coefficient_complexity s ≤ 1 ∧ s.totalDegree ≤ 1 := by
  rcases h with rfl | ⟨j, rfl⟩
  · simp [coefficient_complexity]
  · rw [coefficient_complexity_variable_1, totalDegree_X]; simp

lemma bind_linear_complexity_degree {σ τ : Type} (lam : σ → MvPolynomial τ ℤ)
    (hl : ∀ s, coefficient_complexity (lam s) ≤ 1 ∧ (lam s).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) :
    coefficient_complexity (bind₁ lam P) ≤ coefficient_complexity P ∧ (bind₁ lam P).totalDegree ≤ P.totalDegree := by
  obtain ⟨h1, h2⟩ := residue_matrix_condition_6.G.effective_valuation_condition_holds σ τ P lam
  refine ⟨?_, h2 fun i => (hl i).2⟩
  simpa using h1 1 le_rfl fun i => (hl i).1

lemma rename_polynomial_degree_and_complexity (D T : ℕ) (F : MvPolynomial (Fin 4) ℤ) (exists_weighted_homogeneous_monic_relation : ∀ i, F.degreeOf i < D)
    (hc : ∀ m, |F.coeff m| ≤ 2 ^ T) :
    (rename lift_relation_term_to_tagged_sum F).totalDegree ≤ 4 * D ∧ coefficient_complexity (rename lift_relation_term_to_tagged_sum F) ≤ D ^ 4 * 2 ^ T := by
  have hr : rename lift_relation_term_to_tagged_sum F = bind₁ (fun i => X (lift_relation_term_to_tagged_sum i)) F := by
    have := bind₁_rename (X : Fin 8 ⊕ Fin 9 → HermitianLieRepresentation) lift_relation_term_to_tagged_sum F
    rw [bind₁_X_left, AlgHom.id_apply] at this
    exact this
  obtain ⟨hn, hd⟩ := bind_linear_complexity_degree (fun i => (X (lift_relation_term_to_tagged_sum i) : HermitianLieRepresentation))
    (fun s => by rw [coefficient_complexity_variable_1, totalDegree_X]; simp) F
  rw [hr]
  have hm : ∀ m ∈ F.support, ∀ i, m i < D := fun m hm i =>
    lt_of_le_of_lt (monomial_le_degreeOf i hm) (exists_weighted_homogeneous_monic_relation i)
  constructor
  · refine hd.trans ?_
    unfold totalDegree
    refine Finset.sup_le fun m hmem => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
    have := hm m hmem
    have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3
    omega
  · refine hn.trans ?_
    unfold coefficient_complexity
    have hsub : F.support ⊆ (Fintype.piFinset fun _ : Fin 4 => Finset.range D).map
        Finsupp.equivFunOnFinite.symm.toEmbedding := by
      intro m hmem
      rw [Finset.mem_map]
      refine ⟨Finsupp.equivFunOnFinite m, ?_, by simp⟩
      rw [Fintype.mem_piFinset]
      intro i
      simpa using hm m hmem i
    have hcard : F.support.card ≤ D ^ 4 := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_map, Fintype.card_piFinset]
      simp
    calc ∑ m ∈ F.support, (F.coeff m).natAbs ≤ ∑ _m ∈ F.support, 2 ^ T := by
          refine Finset.sum_le_sum fun m _ => ?_
          have := hc m
          have h' : ((F.coeff m).natAbs : ℤ) ≤ 2 ^ T := by rw [Int.natCast_natAbs]; exact this
          exact_mod_cast h'
      _ = F.support.card * 2 ^ T := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D ^ 4 * 2 ^ T := Nat.mul_le_mul_right _ hcard

theorem admissible_substitution_derivative_bounds (D T k : ℕ) (F : MvPolynomial (Fin 4) ℤ) (exists_weighted_homogeneous_monic_relation : ∀ i, F.degreeOf i < D)
    (hc : ∀ m, |F.coeff m| ≤ 2 ^ T) (v : Fin 4 → ℤ) (lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ)
    (hl : ∀ s, is_admissible_form (lam s)) :
    (bind₁ lam ((⇑(integer_direction_derivation v))^[k] (rename lift_relation_term_to_tagged_sum F))).totalDegree ≤ 4 * D + 2 * k ∧
      coefficient_complexity (bind₁ lam ((⇑(integer_direction_derivation v))^[k] (rename lift_relation_term_to_tagged_sum F))) ≤
        D ^ 4 * 2 ^ T * (8 * (∑ i, (v i).natAbs) * (4 * D + 2 * k)) ^ k := by
  obtain ⟨has_matrix_derivative_at_ratio, form_nonneg_of_mem⟩ := rename_polynomial_degree_and_complexity D T F exists_weighted_homogeneous_monic_relation hc
  obtain ⟨exists_normalized_moment_derivative, hn1⟩ := coefficient_complexity_iterate_le v (rename lift_relation_term_to_tagged_sum F) k
  obtain ⟨hn2, has_deriv_at_linear_mul_difference⟩ := bind_linear_complexity_degree lam (fun s => admissible_form_complexity_and_degree (hl s)) ((⇑(integer_direction_derivation v))^[k] (rename lift_relation_term_to_tagged_sum F))
  refine ⟨has_deriv_at_linear_mul_difference.trans (by omega), hn2.trans (hn1.trans (Nat.mul_le_mul form_nonneg_of_mem (Nat.pow_le_pow_left ?_ _)))⟩
  exact Nat.mul_le_mul_left _ (by omega)

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.ArithmeticPolynomials_3
