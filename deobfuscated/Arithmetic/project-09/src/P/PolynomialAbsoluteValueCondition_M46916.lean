import P.SpecializedRootHeightBound_M67267

noncomputable section
namespace w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition
open MvPolynomial

private def exponent_vector_1 {r D : ℕ} (α : Fin r → Fin (D + 1)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)

private lemma injective_exponent_encoding {r D : ℕ} : Function.Injective (exponent_vector_1 (r := r) (D := D)) := by
  intro α β h
  funext i
  apply Fin.ext
  have := DFunLike.congr_fun h i
  simpa [exponent_vector_1] using this

private def polynomial_of_coefficient_grid {F : Type} [Field F] {r D : ℕ} (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) :
    MvPolynomial (Fin r) (Polynomial F) :=
  ∑ c, monomial (exponent_vector_1 c.1) (Polynomial.monomial (c.2 : ℕ) (u c))

private lemma coeff_eq_sum_filtered_coordinates {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (α : Fin r →₀ ℕ) (k : ℕ) :
    ((polynomial_of_coefficient_grid u).coeff α).coeff k = ∑ c, if exponent_vector_1 c.1 = α ∧ (c.2 : ℕ) = k then u c else 0 := by
  unfold polynomial_of_coefficient_grid
  rw [coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coeff_monomial]
  split_ifs with h1 h2 h2 <;> simp_all [Polynomial.coeff_monomial]

private lemma sum_ite_eq_zero_or_term {ι M : Type} [Fintype ι] [AddCommMonoid M] (p : ι → Prop) [DecidablePred p]
    (u : ι → M) (h : ∀ a b, p a → p b → a = b) :
    (∑ c, if p c then u c else 0) = 0 ∨ ∃ c, (∑ c, if p c then u c else 0) = u c := by
  by_cases hc : ∃ c, p c
  · obtain ⟨c, hc⟩ := hc
    refine Or.inr ⟨c, ?_⟩
    rw [Finset.sum_eq_single c (fun b _ hb => ite_eq_right fun hp => hb (h b c hp hc)) (by simp), ite_eq_left hc]
  · exact Or.inl (Finset.sum_eq_zero fun c _ => ite_eq_right fun hp => hc ⟨c, hp⟩)

private lemma coefficient_index_unique {r D : ℕ} (α : Fin r →₀ ℕ) (k : ℕ) (a b : (Fin r → Fin (D + 1)) × Fin (D + 1)) :
    (exponent_vector_1 a.1 = α ∧ (a.2 : ℕ) = k) → (exponent_vector_1 b.1 = α ∧ (b.2 : ℕ) = k) → a = b := by
  rintro ⟨h1, h2⟩ ⟨h3, h4⟩
  exact Prod.ext (injective_exponent_encoding (h1.trans h3.symm)) (Fin.ext (h2.trans h4.symm))

private lemma coeff_eq_zero_or_entry_1 {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (α : Fin r →₀ ℕ) (k : ℕ) :
    ((polynomial_of_coefficient_grid u).coeff α).coeff k = 0 ∨ ∃ c, ((polynomial_of_coefficient_grid u).coeff α).coeff k = u c := by
  rw [coeff_eq_sum_filtered_coordinates]
  exact sum_ite_eq_zero_or_term _ u (coefficient_index_unique α k)

private lemma polynomial_ne_zero_of_entries_ne_zero {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (hu : u ≠ 0) : polynomial_of_coefficient_grid u ≠ 0 := by
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hu
  intro h0
  apply hc
  have h := coeff_eq_sum_filtered_coordinates u (exponent_vector_1 c.1) c.2
  rw [Finset.sum_eq_single c (fun b _ hb => ite_eq_right fun hp => hb (coefficient_index_unique _ _ b c hp ⟨rfl, rfl⟩))
    (by simp), ite_eq_left ⟨rfl, rfl⟩, h0] at h
  simpa using h.symm

private def prod_pow_mul_coordinate_pow {F : Type} [Field F] {r D : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r)
    (c : (Fin r → Fin (D + 1)) × Fin (D + 1)) : MvPolynomial (Fin r) F :=
  (∏ i, f i ^ (c.1 i : ℕ)) * X j ^ (c.2 : ℕ)

private lemma eval_eq_sum_basis_terms {F : Type} [Field F] {r D : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r)
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) :
    eval₂ (Polynomial.aeval (X j)).toRingHom f (polynomial_of_coefficient_grid u) = ∑ c, C (u c) * prod_pow_mul_coordinate_pow f j c := by
  unfold polynomial_of_coefficient_grid prod_pow_mul_coordinate_pow
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [exponent_vector_1, Polynomial.aeval_monomial, algebraMap_eq]
  ring

private lemma total_degree_basis_term_le {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (exists_weighted_homogeneous_monic_relation : ∀ i, (f i).totalDegree ≤ n)
    (c : (Fin r → Fin (succ_mul_pow_self r n + 1)) × Fin (succ_mul_pow_self r n + 1)) :
    (prod_pow_mul_coordinate_pow f j c).totalDegree ≤ bivariate_degree r n := by
  unfold prod_pow_mul_coordinate_pow bivariate_degree
  have nor_101 : (c.2 : ℕ) ≤ succ_mul_pow_self r n := Nat.lt_succ_iff.mp c.2.isLt
  have height_bound_prod : (∏ i, f i ^ (c.1 i : ℕ)).totalDegree ≤ r * (succ_mul_pow_self r n * n) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    have : ∀ i ∈ (Finset.univ : Finset (Fin r)), (f i ^ (c.1 i : ℕ)).totalDegree ≤ succ_mul_pow_self r n * n := by
      intro i _
      exact (totalDegree_pow _ _).trans
        (Nat.mul_le_mul (Nat.lt_succ_iff.mp (c.1 i).isLt) (exists_weighted_homogeneous_monic_relation i))
    simpa using Finset.sum_le_sum this
  have hX : (X j ^ (c.2 : ℕ) : MvPolynomial (Fin r) F).totalDegree ≤ succ_mul_pow_self r n := by
    rw [totalDegree_X_pow]; exact nor_101
  have hD : succ_mul_pow_self r n ≤ n * succ_mul_pow_self r n := Nat.le_mul_of_pos_left _ hn
  refine (totalDegree_mul _ _).trans ?_
  calc _ ≤ r * (succ_mul_pow_self r n * n) + n * succ_mul_pow_self r n := Nat.add_le_add height_bound_prod (hX.trans hD)
    _ = (r + 1) * n * succ_mul_pow_self r n := by ring

private lemma basis_term_exponent_bound {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (exists_weighted_homogeneous_monic_relation : ∀ i, (f i).totalDegree ≤ n)
    (c : (Fin r → Fin (succ_mul_pow_self r n + 1)) × Fin (succ_mul_pow_self r n + 1)) (γ : Fin r →₀ ℕ) (i : Fin r)
    (hi : bivariate_degree r n < γ i) : (prod_pow_mul_coordinate_pow f j c).coeff γ = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  have hmem : i ∈ γ.support := Finsupp.mem_support_iff.mpr (by omega)
  exact (total_degree_basis_term_le f j hn exists_weighted_homogeneous_monic_relation c).trans_lt
    (hi.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem))

private lemma coefficient_system_vanishing {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (exists_weighted_homogeneous_monic_relation : ∀ i, (f i).totalDegree ≤ n)
    (u : (Fin r → Fin (succ_mul_pow_self r n + 1)) × Fin (succ_mul_pow_self r n + 1) → F)
    (h_loc_8730 : (mv_polynomial_coefficient_matrix f j (succ_mul_pow_self r n) (bivariate_degree r n)).mulVec u = 0) :
    ∑ c, C (u c) * prod_pow_mul_coordinate_pow f j c = 0 := by
  ext γ
  simp only [coeff_sum, coeff_C_mul]
  suffices hs : ∑ c, u c * (prod_pow_mul_coordinate_pow f j c).coeff γ = 0 by rw [hs]; simp
  by_cases height_bound_scaled_monomial : ∀ i, γ i ≤ bivariate_degree r n
  · let γ' : Fin r → Fin (bivariate_degree r n + 1) := fun i => ⟨γ i, Nat.lt_succ_of_le (height_bound_scaled_monomial i)⟩
    have hγ : Finsupp.equivFunOnFinite.symm (fun i => (γ' i : ℕ)) = γ := by
      ext i; simp [γ']
    have h := congrFun h_loc_8730 γ'
    simp only [Matrix.mulVec, dotProduct, mv_polynomial_coefficient_matrix, Matrix.of_apply, Pi.zero_apply, hγ] at h
    rw [← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm]; rfl
  · push Not at height_bound_scaled_monomial
    obtain ⟨i, hi⟩ := height_bound_scaled_monomial
    exact Finset.sum_eq_zero fun c _ => by rw [basis_term_exponent_bound f j hn exists_weighted_homogeneous_monic_relation c γ i hi, mul_zero]

theorem polynomial_absolute_value_condition_2 : absolute_value_bound_condition_4 := by
  intro h_loc_13446 hKM h_loc_6968 F _ r n f a j hn exists_weighted_homogeneous_monic_relation exi_115 h_loc_2086
  have hcard : Fintype.card (Fin r → Fin (bivariate_degree r n + 1)) = right_coordinate_count r n := by
    simp [right_coordinate_count]
  obtain ⟨m, u, hm, hu, h_loc_8730, stable_subspace_of_commuting_span⟩ := hKM _ _ F (mv_polynomial_coefficient_matrix f j (succ_mul_pow_self r n) (bivariate_degree r n)) (h_loc_13446 r n hn)
  have hP : eval₂ (Polynomial.aeval (X j)).toRingHom f (polynomial_of_coefficient_grid u) = 0 := by
    rw [eval_eq_sum_basis_terms]; exact coefficient_system_vanishing f j hn exists_weighted_homogeneous_monic_relation u h_loc_8730
  obtain ⟨α, hα, scaled_root_bound⟩ := h_loc_6968 (Fin r) F f (X j) a (polynomial_of_coefficient_grid u) (polynomial_ne_zero_of_entries_ne_zero u hu) exi_115 h_loc_2086 hP
  refine ⟨(polynomial_of_coefficient_grid u).coeff α, hα, by simpa using scaled_root_bound, fun k => ?_⟩
  rcases coeff_eq_zero_or_entry_1 u α k with h | ⟨c, hc⟩
  · exact Or.inl h
  · rw [hc]
    rcases stable_subspace_of_commuting_span c with h | ⟨exists_complementary_rank_minor, exists_independent_test_columns, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, exists_complementary_rank_minor, exists_independent_test_columns, hcard ▸ hm, h⟩

end w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition
