import P.NormPairingLeOfOrthogonal_M05099
import P.LeExpandedBoundOfLevelLe_M09462
import P.ArithmeticValuationConditionHolds_M06449
import P.FieldRangeLeOfRatiosGenerate_M63766
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.NormKroneckerEqMul_M76228

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PolynomialMethods.analytic_germ_over
open MvPolynomial Matrix NumberFieldPolynomials_5 K K.ValuedSubfields_1
open AckermannBounds_1 (is_dependent_over_set_mono_1 exists_int_eq_coordinate zero_is_dependent dependent_sum_of_card_le_1 dependent_finset_prod_1 dependent_mul closed_projective_embedding_mono polynomial_bounds_prod support_card_and_exponents_le)
open scoped Classical
variable {σ κ : Type} [Fintype σ] [Fintype κ] {R j k : ℕ}

theorem is_term_of_coordinate_selection (b : ContainsSpecialLinear_1 R) (h : k ≤ 16384 := by omega) : AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic^[k] (A j R) ≤ A (j + 1) R := (AckermannBounds_1.special_linear_small_rank (exi_138 b) h).trans_eq iterate_bound_succ.symm
omit [Fintype σ] in
theorem expression_bound_iff_zero_free (b : ContainsSpecialLinear_1 R) {P : MvPolynomial σ ℤ} : PolynomialExpressionBound R P ↔ ZeroFreePolydisc R P := and_congr_right' (forall_congr' fun m =>
  ⟨fun h => exists_int_eq_coordinate (K := ℤ) h (le_trans (by norm_num) b), fun h =>
    ((arithmetic_valuation_condition_holds R _ (dependent_map (Int.castRingHom ℂ) h)).2.2.2.2.2.2 (P.coeff m) (Rat.cast_intCast _).symm).2⟩)
theorem lie_102 (b : ContainsSpecialLinear_1 R) (n : Fintype.card σ ≤ R) {S : Set (MvPolynomial σ ℤ)} (h : ∀ P ∈ S, PolynomialExpressionBound R P) : Finite S ∧ Nat.card S ≤ A 3 R := by
  have i : Function.Injective fun (P : S) (u : σ → Fin (R + 1)) => (⟨P.1.coeff (Finsupp.equivFunOnFinite.symm fun i => u i),
      Finset.mem_Icc.2 (abs_le.1 ((h P P.2).2 _))⟩ : Finset.Icc (-R : ℤ) R) := fun P Q e => Subtype.ext (MvPolynomial.ext _ _ fun m => by
    by_cases c : ∀ i, m i < R + 1
    · simpa using congrFun e fun i => ⟨m i, c i⟩
    have : ∀ P : S, P.1.coeff m = 0 := fun P => notMem_support_iff.1 fun q => c fun i => Nat.lt_succ_of_le
      ((monomial_le_degreeOf i q).trans ((degreeOf_le_totalDegree _ _).trans (h P P.2).1))
    rw [this, this])
  refine ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  have o : R + 1 ≤ A 1 R := ad b (j := 0) le_rfl (algebraic_relation_of_cofinite_specializations b (a := 1) (by norm_num))
  exact exists_uniform_valuation_bound_of_is_algebraic b (.trans (by omega) (ad b o (polynomial_sum_range_bound le_rfl))) (exists_uniform_valuation_bound_of_is_algebraic b o (polynomial_sum_range_bound n))
omit [Fintype σ] in
theorem polynomial_expression_bound_map_of_monomials (mem_span_bounded_kernel_vectors : power_series_evaluation_valuation_condition) (b : ContainsSpecialLinear_1 R) (n : Fintype.card κ ≤ R) {v : κ → MvPolynomial σ ℚ} (h : ∀ t m, is_dependent_over_set R ((v t).coeff m)) {x : κ → ℚ}
    (e : ∑ t, x t • v t = 0) {t₀ : κ} (z : x t₀ ≠ 0) : ∃ y : κ → ℤ, (∀ t, |y t| ≤ A 1 R) ∧ y t₀ < 0 ∧ ∑ t, (y t : ℚ) • v t = 0 := by
  have i : ∀ x : κ → ℚ, (∀ l ∈ Set.range fun m t => ((v t).coeff m : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔ ∑ t, x t • v t = 0 := fun x => by
    rw [Set.forall_mem_range, MvPolynomial.ext_iff]
    refine forall_congr' fun m => ?_
    simp only [dotProduct, coeff_sum, coeff_smul, smul_eq_mul, show (0 : MvPolynomial σ ℚ).coeff m = 0 from rfl, mul_comm (x _)]
    norm_cast
  obtain ⟨y, ⟨mixed_anticommutator_eq_scaled_delta, y2⟩, h_le_4472⟩ := (mem_span_bounded_kernel_vectors κ R _ b n (by rintro _ ⟨m, rfl⟩ j; exact dependent_map (Rat.castHom ℂ) (h j.1 m))).2 (X t₀)
    ((totalDegree_X t₀).trans_le (le_trans (by norm_num) b)) ⟨x, (i x).2 e, by simpa using z⟩
  obtain ⟨y, rfl⟩ : ∃ w : κ → ℤ, y = fun t => (w t : ℚ) := ⟨_, funext fun t => (Rat.coe_int_num_of_den_eq_one (y2 t).1).symm⟩
  replace y2 : ∀ t, |y t| ≤ A 1 R := fun t => by exact_mod_cast (show |(y t : ℚ)| ≤ A 1 R from (y2 t).2)
  obtain c | c := lt_or_gt_of_ne (show y t₀ ≠ 0 by simpa using h_le_4472)
  exacts [⟨y, y2, c, (i _).1 mixed_anticommutator_eq_scaled_delta⟩, ⟨-y, by simpa using y2, neg_neg_of_pos c, by simpa using (i _).1 mixed_anticommutator_eq_scaled_delta⟩]
theorem bounded_polynomial_vanishing_consequence (mem_span_bounded_kernel_vectors : power_series_evaluation_valuation_condition) (B : ContainsSpecialLinear_1 R) (n : Fintype.card σ ≤ R) (n' : Fintype.card κ ≤ R) {f : κ → MvPolynomial σ ℤ} {b : MvPolynomial σ ℤ}
    (h : ∀ i, PolynomialExpressionBound R (f i)) (h' : PolynomialExpressionBound R b) (v : ∀ x : σ → ℂ, (∀ i, aeval x (f i) = 0) → aeval x b = 0) : ∃ N e : ℕ, 0 < N ∧ N ≤ A 8 R ∧ e ≤ A 8 R ∧
      ∃ c : κ → MvPolynomial σ ℤ, (∀ i, PolynomialExpressionBound (A 8 R) (c i)) ∧ N * b ^ e = ∑ i, c i * f i := by
  have o : ∀ {j}, 1 ≤ A j R := algebraic_relation_of_cofinite_specializations B (by norm_num)
  let q : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ := map (algebraMap ℤ ℚ)
  have real_coordinate : Function.Injective q := map_injective _ Int.cast_injective
  have qs : ∀ P, PolynomialExpressionBound R P → ZeroFreePolydisc R (q P) := fun P s => ⟨(Finset.sup_mono (support_map_subset _ _)).trans s.1, fun m =>
    (congrArg (is_dependent_over_set R) (coeff_map (algebraMap ℤ ℚ) P m)).mpr (dependent_map (algebraMap ℤ ℚ) (((expression_bound_iff_zero_free B).1 s).2 m))⟩
  obtain rfl | z := eq_or_ne b 0
  · exact ⟨1, 1, one_pos, o, o, 0, fun _ => ⟨by simp, by simp⟩, by simp⟩
  have r : R + 1 ≤ A 1 R := ad B (j := 0) le_rfl o
  obtain ⟨c, c1, c2⟩ := bounded_ideal_membership_certificate (k := A 2 R) (f := fun i => q (f i)) n ((map_ne_zero_iff q real_coordinate).2 z) (fun i => (qs _ (h i)).1) (qs b h').1
    (fun x m => (aeval_map_algebraMap ℚ x b).trans (v x fun i => (aeval_map_algebraMap ℚ x _).symm.trans (m i))) fun M d x s =>
      ((lattice_hermite_polynomial.regular_matrix_degree_bound (M := M) (b := A 2 R) (algebraic_relation_of_cofinite_specializations B (j := 1) (by norm_num)) (Fintype.card_option.trans_le ((Nat.succ_le_succ n).trans r))
        (lattice_hermite_polynomial.regular_function_field_of_card_le (Fintype.card_unit.trans_le o) _) (fun i j => (d i j).trans r) ((ack_mono_left _ (by norm_num : 5 ≤ 6)).trans_eq iterate_bound_succ.symm)).2 x 0
          fun i => by rw [s]; simp).imp fun y a => ⟨a.1, fun j => (a.2 j).trans_eq (mul_one _)⟩
  have u : R * A 2 R ≤ A 3 R := exists_bounded_conjugate_cocharacter B (polynomial_sum_range_bound le_rfl) le_rfl
  replace c1 : ∀ i, (c i).totalDegree ≤ A 4 R := fun i => (c1 i).trans (ad B u u)
  have h_loc_20248 : ∀ i, (c i).support.card ≤ A 5 R := fun i => (support_card_and_exponents_le (polynomial_sum_range_bound n) (c1 i)).trans (is_term_of_coordinate_selection (k := 1) B)
  have h_loc_7277 : ∑ i, (c i).support.card ≤ A 6 R := (Finset.sum_le_card_nsmul _ _ _ fun i _ => h_loc_20248 i).trans (exists_bounded_conjugate_cocharacter B (polynomial_sum_range_bound n') le_rfl)
  have triple_sub_one_mul_eq_zero : ZeroFreePolydisc (A 3 R) (q b ^ A 2 R) := by
    have := polynomial_bounds_prod (R := A 2 R) (s := .range (A 2 R)) (f := fun _ => q b) (polynomial_sum_range_bound n) (Finset.card_range _).le fun _ _ => closed_projective_embedding_mono (qs b h') (polynomial_sum_range_bound le_rfl)
    rw [Finset.prod_const, Finset.card_range] at this
    exact closed_projective_embedding_mono this (is_term_of_coordinate_selection B)
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := polynomial_expression_bound_map_of_monomials (κ := Option (Σ i, (c i).support)) (R := A 7 R) mem_span_bounded_kernel_vectors (exi_138 B) (by
      simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_coe]; exact ad B h_loc_7277 o)
    (v := fun t => t.elim (q b ^ A 2 R) fun t => monomial t.2.1 1 * q (f t.1)) (x := fun t => t.elim (-1) fun t => (c t.1).coeff t.2) (t₀ := none) (by
      rintro (_ | t) m
      · exact is_dependent_over_set_mono_1 (triple_sub_one_mul_eq_zero.2 m) (up le_rfl)
      · rw [Option.elim_some, coeff_monomial_mul', one_mul]
        split_ifs; exacts [is_dependent_over_set_mono_1 ((qs _ (h _)).2 _) (polynomial_sum_range_bound le_rfl), zero_is_dependent o]) ((scaled_ratio_mem_valuation_subring _ (fun i => q (f i)) _ _).trans (by
      rw [c2, Option.elim_none, neg_one_smul, neg_add_eq_zero]
      exact Finset.sum_congr rfl fun i _ => congrArg (· * _) ((c i).as_sum.trans (Finset.sum_coe_sort _ _).symm))) (neg_ne_zero.2 one_ne_zero)
  replace mixed_anticommutator_eq_scaled_delta : ∀ t, |y t| ≤ A 8 R := fun t => (mixed_anticommutator_eq_scaled_delta t).trans_eq (congrArg _ iterate_bound_add)
  replace h_le_4472 := (scaled_ratio_mem_valuation_subring _ (fun i => q (f i)) _ fun t => (y t : ℚ)).symm.trans h_le_4472
  refine ⟨(y none).natAbs, A 2 R, Int.natAbs_pos.2 y2.ne, Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (mixed_anticommutator_eq_scaled_delta none)), up le_rfl,
    fun i => ∑ m : (c i).support, monomial m.1 (y (some ⟨i, m⟩)), fun i => ⟨totalDegree_finsetSum_le fun m _ =>
      (totalDegree_monomial_le _ _).trans ((le_totalDegree m.2).trans (up (c1 i))), arithmetic_descent_of_local_bounds fun _ => mixed_anticommutator_eq_scaled_delta _⟩, real_coordinate ?_⟩
  rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos y2.le, map_mul, map_intCast, map_pow, ← zsmul_eq_mul, neg_smul, ← Int.cast_smul_eq_zsmul ℚ,
    neg_eq_of_add_eq_zero_right h_le_4472]
  simp only [q, map_sum, map_mul, map_monomial, eq_intCast]
theorem double_variable_polynomial_bound (b : ContainsSpecialLinear_1 R) (n : Fintype.card σ ≤ R) {P : MvPolynomial σ ℤ} (h : PolynomialExpressionBound R P) :
    PolynomialExpressionBound (A 5 R) (rename (Sum.inl : σ → σ ⊕ σ) P) ∧ PolynomialExpressionBound (A 5 R) (double_variable_polynomial P) := by
  have o : ∀ {j}, 2 ≤ A j R := algebraic_relation_of_cofinite_specializations b (by norm_num)
  have n' : Fintype.card (σ ⊕ σ) ≤ A 3 R := up (Fintype.card_sum.trans_le (ad b (j := 0) n n))
  have : ∀ i, ZeroFreePolydisc (A 3 R) (pderiv i P) := fun i => by
    rw [P.as_sum, map_sum]
    refine closed_projective_embedding_mono (AckermannBounds_1.monomial_sum_bound (R := A 2 R) (up ((support_card_and_exponents_le n h.1).trans (is_term_of_coordinate_selection (j := 0) (k := 1) b))) fun m q => (expression_bound_iff_zero_free (exi_138 b)).1 ?_) (is_term_of_coordinate_selection b)
    have l := (le_totalDegree q).trans h.1
    rw [pderiv_monomial]
    refine ⟨(totalDegree_monomial_le _ _).trans (polynomial_sum_range_bound ((Finsupp.degree_mono tsub_le_self).trans l)), fun a => ?_⟩
    rw [coeff_monomial]
    split_ifs
    · rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul (h.2 m) (Int.ofNat_le.2 ((Finsupp.le_degree i m).trans l)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
        ((Nat.cast_mul R R).ge.trans (Int.ofNat_le.2 (exists_bounded_conjugate_cocharacter b (j := 1) (polynomial_sum_range_bound le_rfl) (polynomial_sum_range_bound le_rfl))))
    · simp
  exact ⟨(expression_bound_iff_zero_free (exi_138 b)).2 (closed_projective_embedding_mono (AckermannBounds_1.zero_free_polydisc_rename Sum.inl_injective ((expression_bound_iff_zero_free b).1 h)) (polynomial_sum_range_bound le_rfl)), (expression_bound_iff_zero_free (exi_138 b)).2 (closed_projective_embedding_mono
    (AckermannBounds_1.monomial_sum_bound (R := A 4 R) (polynomial_sum_range_bound n) fun i _ => closed_projective_embedding_mono (AckermannBounds_1.zero_free_polydisc_mul_1 n' (AckermannBounds_1.zero_free_polydisc_rename Sum.inl_injective (this i)) (AckermannBounds_1.zero_free_polydisc_variable (one_le_two.trans o) _) o)
      (is_term_of_coordinate_selection b)) (is_term_of_coordinate_selection b))⟩

end PolynomialMethods.analytic_germ_over
