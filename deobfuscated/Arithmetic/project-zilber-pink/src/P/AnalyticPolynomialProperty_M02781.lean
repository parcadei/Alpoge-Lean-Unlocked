import P.FinrankAdjoinLeCardOfGaloisLabels_M47853
import P.ProjectiveGeneratorsTrdegBound_M10868
import P.ArithmeticValuationConditionHolds_M06449

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.PolynomialMatrix
open MvPolynomial AckermannBounds_1
open scoped Classical

theorem proj : integrability_condition := fun s ζ F R o b r l Q q p p' h => by
  have u : 2 * R + 2 ≤ F^[0 + 1] R := o.ackermann_iterate_bound (j := 1) b (le_trans (by nlinarith) (reduced_gram_coordinate_bound R))
  have z := q.lie_functional_bound_iterate o (k := 0) (R' := R) (by omega) (by rw [Fintype.card_option, Fintype.card_fin]; omega)
  have w : ∀ x ≤ exists_uniform_valuation_bound_of_is_algebraic^[3] (exists_uniform_valuation_bound_of_is_algebraic^[3] (F^[0 + 1] R)), x ≤ F^[2] R := fun x a =>
    o.ackermann_iterate_bound (j := 3 + 3) (k := 1) b (a.trans (Function.iterate_add_apply exists_uniform_valuation_bound_of_is_algebraic 3 3 _).ge)
  have v := u.trans (le_iterate_bounded_step 3 _)
  generalize exists_uniform_valuation_bound_of_is_algebraic^[3] (F^[0 + 1] R) = L at z w v
  replace w : ∀ x ≤ exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic L)), x ≤ F^[2] R := w
  have map_zeta_ratio_inv_action := fun i => (z.eval_two_relation_of_algebraic_coefficients i).mono le_rfl (translated_subobject_le L)
  have determinant_product_equations_of_fintype := fun i => ((z.bounded_of_pderiv_relations none).eval_two_relation_of_algebraic_coefficients i).mono le_rfl (mat_101 le_rfl (show R ≤ L by omega))
  have d : (exi_113 Q p).degree = (exi_113 Q p').degree := congrArg Finset.max (Finset.ext fun i => by
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff, coeff_specialize_option, coeff_specialize_option, Ne, Ne,
      h _ ((map_zeta_ratio_inv_action i).residue_factors_through_zmod (o.le 2 R) (w _ ((translated_subobject_le _).trans (translated_subobject_le _))))])
  have n : exi_113 Q p = 0 ↔ exi_113 Q p' = 0 := by rw [← Polynomial.degree_eq_bot, d, Polynomial.degree_eq_bot]
  refine ⟨d, ?_⟩
  by_cases n0 : exi_113 Q p = 0
  · rw [n0, n.1 n0]
  have key : ∀ x y : V r, (∀ P, complex_polynomial_condition_2 ζ (F^[2] R) P → eval x P = 0 → eval y P = 0) → exi_113 Q x ≠ 0 → exi_113 Q y ≠ 0 →
      ∀ k ≤ R, (exi_113 Q x).roots.toFinset.card ≤ k → (exi_113 Q y).roots.toFinset.card ≤ k := fun x y h n n' k a => by
    have e := derivative_specialization_eq_pderiv Q
    have c : Fintype.card (Fin (k + 1) ⊕ Fin (k + 1)) ≤ exists_uniform_valuation_bound_of_is_algebraic L := le_trans (by rw [Fintype.card_sum, Fintype.card_fin]; omega) (translated_subobject_le L)
    simp only [matrix_group_data_comparison] at e n n' ⊢
    exact exists_quartic_duplication_matrix (lie_functional_bound ζ R (exists_uniform_valuation_bound_of_is_algebraic L)) .exists_bounded_local_ideal_expansion map_zeta_ratio_inv_action determinant_product_equations_of_fintype (e x) (e y) (fun M m => h _ ((lie_functional_bound.det m).residue_factors_through_zmod
      (w _ ((mat_101 c (le_trans (by omega) (translated_subobject_le L))).trans (translated_subobject_le _)))
      (w _ (mat_101 ((Nat.factorial_le c).trans (is_unit_factorial_of_le_1 _)) (pow_le_span_bounded_monomials (by omega) (by omega)))))) n n'
  have g : ∀ x : V r, (exi_113 Q x).roots.toFinset.card ≤ R := fun x =>
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ((nat_degree_specialize_le_total_degree Q x).trans q.finrank_adjoin_le_card_of_galois_labels))
  exact le_antisymm (key p' p (fun P a => (h P a).2) (mt n.2 n0) n0 _ (g _) le_rfl) (key p p' (fun P a => (h P a).1) n0 (mt n.2 n0) _ (g _) le_rfl)

theorem analytic_polynomial_condition_60 : exists_graded_generator_bounds := fun s ζ => by
  have : ∀ R : ℕ, ∃ c : ℕ, ∀ P : MvPolynomial (Fin s) ℤ, PolynomialExpressionBound R P → ‖aeval ζ P‖⁻¹ ≤ c := fun R => by
    obtain ⟨S, -, h⟩ := exists_finset_bounded_polynomials_3 (ζ := ζ) (κ := Empty) (R := R) (R' := R + s + 65536) le_add_self (by omega) (by rw [Fintype.card_empty]; omega)
    refine ⟨S.sup fun Q => ⌈‖Q.coeff 0‖⁻¹⌉₊, fun P p => Nat.ceil_le.1 ?_⟩
    simpa only [coeff_zero_C] using Finset.le_sup (f := fun Q : MvPolynomial Empty ℂ => ⌈‖Q.coeff 0‖⁻¹⌉₊) ((h (C (aeval ζ P))).2
      (complex_polynomial_condition_2.polynomial_bound_of_coefficients (d := 0) (totalDegree_C _).le fun w _ => ⟨P, p, by rw [Subsingleton.elim w 0, coeff_zero_C]⟩))
  choose c h using this
  refine ⟨fun t => A 9 t + (s + ⌈‖ζ‖⌉₊ + ∑ i ∈ Finset.range (t + 1), c i), ⟨fun x y l => add_le_add ((ack_mono_right 6).iterate 9 l)
    (add_le_add le_rfl (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega)))), fun _ => le_self_add⟩,
    ⟨(le_self_add.trans le_self_add).trans le_add_self, fun i => (norm_le_pi_norm ζ i).trans
      (Nat.ceil_le.1 ((le_add_self.trans le_self_add).trans le_add_self))⟩, fun t P p z => ?_⟩
  exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 z)).1 ((h t P p).trans (Nat.cast_le.2
    (((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ t)).trans le_add_self).trans le_add_self)))

theorem analytic_polynomial_property_5 : analytic_polynomial_bound_condition := fun s ζ R b l a => by
  have g : ∀ t x, x ≤ exists_uniform_valuation_bound_of_is_algebraic^[28] (t + R) → ((x : ℝ) + 1) ≤ (A 10 (t + R) : ℕ) := fun t x h => by
    have := special_linear_small_rank (k := 28 + 1) (R := t + R) (le_trans b le_add_self)
    rw [Function.iterate_succ_apply'] at this
    exact_mod_cast NumberFieldPolynomials_5.up (((show x + 1 ≤ (x + 2) * (x + 2) by nlinarith).trans ((reduced_gram_coordinate_bound x).trans (transform_le_transform_iff h))).trans this) (by decide)
  refine ⟨⟨fun x y h => (ack_mono_right 6).iterate 10 (Nat.add_le_add_right h R),
    fun t => NumberFieldPolynomials_5.up (j := 9) ((ack_mono_right 6).iterate 9 le_self_add) (by decide)⟩,
    ⟨NumberFieldPolynomials_5.polynomial_sum_range_bound (l.trans le_add_self), fun i => (K.ValuedSubfields_1.arithmetic_valuation_condition_holds R _ (a i)).1.trans (g 0 R (le_add_self.trans (le_iterate_bounded_step _ _)))⟩, fun t P p z => ?_⟩
  have b' : 2 ≤ t + R := by unfold ContainsSpecialLinear_1 at b; omega
  have q := (zero_free_polydisc_bind_1 (σ := Empty) (R := t + R) (f := fun i => C (ζ i)) (T := map (Int.castRingHom ℂ) P) (by simp)
    (by rw [Fintype.card_fin]; omega) b' (fun i => zero_free_polydisc_const (is_dependent_over_set_mono_1 (a i) le_add_self))
    ⟨(Finset.sup_mono (support_map_subset _ P)).trans (p.1.trans le_self_add), fun m => by
      rw [coeff_map]; exact exists_int_eq_coordinate ((p.2 m).trans (by push_cast; omega)) (by omega)⟩).2 0
  have e : bind₁ (fun i => C (ζ i)) (map (Int.castRingHom ℂ) P) = (C (aeval ζ P) : MvPolynomial Empty ℂ) := by
    clear p z q
    induction P using MvPolynomial.induction_on <;> simp [*]
  rw [e, coeff_zero_C] at q
  exact ((K.ValuedSubfields_1.arithmetic_valuation_condition_holds _ _ q).2.1 z).trans (mul_le_mul_of_nonneg_right (g t _ le_rfl) (norm_nonneg _))

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.PolynomialMatrix
