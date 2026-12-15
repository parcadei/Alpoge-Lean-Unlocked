import P.BlockMatrixCommutatorEq_M17472
import P.ExistsAdjoinRootsField_M38328
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.ExistsRightInverseMinorBound_M99863

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.FieldMatrixSubspaces
open finite_scale_index finite_scale_index.L Matrix AckermannBounds_1 IntermediateField Module
open finite_scale_index.Top.U hiding WeightedIrreducibilityBounds
open finite_scale_index.W (aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
variable {F G : Sc} {R n m : ℕ} {D H : IsHypersurfacePresentation}

theorem prime_matrix_reduction_1 : arithmetic_valuation_hypothesis_1 := fun _ _ U ⟨_, f, _, ⟨_, _, p, _⟩, r, l, hr, add_le_mul_add_div, weighted_monomial_mem⟩ =>
  have := Fact.mk hr
  ⟨r, l, this, by omega, fun _ hy m => ⟨U, ⟨hy, f.1, m⟩, joint_observable_filtration.exi_138 (joint_observable_filtration.lie_structure_constants_of_mem hy) f p r weighted_monomial_mem⟩⟩
open MvPolynomial in
theorem dependent_of_analytic_membership (g : GradedFractionGenerators F) (un : intermediate_field_continuity_condition_3 F) (b : ContainsSpecialLinear_1 R) {T : ℕ} (l : m + 1 ≤ R) (t : T ≤ R) {z : ℂ} (h : z ∈ Top.AbsoluteValueExtension.evaluation_pair_mem_relation m T) : is_dependent_over_set (F (F R)) z := by
  obtain ⟨c, h⟩ := Set.mem_iUnion.1 h
  have u : ∀ k, Fintype.card Unit ≤ exists_uniform_valuation_bound_of_is_algebraic^[k] R := fun k => (blm_100 (k := 1) b).trans (le_iterate_bounded_step k R)
  have v : ∀ k, 2 ≤ exists_uniform_valuation_bound_of_is_algebraic^[k] R := fun k => (blm_100 b).trans (le_iterate_bounded_step k R)
  have i : ∀ {a : ℤ}, a.natAbs ≤ R → ZeroFreePolydisc R (C (a : ℂ) : MvPolynomial Unit ℂ) := fun p =>
    zero_free_polydisc_const (exists_int_eq_coordinate (by rw [Int.abs_eq_natAbs]; exact_mod_cast p) (blm_100 b))
  have p := monomial_sum_bound (s := Finset.univ) (((Finset.card_fin _).trans_le l).trans (le_iterate_bounded_step 20 R)) fun (x : Fin (m + 1)) _ =>
    zero_free_polydisc_mul_1 (u 12) (closed_projective_embedding_mono (i (a := (c x : ℕ)) ((c x).2.le.trans t)) (le_iterate_bounded_step 12 R)) (polynomial_bounds_prod (s := Finset.univ.erase x) (u 4)
      (Finset.card_erase_le.trans (((Finset.card_fin _).trans_le l).trans (le_iterate_bounded_step 4 R))) fun j _ =>
        monomial_sum_bound (s := Finset.univ) (f := ![X (), C ((-(j : ℕ) : ℤ) : ℂ)]) (v 0) fun a _ => by
          fin_cases a
          exacts [zero_free_polydisc_variable (blm_100 b) (), i (by have := j.2; omega)]) (v 12)
  generalize e : (∑ x : Fin (m + 1), _ : MvPolynomial Unit ℂ) = P at p
  replace e : ∀ y, eval y P = Polynomial.aeval (y ()) (Top.AbsoluteValueExtension.G fun i => c i) := fun y => by simp [← e, Top.AbsoluteValueExtension.aeval_interpolation_sum, sub_eq_add_neg]
  exact (un _ Unit (definable_vector_combination g b) (blm_100 (k := 1) (definable_vector_combination g b))).1 {P} (fun _ => z) (fun _ q => q ▸ closed_projective_embedding_mono p (graded_fraction_bound_2 g b (k := 24)))
    ((((Top.AbsoluteValueExtension.G fun i => c i).rootSet_finite ℂ).countable.preimage_of_injOn (f := fun y : Unit → ℂ => y ())
      fun _ _ _ _ t => _root_.funext fun _ => t).mono
      fun y q => show y () ∈ _ from (Polynomial.mem_rootSet_of_ne (Polynomial.mem_rootSet.1 h).1).2 ((e y).symm.trans (q P rfl))) (fun _ q => q ▸ (e _).trans (Polynomial.mem_rootSet.1 h).2) ()
theorem exi_138 (h : domain_vector_condition F G) (un : intermediate_field_continuity_condition_3 F) : eventual_linear_change_height_criterion G := fun R s n b l c => by
  have k : s.sup (fun E => finrank ℚ E) ≤ A 1 R := Finset.sup_le fun E m => by
    have e : adjoin ℚ {z ∈ E | is_dependent_over_set R z} = E := le_antisymm (adjoin_le_iff.2 fun _ a => a.1) (c E m).2
    obtain ⟨-, -, _, -, -, -, -, q⟩ := K.box_parametrization_principle.exists_bounded_conjugate_fields R {z ∈ E | is_dependent_over_set R z} b fun _ a => a.2
    rw [e] at q
    have := (c E m).1.1
    exact (@q {}).1
  obtain ⟨r, p, r1, r2⟩ := Nat.exists_prime_lt_and_le_two_mul (n * n + n * s.sup (fun E => finrank ℚ E) + 4) (by omega)
  have power_growth_estimate_of_le_pow : n * n ≤ A 2 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b (NumberFieldPolynomials_5.polynomial_sum_range_bound l) (NumberFieldPolynomials_5.polynomial_sum_range_bound l)
  replace r2 : r ≤ A 5 R := r2.trans (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by decide)) (NumberFieldPolynomials_5.ad b (NumberFieldPolynomials_5.ad b power_growth_estimate_of_le_pow (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b (NumberFieldPolynomials_5.polynomial_sum_range_bound l) k)) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by decide))))
  replace power_growth_estimate_of_le_pow := NumberFieldPolynomials_5.ad b power_growth_estimate_of_le_pow (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by decide : 1 ≤ _))
  obtain ⟨E, e, a1, a2, a3, le_one_sub_inv_mul⟩ := Top.AbsoluteValueExtension.exists_adjoin_roots_field s n (fun E m => (c E m).1) r1.le p
  refine ⟨r, (NumberFieldPolynomials_5.up r2).trans (h.hierarchy_le_of_domain_vector R), E, p, a1, a2, e.le.trans (adjoin_le_iff.2 fun z q => ?_), a3, le_one_sub_inv_mul⟩
  have map_zeta_ratio_inv_action : z ∈ E := e.ge (subset_adjoin _ _ q)
  rcases q with (q | q) | q
  · exact subset_adjoin _ _ ⟨map_zeta_ratio_inv_action, is_dependent_over_set_mono_1 (dependent_of_analytic_membership h.1 un (definable_vector_combination h.1 b) (power_growth_estimate_of_le_pow.trans (graded_fraction_bound_1 h.1 R)) ((NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic b r2 (NumberFieldPolynomials_5.up power_growth_estimate_of_le_pow)).trans (graded_fraction_bound_1 h.1 R)) q) (h.valuation_le_aeval_pow R 3)⟩
  · refine subset_adjoin _ _ ⟨map_zeta_ratio_inv_action, is_dependent_over_set_mono_1 (R := 4 * r) ⟨Polynomial.X ^ (4 * r) - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by omega) 1,
      Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, by simpa using (Polynomial.mem_rootSet.1 q).2⟩
      ((NumberFieldPolynomials_5.up (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by decide)) r2)).trans (h.hierarchy_le_of_domain_vector R))⟩
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]
    split_ifs <;> omega
  · obtain ⟨E', q⟩ := Set.mem_iUnion.1 q
    exact adjoin.mono ℚ {z ∈ E'.1 | is_dependent_over_set R z} {z ∈ E | is_dependent_over_set (G R) z} (fun _ a => ⟨(le_one_sub_inv_mul _ E'.2).1 a.1, is_dependent_over_set_mono_1 a.2 (h.valuation_le_aeval_pow R 0)⟩) ((c _ E'.2).2 q)

end PolynomialMethods.prime_finset_condition_6.FieldMatrixSubspaces
