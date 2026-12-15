import P.Core_M92971
import P.ContDiffAtSmulFderivApply_M99259
import P.ExistsPrimeLeOfDerivativeDetNotMem_M53140
set_option autoImplicit false

open MvPolynomial IntermediateField ValuedFieldExtensions_6 E291425 FieldCoordinates_2 IntegralPolynomials.EffectiveForm_1
open Fintype (card)
open scoped Classical
noncomputable section
namespace IntegralPolynomialRelations_3.K
namespace ideal_degree_condition
variable {σ τ : Type} {g : ℕ}
theorem zero_free_polydisc_mul_variable {P : MvPolynomial σ base_field} (h : ZeroFreePolydisc g P) (o : 1 ≤ g) (i : σ) : ZeroFreePolydisc (g + 1) (X i * P) :=
  ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X]; have := h.1; omega), fun m => by
    rw [coeff_X_mul']
    split_ifs
    exacts [(h.2 _).mono g.le_succ, normalized_weight_zero (by omega)]⟩
theorem exists_exponential_counting_parameters (g : ℕ) : (g + 1) * (g + 1) ^ g + (g + g + 9) ≤ U 1 g :=
  have x : ∀ {j}, ArithmeticPolynomials_5.Le j (ArithmeticPolynomials_5.T 0 (U 0 g)) g := .measure_singleton_eq_zero ((le_upper_bound 0 g).trans (ArithmeticPolynomials_5.le_iterate 0 _))
  mul_le_succ_bound 0 5 (.add (.mul (.add x .exists_exponential_counting_parameters) (.pow (.add x .exists_exponential_counting_parameters) x)) (.add (.add x x) .exists_exponential_counting_parameters))

theorem clear_denominators_of_polynomial_relation (cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis) (h_arg_4023 : valuation_tuple_number_field_condition_1) (exi_138 : eventual_linear_change_height_criterion) [Fintype σ] [Fintype τ] (a : card σ ≤ g) (b : card τ ≤ g) (H : σ → MvPolynomial τ base_field)
    (d : ∀ l, (H l).totalDegree ≤ g) (p : Ideal (MvPolynomial τ base_field)) [p.IsPrime] (hH : ∀ l, H l ∈ p)
    (m768693 : ∀ p' : Ideal (MvPolynomial τ base_field), p'.IsPrime → (∀ l, H l ∈ p') → p' ≤ p → p ≤ p') : bounded_ideal_complexity (U 11 g) p := by
  obtain ⟨K, _, _, cl, -, -, un, -⟩ := exi_138 base_field base_field
  obtain ⟨q, hq, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := lift K H p hH m768693
  have n := exists_exponential_counting_parameters g
  have s : ∀ l, card (H l).support ≤ (g + 1) ^ g := fun l =>
    (Fintype.card_coe _).trans_le ((support_card_and_exponents_le (d l)).trans (Nat.pow_le_pow_right g.succ_pos b))
  have c : card (Σ l, (H l).support) ≤ g * (g + 1) ^ g := Fintype.card_sigma.trans_le
    ((Finset.sum_le_card_nsmul _ _ _ fun l _ => s l).trans (Nat.mul_le_mul_right _ a))
  rw [add_one_mul] at n
  have u : U 1 g ≤ U 1 (U 1 g) := le_upper_bound _ _
  have zero_free_polydisc_iff_ring_bifiltration : ∀ l, ZeroFreePolydisc (U 1 (U 1 g)) (gen H l) := fun l =>
    ((cont_diff_and_polynomial_of_linear_generators K ((Σ l, (H l).support) ⊕ τ) (H l).support (U 1 g) (by have := s l; rw [Fintype.card_sum]; omega)).2.1 _ fun m =>
      (zero_free_polydisc_mul_variable ((zero_free_polydisc_monomial_1 (g := g + 2) (by omega) (normalized_weight_one (by omega)) (((le_totalDegree m.2).trans (d l)).trans (by omega))).exists_polynomial_lift_with_support (by omega)
        Sum.inr_injective) (by omega) _).mono (by omega)).1
  have k := (h_arg_4023 K τ (Σ l, (H l).support) (U 1 (U 1 g)) (by omega) cl).1 {w | ∀ l, aeval w (gen H l) = 0}
    (fun u => algebraMap base_field K ((H u.1).coeff u.2)) un fun z z' e h l => (e _ (zero_free_polydisc_iff_ring_bifiltration l)).1 (h l)
  simp only [Set.mem_setOf_eq, aeval_generic_polynomial] at k
  have e := (k.2 q (.inr hq)).1
  refine le_antisymm (fun P m => exists_prime_le_of_derivative_det_not_mem (Ideal.span {P ∈ p | P.totalDegree ≤ U 11 g}) (fun f h μ => Ideal.subset_span ⟨definable_formula_exists_arrays f h.1 μ, ?_⟩)
    (e.le (bracket_quadratic_form_le P m))) (Ideal.span_le.2 fun _ h => h.1)
  exact ((total_degree_map_coefficients_le μ f).trans h.2).trans (period_block_projection (period_block_projection (c := 2) le_rfl))
end ideal_degree_condition
open ideal_degree_condition
theorem algebra_condition_of_polynomial_bound (cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis) (cmp : general_type_finite_sup_condition) (h_arg_4023 : valuation_tuple_number_field_condition_1) (h_arg_10645 : number_field_place_condition_2) (exi_138 : eventual_linear_change_height_criterion) : independent_tuple_expression_bounds := fun K σ κ _ _ _ _ g c a y i => by
  have n := (Nat.le_add_left _ _).trans (exists_exponential_counting_parameters g)
  have c' : card (κ ⊕ σ) ≤ g := by rw [Fintype.card_sum]; omega
  have : (eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim y a)).IsPrime := RingHom.ker_isPrime _
  refine ⟨fun h => ?_, fun h => ?_, fun h r l m => ?_⟩
  · choose H H0 finite_feature_condition lattice_hermite_polynomial using fun l => (h l).2
    obtain ⟨L, _, _, -, _, _, -, gp⟩ := exi_138 base_field K
    have ev : ∀ f, aeval (algebraMap K L ∘ Sum.elim y a) f = 0 ↔ aeval (Sum.elim y a) f = (0 : K) := fun f : MvPolynomial (κ ⊕ σ) base_field => by
      rw [show aeval (algebraMap K L ∘ Sum.elim y a) f = algebraMap K L (aeval (Sum.elim y a) f) from aeval_algebraMap_apply L _ f, map_eq_zero]
    have zero_free_polydisc_iff_ring_bifiltration : ∀ l, ZeroFreePolydisc (U 1 g) (rename (e721402 l) (map (algebraMap ℤ base_field) (H l))) := fun l =>
      (((cont_diff_and_polynomial_of_linear_generators K (Option κ) Empty (g + 1) (by simp; omega)).2.2.1 _ (normalized_inverse_mono g.le_succ (finite_feature_condition l))).mono (by omega)).exists_polynomial_lift_with_support (by omega) (coefficient_embedding_variable l)
    obtain ⟨p, pp, s, le, hp⟩ := cmp L (κ ⊕ σ) Empty (U 1 g) (by rw [Fintype.card_empty]; omega)
      {w | ∀ l, aeval w (rename (e721402 l) (map (algebraMap ℤ base_field) (H l))) = 0} (algebraMap K L ∘ Sum.elim y a)
      (fun z z' e h l => (e _ (zero_free_polydisc_iff_ring_bifiltration l)).1 (h l)) fun l => (ev _).2 ((aeval_rename_option _ l _).trans ((aeval_map_algebraMap base_field _ _).trans (lattice_hermite_polynomial l)))
    obtain ⟨z, rfl⟩ := (gp _).1 p pp
    have e : eval_eq_zero_of_mapped_theta_vanishing base_field z = eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim y a) := le_antisymm (fun f m => (ev f).1 (le m)) (ideal_degree_condition.min (z := Sum.elim y a) i
      (H := fun l => map (algebraMap ℤ base_field) (H l))
      (fun l e => H0 l (map_injective _ (algebraMap ℤ base_field).injective_int (e.trans (map_zero _).symm))) (eval_eq_zero_of_mapped_theta_vanishing base_field z) (hp z (BoundedCentralizerWitness.self z))
      fun f m => (ev f).1 (le m))
    have u : U 1 g ≤ U 20 (U 1 g) := le_upper_bound _ _
    exact ((h_arg_10645 K (κ ⊕ σ) σ (U 20 (U 1 g)) (by omega)).1 (Sum.elim y a) a ⟨by omega, e ▸ s⟩
      fun l => quadratic_form_at_coordinate (Sum.elim y a) (by omega) (.inr l)).mono (period_block_projection (period_block_projection (c := 21) le_rfl))
  · choose H H0 centralizes_rational_vector lattice_hermite_polynomial using h
    have u : U 1 g ≤ U 11 g := root_submonoid_le
    exact ((h_arg_10645 K (κ ⊕ σ) σ (U 11 g) (by omega)).2.2.2.1 (Sum.elim y a) .inr (clear_denominators_of_polynomial_relation cont_diff_and_polynomial_of_linear_generators h_arg_4023 exi_138 (by omega) c' (fun l => rename (e721402 l) (H l))
      (fun l => (totalDegree_rename_le _ _).trans (centralizes_rational_vector l)) _ (fun l => (aeval_rename_option _ l _).trans (lattice_hermite_polynomial l))
        fun p _ hH le => ideal_degree_condition.min (z := Sum.elim y a) i H0 p hH le)).mono (period_block_projection le_rfl)
  · have s := (h_arg_10645 K σ (Option κ) (U 1 g) (by rw [Fintype.card_option]; omega)).1 a (fun o => o.elim (a l) y) (h.mono (by omega)) (by
      rintro (_ | t)
      · exact quadratic_form_at_coordinate a (by omega) l
      · obtain ⟨j, e⟩ := r ⟨t, rfl⟩
        have := quadratic_form_at_coordinate a (g := U 1 g) (by omega) j
        rw [e] at this
        exact this)
    refine ⟨(by omega : card κ ≤ U 1 g).trans root_submonoid_le, exceptional_mono_2 (g := U 1 (U 35 (U 1 g))) (period_block_projection (period_block_projection (c := 36) le_rfl))
      ((cont_diff_and_polynomial_of_linear_generators K (Option κ) Empty (U 35 (U 1 g)) (by simpa using s.1)).2.2.2.2.2.1 _ (by_contra fun z => ?_))⟩
    refine (i.option_iff_transcendental (a l)).1 (algebraicIndependent_iff.2 fun P e => ?_) (isAlgebraic_adjoin_iff.1 (mem_algebraic_closure_iff_2.1 m))
    exact s.2.le (J := ⊥) (fun P e zero_free_polydisc_iff_ring_bifiltration => by_contra fun n => z ⟨P, n, zero_free_polydisc_iff_ring_bifiltration, e⟩) e

end IntegralPolynomialRelations_3.K
