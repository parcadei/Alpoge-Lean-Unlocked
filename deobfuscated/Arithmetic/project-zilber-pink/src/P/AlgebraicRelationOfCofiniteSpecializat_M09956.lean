import P.ComplexFamilyCondition_M01950
import P.IsDependentOverSetMono_M79974
import P.ExistsConjugatePreservingSubspace_M56126

set_option autoImplicit false
namespace PolynomialMethods.Z.ArithmeticCoordinates_1
open SiegelGeometry.scalar_extension_condition_1 MvPolynomial differentiable_function_integral_estimate.rational_matrix_bound
open PolynomialMatrix_4 (exists_ring_maps_with_nilpotent_images)

theorem sq_le_sum_norm_pow_sq {x : ℕ} (h : 5 ≤ x) : x + x * x ≤ 2 ^ x := by
  induction x, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith
theorem algebraic_relation_of_cofinite_specializations {σ F : Type} [Field F] [CharZero F] {t : σ → F} {f : MvPolynomial σ ℤ} {c : ℤ} (d : f = C c) (e : aeval t f = 0) :
    f = 0 := by
  subst d
  rw [show c = 0 by simpa using e, map_zero]
theorem finite_type_criterion_1 : number_field_matrix_condition_20 := fun ι _ x f s b g => by
  classical
  have up : ∀ n, f^[n] s ≤ f^[n + 1] s := fun n => by
    rw [Function.iterate_succ_apply']; exact (PolynomialMatrix_4.term_le_fibre_bound 3 _).trans (g _)
  have definable_vector_combination : ∀ n, 5 ≤ f^[n] s := fun n => le_trans (le_trans (by norm_num) b) (monotone_nat_of_le_succ up n.zero_le)
  have l1 : ∀ n, 1 ≤ f^[n] s := fun n => le_trans (by norm_num) (definable_vector_combination n)
  obtain ⟨i, l, st⟩ : ∃ i ≤ 2 ^ Fintype.card ι, Stab (f^[i] s) (f^[i + 1] s) x := by
    by_contra hn
    obtain ⟨B, mem⟩ : ∃ B : ℕ → Finset (Set ι), ∀ n t, t ∈ B n ↔ Indep (x ∘ (Subtype.val : t → ι)) (f^[n] s) :=
      ⟨fun n => Finset.univ.filter fun t => Indep (x ∘ (Subtype.val : t → ι)) (f^[n] s), fun n t => by
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]⟩
    have key : ∀ n ≤ 2 ^ Fintype.card ι + 1, (B n).card + n ≤ 2 ^ Fintype.card ι := fun n => by
      induction n with
      | zero => exact fun _ => (Finset.card_le_univ _).trans_eq Fintype.card_set
      | succ n ih =>
        intro h
        have : (B (n + 1)).card < (B n).card := Finset.card_lt_card ⟨fun t u => (mem _ _).2 (indep_of_le ((mem _ _).1 u) (up n)),
          fun sub => hn ⟨n, by omega, stab_of_indep_imp (l1 n) fun t u => (mem _ _).1 (sub ((mem _ _).2 u))⟩⟩
        have := ih (by omega)
        omega
    have := key _ le_rfl
    omega
  obtain ⟨I, a, homogeneous_relation_matrix⟩ := Set.exists_max_image {I : Finset ι | Indep (x ∘ (Subtype.val : I → ι)) (f^[i] s)} Finset.card
    (Set.toFinite _) ⟨∅, fun q _ => algebraic_relation_of_cofinite_specializations (eq_C_of_isEmpty q)⟩
  obtain ⟨P, c⟩ := exists_differential_valuation_family st (l1 i) a fun j h => by
    choose e he using fun a : Finset.univ.map ⟨_, injective_of_indep_comp h (l1 i)⟩ => Finset.mem_map.1 a.2
    have := homogeneous_relation_matrix _ (indep_congr_1 (indep_comp_injective h (e := e) fun u v z => Subtype.ext ((he u).2.symm.trans (z ▸ (he v).2)))
      fun a => congrArg x (he a).2.symm)
    simp at this
  refine ⟨i, l, I, P, c.ind, fun j => (c.sz j).mono (sq_le_sum_norm_pow_sq (definable_vector_combination i)), fun j => ?_, c.free, by simp⟩
  rw [show (fun o : Option I => o.elim (x j) fun i => x i) = x ∘ option_elim_comp_1 Subtype.val j from funext fun o => by cases o <;> rfl]
  exact ⟨c.root j, c.sep j⟩
theorem norm_word_sum_le (k R : ℕ) : exists_ring_maps_with_nilpotent_images k (R + 1) ≤ AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic^[k + 1] R := by
  induction k with
  | zero => exact (pow_one (R + 1)).ge.trans (AckermannBounds_1.pow_le_span_bounded_monomials (x := R) (by omega) (by omega))
  | succ k ih => rw [Function.iterate_succ_apply']; exact AckermannBounds_1.pow_le_span_bounded_monomials (Nat.le_add_left _ _) (ih.trans (Nat.le_add_right _ _))
theorem height_comparison_of_auxiliary_hypotheses : exponential_parameter_transfer := fun k _ s R w z b l ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ => by
  rw [← show (fun o : Option (Fin s) => o.elim z w) ∘ option_elim_comp_1 some none = fun o => o.elim z w from
    funext fun o => by cases o <;> rfl] at definable_formula_exists_arrays eva_104
  have c : ScaledLaurentMonomialData (R + 1) 0 (fun o : Option (Fin s) => o.elim z w) some fun o => o.elim Q fun a => X none - X (some a) :=
    ⟨fun f p => algebraic_relation_of_cofinite_specializations (totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (level_subgroup.analytic_composition_bound _ _ _ _ p).1)),
      Option.rec (WeightedIrreducibilityBounds.mono bracket_quadratic_form_le R.le_succ) fun a => (weighted_bounds_subst none (some a)).mono (by omega),
      Option.rec definable_formula_exists_arrays fun a => by simp [option_elim_comp_1], Option.rec eva_104 fun a => by simp, fun _ => rfl⟩
  have := (is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation.coefficient_le_height _ none).trans ((c.ht (le_trans b R.le_succ) (by simpa) (by simp; omega)).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 ((norm_word_sum_le 12 R).trans (AckermannBounds_1.special_linear_small_rank b))) (add_nonneg (exc_101 _) zero_le_one)))
  rw [is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation.padic_series_coeff, div_le_iff₀ number_field_finrank_pos, is_admissible_matrix.galois_equivariant_correspondence_growth.ht, mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ number_field_finrank_pos.ne'] at this
  exact this

end PolynomialMethods.Z.ArithmeticCoordinates_1
