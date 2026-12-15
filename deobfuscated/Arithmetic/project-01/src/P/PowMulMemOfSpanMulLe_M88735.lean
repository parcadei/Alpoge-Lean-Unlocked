import P.ExistsMeasurableBoundedEnclosure_M11340

namespace ind_102.PolynomialExtensions

open val_166 Polynomial
open FieldCoordinates

theorem exists_rat_representation {b : ℕ} {q : ℚ} (h : (q : Alg_100) ∈ bounded_embedding_set b) :
    ∃ n ∈ IntegralFieldRealization.computable_realization_comp b, ∃ d ∈ IntegralFieldRealization.computable_realization_comp b, (q : Alg_100) = (n : Alg_100) / d := by
  obtain ⟨g, h0, -, h2, h3⟩ := h
  by_cases hq : q = 0
  · exact ⟨0, IntegralFieldRealization.mem_realization_iff_nat_abs_le.2 (by simp), 0, IntegralFieldRealization.mem_realization_iff_nat_abs_le.2 (by simp), by simp [hq]⟩
  have h4 : aeval q g = 0 := by
    apply (algebraMap ℚ Alg_100).injective
    rw [← aeval_algebraMap_apply, map_zero]
    exact h3
  obtain ⟨f, hf, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g h0 0
  generalize rootMultiplicity 0 g = k at hf
  simp only [map_zero, sub_zero, X_dvd_iff] at hf hn
  have h5 : aeval q f = 0 := by simpa [hf, hq] using h4
  have e1 : f.coeff 0 = g.coeff k := by simpa [hf] using (coeff_X_pow_mul f k 0).symm
  refine ⟨IsFractionRing.num ℤ q, IntegralFieldRealization.mem_realization_iff_nat_abs_le.2 ?_, IsFractionRing.den ℤ q, IntegralFieldRealization.mem_realization_iff_nat_abs_le.2 ?_, ?_⟩
  · exact (Int.natAbs_le_of_dvd_ne_zero (num_dvd_of_is_root h5) hn).trans (e1 ▸ h2 k)
  · exact (Int.natAbs_le_of_dvd_ne_zero (den_dvd_of_is_root h4)
      (leadingCoeff_ne_zero.2 h0)).trans (h2 _)
  · have := congrArg (Rat.cast : ℚ → Alg_100) (IsFractionRing.mk'_num_den' ℤ q)
    simpa using this.symm

theorem rational_iff_fixed_by_aut (z : Alg_100) : (∃ q : ℚ, (q : Alg_100) = z) ↔ ∀ g : RingAut Alg_100, g z = z := by
  have : IsAlgClosure ℚ Alg_100 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ Alg_100 := IsAlgClosure.isGalois ℚ Alg_100
  refine ⟨?_, fun h => (InfiniteGalois.mem_range_algebraMap_iff_fixed z).2
    fun g => h g.toRingEquiv⟩
  rintro ⟨q, rfl⟩ g
  simp

def UniformTestBounds (S : List Alg_100) : Prop :=
  ∀ i ∈ List.range S.length.succ, ∃ q : ℚ, (q : Alg_100) = (S.map fun w => (i : Alg_100) - w).prod

theorem map_prod_int_sub (g : RingAut Alg_100) (S : List Alg_100) (i : ℕ) :
    g (S.map fun w => (i : Alg_100) - w).prod = ((S.map g).map fun w => (i : Alg_100) - w).prod := by
  simp [map_list_prod, Function.comp_def]

theorem UniformTestBounds.pow_mul_mem_of_span_mul_le {S : List Alg_100} (h : UniformTestBounds S) (g : RingAut Alg_100) {z : Alg_100} (hz : z ∈ S) :
    g z ∈ S := by
  have d : ∀ L : List Alg_100, (C 1 * (L.map fun w => X - C w).prod).natDegree ≤ L.length := fun L => by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_list_prod_le _).trans ?_)
    simp [Function.comp_def]
  have : C 1 * (S.map fun w => X - C w).prod = C 1 * ((S.map g).map fun w => X - C w).prod := by
    refine eq_of_degree_sub_lt_of_eval_index_eq (Finset.range (S.length + 1))
      (v := fun i : ℕ => (i : Alg_100)) Nat.cast_injective.injOn ?_ fun i hi => ?_
    · refine lt_of_le_of_lt degree_le_natDegree ?_
      have := natDegree_sub_le (C 1 * (S.map fun w => X - C w).prod)
        (C 1 * ((S.map g).map fun w => X - C w).prod)
      have := d S
      have := d (S.map g)
      rw [List.length_map] at this
      rw [Finset.card_range, Nat.cast_lt]
      omega
    · rw [eval_prod_linear_factors, eval_prod_linear_factors, ← map_prod_int_sub,
        (rational_iff_fixed_by_aut _).1 (h i (by simpa using hi))]
  have e := congrArg (eval (g z)) this
  rw [eval_prod_linear_factors, eval_prod_linear_factors, one_mul, one_mul,
    List.prod_eq_zero (l := (S.map g).map fun w => g z - w)
      (List.mem_map.2 ⟨g z, List.mem_map_of_mem hz, sub_self _⟩), List.prod_eq_zero_iff] at e
  obtain ⟨w, hw, e⟩ := List.mem_map.1 e
  rwa [sub_eq_zero.1 e]

theorem uniform_test_bounds_of_galois_stable {S : List Alg_100} (hn : S.Nodup) (h : ∀ (g : RingAut Alg_100), ∀ z ∈ S, g z ∈ S) :
    UniformTestBounds S := fun i _ => (rational_iff_fixed_by_aut _).2 fun g => by
  rw [map_prod_int_sub]
  refine (List.Perm.map _ ((List.perm_ext_iff_of_nodup (hn.map g.injective) hn).2
    fun z => ⟨fun hz => ?_, fun hz => ?_⟩)).prod_eq
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact h g w hw
  · exact List.mem_map.2 ⟨g.symm z, h g.symm z hz, g.apply_symm_apply z⟩

theorem exists_automorphism_iff_common_parameter {L : List Alg_100} (h : ∀ (g : RingAut Alg_100), ∀ z ∈ L, g z ∈ L) {x : Alg_100} (hx : x ∈ L)
    (y : Alg_100) : (∀ S ∈ L.sublists', UniformTestBounds S → x ∈ S → y ∈ S) ↔ ∃ g : RingAut Alg_100, g x = y := by
  classical
  constructor
  · intro H
    have m : ∀ z, z ∈ L.dedup.filter (fun z => decide (∃ g : RingAut Alg_100, g x = z)) ↔
        ∃ g : RingAut Alg_100, g x = z := fun z => by
      simp only [List.mem_filter, List.mem_dedup, decide_eq_true_eq]
      exact and_iff_right_of_imp fun ⟨g, hg⟩ => hg ▸ h g x hx
    refine (m y).1 (H _ (List.mem_sublists'.2 (List.filter_sublist.trans L.dedup_sublist))
      (uniform_test_bounds_of_galois_stable (L.nodup_dedup.filter _) fun g z hz => ?_) ((m x).2 ⟨1, rfl⟩))
    obtain ⟨g', rfl⟩ := (m z).1 hz
    exact (m _).2 ⟨g * g', rfl⟩
  · rintro ⟨g, rfl⟩ S - hS hx
    exact hS.pow_mul_mem_of_span_mul_le g hx

theorem eval_frobenius_scaling (g : RingAut Alg_100) (f : List Alg_100) (N : ℕ) : ev (f.map g) N = g (ev f N) := by
  simp only [ev, list_sum_map_range, map_sum, List.length_map, map_mul, map_pow, map_natCast]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.1 hi]

theorem exists_minimal_prime_separators (T : List (List Alg_100)) (distinguished_filtration : List Alg_100) :
    ∃ N : ℕ, ∀ t ∈ T, t.length = distinguished_filtration.length → ev t N = ev distinguished_filtration N → t = distinguished_filtration := by
  have : ∀ t : List Alg_100, {N : ℕ | t.length = distinguished_filtration.length ∧ ev t N = ev distinguished_filtration N ∧ t ≠ distinguished_filtration}.Finite := by
    intro t
    by_cases h : cont_diff_and_polynomial_of_linear_generators t - cont_diff_and_polynomial_of_linear_generators distinguished_filtration = 0
    · refine Set.finite_empty.subset fun N ⟨h1, _, h3⟩ => h3 ?_
      refine List.ext_getElem h1 fun i a b => ?_
      rw [← List.getD_eq_getElem _ 0 a, ← List.getD_eq_getElem _ 0 b, ← coeff_truncated_bivariate, ← coeff_truncated_bivariate,
        sub_eq_zero.1 h]
    · refine ((finite_setOfPred_isRoot h).preimage
        (f := fun N : ℕ => (N : Alg_100)) Nat.cast_injective.injOn).subset fun N ⟨_, h2, _⟩ => ?_
      simp [bivariate_eval_sum, h2]
  obtain ⟨N, hN⟩ := ((List.finite_toSet T).biUnion fun t _ => this t).exists_notMem
  refine ⟨N, fun t ht h1 h2 => by_contra fun h3 => hN (Set.mem_biUnion ht ⟨h1, h2, h3⟩)⟩

variable [Primcodable Alg_100] [ComputableAlgebraicArithmetic] {A : Type} [Primcodable A]

theorem computable_pred_is_rational {z : A → Alg_100} (hz : Computable z) : ComputablePred fun a => ∃ q : ℚ, (q : Alg_100) = z a := by
  obtain ⟨S, h1, h2⟩ := exists_measurable_bounded_enclosure
  refine comp_pow_eq_pow_comp (p := fun z : Alg_100 => ∃ q : ℚ, (q : Alg_100) = z) (ComputablePred.of_eq
    (p := fun z : Alg_100 => ∃ n ∈ IntegralFieldRealization.computable_realization_comp (S [z]).2, ∃ d ∈ IntegralFieldRealization.computable_realization_comp (S [z]).2, z = (n : Alg_100) / d)
    (by h_arg_6873) fun z => ⟨?_, ?_⟩) hz
  · rintro ⟨n, -, d, -, rfl⟩
    exact ⟨n / d, by simp⟩
  · rintro ⟨q, rfl⟩
    exact exists_rat_representation (((h2 _).2 _).1 ((h2 _).1 _ (by simp)))

theorem computable_pred_uniform_test_bounds {S : A → List Alg_100} (hS : Computable S) : ComputablePred fun a => UniformTestBounds (S a) := by
  refine computable_pred_forall_mem_list ?_ (exists_preimage_of_polynomial_relation (resolution_step_of_smooth (tuple_height hS)))
  refine computable_pred_is_rational ?_
  fun_prop

theorem computable_pred_galois_conjugate {x y : A → Alg_100} (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ∃ g : RingAut Alg_100, g (x a) = y a := by
  obtain ⟨S, h1, h2⟩ := exists_measurable_bounded_enclosure
  refine ComputablePred.of_eq
    (p := fun a => ∀ T ∈ (S [x a]).1.sublists', UniformTestBounds T → x a ∈ T → y a ∈ T) ?_ fun a =>
    exists_automorphism_iff_common_parameter (fun g z hz => ((h2 _).2 _).2 (aut_mem_bounded_embedding_set g (((h2 _).2 _).1 hz)))
      ((h2 _).1 _ (by simp)) _
  refine computable_pred_forall_mem_list ?_ (by fun_prop)
  refine computable_pred_imp (computable_pred_uniform_test_bounds ?_) ?_
  all_goals h_arg_6873

theorem computable_ring_of_algebraic_arithmetic : algebraic_numbers_coding := by
  obtain ⟨S, h1, h2⟩ := exists_measurable_bounded_enclosure
  obtain ⟨N, shifted_commutator_sandwich_eq_zero, mul_106⟩ := matrix_span_of_local_relations (r := fun (x : List Alg_100 × List Alg_100) (N : ℕ) =>
    ∀ t ∈ lists_of_length_1 (S x.1).1 x.1.length, t.length = x.2.length → ev t N = ev x.2 N → t = x.2)
    (by h_arg_6873) fun x => exists_minimal_prime_separators _ _
  refine ComputablePred.of_eq (p := fun x : List Alg_100 × List Alg_100 => x.1.length = x.2.length ∧
    ∃ g : RingAut Alg_100, g (ev x.1 (N x)) = ev x.2 (N x))
    (eventually_mono (by h_arg_6873) (computable_pred_galois_conjugate (by fun_prop) (by fun_prop))) fun x => ⟨?_, ?_⟩
  · rintro ⟨h, g, hg⟩
    refine ⟨g, mul_106 x _ (mem_lists_of_length_1.2 ⟨by simp, fun a ha => ?_⟩) (by simpa using h)
      ((eval_frobenius_scaling _ _ _).trans hg)⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    exact ((h2 _).2 _).2 (aut_mem_bounded_embedding_set g (((h2 _).2 _).1 ((h2 _).1 z hz)))
  · rintro ⟨g, hg⟩
    exact ⟨by simp [← hg], g, by rw [← eval_frobenius_scaling, hg]⟩

end ind_102.PolynomialExtensions

namespace ind_102

theorem computable_ring_of_algebraic_arithmetic [Primcodable Alg_100] [val_166.ComputableAlgebraicArithmetic] : algebraic_numbers_coding :=
  PolynomialExtensions.computable_ring_of_algebraic_arithmetic

end ind_102
