import P.ExistsIndependentSubfamilySpanEq_M13006
import P.MatrixTermInduction_M07433
import P.PolynomialExpressionBoundMapOfMonomial_M47081

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.PolynomialIndependence_2
open finite_scale_index finite_scale_index.has_prescribed_valuation_exponents Matrix Finset Polynomial PolynomialMethods.AckermannBounds_1
variable {F G : Sc} {R n a c : ℕ} (g : GradedFractionGenerators F)
include g

theorem hierarchy_le_of_domain_vector (k R : ℕ) : A (9 * k) R ≤ F^[k] R := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply', mul_add, add_comm, ← iterate_bound_add]; exact (g.le _).trans (g.mono ih)
omit g in
theorem optional_place_transition (j : ℕ) : F (F^[j] R) ≤ F^[j + 1] R := (Function.iterate_succ_apply' F j R).ge
variable (b : ContainsSpecialLinear_1 R)
include b
omit g in
theorem dependent_nat_cast {K : Type} [CommRing K] (l : c ≤ R) : is_dependent_over_set R (c : K) := by
  simpa using exists_int_eq_coordinate (K := K) (c := c) (R := R) (by simpa using l) (blm_100 b)
section
variable (j : ℕ) {K ι : Type} [CommRing K] {x y : K} {s : Finset ι} {u v : ι → K}
theorem exists_bounded_conjugate_cocharacter (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a * c ≤ F^[j + 1] R :=
  (mat_101 h h').trans ((graded_fraction_bound_2 g (contains_special_linear_iterate g b j) (k := 1)).trans (optional_place_transition j))
theorem chart_linear_comp_eq_transition (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a ^ c ≤ F^[j + 1] R :=
  (pow_le_span_bounded_monomials (le_add_right h) (le_add_right h')).trans ((graded_fraction_bound_2 g (contains_special_linear_iterate g b j) (k := 1)).trans (optional_place_transition j))
theorem exi_101 (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a + c ≤ F^[j + 1] R := (exists_quartic_theta_relation g (contains_special_linear_iterate g b j) h h').trans (optional_place_transition j)
theorem dependent_add_iterate (h : is_dependent_over_set (F^[j] R) x) (h' : is_dependent_over_set (F^[j] R) y) : is_dependent_over_set (F^[j + 1] R) (x + y) := is_dependent_over_set_mono_1 (dependent_add g (contains_special_linear_iterate g b j) h h') (optional_place_transition j)
theorem dependent_sub_of_iterated_bounds (h : is_dependent_over_set (F^[j] R) x) (h' : is_dependent_over_set (F^[j] R) y) : is_dependent_over_set (F^[j + 1] R) (x - y) := is_dependent_over_set_mono_1 (dependence_sub g (contains_special_linear_iterate g b j) h h') (optional_place_transition j)
theorem dependent_finset_prod (l : #s ≤ F^[j] R) (h : valuation_tuple_equivalent (F^[j] R) u) : is_dependent_over_set (F^[j + 1] R) (∏ i ∈ s, u i) :=
  is_dependent_over_set_mono_1 (product_dependence_bound g (contains_special_linear_iterate g b j) l fun i _ => h i) (optional_place_transition j)
theorem dependent_sum_mul (l : #s ≤ F^[j] R) (h : valuation_tuple_equivalent (F^[j] R) u) (h' : valuation_tuple_equivalent (F^[j] R) v) : is_dependent_over_set (F^[j + 1] R) (∑ i ∈ s, u i * v i) :=
  is_dependent_over_set_mono_1 (dependent_sum_mul_1 g (contains_special_linear_iterate g b j) l h h') (optional_place_transition j)
theorem is_dependent_over_set_pow (h : is_dependent_over_set (F^[j] R) x) (l : c ≤ F^[j] R) : is_dependent_over_set (F^[j + 1] R) (x ^ c) := by
  have := dependent_finset_prod g b j (s := range c) ((card_range c).trans_le l) fun _ => h
  rwa [prod_const, card_range] at this
theorem iterate_bound_zpow {x : ℂ} {z : ℤ} (h : is_dependent_over_set (F^[j] R) x) (l : |z| ≤ (F^[j] R : ℕ)) : is_dependent_over_set (F^[j + 1] R) (x ^ z) := by
  obtain ⟨k, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [zpow_natCast]; exact is_dependent_over_set_pow g b j h (by simpa using l)
  · rw [_root_.zpow_neg, zpow_natCast]; exact dependent_inv (is_dependent_over_set_pow g b j h (by simpa using l))
end
theorem weighted_irreducibility_bounds_pow (l : n ≤ R) {M : transform_compatible n ℚ} (h : WeightedIrreducibilityBounds R M) (l' : c ≤ R) : WeightedIrreducibilityBounds (F^[2] R) (M ^ c) := by
  have B := definable_vector_combination g b
  have : ∀ k, WeightedIrreducibilityBounds (exists_uniform_valuation_bound_of_is_algebraic^[8 * k] (F R)) (M ^ k) := fun k => by
    induction k with
    | zero => exact fun i j => by rw [pow_zero, one_apply]; split_ifs; exacts [eq_one_iff_eventually_eq_one B, zero_is_dependent (blm_100 B)]
    | succ k ih =>
      have e := (diagonal_exponent_le_add_one g R).trans (le_iterate_bounded_step (8 * k) _)
      intro i j
      rw [pow_succ, show 8 * (k + 1) = 4 + (4 + 8 * k) by ring, Function.iterate_add_apply, Function.iterate_add_apply, mul_apply]
      exact dependent_sum_of_card_le_1 ((card_fin n).trans_le (l.trans (e.trans (le_iterate_bounded_step 4 _)))) fun t _ => dependent_mul (ih i t) (is_dependent_over_set_mono_1 (h t j) e) ((blm_100 b).trans e)
  have e : 32 * c ≤ F R := (mat_101 (blm_100 b) l').trans (graded_fraction_bound_2 g b (k := 1))
  exact (this c).mono ((iterate_le_growth_bound_1 (R := F R) (by omega)).trans ((graded_fraction_bound_1 g (F^[1] R)).trans (optional_place_transition 1)))

theorem exists_bounded_eliminant_of_invariant_family (l : n ≤ R) {M : transform_compatible n ℚ} (h : WeightedIrreducibilityBounds R M) : ∃ P : ℚ[X], IteratedIdealBounds (F^[16] R) (aeval M P) ∧ Set.InjOn (aeval · P) (definable_coordinate_bounds M) ∧
    ∀ x ∈ definable_coordinate_bounds M, aeval x P ≠ 0 ∧ ∀ y ∈ definable_coordinate_bounds M, x + y ∈ definable_coordinate_bounds M → aeval (x + y) P = aeval x P * aeval y P := by
  classical
  have B := contains_special_linear_iterate g b
  obtain ⟨Λ, e, lc⟩ : ∃ Λ : Finset ℂ, definable_coordinate_bounds M = Λ ∧ Λ.card ≤ (minpoly ℚ M).natDegree := ⟨_, rootSet_def _ _,
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)⟩
  have dg : (minpoly ℚ M).natDegree ≤ n :=
    (natDegree_le_of_dvd M.minpoly_dvd_charpoly M.charpoly_monic.ne_zero).trans_eq (by simp)
  replace lc := (lc.trans dg).trans l
  have polynomial_comparison : ∀ t : Λ, is_dependent_over_set (F^[5] R) (t : ℂ) := fun t => by
    obtain ⟨z, z0, map_zeta_ratio_inv_action⟩ := exists_complex_eigenvector_1 M (e.ge t.2)
    exact is_dependent_over_set_mono_1 (matrix_submodule.isolate_weight_component b ((Fintype.card_fin n).trans_le l) (h.map _) z0 map_zeta_ratio_inv_action) ((valuation_bound_mono_3 (by omega) R).trans (hierarchy_le_of_domain_vector g 5 R))
  have def_100 : A 1 (F^[2] R) ≤ F^[3] R := (graded_fraction_bound_1 g _).trans (optional_place_transition 2)
  obtain ⟨u, u1, χ, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_bounded_exponent Λ (A 1 (F^[2] R))
    (fun σ a ha => e.le (rootSet_mapsTo σ.toRingHom.toRatAlgHom (e.ge ha))) (fun a a' ne => by
      obtain ⟨ψ, hψ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℚ (a - a' : ℂ)).1 (sub_ne_zero.2 (Subtype.coe_ne_coe.2 ne)))
      obtain ⟨x, ⟨x1, deformed_anticommutator⟩, cubic_parameter_bound⟩ := (K.box_parametrization_principle.number_field_valuation_property_holds Λ (F^[2] R) {v | ∃ a b c : Λ, (c : ℂ) = a + b ∧
          v = fun i => (Pi.single a 1 : Λ → ℂ) i + (Pi.single b 1 : Λ → ℂ) i - (Pi.single c 1 : Λ → ℂ) i} (B 2)
        ((Fintype.card_coe Λ).trans_le (lc.trans (up g R 0 2))) (by
          rintro _ ⟨p, q, r, -, rfl⟩
          exact valuation_parameter_iff.2 fun i => dependent_sub_of_iterated_bounds g b 1 (dependent_add_iterate g b 0 (valuation_tuple_single b p i) (valuation_tuple_single b q i)) (valuation_tuple_single (B 1) r i))).2
        (.X a - .X a') ((MvPolynomial.totalDegree_sub _ _).trans (le_trans (by simp) (blm_100 (B 2) (k := 1)))) ⟨fun i => ψ i, by
          rintro _ ⟨p, q, r, k, rfl⟩
          simp [dotProduct, add_mul, sub_mul, sum_add_distrib, Pi.single_apply, k], by
          rw [map_sub] at hψ
          simpa using (Rat.cast_ne_zero (α := ℂ)).2 hψ⟩
      have commute_ad : ∀ i, ((x i).num : ℚ) = x i := fun i => Rat.coe_int_num_of_den_eq_one (deformed_anticommutator i).1
      refine ⟨fun i => (x i).num, fun p q r k => ?_, fun i => ?_, fun k => cubic_parameter_bound ?_⟩
      · have := x1 _ ⟨p, q, r, k, rfl⟩
        simp only [dotProduct, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
          sum_ite_eq', mem_univ, if_true, sub_eq_zero] at this
        rw [← commute_ad p, ← commute_ad q, ← commute_ad r] at this
        exact_mod_cast this.symm
      · have := (deformed_anticommutator i).2
        rw [← commute_ad i] at this
        exact_mod_cast this
      · rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, ← commute_ad a, ← commute_ad a', show (x a).num = (x a').num from k, sub_self])
    (M := F^[7] R) (exists_bounded_conjugate_cocharacter g b 6 (chart_linear_comp_eq_transition g b 5 (exi_101 g b 4 (exists_bounded_conjugate_cocharacter g b 3 (blm_100 (B 3)) def_100) (blm_100 (B 4))) (lc.trans (up g R 0 5)))
      ((exists_bounded_conjugate_cocharacter g b 3 def_100 def_100).trans (up g R 4 6)))
  replace u1 : u ≤ F^[11] R := u1.trans (exists_bounded_conjugate_cocharacter g b 10 ((exists_bounded_conjugate_cocharacter g b 0 lc lc).trans (up g R 1 10))
    (exi_101 g b 9 (exists_bounded_conjugate_cocharacter g b 8 (lc.trans (up g R 0 8)) (exi_101 g b 7 le_rfl le_rfl)) (blm_100 (B 9))))
  obtain ⟨P, hP⟩ := exists_polynomial_on_weight_spaces (minpoly ℚ M) χ fun σ a ha => c1 σ a (e.le ha)
  have local_congruence_of_intertwining := minpoly.monic (rational_matrix_is_integral M)
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := (polynomial_expression_bound_map_of_monomials g.le (F^[14] R) (Fin (n + 1)) Λ (of fun t k => (t : ℂ) ^ k.1) (fun t => χ t) ⊥ (B 14)
    ((Fintype.card_fin _).trans_le ((exi_101 g b 0 l (blm_100 b)).trans (up g R 1 14)))
    (fun t k => is_dependent_over_set_mono_1 (is_dependent_over_set_pow g b 5 (polynomial_comparison t) ((Nat.lt_succ_iff.1 k.2).trans (l.trans (up g R 0 5)))) (up g R 6 14)) fun t => by
      obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := (curve_point_vanishing_of_fiber_hypotheses t t.2).1
      beta_reduce
      rw [mul_106]
      exact dependent_finset_prod g b 13 ((Fintype.card_coe Λ).trans_le (lc.trans (up g R 0 13))) fun s => iterate_bound_zpow g b 12
        (dependent_add_iterate g b 11 (dependent_nat_cast (B 11) u1) (is_dependent_over_set_mono_1 (polynomial_comparison s) (up g R 5 11))) ((shifted_commutator_sandwich_eq_zero s).trans (Nat.cast_le.2 (up g R 7 12)))).2
    (fun k => (P %ₘ minpoly ℚ M).coeff k) (funext fun t => by
      rw [← hP t (e.ge t.2), ← aeval_modByMonic_eq_self_of_root (q := minpoly ℚ M) (mem_rootSet.1 (e.ge t.2)).2,
        aeval_eq_sum_range' (Nat.lt_succ_of_le ((natDegree_modByMonic_le P local_congruence_of_intertwining).trans dg)), sum_range]
      simp only [mulVec, dotProduct, of_apply, Rat.smul_def, mul_comm])
  have ev : ∀ t ∈ Λ, aeval t (∑ k : Fin (n + 1), monomial k.1 (y k)) = χ t := fun t ht => by
    refine Eq.trans ?_ (congrFun mixed_anticommutator_eq_scaled_delta ⟨t, ht⟩)
    simp only [map_sum, aeval_monomial, mulVec, dotProduct, of_apply, eq_ratCast, mul_comm]
  refine ⟨∑ k : Fin (n + 1), monomial k.1 (y k), fun i j => ?_, e ▸ fun s hs t ht k => c2 hs ht ((ev s hs).symm.trans (k.trans (ev t ht))),
    e ▸ fun s hs => ⟨(ev s hs).symm ▸ (curve_point_vanishing_of_fiber_hypotheses s hs).2.1, fun t ht k => by rw [ev s hs, ev t ht, ev _ k, (curve_point_vanishing_of_fiber_hypotheses s hs).2.2 t ht k]⟩⟩
  simp only [map_sum, aeval_monomial, ← Algebra.smul_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact dependent_sum_mul g b 15 ((card_fin _).trans_le ((exi_101 g b 0 l (blm_100 b)).trans (up g R 1 15))) (y2.mono (optional_place_transition 14)) fun k =>
    is_dependent_over_set_mono_1 (weighted_irreducibility_bounds_pow g b l h ((Nat.lt_succ_iff.1 k.2).trans l) i j) (up g R 2 15)

omit g b in
theorem coefficient_property_of_finite_expansion (h : domain_vector_condition F G) : integer_polynomial_root_and_separation_bounds G := fun D 𝔱 x R s t m => by
  have g := h.1
  have b := s.1
  have l : D.n ≤ R := s.2.1
  refine matrix_term_induction D 𝔱 x m (valuation_tuple_equivalent (F^[5] R)) (IteratedIdealBounds (G R)) (fun i j => ?_) (fun ι V f c k => ?_) fun a ha => ?_
  · rw [one_apply]; split_ifs
    exacts [eq_one_iff_eventually_eq_one (b.trans (h.valuation_le_aeval_pow R 0)), zero_is_dependent ((blm_100 b).trans (h.valuation_le_aeval_pow R 0))]
  · obtain ⟨v, v1, v2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ {x ∈ 𝔱 | valuation_tuple_equivalent R x}
    have r := ((Submodule.finrank_le (Submodule.span ℚ {x ∈ 𝔱 | valuation_tuple_equivalent R x})).trans_eq (Module.finrank_fin_fun ℚ)).trans l
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := projection_of_general_position ((Submodule.span_range_subtype_eq_top_iff 𝔱 fun i => (v1 i).1).2
      (v2.trans (le_antisymm (Submodule.span_le.2 fun _ a => a.1) t))) V f k
    replace u1 : u ≤ F^[3] R := u1.trans (exists_bounded_conjugate_cocharacter g b 2 (c.trans (exi_101 g b 1 (exists_bounded_conjugate_cocharacter g b 0 l l) (l.trans (up g R 0 1)))) (r.trans (up g R 0 2)))
    refine ⟨_, fun i => ?_, mem_subfield_of_algebraic_sequence⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact dependent_sum_mul g b 4 ((card_fin _).trans_le (r.trans (up g R 0 4))) (fun k => is_dependent_over_set_pow g b 3 (dependent_nat_cast (contains_special_linear_iterate g b 3) u1)
      (k.2.le.trans (r.trans (up g R 0 3)))) fun k => is_dependent_over_set_mono_1 ((v1 k).2 i) (up g R 0 4)
  · exact (exists_bounded_eliminant_of_invariant_family g (contains_special_linear_iterate g b 6) (l.trans (up g R 0 6)) ((weighted_irreducibility_of_even_height g (s.mono (up g R 0 5)) ha).mono (optional_place_transition 5))).imp fun P p =>
      ⟨WeightedIrreducibilityBounds.mono ((Function.iterate_add_apply F 16 6 R).ge.trans (h.valuation_le_aeval_pow R _)) p.1, p.2⟩

end PolynomialMethods.prime_finset_condition_6.PolynomialIndependence_2
