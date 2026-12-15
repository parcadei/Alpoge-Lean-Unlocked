import P.BlockMatrixCommutatorEq_M17472
import P.PolynomialExpressionBoundMapOfMonomial_M47081
import P.MemOfCoordinateExtension_M87729

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.ProjectivePolynomial
open finite_scale_index finite_scale_index.L finite_scale_index.integral_matrix_polynomial_bound.AbsoluteValueExtension Matrix Submodule Set PolynomialMethods.AckermannBounds_1
open finite_scale_index.LT.A (intermediate_field_of_polynomial_hypotheses)
open PolynomialMethods.K.box_parametrization_principle (arithmetic_valuation_condition_holds exists_bounded_conjugate_fields number_field_valuation_property_holds number_field_valuation_condition_holds_6)
open PolynomialMethods.K (coordinate_row_pairing ScaleDominates BoundedProjectionData unary_relation_complexity_bound o097893 generated_subring_le)
variable {F G : Sc} {R n m : ℕ} {U V : RootCorootAxioms n}

theorem tuple_equivalent_cast {x : complex_coordinate_condition n ℚ} (h : valuation_tuple_equivalent R x) : valuation_tuple_equivalent R (intermediate_field_of_polynomial_hypotheses x) := fun i => dependent_map (Rat.castHom ℂ) (h i)
theorem factorial_mem_prime_of_log_norm_bound {q : ℚ} (h : is_dependent_over_set R q) : ∃ a : ℤ, R.factorial * q = a ∧ |a| ≤ (R.factorial * R : ℕ) :=
  exists_factorial_clear_denominator ((arithmetic_valuation_condition_holds R q (dependent_map (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl)
theorem toc (h : InvariantLieSubalgebra R U) : exists_uniform_bound_of_small_sq_integral U ≤ span ℂ {x ∈ exists_uniform_bound_of_small_sq_integral U | valuation_tuple_equivalent R x} :=
  (le_span_image h).trans (span_mono (by rintro _ ⟨x, p, rfl⟩; exact ⟨mem_image_subspace_iff.2 p.1, tuple_equivalent_cast p.2⟩))
theorem finite_index_span_of_invariant (h : InvariantLieSubalgebra R U) : fib_100.finite_index_span_condition U (R.factorial * R) := finite_span_of_coefficient_bound h R.factorial_pos fun _ p i => factorial_mem_prime_of_log_norm_bound (p i)
section
variable (g : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R)
include g b
theorem coordinate_reduction_hom : R.factorial ≤ F R := (o097893 (coordinate_row_pairing b) _ 9).trans (g.le R)
theorem coordinate_reduction_map : R.factorial * R ≤ F R := (o097893 (coordinate_row_pairing b) _ 9).trans (g.le R)
theorem map_ring_bifiltration_exp_mul_exp : R * (R.factorial * R) ≤ F R := (o097893 (coordinate_row_pairing b) _ 9).trans (g.le R)
variable (l : n ≤ R)
include l
theorem invariant_of_annihilator_description {T : Set (complex_coordinate_condition n ℂ)} (t : ∀ l ∈ T, valuation_tuple_equivalent R l) (h : ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ intermediate_field_of_polynomial_hypotheses x = 0) : InvariantLieSubalgebra (F R) U := by
  refine (mem_of_same_polynomial_relations fun x p i => (number_field_valuation_property_holds (Fin n) R T b ((Fintype.card_fin n).trans_le l) fun l p => valuation_parameter_iff.2 (t l p)).1 x ((h x).1 p) i).trans
    (span_mono fun x p => ⟨(h x).2 p.1, fun i => is_dependent_over_set_mono_1 ?_ (graded_fraction_bound_1 g R (k := 1))⟩)
  obtain ⟨u, v⟩ := p.2 i
  rw [← Rat.coe_int_num_of_den_eq_one u] at v ⊢
  exact exists_int_eq_coordinate (by exact_mod_cast v) ((blm_100 b).trans (le_expanded_bound_of_level_le 1 R))
theorem invariant_lie_subalgebra_of_annihilator {T : Set (complex_coordinate_condition n ℚ)} (t : ∀ l ∈ T, valuation_tuple_equivalent R l) (h : ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ x = 0) : InvariantLieSubalgebra (F R) U :=
  invariant_of_annihilator_description g b l (T := intermediate_field_of_polynomial_hypotheses '' T) (forall_mem_image.2 fun l p => tuple_equivalent_cast (t l p)) fun x => by
    simp only [h, forall_mem_image, dot_product_rat_cast, Rat.cast_eq_zero]
theorem mat_100 (h : exists_uniform_bound_of_small_sq_integral U ≤ span ℂ {x ∈ exists_uniform_bound_of_small_sq_integral U | valuation_tuple_equivalent R x}) : ∃ T : Set (complex_coordinate_condition n ℂ), (∀ l ∈ T, valuation_tuple_equivalent (F R) l) ∧ ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ intermediate_field_of_polynomial_hypotheses x = 0 := by
  have := ((polynomial_expression_bound_map_of_monomials g.le R (Fin n) {x ∈ exists_uniform_bound_of_small_sq_integral U | valuation_tuple_equivalent R x} (of fun x => x.1) 0 ⊤ b ((Fintype.card_fin n).trans_le l) (fun x => x.2.2)
    fun _ => zero_is_dependent (blm_100 b)).1 fun _ => ⟨trivial, fun _ => trivial⟩).1
  refine ⟨_, ?_, exists_bounded_integral_polynomial (fun _ => And.left) h ?_ fun l p => this l (funext fun s => p s.1 s.2)⟩
  exacts [fun _ p => p.2.1, fun l p s q => congrFun p.1 ⟨s, q⟩]
theorem invariant_lie_subalgebra_of_span (h : exists_uniform_bound_of_small_sq_integral U ≤ span ℂ {x ∈ exists_uniform_bound_of_small_sq_integral U | valuation_tuple_equivalent R x}) : InvariantLieSubalgebra (F (F R)) U :=
  let ⟨_, t, k⟩ := mat_100 g b l h; invariant_of_annihilator_description g (definable_vector_combination g b) (l.trans (diagonal_exponent_le_add_one g R)) t k
theorem log_quadratic_bound (h : InvariantLieSubalgebra R U) (h' : InvariantLieSubalgebra R V) : InvariantLieSubalgebra (F (F R)) (U ⊓ V) :=
  let ⟨T, t, k⟩ := mat_100 g b l (toc h); let ⟨T', t', k'⟩ := mat_100 g b l (toc h')
  invariant_of_annihilator_description g (definable_vector_combination g b) (l.trans (diagonal_exponent_le_add_one g R)) (T := T ∪ T') (fun l p => p.elim (t l) (t' l)) fun x => by rw [mem_inf, k, k', forall_mem_union]
variable {C : Fin n → Matrix (Fin n) (Fin n) ℂ} (c : ∀ i, WeightedIrreducibilityBounds R (C i))
include c
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem bounded_chain_coordinate {a} (h : {a | a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a}.Countable)
    (p : a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a) : WeightedIrreducibilityBounds (F^[5] R) a := by
  have := PolynomialMethods.K.automorphic_norm_condition.coordinate_row_pairing number_field_valuation_condition_holds_6 b
  have : ScaleDominates (coordinate_row_pairing b) n 0 := ⟨l⟩
  have : BoundedProjectionData ℂ (coordinate_row_pairing b) C 0 := ⟨fun y => c y.1 y.2.1 y.2.2.1⟩
  have d : bounded_automorphy_condition (A 40 R) fun a : Matrix (Fin n) (Fin n) ℂ => a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a := unary_relation_complexity_bound (coordinate_row_pairing b) 40
  exact fun i j => is_dependent_over_set_mono_1 (matrix_submodule.lie_102 (b.trans (le_expanded_bound_of_level_le 40 R)) (o097893 (coordinate_row_pairing b) _ 40) d h p (i, j, ())) ((iterate_bound_add 3 40 R).le.trans (generated_subring_le g (by omega) R))
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_nonvanishing_eval (l' : m ≤ R) {u : Fin m → Fin n → ℂ} (k : ∀ i, valuation_tuple_equivalent R (u i)) {x}
    (h : {x : Fin n → ℂ | (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i}.Countable)
    (p : (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i) : valuation_tuple_equivalent (F^[5] R) x := by
  have := PolynomialMethods.K.automorphic_norm_condition.coordinate_row_pairing number_field_valuation_condition_holds_6 b
  have : ScaleDominates (coordinate_row_pairing b) n 0 := ⟨l⟩
  have : ScaleDominates (coordinate_row_pairing b) m 0 := ⟨l'⟩
  have : BoundedProjectionData ℂ (coordinate_row_pairing b) C 0 := ⟨fun y => c y.1 y.2.1 y.2.2.1⟩
  have : BoundedProjectionData ℂ (coordinate_row_pairing b) u 0 := ⟨fun y => k y.1 y.2.1⟩
  have d : bounded_automorphy_condition (A 40 R) fun x : Fin n → ℂ => (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i := unary_relation_complexity_bound (coordinate_row_pairing b) 40
  exact fun i => is_dependent_over_set_mono_1 (matrix_submodule.lie_102 (b.trans (le_expanded_bound_of_level_le 40 R)) (o097893 (coordinate_row_pairing b) _ 40) d h p (i, ())) ((iterate_bound_add 3 40 R).le.trans (generated_subring_le g (by omega) R))
end
section
variable {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} (g : GradedFractionGenerators F) (s : EvenHeightInequalities R D.L)
include s
theorem succ_mul_choose {K : Type} [CommRing K] (i) : WeightedIrreducibilityBounds R ((D.L.c i).map (Int.cast : ℤ → K)) := fun j k => exists_int_eq_coordinate (s.2.2 i j k) (blm_100 s.1)
include g
theorem weighted_irreducibility_form {K : Type} [CommRing K] : WeightedIrreducibilityBounds (F (F R)) (scaled_mul_mem_filtration D.L K) := fun i j => dependent_map (Int.castRingHom K)
  (dependent_finset_sum g (definable_vector_combination g s.1) (((Finset.card_fin _).trans_le s.2.1).trans (diagonal_exponent_le_add_one g R)) fun k _ =>
    weighted_bounds_mul g s.1 ((Fintype.card_fin _).trans_le s.2.1) (succ_mul_choose (K := ℤ) s i) (succ_mul_choose s j) k k)
theorem valuation_approximation_of_dedekind (h : ∀ x, ∀ z ∈ U, ad D.L ℚ x *ᵥ z ∈ U) : InvariantLieSubalgebra (F^[7] R) U := by
  obtain ⟨a, p, q, r⟩ := eval_eq_zero_of_mapped_theta_vanishing h
  have := bounded_chain_coordinate g s.1 s.2.1 (succ_mul_choose s) (analytic_comparison_on_closure D) p
  exact invariant_lie_subalgebra_of_span g (contains_special_linear_iterate g s.1 5) (s.2.1.trans (up g R 0 5)) (r.trans (span_mono (forall_mem_range.2 fun j => ⟨q j, (this · j)⟩)))
theorem subobject_lie_subalgebra_bound {y} (h : D.complex_matrix_function_condition y) (k : valuation_tuple_equivalent R y) : InvariantLieSubalgebra (F (F R)) (D.subobject_of_weighted_submodule y) := by
  obtain ⟨W, p, q⟩ := mem_subobject_iff_orthogonal h
  have w : InvariantLieSubalgebra (F R) W := invariant_of_annihilator_description g s.1 s.2.1 (T := {block_mem_lie_algebra_iff y}) (forall_eq.2 fun i => dependent_map Complex.ofRealHom (k i)) fun l => (p l).trans (by simp)
  exact invariant_lie_subalgebra_of_annihilator g (definable_vector_combination g s.1) (s.2.1.trans (diagonal_exponent_le_add_one g R)) (T := {x ∈ W | valuation_tuple_equivalent (F R) x}) (fun _ => And.right) fun x =>
    (q x).trans ⟨fun a l c => a l c.1, fun a l c => ske_100 a (w c)⟩
variable (h : InvariantLieSubalgebra R U)
include h
theorem valuation_equivalent_of_ad_cube (c : U ≤ D.exists_common_valuation_denominator U) {x} (p : x ∈ exists_uniform_bound_of_small_sq_integral U) (q : ad D.L ℂ x ^ 3 = -ad D.L ℂ x) : valuation_tuple_equivalent (F^[5] R) x := by
  obtain ⟨m, l, u, k, e⟩ := exists_finite_spanning_family_1 (toc h)
  exact exists_nonvanishing_eval g s.1 s.2.1 (succ_mul_choose s) (l.trans s.2.1) k ((countable_ad_cube_eq_neg_ad c).mono fun x a => And.intro ((e x).1 a.1) a.2) (And.intro ((e x).2 p) q)
theorem orthogonal_lie_subalgebra_bound : InvariantLieSubalgebra (F (F R)) (D.exists_common_valuation_denominator U) :=
  invariant_lie_subalgebra_of_annihilator g (definable_vector_combination g s.1) (s.2.1.trans (diagonal_exponent_le_add_one g R)) (by rintro _ ⟨x, p, i, rfl⟩; exact weighted_irreducibility_of_even_height g s p.2 i) (mem_centralizer_iff_rows_orthogonal (fun _ => And.left) h)
theorem invariant_lie_subalgebra_of_extension : InvariantLieSubalgebra (F (F R)) (D.aev_100 U) := linear_map_bracket_condition h fun x p z q => subset_span ⟨subset_span ⟨x, p.1, z, q.1, rfl⟩, valuation_tuple_ad_mul_vec g s p.2 q.2⟩
theorem compatibility_factorial_bound {N} (d : D.subalgebra_compatibility U N) : D.subalgebra_compatibility U (F^[4] R).factorial := (projection_denominator_iff (Nat.factorial_pos _)).2 fun i => by
  obtain ⟨T, t, k⟩ := mat_100 g s.1 s.2.1 (toc h)
  obtain ⟨z, p, -⟩ := (projection_denominator_iff d.1).1 d i
  have e := exists_bounded_rational_witness k (fun _ => And.left) h i
  have c := (Fintype.card_fin _).trans_le s.2.1
  have v : ∀ x : {x ∈ U | valuation_tuple_equivalent R x}, valuation_tuple_equivalent (F^[3] R) (intermediate_field_of_polynomial_hypotheses (scaled_mul_mem_filtration D.L ℚ *ᵥ x)) := fun x =>
    tuple_equivalent_cast (valuation_tuple_equivalent_mul_vec g (contains_special_linear_iterate g s.1 2) (c.trans (up g R 0 2)) (weighted_irreducibility_form g s) (x.2.2.mono (up g R 0 2)))
  obtain ⟨w, a, o⟩ := (polynomial_expression_bound_map_of_monomials g.le (F^[3] R) _ _ _ _ ⊤ (contains_special_linear_iterate g s.1 3) (c.trans (up g R 0 3)) (by
    rintro (l | x); exacts [(t l l.2).mono (up g R 1 3), v x]) (by rintro (l | x); exacts [zero_is_dependent (blm_100 (contains_special_linear_iterate g s.1 3)), v x i])).2 z ((e z).2 p)
  exact ⟨w, (e w).1 a, fun j => (factorial_mem_prime_of_log_norm_bound (o j)).imp fun _ => And.left⟩
end
variable (h : domain_vector_condition F G)
include h
theorem is_semisimple_ad_of_commuting : rel_101 G := fun D R U V s => have g := h.1
  ⟨fun a => (invariant_lie_subalgebra_of_span g s.1 s.2.1 a).mono (h.valuation_le_aeval_pow R 2), fun a => (valuation_approximation_of_dedekind g s a).mono (h.valuation_le_aeval_pow R 7), fun _ a b => (subobject_lie_subalgebra_bound g s a b).mono (h.valuation_le_aeval_pow R 2), fun a =>
    ⟨fun b => (log_quadratic_bound g s.1 s.2.1 a b).mono (h.valuation_le_aeval_pow R 2), (orthogonal_lie_subalgebra_bound g s a).mono (h.valuation_le_aeval_pow R 2), (invariant_lie_subalgebra_of_extension g s a).mono (h.valuation_le_aeval_pow R 2),
      fun _ d => ⟨_, (coordinate_reduction_hom g (contains_special_linear_iterate g s.1 4)).trans (h.valuation_le_aeval_pow R 5), compatibility_factorial_bound g s a d⟩, fun _ p c i => is_dependent_over_set_mono_1 (dependent_of_injective_map Complex.ofRealHom Complex.ofReal_injective
        (valuation_equivalent_of_ad_cube g s a c (finite_scale_index.LT.A.root_coordinate_mem.2 p.2.2) (mem_of_coordinate_extension p.1) i)) (h.valuation_le_aeval_pow R 5), let ⟨m, φ, r, b, e⟩ := exists_nsmul_mem_lattice_span (finite_index_span_of_invariant a)
      ⟨m, φ, r, fun i j => exists_int_eq_coordinate (K := ℤ) ((b i j).trans (Int.ofNat_le.2 (((Nat.mul_le_mul_right _ s.2.1).trans (map_ring_bifiltration_exp_mul_exp g s.1)).trans (h.valuation_le_aeval_pow R 1))))
        ((blm_100 s.1).trans (h.valuation_le_aeval_pow R 0)), e⟩⟩⟩
theorem integral_polynomial_condition_holds_3 : valuation_tuple_of_ad_cube_eq_neg G := fun _ R _ s a c _ p q => (valuation_equivalent_of_ad_cube h.1 s a c p q).mono (h.valuation_le_aeval_pow R 5)
theorem frobenius_semilinear_generation : polynomial_relation_condition_16 G := fun R _ _ b _ => ⟨fun a => (finite_index_span_of_invariant a).trans (span_mono fun _ ⟨p, z, e, k⟩ => ⟨p, z, e, fun i =>
    (k i).trans (Int.ofNat_le.2 ((coordinate_reduction_map h.1 b).trans (h.valuation_le_aeval_pow R 1)))⟩),
  fun a => le_trans a (span_mono (by rintro _ ⟨p, z, rfl, k⟩; exact ⟨p, fun i => exists_int_eq_coordinate (k i) (blm_100 b)⟩))⟩
theorem is_transcendence_basis_sum_elim : field_valuation_condition_2 G := fun R σ _ S b c s => by
  have g := h.1
  obtain ⟨f, k, -⟩ := exists_bounded_conjugate_fields R {z | is_dependent_over_set R z} b fun _ => id
  obtain ⟨m, l, u, p, i, q⟩ := pro_100 f s
  have : ScaleDominates (coordinate_row_pairing b) {z : ℂ | is_dependent_over_set R z}.ncard 1 := ⟨k⟩
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card σ) 0 := ⟨c⟩
  replace l : m ≤ F R := l.trans ((o097893 (coordinate_row_pairing b) _ 9).trans (g.le R))
  obtain ⟨t, a, j, e⟩ := exists_lattice_of_bounded_denominators (S := S) i (fun k => subset_span (p k)) (F (F R)).factorial_pos fun x o => by
    obtain ⟨z, r⟩ := q x o
    obtain ⟨w, r', v⟩ := (polynomial_expression_bound_map_of_monomials g.le (F R) (Fin m) σ (of u)ᵀ x ⊤ (definable_vector_combination g b) ((Fintype.card_fin m).trans_le l)
      (fun i k => is_dependent_over_set_mono_1 (s _ (p k) i) (diagonal_exponent_le_add_one g R)) ((s x o).mono (diagonal_exponent_le_add_one g R))).2 z ((aeval_preserves_congruence u z).trans r)
    exact ⟨w, (aeval_preserves_congruence u w).symm.trans r', fun k => (factorial_mem_prime_of_log_norm_bound (v k)).imp fun _ => And.left⟩
  obtain ⟨β, w⟩ := exists_basis_of_independent_span j e
  have d : ((F (F R)).factorial : ℤ) ≤ (F^[3] R : ℕ) := Int.ofNat_le.2 (coordinate_reduction_hom g (contains_special_linear_iterate g b 2))
  refine ⟨m, l.trans (h.valuation_le_aeval_pow R 1), β, fun j => ?_⟩
  have def_100 := contains_special_linear_iterate g b 3
  have v := fun k => is_dependent_over_set_mul g def_100 (exists_int_eq_coordinate (K := ℚ) ((a j k).trans d) (blm_100 def_100))
    (dependent_inv (exists_int_eq_coordinate (K := ℚ) (c := ((F (F R)).factorial : ℕ)) ((Nat.abs_cast _).trans_le d) (blm_100 def_100)))
  simp only [Int.cast_natCast] at v
  have z := valuation_tuple_equivalent_mul_vec g (definable_vector_combination g def_100) (M := (of u)ᵀ) (((Fintype.card_fin m).trans_le l).trans (up g R 1 4))
    (fun i k => is_dependent_over_set_mono_1 (s _ (p k) i) (up g R 0 4)) (tuple_equivalent_cast v)
  rw [w, ← aeval_preserves_congruence]
  exact z.mono (h.valuation_le_aeval_pow R 5)

end PolynomialMethods.prime_finset_condition_6.ProjectivePolynomial
