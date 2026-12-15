import P.EqvOfAffineRelation_M53586
import P.MapAevalEqZeroOfKerLe_M92392

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.estimate_le_of_index_le
open Set AckermannBounds_1 MvPolynomial
attribute [local irreducible] exists_uniform_valuation_bound_of_is_algebraic
variable {K : Type} [Field K] {R x : ℕ}
theorem zero_free_polydisc_sub {σ : Type} {P Q : MvPolynomial σ K} (p : ZeroFreePolydisc R P) (q : ZeroFreePolydisc R Q) (o : 2 ≤ R) : ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[8] R) (P - Q) :=
  ⟨(totalDegree_sub P Q).trans ((max_le p.1 q.1).trans (le_iterate_bounded_step 8 R)), fun m => by
    have g := (dependent_set_iterate_bound (K := K) o).st
    rw [sub_eq_add_neg]
    exact ((g 1 _ (g 0 _ (p.2 m)).1).2.2 _ (g 0 _ (q.2 m)).2.1).1⟩
theorem period_mul_vec_eq_zero {σ : Type} [Fintype σ] {P : MvPolynomial σ K} (p : ZeroFreePolydisc R P) (o : 2 ≤ R) (i : σ) : ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[4] R) (pderiv i P) :=
  ⟨(total_degree_pderiv_le_1 i P).trans (p.1.trans (le_iterate_bounded_step 4 R)), fun m => by
    rw [coeff_pderiv]
    by_cases h : m + Finsupp.single i 1 ∈ P.support
    · have := generated_sup_and_bound p.1 h i
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
      exact dependent_mul (p.2 _) (by simpa using exists_int_eq_coordinate (K := K) (c := m i + 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega : 1 ≤ R)) o
    · rw [notMem_support_iff.1 h, zero_mul]; exact zero_is_dependent ((by omega : 1 ≤ R).trans (le_iterate_bounded_step 4 R))⟩
theorem mul_le_pow_add {a b : ℕ} (p : a ≤ x) (q : b ≤ x) : a * b ≤ exists_uniform_valuation_bound_of_is_algebraic x := (Nat.mul_le_mul (by omega) (by omega)).trans (reduced_gram_coordinate_bound x)
variable {T : EvenAutomorphicFunctionConditions K} {α β : Type} [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β] {w : T.W} (a : α)
def Gen_100 (R : ℕ) (a : α) : Set (Polynomial K) := map_aeval_eq_zero_of_ker_le (WeightedAutomorphyFactor.e a) '' {P | ZeroFreePolydisc R P}
theorem eval_linearized_chart (P : MvPolynomial (WeightedAutomorphyFactor.ι K (α × K)) K) (t : K) : (map_aeval_eq_zero_of_ker_le (WeightedAutomorphyFactor.e a) P).eval t = PolynomialMethods.ev (a, t) P :=
  (eval_specialization_eq_eval_1 _ P t).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
variable {a} in
theorem polynomial_relation_mono {R' : ℕ} (l : R ≤ R') : polynomial_relation_of_integral (K := K) (Gen_100 R a) ⊆ polynomial_relation_of_integral (Gen_100 R' a) := fun _ ⟨f, ⟨P, p, e⟩, h⟩ => ⟨f, ⟨P, closed_projective_embedding_mono p l, e⟩, h⟩
variable [CharZero K]
theorem projector_data_of_specialized_root {b : β} (h : ∀ j, WeightedAutomorphyFactor.e (K := K) b j ∈ polynomial_relation_of_integral (Gen_100 R a)) : ArithmeticProjectorData K R a b := fun j => by
  obtain ⟨_, ⟨P, p, rfl⟩, o, e⟩ := h j
  exact ⟨P, p, eval_linearized_chart a P _ ▸ e, (not_forall.1 (mt (Polynomial.zero_of_eval_zero _) o)).imp fun t n => eval_linearized_chart a P t ▸ n⟩
theorem ncard_dependent_set_le (R : ℕ) : {z : K | is_dependent_over_set R z}.ncard ≤ exists_uniform_valuation_bound_of_is_algebraic^[3] R := by
  have f := is_polynomial_map.fin (d := R) (finite_Icc (-R : ℤ) R)
  have t := relation_card_le_card_mul_degree (f.image (Polynomial.map (algebraMap ℤ K)))
  have := reduced_gram_coordinate_bound R
  have s : {z : K | is_dependent_over_set R z} ⊆ polynomial_relation_of_integral (Polynomial.map (algebraMap ℤ K) '' is_polynomial_map R (Icc (-R : ℤ) R)) := fun z ⟨P, o, d, c, e⟩ =>
    ⟨_, ⟨P, ⟨d, fun i => abs_le.1 (c i)⟩, rfl⟩, (Polynomial.map_ne_zero_iff (algebraMap ℤ K).injective_int).2 o,
      (Polynomial.eval_map_algebraMap P z).trans e⟩
  refine (ncard_le_ncard s t.1).trans ((t.2 R (by
      rintro _ ⟨P, p, rfl⟩; exact Polynomial.natDegree_map_le.trans p.1)).trans (mul_le_pow_add ((ncard_image_le f).trans
        ((ncard_polynomial_maps_le (finite_Icc _ _) R).trans (pow_le_span_bounded_monomials (x := exists_uniform_valuation_bound_of_is_algebraic R) ?_ (by nlinarith)))) (le_iterate_bounded_step 2 R)))
  rw [← Finset.coe_Icc, ncard_coe_finset, Int.card_Icc]
  have : 2 * R ≤ exists_uniform_valuation_bound_of_is_algebraic R := by nlinarith
  omega
theorem generated_in_degree_bound (c : smooth_transition_chain_rule K α ≤ R) : (Gen_100 (K := K) R a).Finite ∧ (polynomial_relation_of_integral (K := K) (Gen_100 R a)).ncard ≤ exists_uniform_valuation_bound_of_is_algebraic^[5] R := by
  obtain ⟨f, n⟩ := finite_polynomial_value_bound (σ := WeightedAutomorphyFactor.ι K α ⊕ Unit) (finite_dependent_elements (K := K) R) R
  exact ⟨f.image _, ((relation_card_le_card_mul_degree (f.image _)).2 R (by rintro _ ⟨P, p, rfl⟩; exact (linearized_chart_nat_degree_le _ P).trans p.1)).trans (mul_le_pow_add
    ((ncard_image_le f).trans (n.trans (pow_le_span_bounded_monomials ((ncard_dependent_set_le R).trans (Nat.le_add_right _ 2)) ((pow_le_span_bounded_monomials (x := R) (by omega)
      (by rw [Fintype.card_sum]; exact add_le_add c (by simp))).trans ((le_iterate_bounded_step 2 _).trans (Nat.le_add_right _ 2)))))) (le_iterate_bounded_step 4 R))⟩
theorem tendsto_of_flat_valuation_transfer (o : One (T.r w)) (l : 45 ≤ x) (c : smooth_transition_chain_rule K α < x) (z : K) :
    (z ∈ polynomial_relation_of_integral (Gen_100 (ack 4 (ack 4 x)) a) ∨ ¬ {z' | Eqv T x w (a, z) w (a, z')}.Countable) ∧
      ∃ z' ∈ polynomial_relation_of_integral (Gen_100 (ack 4 (ack 4 x)) a), Eqv T x w (a, z) w (a, z') := by
  have e : exists_uniform_valuation_bound_of_is_algebraic^[8] (exists_uniform_valuation_bound_of_is_algebraic^[8] (exists_uniform_valuation_bound_of_is_algebraic^[8] x)) ≤ ack 4 (ack 4 x) := (iterate_le_ackermann 24 x).trans (ack_mono_right 4 (le_trans (by omega) (determinant_equations_of_local_bounds le_rfl)))
  have y := le_iterate_bounded_step 8 x
  by_cases h : z ∈ polynomial_relation_of_integral (Gen_100 (exists_uniform_valuation_bound_of_is_algebraic^[8] x) a)
  · exact have := polynomial_relation_mono ((le_iterate_bounded_step 8 _).trans ((le_iterate_bounded_step 8 _).trans e)) h; ⟨.inl this, z, this, fun _ _ _ _ => .rfl⟩
  obtain ⟨f, n⟩ := generated_in_degree_bound a (c.le.trans y)
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, z', h_le_4472, distinguished_value_2⟩ := o.field_tower_derivation_property_of_uniformity _ f z h
  have t : Y ⊆ {z' | Eqv T x w (a, z) w (a, z')} := fun z' m P Q p q => by
    have := mixed_anticommutator_eq_scaled_delta z' m _ ⟨_, zero_free_polydisc_sub p q (by omega), rfl⟩
    rwa [eval_linearized_chart, eval_linearized_chart, PolynomialMethods.ev, PolynomialMethods.ev, map_sub, map_sub, ← o.sub, ← o.sub] at this
  refine ⟨.inr (mt (·.mono t) y2), z', polynomial_relation_mono e ?_, t h_le_4472⟩
  generalize exists_uniform_valuation_bound_of_is_algebraic^[8] x = s at *
  have u := le_iterate_bounded_step 8 s
  obtain ⟨m, b, rfl⟩ | ⟨_, ⟨P, p, rfl⟩, _, ⟨Q, q, rfl⟩, _, b, d⟩ := distinguished_value_2
  · have := (b.trans n).trans (iterate_le_iterate_of_le (show 5 ≤ 8 by omega) s)
    exact ⟨Polynomial.X - .C (m : K), ⟨_, zero_free_polydisc_sub (R := exists_uniform_valuation_bound_of_is_algebraic^[8] s) (zero_free_polydisc_variable (by omega) (.inr ())) (zero_free_polydisc_const (exists_int_eq_coordinate (c := m)
      (abs_le.2 ⟨by omega, by omega⟩) (by omega))) (by omega), by simp [map_aeval_eq_zero_of_ker_le]⟩, Polynomial.X_sub_C_ne_zero _, by simp⟩
  have r := zero_free_polydisc_mul_1 (σ := WeightedAutomorphyFactor.ι K α ⊕ Unit) (by rw [Fintype.card_sum, Fintype.card_unit]; exact c.trans_le y) p q (by omega)
  refine ⟨_, ?_, d⟩
  obtain rfl | rfl := b
  · exact ⟨_, closed_projective_embedding_mono (period_mul_vec_eq_zero r (by omega) _) (iterate_le_iterate_of_le (show 4 ≤ 8 by omega) (exists_uniform_valuation_bound_of_is_algebraic^[8] s)), by rw [chart_pderiv_eq_derivative, map_mul]⟩
  · exact ⟨_, zero_free_polydisc_sub (R := exists_uniform_valuation_bound_of_is_algebraic^[8] s) r (zero_free_polydisc_const (exists_int_eq_coordinate (c := 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega))) (by omega), by simp⟩
end PolynomialMethods.estimate_le_of_index_le
