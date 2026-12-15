import P.PadicComplexValuation_M96989
import P.PolynomialExpressionBoundMapOfMonomial_M01514
set_option autoImplicit false

namespace ArithmeticPolynomials_5.C
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.IntegralPolynomialCoordinates ArithmeticProjectorData Height
open E291425 (base_field)
open ValuedFieldExtensions_6 (affineHeight_1 translated_modular_norm affine_height_embedding_1)
open Fintype (card)
noncomputable section
variable {γ : Type} {g : ℕ}

theorem integrality_bound_step {j R a : ℕ} (h : Le j R (a + 3)) : Le (j + 4) R (integrality_degree_bound_2 a a) :=
  (((h.add h).mono (Nat.le_succ _)).pow ((h.mul h).mul ((Le.exists_exponential_counting_parameters (a := 4)).mul h))).hei_100
    ((Nat.pow_le_pow_left (show a + a + 3 ≤ a + 3 + (a + 3) by omega) _).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show a + 2 ≤ a + 3 by omega) 3)).trans_eq (by ring))))
theorem normalized_inverse_mono {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded_1 a p) (l : a ≤ b) : Bounded_1 b p :=
  ⟨h.1.trans l, h.2.trans (Nat.pow_le_pow_right two_pos l)⟩
theorem bounded_rename_of_injective {σ τ : Type} {f : σ → τ} (i : Function.Injective f) {p : MvPolynomial σ ℤ} (h : Bounded_1 g p) :
    Bounded_1 g (rename f p) := ⟨(totalDegree_rename_le f p).trans h.1, (sum_nat_abs_coeff_rename_injective i p).trans_le h.2⟩
theorem char_zero_of_base_field (Ω : Type) [Field Ω] [Algebra base_field Ω] : CharZero Ω := charZero_of_injective_algebraMap (algebraMap base_field Ω).injective
theorem gen {P : field_predicate (Option γ)} (h : expression_bound_condition g P) (c : γ → base_field) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra base_field Ω] {a : Ω}
    (t : ¬IsAlgebraic base_field a) : ∃ μ, Bounded_1 (integrality_degree_bound_2 g g) μ ∧ homogeneous_gluing_base_change c μ ≠ 0 ∧
      ∀ (Ω' : Type) [Field Ω'] [IsAlgClosed Ω'] [Algebra base_field Ω'] (b : Ω'), Polynomial.aeval b (homogeneous_gluing_base_change c μ) ≠ 0 →
        (P Ω' (fun o => o.elim b fun j => algebraMap base_field Ω' (c j)) ↔ P Ω fun o => o.elim a fun j => algebraMap base_field Ω (c j)) := by
  obtain ⟨ι, κ, _, _, Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := h
  have := char_zero_of_base_field Ω
  obtain ⟨μ, R, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := ArithmeticPolynomials_5.finrank_add_one_of_cyclic_ker _ ι κ Ω g g Y (fun o : Option γ => o.elim a fun j => algebraMap base_field Ω (c j)) mixed_anticommutator_eq_scaled_delta y2
  refine ⟨μ, normalized_inverse_mono r1 (Nat.sub_le _ _), fun z => r2 ((aeval_homogeneous_base_change a).symm.trans (by rw [z, map_zero])), fun Ω' _ _ _ b n => ?_⟩
  have := char_zero_of_base_field Ω'
  rw [h_le_4472, h_le_4472]
  exact mul_pow_add_sq_le Ω' _ (fun z => n ((aeval_homogeneous_base_change b).trans z)) fun r m => (aeval_homogeneous_base_change b).symm.trans (by
    rw [show homogeneous_gluing_base_change c r = 0 from by_contra fun z => t ⟨_, z, (aeval_homogeneous_base_change a).trans (add_le_mul_add_div r m).2⟩, map_zero])
theorem expression_bound_aeval_ne_zero (d : FieldPredicateClosure) {μ : MvPolynomial γ ℤ} (h : Bounded_1 g μ) : expression_bound_condition (g + 2) fun Ω _ (c : γ → Ω) => aeval c μ ≠ 0 := by
  have a : PadicComplexValuation (τ := Empty) g fun Ω _ (c : γ → Ω) => C (aeval c μ) :=
    ⟨_, bounded_rename_of_injective Sum.inr_injective h, fun Ω _ c => const_aeval_eq_aeval_rename_inr c μ⟩
  have b := d.ne a
  rw [Fintype.card_eq_zero, add_zero] at b
  exact d.iff (fun Ω _ c => by simp only [eval_C, exists_const]) b
theorem defect_eq_dim_sub_of_is_least {R : Finset (MvPolynomial γ ℤ)} (h : ∀ r ∈ R, Bounded_1 g r) :
    expression_bound_condition g fun Ω _ (c : γ → Ω) => ∀ r ∈ R, aeval c r = 0 :=
  ⟨Empty, R, inferInstance, inferInstance, fun r => rename Sum.inl r.1, Fintype.card_eq_zero.trans_le g.zero_le,
    fun r => bounded_rename_of_injective Sum.inl_injective (h _ r.2), fun Ω _ c => by
      simp only [mv_polynomial_family_specialization, aeval_rename, Sum.elim_comp_inl, exists_const, Subtype.forall]⟩
theorem exi_106 (d : FieldPredicateClosure) {P : field_predicate γ} (h : expression_bound_condition g P) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {c : γ → F} (n : ¬P F c) :
    ∃ N : field_predicate γ, expression_bound_condition (2 * integrality_degree_bound_2 g g + 2) N ∧ N F c ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (c' : γ → Ω), N Ω c' → ¬P Ω c' := by
  obtain ⟨ι, κ, _, _, Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := h
  obtain ⟨μ, R, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := ArithmeticPolynomials_5.finrank_add_one_of_cyclic_ker _ ι κ F g g Y c mixed_anticommutator_eq_scaled_delta y2
  have a := d.and (expression_bound_aeval_ne_zero d (normalized_inverse_mono r1 (Nat.sub_le _ _))) (defect_eq_dim_sub_of_is_least fun r m => (add_le_mul_add_div r m).1)
  rw [add_right_comm, ← two_mul] at a
  exact ⟨_, a, ⟨r2, fun r m => (add_le_mul_add_div r m).2⟩, fun Ω _ _ _ c' u p => n ((h_le_4472 F c).2 ((mul_pow_add_sq_le Ω c' u.1 u.2).1 ((h_le_4472 Ω c').1 p)))⟩
theorem eval_weighted_scaling (K : translated_modular_norm) (x : K.F) : logHeight ![1, x] = Module.finrank ℚ K.F * affineHeight_1 ![1, (x : base_field)] := by
  rw [show ![1, (x : base_field)] = fun i => ((![1, x] i : K.F) : base_field) from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), affine_height_embedding_1,
    mul_div_cancel₀ _ (AlgebraicCoordinates_1.number_field_finrank_pos K.F).ne']
theorem affine_height_nat_le (n : ℕ) : affineHeight_1 ![1, (n : base_field)] ≤ n + 1 := by
  have := log_height_one_nat_le (K := (translated_modular_norm.gen ![0]).F) n
  rw [eval_weighted_scaling] at this
  exact le_of_mul_le_mul_left this (AlgebraicCoordinates_1.number_field_finrank_pos _)
theorem affine_height_root_le [Fintype γ] {μ : MvPolynomial (Option γ) ℤ} (b : Bounded_1 g μ) {c : γ → base_field} (n : homogeneous_gluing_base_change c μ ≠ 0) {a : base_field}
    (h : (homogeneous_gluing_base_change c μ).eval a = 0) : affineHeight_1 ![1, a] ≤ g + (2 ^ g : ℕ) + g * ∑ j, affineHeight_1 ![1, c j] := by
  obtain ⟨K, a, c, rfl, rfl⟩ : ∃ (K : translated_modular_norm) (a' : K.F) (c' : γ → K.F), a = algebraMap K.F base_field a' ∧ c = algebraMap K.F base_field ∘ c' :=
    ⟨.gen fun o : Option γ => o.elim a c, ⟨_, translated_modular_norm.coordinate_mem_generated_field _ none⟩, fun j => ⟨_, translated_modular_norm.coordinate_mem_generated_field _ (some j)⟩, rfl, rfl⟩
  rw [← map_homogeneous_gluing] at n h
  have := coordinate_derivative_of_simple_root b.1 b.2 (fun z => n (by rw [z, Polynomial.map_zero])) ((algebraMap K.F base_field).injective
    ((Polynomial.eval_map_apply _ _).symm.trans (h.trans (map_zero _).symm)))
  simp only [eval_weighted_scaling] at this
  rw [← Finset.mul_sum, mul_left_comm, ← mul_add] at this
  exact le_of_mul_le_mul_left this (AlgebraicCoordinates_1.number_field_finrank_pos _)

theorem symplectic_similitude_product_transport : square_corner_polynomial_hypothesis := fun γ _ g P c H l d H1 hc al => by
  classical
  obtain ⟨t, ht⟩ : ∃ t : AlgebraicClosure (RatFunc base_field), ¬IsAlgebraic base_field t :=
    ⟨algebraMap (RatFunc base_field) _ RatFunc.X, (transcendental_algebraMap_iff (RingHom.injective _)).2 RatFunc.transcendental_X⟩
  obtain ⟨μ, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := gen d c ht
  have e := integrality_bound_step (Le.measure_singleton_eq_zero (j := 0) (show g + 3 ≤ T 0 g from Nat.add_le_add_left (by norm_num) g))
  generalize integrality_degree_bound_2 g g = n at m1 e
  have b : 2 ^ n + n * (g + 1) ≤ T 6 g := flat_local_transfer_1 6 0 (Le.add (fun r => Nat.pow_le_pow_right two_pos (e r))
    (e.mul (Le.measure_singleton_eq_zero (Nat.add_le_add_left (by norm_num) g))))
  refine ⟨(homogeneous_gluing_base_change c μ).roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    (nat_degree_gluing_le.trans (m1.1.trans (flat_local_transfer_1 4 0 e)))), fun a m => ?_, fun a p => Multiset.mem_toFinset.2 ((Polynomial.mem_roots dot_product_singleton_words).2
      (by_contra fun z => ht (al _ t ((ad_cube_apply_eq_ad_apply base_field a (by rwa [Polynomial.coe_aeval_eq_eval])).1 p))))⟩
  have s : ∑ j, affineHeight_1 ![1, c j] ≤ g * H := (Finset.sum_le_card_nsmul _ _ H fun j _ => hc j).trans (by
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by linarith))
  refine ((affine_height_root_le m1 dot_product_singleton_words ((Polynomial.mem_roots dot_product_singleton_words).1 (Multiset.mem_toFinset.1 m))).trans ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left s n.cast_nonneg, mul_le_mul_of_nonneg_left H1 n.cast_nonneg,
    mul_le_mul_of_nonneg_left H1 (2 ^ n : ℕ).cast_nonneg]

end
end ArithmeticPolynomials_5.C
