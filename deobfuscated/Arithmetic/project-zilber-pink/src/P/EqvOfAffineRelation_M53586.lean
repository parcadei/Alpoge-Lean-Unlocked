import P.PowerSeriesEvaluationCondition_M24435
import P.IsDependentOverSetMono_M79974
import P.AevalPreservesCongruence_M79556

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.estimate_le_of_index_le
open Set AckermannBounds_1
variable {K : Type} [Field K] {R k : ℕ}
theorem finite_dependent_elements [CharZero K] (R : ℕ) : {z : K | is_dependent_over_set R z}.Finite := by
  classical
  refine (Polynomial.bUnion_roots_finite (algebraMap ℤ K) R (finite_Icc (-R : ℤ) R)).subset fun z ⟨P, o, d, c, e⟩ => ?_
  exact mem_biUnion (show P ∈ {f : Polynomial ℤ | _ ∧ ∀ i, _} from ⟨d, fun i => abs_le.1 (c i)⟩) (Multiset.mem_toFinset.2
    (Polynomial.mem_aroots.2 ⟨o, e⟩))
theorem dependent_set_iterate_bound (h : 2 ≤ R) : RingOperationFiltration fun c => {z : K | is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[4 * c] R) z} := by
  have i : ∀ c, ∀ z : ℤ, |z| ≤ 1 → is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[c] R) (z : K) := fun c z a =>
    have := h.trans (le_iterate_bounded_step c R); exists_int_eq_coordinate (a.trans (by omega)) (by omega)
  refine ⟨⟨by simpa using i 0 0 (by simp), by simpa using i 0 1 (by simp)⟩, fun c a p => ?_⟩
  simp only [mul_add, add_comm (4 * c), mul_one, Function.iterate_add_apply, mem_setOf_eq]
  exact ⟨is_dependent_over_set_mono_1 p (le_iterate_bounded_step 4 _), by simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using dependent_mul (i _ (-1) (by simp)) p (h.trans (le_iterate_bounded_step _ R)),
    fun b q => ⟨dependent_add_1 p q (h.trans (le_iterate_bounded_step _ R)), dependent_mul p q (h.trans (le_iterate_bounded_step _ R))⟩⟩
variable {T : EvenAutomorphicFunctionConditions K} {α β : Type} [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β] {w w' : T.W} {a a' : α}
theorem period_equiv_of_conjugate {R' : ℕ} (h : Eqv T R' w a w' a') (l : R ≤ R') : Eqv T R w a w' a' := fun P Q p q => h P Q (closed_projective_embedding_mono p l) (closed_projective_embedding_mono q l)
theorem eqv_of_affine_relation (c : smooth_transition_chain_rule K α ≤ 2 * R) (h : AffineRelationSystem (T.r w) (T.r w') (is_algebraic_of_mem_adjoin_1 ((ack 4)^[5] R) (exists_prime_support_log_norm_le {z | is_dependent_over_set R z} (WeightedAutomorphyFactor.e a) (WeightedAutomorphyFactor.e a')))) :
    Eqv T R w a w' a' := fun P Q p q => by
  have l : R + smooth_transition_chain_rule K α + 1 + (R + 1) ^ smooth_transition_chain_rule K α ≤ ack 4 (ack 4 (ack 4 (ack 4 (ack 4 R)))) := by
    have b := determinant_equations_of_local_bounds (le_refl R)
    have := (Nat.pow_le_pow_left (Nat.succ_le_of_lt (@Nat.lt_two_pow_self R)) (smooth_transition_chain_rule K α)).trans ((pow_mul 2 _ _).ge.trans
      (exists_adjoin_generator_smul_sq (le_sub_inv_mul_of_margin (y := ack 4 R) (by omega) (by omega))))
    have := determinant_equations_of_local_bounds (determinant_equations_of_local_bounds (determinant_equations_of_local_bounds b))
    have := determinant_equations_of_local_bounds (le_refl (ack 4 (ack 4 (ack 4 (ack 4 R)))))
    simp only [Nat.succ_eq_add_one] at *
    omega
  exact h _ (up (eval_mem_weight_filtration _ _ p.1 p.2) l) _ (up (eval_mem_weight_filtration _ _ q.1 q.2) l)
variable (ρ : ∀ w, CanonicalAnticommutationRelations (T.r w))
include ρ
theorem estimate_of_scale_separation (o : 2 ≤ R) (l : R ≤ k) (c : smooth_transition_chain_rule K α ≤ k) (h : Eqv T ((ack 4)^[9] k) w a w' a') :
    AffineRelationSystem (T.r w) (T.r w') (is_algebraic_of_mem_adjoin_1 k (exists_prime_support_log_norm_le {z | is_dependent_over_set R z} (WeightedAutomorphyFactor.e a) (WeightedAutomorphyFactor.e a'))) := by
  have b := determinant_equations_of_local_bounds (le_refl k)
  have e := exists_adjoin_generator_smul_sq (le_sub_inv_mul_of_margin (x := 2 * k + 2 + 1) (z := smooth_transition_chain_rule K α + 2) b (by omega))
  have t : ∀ P : MvPolynomial (WeightedAutomorphyFactor.ι K α) K, P.totalDegree ≤ 2 ^ (2 * k + 2) ∧ (∀ m, is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[4 * 2 ^ ((2 * k + 2 + 1) * (smooth_transition_chain_rule K α + 2))] R)
      (P.coeff m)) → ZeroFreePolydisc ((ack 4)^[9] k) P := fun P p => ⟨p.1.trans (le_one_sub_inv_mul (exists_adjoin_generator_smul_sq (y := ack 4 k) (by omega)) 7), fun m => is_dependent_over_set_mono_1 (p.2 m)
        ((iterate_le_ackermann _ R).trans (ack_mono_right 4 (le_trans (by
          have : _ ≤ ack 4 (ack 4 (ack 4 (ack 4 k))) := le_one_sub_inv_mul l 4
          omega) (determinant_equations_of_local_bounds (determinant_equations_of_local_bounds (determinant_equations_of_local_bounds (determinant_equations_of_local_bounds (le_refl (ack 4 (ack 4 (ack 4 (ack 4 k))))))))))))⟩
  refine paired_evaluation_image_bound _ _ (ρ w) (ρ w') (dependent_set_iterate_bound o) ?_
  rintro _ ⟨P, p, rfl⟩ _ ⟨Q, q, rfl⟩
  exact h P Q (t P p) (t Q q)
variable [CharZero K] (c : ∀ w w', Core (T.r w) (T.r w'))
include c
theorem exists_equiv_extension (o : 2 ≤ R) (p : smooth_transition_chain_rule K α ≤ R) (q : smooth_transition_chain_rule K β ≤ R) (h : Eqv T ((ack 4)^[7 * smooth_transition_chain_rule K β + 14] R) w a w' a') (b : β) :
    ∃ b', Eqv T R w (a, b) w' (a', b') := by
  rw [show 7 * smooth_transition_chain_rule K β + 14 = 9 + (7 * smooth_transition_chain_rule K β + 5) by omega, Function.iterate_add_apply] at h
  have := estimate_of_scale_separation ρ o (le_one_sub_inv_mul le_rfl _) (le_one_sub_inv_mul p _) h
  rw [Function.iterate_add_apply] at this
  obtain ⟨b', t⟩ := arithmetic_bounds_of_common_scale (ρ w) (ρ w') (c w w') (((finite_dependent_elements R).image _).union (finite_range _)) (WeightedAutomorphyFactor.e b) Finset.univ _ this
  refine ⟨WeightedAutomorphyFactor.e.symm b', eqv_of_affine_relation ((Fintype.card_sum.trans_le (add_le_add p q)).trans (two_mul R).ge) (t.mono (subspace_divisor_of_le ?_))⟩
  rintro _ (m | ⟨i | i, rfl⟩)
  exacts [.inl (.inl m), .inl (.inr ⟨i, rfl⟩), .inr ⟨i, by simp, Prod.ext rfl (congrFun (WeightedAutomorphyFactor.e.apply_symm_apply b').symm i)⟩]
theorem automorphic_norm_of_valuation : PolynomialMethods.K.automorphic_norm_condition T := fun _ _ _ _ R o p q _ _ _ _ h =>
  have : 65536 ≤ R := o
  exists_equiv_extension ρ c (by omega) p q (period_equiv_of_conjugate h (iterate_ack_le_higher_ack (by omega) (by omega)))
end PolynomialMethods.estimate_le_of_index_le
