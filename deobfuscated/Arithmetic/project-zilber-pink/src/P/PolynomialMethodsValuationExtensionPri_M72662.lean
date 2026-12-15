import P.NumberFieldValuationConditionHolds_M39409
import P.TendstoOfFlatValuationTransfer_M13585

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.estimate_le_of_index_le
open Set AckermannBounds_1 MvPolynomial
attribute [local irreducible] exists_uniform_valuation_bound_of_is_algebraic
variable {K : Type} [Field K] [CharZero K] {R : ℕ} {T : EvenAutomorphicFunctionConditions K} {α β : Type} [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β] {w : T.W} (a : α)
variable (ρ : ∀ w, CanonicalAnticommutationRelations (T.r w)) (c : ∀ w w', Core (T.r w) (T.r w'))
include ρ c
theorem lift (o : 2 ≤ R) (p : smooth_transition_chain_rule K α ≤ R) (q : smooth_transition_chain_rule K β ≤ R) (b : β) (j) {z : K}
    (h : Eqv T ((ack 4)^[7 * smooth_transition_chain_rule K β + 14] R) w (a, WeightedAutomorphyFactor.e (K := K) b j) w (a, z)) : ∃ b' : β, Eqv T R w (a, b) w (a, b') ∧
      WeightedAutomorphyFactor.e b' j = z ∧ ∀ i, WeightedAutomorphyFactor.e (K := K) b i ∈ polynomial_relation_of_integral (Gen_100 R a) → WeightedAutomorphyFactor.e (K := K) b' i ∈ polynomial_relation_of_integral (Gen_100 R a) := by
  have l : smooth_transition_chain_rule K (α × K) ≤ 2 * R := Fintype.card_sum.trans_le ((add_le_add p (show smooth_transition_chain_rule K K ≤ R from
    Fintype.card_unit.trans_le (by omega))).trans (two_mul R).ge)
  rw [show 7 * smooth_transition_chain_rule K β + 14 = 9 + (7 * smooth_transition_chain_rule K β + 5) by omega, Function.iterate_add_apply] at h
  have := estimate_of_scale_separation ρ o (le_one_sub_inv_mul le_rfl _) (le_one_sub_inv_mul (y := ack 4 R) (l.trans (le_trans (by omega) (determinant_equations_of_local_bounds le_rfl))) (7 * smooth_transition_chain_rule K β + 4)) h
  rw [Function.iterate_add_apply] at this
  obtain ⟨b', t⟩ := arithmetic_bounds_of_common_scale (ρ w) (ρ w) (c w w) (((finite_dependent_elements R).image _).union (finite_range _)) (WeightedAutomorphyFactor.e b) Finset.univ _ this
  obtain ⟨b', rfl⟩ := (WeightedAutomorphyFactor.e (K := K) (α := β)).surjective b'
  refine ⟨b', eqv_of_affine_relation ((Fintype.card_sum.trans_le (add_le_add p q)).trans (two_mul R).ge) (t.mono (subspace_divisor_of_le ?_)), sub_eq_zero.1
    ((t.z (ρ w) (ρ w) annihilate_creation_prod_of_vanish _ (up (fg_adjoin_and_is_transcendence_basis (k := 0) (exists_valuation_adapted_coordinates (.inr ⟨j, by simp, rfl⟩)) (exists_valuation_adapted_coordinates (.inl (.inr ⟨.inr (), rfl⟩)))) (le_one_sub_inv_mul o _))).1 (sub_self _)),
    fun i ⟨_, ⟨P, u, e⟩, v, s⟩ => ⟨_, ⟨P, u, e⟩, v, ?_⟩⟩
  · rintro _ (m | ⟨i | i, rfl⟩)
    exacts [.inl (.inl m), .inl (.inr ⟨.inl i, rfl⟩), .inr ⟨i, by simp, rfl⟩]
  have g : Eqv T R w (a, WeightedAutomorphyFactor.e (K := K) b i) w (a, WeightedAutomorphyFactor.e (K := K) b' i) := eqv_of_affine_relation l (t.mono (subspace_divisor_of_le (by
    rintro _ (m | ⟨i | _, rfl⟩)
    exacts [.inl (.inl m), .inl (.inr ⟨.inl i, rfl⟩), .inr ⟨i, by simp, rfl⟩])))
  have z := zero_free_polydisc_const (σ := WeightedAutomorphyFactor.ι K (α × K)) (zero_is_dependent (K := K) (show 1 ≤ R by omega))
  have := (g P _ u z).and (g _ P z u)
  simp only [PolynomialMethods.ev, eval_C, ← (ρ w).zero] at this
  rw [← e, eval_linearized_chart] at s ⊢
  exact this.1 s
theorem automorphic_norm_of_local_units (o : ∀ w, One (T.r w)) : PolynomialMethods.K.automorphic_norm_condition_1 T := fun α β _ _ R l p q S d w a b h => by
  classical
  replace l : 65536 ≤ R := l
  have on := fun R' (u : R ≤ R') => tendsto_of_flat_valuation_transfer (x := (ack 4)^[7 * smooth_transition_chain_rule K β + 14] R') a (o w) (le_one_sub_inv_mul (by omega) _)
    (le_one_sub_inv_mul (x := smooth_transition_chain_rule K α + 1) (y := ack 4 R') (le_trans (by omega) (determinant_equations_of_local_bounds u)) (7 * smooth_transition_chain_rule K β + 13))
  have e' : ∀ k R', ack 4 (ack 4 ((ack 4)^[k] R')) = (ack 4)^[k + 2] R' := fun k R' =>
    (Function.iterate_add_apply _ 2 k R').symm.trans (by rw [add_comm])
  have e : ∀ R', ack 4 (ack 4 ((ack 4)^[7 * smooth_transition_chain_rule K β + 14] R')) = (ack 4)^[7 * smooth_transition_chain_rule K β + 16] R' := e' _
  have rr := Nat.le_mul_self R
  have n : ∀ k, k ≤ 99 * (R * R) → (ack 4)^[k] R ≤ A 2 R := fun k u =>
    have := (le_sub_inv_mul_of_margin (le_refl R) le_rfl).trans (iterate_ack_le_higher_ack (R := R) (c := 2) (by omega) (by omega))
    have := lt_ack_right 6 R
    ((ack_mono_right 4).iterate k this.le).trans (iterate_ack_le_higher_ack (by omega) (by omega))
  simp only [e] at on
  refine ⟨?_, fun f => ?_⟩
  · suffices ∀ s : Finset (WeightedAutomorphyFactor.ι K β), ∃ b', S w (a, b') ∧ ∀ j ∈ s, WeightedAutomorphyFactor.e (K := K) b' j ∈ polynomial_relation_of_integral (Gen_100 ((ack 4)^[(7 * smooth_transition_chain_rule K β + 16) * s.card] R) a)
      from (this .univ).imp fun b' t => ⟨t.1, projector_data_of_specialized_root a fun j => polynomial_relation_mono (n _ ((Nat.mul_le_mul (show _ ≤ 99 * R by omega) q).trans
        (mul_assoc _ _ _).le)) (t.2 j (by simp))⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨b, h, by simp⟩
    | insert j s m t =>
      obtain ⟨b, h, t⟩ := t
      obtain ⟨z, u, v⟩ := (on _ (le_one_sub_inv_mul le_rfl ((7 * smooth_transition_chain_rule K β + 16) * s.card)) (WeightedAutomorphyFactor.e b j)).2
      obtain ⟨b', v1, rfl, v3⟩ := lift a ρ c (le_one_sub_inv_mul (by omega) _) (le_one_sub_inv_mul p _) (le_one_sub_inv_mul q _) b j v
      rw [Finset.card_insert_of_notMem m, mul_add_one, add_comm (_ * _), Function.iterate_add_apply]
      exact ⟨b', d _ _ _ _ (period_equiv_of_conjugate v1 (le_one_sub_inv_mul le_rfl _)) h, Finset.forall_mem_insert _ _ _ |>.2
        ⟨u, fun i r => polynomial_relation_mono (le_one_sub_inv_mul le_rfl _) (v3 i (t i r))⟩⟩
  have t : ∀ b ∈ {b' | S w (a, b')}, ∀ j, WeightedAutomorphyFactor.e (K := K) b j ∈ polynomial_relation_of_integral (Gen_100 ((ack 4)^[7 * smooth_transition_chain_rule K β + 16] R) a) := fun b h j =>
    (on R le_rfl _).1.resolve_right (not_not.2 ((f.image fun b => WeightedAutomorphyFactor.e (K := K) b j).mono fun z v =>
      (lift a ρ c (by omega) p q b j v).imp fun b' v => ⟨d _ _ _ _ v.1 h, v.2.1⟩))
  obtain ⟨u, v⟩ := generated_in_degree_bound (K := K) a (le_one_sub_inv_mul p (7 * smooth_transition_chain_rule K β + 16))
  have g := le_one_sub_inv_mul l (7 * smooth_transition_chain_rule K β + 16)
  exact ⟨projector_data_of_specialized_root a fun j => polynomial_relation_mono (n _ (by omega)) (t b h j), (lie_102 (relation_card_le_card_mul_degree u).1 _ t (WeightedAutomorphyFactor.e (K := K) (α := β)).injective.injOn).2.trans
    ((pow_le_span_bounded_monomials (v.trans (Nat.le_add_right _ 2)) ((le_one_sub_inv_mul q _).trans ((le_iterate_bounded_step 5 _).trans (Nat.le_add_right _ 2)))).trans ((iterate_le_ackermann 6 _).trans
      ((ack_mono_right 4 (le_trans (by omega) (determinant_equations_of_local_bounds (le_refl ((ack 4)^[7 * smooth_transition_chain_rule K β + 16] R))))).trans
        ((e' _ R).trans_le (n _ (by omega))))))⟩
omit ρ c in
theorem polynomial_methods_valuation_extension_principle : PolynomialMethods.K.power_series_valuation_extension_principle := automorphic_norm_of_local_units (T := period_point_functional) (fun _ => anticommutation_partner_unique) (fun _ _ => core_equality) fun _ => complex_equality_one
end PolynomialMethods.estimate_le_of_index_le
