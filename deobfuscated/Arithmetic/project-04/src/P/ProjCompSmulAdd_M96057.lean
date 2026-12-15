import P.RankedValueSpace_M16746
import P.PolynomialExpressionBoundMapOfMonomial_M93769
import P.ExistsUniversalSupportPolynomial_M69354
set_option autoImplicit false

namespace UniformPoints_1.ValuationBasis.Y
open MvPolynomial Set UniformPoints_1.W UniformPoints_1.ValuedPolynomialExtension_1.W
theorem zero_free_polydisc_sub {σ : Type} {g : ℕ} (o : 2 ≤ g) (i j : σ) : IntegralPolynomialRelations_3.ZeroFreePolydisc g (X i - X j : MvPolynomial σ E291425.base_field) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp; omega), fun m => ?_⟩
  rw [coeff_sub, coeff_X', coeff_X']
  split_ifs
  · simpa using IntegralPolynomialRelations_3.normalized_weight_zero (g := g) (by omega)
  · simpa using IntegralPolynomialRelations_3.normalized_weight_one o
  · simpa using IntegralPolynomialRelations_3.rational_weight_normalization (q := -1) (g := g) (by simp; omega)
  · simpa using IntegralPolynomialRelations_3.normalized_weight_zero (g := g) (by omega)
theorem proj_comp_smul_add (finite_closure_of_mul_sub_mul : IntegralPolynomialRelations_3.automorphic_norm_condition) (h_arg_4023 : IntegralPolynomialRelations_3.valuation_tuple_number_field_condition_1) {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (u : Uncountable k) {N M σ : ℕ} (l : N ≤ σ) (l' : M ≤ σ) (o : 0 < σ) (π : Fin M → Fin N) {X : Set (Fin N → k)}
    (c : UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 σ X) : UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 (IntegralPolynomialRelations_3.U 9 (IntegralPolynomialRelations_3.U 9 (hom_100 σ))) (is_algebraic_of_mem_adjoin_1 (· ∘ π) X) := by
  obtain ⟨T, d, hX⟩ := c
  obtain ⟨n, hn, g, coordinate_valuation_data, hg⟩ := UniformPoints_1.ComputableDegreeBounds.integral_coordinate_specialization T d
  choose a ha using fun i => exists_nonzero_coeff_expansion (d _ (coordinate_valuation_data i))
  have : Algebra.IsAlgebraic ℚ E291425.base_field := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra E291425.base_field k := (IsAlgClosed.lift (R := ℚ) (S := E291425.base_field) (M := k)).toRingHom.toAlgebra
  have p : (σ + 1) ^ N ≤ (σ + 1) ^ σ := Nat.pow_le_pow_right σ.succ_pos l
  have p2 := Nat.mul_le_mul (hn.trans p) p
  have projection_eq_of_bracket_eq_zero := Nat.le_mul_self ((σ + 1) ^ σ)
  have transpose_mul_form_eq_form_mul := Nat.mul_le_mul_right σ l
  have zero_free_polydisc_iff_ring_bifiltration : ∀ i : Fin n, IntegralPolynomialRelations_3.ZeroFreePolydisc (hom_100 σ) (map (Int.castRingHom E291425.base_field) (exists_universal_support_polynomial N σ i)) := fun i =>
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((total_degree_support_polynomial i).trans (by unfold hom_100; omega)), fun m => by
      rw [coeff_map]
      exact IntegralPolynomialRelations_3.rational_weight_normalization ((coeff_support_polynomial_le i m).trans_lt (by unfold hom_100; omega))⟩
  have ev : ∀ i x, aeval (Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) x) (map (Int.castRingHom E291425.base_field) (exists_universal_support_polynomial N σ i)) = eval x (g i) := fun i x => by
    rw [ha, universal_polynomial_eq_sum]
    simp
  have closed_pair_orbit_bound := Nat.le_mul_self σ
  have h_le_8648 := IntegralPolynomialRelations_3.le_upper_bound 9 (hom_100 σ)
  have cd : Fintype.card (Fin n × (Fin N → Fin (σ + 1))) + M + N + 1 ≤ hom_100 σ ∧ 2 ≤ hom_100 σ := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold hom_100
    omega
  have h := (h_arg_4023 k (Fin M) (Fin n × (Fin N → Fin (σ + 1))) (IntegralPolynomialRelations_3.U 9 (hom_100 σ)) (by rw [Fintype.card_fin]; omega) inferInstance).1
    {w | ∃ z, (∀ i, aeval (Sum.elim (w ∘ .inl) z) (map (Int.castRingHom E291425.base_field) (exists_universal_support_polynomial N σ i)) = 0) ∧ ∀ j, z (π j) = w (.inr j)} (fun q => a q.1 q.2) u fun w w' s ⟨z, h, h'⟩ => by
      obtain ⟨z', t⟩ := (finite_closure_of_mul_sub_mul k _ (Fin N) (hom_100 σ) (by rw [Fintype.card_sum, Fintype.card_fin M, Fintype.card_fin N]; omega) inferInstance).1 k w w' z s
      refine ⟨z', fun i => ?_, fun j => by simpa [sub_eq_zero] using (t _ (zero_free_polydisc_sub cd.2 (.inr (π j)) (.inl (.inr j)))).1 (by simp [h' j])⟩
      have v := t _ ((zero_free_polydisc_iff_ring_bifiltration i).exists_polynomial_lift_with_support (by omega) (Sum.inl_injective.sumMap Function.injective_id))
      rw [aeval_rename, aeval_rename, Sum.elim_comp_map, Sum.elim_comp_map] at v
      exact v.1 (h i)
  have e : {y | Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) y ∈ {w : _ ⊕ Fin M → k | ∃ z, (∀ i, aeval (Sum.elim (w ∘ .inl) z) (map (Int.castRingHom E291425.base_field) (exists_universal_support_polynomial N σ i)) = 0) ∧
      ∀ j, z (π j) = w (.inr j)}} = (· ∘ π) '' X :=
    Set.ext fun y => exists_congr fun x => and_congr ⟨fun r => hX.ge (hg x fun i => (ev i x).symm.trans (r i)), fun r i => (ev i x).trans (hX.le r _ (coordinate_valuation_data i))⟩ funext_iff.symm
  rw [e] at h
  refine ⟨{P ∈ vanishingIdeal k ((· ∘ π) '' X) | P.totalDegree ≤ _}, fun _ r => r.2, Eq.trans (Set.ext fun y => forall_congr' fun P => imp_congr_left ?_)
    ((congrArg (zeroLocus k) (h.2 _ (.inl rfl)).1).trans (zeroLocus_span _))⟩
  exact (mem_vanishingIdeal_iff.trans forall_mem_image).symm
theorem real_linear_combination_period_formula (finite_closure_of_mul_sub_mul : IntegralPolynomialRelations_3.automorphic_norm_condition) (exi_138 : IntegralPolynomialRelations_3.eventual_linear_change_height_criterion) (h_arg_4023 : IntegralPolynomialRelations_3.valuation_tuple_number_field_condition_1) : UniformPoints_1.Y.component_and_linear_image_closure_bounds := by
  refine ⟨fun s => IntegralPolynomialRelations_3.U 9 (IntegralPolynomialRelations_3.U 9 (hom_100 (s + s + 1))), fun s => (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (factor_pos_and_le 9 _) (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (vanishing_bound_le_of_approx _) (has_normalized_inverse_data.resolution_step_of_smooth (j := 1) (.add .measure_singleton_eq_zero .measure_singleton_eq_zero)))).mono, fun s k _ _ _ N l X c => ?_⟩
  obtain ⟨K, _, _, _, u⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K), Uncountable K := let ⟨K, a, b, e, _, _, u, _⟩ := exi_138 k k; ⟨K, a, b, e, u⟩
  have := UniformBounds_1.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k K
  have m := IntegralPolynomialRelations_3.le_upper_bound 9 (IntegralPolynomialRelations_3.U 9 (hom_100 (s + s + 1)))
  exact ⟨exists_bounded_irreducible_cover (K := K) c fun Y y => (exists_prime_vanishing_ideal_1 h_arg_4023 u (by omega) (cut_out_in_weight_mono_1 y (by omega))).imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 m), p.2.1, fun Z z => ⟨(p.2.2 Z z).1, cut_out_in_weight_mono_1 (p.2.2 Z z).2 m⟩⟩,
    fun M l' f => proj (K := K) c f fun Y y => proj_comp_smul_add finite_closure_of_mul_sub_mul h_arg_4023 u (by omega) (by omega) (by omega) _ (cut_out_in_weight_mono_1 y (by omega))⟩
end UniformPoints_1.ValuationBasis.Y
