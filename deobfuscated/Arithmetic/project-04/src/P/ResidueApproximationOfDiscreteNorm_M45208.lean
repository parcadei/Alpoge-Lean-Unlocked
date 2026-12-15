import P.DefinableCoordinateBounds_M63038
import P.DegreeBoundOfAlgebraicIndependence_M71471
import P.ExistsExponentialCountingParameters_M60002
set_option autoImplicit false
namespace UniformPoints_1.ValuedFieldExtensions_4.S
open MvPolynomial Set

theorem residue_approximation_of_discrete_norm (polynomial_relation_of_isomorphism : UniformPoints_1.S.bounded_irreducible_cover_of_zero_set) (polynomial_condition_of_number_field : UniformPoints_1.S.principal_relation_ideal_degree_bound) (uniform_points_of_valuation_extension : UniformPoints_1.S.intermediate_polynomial_hypothesis_3) (mem_of_same_polynomial_relations : UniformPoints_1.S.hypersurface_adjoined_field_image_subsingleton) : UniformPoints_1.S.PadicIsometricAction := by
  intro va k _ _ _ L _ _ N δ X ξ cut adjoin_image_eq_top_of_base_change top
  classical
  have recursive_bound_iff_norm_le := uniform_points_of_valuation_extension va k L N δ X ξ cut adjoin_image_eq_top_of_base_change top
  have c1 : N + 8 ≤ (δ + 2) ^ 2 ^ (N + 16) := le_trans (by omega) (((N + 16).lt_two_pow_self.trans (2 ^ (N + 16)).lt_two_pow_self).le.trans (Nat.pow_le_pow_left le_add_self _))
  have c2 : δ ≤ (δ + 2) ^ 2 ^ (N + 16) := le_self_add.trans (Nat.le_self_pow (Nat.two_pow_pos _).ne' _)
  rw [show 2 * N + 24 = N + 16 + (N + 8) by omega, pow_add 2 (N + 16), pow_mul]
  dsimp only at recursive_bound_iff_norm_le
  generalize (δ + 2) ^ 2 ^ (N + 16) = c at recursive_bound_iff_norm_le c1 c2
  obtain ⟨D, hD⟩ : ∃ D, D = (N + 1) * (c + 2) ^ N := ⟨_, rfl⟩
  obtain ⟨V, v1, v2⟩ := box (Fin N) c
  choose U u1 mem_subfield_of_algebraic_sequence using fun d => box (Option (Fin d)) D
  have sp : ∀ {ι : Type} [Fintype ι] {a : MvPolynomial ι k} {n : ℕ}, a.totalDegree ≤ n → ∀ γ ∈ a.support, ∑ i, γ i ≤ n := fun h γ m =>
    (Finsupp.sum_fintype γ (fun _ e => e) fun _ => rfl).ge.trans ((le_totalDegree m).trans h)
  choose T t1 t2 using fun i : Fin (N + 1) × Fin (D + 1) => exists_bounded_integral_realization (k := k) ((U i.1).filter (· none ≤ i.2)) (fun l : V => l.1.prod fun i e => ξ i ^ e)
    fun γ m => (u1 _ γ).1 (Finset.mem_filter.1 m).1
  choose 𝒵 map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le using fun i => polynomial_relation_of_isomorphism k _ _ (T i) (t1 i)
  refine (lie_102 _ 𝒵 _ (B := (2 * (D + 1) + 4) ^ ((N + 2) * (c + N) ^ N + (D + (N + 1)) ^ (N + 1))) (fun i => (map_zeta_ratio_inv_action i).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos _) ?_))) (fun i Z z => mem_of_same_polynomial_relations k L _ V (Fin i.1) (fun l => l.1.prod fun i e => ξ i ^ e)
    (fun o l => .inl (o, l)) (gen k _ _) Z (top ▸ IntermediateField.fg_adjoin_of_finite (finite_range ξ) : (⊤ : IntermediateField k L).FG) (unit_equation_ratio_height_le i Z z)
      fun p m b => (t2 i p b).1 ((determinant_product_equations_of_fintype i).le ⟨Z, z, m⟩)) fun W g => ?_).trans (Nat.cast_le.2 (le_of_eq_of_le (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]) (exists_exponential_counting_parameters c1 hD)))
  · have := i.1.2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe] at mem_subfield_of_algebraic_sequence v2 ⊢
    exact add_le_add (Nat.mul_le_mul (by omega) (v2.trans_le (Nat.choose_le_pow _ _))) ((Finset.card_filter_le _ _).trans ((mem_subfield_of_algebraic_sequence _).trans_le ((Nat.choose_le_pow _ _).trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))))))
  obtain ⟨d, integral_exponent_matrix, w, tb, sum_vanishes_iff_on_uniqueness_sets, hw⟩ := recursive_bound_iff_norm_le W g ⟨W.val⟩
  obtain ⟨a, b, a1, evr_100, exi_122, e⟩ := hw W.val
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := configuration_map_normalization tb sum_vanishes_iff_on_uniqueness_sets
  rw [show W.val ∘ w = _ from funext e] at f1 f2 map_ring_bifiltration_exp_mul_exp
  obtain ⟨R, r1, r2, add_le_mul_add_div⟩ := polynomial_condition_of_number_field k L N δ X ξ cut adjoin_image_eq_top_of_base_change top c c2 _ a b a1 evr_100 f1 f2
  rw [← hD] at add_le_mul_add_div
  have norm_bound_operator_action : ∀ o : Option (Option (Fin d)), (o.elim b a).totalDegree ≤ c := by
    rintro (_ | o)
    exacts [evr_100, a1 o]
  let i : Fin (N + 1) × Fin (D + 1) := (⟨d, Nat.lt_succ_of_le integral_exponent_matrix⟩, ⟨R.degreeOf none, Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans add_le_mul_add_div)⟩)
  obtain ⟨p, p1, p2⟩ : ∃ p : (Option (Option (Fin d)) × V) ⊕ (U d).filter (· none ≤ R.degreeOf none) → k,
      (∀ o, ∑ l : V, p (.inl (o, l)) • l.1.prod (fun i e => ξ i ^ e) = aeval ξ (o.elim b a)) ∧ map (eval p) (gen k _ _) = R :=
    ⟨Sum.elim (fun q => (q.1.elim b a).coeff q.2) fun γ => R.coeff γ, fun o => sum_coeff_smul_monomial_eq_aeval V (R := o.elim b a) (fun γ m => (v1 γ).2 (sp (norm_bound_operator_action o) γ m)) ξ,
      (map_gen _ _).trans (rep _ fun γ m => Finset.mem_filter.2 ⟨(u1 _ γ).2 (sp add_le_mul_add_div γ m), monomial_le_degreeOf none m⟩)⟩
  have q : UniformPoints_1.S.definable_coordinate_bounds (fun l : V => l.1.prod fun i e => ξ i ^ e) (fun o l => p (.inl (o, l))) = fun o => aeval ξ (a o) / aeval ξ b :=
    funext fun o => congrArg₂ (· / ·) (p1 (some o)) (p1 none)
  have n0 := (p1 none).trans_ne exi_122
  obtain ⟨Z, z, m⟩ := (determinant_product_equations_of_fintype i).ge ((t2 i p n0).2 ((congrArg₂ (aeval · ·) q p2).trans (r1.ge (Ideal.mem_span_singleton_self R))))
  rw [← q] at f1 map_ring_bifiltration_exp_mul_exp r2
  exact ⟨i, Z, z, p, ⟨m, n0, p2.trans_ne fun o => f2 ((RingHom.injective_iff_ker_eq_bot _).2 (r1.trans (Ideal.span_singleton_eq_bot.2 o))), f1,
    (total_degree_gen_le_two _ fun γ m => (Finset.mem_filter.1 m).2).trans r2.le, (congrArg (fun W : IntermediateField k L => GT.GeneralType_1 k W) map_ring_bifiltration_exp_mul_exp).mpr g⟩, map_ring_bifiltration_exp_mul_exp⟩
end UniformPoints_1.ValuedFieldExtensions_4.S
