import P.NumberFieldCoordinateConditions_M62711
import P.ExistsUniformValuationBoundOfIsAlgebra_M06363
set_option autoImplicit false

namespace CanonicalHeights_1.P.AbsoluteValueMatrix
open Matrix
variable {ι T G : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup G] {x : T → ι → Q} {L : AdicLiftingConditions ι}
theorem eventually_one_le_weighted_norm_sq (c : HomogeneousAdditionLaw x L) (φ : G →+ T) : HomogeneousAdditionLaw (fun a => x (φ a)) L := ⟨fun _ => c.ne _, fun a b => by
  rw [map_add, map_sub]
  exact c.add _ _⟩
theorem exists_uniform_bound_of_small_sq_integral (c : HomogeneousAdditionLaw x L) (s : Q →+* Q) : HomogeneousAdditionLaw (fun a => s ∘ x a) (L.map s) := ⟨fun a e => c.ne a (funext fun i => (map_eq_zero s).1 (congrFun e i)), fun a b => by
  obtain ⟨r, tendsto_inv_pow_at_top_zero, e⟩ := c.add a b
  refine ⟨s r, (map_ne_zero s).2 tendsto_inv_pow_at_top_zero, funext fun p => ?_⟩
  have u : exists_ring_model_of_product_independence (compare_compatible_matrix_images 2 (s ∘ x a)) (compare_compatible_matrix_images 2 (s ∘ x b)) = s ∘ exists_ring_model_of_product_independence (compare_compatible_matrix_images 2 (x a)) (compare_compatible_matrix_images 2 (x b)) := funext fun w => by simp only [exists_ring_model_of_product_independence, compare_compatible_matrix_images, Function.comp_apply, map_mul, map_prod]
  refine (congrArg (fun z => (L.map s *ᵥ z) p) u).trans ((RingHom.map_mulVec s L _ p).symm.trans ((congrArg s (congrFun e p)).trans ?_))
  simp only [exists_ring_model_of_product_independence, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul]⟩
theorem isi_100 {k : LevelFieldConditions} {z : ι → Q} (n : z ≠ 0) (h : LocalAutomorphismCompatibility k z) : ∃ y o, GeneratedFunctionAlgebra k y ∧ HomogeneousEliminationData z y ∧ y o = 1 := by
  obtain ⟨y, i, c, c0, rfl⟩ := h
  obtain ⟨o, u⟩ := Function.ne_iff.1 (right_ne_zero_of_smul n)
  exact ⟨(y o)⁻¹ • y, o, fun l => mul_mem (inv_mem (i o)) (i l), ⟨c * y o, mul_ne_zero c0 u, by rw [smul_smul, mul_inv_cancel_right₀ u]⟩, inv_mul_cancel₀ u⟩
theorem hb (hk : siegel_uniformization_of_galois_compatibility) {y : ι → Q} {o : ι} (e : y o = 1) (s : Q →+* Q) : ht (tendsto_of_flat_valuation_transfer (exists_ring_model_of_product_independence y (s ∘ y))) ≤ 2 * ht y := by
  have e' : (s ∘ y) o = 1 := (congrArg s e).trans (map_one s)
  refine ((hk _ _ (exists_ring_model_of_product_independence y (s ∘ y)) _).2.2.2.2.2.1 fun j => .inr ?_).trans_eq ?_
  · cases j with
    | none => exact ⟨(o, o), 1, .one, ((one_mul _).trans ((congrArg₂ (· * ·) e e').trans (one_mul 1))).symm⟩
    | some j => exact ⟨j, 1, .one, (one_mul _).symm⟩
  · rw [(hk _ _ y (s ∘ y)).2.2.2.1 (Function.ne_iff.2 ⟨o, e.trans_ne one_ne_zero⟩) (Function.ne_iff.2 ⟨o, e'.trans_ne one_ne_zero⟩), (hk _ _ y y).2.2.1, two_mul]
theorem hom_100 (integer_matrix_certificate_spec : uniform_height_difference_bound) {c R : ℕ} (l : c + 5 ≤ R) : ∃ B : ℕ, 9 ≤ B ∧ exists_ring_maps_with_nilpotent_images 1 R ≤ B ∧ exists_ring_maps_with_nilpotent_images 1 (R * R) ≤ B ∧ exists_ring_maps_with_nilpotent_images 3 R ≤ B ∧ ((2 * 1 + 1) ^ c * (2 * 1 + 1) ^ c) ^ 2 ≤ B ∧ B ^ 4 ≤ exists_ring_maps_with_nilpotent_images 5 R := by
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, -⟩ := integer_matrix_certificate_spec
  have a := t2 3 R
  have b := t1 1 3 R R (by omega) le_rfl
  have r : R * R ≤ exists_ring_maps_with_nilpotent_images 1 R := (sq R).ge.trans ((exists_uniform_valuation_bound_of_is_algebraic (by omega) (Nat.le_mul_self R |>.trans' (by omega))).trans (matrix_submodule_bound_combined 0 R R ((Nat.le_add_right _ _).trans (t2 0 R))))
  have d := (t1 1 1 _ _ le_rfl r).trans (integral_base_of_positive_level 1 1 R)
  have e := (matrix_submodule_bound_combined 3 R _ le_rfl).trans (t1 4 5 R R (by omega) le_rfl)
  replace d : exists_ring_maps_with_nilpotent_images 1 (R * R) ≤ exists_ring_maps_with_nilpotent_images 3 R := d
  generalize exists_ring_maps_with_nilpotent_images 3 R = A at a b d e
  generalize exists_ring_maps_with_nilpotent_images 5 R = E at e
  generalize exists_ring_maps_with_nilpotent_images 1 (R * R) = a₂ at d
  generalize exists_ring_maps_with_nilpotent_images 1 R = a₁ at b
  have s : A ≤ A ^ A := Nat.le_self_pow (by omega) A
  exact ⟨A ^ A, le_trans (by omega) s, b.trans s, d.trans s, s, square_product_pow_le_self_pow (by omega), (pow_mul A A 4).ge.trans ((exists_uniform_valuation_bound_of_is_algebraic (by omega) (Nat.mul_le_mul_left A (by omega))).trans e)⟩
end CanonicalHeights_1.P.AbsoluteValueMatrix

open CanonicalHeights_1.P.AbsoluteValueMatrix Module Matrix in
theorem CanonicalHeights_1.P.canonical_height_estimate_of_hypotheses (integer_matrix_certificate_spec : CanonicalHeights_1.uniform_height_difference_bound) (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (ql : CanonicalHeights_1.quadratic_scaling_and_torsion_invariance) (frobenius_semilinear_generation : CanonicalHeights_1.polynomial_relation_condition_16) (group_bound_of_absolute_bound : CanonicalHeights_1.dot_product_vanishing_on_add_subgroup_closure) (vanishing_of_monomial_relations : CanonicalHeights_1.irreducibility_polynomial_measure_condition) (sep : CanonicalHeights_1.integer_polynomial_root_and_separation_bounds) (dyadic_quadratic_valuation_bound : CanonicalHeights_1.uniform_valuative_condition) (height_estimate_of_valuation_family : CanonicalHeights_1.height_bound_by_coordinate_with_error) (parabolic_conjugation_integrality : CanonicalHeights_1.exists_adjoint_weight_projector) : CanonicalHeights_1.fixed_point_of_field_action_compatibility := by
  intro ι T D _ _ _ k R β x ξ τ m K G _ ρ ψ S t H i t0 j h
  obtain ⟨L, E, e, zero_dependent_over_transport, b⟩ := dyadic_quadratic_valuation_bound ι T D k R β x ξ τ m
  obtain ⟨⟨-, bracket_quadratic_form_le⟩, definable_formula_exists_arrays⟩ := height_estimate_of_valuation_family ι T D k R β x ξ τ m L E e
  have g := parabolic_conjugation_integrality ι T D k R β x ξ τ m L E e
  have c := e.mem_of_coordinate_extension
  have curve_point_bound_of_auxiliary_bounds : Fintype.card ι + 5 ≤ R := (Nat.add_le_add_right (Nat.le_add_right _ β) 5).trans m.le.1
  have fd := m.fd
  have H0 : 0 ≤ H := (hk _ Unit _ 0).1.trans (j 0 Fin.elim0)
  have h0 : 0 ≤ ht (co L E) := (hk _ Unit _ 0).1
  replace b := b H j
  obtain ⟨B, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, dominates_ackermann_of_graded_generators⟩ := hom_100 integer_matrix_certificate_spec (c := Fintype.card ι) (R := R) curve_point_bound_of_auxiliary_bounds
  have ch := fun (s : Q ≃ₐ[K] Q) p => group_bound_of_absolute_bound ι ι G _ _ _ _ 1 1 p S (eventually_one_le_weighted_norm_sq c (ψ.comp (ρ s).toAddMonoidHom)) (exists_uniform_bound_of_small_sq_integral (eventually_one_le_weighted_norm_sq c ψ) s.toRingEquiv.toRingHom)
  generalize (2 * 1 + 1) ^ Fintype.card ι * (2 * 1 + 1) ^ Fintype.card ι = n at det_102 ch
  generalize ht (co L E) = η at definable_formula_exists_arrays g h0 b
  generalize exists_ring_maps_with_nilpotent_images 3 R = a₃ at definable_formula_exists_arrays g determinant_product_equations_of_pos
  generalize exists_ring_maps_with_nilpotent_images 1 R = a₁ at b s2
  generalize exists_ring_maps_with_nilpotent_images 5 R = a₅ at dominates_ackermann_of_graded_generators ⊢
  have w : ∀ a ∈ AddSubgroup.closure S, (∀ s, ρ s a = a) ∧ LocalAutomorphismCompatibility k (x (ψ a)) := fun a u => by
    induction u using AddSubgroup.closure_induction with
    | mem a u => exact ⟨(h a u).1, (h a u).2.1⟩
    | zero => exact ⟨fun s => map_zero _, by rw [map_zero]; exact zero_dependent_over_transport⟩
    | add a a' _ _ p p' => exact ⟨fun s => by rw [map_add, p.1, p'.1], by rw [map_add]; exact ((vanishing_of_monomial_relations ι T x L c).2 k e.generated_algebra_1 _ _ p.2 p'.2).1⟩
    | neg a _ p => exact ⟨fun s => by rw [map_neg, p.1], by rw [map_neg, ← zero_sub]; exact ((vanishing_of_monomial_relations ι T x L c).2 k e.generated_algebra_1 _ _ zero_dependent_over_transport p.2).2⟩
  have ws : ∀ a : BoundedLatticePairs S n, a.1 ∈ AddSubgroup.closure S := by
    rintro ⟨_, l, -, u, rfl⟩
    exact list_sum_mem fun a p => (u a p).elim (fun z => AddSubgroup.subset_closure z) fun z => neg_mem_iff.1 (AddSubgroup.subset_closure z)
  choose y o mixed_anticommutator_eq_scaled_delta y2 h_le_4472 using fun a : BoundedLatticePairs S n => isi_100 (c.ne _) (w _ (ws a)).2
  have hy : ∀ a, ht (y a) ≤ n ^ 2 * t + a₃ * (η + 1) := fun a => ((hk ι ι _ 0).2.1 _ (y2 a)).ge.trans ((definable_formula_exists_arrays _).trans (add_le_add
    ((ql G (fun a => exists_ring_realization_of_stabilizer (ht ∘ x) (ψ a)) ⟨fun _ => bracket_quadratic_form_le.1 _, fun a a' => by
      simp only [map_add, map_sub]
      exact bracket_quadratic_form_le.2 _ _⟩).2.2 S n t t0 (fun a u => (h a u).2.2) _ a.2) le_rfl))
  obtain ⟨A, _, f, F, pair_eq_code_of_equality, f1, lie_bracket_matrix_intertwine⟩ := exists_bounded_conjugate_fields k
  have z0 : 0 ≤ 2 * (n ^ 2 * t + a₃ * (η + 1)) := by positivity
  have sp := fun σ => frobenius_semilinear_generation _ (ι × ι) (F σ) (R * R) _ (fun a => exists_ring_model_of_product_independence (y a) (f σ ∘ y a)) (f1 σ).1 ((Fintype.card_prod ι ι).trans_le
    (Nat.mul_self_le_mul_self ((Nat.le_add_right _ 5).trans curve_point_bound_of_auxiliary_bounds))) z0 fun a => ⟨fun p => mul_mem ((f1 σ).2.2 _ (mixed_anticommutator_eq_scaled_delta a p.1)).1 ((f1 σ).2.2 _ (mixed_anticommutator_eq_scaled_delta a p.2)).2,
      (hb hk (h_le_4472 a) _).trans (mul_le_mul_of_nonneg_left (hy a) zero_le_two)⟩
  generalize exists_ring_maps_with_nilpotent_images 1 (R * R) = a₂ at sp mul_vec_eq_zero_of_det_ne_zero
  obtain ⟨N, is_compatible_lie_extension, exists_symplectic_action_with_shift, N2⟩ := combine_nonarchimedean_bounds g (exists_common_exceptional_integer sp)
  refine ⟨N, is_compatible_lie_extension, exists_symplectic_action_with_shift.trans ((le_trans (add_le_add le_rfl ?_) (exists_exponential_counting_parameters (Nat.one_le_cast.2 finrank_pos) (Nat.ofNat_le_cast.2 s1) H0 t0 h0 b
    (Nat.cast_le.2 s2) (Nat.cast_le.2 mul_vec_eq_zero_of_det_ne_zero) (Nat.cast_le.2 determinant_product_equations_of_pos) (Nat.cast_nonneg _) (n := n ^ 2) (by exact_mod_cast det_102) (by exact_mod_cast dominates_ackermann_of_graded_generators)))), fun v u e' s r a p r1 tendsto_inv_pow_at_top_zero z => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_).trans ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 pair_eq_code_of_equality) (by positivity)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (f1 σ).2.1) (Nat.cast_nonneg _)) (add_nonneg z0 zero_le_one)
  obtain ⟨σ, bracket_eq_zero_of_fixed⟩ := lie_bracket_matrix_intertwine s.toRingEquiv.toRingHom fun c => (congrArg _ (eq_ratCast _ c)).trans ((map_ratCast _ c).trans (eq_ratCast _ c).symm)
  have auxiliary_polynomial_substitution_1 := (N2 v u e').2 σ
  have fs : ∀ a, f σ ∘ y a = s ∘ y a := fun a => funext fun l => bracket_eq_zero_of_fixed _ (mixed_anticommutator_eq_scaled_delta a l)
  simp only [fs] at auxiliary_polynomial_substitution_1
  have exists_unit_intertwiner_2 : exists_ring_model_of_product_independence (x (ψ (ρ s a))) (s ∘ x (ψ a)) ∈ Submodule.span Q (Set.range fun a => exists_ring_model_of_product_independence (y a) (s ∘ y a)) := exists_dual_coordinate_expansion fun φ d => (supported_monomial_degree_bound φ _).symm.trans (z 1 _ fun a' l =>
    (supported_monomial_degree_bound φ _).trans ((dot_product_singleton_words φ (x (ψ (ρ s a'))) (s ∘ x (ψ a'))).symm.trans (ch s _ (fun a' l => (dot_product_singleton_words φ (x (ψ (ρ s a'))) (s ∘ x (ψ a'))).trans (by
      obtain ⟨γ, -, e⟩ := y2 ⟨a', l⟩
      replace e : x (ψ a') = γ • y ⟨a', l⟩ := e
      have : exists_ring_model_of_product_independence (x (ψ (ρ s a'))) (s ∘ x (ψ a')) = (γ * s γ) • exists_ring_model_of_product_independence (y ⟨a', l⟩) (s ∘ y ⟨a', l⟩) := by
        rw [(w a' (ws ⟨a', l⟩)).1, e]
        funext q
        show γ * y _ q.1 * s (γ * y _ q.2) = γ * s γ * (y _ q.1 * s (y _ q.2))
        rw [map_mul, mul_mul_mul_comm]
      exact (congrArg (φ ⬝ᵥ ·) this).trans ((dotProduct_smul _ _ _).trans (smul_eq_zero_of_right _ (d _))))) a' l)))
  have nz : exists_ring_model_of_product_independence (x (ψ (ρ s a))) (s ∘ x (ψ a)) ≠ 0 := (Function.ne_iff.1 (c.ne (ψ (ρ s a)))).elim fun l p => (Function.ne_iff.1 (c.ne (ψ a))).elim fun l' p' =>
    Function.ne_iff.2 ⟨(l, l'), mul_ne_zero p ((map_ne_zero s).2 p')⟩
  refine i (sub_eq_zero.1 (m.inj _ _ (sep ι T x L v r _ _ c u (N2 v u e').1 r1 (by rw [← map_sub, ← map_nsmul, smul_sub, ← map_nsmul, tendsto_inv_pow_at_top_zero, map_zero, sub_zero, map_zero])
    fun l l' => valuation_minor_bound (s := s.toRingEquiv.toRingHom) u p (c.ne _) (c.ne _) (auxiliary_polynomial_substitution_1 (l, l') (l', l) (fun a d => ?_) _ exists_unit_intertwiner_2 nz))))
  have d' : ∀ l, v (y a l) ≤ 1 := fun l => by simpa only [exists_ring_model_of_product_independence, Function.comp_apply, h_le_4472, map_one, mul_one] using d (l, o a)
  exact sym (s := s.toRingEquiv.toRingHom) u p (d' l) (d' l')
