import P.MemOfCoordinateExtension_M39962

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT
open Matrix finite_scale_index.Lie LieAlgebra LieModule LieSubalgebra Finset
open finite_scale_index.E (commute_cast_adjoint derivation_bound_of_polynomial_system)

theorem prime_power_move_estimate (exists_integral_matrix_of_real_roots : integral_commutator_matrix_condition) (dyadic_quadratic_valuation_bound : uniform_valuative_condition) : E.polynomial_support_condition_2 := by
  intro 𝔤 _ _ _ _ H r b 𝔰 _ _ _ _ H' r' b' f 𝓜 pair_eq_code_of_equality bounded_degree_functions hM ⟨x₀, m₀, c₀⟩ derivation_triple
  classical
  have group_action_of_lie_data := injective_of_simple_nonzero pair_eq_code_of_equality
  replace bounded_degree_functions : ∀ z ∈ H', f z ∈ H := fun z m => bounded_degree_functions ⟨z, m, rfl⟩
  have := b.isLieAbelian_cartan
  have norm_bound_operator_action : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0 := fun x u y v => congrArg Subtype.val (trivial_lie_zero H H ⟨x, u⟩ ⟨y, v⟩)
  obtain ⟨I, _, B, w, W⟩ := exists_orbit_chart_basis b
  obtain ⟨J, _, B', w', W'⟩ := exists_orbit_chart_basis b'
  choose z a using fun x : 𝓜 => exists_bifiltration_of_centralizes (b' := b') group_action_of_lie_data (hM _ x.2).2.2 fun z m => norm_bound_operator_action _ (hM _ x.2).1 _ (bounded_degree_functions z m)
  choose q bracket_quadratic_form_le definable_formula_exists_arrays using fun x => (a x).min (b' := b') group_action_of_lie_data (hM _ x.2).2.1
  choose p p1 p2 using fun x : 𝓜 => MultiplicativeBifiltration.min (b' := b) (f := LieHom.id) (z := ⟨x, (hM _ x.2).1⟩) (fun _ _ => id) (fun _ => rfl)
    (hM _ x.2).2.1
  replace derivation_triple : ¬ Ab b'.A (Set.range q) := fun ⟨ϖ, m, t⟩ => derivation_triple ⟨ϖ, m, fun μ ⟨x, k, l⟩ => t μ ⟨⟨x, k⟩, funext fun i =>
    Int.cast_injective (smul_left_injective ℂ ((map_ne_zero_iff f group_action_of_lie_data).2 (b'.sl2 i).e_ne_zero) ((bracket_quadratic_form_le ⟨x, k⟩ i ▸ ((a ⟨x, k⟩).lie_generators_eq_smul i).1
      :).symm.trans ((l i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm)))⟩⟩
  have q0 : q ⟨x₀, m₀⟩ ≠ 0 := fun e => c₀ (mem_matrix_centralizer_iff.2 fun y => (a ⟨x₀, m₀⟩ y).trans (by
    simp [W'.lift_unique_of_jacobian (x := z ⟨x₀, m₀⟩) fun i => by simp [bracket_quadratic_form_le _ i, e]]))
  have p0 : p ⟨x₀, m₀⟩ ≠ 0 := fun e => c₀ ((show x₀ = 0 from congrArg Subtype.val (W.lift_unique_of_jacobian (x := ⟨x₀, (hM _ m₀).1⟩) fun i =>
    (p1 ⟨x₀, m₀⟩ i).trans (by simp [e]))) ▸ zero_mem _)
  have T' := lie_projection_bound_mono ((exists_integral_matrix_of_real_roots _ _ _ (paired_anticommutation_of_simple b') (Set.forall_mem_range.2 definable_formula_exists_arrays) ⟨_, ⟨_, rfl⟩, q0⟩).resolve_left derivation_triple)
  obtain ⟨N', h'⟩ := exists_positive_lattice_of_symmetric (paired_anticommutation_of_simple b') T'.1
  have key : ∀ ϖ, is_admissible_weight b.A ϖ → ∃ x, q x ≠ 0 ∧ ¬ LieFactorIsomorphism b.A ϖ (p x) := fun ϖ m => by_contra fun n => by
    obtain ⟨h_loc_19683, l, k⟩ := exists_residue_specialization (b' := b') group_action_of_lie_data dyadic_quadratic_valuation_bound bounded_degree_functions (T'.2.1.choose 0) m
    have : ∀ x, LieFactorIsomorphism b'.A h_loc_19683 (q x) := fun x => (em (q x = 0)).elim (fun e _ _ _ _ => by simp [e]) fun e =>
      k _ _ _ _ (a x) (p1 x) (bracket_quadratic_form_le x) (by_contra fun t => n ⟨x, e, t⟩)
    exact derivation_triple ⟨h_loc_19683, ⟨l, h'.integer_weight_transpose_of_isomorphism (this _) q0⟩, Set.forall_mem_range.2 this⟩
  have nonarchimedean_sum_le_one_mul : ¬ Ab b.A (Set.range p) := fun ⟨ϖ, m, t⟩ => (key ϖ m).elim fun x k => k.2 (t _ ⟨x, rfl⟩)
  have T := lie_projection_bound_mono ((exists_integral_matrix_of_real_roots _ _ _ (paired_anticommutation_of_simple b) (Set.forall_mem_range.2 p2) ⟨_, ⟨_, rfl⟩, p0⟩).resolve_left nonarchimedean_sum_le_one_mul)
  obtain ⟨N, h⟩ := exists_positive_lattice_of_symmetric (paired_anticommutation_of_simple b) T.1
  obtain ⟨x, n, o⟩ : ∃ x, q x ≠ 0 ∧ (N (p x) (p x) = 1 ∨ (N (p x) (p x) ≤ 3 / 2 ∧ ∀ q, N q q ≤ 1 → q = 0) ∧
      Fintype.card (Fin r) ≤ 7 ∧ (b.A.map (Int.cast : ℤ → ZMod 2)).rank ≤ 6) := by
    obtain ⟨y, ϖ, e, e'⟩ | ⟨l, t, k⟩ := T.2.2.2
    · have u := h.definable_coordinate_bounds y ϖ
      rw [e, e', map_smul, LinearMap.smul_apply, two_smul] at u
      replace u : N ϖ ϖ = 1 := by push_cast at u; linarith
      exact (key ϖ ⟨fun z => by simp [z] at u, T.1.symm ▸ h.integer_weight_of_tensor_stabilizer (u.trans_lt one_lt_two)⟩).imp fun x k =>
        ⟨k.1, .inl (h.self_pairing_eq_one_of_not_isomorphic u (p2 x) k.2)⟩
    · refine ⟨_, q0, .inr ⟨⟨(h.transcendence_under_algebraic_extension t (p2 _)).elim (fun e => by linarith) fun e => ?_, fun v u => h.exists_bounded_local_ideal_expansion
        ((h.transcendence_under_algebraic_extension t (h.integer_weight_of_tensor_stabilizer (u.trans_lt one_lt_two))).elim Eq.le fun e => ?_)⟩, l, k⟩⟩ <;> push_cast at e <;> linarith [e.1, e.2]
  obtain ⟨⟨S, s1, s2⟩, y, mixed_anticommutator_eq_scaled_delta, y2⟩ := h'.exists_norm_four_vector T' (definable_formula_exists_arrays x) n
  obtain ⟨F, E, e⟩ := exists_map_of_aeval_eq_zero_iff group_action_of_lie_data h h' bounded_degree_functions W (a x) (p1 x) (bracket_quadratic_form_le x) mixed_anticommutator_eq_scaled_delta y2 (o.imp_right And.left)
  have log_height_ratio_le : 6 ≤ Module.finrank ℂ ↥(f.range.toSubmodule ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) 1) := by
    refine (s1.trans (card_le_card_of_surjOn (s := {j | w' j ⬝ᵥ q x = 1}) w' fun v m => (W'.ex (s2 v m).1).elim fun j e =>
      ⟨j, mem_filter.2 ⟨mem_univ j, e ▸ (s2 v m).2⟩, e⟩)).trans ?_
    rw [← Fintype.card_subtype, ← finrank_span_eq_card ((B'.linearIndependent.comp _ Subtype.val_injective).map' f.toLinearMap
      (LinearMap.ker_eq_bot.2 group_action_of_lie_data))]
    exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨f.mem_range_self _,
      Module.End.mem_eigenspace_iff.2 ((a x _).trans ((congrArg f (W'.isolate_weight_component _ j)).trans (by
        rw [(bracket_quadratic_form_le x).pol_100, j.2, map_smul, Int.cast_one]; rfl)))⟩))
  refine ⟨T.1, (h'.exists_large_period_chart_family T').1.trans (finrank_eq_card_index b').ge, fun y m => (galois_valuation_estimate group_action_of_lie_data h h' W E fun i => norm_bound_operator_action _ (bounded_degree_functions _ (b'.h' i).2) _ m).1,
    fun y k => (galois_valuation_estimate group_action_of_lie_data h h' W E fun i => k _ (b'.h' i).2).2, x, x.2, ?_⟩
  rcases o with o | o
  · obtain ⟨⟨t, k⟩, ν, m, l, l'⟩ := mem_103 group_action_of_lie_data h h' W E (p1 x) o (fun z => n (funext fun i => Int.cast_injective (α := ℂ)
      ((bracket_quadratic_form_le x i).symm.trans (z ▸ E.ac _ _ _ (a x) (p1 x) i)))) (e o)
    refine ⟨ν, m, l, (Submodule.finrank_eq_zero.2 (eq_bot_iff.2 fun y u => ?_)).trans_lt (log_height_ratio_le.trans_lt' (by omega)), .inl ⟨⟨t, k⟩, l'⟩⟩
    exact (one_smul ℂ y).symm.trans ((Module.End.mem_eigenspace_iff.1 u.2).symm.trans (k ▸ (Submodule.mem_iInf _).1 u.1 t :))
  · obtain ⟨k, ν, m, l, l'⟩ := eigenspace_inf_finrank_bound group_action_of_lie_data h h' W E T' o.2.1 o.1.2 o.2.2 (p1 x)
    exact ⟨ν, m, l, k.trans_le log_height_ratio_le, .inr ⟨l', (finrank_eq_card_index b).trans_le o.2.1⟩⟩

end finite_scale_index.LT
