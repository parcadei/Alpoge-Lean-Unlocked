import P.NormKroneckerEqMul_M77653
import P.ExistsExponentialCountingParameters_M64142

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.Z.Ari_100
open Matrix MvPolynomial Filter Topology finite_scale_index.IsHypersurfacePresentation finite_scale_index.H finite_scale_index.L finite_scale_index.fib_100
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators Alg_100)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.analytic_on_complex_ball (smooth_continuity_condition_2)
variable {M : ℕ} {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (c₁ : Fin (C.r 3)) (T : Finset (Fin (C.r 3))) (c₀ : Fin (C.r M))

theorem valuation_eq_one_of_dvd (O : ValuationSubring ℂ) {a b : ℕ} (d : a ∣ b) (h : O.valuation (b : ℂ) = 1) : O.valuation (a : ℂ) = 1 := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, map_mul] at h
  exact ((O.valuation_le_one_iff _).2 (natCast_mem O a)).antisymm
    (h.ge.trans (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (natCast_mem O c))))
theorem valuation_le_of_norm_identity (O : ValuationSubring ℂ) {κ : Type} [Finite κ] {u : κ → ℂ} (h : u ≠ 0) : ∃ a, u a ≠ 0 ∧ ∀ i, u i / u a ∈ O := by
  obtain ⟨b, exi_122⟩ := Function.ne_iff.1 h
  haveI : Nonempty κ := ⟨b⟩
  obtain ⟨a, e⟩ := Finite.exists_max fun i => O.valuation (u i)
  have p := (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 exi_122)).trans_le (e b)
  exact ⟨a, O.valuation.ne_zero_iff.1 p.ne', fun i => (O.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact (div_le_one₀ p).2 (e i))⟩

def block_sum_equiv : Set (Option (Fin (C.r 3)) ⊕ Fin 2 × Fin (C.r M) → ℂ) := {e | ∃ x ∈ D.X, ∃ γ : Fin 2 → matrix_transformation_group D.n,
  γ 1 * (γ 0)⁻¹ ∉ D.norm_kronecker_eq_mul M ∧ C.θ 3 x c₁ ≠ 0 ∧ (fun i => e (.inl (some i))) = exists_intermediate_field_with_indep_generators (C.θ 3) c₁ x ∧
  e (.inl none) * ∏ i ∈ T, e (.inl (some i)) = 1 ∧ ∀ s, γ s ∈ D.norm_kronecker_eq_mul 3 ∧ C.θ M (arithmeticAction_1 (γ s) x) c₀ ≠ 0 ∧
    (fun i => e (.inr (s, i))) = exists_intermediate_field_with_indep_generators (C.θ M) c₀ (arithmeticAction_1 (γ s) x)}
variable {C c₁ T c₀} (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M)
include M0 lie_word_functional_list
theorem exists_exponent_sub_ne_zero {e} (h : e ∈ block_sum_equiv C c₁ T c₀) : ∃ b, e (.inr (1, b)) - e (.inr (0, b)) ≠ 0 := by
  obtain ⟨x, m, γ, n, -, -, -, a⟩ := h
  by_contra! k
  obtain ⟨β, b, e⟩ := ((C.base M M0 lie_word_functional_list).1.sep _ (rescaled_vector_mem (a 0).1 m) _ (rescaled_vector_mem (a 1).1 m)).1 (homogeneous_elimination_of_weighted_matrix (a 0).2.1 (a 1).2.1 fun b =>
    (congrFun (a 1).2.2 b).symm.trans ((sub_eq_zero.1 (k b)).trans (congrFun (a 0).2.2 b)))
  have := congrArg Subtype.val (analytic_on_complex_ball.P.exists_embedding_transcendental_image canonical_heights dvd_rfl m ⟨(γ 1)⁻¹ * (β * γ 0), mul_mem (inv_mem (a 1).1)
    (mul_mem (generated_le_of_subset lie_word_functional_list b) (a 0).1)⟩ (by rw [analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, ← e, inverse_action_action]))
  rw [inv_mul_eq_one.1 this, mul_inv_cancel_right] at n
  exact n b
theorem block_set_stable_under_automorphisms (σ : ℂ ≃+* ℂ) (h : ∀ a ∈ Alg_100, σ a = a) : ∀ e ∈ block_sum_equiv C c₁ T c₀, (fun j => σ (e j)) ∈ block_sum_equiv C c₁ T c₀ := by
  rintro e ⟨x, m, γ, n, n1, e1, e2, a⟩
  have ex := C.ex M σ M0 lie_word_functional_list (h _ (zeta_mem_algebraic_numbers C M0 lie_word_functional_list))
  obtain ⟨x', u, shifted_commutator_sandwich_eq_zero, mul_106⟩ := ex.1 x m
  have j := (C.ex 3 σ three_pos dvd_rfl (h _ (zeta_mem_algebraic_numbers C three_pos dvd_rfl))).2 _ _ _ shifted_commutator_sandwich_eq_zero (C.wf _ _ _ _ shifted_commutator_sandwich_eq_zero).2.2.1
  have k : ∀ s, ∃ β ∈ D.norm_kronecker_eq_mul 3, ConjugatePeriodLattice M (γ s).1 β.1 ∧ SiegelGeometry.F.FilteredMatrixExpansion D.X (C.θ M) σ (arithmeticAction_1 (γ s) x) (arithmeticAction_1 β x') := fun s => by
    obtain ⟨z, v, l1, exists_square_decomposition_of_quartic⟩ := ex.1 _ (rescaled_vector_mem (a s).1 m)
    obtain ⟨β, b, rfl, l⟩ := (graded_matrix_ring C).aeval_preserves_congruence shifted_commutator_sandwich_eq_zero (a s).1 l1
    have := conjugate_period_lattice_trans (is_symm_congr (conjugate_period_lattice_mul exists_square_decomposition_of_quartic conjugate_period_lattice_refl)) (conjugate_period_lattice_trans (l M M0) (conjugate_period_lattice_mul conjugate_period_lattice_refl mul_106))
    rw [one_mul, mul_one] at this
    exact ⟨β, b, this, ex.2 _ _ _ l1 exists_square_decomposition_of_quartic⟩
  choose β evr_100 blm_100 def_100 using k
  exact ⟨x', j.2.1, β, fun w => n ((mem_congruence_image_iff (a 1).1 (a 0).1).2 (conjugate_period_lattice_trans (blm_100 1) (conjugate_period_lattice_trans ((mem_congruence_image_iff (evr_100 1) (evr_100 0)).1 w)
    (is_symm_congr (blm_100 0))))), (eq_zero_of_all_conjugates_killed j _).2 n1, _root_.funext fun i => (congrArg σ (congrFun e1 i)).trans (filtered_expansion_entries j _ i),
    by rw [← map_prod σ, ← map_mul, e2, map_one], fun s => ⟨evr_100 s, (eq_zero_of_all_conjugates_killed (def_100 s) _).2 (a s).2.1,
      _root_.funext fun i => (congrArg σ (congrFun (a s).2.2 i)).trans (filtered_expansion_entries (def_100 s) _ i)⟩⟩
theorem is_closed_block_set (c : HomogeneousConePresentation D) (hT : T ∈ C.𝒯 3) : IsClosed (block_sum_equiv C c₁ T c₀) := by
  refine isClosed_iff_ultrafilter.2 fun z 𝒰 le hE => ?_
  obtain ⟨p, hp⟩ := Eventually.choice (l := 𝒰.toFilter) (r := fun (e : Option (Fin (C.r 3)) ⊕ Fin 2 × Fin (C.r M) → ℂ)
    (p : complex_coordinate_condition D.n ℝ × (Fin 2 → matrix_transformation_group D.n)) => p.1 ∈ D.X ∧
    p.2 1 * (p.2 0)⁻¹ ∉ D.norm_kronecker_eq_mul M ∧ C.θ 3 p.1 c₁ ≠ 0 ∧ (fun i => e (Sum.inl (some i))) = exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p.1 ∧
    e (.inl none) * ∏ i ∈ T, e (.inl (some i)) = 1 ∧ ∀ s, p.2 s ∈ D.norm_kronecker_eq_mul 3 ∧ C.θ M (arithmeticAction_1 (p.2 s) p.1) c₀ ≠ 0 ∧
      (fun i => e (.inr (s, i))) = exists_intermediate_field_with_indep_generators (C.θ M) c₀ (arithmeticAction_1 (p.2 s) p.1))
    (Eventually.mono (f := 𝒰.toFilter) (p := fun e => e ∈ block_sum_equiv C c₁ T c₀) hE fun e he => by
      obtain ⟨x, m, γ, a⟩ := he
      exact ⟨(x, γ), m, a⟩)
  have t := tendsto_pi_nhds.1 (tendsto_id'.2 le)
  have e2 : z (.inl none) * ∏ i ∈ T, z (.inl (some i)) = 1 := tendsto_nhds_unique_of_eventuallyEq
    ((t _).mul (tendsto_finset_prod T fun i _ => t _)) tendsto_const_nhds (hp.mono fun _ a => a.2.2.2.2.1)
  obtain ⟨g, y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2, h_loc_9460⟩ := exists_matrix_family_of_nonzero_product c (def_100 C) three_pos 𝒰 (z := fun e => (p e).1) (hp.mono fun _ a => ⟨a.1, a.2.2.1⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inl (some i))).congr' (hp.mono fun _ a => a.2.2.2.1)) hT (right_ne_zero_of_mul_eq_one e2)
  choose β evr_100 blm_100 using fun s => exists_multiple_of_eigenvalue_mem M0 𝒰 (g := fun e => (p e).2 s * (g e)⁻¹)
    ((hp.and y2).mono fun _ a => mul_mem (a.1.2.2.2.2.2 s).1 (inv_mem a.2))
  refine ⟨y, mixed_anticommutator_eq_scaled_delta, β, fun w => ?_, distinguished_value_2, h_loc_9460.symm, e2, fun s => ⟨evr_100 s, (hypersurface_function_comparison c (C.base M M0 lie_word_functional_list).1 (rescaled_vector_mem (evr_100 s) mixed_anticommutator_eq_scaled_delta)
    (tendsto_arithmetic_action (evr_100 s) h_le_4472) (x := fun e => arithmeticAction_1 ((p e).2 s) (p e).1) ((hp.and (blm_100 s)).mono fun e a => ⟨(a.1.2.2.2.2.2 s).2.1, ?_⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inr (s, i))).congr' (hp.mono fun _ a => (a.2.2.2.2.2 s).2.2))).imp_right Eq.symm⟩⟩
  · obtain ⟨e, a, a0, a1⟩ := (hp.and ((blm_100 0).and (blm_100 1))).exists
    refine a.2.1 ?_
    convert mul_mem (mul_mem (inv_mem a1) w) a0 using 1
    group
  · have := elimination_data_of_arithmetic_action (C.base M M0 lie_word_functional_list).1 a.2 (rescaled_vector_mem (a.1.2.2.2.2.2 s).1 a.1.1)
    rwa [← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, show β s * ((p e).2 s * (g e)⁻¹)⁻¹ * (p e).2 s = β s * g e by group, analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply] at this
theorem mem_block_set_of_polynomial_conditions (cn : smooth_continuity_condition_2) (c : HomogeneousConePresentation D) : ∀ e ∈ block_sum_equiv C c₁ T c₀, ∃ h, eval e h ≠ 0 ∧
    ∀ z, hypersurface_coefficient_family (block_sum_equiv C c₁ T c₀) z → eval z h ≠ 0 → z ∈ block_sum_equiv C c₁ T c₀ := fun e he => by
  have B := (C.base M M0 lie_word_functional_list).1
  obtain ⟨b, hb⟩ := exists_exponent_sub_ne_zero M0 lie_word_functional_list he
  obtain ⟨x, m, γ, -, -, -, -, a⟩ := he
  choose S s1 s2 using fun s => B.model.exists_bounded_eliminant_of_invariant_family _ (rescaled_vector_mem (a s).1 m)
  refine ⟨(∏ s, ∏ i ∈ S s, MvPolynomial.X (.inr (s, i))) * (MvPolynomial.X (.inr (1, b)) - MvPolynomial.X (.inr (0, b))),
    ?_, fun z hz h => ?_⟩
  · simp only [map_mul, map_prod, map_sub, eval_X]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => Finset.prod_ne_zero_iff.2 fun i w =>
      (congrFun (a s).2.2 i).trans_ne (div_ne_zero (Finset.prod_ne_zero_iff.1 (s2 s) i w) (a s).2.1)) hb
  simp only [map_mul, map_prod, map_sub, eval_X] at h
  have o : z (.inl (some c₁)) = 1 := by
    simpa only [eval_X, map_one] using hz.eq (MvPolynomial.X (.inl (some c₁))) 1 fun e ⟨x, _, _, _, n, w, _⟩ => by
      rw [eval_X, map_one]; exact (congrFun w c₁).trans (div_self n)
  have e2 : z (.inl none) * ∏ i ∈ T, z (.inl (some i)) = 1 := by
    simpa only [map_mul, map_prod, eval_X, map_one] using hz.eq (MvPolynomial.X (.inl none) *
      ∏ i ∈ T, MvPolynomial.X (.inl (some i))) 1 fun e ⟨x, _, _, _, _, _, w, _⟩ => by
        simpa only [map_mul, map_prod, eval_X, map_one] using w
  have k : ∀ s, ∃ y ∈ D.X, C.θ M y c₀ ≠ 0 ∧ (fun i => z (.inr (s, i))) = exists_intermediate_field_with_indep_generators (C.θ M) c₀ y ∧
      (fun i => z (.inl (some i))) = exists_intermediate_field_with_indep_generators (C.θ 3) c₁ y := fun s => by
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := exists_point_of_nonvanishing_product B (hz.map (fun i => .inr (s, i)) fun e ⟨x, m, γ, _, _, _, _, a⟩ =>
      ⟨_, rescaled_vector_mem (a s).1 m, (a s).2⟩) ⟨_, s1 s, Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) s (Finset.mem_univ _)⟩
    exact ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, (exists_extension_of_frame cn c ordered_family_iso_one (fun γ g => ⟨γ, generated_le_of_subset lie_word_functional_list g, (one_mul _).trans (mul_one _).symm⟩) C M0 lie_word_functional_list
      (hz.map (Sum.elim (fun i => .inr (s, i)) fun i => .inl (some i)) fun e ⟨x, m, γ, _, _, w, _, a⟩ =>
        ⟨_, rescaled_vector_mem (a s).1 m, (a s).2.1, (a s).2.2, w.trans ((congrArg _ (one_action_eq _)).trans
          (projective_ratio_map (elimination_data_of_arithmetic_action (def_100 C) (a s).1 m))).symm⟩) mixed_anticommutator_eq_scaled_delta y2 h_le_4472).trans (congrArg _ (one_action_eq y))⟩
  choose y mixed_anticommutator_eq_scaled_delta y2 h_le_4472 distinguished_value_2 using k
  have n : ∀ s, C.θ 3 (y s) c₁ ≠ 0 := fun s => (div_ne_zero_iff.1 (((congrFun (distinguished_value_2 s) c₁).symm.trans o).trans_ne one_ne_zero)).1
  choose β evr_100 blm_100 using fun s => ((def_100 C).sep _ (mixed_anticommutator_eq_scaled_delta 0) _ (mixed_anticommutator_eq_scaled_delta s)).1 (homogeneous_elimination_of_weighted_matrix (n 0) (n s) (congrFun ((distinguished_value_2 s).symm.trans (distinguished_value_2 0))))
  refine ⟨y 0, mixed_anticommutator_eq_scaled_delta 0, β, fun w => right_ne_zero_of_mul h (sub_eq_zero.2 ?_), n 0, distinguished_value_2 0, e2, fun s =>
    ⟨evr_100 s, by rw [← blm_100]; exact ⟨y2 s, h_le_4472 s⟩⟩⟩
  have := projective_ratio_map (c₀ := c₀) (elimination_data_of_arithmetic_action B w (rescaled_vector_mem (evr_100 0) (mixed_anticommutator_eq_scaled_delta 0)))
  rw [← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right, ← blm_100, ← blm_100, ← h_le_4472, ← h_le_4472] at this
  exact congrFun this b
omit M0 lie_word_functional_list

theorem homogeneous_relation_of_graded_vanishing (cn : smooth_continuity_condition_2) (ch : holds_after_finite_extension.differential_continuity_condition_36) (exi_145 : intermediate_field_polynomial_condition_5) (quadratic_forms_eq_sum_embeddings : global_valuation_condition_19) : theta_congruence_up_to_sign := by
  intro D C M M0 lie_word_functional_list
  obtain ⟨c, -⟩ := ch D
  choose N is_compatible_lie_extension hN using fun t : Fin (C.r 3) × C.𝒯 3 × Fin (C.r M) => quadratic_forms_eq_sum_embeddings _ _ (block_sum_equiv C t.1 t.2.1.1 t.2.2)
    (fun b => MvPolynomial.X (.inr (1, b)) - MvPolynomial.X (.inr (0, b))) (block_set_stable_under_automorphisms M0 lie_word_functional_list) fun z hz => by
      simpa only [map_sub, aeval_X] using exists_exponent_sub_ne_zero M0 lie_word_functional_list ((exi_145 _).2 _ (is_closed_block_set M0 lie_word_functional_list c t.2.1.2) (mem_block_set_of_polynomial_conditions M0 lie_word_functional_list cn c) hz)
  refine ⟨∏ t, N t, Finset.prod_pos fun t _ => is_compatible_lie_extension t, fun x m γ g O c₀ v nb n n' h => by_contra fun w => ?_⟩
  obtain ⟨c₁, shifted_commutator_sandwich_eq_zero, mul_106⟩ := valuation_le_of_norm_identity O ((def_100 C).model.ne x m)
  obtain ⟨T, hT, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ : ∃ T ∈ C.𝒯 3, 1 ≤ O.valuation (∏ i ∈ T, C.θ 3 x i / C.θ 3 x c₁) := by
    by_contra! k
    exact nb ⟨c₁, mul_106, shifted_commutator_sandwich_eq_zero, k⟩
  obtain ⟨b, hb⟩ := hN (c₁, ⟨T, hT⟩, c₀) O (valuation_eq_one_of_dvd O (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)) v)
    (Sum.elim (fun o => o.elim (∏ i ∈ T, C.θ 3 x i / C.θ 3 x c₁)⁻¹ (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ x))
      fun p => exists_intermediate_field_with_indep_generators (C.θ M) c₀ (![x, arithmeticAction_1 γ x] p.1) p.2)
    ⟨x, m, ![1, γ], fun a => w (by simpa using a), shifted_commutator_sandwich_eq_zero, rfl,
      inv_mul_cancel₀ (O.valuation.ne_zero_iff.1 (zero_lt_one.trans_le ad_mul_vec_eq_inclusion_mul_ad_mul_projection).ne'), Fin.forall_fin_two.2
        ⟨⟨one_mem _, (congrArg (C.θ M · c₀) (analytic_on_complex_ball.P.one_matrix_action x)).trans_ne n, 
          congrArg (exists_intermediate_field_with_indep_generators (C.θ M) c₀) (analytic_on_complex_ball.P.one_matrix_action x).symm⟩, g, n', rfl⟩⟩ (by
      rintro ((_ | i) | ⟨s, i⟩)
      · exact (O.valuation_le_one_iff _).1 ((map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ ad_mul_vec_eq_inclusion_mul_ad_mul_projection))
      · exact mul_106 i
      · revert s
        exact Fin.forall_fin_two.2 ⟨(h i).1, Set.mem_of_eq_of_mem (sub_add_cancel _ _).symm
          (add_mem ((O.valuation_le_one_iff _).1 (h i).2.le) (h i).1)⟩)
  rw [map_sub (aeval _), aeval_X, aeval_X] at hb
  exact (h b).2.ne hb

end finite_scale_index.Z.Ari_100
