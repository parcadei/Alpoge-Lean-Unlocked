import P.DisjointAverageNormDistBounds_M20993
import P.PolynomialExpressionBoundMapOfMonomial_M54276

open Filter Topology UniformSpace
open scoped InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem finite_module_of_matrix_bounds : height_data_analytic_differential_condition → continuous_matrix_condition_1 → matrix_continuity_condition → matrix_continuity_condition_4 → matrix_continuity_condition_1 := by
  intro frame_comp_inl coeff_eq_sum_mul str exists_local_modular_solution S _ _ P hP r b ⟨hb, sp⟩
  obtain ⟨mem_level_three_of_related, e, e', -, -, -, mul_height_le_exp_of_log_height, -, -, -, -, -, -, -, -, ad, -⟩ := coeff_eq_sum_mul S P hP.1
  obtain ⟨s1, s2⟩ := str S P hP
  have subgroup_image_eq_orbit := exists_local_modular_solution S P hP
  have exists_continuous_polynomial_divided_difference : SplitLieQuotient P.d P.d' := fun u v => by
    rw [e', LinearMap.add_apply, inner_add_right, ← mem_level_three_of_related.split_lie_quotient u v, ← mem_level_three_of_related.adj u v, ← inner_add_left]
    exact congrArg (⟪·, v⟫_ℂ) (LinearMap.congr_fun e u)
  have combine_algebra_blocks : ∀ y ∈ P.hypersurface_bound_of_jacobian, ∀ i, y.completion (b i) ∈ Submodule.span ℂ (Set.range b) := fun y m i =>
    sp.ge (s2 y m _ (sp.le (Submodule.subset_span ⟨i, rfl⟩)))
  have mu := fun y (m : y ∈ P.hypersurface_bound_of_jacobian) => (ad y m).elim fun y' h => number_field_dedekind_domain_condition_1.mul hb (y := y) (y' := y') h.2.symm (combine_algebra_blocks y m) (combine_algebra_blocks y' h.1) (completion_tuple b) fun _ => rfl
  have m1 : completion_tuple b 1 = 1 := Matrix.ext fun i j => (congrArg (⟪b i, ·⟫_ℂ) (number_field_dedekind_domain_condition_1.completion_one_apply (b j))).trans (orthonormal_iff_ite.1 hb i j)
  have index_mem : P.N ∈ P.hypersurface_bound_of_jacobian := Algebra.subset_adjoin (Or.inl rfl)
  have left_mul_linear_map : P.L ∈ P.hypersurface_bound_of_jacobian := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have h_mem_1086 : P.Λ ∈ P.hypersurface_bound_of_jacobian := Algebra.subset_adjoin (Or.inr (Or.inr rfl))
  have matrix_tuple_value := (number_field_dedekind_domain_condition_1.map_pow_and_aeval_of_map_mul_right (completion_tuple b) m1 (T := P.T) fun x => ((mu _ (add_mem index_mem (P.hypersurface_bound_of_jacobian.smul_mem (sub_mem left_mul_linear_map h_mem_1086) _))).1 x).2).2
  have wt : ∀ X c, DifferentialHeightData P.h X c → DifferentialHeightData (completion_tuple b P.h) (completion_tuple b X) c := fun X c h => by
    unfold DifferentialHeightData at h ⊢
    rw [← ((mu _ mul_height_le_exp_of_log_height).1 X).1, ← ((mu _ mul_height_le_exp_of_log_height).1 X).2, ← map_sub, h, map_smul]
  have st : ∀ k ∈ Submodule.span ℂ (Set.range b), ∃ s : ℕ → S, Tendsto (fun j => (s j : Completion S)) atTop (𝓝 k) ∧
      (Tendsto (fun j => P.exists_real_invertible_intertwiner (s j)) atTop (𝓝 0) ∧ Tendsto (fun j => P.complex_linear_endomorphism (s j)) atTop (𝓝 0)) ∧
        Tendsto (fun j => P.disjoint_average_norm_dist_bounds (s j)) atTop (𝓝 0) ∧ Tendsto (fun j => P.complex_endomorphism (s j)) atTop (𝓝 0) := fun k m => by
    obtain ⟨s, h1, h2⟩ := (s1 k).1.1 (sp.le m)
    exact ⟨s, h1, ⟨h2 _ (by simp), h2 _ (by simp)⟩, h2 _ (by simp), h2 _ (by simp)⟩
  have sum_mul_map_sub_sum : ∀ X ∈ [(P.d, P.d'), (P.exists_real_invertible_intertwiner, P.complex_linear_endomorphism), (P.disjoint_average_norm_dist_bounds, P.complex_endomorphism)], ∀ a ∈ (Submodule.span ℂ (Set.range b))ᗮ, ComplexOperatorData.tensor_subspace_condition X.2 a →
      ∃ s : ℕ → S, Tendsto (fun j => ((X.1 (s j) : S) : Completion S)) atTop (𝓝 a) := fun X m a map_tensor_action_1 p => by
    obtain ⟨u, -, s, -, h⟩ := subgroup_image_eq_orbit a (sp ▸ map_tensor_action_1) X m p
    exact ⟨s, h⟩
  refine ⟨?_, m1, mu, fun x x' h => Matrix.ext fun i j => (number_field_dedekind_domain_condition_1.inner_completion_adjoint h (b i) (b j)).symm.trans (inner_conj_symm _ _).symm, ?_, ?_,
    ⟨?_, wt _ _ hP.1.sl.hL, wt _ _ hP.1.sl.hΛ, ?_⟩, fun u => ?_, fun x β => number_field_dedekind_domain_condition_1.bound hb _ _ (number_field_dedekind_domain_condition_1.norm_completion_apply_le x) β, ?_, fun s z t => ⟨number_field_dedekind_domain_condition_1.ball_subset_of_local_bounds exists_continuous_polynomial_divided_difference ?_, number_field_dedekind_domain_condition_1.ball_subset_of_local_bounds exists_continuous_polynomial_divided_difference.symm z⟩⟩
  · rw [← sp, finrank_span_eq_card hb.linearIndependent, Fintype.card_fin]
  · exact (matrix_tuple_value _).symm.trans ((congrArg (completion_tuple b) hP.1.transfer_invariant_valuation_predicate).trans (map_zero _))
  · exact (map_sum (completion_tuple b) _ _).trans (Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans (congrArg _ (matrix_tuple_value _)))
  · rw [← ((mu _ left_mul_linear_map).1 _).1, ← ((mu _ left_mul_linear_map).1 _).2, ← map_sub, hP.1.sl.lefschetz_commutator]
  · obtain ⟨n, hn⟩ := hP.1.sl.nil
    exact ⟨n, by rw [← (number_field_dedekind_domain_condition_1.map_pow_and_aeval_of_map_mul_right (completion_tuple b) m1 fun x => ((mu _ h_mem_1086).1 x).2).1, hn, map_zero]⟩
  · rw [← sp]
    exact ⟨(number_field_dedekind_domain_condition_1.size hb u).1, (number_field_dedekind_domain_condition_1.size hb u).2, number_field_dedekind_domain_condition_1.tensor_condition_completion_iff u⟩
  · refine List.forall_mem_cons.2 ⟨number_field_dedekind_domain_condition_1.prime_power_modulus_comparison hb exists_continuous_polynomial_divided_difference (fun k m => (st k m).imp fun s h => ⟨h.1, ?_, ?_⟩) (sum_mul_map_sub_sum (P.d, P.d') (.head _)), List.forall_mem_cons.2
      ⟨number_field_dedekind_domain_condition_1.prime_power_modulus_comparison hb mem_level_three_of_related.split_lie_quotient (fun k m => (st k m).imp fun s h => ⟨h.1, h.2.1⟩) (sum_mul_map_sub_sum (P.exists_real_invertible_intertwiner, P.complex_linear_endomorphism) (.tail _ (.head _))), List.forall_mem_singleton.2
        (number_field_dedekind_domain_condition_1.prime_power_modulus_comparison hb mem_level_three_of_related.adj (fun k m => (st k m).imp fun s h => ⟨h.1, h.2.2⟩) (sum_mul_map_sub_sum (P.disjoint_average_norm_dist_bounds, P.complex_endomorphism) (.tail _ (.tail _ (.head _)))))⟩⟩
    · have := h.2.1.1.add h.2.2.1
      rw [add_zero] at this
      exact this.congr fun j => (LinearMap.congr_fun e _).symm
    · have := h.2.1.2.add h.2.2.2
      rw [add_zero] at this
      exact this.congr fun j => (LinearMap.congr_fun e' _).symm
  · have : P.σ s = (-1 : ℂ) ^ 0 • s := ((frame_comp_inl _ P.n P.T).2.2.2 S number_field_dedekind_domain_condition_1.lie_representation_of_adjoint_generation 0 s (Nat.zero_le _) (t.trans (by simp [prime_ideal_extension_step]))).2
    show -(P.σ (P.d (P.σ s))) = 0
    rw [this, map_smul, z, smul_zero, map_zero, neg_zero]

end ProjectiveVarieties_1.centralizes_rational_vector
