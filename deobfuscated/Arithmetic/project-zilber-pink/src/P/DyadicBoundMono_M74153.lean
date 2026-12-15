import P.PolynomialSumRangeBound_M81118
import P.BlockMatrixPosDef_M04731

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.period_block_projection
open SiegelGeometry Matrix is_admissible_matrix.small_range_lie_subspace_laws is_admissible_matrix.LT.ComplexMatrices Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g₁ r₁ g r : ℕ}

theorem sandwiched_adjoint_mem (𝔩 : Lie G) (T : WittCoordinateLift G) : dyadic_quadratic_valuation_bound 𝔩 T ≤ G ^ 2 := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix, sq])
theorem dyadic_bound_mono {𝔩 𝔨 : Lie G} (h : 𝔩 ≤ 𝔨) (T : WittCoordinateLift G) : dyadic_quadratic_valuation_bound 𝔩 T ≤ dyadic_quadratic_valuation_bound 𝔨 T :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))

theorem rank_preserving_evaluation_estimate (l : ComplexMatrixIdentities) {s : WittCoordinateLift (g₁ + r₁)} {T₀ T : WittCoordinateLift (g + r)} {𝔩 : Lie (g + r)} (hs : s ∈ theta_coordinate_value_pow_four_transform g₁ r₁) (n0 : lie_subspace_compatible 𝔩 T₀)
    (w : T ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 T₀) : sd (polynomial_sum_bound (polynomial_sum_bound s T₀) T) ≤ sd (polynomial_sum_bound s T₀) + dyadic_quadratic_valuation_bound (𝔩 ⊓ subobject_of_weighted_submodule T) T := by
  have h0 := (block_sum_mem_iff s T₀).2 ⟨hs, n0.1⟩
  have h := (block_sum_mem_iff _ T).2 ⟨h0, w.1⟩
  have n1 := ((l.analytic_continuity_2 _ _ _ _ n0).2.1 T w).1
  obtain ⟨a1, -, a2, a3, -⟩ := (l.module_condition_1 g r).2.2 T w.1
  obtain ⟨evr_100, -, -, def_100, -⟩ := (l.module_condition_1 g r).2.2 T₀ n0.1
  have exists_symplectic_action_with_shift := (a3 𝔩 n0.2.1).1 n1
  have key := paired_induction l.analytic_matrix_condition_20 h (fun A B => B ∈ subobject_of_weighted_submodule T ∧ ∃ A' B₀, A = sum_root_multiplicity_eq_degree A' B₀ ∧ B₀ ∈ 𝔩.normalizer ∧ B - B₀ ∈ 𝔩)
    ⟨zero_mem _, 0, 0, block_sum_zero.symm, zero_mem _, by simp⟩ (by
      rintro _ B _ B' ⟨x1, A, C, rfl, deformed_anticommutator, cubic_parameter_bound⟩ ⟨mixed_anticommutator_eq_scaled_delta, A', C', rfl, y2, h_le_4472⟩
      refine ⟨⟨add_mem x1 mixed_anticommutator_eq_scaled_delta, _, _, pair_map_add .., add_mem deformed_anticommutator y2, add_sub_add_comm B B' C C' ▸ add_mem cubic_parameter_bound h_le_4472⟩,
        LieSubalgebra.lie_mem _ x1 mixed_anticommutator_eq_scaled_delta, _, _, bracket_block_diagonal .., LieSubalgebra.lie_mem _ deformed_anticommutator y2, ?_⟩
      have := sub_mem ((𝔩.mem_normalizer_iff _).1 deformed_anticommutator _ h_le_4472) ((𝔩.mem_normalizer_iff _).1 (exists_symplectic_action_with_shift mixed_anticommutator_eq_scaled_delta) _ cubic_parameter_bound)
      convert this using 1
      simp only [Ring.lie_def]
      noncomm_ring) (by
      rintro c _ B ⟨x1, A, C, rfl, deformed_anticommutator, cubic_parameter_bound⟩
      exact ⟨LieSubalgebra.smul_mem _ c x1, _, _, smul_block_matrix .., LieSubalgebra.smul_mem _ c deformed_anticommutator, smul_sub c B C ▸ 𝔩.smul_mem c cubic_parameter_bound⟩)
    fun f => ⟨mem_cell_iff_scaled_bounds.1 a1.2.2 f, _, _, by rw [transform_bound_of_continuation l.analytic_matrix_condition_20 s T₀ h0, map_block_matrix _ f.map_zero],
      (def_100 𝔩 n0.2.1).1 n0 (mem_cell_iff_scaled_bounds.1 evr_100.2.2 f), Matrix.map_sub f f.map_sub (transfer_invariant_valuation_predicate T) (transfer_invariant_valuation_predicate T₀) ▸ mem_cell_iff_scaled_bounds.1 w.2 f⟩
  obtain ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := differential_condition_of_matrix_identities l _ _ _ _ _ h0 T w.1
  refine ad_mul_vec_eq_inclusion_mul_ad_mul_projection.le.trans (Nat.add_le_add_left ((((l.analytic_continuity_2 _ _ _ _ shifted_commutator_sandwich_eq_zero).2.2.2.1 _ ((l.analytic_continuity_2 _ _ _ _ n1).2.2.2.1 _
    (a2 _ a1).1).1).2.2.2.1.1 fun T' h' => ⟨h'.1, mem_cell_iff_scaled_bounds.2 fun f => ?_⟩).trans (dyadic_bound_mono inf_le_right T)) _)
  have c := mul_106.le h'
  have d := mem_cell_iff_scaled_bounds.1 (sub_mem c.2.2 ((l.module_condition_1 _ _).2.2 _ h).1.2.2) f
  rw [transform_bound_of_continuation l.analytic_matrix_condition_20 _ T' c.1, transform_bound_of_continuation l.analytic_matrix_condition_20 _ T h, block_matrix_sub, sub_self, map_block_matrix _ f.map_zero,
    Matrix.map_zero _ f.map_zero] at d
  obtain ⟨_, B, ⟨x1, A, C, rfl, -, cubic_parameter_bound⟩, e⟩ := key _ d
  obtain ⟨e1, rfl⟩ := paired_data_injective e
  obtain ⟨-, rfl⟩ := paired_data_injective (block_sum_zero.trans e1)
  rw [sub_zero] at cubic_parameter_bound
  exact ⟨cubic_parameter_bound, x1⟩

theorem subobject_ultraproduct_of_matrix_identities (l : ComplexMatrixIdentities) : SubobjectUltraproduct := by
  intro g r j 𝔩 τ₀ p n h
  induction j with
  | zero => exact (sandwiched_adjoint_mem _ _).trans (by simp)
  | succ j ih =>
    rcases j with _ | j
    · exact (sandwiched_adjoint_mem _ _).trans (by simp)
    have a := (l.analytic_continuity_2 _ _ _ _ n).2.1 _ (h (Fin.last j).castSucc)
    have := rank_preserving_evaluation_estimate l (block_matrix_pos_def j (Fin.init (Fin.init p)) fun _ => (h _).1) a.1 (a.2.1.ge (h (Fin.last (j + 1))))
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    exact this.trans (Nat.add_le_add_right (ih (Fin.init p) fun _ => h _) _)

end is_admissible_matrix.period_block_projection
