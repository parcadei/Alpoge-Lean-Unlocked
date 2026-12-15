module

public import P.ScaledPairEqSmulIff_M31797
public import P.FlatTensorRepresentation_M30288

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteConfigurations_2
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset indexed_three_by_three_matrix} {j : ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem theta_pair_index_injective (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (j : ℕ) :
    Function.Injective fun u : ρ × κ × CMFieldProperties_1 I j => theta_pair_index_map s I E j u.1 u.2.1 u.2.2 := by
  rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  have h1 := congrFun h (.inl false)
  have h2 := congrFun h (.inl true)
  simp [theta_pair_index_map] at h1 h2
  rw [h1.1, h2.1, CMFieldProperties_1.scaled_pair_sum_bot h1.2]

def theta_direction_system (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (j : ℕ) : RootedDirectionSystem (real_matrix_index E) where
  U := ρ × κ × CMFieldProperties_1 I j
  X := matrix_family_index ρ κ I j
  c u := s.v u.1 u.2.1
  l u := theta_pair_index_map s I E j u.1 u.2.1 u.2.2
  inj := theta_pair_index_injective s I E j

theorem theta_error_tensor_size_eq (φ : BoundedTensorFunctional (real_matrix_index E)) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) :
    (theta_direction_system s I E j).val φ (.inl false) (theta_error_entry s I E j (.inl false)) =
      φ.weighted_tensor_size (tendsto_centered_value_log s I E j) (theta_error_entry s I E j) := by
  unfold RootedDirectionSystem.val
  congr 1
  · funext z
    simp only [RootedDirectionSystem.exists_ring_model_of_product_independence, theta_direction_system, tendsto_centered_value_log]
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ =>
      (Fintype.sum_prod_type _).trans (sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
        by dsimp only; congr 1))
  · funext v a
    rcases v with (_ | _) | e <;> simp [theta_error_entry]

def theta_block_matrix_model (φ : BoundedTensorFunctional (real_matrix_index E)) (v : Matrix ρ κ ℤ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ') (I : Finset indexed_three_by_three_matrix) (j : ℕ)
    (h : (∃ r i, v r i ≠ 0) ∨ ∃ u, (theta_direction_system s' I E j).c u ≠ 0) : BlockMatrixModel ρ κ E :=
  ⟨φ, v, theta_direction_system s' I E j, theta_error_entry s' I E j (.inl false), h⟩

theorem theta_error_of_filtration_sum (φ : BoundedTensorFunctional (real_matrix_index E)) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ') (hj : #I ≤ j)
    (h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (theta_direction_system s' I E j).c u ≠ 0) :
    φ.weighted_tensor_size (tendsto_centered_value_log (s.pol_100 s') I E j) (theta_error_entry (s.pol_100 s') I E j) =
      (theta_block_matrix_model φ s.v s' I j h).relation_witness_row (pair_sum_setoid s.x I E j) fun i => s.β i - configuration_statistic (s.x i) I j := by
  obtain ⟨h_loc_16306⟩ := CMFieldProperties_1.nonempty_blowup_comparison hj
  rw [← theta_error_tensor_size_eq, BlockMatrixModel.relation_witness_row]
  refine (RootedDirectionSystem.weight_comparison_of_reindex φ (.inl false) (N := theta_direction_system (s.pol_100 s') I E j)
    (N' := (theta_block_matrix_model φ s.v s' I j h).operator_family_lipschitz_bound (pair_sum_setoid s.x I E j))
    (fun | .inl u => (.inl u.1, .inl u.2.1, u.2.2) | .inr u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    iterate 2 simp [theta_direction_system, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100]
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) <;> simp [theta_direction_system, BlockMatrixModel.operator_family_lipschitz_bound, theta_block_matrix_model, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100]
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) v
    · simp only [BlockMatrixModel.operator_family_lipschitz_bound]
      rw [BlockMatrixModel.common_index_compatibility]
      rcases v with (_ | _) | a
      iterate 2
        change _ ↔ _ ∧ ω = ω'
        simp [theta_direction_system, theta_pair_index_map, exists_common_coordinate_indexing, CMFieldProperties_1.scaled_pair_sum_bot.eq_iff]
      · simp only [theta_direction_system, theta_pair_index_map, exists_common_coordinate_indexing, exists_padic_embedding_norm_ge, pair_sum_setoid, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, Sum.elim_inl,
          Prod.mk.injEq, Sum.inl.injEq]
        refine and_congr_right fun h => ?_
        subst h
        exact Setoid.ker_def.symm
    all_goals rcases v with (_ | _) | a <;>
      simp [theta_direction_system, BlockMatrixModel.operator_family_lipschitz_bound, BlockMatrixModel.derivation_minor_term, theta_block_matrix_model, theta_pair_index_map, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100]
  · exact h.elim (fun ⟨r, i, hr⟩ => ⟨.inl (r, i, h_loc_16306), by simpa [BlockMatrixModel.operator_family_lipschitz_bound, theta_block_matrix_model] using hr⟩)
      fun ⟨u, hu⟩ => ⟨.inr u, hu⟩
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) <;>
      simp [BlockMatrixModel.operator_family_lipschitz_bound, BlockMatrixModel.wt, BlockMatrixModel.derivation_minor_term, exists_common_coordinate_indexing, theta_direction_system, theta_pair_index_map, theta_error_entry, theta_block_matrix_model, DerivationEmbeddingInvariance.pol_100,
        DerivationEmbeddingInvariance.bal_100]

theorem tendsto_model_error_zero (K K' : ℝ) :
    Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) * (2 / 2 ^ p.2) + K * (det_scaled_evaluations_eq_smul p.2 * (p.2 + 1)) + K' / p.1)
      model_lifting_principles_1 (𝓝 0) := by
  have h2 : Tendsto (fun j : ℕ => (2 : ℝ) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hw : Tendsto (fun j : ℕ => det_scaled_evaluations_eq_smul j * (j + 1)) atTop (𝓝 0) := by
    have h := (((tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)).const_mul 4).sqrt
    rw [mul_zero, Real.sqrt_zero] at h
    refine h.congr fun j => ?_
    rw [Function.comp_apply, det_scaled_evaluations_eq_smul, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j + 1),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  have hL := ((tendsto_const_div_atTop_nhds_zero_nat K').comp tendsto_fst).mono_left
    (curry_le_prod (m := (hyperfilter ℕ : Filter ℕ)))
  have hj := Tendsto.curry (la := atTop) (lb := (hyperfilter ℕ : Filter ℕ)) (lc := 𝓝 0)
    (f := fun L j : ℕ => (L : ℝ) * (2 / 2 ^ j) + K * (det_scaled_evaluations_eq_smul j * (j + 1))) (.of_forall fun L => by
      simpa using ((h2.const_mul (L : ℝ)).add (hw.const_mul K)).mono_left Nat.hyperfilter_le_atTop)
  rw [← add_zero (0 : ℝ)]
  exact hj.add hL

theorem eventually_pos_and_ge (j₀ : ℕ) : ∀ᶠ p in model_lifting_principles_1, 0 < p.1 ∧ j₀ ≤ p.2 := by
  unfold model_lifting_principles_1
  exact eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL =>
    ((eventually_ge_atTop j₀).filter_mono Nat.hyperfilter_le_atTop).mono fun j hj => ⟨hL, hj⟩)

end Ari_102.FiniteConfigurations.FiniteConfigurations_2
