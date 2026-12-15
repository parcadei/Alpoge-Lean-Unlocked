module

public import P.ScaledPairEqSmulIff_M31797
public import P.FlatTensorRepresentation_M30288

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteConfigurations_2
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset indexed_three_by_three_matrix} {j : ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem theta_pair_index_injective (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (j : ℕ) :
    Function.Injective fun u : ρ × κ × CMFieldProperties_1 I j => theta_pair_index_map s I E j u.1 u.2.1 u.2.2 := by
  rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrFun h (.inl false))
  obtain ⟨h3, -⟩ := Prod.ext_iff.1 (congrFun h (.inl true))
  rw [show i = i' from Sum.inl.inj h1, show ω = ω' from CMFieldProperties_1.scaled_pair_sum_bot h2, show r = r' from Sum.inr.inj h3]

def theta_direction_system (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (j : ℕ) : RootedDirectionSystem (real_matrix_index E) where
  U := ρ × κ × CMFieldProperties_1 I j
  X := matrix_family_index ρ κ I j
  c u := s.v u.1 u.2.1
  l u := theta_pair_index_map s I E j u.1 u.2.1 u.2.2
  inj := theta_pair_index_injective s I E j

theorem theta_error_tensor_size_eq (φ : BoundedTensorFunctional (real_matrix_index E)) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) :
    (theta_direction_system s I E j).val φ (.inl false) (theta_error_entry s I E j (.inl false)) = φ.weighted_tensor_size (tendsto_centered_value_log s I E j) (theta_error_entry s I E j) := by
  have h1 : (theta_direction_system s I E j).exists_ring_model_of_product_independence = tendsto_centered_value_log s I E j := funext fun z => by
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ => (Fintype.sum_prod_type _).trans ?_)
    exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ite_congr_of_iff Iff.rfl
  refine congrArg₂ φ.weighted_tensor_size h1 (funext₂ fun p a => ?_)
  rcases p with (_ | _) | _ <;> simp [theta_error_entry]

def theta_block_matrix_model (φ : BoundedTensorFunctional (real_matrix_index E)) (v : Matrix ρ κ ℤ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ') (I : Finset indexed_three_by_three_matrix) (j : ℕ)
    (h : (∃ r i, v r i ≠ 0) ∨ ∃ u, (theta_direction_system s' I E j).c u ≠ 0) : BlockMatrixModel ρ κ E :=
  ⟨φ, v, theta_direction_system s' I E j, theta_error_entry s' I E j (.inl false), h⟩

theorem theta_error_of_filtration_sum (φ : BoundedTensorFunctional (real_matrix_index E)) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ') (hj : #I ≤ j)
    (h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (theta_direction_system s' I E j).c u ≠ 0) :
    φ.weighted_tensor_size (tendsto_centered_value_log (s.pol_100 s') I E j) (theta_error_entry (s.pol_100 s') I E j) =
      (theta_block_matrix_model φ s.v s' I j h).relation_witness_row (pair_sum_setoid s.x I E j) fun i => s.β i - configuration_statistic (s.x i) I j := by
  have := CMFieldProperties_1.nonempty_blowup_comparison hj
  rw [← theta_error_tensor_size_eq]
  refine (RootedDirectionSystem.weight_comparison_of_reindex (N := theta_direction_system (s.pol_100 s') I E j) (N' := (theta_block_matrix_model φ s.v s' I j h).operator_family_lipschitz_bound (pair_sum_setoid s.x I E j))
    φ _ (Sum.elim (fun u => (.inl u.1, .inl u.2.1, u.2.2)) fun u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ (BlockMatrixModel.exists_nonzero_operator_coefficient ..) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) p
    · refine Prod.ext_iff.trans (Iff.trans ?_ (BlockMatrixModel.common_index_compatibility ..).symm)
      rcases p with (_ | _) | a
      · exact and_congr (by simp [theta_direction_system, theta_pair_index_map, exists_common_coordinate_indexing]) CMFieldProperties_1.scaled_pair_sum_bot.eq_iff
      · exact and_congr (by simp [theta_direction_system, theta_pair_index_map, exists_common_coordinate_indexing]) CMFieldProperties_1.scaled_pair_sum_bot.eq_iff
      · refine (and_congr_right fun hi => ?_).trans (and_congr_left' (by simp [theta_direction_system, theta_pair_index_map, exists_common_coordinate_indexing]))
        obtain rfl : i = i' := Sum.inl.inj (Sum.inl.inj hi)
        rfl
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine Iff.trans ?_ Sum.inr_injective.eq_iff.symm
      rcases p with (_ | _) | a <;> simp [theta_block_matrix_model, theta_direction_system, theta_pair_index_map, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100]
  · rintro (_ | _) <;> rfl

theorem tendsto_model_error_zero (K K' : ℝ) :
    Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) * (2 / 2 ^ p.2) + K * (det_scaled_evaluations_eq_smul p.2 * (p.2 + 1)) + K' / p.1) model_lifting_principles_1 (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => (2 / 2 ^ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h2 : Tendsto (fun j : ℕ => det_scaled_evaluations_eq_smul j * (j + 1)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 2 / 2 ^ (j + 1) * 4) atTop (𝓝 (0 * 4)) :=
      ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp (tendsto_add_atTop_nat 1)).mul_const 4
    have h4 := h3.sqrt
    rw [zero_mul, Real.sqrt_zero] at h4
    refine h4.congr fun j => ?_
    rw [det_scaled_evaluations_eq_smul, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j + 1), ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  refine Metric.tendsto_nhds.2 fun ε hε => eventually_curry_iff.2 ?_
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_const_div_atTop_nhds_zero_nat K') (ε / 2) (half_pos hε)] with L hL
  have h5 := (h1.const_mul (L : ℝ)).add (h2.const_mul K)
  rw [mul_zero, mul_zero, add_zero] at h5
  refine ((Metric.tendsto_nhds.1 h5 (ε / 2) (half_pos hε)).mono fun j hj => ?_).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  rw [dist_zero_right] at hL hj ⊢
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem eventually_pos_and_ge (j₀ : ℕ) : ∀ᶠ p in model_lifting_principles_1, 0 < p.1 ∧ j₀ ≤ p.2 := by
  refine eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL => ?_)
  exact ((eventually_ge_atTop j₀).mono fun j hj => ⟨hL, hj⟩).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

end Ari_102.FiniteConfigurations.FiniteConfigurations_2
