module

public import P.MemOfCoordinateExtension_M11166
public import P.MatrixSubspaceMono_M53546

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace Ari_102.MeasuredSubspaces

variable (Z : Full_1) {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ClosedConfigurationModel configuration_space.EventualResidueModel (Z.Δ ℓ)) (hp : configuration_measure_condition_2 configuration_space.EventualResidueModel (Z.Δ ℓ))
  {ρ κ : Type} [Fintype ρ] [Fintype κ]
include hℓ hp

theorem principal_part_basis_and_rank {x : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (β : ℝ) : R.T.PrincipalPartBasis (R.difference_eq_sum_self_pairings x β) :=
  (R.principal_part_basis_and_rank eventual_residue_model_closure (Z.model.prime_family_compatible_of_local.exists_bihomogeneous_coordinates ℓ hℓ) hp hx β).1

theorem matrix_pairing_power_bound (v : Matrix ρ κ ℤ) {x : κ → configuration_space prime_measure_index} (hx : ∀ i, (x i).EventualResidueModel) (b : κ → ℝ) :
    int_102.Sub.is_unit_of_specialized_block_matrix v (fun i => R.difference_eq_sum_self_pairings (x i) (b i)) ∈ R.T.C ρ ∧
      int_102.Sub.is_unit_of_specialized_block_matrix v (fun i => R.difference_eq_sum_self_pairings (x i) (b i)) ≤ R.T.o.pow ρ :=
  ⟨Closed_1.block_subobject_mem v fun i => (principal_part_basis_and_rank Z hℓ R hp (hx i) _).1,
    block_submodule_le_pow v fun i => (principal_part_basis_and_rank Z hℓ R hp (hx i) _).2.1.trans (int_102.Sub.pow_unit_1 _).le⟩

theorem theta_rank_integral_eq [DecidableEq ρ] {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} (hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel) :
    ∫ b, (R.T.exi_111 (R.T.exists_nsmul_mem_lattice_span (R.theta_subobject s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) = Z.J s := by
  obtain ⟨int, absolute_value_extension_estimate⟩ := R.theta_subobject_integral_estimate eventual_residue_model_closure (Z.model.prime_family_compatible_of_local.exists_bihomogeneous_coordinates ℓ hℓ) hp s hs
  have valid : ∀ {ξ : ℝ}, 0 < ξ → (s.eval_weighted_homogeneous_scale ξ).theta_value_entry_nonvanishing configuration_space.EventualResidueModel :=
    fun hξ => ⟨fun i => eventual_residue_model_closure.scale (hs.1 i) hξ, hs.2⟩
  refine le_antisymm ?_ ?_
  ·
    have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => n.cast_add_one_pos
    have mem := fun b => matrix_pairing_power_bound Z hℓ R hp s.v hs.1 fun i => b - s.β i
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone (fun n : ℕ => (absolute_value_extension_estimate _ 1 (pos n) one_pos).1) int
      (.of_forall fun b n n' h => ?_) (.of_forall fun b => ?_)) fun n => le_of_scaled_le_add_const fun ξ hξ =>
        (absolute_value_extension_estimate _ ξ (pos n) hξ).2.1.trans ((Z.model.prime_family_compatible_of_local.le ℓ hℓ _ (valid hξ)).trans (Z.model.scale s ξ hξ hs).le)
    · exact sub_le_sub_right (monotone_on_annihilator_ratio (mem b).1 (mem b).2 (pos n) (pos n') (by simpa using h)) _
    · exact ((Closed_1.principal_part_basis_limit (mem b).1 (mem b).2).2.2.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).sub_const _
  ·
    obtain ⟨C, hC⟩ := block_matrix_entropy_bound s.v
    refine le_of_scaled_le_add_const (C := C / Real.log ℓ) fun ξ hξ => le_trans ?_ (absolute_value_extension_estimate 1 ξ one_pos hξ).2.2
    rw [← Z.model.scale s ξ hξ hs, sub_le_comm, le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))]
    exact log_mul_gap_le_of_normalized_gap_basis Z hℓ (valid hξ) hC

variable (v : Matrix ρ κ ℤ) {x : κ → configuration_space prime_measure_index} (hx : ∀ i, (x i).EventualResidueModel) (b : κ → ℝ)

omit hℓ hp in
variable (x) in
def prime_measure_scale_2 (t : ℝ) : ℝ := R.T.exi_111 (R.T.exists_nsmul_mem_lattice_span (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.difference_eq_sum_self_pairings (x i) (t + b i)))

omit hℓ hp in
variable (x) in
def weighted_matrix_height (t : ℝ) : ℝ := Fin_101.eta_100 (M := Z.M) (int_102.Sub.is_unit_of_specialized_block_matrix (cast_int_matrix ℚ v) fun i => (Z.F (x i)).step (t + b i))

include hx
theorem local_measure_antitone : Antitone (prime_measure_scale_2 Z R v x b) := fun _ _ h =>
  lattice_rank_mono (matrix_pairing_power_bound Z hℓ R hp v hx _).1 (matrix_pairing_power_bound Z hℓ R hp v hx _).1 (matrix_pairing_power_bound Z hℓ R hp v hx _).2
    (matrix_subspace_mono v fun i => R.antitone_self_pairings eventual_residue_model_closure (Z.model.prime_family_compatible_of_local.exists_bihomogeneous_coordinates ℓ hℓ) hp (hx i) (add_le_add h le_rfl))

omit hℓ hp hx in
theorem weighted_matrix_height_antitone : Antitone (weighted_matrix_height Z v x b) := fun _ _ h =>
  Fin_101.ratio_multiplier_mono (matrix_subspace_mono _ fun i => (Z.F (x i)).anti (add_le_add h le_rfl))

theorem auxiliary_shift_sub_le {ε : ℝ} (hε : 0 < ε) : prime_measure_scale_2 Z R v x b (-ε) - prime_measure_scale_2 Z R v x b 0 ≤
    ∑ i, (matrix_scale_bound (x i).norm (b i - ε) - matrix_scale_bound (x i).norm (b i)) := by
  have hf := Z.model.prime_family_compatible_of_local.exists_bihomogeneous_coordinates ℓ hℓ
  refine (minor_difference_le_sum v (fun i => principal_part_basis_and_rank Z hℓ R hp (hx i) _) (fun i => principal_part_basis_and_rank Z hℓ R hp (hx i) _)
    fun i => R.antitone_self_pairings eventual_residue_model_closure hf hp (hx i) (by linarith)).trans_eq ?_
  simp only [(R.principal_part_basis_and_rank eventual_residue_model_closure hf hp (hx _) _).2, zero_add, neg_add_eq_sub]

omit hℓ hp in
theorem weighted_shift_sub_le {ε : ℝ} (hε : 0 < ε) : weighted_matrix_height Z v x b (-ε) - weighted_matrix_height Z v x b 0 ≤
    ∑ i, (matrix_scale_bound (x i).norm (b i - ε) - matrix_scale_bound (x i).norm (b i)) := by
  refine (multiplier_of_pointwise_le _ fun i => (Z.F (x i)).anti (by linarith)).trans_eq ?_
  simp only [Z.rep.eventually_bounded_matrix_ratio eventual_residue_model_closure Z.model (hx _), zero_add, neg_add_eq_sub]

section Cut
variable [DecidableEq ρ]

omit hℓ hp hx in
variable (x) in
def mat_100 (δ : ℝ) : DerivationEmbeddingInvariance prime_measure_index ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => configuration_space.exists_bounded_local_ideal_expansion, Sum.elim (fun i => -b i) fun _ => δ⟩

omit hℓ hp [Fintype ρ] [Fintype κ] in
theorem normalized_gap_basis_of_local_estimate (δ : ℝ) : (mat_100 v x b δ).theta_value_entry_nonvanishing configuration_space.EventualResidueModel :=
  ⟨by rintro (i | j); exacts [hx i, eventual_residue_model_closure.zero], fun j => ⟨.inr j, fun _ => Matrix.one_apply⟩⟩

theorem mean_square_threshold_count (δ t : ℝ) : R.T.exi_111 (R.T.exists_nsmul_mem_lattice_span (R.theta_subobject (mat_100 v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ : ℝ) else prime_measure_scale_2 Z R v x b t := by
  rw [ClosedConfigurationModel.theta_subobject, mat_100, block_from_cols_one v fun _ => R.difference_eq_threshold eventual_residue_model_closure (Z.model.prime_family_compatible_of_local.exists_bihomogeneous_coordinates ℓ hℓ) hp (t - δ)]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  split_ifs
  · rw [sup_eq_right.2 (matrix_pairing_power_bound Z hℓ R hp v hx _).2, rank_lattice_power_eq_card]
  · rw [int_102.Sub.bot_pow_1, sup_bot_eq, prime_measure_scale_2]

omit hℓ hp hx in
theorem weighted_height_interval_count (δ t : ℝ) : weighted_matrix_bound_1 (mat_100 v x b δ).v (fun i => Z.F ((mat_100 v x b δ).x i)) (mat_100 v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ : ℝ) else weighted_matrix_height Z v x b t) - if t < 0 then (Fintype.card ρ : ℝ) else 0 := by
  have e : cast_int_matrix ℚ (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) = Matrix.fromCols (cast_int_matrix ℚ v) 1 := by
    rw [cast_int_matrix, Matrix.fromCols_map, Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [weighted_matrix_bound_1, integral_matrix_block_compatibility, mat_100, e, block_from_cols_one (V := (Z.F configuration_space.exists_bounded_local_ideal_expansion).step (t - δ)) _ fun _ => rfl,
    Z.rep.zero, Mri_100.zero_step]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  congr 1
  split_ifs
  · rw [int_102.Sub.mul_pow_factorization, sup_top_eq, Fin_101.rank_top_eq_card, Z.rep.mass, mul_one]
  · rw [int_102.Sub.bot_pow_1, sup_bot_eq, weighted_matrix_height]

theorem interval_integral_eq_weighted_height {s t : ℝ} (h : s ≤ t) :
    ∫ r in s..t, prime_measure_scale_2 Z R v x b r = ∫ r in s..t, weighted_matrix_height Z v x b r := by
  refine truncated_integral_comparison (e := fun t => if t < 0 then (Fintype.card ρ : ℝ) else 0) (m := Fintype.card ρ)
    (local_measure_antitone Z hℓ R hp v hx b) (weighted_matrix_height_antitone Z v b) (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h
  · simpa only [mean_square_threshold_count Z hℓ R hp v hx] using
      (R.theta_subobject_integral_estimate eventual_residue_model_closure (Z.model.prime_family_compatible_of_local.exists_bihomogeneous_coordinates ℓ hℓ) hp _ (normalized_gap_basis_of_local_estimate v hx b δ)).1
  · simp only [← weighted_height_interval_count]
    exact integrable_weighted_coordinates Z.rep.mass (normalized_gap_basis_of_local_estimate v hx b δ).2 _ _
  · simp only [← weighted_height_interval_count, ← mean_square_threshold_count Z hℓ R hp v hx]
    rw [theta_rank_integral_eq Z hℓ R hp (normalized_gap_basis_of_local_estimate v hx b δ), ← Z.rep.deg _ (normalized_gap_basis_of_local_estimate v hx b δ), theta_functional_eq, differentiable_at_jacobian_det]
end Cut

theorem height_at_zero : prime_measure_scale_2 Z R v x b 0 = weighted_matrix_height Z v x b 0 := by
  classical
  have tail := tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_matrix_scale_bound_left (x i).norm (b i)).sub_const (matrix_scale_bound (x i).norm (b i))
  simp only [sub_self, Finset.sum_const_zero] at tail
  exact le_antisymm
    (le_at_zero_of_integral_eq (local_measure_antitone Z hℓ R hp v hx b) (weighted_matrix_height_antitone Z v b)
      (interval_integral_eq_weighted_height Z hℓ R hp v hx b) tail fun _ => weighted_shift_sub_le Z v hx b)
    (le_at_zero_of_integral_eq (weighted_matrix_height_antitone Z v b) (local_measure_antitone Z hℓ R hp v hx b)
      (fun h => (interval_integral_eq_weighted_height Z hℓ R hp v hx b h).symm) tail fun _ => auxiliary_shift_sub_le Z hℓ R hp v hx b)

end Ari_102.MeasuredSubspaces
