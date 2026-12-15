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
  (R.principal_part_basis_and_rank eventual_residue_model_closure (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates hp hx β).1

theorem matrix_pairing_power_bound (v : Matrix ρ κ ℤ) {x : κ → configuration_space prime_measure_index} (hx : ∀ i, (x i).EventualResidueModel) (b : κ → ℝ) :
    int_102.Sub.is_unit_of_specialized_block_matrix v (fun i => R.difference_eq_sum_self_pairings (x i) (b i)) ∈ R.T.C ρ ∧
      int_102.Sub.is_unit_of_specialized_block_matrix v (fun i => R.difference_eq_sum_self_pairings (x i) (b i)) ≤ R.T.o.pow ρ := by
  have hr := fun i => principal_part_basis_and_rank Z hℓ R hp (hx i) (b i)
  refine ⟨?_, block_submodule_le_pow v fun i => by simpa only [int_102.Sub.pow_unit_1] using (hr i).2.1⟩
  exact Finset.sup_induction (R.T.bot_mem' ρ) (fun _ h _ h' => (R.T.C ρ).supClosed h h')
    fun i _ => R.T.matrix_mem_1 _ _ (hr i).1

theorem theta_rank_integral_eq [DecidableEq ρ] {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} (hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel) :
    ∫ b, (R.T.exi_111 (R.T.exists_nsmul_mem_lattice_span (R.theta_subobject s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) = Z.J s := by
  have hΔ := Z.model.dominated_functional_of_prime hℓ
  have hB := R.theta_subobject_integral_estimate eventual_residue_model_closure hΔ.exists_bihomogeneous_coordinates hp s hs
  have aev_102 : ∀ ξ, 0 < ξ → (s.eval_weighted_homogeneous_scale ξ).theta_value_entry_nonvanishing configuration_space.EventualResidueModel := fun ξ hξ =>
    ⟨fun i => eventual_residue_model_closure.scale (hs.1 i) hξ, hs.2⟩
  have hm := fun r : ℝ => matrix_pairing_power_bound Z hℓ R hp s.v hs.1 fun i => r - s.β i
  apply le_antisymm
  ·
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone
      (fun n : ℕ => (hB.2 (n + 1) 1 (by positivity) one_pos).1) hB.1
      (.of_forall fun r n m hnm => sub_le_sub_right (monotone_on_annihilator_ratio (hm r).1 (hm r).2
        (Nat.cast_add_one_pos n) (Nat.cast_add_one_pos m) (by simpa)) _)
      (.of_forall fun r => ((Closed_1.principal_part_basis_limit (hm r).1 (hm r).2).2.2.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub_const _)) fun n =>
      le_of_scaled_le_add_const fun ξ hξ => (hB.2 _ ξ (by positivity) hξ).2.1.trans
        ((hΔ.le _ (aev_102 ξ hξ)).trans_eq (Z.model.scale s ξ hξ hs))
  ·
    obtain ⟨C, hC⟩ := block_matrix_entropy_bound s.v
    refine le_of_scaled_le_add_const (C := C / Real.log ℓ) fun ξ hξ => ?_
    have h := log_mul_gap_le_of_normalized_gap_basis Z hℓ (aev_102 ξ hξ) hC
    rw [Z.model.scale s ξ hξ hs, ← le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))] at h
    linarith [(hB.2 1 ξ one_pos hξ).2.2]

variable (v : Matrix ρ κ ℤ) {x : κ → configuration_space prime_measure_index} (hx : ∀ i, (x i).EventualResidueModel) (b : κ → ℝ)

omit hℓ hp in
variable (x) in
def prime_measure_scale_2 (t : ℝ) : ℝ := R.T.exi_111 (R.T.exists_nsmul_mem_lattice_span (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.difference_eq_sum_self_pairings (x i) (t + b i)))

omit hℓ hp in
variable (x) in
def weighted_matrix_height (t : ℝ) : ℝ := Fin_101.eta_100 (M := Z.M) (int_102.Sub.is_unit_of_specialized_block_matrix (cast_int_matrix ℚ v) fun i => (Z.F (x i)).step (t + b i))

include hx
theorem local_measure_antitone : Antitone (prime_measure_scale_2 Z R v x b) := fun t t' h => by
  have m := fun t : ℝ => matrix_pairing_power_bound Z hℓ R hp v hx fun i => t + b i
  exact lattice_rank_mono (m t').1 (m t).1 (m t).2 (matrix_subspace_mono v fun i =>
    R.antitone_self_pairings eventual_residue_model_closure (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates hp (hx i) (by linarith))

omit hℓ hp hx in
theorem weighted_matrix_height_antitone : Antitone (weighted_matrix_height Z v x b) := fun t t' h =>
  Fin_101.ratio_multiplier_mono (matrix_subspace_mono _ fun i => (Z.F (x i)).anti (by linarith))

theorem auxiliary_shift_sub_le {ε : ℝ} (hε : 0 < ε) : prime_measure_scale_2 Z R v x b (-ε) - prime_measure_scale_2 Z R v x b 0 ≤
    ∑ i, (matrix_scale_bound (x i).norm (b i - ε) - matrix_scale_bound (x i).norm (b i)) := by
  have hr := fun i t => R.principal_part_basis_and_rank eventual_residue_model_closure (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates hp (hx i) t
  refine (minor_difference_le_sum v (fun i => (hr i _).1) (fun i => (hr i _).1) fun i =>
    R.antitone_self_pairings eventual_residue_model_closure (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates hp (hx i) (by linarith)).trans_eq
      (Finset.sum_congr rfl fun i _ => ?_)
  rw [(hr i _).2, (hr i _).2, neg_add_eq_sub, zero_add]

omit hℓ hp in
theorem weighted_shift_sub_le {ε : ℝ} (hε : 0 < ε) : weighted_matrix_height Z v x b (-ε) - weighted_matrix_height Z v x b 0 ≤
    ∑ i, (matrix_scale_bound (x i).norm (b i - ε) - matrix_scale_bound (x i).norm (b i)) := by
  refine (multiplier_of_pointwise_le (M := Z.M) (cast_int_matrix ℚ v) fun i => (Z.F (x i)).anti (by linarith)).trans_eq
    (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Z.rep.eventually_bounded_matrix_ratio eventual_residue_model_closure Z.model (hx i), neg_add_eq_sub, zero_add]

section Cut
variable [DecidableEq ρ]

omit hℓ hp hx in
variable (x) in
def mat_100 (δ : ℝ) : DerivationEmbeddingInvariance prime_measure_index ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => configuration_space.exists_bounded_local_ideal_expansion, Sum.elim (fun i => -b i) fun _ => δ⟩

omit hℓ hp [Fintype ρ] [Fintype κ] in
theorem normalized_gap_basis_of_local_estimate (δ : ℝ) : (mat_100 v x b δ).theta_value_entry_nonvanishing configuration_space.EventualResidueModel :=
  ⟨fun | .inl i => hx i | .inr _ => eventual_residue_model_closure.zero,
    fun j => ⟨.inr j, fun j' => by simp [mat_100, Matrix.one_apply]⟩⟩

theorem mean_square_threshold_count (δ t : ℝ) : R.T.exi_111 (R.T.exists_nsmul_mem_lattice_span (R.theta_subobject (mat_100 v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ : ℝ) else prime_measure_scale_2 Z R v x b t := by
  simp only [ClosedConfigurationModel.theta_subobject, mat_100]
  rw [block_from_cols_one (V := R.difference_eq_sum_self_pairings configuration_space.exists_bounded_local_ideal_expansion (t - δ)) v fun _ => rfl,
    R.difference_eq_threshold eventual_residue_model_closure (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates hp]
  by_cases h : t ≤ δ
  · simp [h, sup_eq_right.2 (matrix_pairing_power_bound Z hℓ R hp v hx _).2, rank_lattice_power_eq_card]
  · simp [h, show ¬t - δ ≤ 0 by linarith]
    rfl

omit hℓ hp hx in
theorem weighted_height_interval_count (δ t : ℝ) : weighted_matrix_bound_1 (mat_100 v x b δ).v (fun i => Z.F ((mat_100 v x b δ).x i)) (mat_100 v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ : ℝ) else weighted_matrix_height Z v x b t) - if t < 0 then (Fintype.card ρ : ℝ) else 0 := by
  simp only [weighted_matrix_bound_1, integral_matrix_block_compatibility, mat_100, cast_int_matrix, Matrix.fromCols_map,
    Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [block_from_cols_one (V := (Z.F configuration_space.exists_bounded_local_ideal_expansion).step (t - δ)) _ fun _ => rfl, Z.rep.zero,
    Mri_100.zero_step]
  by_cases h : t ≤ δ
  · simp [h, Fin_101.rank_top_eq_card, Z.rep.mass]
  · simp [h, show ¬t - δ ≤ 0 by linarith]
    rfl

theorem interval_integral_eq_weighted_height {s t : ℝ} (h : s ≤ t) :
    ∫ r in s..t, prime_measure_scale_2 Z R v x b r = ∫ r in s..t, weighted_matrix_height Z v x b r := by
  have wed_100 := normalized_gap_basis_of_local_estimate v hx b
  refine truncated_integral_comparison (m := Fintype.card ρ)
    (e := fun r => if r < 0 then (Fintype.card ρ : ℝ) else 0)
    (local_measure_antitone Z hℓ R hp v hx b) (weighted_matrix_height_antitone Z v b)
    (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h <;>
    simp only [← mean_square_threshold_count Z hℓ R hp v hx b, ← weighted_height_interval_count Z v b]
  · exact (R.theta_subobject_integral_estimate eventual_residue_model_closure (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates hp _ (wed_100 δ)).1
  · exact integrable_weighted_coordinates Z.rep.mass (wed_100 δ).2 _ _
  · rw [theta_rank_integral_eq Z hℓ R hp (wed_100 δ), ← Z.rep.deg _ (wed_100 δ), configuration_measure]
    simp only [Finite.of_fintype, ↓reduceDIte, weighted_matrix_bound_1]
    convert rfl
end Cut

theorem height_at_zero : prime_measure_scale_2 Z R v x b 0 = weighted_matrix_height Z v x b 0 := by
  classical
  have hu : Tendsto (fun ε => ∑ i, (matrix_scale_bound (x i).norm (b i - ε) - matrix_scale_bound (x i).norm (b i)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_matrix_scale_bound_left (x i).norm (b i)).sub_const (matrix_scale_bound (x i).norm (b i))
  have hf := local_measure_antitone Z hℓ R hp v hx b
  have hg := weighted_matrix_height_antitone Z v (x := x) b
  exact le_antisymm (le_at_zero_of_integral_eq hf hg (interval_integral_eq_weighted_height Z hℓ R hp v hx b) hu
      fun _ => weighted_shift_sub_le Z v hx b)
    (le_at_zero_of_integral_eq hg hf (fun h => (interval_integral_eq_weighted_height Z hℓ R hp v hx b h).symm) hu
      fun _ => auxiliary_shift_sub_le Z hℓ R hp v hx b)

end Ari_102.MeasuredSubspaces
