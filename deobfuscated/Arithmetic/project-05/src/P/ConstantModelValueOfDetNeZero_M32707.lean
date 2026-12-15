module

public import P.MemGluedImageIff_M64867

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 int_102 int_102.Sub
namespace weighted_atlas_transform.PolynomialMatrixIntegration
variable {K : Type} [Field K] {M : Fin_101.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

theorem matrix_action_value_le {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (h : 𝔟 ≤ h_loc_9128) (g : Matrix (Fin 2) (Fin 2) K) (c : CoreHypotheses M) :
    𝔟.matrix_action_value g c ≤ h_loc_9128.matrix_action_value g c :=
  iSup_mono fun _ => inf_le_inf_right _
    (sup_le_sup_right (map_monomial_1 _ (inf_le_inf_right _ (SaturatedSiegelFamilyData.glued_residue_data_le h g _))) _)

theorem constant_model_value_of_det_ne_zero (hg : g.det ≠ 0) (c : CoreHypotheses M) (S : M.Sub Unit) : (SaturatedSiegelFamilyData.const S).matrix_action_value g c = c.submodule_value_eq_limit Unit S := by
  refine Fin_101.eq_of_le_of_rank_ge ?_ (by rw [multiplier_eq_minor_criterion hg, SaturatedSiegelFamilyData.const_rank_eq, c.limit_submodule_measure_eq])
  rw [transition_inf_identity, submodule_value_eq_sup_layers]
  refine iSup_le fun j => le_iSup_of_le (c.R - j) (inf_le_inf_right _ (le_of_test_set_subset fun w hw => ?_))
  obtain ⟨x, hx, hx', h⟩ := exists_simultaneous_residue_approximation.1 hw
  rw [SaturatedSiegelFamilyData.glue_const S hg, mem_coordinate_product_iff] at hx
  exact sub_mem_bounded_aeval.2 ⟨x j, mem_inf_iff_2.2 ⟨hx j, by simpa using hx' j⟩, h⟩

section Cells
variable {c c' : CoreHypotheses M} {m : ℤ} (hz : c'.z = c.z.represents_ultralimit_scalar_action m) (hz' : c'.z' = c.z'.represents_ultralimit_scalar_action (-m))
include hz hz'

omit hz' in
private theorem optional_place_transition_shift_1 (k : ℤ) : optional_place_transition c'.z k = optional_place_transition c.z (k - m) := by
  rw [hz, optional_place_transition, Mri_100.shift_step, step_of_eq_int _ (Int.cast_sub k m).symm]

omit hz in
private theorem optional_place_transition_shift (k : ℤ) : optional_place_transition c'.z' k = optional_place_transition c.z' (k + m) := by
  rw [hz', optional_place_transition, Mri_100.shift_step, step_of_eq_int _ (m := k + m) (by simp)]

theorem zero_locus_estimate_independent (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) : exists_nearby_value_with_bounded_finset 𝔟 g c' = exists_nearby_value_with_bounded_finset 𝔟 g c := by
  have e : ∀ n N, exists_group_factorization (optional_place_transition c'.z) n (N + m) = exists_group_factorization (optional_place_transition c.z) n N := fun n N =>
    congrArg deriv_eq_sum_of_weighted_sum (funext fun i => by rw [optional_place_transition_shift_1 hz]; congr 1; ring)
  have e' : ∀ n N, exists_rational_shift_diagonal c' n (N + m) = exists_rational_shift_diagonal c n N := fun n N =>
    congrArg deriv_eq_sum_of_weighted_sum (funext fun i => by simp only [optional_place_transition_shift_1 hz, optional_place_transition_shift hz']; congr 2 <;> ring)
  obtain ⟨N, n, h⟩ : ∃ (N : ℤ) (n : ℕ), (c.R ≤ N ∧ N + c.R < n) ∧ c'.R ≤ N + m ∧ N + m + c'.R < n :=
    ⟨c.R + c'.R + m.natAbs, 2 * (c.R + c'.R + m.natAbs) + 1, by omega⟩
  rw [← lead_eq_zero_locus_estimate 𝔟 hg h.1.1 h.1.2, ← lead_eq_zero_locus_estimate 𝔟 hg h.2.1 h.2.2, lead, lead, valuation_bound_of_derivation_stability, valuation_bound_of_derivation_stability, add_right_comm, e, e, e']

theorem swap_submodule_value_independent (S : M.Sub Unit) : (swap c').submodule_value_eq_limit Unit S = (swap c).submodule_value_eq_limit Unit S := by
  rw [submodule_value_eq_sup_layers, submodule_value_eq_sup_layers, ← (Equiv.addRight m).iSup_comp
    (g := fun k => ((S ⊓ optional_place_transition (swap c).z k) ⊔ optional_place_transition (swap c).z (k + 1)) ⊓ optional_place_transition (swap c).z' (-k))]
  refine iSup_congr fun k => ?_
  simp only [swap, optional_place_transition_shift_1 hz, optional_place_transition_shift hz', Equiv.coe_addRight, add_right_comm k 1 m, neg_add, sub_eq_add_neg]

theorem matrix_action_value_eq_1 (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) : 𝔟.matrix_action_value g c' = 𝔟.matrix_action_value g c := by
  rw [swap_submodule_value, swap_submodule_value, zero_locus_estimate_independent hz hz' hg, swap_submodule_value_independent hz hz']
end Cells

theorem matrix_action_value_congr_1 (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) {c c' : CoreHypotheses M} (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    𝔟.matrix_action_value g c' = 𝔟.matrix_action_value g c :=
  matrix_action_value_eq_1 (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟

theorem matrix_action_eq_coordinate_value (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) {c : CoreHypotheses M} (hz : c.z = 0) : 𝔟.matrix_action_value g c = 𝔟.exi_113 (matrix_coordinate_pair g) := by
  have hp : matrix_coordinate_pair g ≠ 0 := fun h => hg (by
    have h₀ : g 0 0 = 0 := congrArg Prod.snd h
    have h₁ : g 0 1 = 0 := neg_eq_zero.1 (congrArg Prod.fst h)
    simp [Matrix.det_fin_two, h₀, h₁])
  refine Fin_101.eq_of_le_of_rank_ge ?_ (by rw [multiplier_eq_minor_criterion hg, 𝔟.fiber_rank_eq hp])
  let c₀ : CoreHypotheses M := ⟨c.z, c.z', 0, c.adj_100, hz ▸ is_bounded_integral_filtration.exists_bounded_local_ideal_expansion⟩
  rw [← matrix_action_value_congr_1 hg 𝔟 (c := c) (c' := c₀) rfl rfl, transition_inf_identity, ← 𝔟.matrix_coordinate_fiber_eq hg]
  refine iSup_le fun j => inf_le_left.trans (le_of_test_set_subset fun w hw => ?_)
  obtain ⟨x, hx, -, h⟩ := exists_simultaneous_residue_approximation.1 hw
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [transition_eq_bot_of_lt_index c₀.int (by simp), mem_bot_iff_eq_zero_1, sub_eq_zero] at h
  exact mem_image_iff_exists_action.2 ⟨x, hx, (arithmetic_action_pi_apply (0 : Fin 1) x).trans h.symm⟩

section derivation_finset_family_compatibility
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

private theorem arithmetic_action_sub_diag_mem (h : ∀ k < i, y k ∈ U) : arithmeticAction_1 M.W T y i - T i i • y i ∈ U := by
  rw [binary_map_apply_eq_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine U.sum_mem fun k hk => (lt_or_gt_of_ne (Finset.ne_of_mem_erase hk)).elim (fun hi => U.smul_mem _ (h k hi)) ?_
  exact fun hi => by rw [hT i k hi, zero_smul]; exact U.zero_mem

private theorem arithmetic_action_mem_of_prefix (h : ∀ k ≤ i, y k ∈ U) : arithmeticAction_1 M.W T y i ∈ U := by
  rw [← sub_add_cancel (arithmeticAction_1 M.W T y i) (T i i • y i)]
  exact U.add_mem (arithmetic_action_sub_diag_mem hT fun k hk => h k hk.le) (U.smul_mem _ (h i le_rfl))
end derivation_finset_family_compatibility

private theorem coeff_matrix_row_pow_mul {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (e : ℕ) (i k : Fin e) :
    symmetric_power_matrix τ e i k = if (k : ℕ) ≤ i then τ 0 0 ^ (k : ℕ) * (matrix_row_polynomial τ 1 ^ (e - 1 - k)).coeff (i - k) else 0 := by
  rw [symmetric_power_matrix, matrix_row_polynomial, h, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp

private theorem exists_uniform_pair_approximation_bound {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (hτ : τ.det ≠ 0) (hg : g.det ≠ 0)
    (𝔟 : SaturatedSiegelFamilyData M) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) : 𝔟.one_le_valuation_of_integral_ratios (τ * g) z R j ≤ 𝔟.one_le_valuation_of_integral_ratios g z R j := by
  have mono := 𝔟.glued_residue_data_eq_mapped_truncation (g := τ * g) (by simp [hτ, hg]) (2 * R + 1)
  refine sup_le (map_le_iff_le_comap_2.2 ?_) le_sup_right
  rw [inf_comm, SaturatedSiegelFamilyData.exists_glued_residue_data, CompleteValuedLattice.inf_sup_of_directed mono.directed_le]
  refine iSup_le fun e₀ x' hx' => ?_
  obtain ⟨e, he, he₀⟩ : ∃ e, 2 * R + 1 ≤ e ∧ e₀ ≤ e := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨y, hy, rfl⟩ := mono he₀ hx'.2
  have hT : ∀ i k, i < k → symmetric_power_matrix τ e i k = 0 := fun i k hi => by
    rw [coeff_matrix_row_pow_mul h, ite_eq_right (by omega)]
  have h_loc_15441 : symmetric_power_matrix τ e (j.castLE he) (j.castLE he) ≠ 0 := by
    rw [Matrix.det_fin_two, h, zero_mul, sub_zero, mul_ne_zero_iff] at hτ
    simp [coeff_matrix_row_pow_mul h, matrix_row_polynomial, coeff_zero_eq_eval_zero, hτ]
  have hy' : ∀ k : Fin e, ∀ i : Fin (2 * R + 1), (k : ℕ) = i →
      y k ∈ (optional_place_transition z (R - i + if i < j then 1 else 0)).bounded_aeval_of_common_denominator := fun k i hk => by
    have := (mem_coordinate_product_iff _ _).1 hx'.1 i
    rw [trunc_apply_1 he, step_of_eq_int z (m := R - i + if i < j then 1 else 0)
      (by simp [apply_ite (Int.cast (R := ℝ))])] at this
    exact (Fin.ext hk : k = i.castLE he) ▸ this
  have exists_glued_residue_data : arithmeticAction_1 M.W (trunc K (2 * R + 1) e) (arithmeticAction_1 M.W (symmetric_power_matrix τ e) y) ∈ (𝔟.exists_glued_residue_data g (2 * R + 1)).1 :=
    le_iSup (fun e => ((𝔟.b e).exi_108 (symmetric_power_matrix g e)).map (trunc K (2 * R + 1) e)) e
      ⟨_, by rwa [SetLike.mem_coe, mem_matrix_preimage_iff, matrix_action_comp_1, ← symmetric_power_matrix_mul], rfl⟩
  rw [mem_matrix_preimage_iff, mem_iff_eval_unit_mem, arithmetic_action_pi_apply, trunc_apply_1 he]
  rw [trunc_apply_1 he] at exists_glued_residue_data
  refine exists_simultaneous_residue_approximation.2 ⟨_, Submodule.smul_mem _ (symmetric_power_matrix τ e (j.castLE he) (j.castLE he))⁻¹ exists_glued_residue_data, fun i => ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (arithmetic_action_mem_of_prefix hT fun k hk => ?_)
    have hk' : (k : ℕ) ≤ i := hk
    refine complexity_bound_mono (optional_place_transition_antitone z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs <;> omega
  · beta_reduce
    rw [sub_mem_comm_iff, ← inv_smul_smul₀ h_loc_15441 (y (j.castLE he)), Pi.smul_apply, ← smul_sub]
    refine Submodule.smul_mem _ _ (arithmetic_action_sub_diag_mem hT fun k hk => ?_)
    have hk' : (k : ℕ) < j := hk
    refine complexity_bound_mono (optional_place_transition_antitone z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs
    omega

theorem matrix_action_value_congr (hg : g.det ≠ 0) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (𝔟 : SaturatedSiegelFamilyData M) (c : CoreHypotheses M) : 𝔟.matrix_action_value g' c = 𝔟.matrix_action_value g c := by
  refine Fin_101.eq_of_le_of_rank_ge ?_ (by rw [multiplier_eq_minor_criterion hg, multiplier_eq_minor_criterion hg'])
  have e : g' * g⁻¹ * g = g' := Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit
  have exi_200 : (g' * g⁻¹) 0 1 = 0 := by
    have one : (g * g⁻¹) 0 1 = 0 := by rw [Matrix.mul_nonsing_inv g hg.isUnit]; simp
    rw [Matrix.mul_apply] at one ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, one, mul_zero]
  rw [← e]
  refine iSup_mono fun j => inf_le_inf_right _ (exists_uniform_pair_approximation_bound exi_200 (fun h₀ => hg' ?_) hg 𝔟 c.z j)
  rw [← e, Matrix.det_mul, h₀, zero_mul]

end weighted_atlas_transform.PolynomialMatrixIntegration
end Ari_102
