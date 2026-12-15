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
    𝔟.matrix_action_value g c ≤ h_loc_9128.matrix_action_value g c := by
  unfold SaturatedSiegelFamilyData.matrix_action_value SaturatedSiegelFamilyData.one_le_valuation_of_integral_ratios
  exact iSup_mono fun j => inf_le_inf_right _ <| sup_le_sup_right
    (int_102.Sub.map_monomial_1 _ (inf_le_inf_right _ (SaturatedSiegelFamilyData.glued_residue_data_le h g _))) _

private theorem map_weighted_sum_eq_component {n : ℕ} (A : Fin n → M.Sub Unit) (j : Fin n) :
    (deriv_eq_sum_of_weighted_sum A).map (exists_geometric_bound_of_generators K n j) = A j := by
  refine le_antisymm (le_of_test_set_subset fun w hw => ?_) (le_of_test_set_subset fun w hw => ?_)
  · obtain ⟨x, hx, rfl⟩ := mem_image_iff_exists_action.1 hw
    rw [arithmetic_action_pi_apply]; exact (mem_coordinate_product_iff A x).1 hx j
  · refine mem_image_iff_exists_action.2
      ⟨Pi.single j w, (mem_coordinate_product_iff A _).2 fun i => ?_, by rw [arithmetic_action_pi_apply, Pi.single_eq_same]⟩
    rcases eq_or_ne i j with rfl | hi
    · rw [Pi.single_eq_same]; exact hw
    · rw [Pi.single_eq_of_ne hi]; exact (A i).1.zero_mem

theorem constant_model_value_of_det_ne_zero (hg : g.det ≠ 0) (c : CoreHypotheses M) (S : M.Sub Unit) : (SaturatedSiegelFamilyData.const S).matrix_action_value g c =
    c.submodule_value_eq_limit Unit S := by
  set f : ℤ → M.Sub Unit := fun m => ((S ⊓ optional_place_transition c.z m) ⊔ optional_place_transition c.z (m + 1)) ⊓ optional_place_transition c.z' (-m) with hf
  have hcell (j : Fin (2 * c.R + 1)) : (SaturatedSiegelFamilyData.const S).one_le_valuation_of_integral_ratios g c.z c.R j ⊓ optional_place_transition c.z' (-(c.R - j)) =
      f (c.R - j) := by
    unfold SaturatedSiegelFamilyData.one_le_valuation_of_integral_ratios
    rw [SaturatedSiegelFamilyData.glue_const S hg, weighted_sum_inf, map_weighted_sum_eq_component]
    simp [hf, optional_place_transition]
  rw [transition_inf_identity, submodule_value_eq_sup_layers, iSup_congr hcell]
  refine le_antisymm (iSup_le fun j => le_iSup f _) (iSup_le fun m => ?_)
  by_cases hm : -(c.R : ℤ) ≤ m ∧ m ≤ c.R
  · refine le_iSup_of_le ⟨(c.R - m).toNat, by omega⟩ (le_of_eq (congrArg f ?_))
    simp; omega
  · rcases not_and_or.1 hm with hm | hm
    · simp only [hf]; rw [transition_eq_bot_of_lt_index c.is_integral_of_jet_coordinates (by omega)]; simp
    · simp only [hf]; rw [transition_eq_bot_of_lt_index c.int (by omega), transition_eq_bot_of_lt_index c.int (by omega)]; simp

section Cells
variable {c c' : CoreHypotheses M} {m : ℤ} (hz : c'.z = c.z.represents_ultralimit_scalar_action m) (hz' : c'.z' = c.z'.represents_ultralimit_scalar_action (-m))
include hz hz'

omit hz' in
private theorem optional_place_transition_shift_1 (k : ℤ) : optional_place_transition c'.z k = optional_place_transition c.z (k - m) := by
  simp only [optional_place_transition, hz, Mri_100.shift_step, Int.cast_sub]

omit hz in
private theorem optional_place_transition_shift (k : ℤ) : optional_place_transition c'.z' k = optional_place_transition c.z' (k + m) := by
  simp only [optional_place_transition, hz', Mri_100.shift_step, Int.cast_add, sub_neg_eq_add]

omit hz hz' in
private theorem factorization_eq_of_tail_eq {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ}
    (h : ∀ i : ℕ, s (N - i) = s' (N' - i)) :
    exists_group_factorization s n N = exists_group_factorization s' n N' := by
  unfold exists_group_factorization; congr 1; funext i; exact h i

theorem zero_locus_estimate_independent (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) : exists_nearby_value_with_bounded_finset 𝔟 g c' = exists_nearby_value_with_bounded_finset 𝔟 g c := by
  have key (n : ℕ) (N : ℤ) (h₀ : (c'.R : ℤ) ≤ N) (h₁ : N + c'.R < n) (h₂ : (c.R : ℤ) ≤ N - m)
      (h₃ : N - m + c.R < n) : exists_nearby_value_with_bounded_finset 𝔟 g c' = exists_nearby_value_with_bounded_finset 𝔟 g c := by
    rw [← lead_eq_zero_locus_estimate 𝔟 hg h₀ h₁, ← lead_eq_zero_locus_estimate 𝔟 hg h₂ h₃]
    have e (k : ℤ) : exists_group_factorization (optional_place_transition c'.z) n k = exists_group_factorization (optional_place_transition c.z) n (k - m) :=
      factorization_eq_of_tail_eq fun i => by rw [optional_place_transition_shift_1 hz]; congr 1; ring
    have e₃ : exists_rational_shift_diagonal c' n N = exists_rational_shift_diagonal c n (N - m) :=
      factorization_eq_of_tail_eq fun i => by simp only [optional_place_transition_shift_1 hz, optional_place_transition_shift hz']; ring_nf
    unfold lead valuation_bound_of_derivation_stability; rw [e, e, e₃, add_sub_right_comm]
  exact key (2 * (c'.R + c.R + m.natAbs) + 1) (c'.R + c.R + m.natAbs)
      (by omega) (by omega) (by omega) (by omega)

theorem swap_submodule_value_independent (S : M.Sub Unit) : (swap c').submodule_value_eq_limit Unit S = (swap c).submodule_value_eq_limit Unit S := by
  rw [submodule_value_eq_sup_layers, submodule_value_eq_sup_layers]
  refine ((Equiv.addRight m).iSup_congr fun k => ?_)
  simp only [swap, Equiv.coe_addRight, optional_place_transition_shift_1 hz, optional_place_transition_shift hz']
  ring_nf

theorem matrix_action_value_eq_1 (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) : 𝔟.matrix_action_value g c' = 𝔟.matrix_action_value g c := by
  rw [swap_submodule_value, swap_submodule_value, zero_locus_estimate_independent hz hz' hg, swap_submodule_value_independent hz hz']
end Cells

theorem matrix_action_value_congr_1 (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) {c c' : CoreHypotheses M} (hz : c'.z = c.z)
    (hz' : c'.z' = c.z') :
    𝔟.matrix_action_value g c' = 𝔟.matrix_action_value g c :=
  matrix_action_value_eq_1 (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟

theorem matrix_action_eq_coordinate_value (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) {c : CoreHypotheses M} (hz : c.z = 0) : 𝔟.matrix_action_value g c =
    𝔟.exi_113 (matrix_coordinate_pair g) := by
  obtain ⟨c₀, h₁, h₂, h₃⟩ : ∃ c₀ : CoreHypotheses M, c₀.z = c.z ∧ c₀.z' = c.z' ∧ c₀.R = 0 :=
    ⟨⟨c.z, c.z', 0, c.adj_100, by rw [hz]; exact is_bounded_integral_filtration.exists_bounded_local_ideal_expansion⟩, rfl, rfl, rfl⟩
  rw [matrix_action_value_congr_1 hg 𝔟 (c := c₀) (c' := c) h₁.symm h₂.symm]
  obtain ⟨z, z', R, h_loc_8599, hi⟩ := c₀
  have hi' := CoreHypotheses.is_integral_of_jet_coordinates ⟨z, z', R, h_loc_8599, hi⟩
  simp only at h₃ hi'; subst h₃
  have t₀' : z'.step 0 = ⊤ := by simpa using hi'.2.1
  have e₀ := arithmetic_action_pi_apply (M := M) (0 : Fin 1)
  simp only [Fin.val_zero] at e₀
  have hcell : 𝔟.one_le_valuation_of_integral_ratios g z 0 0 = 𝔟.exi_113 (matrix_coordinate_pair g) := by
    rw [← SaturatedSiegelFamilyData.matrix_coordinate_fiber_eq 𝔟 hg]
    refine le_antisymm (le_of_test_set_subset fun w hw => ?_) (le_of_test_set_subset fun w hw => ?_)
    · obtain ⟨x, hx, -, hw⟩ := (exists_simultaneous_residue_approximation (j := ⟨0, by omega⟩)).1 hw
      rw [transition_eq_bot_of_lt_index hi (by simp), mem_bot_iff_eq_zero_1, sub_eq_zero] at hw
      exact mem_image_iff_exists_action.2 ⟨x, hx, by rw [e₀]; exact hw.symm⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image_iff_exists_action.1 hw
      refine (exists_simultaneous_residue_approximation (j := ⟨0, by omega⟩)).2 ⟨x, hx, fun i => ?_, ?_⟩
      · rw [transition_eq_top_of_le_neg hi (by simp)]; exact mem_top_evaluation _
      · rw [transition_eq_bot_of_lt_index hi (by simp), mem_bot_iff_eq_zero_1, e₀]; exact sub_self _
  unfold SaturatedSiegelFamilyData.matrix_action_value; dsimp only
  refine le_antisymm (iSup_le fun ⟨j, hj⟩ => ?_) (le_iSup_of_le ⟨0, by omega⟩ ?_)
  · obtain rfl : j = 0 := by omega
    simp [t₀', hcell]
  · simp [t₀', hcell]

section derivation_finset_family_compatibility
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

private theorem arithmetic_action_sub_diag_mem (h : ∀ k < i, y k ∈ U) : arithmeticAction_1 M.W T y i - T i i • y i ∈ U := by
  rw [binary_map_apply_eq_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine U.sum_mem fun k hk => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hk | hk
  · exact U.smul_mem _ (h k hk)
  · rw [hT i k hk, zero_smul]; exact U.zero_mem

private theorem arithmetic_action_mem_of_prefix (h : ∀ k ≤ i, y k ∈ U) : arithmeticAction_1 M.W T y i ∈ U := by
  simpa using U.add_mem (arithmetic_action_sub_diag_mem hT fun k hk => h k hk.le) (U.smul_mem (T i i) (h i le_rfl))
end derivation_finset_family_compatibility

private theorem coeff_matrix_row_pow_mul {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (e : ℕ) (i k : Fin e) :
    symmetric_power_matrix τ e i k = if (k : ℕ) ≤
        i then τ 0 0 ^ (k : ℕ) * (matrix_row_polynomial τ 1 ^ (e - 1 - k)).coeff (i - k) else 0 := by
  have hl : matrix_row_polynomial τ 0 = C (τ 0 0) * X := by simp [matrix_row_polynomial, h]
  simp only [symmetric_power_matrix, hl, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem exists_uniform_pair_approximation_bound {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (hτ : τ.det ≠ 0)
    (hg : g.det ≠ 0)
    (𝔟 : SaturatedSiegelFamilyData M) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) : 𝔟.one_le_valuation_of_integral_ratios (τ * g) z R j ≤ 𝔟.one_le_valuation_of_integral_ratios g z R j :=
        by
  have h_le_8696 : (τ * g).det ≠ 0 := by simp [hτ, hg]
  simp [Matrix.det_fin_two, h] at hτ
  conv_lhs => unfold SaturatedSiegelFamilyData.one_le_valuation_of_integral_ratios
  refine sup_le ?_ le_sup_right
  have hmono := SaturatedSiegelFamilyData.glued_residue_data_eq_mapped_truncation 𝔟 h_le_8696 (2 * R + 1)
  rw [SaturatedSiegelFamilyData.exists_glued_residue_data, inf_comm, CompleteValuedLattice.inf_sup_of_directed hmono.directed_le, Fin_101.map_isup]
  refine iSup_le fun e => (int_102.Sub.map_monomial_1 _
      (inf_le_inf_left _ (hmono (Nat.le_add_right e (2 * R + 1))))).trans ?_
  have hE : 2 * R + 1 ≤ e + (2 * R + 1) := Nat.le_add_left _ _
  refine le_of_test_set_subset fun w hw => ?_
  obtain ⟨x, ⟨hxD, a, ha, rfl⟩, rfl⟩ := mem_image_iff_exists_action.1 hw
  set T := symmetric_power_matrix τ (e + (2 * R + 1)) with h_arg_13751
  replace ha : arithmeticAction_1 M.W (symmetric_power_matrix g _) (arithmeticAction_1 M.W T a) ∈ (𝔟.b _).1 := by rwa [matrix_action_comp_1, ← symmetric_power_matrix_mul]
  have hT : ∀ i k, i < k → T i k = 0 :=
      fun i k hik => by simp [h_arg_13751, coeff_matrix_row_pow_mul h, not_le.2 hik]
  set J : Fin (e + (2 * R + 1)) := Fin.castLE hE j
  set c := T J J with h_arg_3144
  have hc : c ≠ 0 := by
    simp [h_arg_3144, h_arg_13751, coeff_matrix_row_pow_mul h, coeff_zero_eq_eval_zero, matrix_row_polynomial, hτ]
  have hx : ∀ i : Fin (2 * R + 1), arithmeticAction_1 M.W (trunc K _ _) a i = a (Fin.castLE hE i) :=
      fun i => by rw [trunc_apply_1 hE]
  have h_mem_1651 : ∀ i :
      Fin (2 * R + 1), a (Fin.castLE hE i) ∈ (z.step (R - i + if (i : ℕ) < j then 1 else 0)).bounded_aeval_of_common_denominator :=
    fun i => by rw [← hx]; exact (mem_coordinate_product_iff _ _).1 hxD i
  have norm_kronecker_eq_mul : ∀ k i : ℕ, k ≤ i → (R - i + if i < (j : ℕ) then 1 else 0 : ℝ) ≤ R - k + if k <
      (j : ℕ) then 1 else 0 := by
    intro k i hki; have : (k : ℝ) ≤ i := Nat.cast_le.2 hki
    split_ifs <;> linarith
  have hA : ∀ i : Fin (2 * R + 1), arithmeticAction_1 M.W (trunc K _ _) (arithmeticAction_1 M.W T a) i ∈
      (z.step (R - i + if (i : ℕ) < j then 1 else 0)).bounded_aeval_of_common_denominator := fun i => by
    rw [trunc_apply_1 hE]; beta_reduce
    refine arithmetic_action_mem_of_prefix hT fun k hk => ?_
    exact complexity_bound_mono (z.anti (norm_kronecker_eq_mul k i hk)) (h_mem_1651 ⟨k, lt_of_le_of_lt hk i.2⟩)
  have hB : arithmeticAction_1 M.W T a J - c • a J ∈ (z.step (R - j + 1)).bounded_aeval_of_common_denominator := by
    refine arithmetic_action_sub_diag_mem hT fun k hk => ?_
    have hk' : (k : ℕ) < j := hk
    have := h_mem_1651 ⟨k, by have := j.2; omega⟩
    simp only [hk', ↓reduceIte] at this
    exact complexity_bound_mono (z.anti (by have : (k : ℝ) < j := Nat.cast_lt.2 hk'; linarith)) this
  have hy : arithmeticAction_1 M.W (trunc K _ _) (arithmeticAction_1 M.W T a) ∈ (𝔟.exists_glued_residue_data g (2 * R + 1)).1 := by
    rw [SaturatedSiegelFamilyData.exists_glued_residue_data]
    exact int_102.Sub.le_iff_pointwise.1 (le_iSup (fun e' => ((𝔟.b e').exi_108 (symmetric_power_matrix g e')).map (trunc K _ e'))
      (e + (2 * R + 1))) (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨_, int_102.Sub.mem_matrix_preimage_iff.2 ha, rfl⟩)
  unfold SaturatedSiegelFamilyData.one_le_valuation_of_integral_ratios
  rw [arithmetic_action_pi_apply, hx]
  refine sub_mem_bounded_aeval.2 ⟨arithmeticAction_1 M.W (exists_geometric_bound_of_generators K _ j) (c⁻¹ • arithmeticAction_1 M.W (trunc K _ _) (arithmeticAction_1 M.W T a)) (),
    mem_image_iff_exists_action.2 ⟨_,
        ⟨Submodule.smul_mem _ _ hy, (mem_coordinate_product_iff _ _).2 fun i => Submodule.smul_mem _ c⁻¹ (hA i)⟩,
            rfl⟩, ?_⟩
  rw [arithmetic_action_pi_apply, Pi.smul_apply, trunc_apply_1 hE]
  convert Submodule.smul_mem _ (-c⁻¹) hB using 1
  simp [smul_sub, smul_smul, hc]
  abel

theorem matrix_action_value_congr (hg : g.det ≠ 0) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (𝔟 : SaturatedSiegelFamilyData M) (c : CoreHypotheses M) : 𝔟.matrix_action_value g' c = 𝔟.matrix_action_value g c := by
  have exi_200 {u v : Matrix (Fin 2) (Fin 2) K} {b : K} (hu : u.det ≠ 0) (wed_100 : v.det ≠ 0)
      (hvu : v 0 = b • u 0)
      (j : Fin (2 * c.R + 1)) : 𝔟.one_le_valuation_of_integral_ratios v c.z c.R j ≤ 𝔟.one_le_valuation_of_integral_ratios u c.z c.R j := by
    have hu' := hu.isUnit
    have e : v * u⁻¹ * u = v := Matrix.nonsing_inv_mul_cancel_right _ _ hu'
    have hei_103 : (v * u⁻¹) 0 1 = 0 := by
      have height_cons_one_le_sum : ∀ k, v 0 k = b * u 0 k := fun k => by rw [hvu]; rfl
      rw [Matrix.mul_apply]
      simp_rw [height_cons_one_le_sum, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hu']
      simp
    have dif_105 : (v * u⁻¹).det ≠ 0 := left_ne_zero_of_mul (b := u.det) (by rwa [← Matrix.det_mul, e])
    simpa [e] using exists_uniform_pair_approximation_bound hei_103 dif_105 hu 𝔟 c.z j
  have ha : a ≠ 0 := by
    rintro rfl; apply hg'
    simp [Matrix.det_fin_two, congrFun h 0, congrFun h 1]
  have h' : g 0 = a⁻¹ • g' 0 := by simp [h, smul_smul, ha]
  unfold SaturatedSiegelFamilyData.matrix_action_value
  exact iSup_congr fun j => congrArg (· ⊓ _) (le_antisymm (exi_200 hg hg' h j) (exi_200 hg' hg h' j))

end weighted_atlas_transform.PolynomialMatrixIntegration
end Ari_102
