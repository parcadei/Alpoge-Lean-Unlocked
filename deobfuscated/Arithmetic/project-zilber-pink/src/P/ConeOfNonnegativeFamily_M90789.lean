module
public import P.PairedIntegralsEqDiagonal_M44762
public import P.ExistsBaseCoordinatesOfGaloisStableLin_M57676
public import P.DenMulMatrixEqOne_M29024

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : characteristic_locus → ZMod (p ^ n)}

theorem equivariant_sum_filtration_increments (ha : nonnegative_function_family_bound n a) : EquivariantFiltrationAssignment (sum_filtration_increments S n a) := by
  refine ⟨fun g E hE => ?_, fun E hE => ((S.cone_additive_and_bounded hE).2 _ (sum_increments_mem_cone_1 S ha)).1⟩
  rw [sum_filtration_increments_eq_sum, sum_filtration_increments_eq_sum, smul_finset_sum_character_1]
  exact finset_sum_character_congr_1 fun m hm => (S.equivariant_filtration_of_le (residue_comparison_of_nonnegative ha m) (Finset.mem_range.1 hm)).eqv g E hE

theorem cone_of_nonnegative_family (ha : nonnegative_function_family_bound n a) : Cone (S.exists_finite_bihomogeneous_relations n E) (sum_filtration_increments S n a E) := by
  exact sum_increments_mem_cone_1 S ha

theorem add_head_shift (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) (hE : siegel_uniformization_1 E) :
    sum_filtration_increments S n (a + b) E = sum_filtration_increments S n a E ⊞₂ sum_filtration_increments S n b E := by
  have hK := (S.cone_additive_and_bounded hE).1
  rw [sum_filtration_increments_eq_sum, sum_filtration_increments_eq_sum, sum_filtration_increments_eq_sum, ← hK.pair_finset_sum (fun m hm => cone_of_filtration_step S ha (Finset.mem_range.1 hm))
    (fun m hm => cone_of_filtration_step S hb (Finset.mem_range.1 hm))]
  refine finset_sum_character_congr_1 fun m hm => ?_
  rw [weighted_characteristic_integral_add ha hb m]
  exact S.translate_eq_phase_mul (residue_comparison_of_nonnegative ha m) (residue_comparison_of_nonnegative hb m) (Finset.mem_range.1 hm) hE

theorem sum_filtration_increments_smul (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) (hE : siegel_uniformization_1 E) : sum_filtration_increments S n (t • a) E = t • sum_filtration_increments S n a E := by
  rw [sum_filtration_increments_eq_sum, sum_filtration_increments_eq_sum, smul_finset_sum_character]
  refine finset_sum_character_congr_1 fun m hm => ?_
  rw [weighted_characteristic_integral_smul t m]
  exact S.eisenstein_series_scale (residue_comparison_of_nonnegative ha m) t (Finset.mem_range.1 hm) hE

theorem sum_filtration_increments_zero_1 (hE : siegel_uniformization_1 E) : sum_filtration_increments S n 0 E = 0 := by
  rw [sum_filtration_increments_eq_sum]
  refine finset_sum_character_eq_zero fun m hm => ?_
  have : weighted_characteristic_integral (0 : ℕ → ℝ → ℝ≥0) p m = 0 := by funext μ; simp [weighted_characteristic_integral, com_125.mat_100]
  rw [this]
  exact uniformized_transform_zero S _ (Finset.mem_range.1 hm) hE

theorem bilinear_sum_filtration_increments (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form (sum_filtration_increments S n a E) (sum_filtration_increments S n b E) = sum_100 p n a b := by
  have hK := (S.cone_additive_and_bounded hE).1
  have eL : matrix_family_bilinear_form (sum_filtration_increments S n a E) (sum_filtration_increments S n b E) = ∑ m' ∈ Finset.range n, ∑ m ∈ Finset.range n,
      (((min (m' + 1) (m + 1) : ℕ) : ℝ) * pri_101 p (weighted_characteristic_integral b p m') (weighted_characteristic_integral a p m)) := by
    rw [show sum_filtration_increments S n b E = prime_power_fiber_scaling_finset_sum (Finset.range n) (fun m => S.G (weighted_characteristic_integral b p m) n (m + 1) E) from rfl,
      hK.sum_bilinear_form_le (sum_increments_mem_cone_1 S ha) (fun m hm => cone_of_filtration_step S hb (Finset.mem_range.1 hm))]
    refine Finset.sum_congr rfl fun m' hm' => ?_
    rw [matrix_family_pairing_comm, sum_filtration_increments_eq_sum, hK.sum_bilinear_form_le (cone_of_filtration_step S hb (Finset.mem_range.1 hm'))
      (fun m hm => cone_of_filtration_step S ha (Finset.mem_range.1 hm))]
    refine Finset.sum_congr rfl fun m hm => ?_
    exact S.gram _ _ n _ _ E (residue_comparison_of_nonnegative hb m') (residue_comparison_of_nonnegative ha m) (Finset.mem_range.1 hm') (Finset.mem_range.1 hm) hE
  rw [eL]
  simp only [pri_101, sum_100]
  rw [← integral_finset_sum _ (fun i _ => den_mul_matrix_eq_one (residue_comparison_of_bound ha i).1 (residue_comparison_of_bound hb i).1)]
  have even_height_reindex : ∀ m' m, (((min (m' + 1) (m + 1) : ℕ) : ℝ) * ∫ μ, ((weighted_characteristic_integral b p m' μ : ℝ) * weighted_characteristic_integral a p m μ) ∂rea_101 p) =
      ∫ μ, (((min (m' + 1) (m + 1) : ℕ) : ℝ) * ((weighted_characteristic_integral b p m' μ : ℝ) * weighted_characteristic_integral a p m μ)) ∂rea_101 p := fun m' m =>
    (integral_const_mul _ _).symm
  simp only [even_height_reindex]
  rw [Finset.sum_congr rfl fun m' _ => (integral_finset_sum _ fun m _ =>
    (den_mul_matrix_eq_one (residue_comparison_of_nonnegative hb m').1 (residue_comparison_of_nonnegative ha m).1).const_mul _).symm]
  rw [← integral_finset_sum _ fun m' _ => integrable_finset_sum _ fun m _ =>
    (den_mul_matrix_eq_one (residue_comparison_of_nonnegative hb m').1 (residue_comparison_of_nonnegative ha m).1).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [restricted_profile_difference ha, restricted_profile_difference hb]
  have h := double_sum_by_parts (fun i => (com_125.mat_100 p (b i) μ : ℝ)) (fun i => (com_125.mat_100 p (a i) μ : ℝ)) n
  simp only [restricted_profile_eq_zero_at_cutoff ha, restricted_profile_eq_zero_at_cutoff hb, NNReal.coe_zero, sub_zero] at h
  rw [← Finset.sum_congr rfl fun i _ => mul_comm _ _, ← h]
  refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Nat.succ_min_succ]
  push_cast
  ring

theorem dist_sq_filtration_sums (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) (hE : siegel_uniformization_1 E) :
    dist (sum_filtration_increments S n a E) (sum_filtration_increments S n b E) ^ 2 = subspace_comparison p n a b := by
  rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, bilinear_sum_filtration_increments S ha ha hE, bilinear_sum_filtration_increments S hb hb hE, bilinear_sum_filtration_increments S ha hb hE]
  simp only [sum_100, subspace_comparison]
  rw [Finset.sum_congr rfl fun i _ => profile_distance_expansion (residue_comparison_of_bound ha i).1 (residue_comparison_of_bound hb i).1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem filtration_pairing_eq_diagonal_1 (ha : nonnegative_function_family_bound n a) (hE : siegel_uniformization_1 E) : matrix_family_bilinear_form (witt_lift_matrix_condition W E) (sum_filtration_increments S n a E) = paired_integrals_eq_diagonal p n a := by
  have hK := (S.cone_additive_and_bounded hE).1
  have hF : witt_lift_matrix_condition W E ∈ generated_cone_subset_closure S n E := Cone.gen (Or.inr (Or.inr rfl))
  rw [sum_filtration_increments_eq_sum, hK.sum_bilinear_form_le hF (fun m hm => cone_of_filtration_step S ha (Finset.mem_range.1 hm))]
  rw [Finset.sum_congr rfl fun m hm => S.pairing_eq_index_mul (residue_comparison_of_nonnegative ha m) (Finset.mem_range.1 hm) hE]
  simp only [prime_profile_value, paired_integrals_eq_diagonal]
  rw [← integral_finset_sum _ (fun i _ => section_lifting_of_interpolation (residue_comparison_of_bound ha i).1)]
  rw [Finset.sum_congr rfl fun m _ => (integral_const_mul (((m + 1 : ℕ) : ℝ)) _).symm]
  rw [← integral_finset_sum _ fun m _ => (section_lifting_of_interpolation (residue_comparison_of_nonnegative ha m).1).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [restricted_profile_difference ha]
  have h := sum_sub_last_eq_weighted_differences (fun i => (com_125.mat_100 p (a i) μ : ℝ)) n
  simp only [restricted_profile_eq_zero_at_cutoff ha, NNReal.coe_zero, sub_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  ring

theorem filtration_pairing_eq_diagonal {Δ : Type} {Z : characteristic_locus → Δ} (ha : nonnegative_function_family_bound n a) (hE : siegel_uniformization_1 E) (int_109 : Indep E Z) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W (exi_114 E Z)) (sum_filtration_increments S n a E) = paired_integrals_eq_diagonal p n a := by
  have hx := (S.cone_additive_and_bounded hE).2 _ (sum_increments_mem_cone_1 S ha)
  have hF : Cone (S.exists_finite_bihomogeneous_relations n E) (witt_lift_matrix_condition W E) := Cone.gen (Or.inr (Or.inr rfl))
  have hxF := (S.cone_additive_and_bounded hE).2 _ (Cone.box (sum_increments_mem_cone_1 S ha) hF)
  have h := (polar_cone_of_indep int_109 hx.1 (mem_polar_cone_of_local hE.1) hxF.1 hx.2 (bounded_parameter_set_of_loc hE.1) ((box_cone_and_is_closed_of_bounded_parameters Z).1.zero)
    (bounded_parameter_set_of_loc int_109.2.1)).2.1
  rw [box_zero_eq_top, bilinear_form_zero_left, add_zero, ← (independent_sum_and_orthogonality int_109).1] at h
  rw [matrix_family_pairing_comm, h, matrix_family_pairing_comm, filtration_pairing_eq_diagonal_1 S ha hE]

theorem filtration_increments_scale_invariant (ha : nonnegative_function_family_bound n a) (β : (ZMod (p ^ n))ˣ) (hE : siegel_uniformization_1 E) :
    sum_filtration_increments S n a (fun ω => β * E ω) = sum_filtration_increments S n a E := by
  rw [sum_filtration_increments_eq_sum, sum_filtration_increments_eq_sum]
  exact finset_sum_character_congr_1 fun m hm => S.unit_mul_invariant (j := m + 1) (residue_comparison_of_nonnegative ha m) (Finset.mem_range.1 hm) β hE

theorem sum_filtration_increments_neg (ha : nonnegative_function_family_bound n a) (hE : siegel_uniformization_1 E) : sum_filtration_increments S n a (fun ω => -E ω) = sum_filtration_increments S n a E := by
  have h := filtration_increments_scale_invariant S ha (-1) hE
  simpa using h

theorem filtration_sum_descends {j : ℕ} (ha : nonnegative_function_family_bound j a) (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    bou_100 (dist_le_of_rare_residue_error p j ∘ E) (sum_filtration_increments S n a E) ∧ sum_filtration_increments S n a E = sum_filtration_increments S j a (dist_le_of_rare_residue_error p j ∘ E) := by
  have hle_121 : siegel_uniformization_1 (dist_le_of_rare_residue_error p j ∘ E) := weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hj hE
  have e : sum_filtration_increments S n a E = sum_filtration_increments S j a (dist_le_of_rare_residue_error p j ∘ E) := by
    rw [sum_filtration_increments_eq_sum, PrimeAverages.sum_range_eq_of_tail_zero (S.cone_additive_and_bounded hE).1 hj
      (fun m hm => Cone.gen (Or.inl ⟨_, _, residue_comparison_of_nonnegative ha m, lt_of_lt_of_le hm hj, rfl⟩))]
    · refine finset_sum_character_congr_1 fun m hm => ?_
      rw [← S.filtration_up_trans (Finset.mem_range.1 hm) hj]
    · intro m hm hmn
      have : weighted_characteristic_integral a p m = 0 := by
        funext μ
        simp [weighted_characteristic_integral, com_125.mat_100, ha.2.2.2 m hm, ha.2.2.2 (m + 1) (by omega)]
      rw [this]
      exact uniformized_transform_zero S _ hmn hE
  refine ⟨?_, e⟩
  rw [e]
  exact ((S.cone_additive_and_bounded hle_121).2 _ (sum_increments_mem_cone_1 S ha)).2

theorem projection_filtration_eq {γ : ℝ → ℝ≥0} {j : ℕ} (h_le_3720 : Measurable γ) (h_le_3021 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) (hj : j ≤ n)
    (hE : siegel_uniformization_1 E) :
    sum_filtration_increments S n (pri_103 j γ) E = S.G (com_125.mat_100 p γ) n j E := by
  have hst := projection_bound_of_measurable (n := n) h_le_3720 h_le_3021 hj
  obtain ⟨B, hB⟩ := h_le_3021
  have hpf : InseparableResidueComparison p (com_125.mat_100 p γ) := residue_comparison_of_measurable_bounded h_le_3720 ⟨B, hB⟩
  rcases j with _ | k
  · rw [S.residue_sum_zero_index hpf hE, sum_filtration_increments_eq_sum]
    refine finset_sum_character_eq_zero fun m hm => ?_
    have : weighted_characteristic_integral (pri_103 0 γ) p m = 0 := by funext μ; simp [weighted_characteristic_integral, com_125.mat_100, pri_103]
    rw [this]
    exact uniformized_transform_zero S _ (Finset.mem_range.1 hm) hE
  · rw [sum_filtration_increments_eq_sum, (S.cone_additive_and_bounded hE).1.sum_character_eq_single (Finset.mem_range.2 hj) (cone_of_filtration_step S hst hj)]
    · rw [single_level_weight_apply, if_pos rfl]
    · intro m hm uniform_intermediate_valuation_condition_1
      rw [single_level_weight_apply, if_neg uniform_intermediate_valuation_condition_1]
      exact uniformized_transform_zero S _ (Finset.mem_range.1 hm) hE

theorem local_ray_mean_square (ha : nonnegative_function_family_bound n a) (h1 : a 1 = 0) (hn : 1 ≤ n) (hE : siegel_uniformization_1 E) :
    sum_filtration_increments S n a E = D.indicator_transform_at_six (com_125.mat_100 p (a 0)) (admissible_ray_of_local_bounds p 0 ∘ E) := by
  have hle_121 : siegel_uniformization_1 (dist_le_of_rare_residue_error p 1 ∘ E) := weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hn hE
  have hpf := residue_comparison_of_bound (p := p) ha 0
  have hd : ∀ m, weighted_characteristic_integral a p m = if m = 0 then com_125.mat_100 p (a 0) else 0 := by
    intro m
    funext μ
    rcases m with _ | m
    · simp [weighted_characteristic_integral, h1]
    · have h0 : ∀ i, 1 ≤ i → a i = 0 := by
        intro i hi
        induction i with
        | zero => omega
        | succ i ih =>
          rcases Nat.eq_zero_or_pos i with rfl | hi'
          · exact h1
          · funext x; exact le_antisymm ((ha.2.2.1 i x).trans (by rw [ih hi'])) bot_le
      simp [weighted_characteristic_integral, com_125.mat_100, h0 (m + 1) (by omega), h0 (m + 2) (by omega)]
  rw [sum_filtration_increments_eq_sum, (S.cone_additive_and_bounded hE).1.sum_character_eq_single (Finset.mem_range.2 hn) (cone_of_filtration_step S ha hn)]
  · rw [hd, if_pos rfl]
    have h_loc_19040 := S.mab_100 (com_125.mat_100 p (a 0)) 1 (dist_le_of_rare_residue_error p 1 ∘ E) hpf hle_121
    have hX : invariant_form_matrix W 1 (dist_le_of_rare_residue_error p 1 ∘ E) = 0 := by
      simp only [invariant_form_matrix, Finset.range_one, finset_sum_character_singleton]
      haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      rw [show dist_le_of_rare_residue_error p 0 ∘ (dist_le_of_rare_residue_error p 1 ∘ E) = fun _ => (0 : ZMod (p ^ 0)) from funext fun _ => Subsingleton.elim _ _]
      exact valuation_matrix_const _
    rw [hX, square_corner_zero_iff_eq] at h_loc_19040
    change S.Z (com_125.mat_100 p (a 0)) 1 (dist_le_of_rare_residue_error p 1 ∘ E) = _
    rw [h_loc_19040]
    simp only [residue_profile_mem, Finset.range_one, finset_sum_character_singleton]
    congr 1
    funext ω
    simp only [Function.comp, admissible_ray_of_local_bounds, dist_le_of_rare_residue_error, pow_zero, Nat.div_one, ZMod.val_natCast]
    rw [pow_one, ZMod.natCast_mod]
  · intro m hm hm0
    rw [hd, if_neg hm0]
    exact uniformized_transform_zero S _ (Finset.mem_range.1 hm) hE

theorem rare_error_matrix_condition (hW : pri_102) {j : ℕ} (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    sum_filtration_increments S n (pri_103 j 1) E = witt_lift_matrix_condition W (dist_le_of_rare_residue_error p j ∘ E) := by
  rw [projection_filtration_eq S (γ := 1) measurable_const ⟨1, fun _ => le_rfl⟩ hj hE]
  have hle_121 : siegel_uniformization_1 (dist_le_of_rare_residue_error p j ∘ E) := weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hj hE
  rw [show com_125.mat_100 p 1 = nonnegative_profile p from rfl, ← S.filtration_up_trans le_rfl hj]
  change S.G (nonnegative_profile p) j j (dist_le_of_rare_residue_error p j ∘ E) = witt_lift_matrix_condition W (dist_le_of_rare_residue_error p j ∘ E)
  have hpf := inseparable_residue_comparison (p := p)
  have projection_intertwines_matrix : pri_101 p (nonnegative_profile p) (nonnegative_profile p) = prime_profile_value p (nonnegative_profile p) := by
    simp only [pri_101, prime_profile_value]
    congr 1
    funext μ
    simp only [nonnegative_profile, Set.indicator]
    split_ifs <;> simp
  have exh_100 : prime_profile_value p (nonnegative_profile p) = Real.log p := by
    have h1 : ∀ᵐ μ ∂rea_101 p, μ ∉ (Set.Ico (1 : ℝ) p)ᶜ := measure_eq_zero_iff_ae_notMem.1 OrthogonalIdempotentDecomposition_1.measure_compl_fundamental_interval
    have h2 := OrthogonalIdempotentDecomposition_1.almost_everywhere_avoids_countable_set (p := p) (Set.countable_singleton (1 : ℝ))
    have hI : ∀ᵐ μ ∂rea_101 p, (nonnegative_profile p μ : ℝ) = 1 := by
      filter_upwards [h1, h2] with μ hμ hμ'
      simp only [Set.mem_compl_iff, not_not] at hμ
      have h_le_5281 : μ ∈ ima_100 p := by
        rw [hW.1 p]
        exact ⟨lt_of_le_of_ne hμ.1 (fun h => hμ' (Set.mem_singleton_iff.2 h.symm)), hμ.2⟩
      simp [nonnegative_profile, Set.indicator_of_mem h_le_5281]
    simp only [prime_profile_value]
    rw [integral_congr_ae hI, integral_const, smul_eq_mul, mul_one, ← D.measure_eq_real_line (by have := S.meromorphic_data; omega)]
    exact D.fundamental_measure_spec.2.2
  have hd : dist (S.G (nonnegative_profile p) j j (dist_le_of_rare_residue_error p j ∘ E)) (witt_lift_matrix_condition W (dist_le_of_rare_residue_error p j ∘ E)) ^ 2 = 0 := by
    rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq,
      show matrix_family_bilinear_form (S.G (nonnegative_profile p) j j (dist_le_of_rare_residue_error p j ∘ E)) (S.G (nonnegative_profile p) j j (dist_le_of_rare_residue_error p j ∘ E)) = _ from
        S.gram _ _ j j j _ hpf hpf le_rfl le_rfl hle_121,
      matrix_family_pairing_comm (S.G (nonnegative_profile p) j j (dist_le_of_rare_residue_error p j ∘ E)) (witt_lift_matrix_condition W (dist_le_of_rare_residue_error p j ∘ E)), S.pairing_eq_index_mul hpf le_rfl hle_121,
      local_value_sq_eq hle_121.1, hle_121.H, ZMod.card, Nat.cast_pow, Real.log_pow, projection_intertwines_matrix, exh_100, min_self]
    ring
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hd)

theorem pairing_increments_nonneg (ha : nonnegative_function_family_bound n a) (hE : siegel_uniformization_1 E) {u : W.M.F} (hu : admissible_parameter u) : 0 ≤ matrix_family_bilinear_form (sum_filtration_increments S n a E) u := by
  rw [matrix_family_pairing_comm]
  refine le_trans ?_ (sum_bilinear_form_le u _ _)
  refine Finset.sum_nonneg fun m hm => ?_
  rw [matrix_family_pairing_comm]
  have hj := Finset.mem_range.1 hm
  exact bilinear_form_nonneg_of_equivariant (S.equivariant_filtration_of_le (residue_comparison_of_nonnegative ha m) hj) (S.g_mono_of_inseparable_residue_comparison (residue_comparison_of_nonnegative ha m) (residue_comparison_of_nonnegative ha m) le_rfl le_rfl hj) hE hu

end com_125.Cone
