module
public import P.FgAdjoinAndIsTranscendenceBasis_M11848
public import P.ConfigurationSubgroupMono_M54125

@[expose] public section

noncomputable section
namespace w_arith.translated_modular_norm
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField

theorem eval_witt_variable_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : WittCoordinateLift p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (exists_universal_support_polynomial p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [exists_universal_support_polynomial, WittVector.coeff_mk]
  rw [disjoint_average_norm_dist_bounds, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ev_variable (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem coeff_zero_ne_zero_of_prod_eq_int {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {d : ℕ} {a : Fin d → WittVector p K}
    {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)

variable {F : Type} [Field F] [NumberField F]

theorem BoundedIntegralSolution.field_tower_derivation_property_of_uniformity {s m κ d t : ℕ} {h o : ℝ} {z : IntegralLieBracketBasis (height_degree_bound_3 d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : BoundedIntegralSolution d (height_degree_bound_3 d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o) (hr : height_degree_bound_3 d t * o ≤ h) (j : ℕ) :
    recursive_weight_bound d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) m κ (fun x => lie_hom_of_commutator (z x)) j + h ≤
      bilinear_mem_span_of_mem_span d s (height_one_prime_weight s d t) m κ j * derivation_finset_prod (Algebra.norm ℤ (z (height_data_reindex (height_degree_bound_3 d t) j))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  cases j with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (t + 2) * 2 ^ (d + 2) := ⟨_, rfl⟩
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have hw1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ one_le_two)
    have eval_append_rename_right : (height_degree_bound_3 d t : ℝ) = 22 * w := by rw [hw, height_degree_bound_3]; push_cast; ring
    have el : (height_one_prime_weight s d t : ℝ) = 40 * (s + 1) * w := by rw [hw, height_one_prime_weight]; push_cast; ring
    have h_loc_8447 : (1 / (t + 2) / 2 ^ (d + 2) : ℝ) = 1 / w := by rw [hw, div_div]
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = h / (22 * w) := ⟨_, rfl⟩
    have common_divisor_coordinates : h = 22 * w * y := by rw [hy]; field_simp
    have h_le_4711 : o ≤ y := by
      rw [hy, le_div_iff₀ (by positivity), mul_comm, ← eval_append_rename_right]
      exact hr
    have hy0 : 0 ≤ y := ho.trans h_le_4711
    have hwy : y ≤ w * y := le_mul_of_one_le_left hy0 hw1
    have h1 := fd.exi_138 IntegralLieBracketBasis.exists_polynomial_circuit_coefficients (by simp)
    have h2 := fd.exi_138 IntegralLieBracketBasis.exi_122 (by simp)
    obtain ⟨h3, h4⟩ := fd.unit
    have h5 := fd.lo
    rw [eval_append_rename_right, ← hy] at h3 h4
    have eval_zero_combination_eq_sq : h * (1 / w - 6 / (22 * w)) = 16 * y := by rw [hy]; field_simp; ring
    rw [eval_append_rename_right, h_loc_8447, eval_zero_combination_eq_sq] at h5
    have hT : (1 : ℝ) ≤ cross_ratios_in_subfield m := Nat.one_le_cast.2 (Nat.succ_le_of_lt (by unfold cross_ratios_in_subfield; positivity))
    have := weighted_degree_budget (S := lie_hom_of_commutator (z IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) + lie_hom_of_commutator (z IntegralLieBracketBasis.exi_122)) (a := lie_hom_of_commutator (z IntegralLieBracketBasis.exists_bounded_projective_scaling) + lie_hom_of_commutator (z IntegralLieBracketBasis.loc_100))
      (N := derivation_finset_prod (Algebra.norm ℤ (z IntegralLieBracketBasis.exists_bounded_degree_map))) hd' hT (Nat.cast_nonneg s) hw1 hy0 (by linarith) (by linarith)
      (le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) h5)
    simp only [recursive_weight_bound, bilinear_mem_span_of_mem_span, height_data_reindex]
    rw [Nat.cast_mul, Nat.cast_sub (twice_add_one_le_place_weight s d t), eval_append_rename_right, el]
    push_cast
    linarith
  | succ j =>
    have h1 := fd.exi_138 IntegralLieBracketBasis.a (by simp)
    have h2 := fd.exi_138 IntegralLieBracketBasis.b (by simp)
    have h3 := fd.exi_138 IntegralLieBracketBasis.c (by simp)
    have h4 : (8 * d : ℝ) ≤ height_degree_bound_3 d t := by exact_mod_cast eight_mul_le_height_degree_bound d t
    have := weighted_parameter_bound (κ := κ) (G := configuration_permutation_subgroup d κ (j + 1)) (S := ∑ i ∈ Finset.range j, (configuration_permutation_subgroup d κ (i + 1) : ℝ)) hd'
      (Nat.cast_nonneg κ) (by exact_mod_cast configuration_subgroup_lower_bound hd κ j) (by exact_mod_cast configuration_permutation_subgroup_mono hd κ j) (by positivity) ho
      ((mul_le_mul_of_nonneg_right h4 ho).trans hr) (max_le h1 (max_le h2 h3)) h3 fd.small fd.not_countable_image_ball
    simp only [recursive_weight_bound, bilinear_mem_span_of_mem_span, height_data_reindex]
    rw [Finset.sum_range_succ]
    exact this

theorem flat_bound_of_surjective_tests : PoleBoundData := by
  intro cF hF hA s m κ d t J₀ Q hd hc hO F _ _ h_diff_80 x h0 h1
  by_contra hcon
  have hL := one_le_number_field_log_bound_1 F
  have hN := logarithmic_radical_nonneg x
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hr := two_le_height_degree_bound d t
  have hr' : (2 : ℝ) ≤ height_degree_bound_3 d t := by exact_mod_cast hr
  have hlt : (1 + 1 / (t + 1)) * AbcStatement_1.logarithmicRadical_1 x +
      (height_degree_bound_3 d t * (cF d (height_degree_bound_3 d t) * number_field_log_bound F) + J₀ * number_field_log_bound F + Q * number_field_log_bound F + number_field_log_bound F) < AbcStatement_1.ht x := by
    refine lt_of_eq_of_lt ?_ (not_le.1 hcon)
    simp only [theta_conjugation_inverse_matrix, number_field_log_bound]
    push_cast
    ring
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d (height_degree_bound_3 d t) * number_field_log_bound F := ⟨_, rfl⟩
  rw [← ho] at hlt
  have h_le_1001 : 0 ≤ o := by rw [ho]; positivity
  have h_loc_11438 : (J₀ : ℝ) ≤ J₀ * number_field_log_bound F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have h_loc_23428 : (Q : ℝ) ≤ Q * number_field_log_bound F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have h_loc_16021 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have h_ne_zero_368 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hro : 2 * o ≤ height_degree_bound_3 d t * o := mul_le_mul_of_nonneg_right hr' h_le_1001
  have hN' : 0 ≤ (1 + 1 / (t + 1)) * AbcStatement_1.logarithmicRadical_1 x := by positivity
  have hδ : AbcStatement_1.logarithmicRadical_1 x ≤ (1 - 1 / (t + 2)) * AbcStatement_1.ht x := by
    have e : (1 - 1 / (t + 2) : ℝ) = (1 + 1 / (t + 1) : ℝ)⁻¹ := by field_simp; ring
    rw [e, le_inv_mul_iff₀ (by positivity)]
    linarith
  obtain ⟨h, z, hh, fd⟩ := hF F d (height_degree_bound_3 d t) h_diff_80 hr (1 / (t + 2)) x (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) h0 h1 hδ (by rw [← ho]; linarith)
  rw [← ho] at fd
  have h_le_3732 : 1 ≤ h := by linarith
  have h_diff_78 : h ≤ d * h := le_mul_of_one_le_left (by linarith) hd'
  obtain ⟨J, blo_104⟩ : ∃ J : ℝ, J = 50 * (d * h) := ⟨_, rfl⟩
  have h_prime_5 : 0 < J := by linarith
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := bilinear_weight_le s (height_one_prime_weight s d t) m κ hd hr
  have ad_inclusion_eq : (50 * d : ℝ) ≤ pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) m κ := by exact_mod_cast mul_106
  have h_lt_532 : ∀ y, 0 ≤ lie_hom_of_commutator (z y) / J := fun y => div_nonneg (integer_invariant_nonneg _) h_prime_5.le
  have padic_inv_norm_le_of_dvd : ∀ y, derivation_finset_prod (Algebra.norm ℤ (z y)) ≤ d * lie_hom_of_commutator (z y) := fun y => h_diff_80 ▸ norm_height_le_finrank_mul (z y)
  have not_countable_image_ball : derivation_finset_prod (Algebra.norm ℤ (z IntegralLieBracketBasis.c)) ≤ 2 * (d * h) := by
    have := mul_le_mul_of_nonneg_left (show lie_hom_of_commutator (z IntegralLieBracketBasis.c) ≤ 2 * h by linarith [fd.exi_138 IntegralLieBracketBasis.c (by simp)])
      (by linarith : (0 : ℝ) ≤ d)
    linarith [padic_inv_norm_le_of_dvd IntegralLieBracketBasis.c]
  have nm : derivation_finset_prod (Algebra.norm ℤ (z IntegralLieBracketBasis.m)) ≤ d * h :=
    (padic_inv_norm_le_of_dvd IntegralLieBracketBasis.m).trans (mul_le_mul_of_nonneg_left (by linarith [fd.small]) (by linarith))
  obtain ⟨p, hp, σ, h_loc_18412, hkp, hσ, h_loc_5765⟩ := hO F h_diff_80 J z
    (fun i => MvPolynomial.map (algebraMap ℤ (𝓞 F)) (rel (height_degree_bound_3 d t) i)) (height_data_reindex _) (bilinear_mem_span_of_mem_span d s (height_one_prime_weight s d t) m κ)
    (fun y => lie_hom_of_commutator (z y) / J) (recursive_weight_bound d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) m κ fun y => lie_hom_of_commutator (z y) / J)
    (Algebra.norm ℤ (z IntegralLieBracketBasis.c) * Algebra.norm ℤ (z IntegralLieBracketBasis.m)) (by linarith) (by change Q * number_field_log_bound F ≤ J; linarith)
    (fun y => ⟨(div_mul_cancel₀ _ h_prime_5.ne').ge, by
      rw [div_le_iff₀ h_prime_5]
      linarith [fd.all y]⟩)
    (fun i => ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((normalized_inverse_rel hr i).1.trans shifted_commutator_sandwich_eq_zero), fun a => by
      have := mul_le_mul_of_nonneg_left (height_eq_embedding_sum_sub_log_norm (F := F) ((normalized_inverse_rel hr i).2 a)) h_ne_zero_368
      rw [coeff_map, eq_intCast]
      change Q * lie_hom_of_commutator _ ≤ J
      linarith, by rw [eval_map, ← aeval_def]; exact fd.rel i⟩)
    (fun j hj => ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection j hj, by
      cases j with
      | zero => have := fd.hi; simp only [height_data_reindex]; linarith
      | succ j => simp only [height_data_reindex]; linarith, recursive_weight_nonneg hd _ _ _ _ _ h_lt_532 j, by
      have h2 := fd.field_tower_derivation_property_of_uniformity (s := s) (m := m) (κ := κ) hd h_le_1001 (by linarith) j
      have h3 : 1 / (pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) m κ : ℝ) ≤ h / J := by
        rw [div_le_div_iff₀ (by linarith) h_prime_5]
        nlinarith
      rw [recursive_weight_div_const _ _ _ _ _ _ _ h_prime_5, ← mul_div_assoc]
      refine (add_le_add le_rfl h3).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right h2 h_prime_5.le⟩)
    (mul_ne_zero (Algebra.norm_ne_zero_iff.2 fd.ne.1) (Algebra.norm_ne_zero_iff.2 fd.ne.2))
    ((integer_height_mul_le _ _).trans (by nlinarith))
  obtain ⟨e, e', hmem⟩ := hA s (height_one_prime_weight s d t) m κ d (height_degree_bound_3 d t) _ hc hd hr (twice_add_one_le_place_weight s d t) le_rfl p hkp _ h_lt_532
  have eval_reindexed_polynomial_matrix : ∀ (q : Fin 7 × Fin d) (f : MvPolynomial (IntegralLieBracketBasis (height_degree_bound_3 d t)) ℤ),
      eval₂ ((WittVector.map C).comp (σ q.2))
        (fun y => exists_universal_support_polynomial p (fun _ : IntegralLieBracketBasis (height_degree_bound_3 d t) × Fin d => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (y, q.2))
        (MvPolynomial.map (algebraMap ℤ (𝓞 F)) f) =
      aeval (fun y => exists_universal_support_polynomial p (fun _ : IntegralLieBracketBasis (height_degree_bound_3 d t) × Fin d => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (y, q.2)) f := fun q f => by
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  simp only [eval_reindexed_polynomial_matrix] at h_loc_5765
  have hz := h_loc_5765 _ hmem
  have unit_of_sub_mem_nonunits := coeff_zero_ne_zero_of_prod_eq_int (hσ (z IntegralLieBracketBasis.c)) fun hdvd => h_loc_18412 (hdvd.mul_right _)
  have lattice_span_locus_mono := coeff_zero_ne_zero_of_prod_eq_int (hσ (z IntegralLieBracketBasis.m)) fun hdvd => h_loc_18412 (hdvd.mul_left _)
  simp only [map_prod, map_mul, map_pow, eval_witt_variable_2] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (unit_of_sub_mem_nonunits i)))
    (pow_ne_zero _ (pow_ne_zero _ (lattice_span_locus_mono i)))) hz

end w_arith.translated_modular_norm
