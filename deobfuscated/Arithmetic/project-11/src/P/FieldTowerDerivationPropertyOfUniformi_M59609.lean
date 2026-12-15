import P.DisjointAverageNormDistBounds_M58801
import P.FinitePlaceWeightLowerBound_M70725

section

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
  exact ExplicitBounds_1.translated_height_degree_estimate hd fd ho hr j

theorem flat_bound_of_surjective_tests : PoleBoundData := by
  intro cF hF hA s m κ d t J₀ Q hd hc hO F _ _ h_diff_80 x h0 h1
  by_contra hcon
  have hL := ExplicitBounds_1.one_le_field_log_bound F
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
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := ExplicitBounds_1.six_mul_rank_pow_le_weight s (height_one_prime_weight s d t) m κ hd hr
  have ad_inclusion_eq : (50 * d : ℝ) ≤ pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) m κ := by exact_mod_cast mul_106
  have h_lt_532 : ∀ y, 0 ≤ lie_hom_of_commutator (z y) / J := fun y => div_nonneg (ExplicitBounds_1.modular_norm_nonneg _) h_prime_5.le
  have padic_inv_norm_le_of_dvd : ∀ y, derivation_finset_prod (Algebra.norm ℤ (z y)) ≤ d * lie_hom_of_commutator (z y) := fun y => h_diff_80 ▸ ExplicitBounds_1.norm_height_le (z y)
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
    (fun i => ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((ExplicitBounds_1.relation_polynomial_bound hr i).1.trans shifted_commutator_sandwich_eq_zero), fun a => by
      have := mul_le_mul_of_nonneg_left (ExplicitBounds_1.norm_le_two_of_abs_le_three (F := F) ((ExplicitBounds_1.relation_polynomial_bound hr i).2 a)) h_ne_zero_368
      rw [coeff_map, eq_intCast]
      change Q * lie_hom_of_commutator _ ≤ J
      linarith, by rw [eval_map, ← aeval_def]; exact fd.rel i⟩)
    (fun j hj => ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection j hj, by
      cases j with
      | zero => have := fd.hi; simp only [height_data_reindex]; linarith
      | succ j => simp only [height_data_reindex]; linarith, ExplicitBounds_1.recursive_weight_bound_nonneg hd _ _ _ _ _ h_lt_532 j, by
      have h2 := fd.field_tower_derivation_property_of_uniformity (s := s) (m := m) (κ := κ) hd h_le_1001 (by linarith) j
      have h3 : 1 / (pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) m κ : ℝ) ≤ h / J := by
        rw [div_le_div_iff₀ (by linarith) h_prime_5]
        nlinarith
      rw [ExplicitBounds_1.normalized_weight_eq_div _ _ _ _ _ _ _ h_prime_5, ← mul_div_assoc]
      refine (add_le_add le_rfl h3).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right h2 h_prime_5.le⟩)
    (mul_ne_zero (Algebra.norm_ne_zero_iff.2 fd.ne.1) (Algebra.norm_ne_zero_iff.2 fd.ne.2))
    ((ExplicitBounds_1.integer_weight_mul_le_2 _ _).trans (by nlinarith))
  obtain ⟨e, e', hmem⟩ := hA s (height_one_prime_weight s d t) m κ d (height_degree_bound_3 d t) _ hc hd hr (ExplicitBounds_1.finite_place_weight_lower_bound s d t) le_rfl p hkp _ h_lt_532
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

theorem arithmetic_product_nonneg (x : ℤ) : 0 ≤ derivation_finset_prod x := Real.log_nonneg (le_max_left _ _)

end w_arith.translated_modular_norm
