import P.AdmissibleScale_M54950
import P.LocalComponentLifting_M78262
import P.Tower_M62188
import P.LiftMonoBounds_M40786
import P.MemSupMultiplesIff_M70776
import P.AbsEntryListProdLe_M82248
import P.IndicatorTransformLeSmul_M11478
import P.ExistsUniformWeightPowerBound_M29131
import P.UniformIndependentResidueDigits_M97183
import P.EquivariantFiltrationSmul_M40101
import P.FiltrationEstimateOfIndep_M14952
import P.ScaledFiltrationEquivariantLe_M43721
import P.ExistsEmbeddingTensorRetraction_M23321
import P.FiltrationChainEstimate_M01995
import P.PrimeIdealExtensionStep_M09101
import P.InvariantSmul_M46881
import P.ExistsEventualAffineExponent_M71915
import P.LinearCoeffBoundNonneg_M41983
import P.ArithmeticScaleBounds_M79209
import P.ConeNormLeAddDist_M46390
import P.ContDiffClmApplyOfContDiff_M75567
import P.EvalWeightedHomogeneousScale_M32704
import P.ZmodLogBound_M52037
import P.EllipticRelationDescent_M27142
import P.PrimeParameterGrowthBound_M92557

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy eval_append_rename_right finsum_over_fiber_eq_base_add_ite eventually_iff_affine_relations le_threshold_of_le_million)
open w_arith.E.PrimePowerResidues (residue_model_condition_1)

namespace prime_residue_condition_of_residue_bound

theorem depth_le_explicit_bound {J t : ℝ} {n k : ℕ} (blo_104 : 1 ≤ J) (hk : k ≤ n)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
    5 * (2 * Real.log J + 4) ^ k ≤ √t :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.log_nonneg blo_104]) hk)
      (by norm_num)).trans h

theorem sqrt_four_mul_le_div_add {t : ℝ} (ht : 1 ≤ t) : √t ≤ t := by
  have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  nlinarith [Real.mul_self_sqrt (show 0 ≤ t by linarith)]

theorem exists_discriminant_log_bound {t X : ℝ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) : (5 * X - 4) * real_residue_estimate t ≤ t⁻¹ ^ 5 := by
  have hs : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have e : (5 * X - 4) * real_residue_estimate t = (5 * X - 4) / √t * t⁻¹ ^ 5 := by unfold real_residue_estimate; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) hs.le)

theorem prime_parameter_growth_bound {t X l : ℝ} {b : ℕ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) (hl : 0 ≤ l) (hl' : l ≤ t ^ b)
    (hb : 1 ≤ b) : (2 * X - 1) * l ^ 256 ≤ t ^ (b * 530) := by
  have h1 : 2 * X - 1 ≤ t := by linarith [sqrt_four_mul_le_div_add ht]
  calc (2 * X - 1) * l ^ 256 ≤ t * (t ^ b) ^ 256 :=
        mul_le_mul h1 (pow_le_pow_left₀ hl hl' 256) (by positivity) (by linarith)
    _ = t ^ (b * 256 + 1) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ t ^ (b * 530) := pow_le_pow_right₀ ht (by omega)

end prime_residue_condition_of_residue_bound

open prime_residue_condition_of_residue_bound in
theorem moment_bound_of_size_estimates (sizes : residue_prime_bound_1) {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (h : d.UniformBoxBounds 2000)
    (n : ℕ) (J t : ℝ)
    {Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), NormalizedMomentBounds (p := p) (A.res p) n η Λ → Prop}
    (exists_nonsingular_derivative_matrix : ∀ (p : Nat.Primes) (η : ℝ) (Λ : Finset ℝ), 0 < η → η < 1 / 4 →
        (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ (p : ℕ)) →
      (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → specialize_at_vanishing_parameter η l ≤ lo η l') → 7 ≤ (p : ℕ) →
      ∃ 𝒥 : NormalizedMomentBounds (p := p) (A.res p) n η Λ, (𝒥.normalized_moment_condition_1 ∧ Q p n η Λ 𝒥) ∧ ∀ l : Λ, ∃ S :
          EquivariantResidueModel (p := p) (A.res p) n l η,
        PrimePowerResidues.residue_model_condition_1 S ∧ ∀ (j : Fin n) E, siegel_uniformization_1 E →
          𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
              S.exi_102 (S.T.G (j + 1) E))
    (hn : 0 < n) (hT : 10 ^ 6 * ((mem_sup_multiples_iff 2000 n : ℝ) + 1) ^ 3 ≤ t) (blo_104 : t ^ (residue_index n * 530) ≤ J)
    (h_linIndep_45 : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
        Pri_100.moment_bound_condition d Q n 10 2 (residue_index n) (residue_index n * 530) J t := by
  have hb : 1 ≤ residue_index n ∧ (12 * 6 + 12) * (n + 1) + 9 ≤ residue_index n - 1 ∧
      mem_sup_multiples_iff 2000 n + 4 ≤ residue_index n - 1 ∧ 10 * ((n + 4) * 10 + 21) ≤ residue_index n * 530 := by
    unfold residue_index; omega
  have m₁ : n ≤ mem_sup_multiples_iff 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ mem_sup_multiples_iff 2000 n := le_max_right _ _
  have m₃ : 10 ≤ mem_sup_multiples_iff 2000 n := le_trans (le_max_right n 10) (le_max_left _ _)
  let K : Ari_100 := ⟨mem_sup_multiples_iff 2000 n, residue_index n - 1, 530, t, hb.2.2.1, le_rfl⟩
  have : Pri_100.has_normalized_inverse_data (n : ℝ) := ⟨Nat.cast_le.2 m₁⟩
  have : Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 m₃⟩
  have : Pri_100.has_normalized_inverse_data (2000 : ℝ) := ⟨by exact_mod_cast m₂⟩
  have all := eventually_iff_affine_relations.1 ((w_arith.Pri_100.eventually_pairing_and_power_bounds n (C₀ := 10) (by omega)).and
      (w_arith.Pri_100.eventually_scale_bounds.and
    (w_arith.Pri_100.eventually_mul_pow_le_scale 2 1 (le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)))))
  have place_mul_norm_pow_le_one : (7 : ℝ) ≤ t := (le_threshold_of_le_million (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have h_le_6825 : (7 : ℝ) ≤ J :=
    place_mul_norm_pow_le_one.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans blo_104)
  have exh_100 : Real.log J ≤ t := by
    have := depth_le_explicit_bound (k := 1) (by linarith) hn h_linIndep_45
    linarith [sqrt_four_mul_le_div_add (show 1 ≤ t by linarith), Real.log_nonneg (show 1 ≤ J by linarith)]
  have ok : ∀ l : ℝ, t ^ residue_index n / 2 ≤ l → l ≤ t ^ residue_index n → Ari_100.AffineRelationSystem ⟨J, l⟩ :=
      fun l hl hl' => by
    have ten_101 : t ^ (residue_index n - 1) ≤ l :=
      calc t ^ (residue_index n - 1) = t ^ (residue_index n - 1) * 2 / 2 := by ring
        _ ≤ t ^ (residue_index n - 1) * t / 2 := by gcongr; linarith
        _ = t ^ residue_index n / 2 := by rw [← pow_succ, Nat.sub_add_cancel hb.1]
        _ ≤ l := hl
    refine ⟨hT, ten_101, ?_, exh_100⟩
    calc l ^ 530 ≤ (t ^ residue_index n) ^ 530 :=
          pow_le_pow_left₀ (le_trans (by positivity) ten_101) hl' 530
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  have e_t : ∀ s : Sc, hom_200 s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have complex_coordinates : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    exists_nonsingular_derivative_matrix p _ Λ hη complex_coordinates (fun l hl => by
      obtain ⟨-, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (h_le_6825.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' log_height_le_of_size_bound => ?_⟩
  have h_loc_2816 := ok l (hΛ l l.2).1 (hΛ l l.2).2
  obtain ⟨⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.FinitePlacePairing ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (residue_index n * 530 : ℕ) := by
      exact_mod_cast hb.2.2.2
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  have hj : (j : ℕ) + 1 ≤ n := j.2
  have hdj := depth_le_explicit_bound (k := (j : ℕ) + 1) (by linarith) hj h_linIndep_45
  have adm : PrimePowerResidues.BoundedAdjointLattice n 6 (⟨J, l⟩ : Sc) := ⟨hn, by norm_num, hb.2.1, h_loc_2816⟩
  obtain ⟨y, hy, hl⟩ := sizes (K := K) (d := d) (C := 2000) (s := ⟨J, l⟩)
      (fun p => S p.1 p.2.1 p.2.2 l) h adm
    (fun p => hL p.1 p.2.1 p.2.2 l) h_linIndep_45 ((j : ℕ) + 1) hj z hz₀ hz' L log_height_le_of_size_bound
  have hlo_101 := exists_discriminant_log_bound (show 1 ≤ t by linarith) hdj
  obtain ⟨reduction_of_canonical_height_hypotheses, h_loc_9509, hlo_168⟩ := hl.mono (h_arg_6303 := eval_append_rename_right ⟨J, l⟩ 5) (e' := eval_append_rename_right ⟨J, l⟩ 5) hlo_101 hlo_101
  refine ⟨y, reduction_of_canonical_height_hypotheses, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, h_loc_9509, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 := prime_parameter_growth_bound (b := residue_index n) (show 1 ≤ t by linarith) hdj
        (by linarith [k₁.trans k₂])
      (hΛ l l.2).2 hb.1
    simp only [w_arith.Pri_100.finsum_over_fiber_eq_base_add_ite, w_arith.Pri_100.weight_pairing_of_twisted_conjugacy, e_t]
    push_cast at h1 ⊢
    linarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have h_loc_1795 : DependsOn (fun ω => E ω ≠ derivation_residue_set _ L ω) (I : Set prime_measure_index) := fun ω ω' hω => by
      simp only [derivation_residue_set, depends_on_iff_kernel_condition.2 hI hω, depends_on_iff_kernel_condition.2 hI' hω]
    have := hlo_168 ⟨p, h₁, h₂⟩ hp E ⟨hE, (event_weight_eq_finite_weight h_loc_1795).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [w_arith.Pri_100.eval_append_rename_right, e_t]; linarith)

end w_arith.E.PrimeResidueEstimates

end

end

namespace w_arith.E.PrimeResidueEstimates

open w_arith.E.PrimePowerResidues

theorem residue_prime_bound_holds_1 : residue_prime_bound_1 := by
  have h_loc_18057 : character_sum_eq_term_add_erase := prime_residue_condition_holds_15
  have h_loc_531 : admissible_pair_residue_condition := prime_residue_condition_holds_3
  have h_loc_9444 : residue_configuration_condition_1 := residue_configuration_criterion
  have h_loc_8485 : finite_residue_condition := finite_residue_condition_holds
  have h_loc_3425 : modular_prime_condition_7 := prime_condition_of_stronger_condition prime_lifting_condition_holds
  have h_loc_20115 : prime_reduction_condition := prime_reduction_of_average_and_congruence
      (residue_average_dist_bound_of_conditions h_loc_18057 prime_congruence_condition_holds_3 prime_modular_estimate_2) prime_congruence_condition_holds_1
  have h_loc_22189 : shadow_approximation_displacement_bound := residue_set_of_reduction residue_set_estimate h_loc_9444 h_loc_8485 h_loc_20115
  have h_loc_2019 : residue_finset_condition_1 := finite_set_of_modular_lifting h_loc_9444 h_loc_8485 modular_lifting h_loc_22189
  have hlo_143 : finite_residue_set_condition := residue_set_of_independent_approximation h_loc_9444 h_loc_8485 h_loc_531 (independent_approximation_of_residue h_loc_531)
  have h_loc_22327 : residue_count_condition := finite_residue_of_prime_conditions h_loc_9444 h_loc_8485 h_loc_2019
      (prime_residue_of_finset_condition h_loc_18057) residue_approximation_exists hlo_143
    modular_approximation_step_1 prime_residue_condition_holds_10 compare_local_measure_profiles_same_level
  have h_loc_1554 : prime_reduction_compatibility :=
    prime_reduction_of_residue prime_reduction_bound_1 h_loc_3425 (prime_residue_condition_of_prime_bounds prime_lifting_condition_holds h_loc_3425) modular_residue_condition_holds
  have h_loc_11581 : degree_height_successor_step := residue_comparison_of_approximation h_loc_9444 h_loc_8485
      (residue_sum_bound_of_modular_reduction h_loc_9444 h_loc_8485 h_loc_531 modular_reduction) hlo_143
    dense_residue_comparison_holds compare_residue_distances scaled_measure_domination_holds h_loc_1554 finite_prime_condition_holds_1
        (modular_condition_of_prime_residue h_loc_531) residue_approximation_exists prime_residue_condition_holds_10 modular_reduction_condition_holds
  have h_loc_5159 : exists_rational_compatible_reduction_lift := residue_set_condition_of_weighted_filtration h_loc_9444 h_loc_8485 lifting_weight_le_relative_weight
  exact @modular_compatibility_estimate h_loc_9444 h_loc_22327 h_loc_11581 h_loc_5159 residue_class_condition_holds_1 scalar_extension_estimates residue_class_estimate exists_finite_coordinates_of_rel_prime residue_class_compatible
      prime_condition_of_meromorphic prime_residue_statement
    weighted_residue_estimate_1 zmod_log_bound transfer_residue_estimate modular_prime_estimate_1 prime_residue_comparison prime_residue_reduction_holds prime_residue_implication_holds
        residue_field_condition_of_prime_congruence prime_residue_test
    prime_residue_condition_valid_2

end w_arith.E.PrimeResidueEstimates
