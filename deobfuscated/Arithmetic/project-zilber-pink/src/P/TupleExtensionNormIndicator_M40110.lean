module
public import P.TransformWeightsLeFourMul_M19981
public import P.ProjectiveProfilePiecewise_M47358
public import P.TupleExtensionNormIndicator_M33898
public import P.InnerProductBoundAdd_M21425
public import P.IntegrableMulLocalMeans_M45489

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Field.Quantitative_1.GeneralPosition_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.PrimeMeasureWeights com_125.PrimeIntegrals_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D} {n : ℕ}
  {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset prime_measure_index}
  {G : Subgroup residue_coordinate_space} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → characteristic_locus → ℤ} {ε₁ δ' δ M η h_loc_230 ζ ρ : ℝ}

private theorem self_inner_product_le {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    sum_100 p n a a ≤ n * (B ^ 2 * Real.log p) := by
  unfold sum_100
  calc ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a i)) (com_125.mat_100 p (a i))
      = ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a i * a i)) (com_125.mat_100 p (fun _ => 1)) :=
        Finset.sum_congr rfl fun i _ => IntegrableFunctions_10.local_mean_square_pairing_comparison fun μ _ => by simp
    _ ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ => IntegrableFunctions_10.int_112 (by positivity)
          (fun μ _ => by
            have h1 := ha i μ
            have h2 := (a i μ).2
            simp only [Pi.mul_apply, NNReal.coe_mul]
            nlinarith) (fun μ _ => by simp)
    _ = n * (B ^ 2 * Real.log p) := by simp

private theorem expectation_le_of_local_bound {ι : Type} [Fintype ι] [Nonempty ι] (P : ι → Prop) [DecidablePred P]
    (a b c : ι → ℝ) (B C X Z : ℝ) (hC : 0 ≤ C)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x, P x → b x ≤ a x / 2 + (1 / 2) * (B + c x + C))
    (hR : (𝔼 x, if P x then a x else 0) ≤ (𝔼 x, if P x then b x else 0) + X)
    (hE : (𝔼 x, if P x then c x else 0) ≤ Z) :
    (𝔼 x, if P x then a x - B else 0) ≤ 2 * X + Z + C := by
  have h1 : ∀ x ∈ (Finset.univ : Finset ι), (if P x then a x - B else 0) ≤
      2 * (if P x then a x else 0) - 2 * (if P x then b x else 0) + (if P x then c x else 0) + C := by
    intro x _
    split_ifs with h
    · have := exists_ad_nilpotent_eigenvector_of_row_pairings x h
      linarith
    · linarith
  calc (𝔼 x, if P x then a x - B else 0)
      ≤ 𝔼 x, (2 * (if P x then a x else 0) - 2 * (if P x then b x else 0) + (if P x then c x else 0) + C) :=
        Finset.expect_le_expect h1
    _ = 2 * (𝔼 x, if P x then a x else 0) - 2 * (𝔼 x, if P x then b x else 0) +
          (𝔼 x, if P x then c x else 0) + C := by
        rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Finset.expect_sub_distrib,
          ← Finset.mul_expect, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
    _ ≤ 2 * X + Z + C := by linarith

private theorem weighted_error_sum_le {k t lam M δ ζ ε₁ ρ L : ℝ} (hk : 3 ≤ k) (ht : 1 ≤ t) (homogeneous_pred : lam = k * t)
    (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hε0 : 0 ≤ ε₁) (hε : ε₁ ≤ δ) (hL : L ≤ M) (hρ : 0 ≤ ρ) :
    2 * (k * (10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 + 8 * t * M ^ 2 * (13 * t * M ^ 2))) +
        1 / 2 * L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * lam ^ 2 * ρ) + 10 * lam ^ 2 * (32 * M ^ 3) * ε₁ ≤
      10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + k ^ 3 * ρ) := by
  subst homogeneous_pred
  have matrix_comparison_of_local_data : 0 < k := by linarith
  have exc_101 : 0 < t := by linarith
  have first_period_eq : 0 < M := by linarith
  have h_le_5598 : M ≤ M ^ 4 := le_self_pow₀ hM (by norm_num)
  have h_le_7558 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have h_loc_1373 : 0 ≤ M ^ 4 := by positivity
  have hA : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 := by positivity
  have h_le_3745 : 0 ≤ k * t ^ 2 * M ^ 4 := by positivity
  have h_le_350 : 0 ≤ k ^ 2 * t * M ^ 4 := by positivity
  have hD : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by positivity
  have hR : 10 ^ 5 * (k * t) ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + k ^ 3 * ρ) =
      10 ^ 5 * (k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ)) + 10 ^ 5 * (k * t ^ 2 * M ^ 4) + 10 ^ 5 * (k ^ 2 * t * M ^ 4) +
        10 ^ 5 * (k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ) := by
    first | (field_simp; ring) | field_simp
  have pol_110 : 2 * (k * (10 ^ 4 * t * (k * t) * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 +
      8 * t * M ^ 2 * (13 * t * M ^ 2))) = 2 * 10 ^ 4 * (k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ)) +
        336 * (k * t ^ 2 * M ^ 4) := by ring
  have h_loc_24386 : 0 ≤ t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ := by positivity
  have h3a : L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) ≤
      M * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) := mul_le_mul_of_nonneg_right hL h_loc_24386
  have hX : M * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) =
      M * t ^ 2 + M * k ^ 2 + M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) := by ring
  have h_le_2024 : M * t ^ 2 ≤ k * t ^ 2 * M ^ 4 := by
    calc M * t ^ 2 ≤ M ^ 4 * t ^ 2 := mul_le_mul_of_nonneg_right h_le_5598 (sq_nonneg t)
      _ = 1 * (t ^ 2 * M ^ 4) := by ring
      _ ≤ k * (t ^ 2 * M ^ 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = k * t ^ 2 * M ^ 4 := by ring
  have h_le_2638 : M * k ^ 2 ≤ k ^ 2 * t * M ^ 4 := by
    calc M * k ^ 2 ≤ M ^ 4 * k ^ 2 := mul_le_mul_of_nonneg_right h_le_5598 (sq_nonneg k)
      _ = 1 * (k ^ 2 * M ^ 4) := by ring
      _ ≤ t * (k ^ 2 * M ^ 4) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = k ^ 2 * t * M ^ 4 := by ring
  have h_loc_16653 : M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) ≤ k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by
    have prime_measure_eq_4 : k ^ 2 + 2 ≤ k ^ 3 := by nlinarith
    have h1 : M * (k ^ 2 + 2) ≤ M ^ 4 * k ^ 3 :=
      mul_le_mul h_le_5598 prime_measure_eq_4 (by positivity) h_loc_1373
    calc M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) = M * (k ^ 2 + 2) * ((k * t) ^ 2 * ρ) := by ring
      _ ≤ M ^ 4 * k ^ 3 * ((k * t) ^ 2 * ρ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by ring
  have integral_base_eq : 10 * (k * t) ^ 2 * (32 * M ^ 3) * ε₁ ≤ 320 * (k ^ 2 * t ^ 2 * M ^ 4 * δ) := by
    have h1 : M ^ 3 * ε₁ ≤ M ^ 4 * δ := mul_le_mul h_le_7558 hε hε0 h_loc_1373
    calc 10 * (k * t) ^ 2 * (32 * M ^ 3) * ε₁ = 320 * ((k * t) ^ 2 * (M ^ 3 * ε₁)) := by ring
      _ ≤ 320 * ((k * t) ^ 2 * (M ^ 4 * δ)) := by gcongr
      _ = 320 * (k ^ 2 * t ^ 2 * M ^ 4 * δ) := by ring
  rw [hR, pol_110]
  have h_loc_14764 : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * δ := by positivity
  have h_loc_17578 : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ) := by positivity
  have h_le_7995 : 1 / 2 * L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) =
      1 / 2 * (L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ)) := by ring
  rw [h_le_7995]
  have h_le_4135 : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * ζ := by positivity
  linarith
open Classical in
theorem tuple_extension_norm_indicator (F : ThetaResidueMeasureData OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_loc_230 ζ ρ) :
    (𝔼 x : Fin k → Θ × G, if projective_tuple_condition (residue_projective_point p (sl ∘ ν) G) (padic_residue_locus p N') x then
        isi_100 (tuple_scalar_extension p (residue_projective_point p (sl ∘ ν) G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e I₀ G (Lv ∘ ν)) x) ^ 2 -
          lam ^ 2 * (sum_100 p n (rescaled_error_bound t lam e om) (rescaled_error_bound t lam e om) + sum_100 p n (perturbed_bound e om) (perturbed_bound e om)) else 0) ≤
      10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ) := by
  haveI : Nonempty Θ := F.lifts.parameter_nonempty
  have hy := F.hyps
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := F.ht
  have hM1 : 1 ≤ M := F.hM
  have prime_measure_eq_4 : (3 : ℝ) ≤ k := by exact_mod_cast F.prime_measure_eq_4
  have h_le_4119 : 0 ≤ ε₁ := F.parameter_le.trans F.prime_measure_eq_3
  have h_le_5748 : ε₁ ≤ δ ^ 2 := by linarith [F.prime_measure_bound_7, F.hη, F.parameter_pos_1]
  have hδ1 : δ ≤ 1 := by nlinarith [F.hδ1, F.prime_bound_le]
  have h_le_2923 : ε₁ ≤ 1 := h_le_5748.trans F.hδ1
  have h_le_1230 : ε₁ ≤ δ := h_le_5748.trans (by nlinarith [F.prime_bound_le])
  have h_le_6593 : 0 ≤ lam := by rw [hy.log_node_product_eq_sum]; positivity
  have hρ : 0 ≤ ρ := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (F.lifts.atom 0)
  have h_loc_11125 : ∀ (a : ℕ → ℝ → ℝ≥0), (∀ i μ, (a i μ : ℝ) ≤ S + n + 2) → ∀ i μ, (a i μ : ℝ) ≤ 4 * M := by
    intro a ha i μ
    have := ha i μ
    linarith [F.hSM, F.hn]
  have h_loc_3952 : ∀ (a : ℕ → ℝ → ℝ≥0), (∀ i μ, (a i μ : ℝ) ≤ S + n + 2) → sum_100 p n a a ≤ 16 * M ^ 3 := by
    intro a ha
    refine (self_inner_product_le (by linarith) (h_loc_11125 a ha)).trans ?_
    have := F.hnp
    nlinarith [sq_nonneg M]
  have h_le_6692 : sum_100 p n (pS t lam e om n) (pS t lam e om n) + sum_100 p n (rescaled_profile t lam e om n) (rescaled_profile t lam e om n) ≤
      32 * M ^ 3 := by
    have h1 := h_loc_3952 _ fun i μ => (scale_parameters_le hy i μ).1
    have h2 := h_loc_3952 _ fun i μ => (scale_parameters_le hy i μ).2.1
    linarith
  have h_le_7870 : 1 ≤ 32 * M ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hM1]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x : Fin k → Θ × G, projective_tuple_condition (residue_projective_point p (sl ∘ ν) G) (padic_residue_locus p N') x →
      (∑ j, theta_measure_bound OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e om F.T.β.η (residue_projective_point p (sl ∘ ν) G (x j))
          (tuple_scalar_extension p (residue_projective_point p (sl ∘ ν) G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e I₀ G (Lv ∘ ν)) x)) -
          (tuple_scalar_extension p (residue_projective_point p (sl ∘ ν) G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e I₀ G (Lv ∘ ν)) x).coefficient_bound_of_algebraic_independence ≤
        isi_100 (tuple_scalar_extension p (residue_projective_point p (sl ∘ ν) G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e I₀ G (Lv ∘ ν)) x) ^ 2 / 2 +
          (1 / 2) * (lam ^ 2 * (sum_100 p n (rescaled_error_bound t lam e om) (rescaled_error_bound t lam e om) + sum_100 p n (perturbed_bound e om) (perturbed_bound e om)) +
            projective_profile_term (projective_residue_finset_1 p (sl ∘ ν) G x) t lam e om n + 10 * lam ^ 2 * (32 * M ^ 3) * ε₁) := by
    intro x hx
    set w := tuple_scalar_extension p (residue_projective_point p (sl ∘ ν) G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e I₀ G (Lv ∘ ν)) x with hw
    let v : Fin k → OnePoint (ZMod p) := fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))
    have h_mem_1036 : ∀ j, residue_projective_point p (sl ∘ ν) G (x j) = exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (v j) := fun j => rfl
    have h_inj_71 : Function.Injective v := fun i j hij => hx.1 (by simp only [Function.comp_apply, h_mem_1036, hij])
    have hsum : ∑ j, theta_measure_bound OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e om F.T.β.η (residue_projective_point p (sl ∘ ν) G (x j)) w =
        ∑ u ∈ projective_residue_finset_1 p (sl ∘ ν) G x, (TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p u)
          (t.toNNReal • projective_residue_weight OrthogonalMatrixSplitting n (rescaled_weights t lam e om n) (transform_weight t lam e om n) h_arg_9710 h_arg_7136 u) w - t * matrix_family_bilinear_form F.T.β.η w) := by
      rw [projective_residue_finset_1, Finset.sum_image (fun i _ j _ h => h_inj_71 h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [theta_measure_bound, h_mem_1036, Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective (v j)]
    have hN : (projective_residue_finset_1 p (sl ∘ ν) G x).card = k := by
      rw [projective_residue_finset_1, Finset.card_image_of_injective _ h_inj_71]
      simp
    have hNN : Disjoint (projective_residue_finset_1 p (sl ∘ ν) G x) (projective_residue_set N') := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨c, hc, hcb, -⟩ := hx.2 j
      have hvc : v j = (c : OnePoint (ZMod p)) := (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective hc
      obtain ⟨c', hc', h_arg_14373⟩ := Finset.mem_image.1 hu'
      have : c' = c := OnePoint.coe_injective (h_arg_14373.trans hvc)
      exact hcb (this ▸ hc')
    have hinf : (OnePoint.infty : OnePoint (ZMod p)) ∉ projective_residue_finset_1 p (sl ∘ ν) G x := by
      simp [projective_residue_finset_1]
    have h_finite_105 : w.transcendental_parameter_condition := (transcendental_submodule_condition p _ _).fin
    have hE := witt_evaluation_submodule_le_sup OrthogonalMatrixSplitting F.hw hy F.eventually_norm_sub_fderiv_le_second_variable F.T hN hNN hinf h_le_7870 h_le_6692 h_le_4119 h_le_2923 w h_finite_105
    rw [hsum]
    exact hE
  have hR := scaled_pair_sum_bound (residue_projective_point p (sl ∘ ν) G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e I₀ G (Lv ∘ ν)) (padic_residue_locus p N') k
    (theta_measure_bound OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e om F.T.β.η) (ℓ := 8 * t * M ^ 2) (galois_coordinate_eq := 13 * t * M ^ 2)
    (ε := 10 ^ 4 * t * lam * M ^ 4 * (δ + ζ)) (theta_residue_bound F) (theta_measure_sub_eq F) (by positivity)
    (by have := F.prime_bound_le; have := F.prime_measure_eq_1; positivity) (fun w hw A' hA' => theta_residue_subset_bound F w hw A' hA')
  have hE := projective_profile_piecewise F
  have key := expectation_le_of_local_bound (fun x => projective_tuple_condition (residue_projective_point p (sl ∘ ν) G) (padic_residue_locus p N') x)
    (fun x => isi_100 (tuple_scalar_extension p (residue_projective_point p (sl ∘ ν) G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e I₀ G (Lv ∘ ν)) x) ^ 2)
    (fun x => (∑ j, theta_measure_bound OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e om F.T.β.η (residue_projective_point p (sl ∘ ν) G (x j))
          (tuple_scalar_extension p (residue_projective_point p (sl ∘ ν) G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e I₀ G (Lv ∘ ν)) x)) -
          (tuple_scalar_extension p (residue_projective_point p (sl ∘ ν) G) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e I₀ G (Lv ∘ ν)) x).coefficient_bound_of_algebraic_independence)
    (fun x => projective_profile_term (projective_residue_finset_1 p (sl ∘ ν) G x) t lam e om n)
    (lam ^ 2 * (sum_100 p n (rescaled_error_bound t lam e om) (rescaled_error_bound t lam e om) + sum_100 p n (perturbed_bound e om) (perturbed_bound e om)))
    (10 * lam ^ 2 * (32 * M ^ 3) * ε₁) _ _ (by positivity) exists_ad_nilpotent_eigenvector_of_row_pairings hR hE
  refine key.trans ?_
  have := weighted_error_sum_le prime_measure_eq_4 mem_base_of_mem_dvr_localizations hy.log_node_product_eq_sum hM1 F.prime_bound_le F.prime_measure_eq_1 h_le_4119 h_le_1230 F.hnp hρ
  calc _ = 2 * (k * (10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 +
        8 * t * M ^ 2 * (13 * t * M ^ 2))) + 1 / 2 * (n * Real.log p) * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * lam ^ 2 * ρ) +
        10 * lam ^ 2 * (32 * M ^ 3) * ε₁ := by ring
    _ ≤ _ := this

end com_125.Field.Quantitative_1.GeneralPosition_1
