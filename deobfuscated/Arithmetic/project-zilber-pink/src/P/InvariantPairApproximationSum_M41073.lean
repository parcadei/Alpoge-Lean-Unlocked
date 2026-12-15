module
public import P.InvariantSiegelFamily_M42020
public import P.FoldEqFilterOfZero_M82388
public import P.BoundedFoldrAdd_M94700
public import P.NonnegativeFamilyBoundZero_M48772

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.AdelicIntegration
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

private theorem invariant_pair_approximation_sum {sc : RationalUltrascale} {ν : Type} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (reindex_coefficients : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ reindex_coefficients, a i = 0)
    (J : ∀ i : reindex_coefficients, w.InvariantPairApproximation sc i.1.2 (Alg_100 i.1.1) (a i.1)) {P : Nat.Primes} (h_loc_14536 : P ∈ sc.ω.S) (γ : ν)
    (τ' : L ≃ₐ[ℚ] L) : profile_comparison sc.n (a (γ, τ')) (a (γ, τ')) ≤ sc.n * Real.log sc.Y := by
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.seven_le_mem P h_loc_14536
  have h_le_6454 : 1 ≤ sc.Y := by linarith [(sc.exists_computable_growth_exponent P h_loc_14536).2]
  by_cases h : (γ, τ') ∈ reindex_coefficients
  · have Ji := J ⟨(γ, τ'), h⟩
    have hs : ∀ m μ, a (γ, τ') m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
      ⟨(Ji.supp m μ h').1, by linarith [(Ji.supp m μ h').2, (sc.exists_computable_growth_exponent P h_loc_14536).1, (sc.exists_computable_growth_exponent P h_loc_14536).2]⟩
    exact profile_comparison_self_le_log Ji.concatenate_intervals.1 Ji.le_one h_le_6454 hs
  · rw [ha0 _ h]
    have : profile_comparison sc.n (0 : ℕ → ℝ → ℝ≥0) 0 = 0 := by simp [profile_comparison]
    rw [this]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_le_6454)

theorem combine_pair_approximations {sc : RationalUltrascale} {ν : Type} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (reindex_coefficients : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ reindex_coefficients, a i = 0)
    (J : ∀ i : reindex_coefficients, w.InvariantPairApproximation sc i.1.2 (Alg_100 i.1.1) (a i.1)) (hc : w.extension_set_of_finset ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} (hX : siegel_uniformization_1 X) :
    |isi_100 (w.invariant_pair_sum reindex_coefficients J γ X) ^ 2 - FlatUltrafilterModel.galois_profile_scale sc a γ| ≤ o := by
  classical
  obtain ⟨P, h_loc_14536, s, hs, E, hE, hd⟩ := ArithmeticMeasure_11.galois_reindexed_pair_approximation w reindex_coefficients ha0 J hc γ hX
  have h7 := sc.ω.seven_le_mem P h_loc_14536
  have hlo : sc.lo ≤ (P : ℝ) := (sc.exists_computable_growth_exponent P h_loc_14536).1
  have blo_104 : ∀ τ' ∈ s, (γ, τ') ∈ reindex_coefficients := fun τ' h => (hs τ').1 h
  have hcone := ArithmeticMeasure_11.uniform_residue_family_estimate_1 w P h7 s (a := fun τ' => a (γ, τ'))
    (fun τ' h => (J ⟨(γ, τ'), blo_104 τ' h⟩).concatenate_intervals) hE
  have extended_function_family : FlatUltrafilterModel.galois_profile_scale sc a γ = ∑ τ' ∈ s, profile_comparison sc.n (a (γ, τ')) (a (γ, τ')) := by
    unfold FlatUltrafilterModel.galois_profile_scale
    refine (Finset.sum_subset (Finset.subset_univ s) fun τ' _ h => ?_).symm
    rw [ha0 _ fun h' => h ((hs τ').2 h')]
    simp [profile_comparison]
  have nor_101 : isi_100 (prime_power_fiber_scaling_finset_sum s fun τ' => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (γ, τ')) (E τ')) ^ 2 = FlatUltrafilterModel.galois_profile_scale sc a γ := by
    rw [hcone, extended_function_family]
    refine Finset.sum_congr rfl fun τ' h => ?_
    have Ji := J ⟨(γ, τ'), blo_104 τ' h⟩
    exact inner_product_eq_profile_comparison w.exists_int_of_linear_tests hlo Ji.supp Ji.supp
  set c := isi_100 (prime_power_fiber_scaling_finset_sum s fun τ' => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (γ, τ')) (E τ')) with h_arg_12545
  set x := isi_100 (w.invariant_pair_sum reindex_coefficients J γ X)
  set D : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with hD
  have hD1 : 1 ≤ D := by
    rw [hD]; exact_mod_cast Fintype.card_pos
  have hT := sc.hundred_le_thirtieth_power
  have he := sc.ramification_index_pos
  have h_loc_6344 : sc.e * sc.T ≤ 1 := by
    have := mul_le_mul_of_nonneg_right sc.linear_count_le_log_cube (by linarith : (0 : ℝ) ≤ sc.T)
    rwa [div_mul_cancel₀ 1 (by linarith : sc.T ≠ 0)] at this
  have h_loc_1514 : FlatUltrafilterModel.galois_profile_scale sc a γ ≤ D * sc.T := by
    unfold FlatUltrafilterModel.galois_profile_scale
    calc ∑ τ', profile_comparison sc.n (a (γ, τ')) (a (γ, τ')) ≤ ∑ h_arg_3846 : L ≃ₐ[ℚ] L, sc.T :=
          Finset.sum_le_sum fun τ' _ => (invariant_pair_approximation_sum w reindex_coefficients ha0 J h_loc_14536 γ τ').trans sc.log_bound_eq
      _ = D * sc.T := by simp [hD]
  have hc0 : 0 ≤ c := matrix_norm_nonneg _
  have h_le_3750 : c ≤ D * sc.T := by
    have h1 : 1 ≤ D * sc.T := by nlinarith
    nlinarith [nor_101, h_loc_1514]
  have hx0 : 0 ≤ x := matrix_norm_nonneg _
  set δ := 100 * D * sc.e * sc.T with hδ
  have prime_bound_le : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 100 * D := by
    rw [hδ, mul_assoc (100 * D)]; nlinarith
  have hxc : x ≤ c + δ := by linarith [(abs_le.1 hd).2]
  have hsq : |x ^ 2 - c ^ 2| ≤ δ * (2 * c + δ) := by
    rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x + c)]
    exact mul_le_mul hd (by linarith) (by linarith) prime_bound_le
  rw [← nor_101]
  refine hsq.trans ?_
  have hk : 0 ≤ D ^ 2 * sc.e * sc.T := by positivity
  calc δ * (2 * c + δ) ≤ δ * (2 * (D * sc.T) + 100 * D) := by gcongr
    _ = 200 * (D ^ 2 * sc.e * sc.T ^ 2) + 10000 * (D ^ 2 * sc.e * sc.T) := by rw [hδ]; ring
    _ ≤ 1000 * D ^ 2 * sc.e * sc.T ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hT hk]
    _ ≤ o := ho

theorem finite_support_pair_approximation {sc : RationalUltrascale} {ν : Type} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (reindex_coefficients : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ reindex_coefficients, a i = 0)
    (J : ∀ i : reindex_coefficients, w.InvariantPairApproximation sc i.1.2 (Alg_100 i.1.1) (a i.1)) (hc : w.extension_set_of_finset ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} (hX : siegel_uniformization_1 X) (h_le_1058 : o ≤ 1) :
    isi_100 (w.invariant_pair_sum reindex_coefficients J γ X) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := by
  classical
  obtain ⟨P, h_loc_14536, -⟩ := ArithmeticMeasure_11.galois_reindexed_pair_approximation w reindex_coefficients ha0 J hc γ hX
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.seven_le_mem P h_loc_14536
  have h_le_6454 : 1 ≤ sc.Y := by linarith [(sc.exists_computable_growth_exponent P h_loc_14536).2]
  have hg := combine_pair_approximations w reindex_coefficients ha0 J hc ho γ hX
  have hk : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, w.card_eq_finrank_1]
  have val_151 : (1 : ℝ) ≤ Fintype.card w.D := by
    rw [← hk]; exact_mod_cast Fintype.card_pos
  have hnl : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_le_6454)
  have extended_function_family : FlatUltrafilterModel.galois_profile_scale sc a γ ≤ Fintype.card w.D * (sc.n * Real.log sc.Y) := by
    unfold FlatUltrafilterModel.galois_profile_scale
    calc ∑ τ', profile_comparison sc.n (a (γ, τ')) (a (γ, τ')) ≤ ∑ h_arg_3846 : L ≃ₐ[ℚ] L, (sc.n * Real.log sc.Y) :=
          Finset.sum_le_sum fun τ' _ => invariant_pair_approximation_sum w reindex_coefficients ha0 J h_loc_14536 γ τ'
      _ = Fintype.card w.D * (sc.n * Real.log sc.Y) := by simp [← hk]
  have h_le_515 : (Fintype.card w.D : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 := by nlinarith
  have := (abs_le.1 hg).2
  calc isi_100 (w.invariant_pair_sum reindex_coefficients J γ X) ^ 2 ≤ Fintype.card w.D * (sc.n * Real.log sc.Y) + 1 := by linarith
    _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * (sc.n * Real.log sc.Y) + 1 := by gcongr
    _ = 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := by ring

end com_125.Field.Quantitative_1.AdelicIntegration
