module
public import P.FoldEqFilterOfZero_M82388
public import P.FiniteWeightedFiberBound_M12591
public import P.FiniteUnionLeSum_M19182
public import P.UniformizationCoord_M01095
public import P.SiegelUniformizationUnit_M46797
public import P.UniformizationCompBijective_M39734
public import P.ExistsMaximalIdealOfValuation_M27479
public import P.ExistsDerivationOverAlgebraicExtension_M42796

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.AdelicIntegration.ArithmeticMeasure_11
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

namespace PlaceMeasure_6

theorem logarithmic_error_estimate {d extension_set_of_finset G e : ℝ} (hd : 1 ≤ d) (h_le_3399 : d ≤ G) (hc1 : 1 ≤ extension_set_of_finset) (combine_polynomial_atlases : extension_set_of_finset ≤ G) (hG : 100 ≤ G)
    (he : 0 < e) (he1 : e ≤ 1) :
    d * (8 * (d * (G + 2)) * d ^ 3 * (d * G + extension_set_of_finset * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e))) /
      e ^ 3 ≤ (G / e) ^ 20 := by
  have hne_106 : 0 < G := by linarith
  have has_matrix_derivative_at_ratio : 0 < d := by linarith
  have hS0 : 0 < d * (G + 2) := by positivity
  have hS : d * (G + 2) ≤ 2 * G ^ 2 := by nlinarith
  have hx0 : 0 < 2 * (d * (G + 2)) / e := by positivity
  have hx1 : 1 ≤ 2 * (d * (G + 2)) / e := by
    rw [le_div_iff₀ he]; nlinarith
  have hle_124 : 0 ≤ Real.log (2 * (d * (G + 2)) / e) := Real.log_nonneg hx1
  have exh_100 : Real.log (2 * (d * (G + 2)) / e) ≤ 4 * G ^ 2 / e := by
    have h1 := Real.log_le_sub_one_of_pos hx0
    have h2 : 2 * (d * (G + 2)) / e ≤ 4 * G ^ 2 / e := by
      apply div_le_div_of_nonneg_right _ he.le; linarith
    linarith
  have h_le_5658 : G * G ≤ G ^ 6 := by
    calc G * G = G ^ 2 := by ring
      _ ≤ G ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have intermediate_field_integrality_33 : G ^ 6 ≤ G ^ 6 / e := le_div_self (by positivity) he he1
  have hI0 : 0 ≤ d * G + extension_set_of_finset * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) := by
    have : 0 ≤ extension_set_of_finset * d * (d * (G + 2)) := by positivity
    have := mul_nonneg this hle_124
    nlinarith
  have hI : d * G + extension_set_of_finset * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) ≤ 9 * G ^ 6 / e := by
    have h1 : extension_set_of_finset * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) ≤
        G * G * (2 * G ^ 2) * (4 * G ^ 2 / e) := by
      apply mul_le_mul _ exh_100 hle_124 (by positivity)
      apply mul_le_mul _ hS hS0.le (by positivity)
      exact mul_le_mul combine_polynomial_atlases h_le_3399 has_matrix_derivative_at_ratio.le (by linarith)
    have h2 : G * G * (2 * G ^ 2) * (4 * G ^ 2 / e) = 8 * (G ^ 6 / e) := by ring
    have h3 : d * G ≤ G * G := mul_le_mul_of_nonneg_right h_le_3399 hne_106.le
    have h4 : 9 * G ^ 6 / e = 9 * (G ^ 6 / e) := by ring
    rw [h4]; linarith
  have hA : d * (8 * (d * (G + 2)) * d ^ 3 *
      (d * G + extension_set_of_finset * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e))) ≤
      G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) := by
    apply mul_le_mul h_le_3399 _ (by positivity) hne_106.le
    apply mul_le_mul _ hI hI0 (by positivity)
    apply mul_le_mul _ (pow_le_pow_left₀ has_matrix_derivative_at_ratio.le h_le_3399 3) (by positivity) (by positivity)
    linarith
  have hB : G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) / e ^ 3 = 144 * G ^ 12 / e ^ 4 := by
    field_simp; ring
  have h_loc_13987 : (144 : ℝ) ≤ G ^ 8 := by
    calc (144 : ℝ) ≤ 100 ^ 8 := by norm_num
      _ ≤ G ^ 8 := pow_le_pow_left₀ (by norm_num) hG 8
  have hC : 144 * G ^ 12 ≤ G ^ 20 := by
    calc 144 * G ^ 12 ≤ G ^ 8 * G ^ 12 := mul_le_mul_of_nonneg_right h_loc_13987 (by positivity)
      _ = G ^ 20 := by ring
  have h_le_8048 : e ^ 20 ≤ e ^ 4 := pow_le_pow_of_le_one he.le he1 (by norm_num)
  calc _ ≤ G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) / e ^ 3 :=
        div_le_div_of_nonneg_right hA (by positivity)
    _ = 144 * G ^ 12 / e ^ 4 := hB
    _ ≤ G ^ 20 / e ^ 4 := div_le_div_of_nonneg_right hC (by positivity)
    _ ≤ G ^ 20 / e ^ 20 := div_le_div_of_nonneg_left (by positivity) (by positivity) h_le_8048
    _ = (G / e) ^ 20 := (div_pow G e 20).symm

theorem nonnegative_family_bound_zero_1 (n : ℕ) : nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem cone_zero_of_uniformization (wei_121 : com_125.FlatUltrafilterModel) (P : Nat.Primes) (n : ℕ) {E : characteristic_locus → ZMod ((P : ℕ) ^ n)}
    (hE : siegel_uniformization_1 E) : wei_121.con_100 P n 0 E = 0 := by
  unfold com_125.FlatUltrafilterModel.con_100
  split_ifs with h7
  · have h := com_125.Cone.sum_filtration_increments_smul (wei_121.sys P h7) (nonnegative_family_bound_zero_1 n) 0 hE
    rw [zero_smul] at h
    rw [h, Core.map_nnreal_smul]
    exact MetricCone.zero_smul' _
  · rfl

theorem finset_sum_character_zero_1 {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} (s : Finset σ) :
    prime_power_fiber_scaling_finset_sum s (fun _ => (0 : X)) = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, ih, box_zero_eq_top]

theorem finset_sum_character_empty {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} (u : σ → X) :
    prime_power_fiber_scaling_finset_sum (∅ : Finset σ) u = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  simp

end PlaceMeasure_6

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

open Classical in
theorem invariant_approximation_reindex {sc : RationalUltrascale} {ν : Type} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (reindex_coefficients : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ reindex_coefficients, a i = 0)
    (J : ∀ i : reindex_coefficients, w.InvariantPairApproximation sc i.1.2 (Alg_100 i.1.1) (a i.1)) (hc : w.extension_set_of_finset ≤ sc.T) (γ : ν)
    {X : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} (hX : siegel_uniformization_1 X) :
    ∃ P ∈ sc.ω.S, ∃ E : (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (fun o τ' => E τ' o) ∧
      |isi_100 (w.invariant_pair_sum reindex_coefficients J γ X) - isi_100 (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun τ' => (γ, τ') ∈ reindex_coefficients)
        fun τ' => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (γ, τ')) (E τ'))| ≤
        100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
  have he0 := sc.ramification_index_pos
  have h_loc_22210 := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have h_loc_15115 : 0 ≤ 100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T :=
    mul_nonneg (mul_nonneg (by positivity) he0.le) adj_101.le
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
  by_cases eva_108 : ∃ τ₀, (γ, τ₀) ∈ reindex_coefficients
  swap
  · push_neg at eva_108
    obtain ⟨inverse_matrix_relations, -, -, h_loc_1940, -⟩ := finsupp_dual_coordinate_relation ((L ≃ₐ[ℚ] L) → ZMod ((P₀ : ℕ) ^ sc.n)) ∅
    refine ⟨P₀, hP₀, fun τ' o => inverse_matrix_relations o τ', h_loc_1940, ?_⟩
    have h1 : w.invariant_pair_sum reindex_coefficients J γ X = 0 := by
      unfold FlatUltrafilterModel.invariant_pair_sum
      rw [show (fun τ' => if h : (γ, τ') ∈ reindex_coefficients then (J ⟨(γ, τ'), h⟩).Y X else 0) = fun _ => 0 from
        funext fun τ' => dif_neg (eva_108 τ')]
      exact PlaceMeasure_6.finset_sum_character_zero_1 _
    have h2 : (Finset.univ.filter fun τ' => (γ, τ') ∈ reindex_coefficients) = ∅ := by
      ext τ'; simp [eva_108 τ']
    rw [h1, h2, PlaceMeasure_6.finset_sum_character_empty]
    simpa [isi_100] using h_loc_15115
  obtain ⟨τ₀, h₀⟩ := eva_108
  have hω : w.GeneratedFunctionAlgebra sc.ω := (J ⟨(γ, τ₀), h₀⟩).generated_algebra_of_ideal_bounds
  have h_le_2458 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, w.card_eq_finrank_1]; exact IsGalois.card_aut_eq_finrank ℚ L
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have h_loc_6344 : sc.e * sc.T ≤ 1 := by
    have := sc.linear_count_le_log_cube; rw [le_div_iff₀ adj_101] at this; linarith
  have he1 : sc.e ≤ 1 / 100 := by nlinarith
  have h_loc_5913 := sc.cubic_splitting_bound
  have h_le_697 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ adj_101]; nlinarith
    have h2 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_eq_1
      _ ≤ sc.e / sc.T := pow_le_of_le_one h2 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := h1
  have h_le_5311 : (2 : ℝ) ≤ sc.Y := by
    have h := (sc.exists_computable_growth_exponent P₀ hP₀).2
    have h2 : (2 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast P₀.2.two_le
    linarith
  have h_loc_13118 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have h_loc_11213 := (J ⟨(γ, τ₀), h₀⟩).hat
  have h_loc_3603 := (J ⟨(γ, τ₀), h₀⟩).measure_eq_1
  have tan_101 : (0 : ℝ) ≤ (Alg_100 γ : ℝ) := Nat.cast_nonneg _
  have h_le_6437 : (8 : ℝ) ≤ (Alg_100 γ : ℝ) := by
    have : 10 ≤ 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by nlinarith
    nlinarith
  have h_loc_5194 : 2 ≤ Real.log (Alg_100 γ : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h := Real.exp_one_lt_d9
    have h' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hde : (Fintype.card w.D : ℝ) * sc.e ≤ 1 / 2 := by
    have : (Fintype.card w.D : ℝ) * 2 ≤ sc.T := by nlinarith
    nlinarith
  let x : (L ≃ₐ[ℚ] L) → w.W.M.F := fun τ' => if h : (γ, τ') ∈ reindex_coefficients then (J ⟨(γ, τ'), h⟩).Y X else 0
  have mul_map_div_of_fixed : w.invariant_pair_sum reindex_coefficients J γ X = prime_power_fiber_scaling_finset_sum Finset.univ x := rfl
  have hne_106 : (0 : ℝ) ≤ sc.G := by linarith
  have hx0 : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x i).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro i _
    by_cases h : (γ, i) ∈ reindex_coefficients
    · simp only [x, dif_pos h]; exact FlatUltrafilterModel.EquivariantApproximation.mul_volume_ball_le_lintegral_of_circle_average w (J ⟨(γ, i), h⟩).toEquivariantApproximation hX
    · simp only [x, dif_neg h]; exact Mri_100.projection_eq_zero_of_galois
  have hxA : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), w.WeightedFiberEstimate (x i) sc.G sc.G sc.e := by
    intro i _
    by_cases h : (γ, i) ∈ reindex_coefficients
    · simp only [x, dif_pos h]; exact (J ⟨(γ, i), h⟩).approx X hX
    · simp only [x, dif_neg h]
      exact ⟨0, ArithmeticMeasure_6.mono ArithmeticMeasure_6.exists_bounded_local_ideal_expansion hne_106 hne_106, by simp; exact he0.le⟩
  have hΛ := PlaceMeasure_6.logarithmic_error_estimate exists_normalized_moment_derivative (hdc.trans (hc.trans h_loc_5913)) (exists_normalized_moment_derivative.trans hdc) (hc.trans h_loc_5913)
    (h_loc_22210.trans h_loc_5913) he0 (by linarith)
  obtain ⟨-, hcomm⟩ := w.finite_weighted_fiber_bound Finset.univ (N := Fintype.card w.D)
    (by rw [Finset.card_univ, h_le_2458]) w.one_le_card_domain x (fun _ => 1) sc.ω hω hx0 hxA (fun _ _ => le_rfl)
    (by linarith) hne_106 he0 (by linarith) he0 rfl (hΛ.trans sc.bound_trans_eq)
  have hn : ∀ τ' ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ reindex_coefficients), sc.ω.hol_101 sc.e fun P =>
      ∀ h : (γ, τ') ∈ reindex_coefficients, ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
        w.prime_power_lift_condition_1 P sc.n sc.τ E (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim τ') (X o)) →
          dist (w.dist_le_of_rare_residue_error P ((J ⟨(γ, τ'), h⟩).Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (γ, τ')) E) ≤ sc.e := by
    intro τ' hτ'
    have h := (Finset.mem_filter.1 hτ').2
    exact indexed_polynomial_family_parameter_condition.hol_101.mono _ ((J ⟨(γ, τ'), h⟩).names X hX) le_rfl fun P _ hP _ E hE => hP E hE
  have h_loc_15201 := sc.ω.holds_outside_small_exception_finset _ (fun _ => sc.e) _ hn
  have szp_100 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 _ h_loc_15201 hcomm
  have h_loc_8037 : ((Finset.univ.filter fun τ' => (γ, τ') ∈ reindex_coefficients).card : ℝ) ≤ Fintype.card w.D := by
    rw [← h_le_2458]; exact_mod_cast Finset.card_filter_le _ _
  have h_loc_13512 : ∑ h_arg_3846 ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ reindex_coefficients), sc.e + sc.e < 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right h_loc_8037 he0.le
    linarith
  obtain ⟨P, h_loc_14536, h_mem_1963, hPc⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists _ szp_100 h_loc_13512
  simp only [one_smul] at hPc
  have h_mem_1216 : P ∈ w.GermExpressionBound := hω (Finset.mem_coe.2 h_loc_14536)
  have h_loc_19448 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P h_loc_14536).2
  have h_loc_13359 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_19448 _
  have h_loc_4191 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ (Alg_100 γ : ℝ) / 10 := by nlinarith
  have hPQ : (P : ℕ) ^ sc.n ≤ Alg_100 γ := by
    have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ (Alg_100 γ : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have h_mem_1226 : (0 : ℝ) < (Alg_100 γ : ℝ) := by linarith
  have hlo_101 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (Alg_100 γ : ℝ) ≤ sc.τ := by
    rw [div_le_iff₀ h_mem_1226]; push_cast
    have h1 : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
      mul_le_mul_of_nonneg_left h_loc_13359 (by linarith)
    nlinarith
  obtain ⟨h_loc_18442, h_loc_13119⟩ := w.large_modulus_coordinate_estimate h_mem_1216 sc.n (q := fun _ : Unit => Alg_100 γ) (Alg_100 γ) hPQ (fun _ => le_rfl)
    (fun _ => X) (ResidueDistribution_8.siegel_uniformization_unit_1 hX)
  let E : (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n) := fun τ' => h_loc_18442 ((), τ')
  have hbij : Function.Bijective fun (g : Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) (τ' : L ≃ₐ[ℚ] L) =>
      g ((), τ') :=
    ⟨fun g₁ g₂ hg => funext fun i => congrFun hg i.2, fun g => ⟨fun i => g i.2, rfl⟩⟩
  have h_loc_22855 : siegel_uniformization_1 (fun o τ' => E τ' o) := by
    have h1 := h_loc_13119.1
    exact FiniteResidueSets.uniformization_comp_bijective (by convert h1) hbij
  have h_mem_1119 : ∀ τ', siegel_uniformization_1 (E τ') := by
    intro τ'
    have h1 := h_loc_13119.1
    exact (joint_iff_marginals_and_independence.1 (by convert h1)).1 ((), τ')
  have h_loc_16492 : ∀ τ', w.prime_power_lift_condition_1 P sc.n sc.τ (E τ') (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim τ') (X o)) := by
    intro τ'
    refine ⟨h_mem_1119 τ', ?_⟩
    have h := h_loc_13119.2 () τ'
    simp only [← w.conjugate_integer_family_eq_smul] at h
    exact h.trans hlo_101
  have h_loc_5629 : ∀ τ', dist (w.dist_le_of_rare_residue_error P (x τ')) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (γ, τ')) (E τ')) ≤ sc.e := by
    intro τ'
    by_cases h : (γ, τ') ∈ reindex_coefficients
    · simp only [x, dif_pos h]
      exact h_mem_1963 τ' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) h (E τ') (h_loc_16492 τ')
    · simp only [x, dif_neg h, w.ad_mul_vec_eq_zero_map, ha0 _ h]
      rw [PlaceMeasure_6.cone_zero_of_uniformization w.exists_derivation_over_algebraic_extension P sc.n (h_mem_1119 τ')]
      exact (le_of_eq (dist_self _)).trans he0.le
  have hsum : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => w.dist_le_of_rare_residue_error P (x τ'))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (γ, τ')) (E τ')) ≤ Fintype.card w.D * sc.e := by
    refine (dist_finset_sum_le_sum_dist_1 _ _ _).trans ?_
    calc _ ≤ ∑ h_arg_3846 : L ≃ₐ[ℚ] L, sc.e := Finset.sum_le_sum fun τ' _ => h_loc_5629 τ'
      _ = Fintype.card w.D * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_le_2458]
  have hst : ∀ α, nonnegative_function_family_bound sc.n (a (γ, α)) := by
    intro α
    by_cases h : (γ, α) ∈ reindex_coefficients
    · exact (J ⟨(γ, α), h⟩).concatenate_intervals
    · rw [ha0 _ h]; exact PlaceMeasure_6.nonnegative_family_bound_zero_1 sc.n
  have h_mem_816 : ∀ α, (∀ i ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ reindex_coefficients), id i ≠ α) → a (γ, α) = 0 := by
    intro α hα
    by_contra hne'
    refine hα α (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) rfl
    by_contra hl
    exact hne' (ha0 _ hl)
  have hcone : (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun τ' => (γ, τ') ∈ reindex_coefficients)
      fun τ' => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (γ, τ')) (E τ')) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (γ, τ')) (E τ') :=
    w.exists_derivation_over_algebraic_extension.uniformization_of_coordinate_family P sc.n (fun τ' => a (γ, τ')) hst E h_loc_22855 _ id (fun i _ j _ h => h) h_mem_816
  refine ⟨P, h_loc_14536, E, h_loc_22855, ?_⟩
  rw [hcone, mul_map_div_of_fixed, ← (w.projection_preserves_coordinate_and_size h_mem_1216 (prime_power_fiber_scaling_finset_sum Finset.univ x)).2]
  refine (polynomial_point_condition.abs_integral_test_sub_le_dist _ _).trans ?_
  refine (dist_triangle _ (prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => w.dist_le_of_rare_residue_error P (x τ')) _).trans ?_
  have hfin : 20 * (Fintype.card w.D : ℝ) * sc.e + sc.e + Fintype.card w.D * sc.e ≤
      100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
    rw [h_le_2458]
    have h1 : 0 ≤ (Fintype.card w.D : ℝ) * sc.e := by positivity
    nlinarith
  exact (add_le_add hPc hsum).trans hfin

theorem galois_reindexed_pair_approximation [DecidableEq (L ≃ₐ[ℚ] L)] {sc : RationalUltrascale} {ν : Type} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (reindex_coefficients : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ reindex_coefficients, a i = 0)
    (J : ∀ i : reindex_coefficients, w.InvariantPairApproximation sc i.1.2 (Alg_100 i.1.1) (a i.1)) (hc : w.extension_set_of_finset ≤ sc.T) (γ : ν)
    {X : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} (hX : siegel_uniformization_1 X) :
    ∃ P ∈ sc.ω.S, ∃ s : Finset (L ≃ₐ[ℚ] L), (∀ τ', τ' ∈ s ↔ (γ, τ') ∈ reindex_coefficients) ∧
      ∃ E : (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (fun o τ' => E τ' o) ∧
      |isi_100 (w.invariant_pair_sum reindex_coefficients J γ X) - isi_100 (prime_power_fiber_scaling_finset_sum s fun τ' => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (γ, τ')) (E τ'))| ≤
        100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
  obtain ⟨P, hP, E, hE, hb⟩ := invariant_approximation_reindex w reindex_coefficients ha0 J hc γ hX
  refine ⟨P, hP, _, ?_, E, by convert hE, hb⟩
  intro τ'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end com_125.Field.Quantitative_1.AdelicIntegration.ArithmeticMeasure_11
