module

public import P.ConfigurationMapNormalization_M98452
public import P.SiegelUniformizationCoordinate_M48199
public import P.AdmissibleScaleOfLe_M09968
public import P.ProfileComparisonSelfLe_M45505

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PlaceMeasure_9
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}

theorem inner_product_eq_profile_comparison {p : ℕ} [Fact p.Prime] (hW : pri_102) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    com_125.Cone.sum_100 p n a b = profile_comparison n a b := by
  unfold com_125.Cone.sum_100 profile_comparison
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [local_profile_eq_self hW hlo (ha m), local_profile_eq_self hW hlo (hb m)]
  unfold Ari_102.Pri_101.pri_101
  refine integral_real_line_eq_mellin fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

open Classical in
theorem prime_power_family_weight_bound (w₀ : com_125.FlatUltrafilterModel) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ} {σ : Type} [Fintype σ]
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, nonnegative_function_family_bound n (A α)) (hB : ∀ α, nonnegative_function_family_bound n (B α))
    {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o α => E α o) :
    matrix_family_bilinear_form (w₀.homogeneous_mem_span_of_degree_gt P n A E) (w₀.homogeneous_mem_span_of_degree_gt P n B E) = ∑ α, com_125.Cone.sum_100 (P : ℕ) n (A α) (B α) := by
  have h_loc_6740 : ∀ C : σ → ℕ → ℝ → ℝ≥0, w₀.homogeneous_mem_span_of_degree_gt P n C E =
      (w₀.core P).exi_102 (com_125.Cone.homogeneous_mem_span_of_degree_gt (w₀.sys P hP) n C fun o α => E α o) := fun C => by
    unfold com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt com_125.Cone.homogeneous_mem_span_of_degree_gt
    simp only [com_125.FlatUltrafilterModel.con_100, dif_pos hP]
    exact (Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6.map_finset_sum_character_1 _ _ _ _).symm
  rw [h_loc_6740 A, h_loc_6740 B, ((w₀.core P).preserves_pairing_and_invariant _ _).1]
  exact com_125.Cone.bilinear_form_eq_sum (w₀.sys P hP) hA hB hE

theorem ultrascale_weighted_family_estimate {ν : Type} [Fintype ν] [DecidableEq ν] (rational_scale_1 : RationalUltrascale) (h_loc_6340 : w.extension_set_of_finset ≤ rational_scale_1.T) (hIn : w.GeneratedFunctionAlgebra rational_scale_1.ω)
    {A A' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : ∀ i, nonnegative_function_family_bound rational_scale_1.n (A i)) (hA' : ∀ i, nonnegative_function_family_bound rational_scale_1.n (A' i))
    (hsA : ∀ i k μ, A i k μ ≠ 0 → 1 < μ ∧ μ < rational_scale_1.lo) (h_loc_22752 : ∀ i k μ, A' i k μ ≠ 0 → 1 < μ ∧ μ < rational_scale_1.lo)
    {V : ν → characteristic_locus → 𝓞 L} {x x' : w.W.M.F} (hx : w.galois_approximation_condition rational_scale_1 A V x) (hx' : w.galois_approximation_condition rational_scale_1 A' V x')
    (exists_uniform_witt_lifts : ∀ P ∈ rational_scale_1.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ rational_scale_1.n), w.prime_power_approximation_1 P rational_scale_1.n rational_scale_1.τ E V) :
    0 ≤ ∑ i, profile_comparison rational_scale_1.n (A i) (A i) ∧ 0 ≤ ∑ i, profile_comparison rational_scale_1.n (A' i) (A' i) ∧
    |isi_100 x - √(∑ i, profile_comparison rational_scale_1.n (A i) (A i))| ≤ rational_scale_1.e ∧
    |isi_100 x' - √(∑ i, profile_comparison rational_scale_1.n (A' i) (A' i))| ≤ rational_scale_1.e ∧
    0 ≤ ∑ i, (profile_comparison rational_scale_1.n (A i) (A i) + profile_comparison rational_scale_1.n (A' i) (A' i) - 2 * profile_comparison rational_scale_1.n (A i) (A' i)) ∧
    |dist x x' - √(∑ i, (profile_comparison rational_scale_1.n (A i) (A i) + profile_comparison rational_scale_1.n (A' i) (A' i) -
      2 * profile_comparison rational_scale_1.n (A i) (A' i)))| ≤ 15 * rational_scale_1.e := by
  classical
  set is_double_indexing := ∑ i, profile_comparison rational_scale_1.n (A i) (A i) with h_mem_1609
  set mul_pair_matrix_eq_mul_single := ∑ i, profile_comparison rational_scale_1.n (A' i) (A' i) with hNB
  set bounded_power_series_subring := ∑ i, (profile_comparison rational_scale_1.n (A i) (A i) + profile_comparison rational_scale_1.n (A' i) (A' i) -
      2 * profile_comparison rational_scale_1.n (A i) (A' i)) with h_mem_2232
  have he := rational_scale_1.ramification_index_pos
  have exists_iterate_stable_prime_subset : ∀ P ∈ rational_scale_1.ω.S, ∀ E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ rational_scale_1.n), w.prime_power_approximation_1 P rational_scale_1.n rational_scale_1.τ E V →
      isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A E) = √is_double_indexing ∧ isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A' E) = √mul_pair_matrix_eq_mul_single ∧
      dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A E) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A' E) = √bounded_power_series_subring ∧ 0 ≤ is_double_indexing ∧ 0 ≤ mul_pair_matrix_eq_mul_single ∧ 0 ≤ bounded_power_series_subring := by
    intro P hP E hE
    have h7 := rational_scale_1.ω.seven_le_mem P hP
    have hlo : rational_scale_1.lo ≤ (P : ℝ) := (rational_scale_1.exists_computable_growth_exponent P hP).1
    have g : ∀ (C C' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, nonnegative_function_family_bound rational_scale_1.n (C i)) → (∀ i, nonnegative_function_family_bound rational_scale_1.n (C' i)) →
        (∀ i k μ, C i k μ ≠ 0 → 1 < μ ∧ μ < rational_scale_1.lo) → (∀ i k μ, C' i k μ ≠ 0 → 1 < μ ∧ μ < rational_scale_1.lo) →
        matrix_family_bilinear_form (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n C E) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n C' E) = ∑ i, profile_comparison rational_scale_1.n (C i) (C' i) := by
      intro C C' hC hC' hsC h_arg_7933
      rw [prime_power_family_weight_bound w.exists_derivation_over_algebraic_extension h7 hC hC' (by convert hE.1)]
      exact Finset.sum_congr rfl fun i _ => inner_product_eq_profile_comparison w.exists_int_of_linear_tests hlo (hsC i) (h_arg_7933 i)
    have g1 := g A A hA hA hsA hsA
    have g2 := g A' A' hA' hA' h_loc_22752 h_loc_22752
    have lift_compatibility_of_intertwining := g A A' hA hA' hsA h_loc_22752
    rw [pairing_self_eq_norm_sq, ← h_mem_1609] at g1
    rw [pairing_self_eq_norm_sq, ← hNB] at g2
    have h_ne_zero_411 : 0 ≤ is_double_indexing := g1 ▸ sq_nonneg _
    have h_le_5380 : 0 ≤ mul_pair_matrix_eq_mul_single := g2 ▸ sq_nonneg _
    have has_deriv_at_linear_mul_difference : dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A E) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A' E) ^ 2 = bounded_power_series_subring := by
      have hip : matrix_family_bilinear_form (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A E) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A' E) =
          (isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A E) ^ 2 + isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A' E) ^ 2 -
            dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A E) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A' E) ^ 2) / 2 := rfl
      rw [h_mem_2232, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← h_mem_1609, ← hNB, ← lift_compatibility_of_intertwining, ← g1, ← g2,
        hip]
      ring
    have h_le_7846 : 0 ≤ bounded_power_series_subring := has_deriv_at_linear_mul_difference ▸ sq_nonneg _
    refine ⟨?_, ?_, ?_, h_ne_zero_411, h_le_5380, h_le_7846⟩
    · rw [← g1, Real.sqrt_sq (matrix_norm_nonneg _)]
    · rw [← g2, Real.sqrt_sq (matrix_norm_nonneg _)]
    · rw [← has_deriv_at_linear_mul_difference, Real.sqrt_sq dist_nonneg]
  obtain ⟨-, hAx, h_le_69⟩ := hx
  obtain ⟨-, h_loc_1218, h_arg_8561⟩ := hx'
  have hM2 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 rational_scale_1.ω h_le_69 h_arg_8561
  obtain ⟨P0, hP0, h_ne_zero_368, h_loc_2149⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists rational_scale_1.ω hM2 (by norm_num)
  obtain ⟨inverse_matrix_relations, h_loc_1940⟩ := exists_uniform_witt_lifts P0 hP0
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, h_ne_zero_411, h_le_5380, h_le_7846⟩ := exists_iterate_stable_prime_subset P0 hP0 inverse_matrix_relations h_loc_1940
  have d1 : dist (w.dist_le_of_rare_residue_error P0 x) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P0 rational_scale_1.n A inverse_matrix_relations) ≤ rational_scale_1.e := h_ne_zero_368 inverse_matrix_relations h_loc_1940
  have d2 : dist (w.dist_le_of_rare_residue_error P0 x') (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P0 rational_scale_1.n A' inverse_matrix_relations) ≤ rational_scale_1.e := h_loc_2149 inverse_matrix_relations h_loc_1940
  have hSp : P0 ∈ w.GermExpressionBound := hIn hP0
  have r1 : isi_100 (w.dist_le_of_rare_residue_error P0 x) = isi_100 x := (w.projection_preserves_coordinate_and_size hSp x).2
  have r2 : isi_100 (w.dist_le_of_rare_residue_error P0 x') = isi_100 x' := (w.projection_preserves_coordinate_and_size hSp x').2
  refine ⟨h_ne_zero_411, h_le_5380, ?_, ?_, h_le_7846, ?_⟩
  · rw [← r1, ← n1]
    exact (abs_dist_sub_le _ _ 0).trans d1
  · rw [← r2, ← power_growth_estimate_of_le_pow]
    exact (abs_dist_sub_le _ _ 0).trans d2
  · rw [abs_le]
    constructor
    ·
      have h_loc_10644 := w.residue_measure_estimate P0 x x'
      have t : dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P0 rational_scale_1.n A inverse_matrix_relations) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P0 rational_scale_1.n A' inverse_matrix_relations) ≤
          dist (w.dist_le_of_rare_residue_error P0 x) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P0 rational_scale_1.n A inverse_matrix_relations) + dist (w.dist_le_of_rare_residue_error P0 x) (w.dist_le_of_rare_residue_error P0 x') +
            dist (w.dist_le_of_rare_residue_error P0 x') (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P0 rational_scale_1.n A' inverse_matrix_relations) := by
        have := dist_triangle4 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P0 rational_scale_1.n A inverse_matrix_relations) (w.dist_le_of_rare_residue_error P0 x) (w.dist_le_of_rare_residue_error P0 x') (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P0 rational_scale_1.n A' inverse_matrix_relations)
        rw [dist_comm (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P0 rational_scale_1.n A inverse_matrix_relations) (w.dist_le_of_rare_residue_error P0 x)] at this
        exact this
      rw [polynomial_bound_by_sixth_power] at t
      linarith
    ·
      have hM : rational_scale_1.ω.hol_101 (1 / 10 + 1 / 10) fun P => dist (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P x') ≤ √bounded_power_series_subring + 2 * rational_scale_1.e := by
        refine indexed_polynomial_family_parameter_condition.hol_101.mono rational_scale_1.ω hM2 le_rfl fun P hP hPQ => ?_
        obtain ⟨E, hE⟩ := exists_uniform_witt_lifts P hP
        obtain ⟨-, -, ad_cube_apply_eq_ad_apply, -⟩ := exists_iterate_stable_prime_subset P hP E hE
        have e1 : dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A E) ≤ rational_scale_1.e := hPQ.1 E hE
        have e2 : dist (w.dist_le_of_rare_residue_error P x') (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A' E) ≤ rational_scale_1.e := hPQ.2 E hE
        have h_loc_9570 : dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A' E) (w.dist_le_of_rare_residue_error P x') ≤ rational_scale_1.e := (dist_comm _ _).trans_le e2
        calc dist (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P x')
            ≤ dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A E) +
                dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A E) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A' E) +
                dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P rational_scale_1.n A' E) (w.dist_le_of_rare_residue_error P x') := dist_triangle4 _ _ _ _
          _ ≤ rational_scale_1.e + √bounded_power_series_subring + rational_scale_1.e := add_le_add (add_le_add e1 ad_cube_apply_eq_ad_apply.le) h_loc_9570
          _ = √bounded_power_series_subring + 2 * rational_scale_1.e := by ring
      have := w.dist_le_of_residue_dist_le rational_scale_1 hAx h_loc_1218 hIn h_loc_6340 (by norm_num) hM
      linarith

theorem sum_unit_prod_galois (f : (L ≃ₐ[ℚ] L) → ℝ) : ∑ i : Unit × (L ≃ₐ[ℚ] L), f i.2 = ∑ τ, f τ := by
  rw [Fintype.sum_prod_type]
  simp

theorem card_aut_eq_card_places (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.card_eq_finrank_1, ← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem exists_supported_pairing_bound {m : ℕ} {a : galois_weight_type L} (nor_101 : 2 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) :
    (∀ τ, nonnegative_function_family_bound m (a τ)) ∧ (∀ τ k μ, a τ k μ ≠ 0 → 1 < μ ∧ μ < sc.lo) ∧
      galois_weight_pairing_2 m a a ≤ Fintype.card w.D * sc.T := by
  obtain ⟨-, hmn, g, ⟨⟨-, hW⟩, -⟩, -, h_mem_1067⟩ := ha
  have hTY : sc.T ≤ sc.Y := com_125.LogarithmicSums_1.admissible_scale_le hW (by omega)
  obtain ⟨hK1, hK, h_loc_22088, hlo, -⟩ := hW
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_mem_2083 : (1 : ℝ) < g.β * sc.T := by nlinarith
  have hlt : g.β * sc.T < sc.lo := by
    have h2 : g.β * sc.T < (g.β * sc.T) ^ 2 := by nlinarith
    exact h2.trans_le ((pow_le_pow_right₀ h_mem_2083.le nor_101).trans hlo)
  refine ⟨fun τ => (h_mem_1067 τ).1, fun τ => com_125.LogarithmicSums_1.support_inside_scale_interval (h_mem_1067 τ).2.1 h_le_1699 hK hlt, ?_⟩
  have h_loc_12435 : (g.K : ℝ) * g.η ≤ Real.log sc.T := by
    rw [← Real.log_exp ((g.K : ℝ) * g.η)]
    exact Real.log_le_log (Real.exp_pos _) hK
  have h_loc_3706 : 0 ≤ Real.log sc.Y := Real.log_nonneg (by linarith)
  have h_le_4108 : (m : ℝ) * ((g.K : ℝ) * g.η) ≤ sc.T := by
    calc (m : ℝ) * ((g.K : ℝ) * g.η) ≤ (m : ℝ) * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (h_loc_12435.trans (Real.log_le_log (by linarith) hTY)) (Nat.cast_nonneg _)
      _ ≤ (sc.n : ℝ) * Real.log sc.Y := mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) h_loc_3706
      _ ≤ sc.T := sc.log_bound_eq
  unfold galois_weight_pairing_2
  calc ∑ τ, profile_comparison m (a τ) (a τ) ≤ ∑ h_arg_5252 : L ≃ₐ[ℚ] L, sc.T := Finset.sum_le_sum fun τ _ =>
        (com_125.profile_comparison_self_le_2 (h_mem_1067 τ).2.1 (h_mem_1067 τ).2.2 (h_mem_1067 τ).1.1).trans h_le_4108
    _ = Fintype.card w.D * sc.T := by rw [Finset.sum_const, Finset.card_univ, card_aut_eq_card_places w, nsmul_eq_mul]

theorem prime_specialization_of_uniformizer (R : EquivariantArithmeticFamily w sc c B) {m q : ℕ} [NeZero q] {a a' : galois_weight_type L} (hc : 1 ≤ c) (nor_101 : 2 ≤ c)
    (ha : SublatticeShiftAndTailConditions w sc c B m a) (ha' : SublatticeShiftAndTailConditions w sc c B m a') (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    0 ≤ galois_weight_pairing_2 m a a ∧ galois_weight_pairing_2 m a a ≤ Fintype.card w.D * sc.T ∧ 0 ≤ galois_weight_pairing_2 m a' a' ∧
      galois_weight_pairing_2 m a' a' ≤ Fintype.card w.D * sc.T ∧
      |isi_100 (R.pow_100 a q X) - √(galois_weight_pairing_2 m a a)| ≤ sc.e ∧ |isi_100 (R.pow_100 a' q X) - √(galois_weight_pairing_2 m a' a')| ≤ sc.e ∧
      0 ≤ galois_weight_pairing_1 m a a' ∧ |dist (R.pow_100 a q X) (R.pow_100 a' q X) - √(galois_weight_pairing_1 m a a')| ≤ 15 * sc.e := by
  obtain ⟨h_loc_6340, hIn, hn⟩ := ArithmeticVolume_6.configuration_map_normalization ha
  obtain ⟨hst, commuting_matrix_polynomial_relation, hg⟩ := exists_supported_pairing_bound nor_101 ha
  obtain ⟨hst', h_loc_15016, hg'⟩ := exists_supported_pairing_bound nor_101 ha'
  have hx := ArithmeticVolume_6.depth_approximation_condition R ha hq hX
  have hx' := ArithmeticVolume_6.depth_approximation_condition R ha' hq hX
  have exists_uniform_witt_lifts : ∀ P ∈ (RationalUltrascale.depth sc m).ω.S, ∃ E : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ (RationalUltrascale.depth sc m).n),
      w.prime_power_approximation_1 P (RationalUltrascale.depth sc m).n (RationalUltrascale.depth sc m).τ E (fun _ => w.conjugate_integer_family 1 X) := by
    intro P hP
    have h := ArithmeticVolume_6.residue_value_ne_base hc ha hq hX P hP
    rw [← hn] at h
    obtain ⟨E, number_field_polynomial_4, double_block_equiv_1⟩ := h
    exact ⟨E, number_field_polynomial_4, fun α τ' => (double_block_equiv_1 α τ').trans (show sc.τ / 4 ≤ sc.τ by linarith [sc.tau_pos])⟩
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), nonnegative_function_family_bound (RationalUltrascale.depth sc m).n (a i.2) := fun i => by rw [hn]; exact hst i.2
  have hA' : ∀ i : Unit × (L ≃ₐ[ℚ] L), nonnegative_function_family_bound (RationalUltrascale.depth sc m).n (a' i.2) := fun i => by rw [hn]; exact hst' i.2
  obtain ⟨h1, h2, h3, h4, h5, abv_100⟩ := ultrascale_weighted_family_estimate (RationalUltrascale.depth sc m) h_loc_6340 hIn hA hA' (fun i => commuting_matrix_polynomial_relation i.2)
    (fun i => h_loc_15016 i.2) hx hx' exists_uniform_witt_lifts
  have eA : ∑ i : Unit × (L ≃ₐ[ℚ] L), profile_comparison (RationalUltrascale.depth sc m).n (a i.2) (a i.2) = galois_weight_pairing_2 m a a := by
    rw [hn, sum_unit_prod_galois (fun τ => profile_comparison m (a τ) (a τ))]; rfl
  have iterate_le_growth_bound : ∑ i : Unit × (L ≃ₐ[ℚ] L), profile_comparison (RationalUltrascale.depth sc m).n (a' i.2) (a' i.2) = galois_weight_pairing_2 m a' a' := by
    rw [hn, sum_unit_prod_galois (fun τ => profile_comparison m (a' τ) (a' τ))]; rfl
  have lie_derivation_defects : ∑ i : Unit × (L ≃ₐ[ℚ] L), (profile_comparison (RationalUltrascale.depth sc m).n (a i.2) (a i.2) +
      profile_comparison (RationalUltrascale.depth sc m).n (a' i.2) (a' i.2) - 2 * profile_comparison (RationalUltrascale.depth sc m).n (a i.2) (a' i.2)) =
      galois_weight_pairing_1 m a a' := by
    rw [hn, sum_unit_prod_galois (fun τ => profile_comparison m (a τ) (a τ) + profile_comparison m (a' τ) (a' τ) -
      2 * profile_comparison m (a τ) (a' τ))]
    unfold galois_weight_pairing_1 galois_weight_pairing_2
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [eA] at h1 h3
  rw [iterate_le_growth_bound] at h2 h4
  rw [lie_derivation_defects] at h5 abv_100
  exact ⟨h1, hg, h2, hg', h3, h4, h5, abv_100⟩

theorem sq_sub_le_of_sqrt_error {u N e T : ℝ} (hu : 0 ≤ u) (h : |u - √N| ≤ e) (hN : 0 ≤ N) (h_loc_17465 : N ≤ T ^ 2 / 4) (he : 0 ≤ e)
    (he1 : e ≤ 1) (hT : 100 ≤ T) : |u ^ 2 - N| ≤ e * (T + 1) := by
  have hs : √N ≤ T / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    linarith
  have hs0 := Real.sqrt_nonneg N
  have hsq := Real.sq_sqrt hN
  rw [abs_le] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hfac : u ^ 2 - N = (u - √N) * (u + √N) := by linear_combination hsq
  rw [hfac]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2 (add_nonneg hu hs0)]

theorem four_mul_card_places_le {m : ℕ} {a : galois_weight_type L} (ha : SublatticeShiftAndTailConditions w sc c B m a) : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
  obtain ⟨-, -, g, ⟨-, -, -, extension_size_le⟩, -, -⟩ := ha
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have hT := sc.hundred_le_thirtieth_power
  rcases le_or_gt w.extension_set_of_finset 25 with h | h
  · linarith
  · have h2 : w.extension_set_of_finset ^ 2 ≤ w.extension_set_of_finset ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith

theorem scale_reduction_of_atlas (R : EquivariantArithmeticFamily w sc c B) {m q : ℕ} [NeZero q] {a a' : galois_weight_type L} (hc : 1 ≤ c) (nor_101 : 2 ≤ c)
    (ha : SublatticeShiftAndTailConditions w sc c B m a) (ha' : SublatticeShiftAndTailConditions w sc c B m a') (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    |isi_100 (R.pow_100 a q X) ^ 2 - galois_weight_pairing_2 m a a| ≤ sc.e * (sc.T + 1) ∧
      |isi_100 (R.pow_100 a' q X) ^ 2 - galois_weight_pairing_2 m a' a'| ≤ sc.e * (sc.T + 1) ∧
      |dist (R.pow_100 a q X) (R.pow_100 a' q X) ^ 2 - galois_weight_pairing_1 m a a'| ≤ 15 * sc.e * (2 * sc.T + 3) ∧
      dist (R.pow_100 a q X) (R.pow_100 a' q X) ≤ √(galois_weight_pairing_1 m a a') + 15 * sc.e ∧ galois_weight_pairing_2 m a a ≤ Fintype.card w.D * sc.T := by
  obtain ⟨symmetric_shear_conjugation, coordinate_valuation_data, h_loc_15360, h_arg_4706, n1, power_growth_estimate_of_le_pow, d0, d1⟩ := prime_specialization_of_uniformizer R hc nor_101 ha ha' hq hX
  have h4 := four_mul_card_places_le ha
  have hT := sc.hundred_le_thirtieth_power
  have he := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 / 100 := sc.ultrascale_error_le
  have h_mem_1609 : galois_weight_pairing_2 m a a ≤ sc.T ^ 2 / 4 := by nlinarith
  have hNB : galois_weight_pairing_2 m a' a' ≤ sc.T ^ 2 / 4 := by nlinarith
  have s1 := sq_sub_le_of_sqrt_error (matrix_norm_nonneg _) n1 symmetric_shear_conjugation h_mem_1609 he.le (by linarith) hT
  have s2 := sq_sub_le_of_sqrt_error (matrix_norm_nonneg _) power_growth_estimate_of_le_pow h_loc_15360 hNB he.le (by linarith) hT
  have hsA : √(galois_weight_pairing_2 m a a) ≤ sc.T / 2 := by rw [Real.sqrt_le_left (by linarith)]; linarith
  have hsB : √(galois_weight_pairing_2 m a' a') ≤ sc.T / 2 := by rw [Real.sqrt_le_left (by linarith)]; linarith
  have h_loc_16003 : dist (R.pow_100 a q X) (R.pow_100 a' q X) ≤ isi_100 (R.pow_100 a q X) + isi_100 (R.pow_100 a' q X) := by
    have := dist_triangle (R.pow_100 a q X) 0 (R.pow_100 a' q X)
    rw [dist_comm 0 (R.pow_100 a' q X)] at this
    exact this
  rw [abs_le] at n1 power_growth_estimate_of_le_pow d1
  have h_loc_15195 : √(galois_weight_pairing_1 m a a') ≤ sc.T + 1 := by linarith
  have h_mem_2232 : galois_weight_pairing_1 m a a' ≤ (2 * sc.T + 2) ^ 2 / 4 := by
    calc galois_weight_pairing_1 m a a' = √(galois_weight_pairing_1 m a a') ^ 2 := (Real.sq_sqrt d0).symm
      _ ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h_loc_15195 2
      _ = (2 * sc.T + 2) ^ 2 / 4 := by ring
  have mul_vec_eq_zero_of_det_ne_zero := sq_sub_le_of_sqrt_error dist_nonneg (abs_le.2 d1) d0 h_mem_2232 (by linarith) (by linarith) (by linarith)
  refine ⟨s1, s2, ?_, by linarith, coordinate_valuation_data⟩
  calc |dist (R.pow_100 a q X) (R.pow_100 a' q X) ^ 2 - galois_weight_pairing_1 m a a'| ≤ 15 * sc.e * (2 * sc.T + 2 + 1) := mul_vec_eq_zero_of_det_ne_zero
    _ = 15 * sc.e * (2 * sc.T + 3) := by ring

theorem siegel_coordinate_bound (R : EquivariantArithmeticFamily w sc c B) {m q : ℕ} [NeZero q] {a a' : galois_weight_type L} (hc : 1 ≤ c)
    (nor_101 : 2 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (ha' : SublatticeShiftAndTailConditions w sc c B m a') (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    (hX : siegel_uniformization_1 X) : |matrix_family_bilinear_form (R.pow_100 a q X) (R.pow_100 a' q X) - galois_weight_pairing_2 m a a'| ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, -, -⟩ := scale_reduction_of_atlas R hc nor_101 ha ha' hq hX
  have hT := sc.hundred_le_thirtieth_power
  have he := sc.ramification_index_pos
  have hip : matrix_family_bilinear_form (R.pow_100 a q X) (R.pow_100 a' q X) = (isi_100 (R.pow_100 a q X) ^ 2 + isi_100 (R.pow_100 a' q X) ^ 2 -
      dist (R.pow_100 a q X) (R.pow_100 a' q X) ^ 2) / 2 := rfl
  have hG : galois_weight_pairing_2 m a a' = (galois_weight_pairing_2 m a a + galois_weight_pairing_2 m a' a' - galois_weight_pairing_1 m a a') / 2 := by unfold galois_weight_pairing_1; ring
  rw [hip, hG]
  rw [abs_le] at s1 s2 mul_vec_eq_zero_of_det_ne_zero ⊢
  have rat_norm_inv_two_le_one : 16 * sc.T + 24 ≤ sc.T ^ 2 := by nlinarith
  have hk := mul_le_mul_of_nonneg_left rat_norm_inv_two_le_one he.le
  constructor <;> nlinarith

theorem power_basis_different_norm_bound (R : EquivariantArithmeticFamily w sc c B) {m q : ℕ} [NeZero q] {a : galois_weight_type L} (hc : 1 ≤ c) (nor_101 : 2 ≤ c)
    (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    isi_100 (R.pow_100 a q X) ^ 2 ≤ 2 * Fintype.card w.D * sc.T := by
  obtain ⟨s1, -, -, -, coordinate_valuation_data⟩ := scale_reduction_of_atlas R hc nor_101 ha ha hq hX
  have hT := sc.hundred_le_thirtieth_power
  have he := sc.ramification_index_pos
  have h_loc_6344 : sc.e * sc.T ≤ 1 := by
    have := mul_le_mul_of_nonneg_right sc.linear_count_le_log_cube (by linarith : (0 : ℝ) ≤ sc.T)
    rwa [div_mul_cancel₀ 1 (by linarith)] at this
  have he1 : sc.e ≤ 1 / 100 := sc.ultrascale_error_le
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  rw [abs_le] at s1
  nlinarith

theorem constant_radius_family_estimate (R : EquivariantArithmeticFamily w sc c B) {m q : ℕ} [NeZero q] {a a' : galois_weight_type L} (hc : 1 ≤ c) (nor_101 : 2 ≤ c)
    (ha : SublatticeShiftAndTailConditions w sc c B m a) (ha' : SublatticeShiftAndTailConditions w sc c B m a') (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    (hX : siegel_uniformization_1 X) : dist (R.pow_100 a q X) (R.pow_100 a' q X) ^ 2 ≤ galois_weight_pairing_1 m a a' + sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, mul_vec_eq_zero_of_det_ne_zero, -, -⟩ := scale_reduction_of_atlas R hc nor_101 ha ha' hq hX
  have hT := sc.hundred_le_thirtieth_power
  have he := sc.ramification_index_pos
  have rat_norm_inv_two_le_one : 30 * sc.T + 45 ≤ sc.T ^ 2 := by nlinarith
  have hk := mul_le_mul_of_nonneg_left rat_norm_inv_two_le_one he.le
  rw [abs_le] at mul_vec_eq_zero_of_det_ne_zero
  nlinarith

theorem equivariant_weight_comparison (R : EquivariantArithmeticFamily w sc c B) {m q : ℕ} [NeZero q] {a a' : galois_weight_type L} (hc : 1 ≤ c) (nor_101 : 2 ≤ c)
    (ha : SublatticeShiftAndTailConditions w sc c B m a) (ha' : SublatticeShiftAndTailConditions w sc c B m a') (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    (hX : siegel_uniformization_1 X) : dist (R.pow_100 a q X) (R.pow_100 a' q X) ≤ √(galois_weight_pairing_1 m a a') + sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, -, determinant_product_equations_of_pos, -⟩ := scale_reduction_of_atlas R hc nor_101 ha ha' hq hX
  have hT := sc.hundred_le_thirtieth_power
  have he := sc.ramification_index_pos
  have rat_norm_inv_two_le_one : 15 ≤ sc.T ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left rat_norm_inv_two_le_one he.le]

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PlaceMeasure_9
