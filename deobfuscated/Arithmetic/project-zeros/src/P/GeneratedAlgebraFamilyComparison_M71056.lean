module

public import P.SmallRangeSequence_M22798
import P.HeightRatioLeTenth_M24023
import P.WeightedFiberEstimateOfEntropy_M11483

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L}

private theorem product_difference_error_bound {a a' b b' D DualDerivationBasis Dc α γ M : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (h_arg_13716 : 0 ≤ DualDerivationBasis) (h_loc_1476 : 0 ≤ Dc) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hab : |a - b| ≤ α) (hab' : |a' - b'| ≤ α)
    (h1 : DualDerivationBasis ≤ D) (h2 : D ≤ DualDerivationBasis + γ) (h3 : |DualDerivationBasis - Dc| ≤ 2 * α) (hM : a ≤ M) (hM' : a' ≤ M) (h_loc_9630 : DualDerivationBasis ≤ a + a') :
    |(a ^ 2 + a' ^ 2 - D ^ 2) / 2 - (b ^ 2 + b' ^ 2 - Dc ^ 2) / 2| ≤ (α + γ) * (10 * M + 10 * α + 10 * γ) := by
  obtain ⟨h_lt_1109, h_loc_9889⟩ := abs_le.mp hab
  obtain ⟨h_arg_11342, h_arg_8764⟩ := abs_le.mp hab'
  obtain ⟨h31, h32⟩ := abs_le.mp h3
  have first_period_eq : 0 ≤ M := le_trans ha hM
  have e1 : |a ^ 2 - b ^ 2| ≤ α * (2 * M + α) := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + b)]
    exact mul_le_mul hab (by linarith) (by linarith) hα
  have e2 : |a' ^ 2 - b' ^ 2| ≤ α * (2 * M + α) := by
    rw [show a' ^ 2 - b' ^ 2 = (a' - b') * (a' + b') by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ a' + b')]
    exact mul_le_mul hab' (by linarith) (by linarith) hα
  have spe_100 : |D ^ 2 - Dc ^ 2| ≤ (2 * α + γ) * (4 * M + 2 * α + γ) := by
    rw [show D ^ 2 - Dc ^ 2 = (D - Dc) * (D + Dc) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ D + Dc)]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨h_loc_8636, h_loc_20796⟩ := abs_le.mp e1
  obtain ⟨frame_difference_ne_zero, h_loc_20452⟩ := abs_le.mp e2
  obtain ⟨h_loc_14526, h_loc_21880⟩ := abs_le.mp spe_100
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hα first_period_eq, mul_nonneg hα hα, mul_nonneg hα hγ, mul_nonneg hγ first_period_eq,
    mul_nonneg hγ hγ]

private theorem scaled_valuation_fiber_estimate (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) (sd : RationalUltrascale) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z)
    (hH : H Z ≤ sd.T ^ 2) {s : ℝ≥0} (hs : s ≤ 1) :
    (s • witt_lift_matrix_condition w.W Z).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      w.WeightedFiberEstimate (s • witt_lift_matrix_condition w.W Z) (10 * (sd.T / sd.e)) (w.extension_set_of_finset * (sd.T + 1)) (sd.e * sd.T) ∧
      isi_100 (s • witt_lift_matrix_condition w.W Z) ≤ sd.T := by
  have he := sd.ramification_index_pos
  have hT : 100 ≤ sd.T := sd.hundred_le_thirtieth_power
  have h_loc_6344 : sd.e ≤ 1 / sd.T := sd.linear_count_le_log_cube
  have h_le_4145 : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at h_loc_6344; linarith
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  have hA := com_125.Field.Quantitative_1.weighted_fiber_estimate_of_entropy w int_109 (N := sd.T) (e := sd.e * sd.T) (by linarith) (mul_pos he (by linarith)) h_le_4145 hH
  have hR : 10 * sd.T ^ 2 / (sd.e * sd.T) = 10 * (sd.T / sd.e) := by
    have he0 : sd.e ≠ 0 := he.ne'
    have adj_101 : sd.T ≠ 0 := by linarith
    field_simp
  rw [hR] at hA
  have extension_size_le : 0 ≤ w.extension_set_of_finset := le_trans (Nat.cast_nonneg _) w.card_domain_le_bound
  have hsA := com_125.Field.Quantitative_1.FlatUltrafilterModel.WeightedFiberEstimate.smul w hA s
  have hF0 : (witt_lift_matrix_condition w.W Z).mul_volume_ball_le_lintegral_of_circle_average = 0 := (w.W.eventual_residue_invariants (eventual_residue_model_of_local int_109)).1
  have hn : isi_100 (witt_lift_matrix_condition w.W Z) ≤ sd.T := by
    have h2 := local_value_sq_eq (W := w.W) int_109
    have h0 := matrix_norm_nonneg (witt_lift_matrix_condition w.W Z)
    nlinarith
  refine ⟨by rw [Mri_100.residue_weight_eq_succ, hF0, mul_zero], ?_, ?_⟩
  · refine com_125.Field.Quantitative_1.FlatUltrafilterModel.WeightedFiberEstimate.mono w hsA ?_ ?_ ?_
    · exact mul_le_of_le_one_left (by have := div_pos (by linarith : (0 : ℝ) < sd.T) he; linarith) hs'
    · exact mul_le_of_le_one_left (mul_nonneg extension_size_le (by linarith)) hs'
    · exact mul_le_of_le_one_left (mul_nonneg he.le (by linarith)) hs'
  · rw [gauss_valuation_smul]
    calc (s : ℝ) * isi_100 (witt_lift_matrix_condition w.W Z) ≤ 1 * sd.T := mul_le_mul hs' hn (matrix_norm_nonneg _) (by norm_num)
      _ = sd.T := one_mul _

private theorem combined_error_le_cubic {e T N : ℝ} (he : 0 < e) (hT : 100 ≤ T) (h_le_4145 : e * T ≤ 1) (lie_103 : 0 ≤ N) :
    (4 * e + 2 * (e * T) + (5 * e + 4 * (e * T))) *
      (10 * (N + T) + 10 * (4 * e + 2 * (e * T)) + 10 * (5 * e + 4 * (e * T))) ≤ e * T ^ 3 * (N + 1) := by
  have h_le_8340 : 0 ≤ e * T := mul_nonneg he.le (by linarith)
  have hαγ : 4 * e + 2 * (e * T) + (5 * e + 4 * (e * T)) ≤ 7 * (e * T) := by
    have : 9 * e ≤ e * T := by nlinarith
    linarith
  have he1 : 100 * e ≤ 1 := by nlinarith
  have h_le_5949 : N ≤ T * N := by nlinarith
  have h_le_717 : 0 ≤ T * N := mul_nonneg (by linarith) lie_103
  have hM : 10 * (N + T) + 10 * (4 * e + 2 * (e * T)) + 10 * (5 * e + 4 * (e * T)) ≤ 11 * T * (N + 1) := by
    have : 11 * T * (N + 1) = 11 * (T * N) + 11 * T := by ring
    rw [this]
    linarith
  have hq : 0 ≤ e * T ^ 2 * (N + 1) := mul_nonneg (mul_nonneg he.le (sq_nonneg _)) (by linarith)
  calc _ ≤ 7 * (e * T) * (11 * T * (N + 1)) := mul_le_mul hαγ hM (by linarith) (by linarith)
    _ = 77 * (e * T ^ 2 * (N + 1)) := by ring
    _ ≤ T * (e * T ^ 2 * (N + 1)) := mul_le_mul_of_nonneg_right (by linarith) hq
    _ = e * T ^ 3 * (N + 1) := by ring

private theorem dist_le_five_edges {X : Type} [PseudoMetricSpace X] (p₁ p₂ p₃ p₄ p₅ p₆ : X) :
    dist p₁ p₆ ≤ dist p₁ p₂ + dist p₂ p₃ + dist p₃ p₄ + dist p₄ p₅ + dist p₅ p₆ := by
  have h1 := dist_triangle4 p₁ p₂ p₃ p₄
  have h2 := dist_triangle4 p₁ p₄ p₅ p₆
  linarith

private theorem conjugate_family_comparison {sd : RationalUltrascale} (hc : w.extension_set_of_finset ≤ sd.T) (combine_arithmetic_bounds : w.GeneratedFunctionAlgebra sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → characteristic_locus → 𝓞 L} {V' : ν' → characteristic_locus → 𝓞 L} {x x' : w.W.M.F} (hx : w.galois_approximation_condition sd a V x)
    (hx' : w.galois_approximation_condition sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : characteristic_locus → Δ} {Z' : characteristic_locus → Δ'}
    (int_109 : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (h_le_7456 : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) :
    ∃ P ∈ sd.ω.S,
      (∀ E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sd.n), w.prime_power_approximation_1 P sd.n sd.τ E V →
        dist (w.dist_le_of_rare_residue_error P x) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a i) (E i)) ≤ sd.e) ∧
      (∀ E' : ν' × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sd.n), w.prime_power_approximation_1 P sd.n sd.τ E' V' →
        dist (w.dist_le_of_rare_residue_error P x') (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a' i) (E' i)) ≤ sd.e) ∧
      dist (w.dist_le_of_rare_residue_error P (x ⊞₂ s • witt_lift_matrix_condition w.W Z)) (w.dist_le_of_rare_residue_error P x ⊞₂ s • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) ≤
        3 * sd.e + 2 * (sd.e * sd.T) ∧
      dist (w.dist_le_of_rare_residue_error P (x' ⊞₂ s' • witt_lift_matrix_condition w.W Z')) (w.dist_le_of_rare_residue_error P x' ⊞₂ s' • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z')) ≤
        3 * sd.e + 2 * (sd.e * sd.T) ∧
      dist (x ⊞₂ s • witt_lift_matrix_condition w.W Z) (x' ⊞₂ s' • witt_lift_matrix_condition w.W Z') ≤
        dist (w.dist_le_of_rare_residue_error P (x ⊞₂ s • witt_lift_matrix_condition w.W Z)) (w.dist_le_of_rare_residue_error P (x' ⊞₂ s' • witt_lift_matrix_condition w.W Z')) + 5 * sd.e + 4 * (sd.e * sd.T) := by
  obtain ⟨-, hxA, h_loc_19113⟩ := hx
  obtain ⟨-, h_mem_2005, h_loc_10487⟩ := hx'
  obtain ⟨eq_zero_of_rat_mul_integral, hfA, -⟩ := scaled_valuation_fiber_estimate w sd int_109 hH hs
  obtain ⟨h_loc_6604, h_loc_15674, -⟩ := scaled_valuation_fiber_estimate w sd hZ' h_le_7456 hs'
  have he := sd.ramification_index_pos
  have hT : 100 ≤ sd.T := sd.hundred_le_thirtieth_power
  have hle_120 : sd.T ≤ sd.G := sd.cubic_splitting_bound
  have h_loc_6344 : sd.e ≤ 1 / sd.T := sd.linear_count_le_log_cube
  have h_le_4145 : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at h_loc_6344; linarith
  have extension_size_le : 0 ≤ w.extension_set_of_finset := le_trans (Nat.cast_nonneg _) w.card_domain_le_bound
  have hR1 : 1 ≤ 10 * (sd.T / sd.e) := by
    have : 1 ≤ sd.T / sd.e := by rw [le_div_iff₀ he]; nlinarith
    linarith
  have h_loc_22674 : 10 * (sd.T / sd.e) ≤ 10 * (sd.G / sd.e) := by
    have := (div_le_div_iff_of_pos_right he).2 hle_120
    linarith
  have h_le_1790 : 0 ≤ w.extension_set_of_finset * (sd.T + 1) := mul_nonneg extension_size_le (by linarith)
  have hBf : w.extension_set_of_finset * (sd.T + 1) ≤ 3000 * w.extension_set_of_finset * sd.G := by
    nlinarith [mul_le_mul_of_nonneg_left (show sd.T + 1 ≤ 3000 * sd.G by linarith) extension_size_le]
  have hB := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.GaloisBounds.galois_estimate_of_vanishing w sd combine_arithmetic_bounds hc hxA h_mem_2005 eq_zero_of_rat_mul_integral h_loc_6604 hfA h_loc_15674 hR1 h_loc_22674 h_le_1790 hBf
  obtain ⟨P, hP, ⟨h1, h2⟩, h3, h4, h5⟩ :=
    indexed_polynomial_family_parameter_condition.hol_101.exists sd.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sd.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sd.ω h_loc_19113 h_loc_10487) hB) (by norm_num)
  refine ⟨P, hP, h1, h2, ?_, ?_, h5⟩
  · rw [← w.residue_algebra_map_mul P s (witt_lift_matrix_condition w.W Z)]
    exact h3
  · rw [← w.residue_algebra_map_mul P s' (witt_lift_matrix_condition w.W Z')]
    exact h4

theorem generated_algebra_family_comparison {sd : RationalUltrascale} (hc : w.extension_set_of_finset ≤ sd.T) (combine_arithmetic_bounds : w.GeneratedFunctionAlgebra sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → characteristic_locus → 𝓞 L} {V' : ν' → characteristic_locus → 𝓞 L} {x x' : w.W.M.F} (hx : w.galois_approximation_condition sd a V x)
    (hx' : w.galois_approximation_condition sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : characteristic_locus → Δ} {Z' : characteristic_locus → Δ'}
    (int_109 : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (h_le_7456 : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) {η : ℝ}
    (h : ∀ P ∈ sd.ω.S, ∃ (E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sd.n))
      (E' : ν' × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sd.n)), w.prime_power_approximation_1 P sd.n sd.τ E V ∧
        w.prime_power_approximation_1 P sd.n sd.τ E' V' ∧
        dist ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a i) (E i)) ⊞₂ s • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z))
          ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a' i) (E' i)) ⊞₂ s' • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z')) ≤ η) :
    dist (x ⊞₂ s • witt_lift_matrix_condition w.W Z) (x' ⊞₂ s' • witt_lift_matrix_condition w.W Z') ≤ η + sd.e * sd.T ^ 2 := by
  obtain ⟨P, hP, h1, h2, h3, h4, h5⟩ := conjugate_family_comparison hc combine_arithmetic_bounds hx hx' int_109 hZ' hH h_le_7456 hs hs'
  obtain ⟨E, E', hE, hle_121, hη⟩ := h P hP
  have evr_100 : dist (w.dist_le_of_rare_residue_error P x ⊞₂ s • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a i) (E i)) ⊞₂ s • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) ≤ sd.e := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h1 E hE
  have blm_100 : dist (w.dist_le_of_rare_residue_error P x' ⊞₂ s' • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z')) ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a' i) (E' i)) ⊞₂ s' • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z')) ≤ sd.e := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2 E' hle_121
  rw [dist_comm] at blm_100 h4
  have t := dist_le_five_edges (w.dist_le_of_rare_residue_error P (x ⊞₂ s • witt_lift_matrix_condition w.W Z)) (w.dist_le_of_rare_residue_error P x ⊞₂ s • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z))
    ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a i) (E i)) ⊞₂ s • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a' i) (E' i)) ⊞₂ s' • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z'))
    (w.dist_le_of_rare_residue_error P x' ⊞₂ s' • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z')) (w.dist_le_of_rare_residue_error P (x' ⊞₂ s' • witt_lift_matrix_condition w.W Z'))
  have he := sd.ramification_index_pos
  have hT : 100 ≤ sd.T := sd.hundred_le_thirtieth_power
  have hk : 13 * sd.e + 8 * (sd.e * sd.T) ≤ sd.e * sd.T ^ 2 := by
    have : 13 + 8 * sd.T ≤ sd.T ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this he.le]
  have s1 := t.trans (add_le_add (add_le_add (add_le_add (add_le_add h3 evr_100) hη) blm_100) h4)
  linarith

theorem galois_profile_comparison {sd : RationalUltrascale} (hc : w.extension_set_of_finset ≤ sd.T) (combine_arithmetic_bounds : w.GeneratedFunctionAlgebra sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → characteristic_locus → 𝓞 L} {V' : ν' → characteristic_locus → 𝓞 L} {x x' : w.W.M.F} (hx : w.galois_approximation_condition sd a V x)
    (hx' : w.galois_approximation_condition sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : characteristic_locus → Δ} {Z' : characteristic_locus → Δ'}
    (int_109 : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (h_le_7456 : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) {N : ℝ} (hN : isi_100 x ≤ N) (hN' : isi_100 x' ≤ N) {η₁ η₂ : ℝ}
    (h : ∀ P ∈ sd.ω.S, ∃ (E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sd.n))
      (E' : ν' × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sd.n)), w.prime_power_approximation_1 P sd.n sd.τ E V ∧
        w.prime_power_approximation_1 P sd.n sd.τ E' V' ∧
        η₁ ≤ matrix_family_bilinear_form ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a i) (E i)) ⊞₂ s • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z))
          ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a' i) (E' i)) ⊞₂ s' • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z')) ∧
        matrix_family_bilinear_form ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a i) (E i)) ⊞₂ s • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z))
          ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a' i) (E' i)) ⊞₂ s' • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z')) ≤ η₂) :
    η₁ - sd.e * sd.T ^ 3 * (N + 1) ≤ matrix_family_bilinear_form (x ⊞₂ s • witt_lift_matrix_condition w.W Z) (x' ⊞₂ s' • witt_lift_matrix_condition w.W Z') ∧
      matrix_family_bilinear_form (x ⊞₂ s • witt_lift_matrix_condition w.W Z) (x' ⊞₂ s' • witt_lift_matrix_condition w.W Z') ≤ η₂ + sd.e * sd.T ^ 3 * (N + 1) := by
  obtain ⟨P, hP, h1, h2, h3, h4, h5⟩ := conjugate_family_comparison hc combine_arithmetic_bounds hx hx' int_109 hZ' hH h_le_7456 hs hs'
  obtain ⟨E, E', hE, hle_121, hη₁, hη₂⟩ := h P hP
  have hSp : P ∈ w.GermExpressionBound := combine_arithmetic_bounds hP
  have he := sd.ramification_index_pos
  have hT : 100 ≤ sd.T := sd.hundred_le_thirtieth_power
  have h_loc_6344 : sd.e ≤ 1 / sd.T := sd.linear_count_le_log_cube
  have h_le_4145 : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at h_loc_6344; linarith
  have lie_103 : 0 ≤ N := le_trans (matrix_norm_nonneg x) hN
  have h_le_8340 : 0 ≤ sd.e * sd.T := mul_nonneg he.le (by linarith)
  have evr_100 : dist (w.dist_le_of_rare_residue_error P (x ⊞₂ s • witt_lift_matrix_condition w.W Z)) ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a i) (E i)) ⊞₂ s • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    have hb : dist (w.dist_le_of_rare_residue_error P x ⊞₂ s • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a i) (E i)) ⊞₂ s • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) ≤ sd.e := by
      refine (dist_translate_scaled_sum _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h1 E hE
    linarith [dist_triangle (w.dist_le_of_rare_residue_error P (x ⊞₂ s • witt_lift_matrix_condition w.W Z)) (w.dist_le_of_rare_residue_error P x ⊞₂ s • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a i) (E i)) ⊞₂ s • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z))]
  have blm_100 : dist (w.dist_le_of_rare_residue_error P (x' ⊞₂ s' • witt_lift_matrix_condition w.W Z')) ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a' i) (E' i)) ⊞₂ s' • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z')) ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    have hb : dist (w.dist_le_of_rare_residue_error P x' ⊞₂ s' • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z')) ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a' i) (E' i)) ⊞₂ s' • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z')) ≤ sd.e := by
      refine (dist_translate_scaled_sum _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h2 E' hle_121
    linarith [dist_triangle (w.dist_le_of_rare_residue_error P (x' ⊞₂ s' • witt_lift_matrix_condition w.W Z')) (w.dist_le_of_rare_residue_error P x' ⊞₂ s' • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z')) ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a' i) (E' i)) ⊞₂ s' • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z'))]
  have hf := (scaled_valuation_fiber_estimate w sd int_109 hH hs).2.2
  have hf' := (scaled_valuation_fiber_estimate w sd hZ' h_le_7456 hs').2.2
  have n1 : isi_100 (x ⊞₂ s • witt_lift_matrix_condition w.W Z) ≤ N + sd.T := by
    have hd := dist_translate_scaled_sum x (s • witt_lift_matrix_condition w.W Z) 0 0
    rw [box_zero_eq_top] at hd
    exact hd.trans (add_le_add hN hf)
  have power_growth_estimate_of_le_pow : isi_100 (x' ⊞₂ s' • witt_lift_matrix_condition w.W Z') ≤ N + sd.T := by
    have hd := dist_translate_scaled_sum x' (s' • witt_lift_matrix_condition w.W Z') 0 0
    rw [box_zero_eq_top] at hd
    exact hd.trans (add_le_add hN' hf')
  have r1 := (w.projection_preserves_coordinate_and_size hSp (x ⊞₂ s • witt_lift_matrix_condition w.W Z)).2
  have r2 := (w.projection_preserves_coordinate_and_size hSp (x' ⊞₂ s' • witt_lift_matrix_condition w.W Z')).2
  have hab : |isi_100 (x ⊞₂ s • witt_lift_matrix_condition w.W Z) - isi_100 ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a i) (E i)) ⊞₂ s • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z))| ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    rw [← r1]
    exact (abs_dist_sub_le _ _ 0).trans evr_100
  have hab' : |isi_100 (x' ⊞₂ s' • witt_lift_matrix_condition w.W Z') - isi_100 ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a' i) (E' i)) ⊞₂ s' • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z'))| ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    rw [← r2]
    exact (abs_dist_sub_le _ _ 0).trans blm_100
  have hlo_173 : |dist (w.dist_le_of_rare_residue_error P (x ⊞₂ s • witt_lift_matrix_condition w.W Z)) (w.dist_le_of_rare_residue_error P (x' ⊞₂ s' • witt_lift_matrix_condition w.W Z')) - dist ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a i) (E i)) ⊞₂ s • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a' i) (E' i)) ⊞₂ s' • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z'))| ≤
      2 * (4 * sd.e + 2 * (sd.e * sd.T)) := by
    have h_diff_20 := dist_dist_dist_le (w.dist_le_of_rare_residue_error P (x ⊞₂ s • witt_lift_matrix_condition w.W Z)) (w.dist_le_of_rare_residue_error P (x' ⊞₂ s' • witt_lift_matrix_condition w.W Z')) ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a i) (E i)) ⊞₂ s • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a' i) (E' i)) ⊞₂ s' • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z'))
    rw [Real.dist_eq] at h_diff_20
    exact h_diff_20.trans ((add_le_add evr_100 blm_100).trans (le_of_eq (by ring)))
  have h_loc_9630 : dist (w.dist_le_of_rare_residue_error P (x ⊞₂ s • witt_lift_matrix_condition w.W Z)) (w.dist_le_of_rare_residue_error P (x' ⊞₂ s' • witt_lift_matrix_condition w.W Z')) ≤
      isi_100 (x ⊞₂ s • witt_lift_matrix_condition w.W Z) + isi_100 (x' ⊞₂ s' • witt_lift_matrix_condition w.W Z') := by
    rw [← r1, ← r2]
    have := dist_triangle (w.dist_le_of_rare_residue_error P (x ⊞₂ s • witt_lift_matrix_condition w.W Z)) 0 (w.dist_le_of_rare_residue_error P (x' ⊞₂ s' • witt_lift_matrix_condition w.W Z'))
    rw [dist_comm (0 : (w.A.res P).M.F)] at this
    exact this
  have key := product_difference_error_bound (α := 4 * sd.e + 2 * (sd.e * sd.T)) (γ := 5 * sd.e + 4 * (sd.e * sd.T))
    (matrix_norm_nonneg _) (matrix_norm_nonneg _) (matrix_norm_nonneg _) (matrix_norm_nonneg _) dist_nonneg dist_nonneg
    (by linarith) (by linarith) hab hab' (w.residue_measure_estimate P _ _) (h5.trans (le_of_eq (by ring))) hlo_173 n1 power_growth_estimate_of_le_pow h_loc_9630
  change |matrix_family_bilinear_form (x ⊞₂ s • witt_lift_matrix_condition w.W Z) (x' ⊞₂ s' • witt_lift_matrix_condition w.W Z') - matrix_family_bilinear_form ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a i) (E i)) ⊞₂ s • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sd.n (a' i) (E' i)) ⊞₂ s' • w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z'))| ≤ _ at key
  have hK := combined_error_le_cubic he hT h_le_4145 lie_103
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := abs_le.mp (key.trans hK)
  constructor <;> linarith

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
