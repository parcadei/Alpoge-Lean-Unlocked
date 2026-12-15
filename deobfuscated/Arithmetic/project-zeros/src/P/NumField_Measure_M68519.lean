module

public import P.PadicPointProximity_M70871
public import P.PairedIntegralsEqDiagonal_M44762
public import P.DistSumSqEq_M34051
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.UniformBoundOfGeneratedAlgebra_M14995
public import P.UniformCoordinatesAtGoodPrime_M47719
public import P.HomogeneousSpanEqCoreRelation_M00286
public import P.FiniteUnionLeSum_M19182
public import P.EventuallyAndOfFieldExtensions_M51302

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem prime_weight_family_condition.exit {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {S G : ℝ} (hreg : w.UltrafilterScale sc.ω S G) (hc : w.extension_set_of_finset ≤ sc.T)
    (hST : S ≤ sc.T) (h_lt_141 : sc.e ≤ S⁻¹ ^ 14) (h_le_5070 : sc.τ ≤ local_component_lifting S) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.EncodingSizeBounds sc.ω S sc.n q) {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.scaled_measure_family sc (q α) (a α))
    {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_arg_5299 : c₀ ≤ 1) (h_arg_6810 : (c₀ : ℝ)⁻¹ ≤ S)
    (h_loc_10511 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {s : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : prime_family_estimate sc.ω S sc.n s) {B e ρ : ℝ} (hB : B ≤ G) (he : 0 ≤ e) (hρ : 0 ≤ ρ)
    (hd : ∀ P ∈ sc.ω.S, ∑ i : σ × (L ≃ₐ[ℚ] L), com_125.Cone.subspace_comparison (P : ℕ) sc.n (s P i) (a i.1 i.2) ≤ ρ ^ 2)
    (h : prime_weight_family_condition w sc.ω S sc.n (fun P i => c₀ • s P i) q B e) :
    ∀ X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α), siegel_uniformization_1 (fun o α => X α o) →
      w.WeightedFiberEstimate (w.joint_coordinate_element J X) (S ^ 3 / c₀) (B / c₀) (3 * e / c₀ + ρ + 1) := by
  classical
  intro X hX
  have h_loc_2220 : (100 : ℝ) ≤ S := hreg.1.1
  have h_loc_22808 : S ^ 50 ≤ G := hreg.1.2.1
  have h_le_4697 : G ^ 1000 ≤ sc.ω.Λ := hreg.1.2.2.2
  have hIn : w.GeneratedFunctionAlgebra sc.ω := hreg.2.1
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_le_4485 : S ≤ S ^ 50 := le_self_pow₀ hS1 (by norm_num)
  have continuous_matrix_eq : 1 ≤ G := by linarith
  have h_le_5658 : G ≤ G ^ 2 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have h_mem_1862 : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h_loc_2220
  have h_le_5666 : 0 ≤ S⁻¹ := inv_nonneg.2 hS0.le
  have h_loc_7378 : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have h_le_4907 : 0 < sc.τ := sc.tau_pos
  have h_le_670 : local_component_lifting S ≤ 1 := by
    show S⁻¹ ^ 20 ≤ 1
    exact pow_le_one₀ h_le_5666 (by linarith)
  have hτ1 : sc.τ ≤ 1 := h_le_5070.trans h_le_670
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfm, hfy⟩ := h X (by convert hX)
  have hy' : w.IsRat (c₀⁻¹ • y) (S ^ 3 / c₀) (B / c₀) := by
    have h1 := hy.smul c₀⁻¹
    rw [NNReal.coe_inv] at h1
    rwa [div_eq_inv_mul, div_eq_inv_mul]
  obtain ⟨x', hx', h_mem_663, h_le_69⟩ := ArithmeticScales.regular_ultrafilter_lifting_bound hreg hc hST h_lt_141 h_le_5070 J h_loc_10511 X hX
  set RootCorootAxioms : ℝ := max (sc.G ^ 2 * S ^ 20) (G ^ 2) with h_le_6888
  have h_le_2520 : G ^ 2 ≤ RootCorootAxioms := le_max_right _ _
  have h_loc_18083 : (100 : ℝ) ≤ RootCorootAxioms := by linarith
  have h_le_2372 : sc.G ≤ sc.G ^ 2 * S ^ 20 := by
    have h1 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have h2 : sc.G ≤ sc.G ^ 2 := le_self_pow₀ (by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]) (by norm_num)
    nlinarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]
  have h_le_211 : w.extension_set_of_finset ≤ RootCorootAxioms := by
    have := le_max_left (sc.G ^ 2 * S ^ 20) (G ^ 2)
    linarith [sc.cubic_splitting_bound]
  have h_le_431 : 1 / RootCorootAxioms ≤ S⁻¹ ^ 6 := by
    have abv_100 : S ^ 6 ≤ RootCorootAxioms := by
      have : S ^ 6 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
      linarith
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) abv_100
  have h_le_5794 : S⁻¹ ^ 6 ≤ S⁻¹ := pow_le_of_le_one h_le_5666 (by linarith) (by norm_num)
  have prime_bound_le : 0 ≤ S⁻¹ ^ 6 := by positivity
  have h_le_1430 : S ^ 3 / c₀ ≤ RootCorootAxioms := by
    have h1 : S ^ 3 / c₀ ≤ S ^ 4 := by
      rw [div_eq_mul_inv]
      calc S ^ 3 * (c₀ : ℝ)⁻¹ ≤ S ^ 3 * S := mul_le_mul_of_nonneg_left h_arg_6810 (by positivity)
        _ = S ^ 4 := by ring
    have h2 : S ^ 4 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_loc_8880 : B / c₀ ≤ RootCorootAxioms := by
    rcases le_total 0 B with hB0 | hB0
    · have h1 : B / c₀ ≤ G * S := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hB h_arg_6810 (by positivity) (by linarith)
      have h2 : G * S ≤ G ^ 2 := by nlinarith
      linarith
    · have : B / c₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hB0 h_loc_7378.le
      linarith
  have h_loc_15028 : sc.G ^ 2 * S ^ 20 ≤ RootCorootAxioms := le_max_left _ _
  have hΛ : RootCorootAxioms ^ 10 ≤ sc.ω.Λ := by
    have h_le_861 : (G ^ 2) ^ 10 ≤ sc.ω.Λ := by
      rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)) h_le_4697
    have hinv : S ^ 14 ≤ 1 / sc.e := by
      rw [le_div_iff₀ he0]
      calc S ^ 14 * sc.e ≤ S ^ 14 * S⁻¹ ^ 14 := mul_le_mul_of_nonneg_left h_lt_141 (by positivity)
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hS0.ne', one_pow]
    have h_le_4055 : (sc.G ^ 2 * S ^ 20) ^ 10 ≤ sc.ω.Λ := by
      refine le_trans ?_ sc.bound_trans_eq
      have hne_106 : 0 ≤ sc.G := by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]
      rw [div_eq_mul_one_div, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      refine mul_le_mul (le_of_eq (by norm_num)) ?_ (by positivity) (by positivity)
      calc S ^ (20 * 10) ≤ S ^ 280 := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 14) ^ 20 := by rw [← pow_mul]
        _ ≤ (1 / sc.e) ^ 20 := pow_le_pow_left₀ (by positivity) hinv 20
    rcases max_choice (sc.G ^ 2 * S ^ 20) (G ^ 2) with hm | hm <;> rw [h_le_6888, hm] <;> assumption
  obtain ⟨v, -, -, hMb⟩ := uniform_bound_of_generated_algebra w sc.ω hIn h_loc_18083 h_le_211 h_le_431 (by linarith) h_le_1430 h_loc_15028 h_loc_8880 h_loc_15028 hΛ hy' hx'
  have hK : 0 < 3 * e + c₀ / 8 := by linarith
  have hMf := indexed_polynomial_family_parameter_condition.weighted_exception_bound sc.ω eq_zero_of_rat_mul_integral (K := 3 * e + c₀ / 8) hK hfm
  have h_le_7055 : e / (3 * e + c₀ / 8) ≤ 1 / 3 := by rw [div_le_iff₀ hK]; linarith
  obtain ⟨P, hP, ⟨hfP, h_le_4639⟩, hxP⟩ :=
    indexed_polynomial_family_parameter_condition.hol_101.exists sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω hMf hMb) h_le_69) (by linarith)
  have hSp : P ∈ w.GermExpressionBound := hIn (Finset.mem_coe.mpr hP)
  have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have h_mem_1528 : (0 : ℝ) ≤ sc.Y := le_trans (by positivity) h_loc_19448
  set Q : ℕ := (P : ℕ) ^ sc.n * ⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ with hQ
  have h_loc_5726 : 0 < (Fintype.card w.D : ℝ) / sc.τ := div_pos (by linarith) h_le_4907
  have hPQ : (P : ℕ) ^ sc.n ≤ Q := by
    rw [hQ]; exact Nat.le_mul_of_pos_right _ (Nat.ceil_pos.2 h_loc_5726)
  have h_loc_7882 : ∀ α, Q ≤ q α := fun α => by
    have h1 := (J α 1).hat
    have hceil : (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) ≤ (Fintype.card w.D : ℝ) / sc.τ + 1 :=
      (Nat.ceil_lt_add_one h_loc_5726.le).le
    have h_mem_1963 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_loc_19448 _
    have h_loc_102 : 1 ≤ 9 * (Fintype.card w.D : ℝ) / sc.τ := by rw [le_div_iff₀ h_le_4907]; linarith
    have hlo_156 : (Fintype.card w.D : ℝ) / sc.τ + 1 ≤ 10 * (Fintype.card w.D : ℝ) / sc.τ := by
      have : 10 * (Fintype.card w.D : ℝ) / sc.τ = (Fintype.card w.D : ℝ) / sc.τ + 9 * (Fintype.card w.D : ℝ) / sc.τ := by
        ring
      linarith
    have h_loc_5274 : sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ) / sc.τ) ≤ q α := by
      rw [← mul_div_assoc, div_le_iff₀ h_le_4907]
      have : sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ)) = 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by ring
      linarith
    have key : ((P : ℕ) : ℝ) ^ sc.n * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) ≤ q α :=
      calc ((P : ℕ) : ℝ) ^ sc.n * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ)
          ≤ sc.Y ^ sc.n * ((Fintype.card w.D : ℝ) / sc.τ + 1) :=
            mul_le_mul h_mem_1963 hceil (by positivity) (pow_nonneg h_mem_1528 _)
        _ ≤ sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ) / sc.τ) :=
            mul_le_mul_of_nonneg_left hlo_156 (pow_nonneg h_mem_1528 _)
        _ ≤ q α := h_loc_5274
    rw [hQ]
    exact_mod_cast key
  obtain ⟨E, h_loc_24591⟩ := w.large_modulus_coordinate_estimate hSp sc.n Q hPQ h_loc_7882 X hX
  have hlo_101 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (Q : ℝ) ≤ sc.τ := by
    rw [hQ]
    push_cast
    have h_ne_zero_1186 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.prop.pos) _
    have hc : (Fintype.card w.D : ℝ) / sc.τ ≤ (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := Nat.le_ceil _
    have hc0 : (0 : ℝ) < (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := lt_of_lt_of_le h_loc_5726 hc
    rw [div_le_iff₀ (by positivity)]
    have hdc : (Fintype.card w.D : ℝ) ≤ sc.τ * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := by
      rw [div_le_iff₀ h_le_4907] at hc; linarith
    nlinarith
  have h_mem_1119 : w.prime_power_approximation_1 P sc.n sc.τ E (fun α => w.conjugate_integer_family 1 (X α)) :=
    ⟨h_loc_24591.1, fun α τ' => (h_loc_24591.2 α τ').trans hlo_101⟩
  have h_loc_6884 : w.prime_power_residue_condition_1 P sc.n (local_component_lifting S) E (conjugate_coordinates w X) := ⟨by convert h_loc_24591.1, fun i => (h_mem_1119.2 i.1 i.2).trans h_le_5070⟩
  have h1 : dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (fun i => c₀ • s P i) E) ≤ f P := hfy P hP E (by convert h_loc_6884)
  have eval2_smul_of_is_homogeneous : w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (fun i => c₀ • s P i) E = c₀ • w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (s P) E :=
    com_125.FlatUltrafilterModel.weighted_span_nnreal_smul w.exists_derivation_over_algebraic_extension P h7 (hs.1 P hP).1 c₀ (by convert h_loc_24591.1)
  have h5 : dist (w.dist_le_of_rare_residue_error P (c₀⁻¹ • y)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (s P) E) ≤ (3 * e + c₀ / 8) / c₀ := by
    have e1 : w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (s P) E = c₀⁻¹ • (c₀ • w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (s P) E) :=
      (inv_smul_smul₀ hc₀.ne' _).symm
    have e2 : @dist ((w.A.res P).M.F) _ (w.dist_le_of_rare_residue_error P (c₀⁻¹ • y)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (s P) E) =
        ((c₀⁻¹ : ℝ≥0) : ℝ) * dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (fun i => c₀ • s P i) E) := by
      rw [w.residue_algebra_map_mul, e1, ← eval2_smul_of_is_homogeneous]
      exact MetricCone.dist_smul_smul _ _ _
    rw [e2]
    calc ((c₀⁻¹ : ℝ≥0) : ℝ) * dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (fun i => c₀ • s P i) E)
        ≤ ((c₀⁻¹ : ℝ≥0) : ℝ) * (3 * e + c₀ / 8) :=
          mul_le_mul_of_nonneg_left (h1.trans hfP) (by positivity)
      _ = (3 * e + c₀ / 8) / c₀ := by rw [NNReal.coe_inv]; ring
  have h2 : dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (s P) E) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (fun i => a i.1 i.2) E) ≤ ρ := by
    have hsq := w.uniform_residue_distance_bound h7 (hs.1 P hP).1 (fun i => (J i.1 i.2).concatenate_intervals) (by convert h_loc_24591.1)
    exact (pow_le_pow_iff_left₀ dist_nonneg hρ two_ne_zero).1 (by rw [hsq]; exact hd P hP)
  have h3 : @dist ((w.A.res P).M.F) _ (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (fun i => a i.1 i.2) E) (w.dist_le_of_rare_residue_error P (w.joint_coordinate_element J X)) ≤
      S⁻¹ :=
    (dist_comm _ _).le.trans (hxP E h_mem_1119)
  have h4 : dist (w.dist_le_of_rare_residue_error P (w.joint_coordinate_element J X)) (w.dist_le_of_rare_residue_error P x') ≤ S⁻¹ :=
    (w.residue_projection_nonexpansive P _ _).trans (by rw [dist_comm]; exact h_mem_663)
  have h_le_825 : @dist ((w.A.res P).M.F) _ (w.dist_le_of_rare_residue_error P (c₀⁻¹ • y)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (s P) E) ≤
      (3 * e + c₀ / 8) / c₀ := h5
  have h2' : @dist ((w.A.res P).M.F) _ (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (s P) E)
      (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (fun i => a i.1 i.2) E) ≤ ρ := h2
  have h_loc_24669 : @dist ((w.A.res P).M.F) _ (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (fun i => a i.1 i.2) E) (w.dist_le_of_rare_residue_error P (w.joint_coordinate_element J X)) ≤
      S⁻¹ := h3
  have ht := dist_triangle4 (w.dist_le_of_rare_residue_error P (c₀⁻¹ • y)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (s P) E)
    (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (fun i => a i.1 i.2) E) (w.dist_le_of_rare_residue_error P (w.joint_coordinate_element J X))
  have height_pair_one := dist_triangle (w.dist_le_of_rare_residue_error P (c₀⁻¹ • y)) (w.dist_le_of_rare_residue_error P (w.joint_coordinate_element J X)) (w.dist_le_of_rare_residue_error P x')
  have h_loc_10644 : dist (w.dist_le_of_rare_residue_error P (c₀⁻¹ • y)) (w.dist_le_of_rare_residue_error P x') ≤ (3 * e + c₀ / 8) / c₀ + ρ + 2 * S⁻¹ := by linarith
  have hKc : (3 * e + c₀ / 8) / c₀ = 3 * e / c₀ + 1 / 8 := by field_simp
  refine ⟨c₀⁻¹ • y, hy', ?_⟩
  have height_affine_pair_le := dist_triangle (c₀⁻¹ • y) x' (w.joint_coordinate_element J X)
  linarith [h_le_4639.2]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
