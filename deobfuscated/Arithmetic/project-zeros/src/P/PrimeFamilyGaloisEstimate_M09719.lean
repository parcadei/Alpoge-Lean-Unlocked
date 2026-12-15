module

public import P.PadicPointProximity_M70871
public import P.GaloisPowerBasisBound_M77328
public import P.PrimeFamilyEstimateConstant_M83483
public import P.LieRepresentationOfAdjointGeneration_M89965
public import P.ExistsIntegralReindexing_M68406

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.NumberFieldIntegration

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem dist_four_midpoints_le {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (u v a b c d : X) :
    dist ((((u ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ((((v ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ≤ dist u v := by
  have h1 := dist_translate_scaled_sum (((u ⊞₂ a) ⊞₂ b) ⊞₂ c) d (((v ⊞₂ a) ⊞₂ b) ⊞₂ c) d
  have h2 := dist_translate_scaled_sum ((u ⊞₂ a) ⊞₂ b) c ((v ⊞₂ a) ⊞₂ b) c
  have h3 := dist_translate_scaled_sum (u ⊞₂ a) b (v ⊞₂ a) b
  have h4 := dist_translate_scaled_sum u a v a
  simp only [dist_self, add_zero] at h1 h2 h3 h4
  linarith

open Classical in
theorem prime_family_galois_estimate {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.EncodingSizeBounds ω S n q) (hq' : w.EncodingSizeBounds ω S n q') (hlo_172 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (h_loc_15676 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {θ T : ℝ≥0} (hθ : (θ : ℝ) ≤ S) (hTS : (T : ℝ) = S)
    {Z : characteristic_locus → (α : σ) → mem_of_coordinate_extension w.D (q α)} {X' : characteristic_locus → (α : σ) → mem_of_coordinate_extension w.D (q' α)} {I I' : Finset prime_measure_index}
    (hd : Disjoint I I') (h_loc_11117 : siegel_uniformization_1 (exi_114 Z X')) (h_loc_18991 : observable_relation Z (fin_110 I)) (h_loc_2342 : observable_relation (fin_110 I) Z)
    (hXI : observable_relation X' (fin_110 I')) (hIX : observable_relation (fin_110 I') X') {y₀ : w.W.M.F} {f₀ : Nat.Primes → ℝ}
    (h_arg_7382 : ∀ P ∈ ω.S, ∀ E : σ × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_residue_condition_1 P n (local_component_lifting S) E (conjugate_coordinates w fun α o => translate_coordinates (w.is_transcendence_basis_sum_elim 1) (Z o α) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X' o α))) →
        dist (w.dist_le_of_rare_residue_error P y₀) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E) ≤ f₀ P)
    (y : w.W.M.F) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_residue_condition_1 P n (4 * local_component_lifting S) E (conjugate_coordinates w fun γ o => MatrixSplittingConditions.sum_observable Z X' γ o) ∧
      (dist (w.dist_le_of_rare_residue_error P y) ((((w.dist_le_of_rare_residue_error P y₀ ⊞₂ θ • witt_lift_matrix_condition (w.A.res P) X') ⊞₂ T • witt_lift_matrix_condition (w.A.res P) Z) ⊞₂
          T • finite_coordinate_element (w.A.res P) I) ⊞₂ θ • finite_coordinate_element (w.A.res P) I') ≤ S⁻¹ ^ 8 →
        dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (galois_sum_weight a θ P) E) ≤ f₀ P + S⁻¹ ^ 2) := by
  classical
  have h_loc_2220 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.GeneratedFunctionAlgebra ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.elliptic_relation_descent
  have h_le_1564 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have := (Nat.cast_nonneg (Fintype.card (σ × (L ≃ₐ[ℚ] L))) : (0 : ℝ) ≤ _); linarith
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have h1 : (Fintype.card σ : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      rw [Fintype.card_prod]; exact_mod_cast Nat.le_mul_of_pos_right _ hG
    linarith
  have h_loc_6126 : 0 ≤ com_125.local_component_lifting S := by unfold com_125.local_component_lifting; positivity
  have h_le_670 : com_125.local_component_lifting S ≤ 1 / 10 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    unfold com_125.local_component_lifting
    calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 10 := by rw [pow_one]; linarith
  have h_le_3309 : S * com_125.local_component_lifting S ≤ 1 / 100 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    have : S * com_125.local_component_lifting S = S⁻¹ ^ 19 := by unfold com_125.local_component_lifting; field_simp
    rw [this]
    calc S⁻¹ ^ 19 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by rw [pow_one]; linarith
  have h_le_1396 : com_125.local_component_lifting S ≤ S * com_125.local_component_lifting S := le_mul_of_one_le_left h_loc_6126 (by linarith)
  have h_loc_6700 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
  have height_ratio_le : ∀ x y : ℝ, 0 ≤ x → x * S ^ 20 ≤ y → x / y ≤ com_125.local_component_lifting S := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hx with hx0 | hx0
    · rw [← hx0, zero_div]; exact h_loc_6126
    have hy : 0 < y := lt_of_lt_of_le (by positivity) hxy
    rw [div_le_iff₀ hy]
    unfold com_125.local_component_lifting
    rw [inv_pow]
    calc x = (S ^ 20)⁻¹ * (x * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * y := mul_le_mul_of_nonneg_left hxy (by positivity)
  have hSp : P ∈ w.GermExpressionBound := hω hP
  have h_le_1176 : 7 ≤ (P : ℕ) := ω.seven_le_mem P hP
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  have h_loc_8499 : siegel_uniformization_1 Z := (uniform_pair_iff.1 h_loc_11117).1
  have h_loc_20584 : siegel_uniformization_1 X' := (uniform_pair_iff.1 h_loc_11117).2.1
  have h_loc_10235 : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    (le_mul_of_one_le_right (Nat.cast_nonneg _) h_loc_6700).trans (hlo_172 α)
  have h_loc_7718 : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
    rw [Nat.cast_pow]; exact h_loc_15676 α P hP
  have h_loc_22892 : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ com_125.local_component_lifting S := fun α =>
    height_ratio_le _ _ (by positivity) (h_loc_7718 α)
  have h_loc_10584 : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ com_125.local_component_lifting S := fun α =>
    height_ratio_le _ _ (by positivity) ((h_loc_7718 α).trans (h_loc_10235 α))
  have h_loc_1740 : ∀ α, (Fintype.card w.D : ℝ) * q' α / q α ≤ S * com_125.local_component_lifting S := fun α => by
    rw [mul_div_assoc]
    exact mul_le_mul hD (height_ratio_le _ _ (Nat.cast_nonneg _) (hlo_172 α)) (by positivity) hS0.le
  have h_loc_1533 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q α := fun α => by
    rw [Nat.cast_pow]; exact (hq α).2 P hP
  have h_loc_16088 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
    rw [Nat.cast_pow]; exact (hq' α).2 P hP
  obtain ⟨Θ, scale_eq_1, _, _, _, _, _, _, dec, exists_weight_space_decomposition, F, F', Q, Q', hinj, h_inj_67, h_mem_1416, h_loc_20523, hU, h_loc_12230, h_loc_24831⟩ :=
    residue_coordinate_coupling h_loc_11117 (m := (P : ℕ) ^ n) (fun α => com_125.MatrixSplittingConditions.le_of_scale_bound h_loc_2220 (h_loc_1533 α))
      (fun α => com_125.MatrixSplittingConditions.le_of_scale_bound h_loc_2220 (h_loc_16088 α))
  have h_loc_1940 := NumberFieldIntegration_3.uniformization_residue_quotient w hSp h_mem_1416 h_loc_20523 hU (t := 4 * com_125.local_component_lifting S)
    (fun α => (h_loc_12230 α).trans ((h_loc_10584 α).trans (by linarith)))
    (fun α => (h_loc_24831 α).trans ((h_loc_22892 α).trans (by linarith)))
  refine ⟨_, h_loc_1940, fun hlo_168 => ?_⟩
  obtain ⟨hA, -, exh_100⟩ := id ha
  have h_loc_21082 : ∀ i, nonnegative_function_family_bound n (a P i) := (hA P hP).1
  have h_ne_162 : ∀ i j μ, (a P i j μ : ℝ) ≤ S := (hA P hP).2
  have h_loc_25213 : (n : ℝ) * Real.log P ≤ S := exh_100 P hP
  have h_loc_3991 : ∀ α, ∀ P' ∈ ω.S, (P' : ℕ) ^ n ≤ q α := fun α P' hP' =>
    com_125.MatrixSplittingConditions.le_of_scale_bound h_loc_2220 (by rw [Nat.cast_pow]; exact (hq α).2 P' hP')
  have h_mem_2126 : ∀ α, ∀ P' ∈ ω.S, (Fintype.card w.D : ℝ) * (P' : ℝ) ^ n * S ^ 20 ≤ q α := fun α P' hP' =>
    (h_loc_15676 α P' hP').trans (h_loc_10235 α)
  obtain ⟨-, -, htP⟩ := prime_family_modulus_estimate (by linarith) hω ha h_loc_3991 h_mem_2126
    (X := fun α o => translate_coordinates (w.is_transcendence_basis_sum_elim 1) (Z o α) (com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X' o α))) (MatrixSplittingConditions.translated_basis_coordinates_uniform (w.is_transcendence_basis_sum_elim 1) h_loc_11117)
  obtain ⟨-, -, -, E'', h_loc_129⟩ := htP P hP
  obtain ⟨finite_family_of_valuation_bound, h_mem_1245⟩ := NumberFieldIntegration_3.residue_family_decomposition w hSp h_mem_1416 h_loc_20523 h_loc_11117 hU h_loc_12230 h_loc_24831
  have h_le_110 : 0 ≤ (n : ℝ) * Real.log P :=
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt P.2).le))
  have h_le_4696 : ∀ t h : ℝ, 0 ≤ int_to_lex_product t h := fun t h => Real.sqrt_nonneg _
  have h1 : dist (w.dist_le_of_rare_residue_error P y₀) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (fun i o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F o i.1) i.2 + real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F' o i.1) i.2)) ≤
      f₀ P + S⁻¹ ^ 4 := by
    have h_loc_20515 : ∀ i : σ × (L ≃ₐ[ℚ] L), thi_100 (fun o => E'' i o ≠ real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F o i.1) i.2 + real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F' o i.1) i.2) ≤
        com_125.local_component_lifting S + (com_125.local_component_lifting S + com_125.local_component_lifting S + S * com_125.local_component_lifting S) := fun i =>
      (com_125.MatrixSplittingConditions.disagreement_triangle_le (E'' i)
        (fun o => w.pow_100 P n (i.2 • com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1)
          (translate_coordinates (w.is_transcendence_basis_sum_elim 1) (Z o i.1) (com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X' o i.1)))))
        (fun o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F o i.1) i.2 + real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F' o i.1) i.2)).trans
          (add_le_add (h_loc_129.2 i) ((h_mem_1245 i.1 i.2).trans (by linarith [h_loc_10584 i.1, h_loc_22892 i.1, h_loc_1740 i.1])))
    have h_le_8549 := w.exists_derivation_over_algebraic_extension.weighted_residue_comparison P h_loc_21082 h_ne_162 h_loc_129.1 finite_family_of_valuation_bound (by positivity) (by linarith) h_loc_20515
    have h_loc_24339 : dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E'')
        (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (fun i o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F o i.1) i.2 + real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F' o i.1) i.2)) ≤ S⁻¹ ^ 4 := by
      refine h_le_8549.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_1564 (by linarith))
        (h_le_4696 _ _)).trans ?_)
      exact RealFieldEstimates.lex_weight_le_inv_fourth h_loc_2220 (by positivity) (by linarith) h_le_110 h_loc_25213
    calc dist (w.dist_le_of_rare_residue_error P y₀) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (fun i o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F o i.1) i.2 + real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F' o i.1) i.2))
        ≤ dist (w.dist_le_of_rare_residue_error P y₀) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E'') + dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E'')
            (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (fun i o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F o i.1) i.2 + real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F' o i.1) i.2)) :=
          dist_triangle _ _ _
      _ ≤ f₀ P + S⁻¹ ^ 4 := add_le_add (h_arg_7382 P hP E'' h_loc_129) h_loc_24339
  have h_mem_1862 : S⁻¹ ^ 19 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hct : (Fintype.card σ : ℝ) * com_125.local_component_lifting S ≤ S⁻¹ ^ 19 := by
    calc (Fintype.card σ : ℝ) * com_125.local_component_lifting S ≤ S * com_125.local_component_lifting S := mul_le_mul_of_nonneg_right hcard h_loc_6126
      _ = S⁻¹ ^ 19 := by unfold com_125.local_component_lifting; field_simp
  have h_loc_19970 : ∑ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ S⁻¹ ^ 19 :=
    (Finset.sum_le_sum fun α _ => h_loc_10584 α).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hct)
  have h_loc_4301 : ∑ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ S⁻¹ ^ 19 :=
    (Finset.sum_le_sum fun α _ => h_loc_22892 α).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hct)
  have h_mem_1333 := MatrixSplittingConditions.entropy_and_log_card_bounds h_loc_8499 hS0.le (fun α => (hq α).1) hcard
  have h_cont_93 := MatrixSplittingConditions.entropy_and_log_card_bounds h_loc_20584 hS0.le (fun α => (hq' α).1) hcard
  have h_loc_21374 : 0 ≤ Real.log (Fintype.card ((α : σ) → mem_of_coordinate_extension w.D (q α))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have h_le_5586 : 0 ≤ Real.log (Fintype.card ((α : σ) → mem_of_coordinate_extension w.D (q' α))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have h_inj_105 := (w.reduction_comp_galois hSp n).1
  have hη := (NumberFieldIntegration_3.siegel_uniformization_estimate (w.core P).W' (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) h_inj_105
    h_loc_8499 hinj (uniform_pair_iff.1 hU).1 h_loc_12230 (h_loc_19970.trans h_mem_1862)).trans
      (com_125.MatrixSplittingConditions.twice_lex_product_le h_loc_2220 (Finset.sum_nonneg fun α _ => by positivity) h_loc_19970 h_loc_21374 h_mem_1333.2)
  have complex_coordinates := (NumberFieldIntegration_3.siegel_uniformization_estimate (w.core P).W' (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) h_inj_105
    h_loc_20584 h_inj_67 (uniform_pair_iff.1 hU).2.1 h_loc_24831 (h_loc_4301.trans h_mem_1862)).trans
      (com_125.MatrixSplittingConditions.twice_lex_product_le h_loc_2220 (Finset.sum_nonneg fun α _ => by positivity) h_loc_4301 h_le_5586 h_cont_93.2)
  have h_loc_21583 : siegel_uniformization_1 (exi_114 (exi_114 (fun o (i : σ × (L ≃ₐ[ℚ] L)) => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F o i.1) i.2) Q)
      (exi_114 (fun o (i : σ × (L ≃ₐ[ℚ] L)) => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F' o i.1) i.2) Q')) := by
    let projection_relations_vanish : mem_of_coordinate_extension w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      Equiv.ofBijective _ (w.reduction_comp_galois hSp n)
    let Φ : (σ → mem_of_coordinate_extension w.D ((P : ℕ) ^ n)) ≃ (σ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      (Equiv.arrowCongr (Equiv.refl σ) projection_relations_vanish).trans (Equiv.curry _ _ _).symm
    convert FiniteMeasureModels.siegel_uniformization_comp_equiv hU
      ((Φ.prodCongr (Equiv.refl _)).prodCongr (Φ.prodCongr (Equiv.refl _))) using 1 <;> (funext o; rfl)
  have h_le_3913 : ∀ i j μ, a P i j μ ≤ T := fun i j μ => by
    rw [← NNReal.coe_le_coe, hTS]; exact h_ne_162 i j μ
  have h3 := w.exists_derivation_over_algebraic_extension.disjoint_prime_weight_estimate P h_le_1176 (θ := θ) h_loc_21082 (fun i μ => h_le_3913 i 0 μ) h_le_3913 hd h_loc_8499.1 h_loc_20584.1 h_loc_18991 h_loc_2342
    hXI hIX h_loc_21583 hη complex_coordinates
    (f := fun i z => w.pow_100 P n (i.2 • com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (z i.1)))
    (f' := fun i z => w.pow_100 P n (i.2 • com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (z i.1))) (τ' := com_125.local_component_lifting S) h_loc_6126 (by linarith)
    (fun i => (NumberFieldIntegration_3.decoded_coordinate_congruence w hSp h_mem_1416 (Q := Q) i.1 i.2).trans ((h_loc_12230 i.1).trans (h_loc_10584 i.1)))
    (fun i => (NumberFieldIntegration_3.decoded_coordinate_congruence w hSp h_loc_20523 (Q := Q') i.1 i.2).trans ((h_loc_24831 i.1).trans (h_loc_22892 i.1)))
  have h4 : 4 * S * Fintype.card (σ × (L ≃ₐ[ℚ] L)) * int_to_lex_product (2 * com_125.local_component_lifting S) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_1564 (by linarith)) (h_le_4696 _ _)).trans ?_
    exact scaled_entropy_error_le_inv_pow h_loc_2220 (by positivity) (by linarith) h_le_110 h_loc_25213
  have hsplit : w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (galois_sum_weight a θ P) (fun i o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n)
        (Sum.elim (fun α => F o α) (fun α => F' o α) i.1) i.2) =
      w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun i j μ => min (a P i j μ) θ) (fun i o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F o i.1) i.2) ⊞₂
        w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun i j μ => a P i j μ - θ) (fun i o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F' o i.1) i.2) := by
    have h_loc_5527 := ((prime_family_estimate_constant ha hσ θ).1 P hP).1
    rw [← com_125.FlatUltrafilterModel.prime_weights_reindex w.exists_derivation_over_algebraic_extension P n (Equiv.sumProdDistrib σ σ (L ≃ₐ[ℚ] L)).symm h_loc_5527 h_loc_1940.1]
    rw [com_125.FlatUltrafilterModel.sum_type_family_decomposition w.exists_derivation_over_algebraic_extension P h_le_1176 (fun k => h_loc_5527 _) ?_]
    · rfl
    · convert FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_1940.1
        (Equiv.arrowCongr (Equiv.sumProdDistrib σ σ (L ≃ₐ[ℚ] L)) (Equiv.refl (ZMod ((P : ℕ) ^ n)))) using 1 <;>
        (funext o; rfl)
  rw [hsplit]
  have h2 := dist_four_midpoints_le (w.dist_le_of_rare_residue_error P y₀)
    (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (fun i o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F o i.1) i.2 + real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F' o i.1) i.2))
    (θ • witt_lift_matrix_condition (w.A.res P) X') (T • witt_lift_matrix_condition (w.A.res P) Z) (T • finite_coordinate_element (w.A.res P) I) (θ • finite_coordinate_element (w.A.res P) I')
  have hfin := com_125.MatrixSplittingConditions.valuation_derivation_change_le (f := f₀ P) h_loc_2220 θ.2 hθ
  have h_loc_22623 := dist_triangle4 (w.dist_le_of_rare_residue_error P y)
    ((((w.dist_le_of_rare_residue_error P y₀ ⊞₂ θ • witt_lift_matrix_condition (w.A.res P) X') ⊞₂ T • witt_lift_matrix_condition (w.A.res P) Z) ⊞₂ T • finite_coordinate_element (w.A.res P) I) ⊞₂
      θ • finite_coordinate_element (w.A.res P) I')
    ((((w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (fun i o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F o i.1) i.2 + real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F' o i.1) i.2) ⊞₂
      θ • witt_lift_matrix_condition (w.A.res P) X') ⊞₂ T • witt_lift_matrix_condition (w.A.res P) Z) ⊞₂ T • finite_coordinate_element (w.A.res P) I) ⊞₂ θ • finite_coordinate_element (w.A.res P) I')
    (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun i j μ => min (a P i j μ) θ) (fun i o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F o i.1) i.2) ⊞₂
      w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun i j μ => a P i j μ - θ) (fun i o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (NumberFieldIntegration_3.lie_representation_of_adjoint_generation w P hSp n) (F' o i.1) i.2))
  rw [hTS] at h3
  have h5 := h_loc_22623.trans (add_le_add (add_le_add hlo_168 h2) h3)
  have abv_100 := h5.trans (add_le_add (add_le_add le_rfl h1)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
  exact abv_100.trans hfin

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.NumberFieldIntegration
