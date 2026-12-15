module
public import P.BaseChangeCompatibility_M95510
public import P.PrimeFamilyEstimate_M49943
public import P.NeZeroSumElim_M25000
public import P.UniformizationOfEncodingBounds_M73993
public import P.RationalScaleSumEstimate_M43166
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.EvalWeightedHomogeneousScale_M55214
public import P.HomogeneousSpanEqCoreRelation_M00286
public import P.UniformFamilyIntegralBound_M08896
public import P.RatioLeLocalLifting_M76368
public import P.EntropyAndLogCardBounds_M77563
public import P.DisjointPrimeWeightEstimate_M97267
public import P.SumStepEqFinsetSup_M36722
public import P.PrimePowerSumEqSumComponents_M87564
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.LexWeightLeInvFourth_M17650

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem dist_box_add_four_le {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (u v a b c d : X) :
    dist ((((u ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ((((v ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ≤ dist u v := by
  have h1 := dist_translate_scaled_sum (((u ⊞₂ a) ⊞₂ b) ⊞₂ c) d (((v ⊞₂ a) ⊞₂ b) ⊞₂ c) d
  have h2 := dist_translate_scaled_sum ((u ⊞₂ a) ⊞₂ b) c ((v ⊞₂ a) ⊞₂ b) c
  have h3 := dist_translate_scaled_sum (u ⊞₂ a) b (v ⊞₂ a) b
  have h4 := dist_translate_scaled_sum u a v a
  simp only [dist_self, add_zero] at h1 h2 h3 h4
  linarith

theorem FlatUltrafilterModel.BaseChangeCompatibility.split {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.EncodingSizeBounds ω S n q) (hq' : w.EncodingSizeBounds ω S n q')
    (hlo_172 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ 3 * G) (he : e ≤ 5 / 2)
    {β : L ≃ₐ[ℚ] L} (h : w.BaseChangeCompatibility ω S n a β q B e) :
    w.BaseChangeCompatibility ω S n (fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ)) β
      (Sum.elim q q') (B + S ^ 30) (e + 1 / S) := by
  classical
  have h_loc_2220 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.GeneratedFunctionAlgebra ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.elliptic_relation_descent
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have := (Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _); linarith
  have h_loc_6126 : 0 ≤ local_component_lifting S := by unfold local_component_lifting; positivity
  have h_le_670 : local_component_lifting S ≤ 1 / 10 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    unfold local_component_lifting
    calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 10 := by rw [pow_one]; linarith
  have h_le_3309 : S * local_component_lifting S ≤ 1 / 100 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    have : S * local_component_lifting S = S⁻¹ ^ 19 := by unfold local_component_lifting; field_simp
    rw [this]
    calc S⁻¹ ^ 19 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by rw [pow_one]; linarith
  have h_le_1396 : local_component_lifting S ≤ S * local_component_lifting S := le_mul_of_one_le_left h_loc_6126 (by linarith)
  obtain ⟨T, hTS⟩ : ∃ T : ℝ≥0, (T : ℝ) = S := ⟨S.toNNReal, Real.coe_toNNReal _ hS0.le⟩
  obtain ⟨Z, X', I, I', hd, h_loc_11117, h_loc_18991, h_loc_2342, hXI, hIX⟩ := MatrixSplittingConditions.exists_disjoint_uniformization (D := w.D) q q'
  have h_loc_8499 : siegel_uniformization_1 Z := (uniform_pair_iff.1 h_loc_11117).1
  have h_loc_20584 : siegel_uniformization_1 X' := (uniform_pair_iff.1 h_loc_11117).2.1
  have hst' := com_125.MatrixSplittingConditions.prime_family_estimate_truncate_left ha hσ θ
  have h_loc_4263 : w.EncodingSizeBounds ω S n (Sum.elim q q') := fun x => by
    cases x with
    | inl α => exact hq α
    | inr α => exact hq' α
  refine FlatUltrafilterModel.coordinate_extension_uniformization hst' hω (X := fun γ o => MatrixSplittingConditions.sum_observable Z X' γ o) (MatrixSplittingConditions.siegel_uniformization_joint_coordinates h_loc_11117) ?_
  obtain ⟨y₀, f₀, hy₀, hf₀, h_loc_11045, h_arg_7382⟩ :=
    h (fun α o => translate_coordinates (w.is_transcendence_basis_sum_elim β) (Z o α) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X' o α))) (MatrixSplittingConditions.translated_basis_coordinates_uniform (w.is_transcendence_basis_sum_elim β) h_loc_11117)
  have h_mem_1333 := MatrixSplittingConditions.entropy_and_log_card_bounds h_loc_8499 hS0.le (fun α => (hq α).1) hcard
  have h_cont_93 := MatrixSplittingConditions.entropy_and_log_card_bounds h_loc_20584 hS0.le (fun α => (hq' α).1) hcard
  have h_mem_1325 : H (fin_110 I) ≤ S ^ 2 := (entropy_le_of_observable h_loc_8499.1 h_loc_2342).trans h_mem_1333.1
  have h_le_8532 : H (fin_110 I') ≤ S ^ 2 := (entropy_le_of_observable h_loc_20584.1 hIX).trans h_cont_93.1
  obtain ⟨y, hy, h_loc_22551⟩ := w.local_approximation_of_regular_scale hreg hy₀ hB h_loc_8499.1 h_loc_20584.1 h_mem_1333.1 h_cont_93.1 h_mem_1325 h_le_8532 hθ hTS.le
  have key : ∀ P ∈ ω.S, ∃ E : σ ⊕ σ → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_residue_condition_1 P n (4 * local_component_lifting S) E (fun γ => w.conjugate_integer_family β (MatrixSplittingConditions.sum_observable Z X' γ)) ∧
      (dist (w.dist_le_of_rare_residue_error P y) ((((w.dist_le_of_rare_residue_error P y₀ ⊞₂ θ • witt_lift_matrix_condition (w.A.res P) X') ⊞₂ T • witt_lift_matrix_condition (w.A.res P) Z) ⊞₂
          T • finite_coordinate_element (w.A.res P) I) ⊞₂ θ • finite_coordinate_element (w.A.res P) I') ≤ S⁻¹ ^ 8 →
        dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (Sum.elim (fun α i μ => min (a P α i μ) θ)
          (fun α i μ => a P α i μ - θ)) E) ≤ f₀ P + S⁻¹ ^ 2) := by
    intro P hP
    have hSp : P ∈ w.GermExpressionBound := hω hP
    have h_le_1176 : 7 ≤ (P : ℕ) := ω.seven_le_mem P hP
    have hrd : ∀ x : 𝓞 L, w.pow_100 P n x = w.prime_power_reduction P hSp n x := fun x => w.prime_power_sum_eq_sum_components hSp n x
    have hρ : ∃ j, IsUnit (w.prime_power_reduction P hSp n (w.is_transcendence_basis_sum_elim β j)) := by
      obtain ⟨j, hj⟩ := w.exists_unit_basis_image hSp β n
      exact ⟨j, by rwa [hrd] at hj⟩
    have h_loc_1533 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q α := fun α => by
      rw [Nat.cast_pow]; exact (hq α).2 P hP
    have h_loc_16088 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
      rw [Nat.cast_pow]; exact (hq' α).2 P hP
    have h_loc_13512 : ∀ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ local_component_lifting S / 4 := fun α =>
      com_125.MatrixSplittingConditions.ratio_le_local_lifting_1 hS0 (Nat.cast_nonneg _) (h_loc_1533 α)
    have h_loc_240 : ∀ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ local_component_lifting S / 4 := fun α =>
      com_125.MatrixSplittingConditions.ratio_le_local_lifting_1 hS0 (Nat.cast_nonneg _) (h_loc_16088 α)
    have h_loc_18293 : ∀ α, (q' α : ℝ) / q α ≤ local_component_lifting S := fun α =>
      com_125.MatrixSplittingConditions.ratio_le_local_lifting hS0 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q' α))) (hlo_172 α)
    have h_loc_1740 : ∀ α, (Fintype.card w.D : ℝ) * q' α / q α ≤ S * local_component_lifting S := fun α => by
      rw [mul_div_assoc]
      exact mul_le_mul hD (h_loc_18293 α) (by positivity) hS0.le
    obtain ⟨Θ, scale_eq_1, _, _, _, _, _, _, dec, exists_weight_space_decomposition, F, F', Q, Q', hinj, h_inj_67, h_mem_1416, h_loc_20523, hU, h_loc_12230, h_loc_24831⟩ :=
      MatrixSplittingConditions.uniform_residue_family_split (w.is_transcendence_basis_sum_elim β) (w.prime_power_reduction P hSp n) hρ h_loc_11117
        (fun α => com_125.MatrixSplittingConditions.le_of_scale_bound h_loc_2220 (h_loc_1533 α)) (fun α => com_125.MatrixSplittingConditions.le_of_scale_bound h_loc_2220 (h_loc_16088 α))
    have h_loc_1940 := MatrixSplittingConditions.decoded_residue_uniformity (w.is_transcendence_basis_sum_elim β) (w.prime_power_reduction P hSp n) h_mem_1416 h_loc_20523 hU h_loc_12230 h_loc_24831 (t := 4 * local_component_lifting S)
      (fun α => (h_loc_13512 α).trans (by linarith)) (fun α => (h_loc_240 α).trans (by linarith))
    have h_ne_zero_1026 : w.prime_power_residue_condition_1 P n (4 * local_component_lifting S) (fun γ => Sum.elim (fun α o => F o α) (fun α o => F' o α) γ)
        (fun γ => w.conjugate_integer_family β (MatrixSplittingConditions.sum_observable Z X' γ)) :=
      ⟨h_loc_1940.1, fun γ => by simpa only [hrd] using h_loc_1940.2 γ⟩
    refine ⟨_, h_ne_zero_1026, fun hlo_168 => ?_⟩
    obtain ⟨-, -, htP⟩ := uniformization_of_encoding_bounds w (β := β) (by linarith) hω ha hq
      (X := fun α o => translate_coordinates (w.is_transcendence_basis_sum_elim β) (Z o α) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X' o α))) (MatrixSplittingConditions.translated_basis_coordinates_uniform (w.is_transcendence_basis_sum_elim β) h_loc_11117)
    obtain ⟨h_loc_21082, h_ne_162, h_loc_25213, E'', h_loc_129⟩ := htP P hP
    obtain ⟨finite_family_of_valuation_bound, h_mem_1245⟩ := MatrixSplittingConditions.decoded_residue_pair_bound (w.is_transcendence_basis_sum_elim β) (w.prime_power_reduction P hSp n) h_mem_1416 h_loc_20523 h_loc_11117 hU h_loc_12230 h_loc_24831
    have h_loc_7456 : ∀ α, thi_100 (fun o => F o α + F' o α ≠
        w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (translate_coordinates (w.is_transcendence_basis_sum_elim β) (Z o α) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X' o α))))) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q α + (((P : ℕ) ^ n : ℕ) : ℝ) / q' α +
          (Fintype.card w.D : ℝ) * q' α / q α := fun α => by
      simpa only [hrd] using h_mem_1245 α
    have h_le_110 : 0 ≤ (n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt P.2).le))
    have h_le_4696 : ∀ t h : ℝ, 0 ≤ int_to_lex_product t h := fun t h => Real.sqrt_nonneg _
    have h1 : dist (w.dist_le_of_rare_residue_error P y₀) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (fun α o => F o α + F' o α)) ≤ f₀ P + S⁻¹ ^ 4 := by
      have h_loc_20515 : ∀ α, thi_100 (fun o => E'' α o ≠ F o α + F' o α) ≤
          local_component_lifting S + (local_component_lifting S / 4 + local_component_lifting S / 4 + S * local_component_lifting S) :=
        fun α => (com_125.MatrixSplittingConditions.disagreement_triangle_le (E'' α)
          (fun o => w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (translate_coordinates (w.is_transcendence_basis_sum_elim β) (Z o α) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X' o α)))))
          (fun o => F o α + F' o α)).trans
            (add_le_add (h_loc_129.2 α) ((h_loc_7456 α).trans (by linarith [h_loc_13512 α, h_loc_240 α, h_loc_1740 α])))
      have h_le_8549 := w.exists_derivation_over_algebraic_extension.weighted_residue_comparison P h_loc_21082 h_ne_162 h_loc_129.1 finite_family_of_valuation_bound (by positivity)
        (by linarith) h_loc_20515
      have h_loc_24339 : dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E'') (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (fun α o => F o α + F' o α)) ≤
          S⁻¹ ^ 4 := by
        refine h_le_8549.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith))
          (h_le_4696 _ _)).trans ?_)
        exact RealFieldEstimates.lex_weight_le_inv_fourth h_loc_2220 (by positivity) (by linarith) h_le_110 h_loc_25213
      calc dist (w.dist_le_of_rare_residue_error P y₀) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (fun α o => F o α + F' o α))
          ≤ dist (w.dist_le_of_rare_residue_error P y₀) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E'') +
              dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E'') (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (fun α o => F o α + F' o α)) :=
            dist_triangle _ _ _
        _ ≤ f₀ P + S⁻¹ ^ 4 := add_le_add (h_arg_7382 P hP E'' h_loc_129) h_loc_24339
    have h_loc_3372 : siegel_uniformization_1 (exi_114 F Q) := (uniform_pair_iff.1 hU).1
    have h_loc_8313 : siegel_uniformization_1 (exi_114 F' Q') := (uniform_pair_iff.1 hU).2.1
    have h_loc_19970 : ∑ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ S⁻¹ ^ 19 :=
      (Finset.sum_le_sum fun α _ => h_loc_13512 α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact com_125.MatrixSplittingConditions.inverse_power_error_le_2 h_loc_2220 (Nat.cast_nonneg _) hcard)
    have h_loc_4301 : ∑ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ S⁻¹ ^ 19 :=
      (Finset.sum_le_sum fun α _ => h_loc_240 α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact com_125.MatrixSplittingConditions.inverse_power_error_le_2 h_loc_2220 (Nat.cast_nonneg _) hcard)
    have h_mem_1862 : S⁻¹ ^ 19 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    have h_loc_21374 : 0 ≤ Real.log (Fintype.card ((α : σ) → mem_of_coordinate_extension w.D (q α))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have h_le_5586 : 0 ≤ Real.log (Fintype.card ((α : σ) → mem_of_coordinate_extension w.D (q' α))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hη : dist (witt_lift_matrix_condition (w.core P).W' Z) (witt_lift_matrix_condition (w.core P).W' (exi_114 F Q)) ≤ S⁻¹ ^ 6 :=
      (MatrixSplittingConditions.injective_coordinate_decoding_relation _ h_loc_8499 hinj h_loc_3372 h_loc_12230 (h_loc_19970.trans h_mem_1862)).trans
        (com_125.MatrixSplittingConditions.twice_lex_product_le h_loc_2220 (Finset.sum_nonneg fun α _ => by positivity) h_loc_19970 h_loc_21374 h_mem_1333.2)
    have complex_coordinates : dist (witt_lift_matrix_condition (w.core P).W' X') (witt_lift_matrix_condition (w.core P).W' (exi_114 F' Q')) ≤ S⁻¹ ^ 6 :=
      (MatrixSplittingConditions.injective_coordinate_decoding_relation _ h_loc_20584 h_inj_67 h_loc_8313 h_loc_24831 (h_loc_4301.trans h_mem_1862)).trans
        (com_125.MatrixSplittingConditions.twice_lex_product_le h_loc_2220 (Finset.sum_nonneg fun α _ => by positivity) h_loc_4301 h_le_5586 h_cont_93.2)
    have h_le_3913 : ∀ α i μ, a P α i μ ≤ T := fun α i μ => by
      rw [← NNReal.coe_le_coe, hTS]; exact h_ne_162 α i μ
    have h3 := w.exists_derivation_over_algebraic_extension.disjoint_prime_weight_estimate P h_le_1176 (θ := θ) h_loc_21082 (fun α μ => h_le_3913 α 0 μ) h_le_3913 hd h_loc_8499.1 h_loc_20584.1 h_loc_18991 h_loc_2342 hXI hIX
      hU hη complex_coordinates
      (f := fun α z => w.prime_power_reduction P hSp n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (z α)))
      (f' := fun α z => w.prime_power_reduction P hSp n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (z α))) (τ' := local_component_lifting S / 4) (by positivity)
      (by linarith)
      (fun α => (MatrixSplittingConditions.coordinate_decoding_relation (w.is_transcendence_basis_sum_elim β) (w.prime_power_reduction P hSp n) h_mem_1416 h_loc_12230 α).trans (h_loc_13512 α))
      (fun α => (MatrixSplittingConditions.coordinate_decoding_relation (w.is_transcendence_basis_sum_elim β) (w.prime_power_reduction P hSp n) h_loc_20523 h_loc_24831 α).trans (h_loc_240 α))
    have h4 : 4 * S * Fintype.card σ * int_to_lex_product (2 * (local_component_lifting S / 4)) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith)) (h_le_4696 _ _)).trans ?_
      exact scaled_entropy_error_le_inv_pow h_loc_2220 (by positivity) (by linarith) h_le_110 h_loc_25213
    have hsplit : w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ))
        (fun γ => Sum.elim (fun α o => F o α) (fun α o => F' o α) γ) =
        w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun α i μ => min (a P α i μ) θ) (fun α o => F o α) ⊞₂
          w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun α i μ => a P α i μ - θ) (fun α o => F' o α) :=
      com_125.FlatUltrafilterModel.sum_type_family_decomposition w.exists_derivation_over_algebraic_extension P h_le_1176 (hst'.1 P hP).1 h_loc_1940.1
    rw [hsplit]
    have h2 := dist_box_add_four_le (w.dist_le_of_rare_residue_error P y₀) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (fun α o => F o α + F' o α))
      (θ • witt_lift_matrix_condition (w.A.res P) X') (T • witt_lift_matrix_condition (w.A.res P) Z) (T • finite_coordinate_element (w.A.res P) I) (θ • finite_coordinate_element (w.A.res P) I')
    have hfin := com_125.MatrixSplittingConditions.valuation_derivation_change_le (f := f₀ P) h_loc_2220 θ.2 hθ
    have h_loc_22623 := dist_triangle4 (w.dist_le_of_rare_residue_error P y)
      ((((w.dist_le_of_rare_residue_error P y₀ ⊞₂ θ • witt_lift_matrix_condition (w.A.res P) X') ⊞₂ T • witt_lift_matrix_condition (w.A.res P) Z) ⊞₂ T • finite_coordinate_element (w.A.res P) I) ⊞₂
        θ • finite_coordinate_element (w.A.res P) I')
      ((((w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (fun α o => F o α + F' o α) ⊞₂ θ • witt_lift_matrix_condition (w.A.res P) X') ⊞₂
        T • witt_lift_matrix_condition (w.A.res P) Z) ⊞₂ T • finite_coordinate_element (w.A.res P) I) ⊞₂ θ • finite_coordinate_element (w.A.res P) I')
      (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun α i μ => min (a P α i μ) θ) (fun α o => F o α) ⊞₂
          w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun α i μ => a P α i μ - θ) (fun α o => F' o α))
    rw [hTS] at h3
    have h5 := h_loc_22623.trans (add_le_add (add_le_add hlo_168 h2) h3)
    have abv_100 := h5.trans (add_le_add (add_le_add le_rfl h1)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
    exact abv_100.trans hfin
  choose! E hE nonvanishing_on_closed_ball_of_frequently using key
  refine w.rational_scale_sum_estimate hreg (uniformization_of_encoding_bounds w (by linarith) hω hst' h_loc_4263 (MatrixSplittingConditions.siegel_uniformization_joint_coordinates h_loc_11117)) hy le_rfl E hE
    hf₀ (by linarith) h_loc_11045 ?_
  exact indexed_polynomial_family_parameter_condition.hol_101.mono ω h_loc_22551 le_rfl fun P hP hg => nonvanishing_on_closed_ball_of_frequently P hP hg

end com_125.Field.Quantitative_1
