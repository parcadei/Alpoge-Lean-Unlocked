module
public import P.PrimeFamilyEstimate_M49943
public import P.NeZeroSumElim_M25000
public import P.UniformizationOfEncodingBounds_M64431
public import P.RationalScaleSumEstimate_M05123
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.EvalWeightedHomogeneousScale_M70872
public import P.EventuallyPlaneIntegralEstimate_M47195
public import P.HomogeneousSpanEqCoreRelation_M00286
public import P.UniformFamilyIntegralBound_M08896
public import P.RatioLeLocalLifting_M76368
public import P.EventFunctionalMono_M01626
public import P.DisjointPrimeWeightEstimate_M97267
public import P.SumStepEqFinsetSup_M97531

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem dist_box_add_four_le {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (u v a b c d : X) :
    dist ((((u ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ((((v ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ≤ dist u v := by
  have h1 := dist_translate_scaled_sum (((u ⊞₂ a) ⊞₂ b) ⊞₂ c) d (((v ⊞₂ a) ⊞₂ b) ⊞₂ c) d
  have h2 := dist_translate_scaled_sum ((u ⊞₂ a) ⊞₂ b) c ((v ⊞₂ a) ⊞₂ b) c
  have h3 := dist_translate_scaled_sum (u ⊞₂ a) b (v ⊞₂ a) b
  have h4 := dist_translate_scaled_sum u a v a
  simp only [dist_self, add_zero] at h1 h2 h3 h4
  linarith

theorem FlatUltrafilterModel.BaseChangeCompatibility.split {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : EncodingSizeBounds ω S n q) (hq' : EncodingSizeBounds ω S n q')
    (hlo_172 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ 3 * G) (he : e ≤ 5 / 2)
    (h : w.BaseChangeCompatibility ω S n a q B e) :
    w.BaseChangeCompatibility ω S n (fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ))
      (Sum.elim q q') (B + S ^ 30) (e + 1 / S) := by
  classical
  have h_loc_2220 : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have := (Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _); linarith
  have h_loc_6126 : 0 ≤ local_component_lifting S := by unfold local_component_lifting; positivity
  have h_le_670 : local_component_lifting S ≤ 1 / 10 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    unfold local_component_lifting
    calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 10 := by rw [pow_one]; linarith
  obtain ⟨T, hTS⟩ : ∃ T : ℝ≥0, (T : ℝ) = S := ⟨S.toNNReal, Real.coe_toNNReal _ hS0.le⟩
  obtain ⟨Z, X', I, I', hd, h_loc_11117, h_loc_18991, h_loc_2342, hXI, hIX⟩ := MatrixSplittingConditions.exists_reindex_disjoint_dependencies q q'
  have h_loc_8499 : siegel_uniformization_1 Z := (uniform_pair_iff.1 h_loc_11117).1
  have h_loc_20584 : siegel_uniformization_1 X' := (uniform_pair_iff.1 h_loc_11117).2.1
  have hst' := MatrixSplittingConditions.prime_family_estimate_truncate_left ha hσ θ
  have h_loc_4263 := MatrixSplittingConditions.encoding_bounds_sum_elim hq hq'
  refine FlatUltrafilterModel.coordinate_extension_uniformization hst' (MatrixSplittingConditions.siegel_uniformization_trace_residues h_loc_11117) ?_
  obtain ⟨y₀, f₀, hy₀, hf₀, h_loc_11045, h_arg_7382⟩ :=
    h (fun α => valuation_of_directional_difference (fun o => Z o α) (exists_uniform_adjoint_residual_bound fun o => X' o α)) (MatrixSplittingConditions.siegel_uniformization_unit_shear h_loc_11117)
  have h_mem_1333 := MatrixSplittingConditions.entropy_and_log_card_le_sq h_loc_8499 hS0.le (fun α => (hq α).1) hcard
  have h_cont_93 := MatrixSplittingConditions.entropy_and_log_card_le_sq h_loc_20584 hS0.le (fun α => (hq' α).1) hcard
  have h_mem_1325 : H (fin_110 I) ≤ S ^ 2 := (entropy_le_of_observable h_loc_8499.1 h_loc_2342).trans h_mem_1333.1
  have h_le_8532 : H (fin_110 I') ≤ S ^ 2 := (entropy_le_of_observable h_loc_20584.1 hIX).trans h_cont_93.1
  obtain ⟨y, hy, h_loc_22551⟩ := w.local_approximation_of_regular_scale hreg hy₀ hB h_loc_8499.1 h_loc_20584.1 h_mem_1333.1 h_cont_93.1 h_mem_1325 h_le_8532 hθ hTS.le
  have key : ∀ P ∈ ω.S, ∃ E : σ ⊕ σ → characteristic_locus → ZMod ((P : ℕ) ^ n),
      prime_power_residue_condition_1 (4 * local_component_lifting S) E (fun β => exists_uniform_adjoint_residual_bound (MatrixSplittingConditions.sum_residue_family Z X' β)) ∧
      (dist (w.A.map_105 P y) ((((w.A.map_105 P y₀ ⊞₂ θ • witt_lift_matrix_condition (w.A.res P) X') ⊞₂ T • witt_lift_matrix_condition (w.A.res P) Z) ⊞₂
          T • finite_coordinate_element (w.A.res P) I) ⊞₂ θ • finite_coordinate_element (w.A.res P) I') ≤ S⁻¹ ^ 8 →
        dist (w.A.map_105 P y) (w.homogeneous_mem_span_of_degree_gt P n (Sum.elim (fun α i μ => min (a P α i μ) θ)
          (fun α i μ => a P α i μ - θ)) E) ≤ f₀ P + S⁻¹ ^ 2) := by
    intro P hP
    have h_le_1176 : 7 ≤ (P : ℕ) := ω.seven_le_mem P hP
    have h_loc_1533 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q α := fun α => by
      rw [Nat.cast_pow]; exact (hq α).2 P hP
    have h_loc_16088 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
      rw [Nat.cast_pow]; exact (hq' α).2 P hP
    have h_loc_13512 : ∀ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ local_component_lifting S / 4 := fun α =>
      MatrixSplittingConditions.ratio_le_local_lifting_1 hS0 (Nat.cast_nonneg _) (h_loc_1533 α)
    have h_loc_240 : ∀ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ local_component_lifting S / 4 := fun α =>
      MatrixSplittingConditions.ratio_le_local_lifting_1 hS0 (Nat.cast_nonneg _) (h_loc_16088 α)
    have h_loc_18293 : ∀ α, (q' α : ℝ) / q α ≤ local_component_lifting S := fun α =>
      MatrixSplittingConditions.ratio_le_local_lifting hS0 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q' α))) (hlo_172 α)
    obtain ⟨F, F', Q, Q', hU, h_loc_12230, h_loc_24831⟩ := MatrixSplittingConditions.exists_residue_quotient_decomposition h_loc_11117
      (fun α => MatrixSplittingConditions.le_of_scale_bound h_loc_2220 (h_loc_1533 α)) (fun α => MatrixSplittingConditions.le_of_scale_bound h_loc_2220 (h_loc_16088 α))
    have h_loc_1940 := MatrixSplittingConditions.uniformization_residue_quotient hU h_loc_12230 h_loc_24831 (t := 4 * local_component_lifting S) (fun α => (h_loc_13512 α).trans (by linarith))
      (fun α => (h_loc_240 α).trans (by linarith))
    refine ⟨_, h_loc_1940, fun hlo_168 => ?_⟩
    obtain ⟨-, -, htP⟩ := uniformization_of_encoding_bounds (by linarith) ha hq (MatrixSplittingConditions.siegel_uniformization_unit_shear h_loc_11117)
    obtain ⟨h_loc_21082, h_ne_162, h_loc_25213, E'', h_loc_129⟩ := htP P hP
    obtain ⟨finite_family_of_valuation_bound, h_mem_1245⟩ := MatrixSplittingConditions.residue_digits_injective_1 h_loc_11117 hU h_loc_12230 h_loc_24831
    have h_le_110 : 0 ≤ (n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt P.2).le))
    have h_le_4696 : ∀ t h : ℝ, 0 ≤ int_to_lex_product t h := fun t h => Real.sqrt_nonneg _
    have h1 : dist (w.A.map_105 P y₀) (w.homogeneous_mem_span_of_degree_gt P n (a P) (fun α o => F o α + F' o α)) ≤ f₀ P + S⁻¹ ^ 4 := by
      have h_loc_20515 : ∀ α, thi_100 (fun o => E'' α o ≠ F o α + F' o α) ≤ local_component_lifting S + (local_component_lifting S / 4 + local_component_lifting S / 4 + local_component_lifting S) :=
        fun α => (MatrixSplittingConditions.disagreement_triangle_le (E'' α) (derivation_residue_set _ (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (fun o => Z o α) (exists_uniform_adjoint_residual_bound fun o => X' o α))))
          (fun o => F o α + F' o α)).trans
            (add_le_add (h_loc_129.2 α) ((h_mem_1245 α).trans (by linarith [h_loc_13512 α, h_loc_240 α, h_loc_18293 α])))
      have h_le_8549 := w.weighted_residue_comparison P h_loc_21082 h_ne_162 h_loc_129.1 finite_family_of_valuation_bound (by positivity)
        (by linarith) h_loc_20515
      have h_loc_24339 : dist (w.homogeneous_mem_span_of_degree_gt P n (a P) E'') (w.homogeneous_mem_span_of_degree_gt P n (a P) (fun α o => F o α + F' o α)) ≤ S⁻¹ ^ 4 := by
        refine h_le_8549.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith))
          (h_le_4696 _ _)).trans ?_)
        exact scaled_entropy_error_le_inv_pow h_loc_2220 (by positivity) (by linarith) h_le_110 h_loc_25213
      calc dist (w.A.map_105 P y₀) (w.homogeneous_mem_span_of_degree_gt P n (a P) (fun α o => F o α + F' o α))
          ≤ dist (w.A.map_105 P y₀) (w.homogeneous_mem_span_of_degree_gt P n (a P) E'') +
              dist (w.homogeneous_mem_span_of_degree_gt P n (a P) E'') (w.homogeneous_mem_span_of_degree_gt P n (a P) (fun α o => F o α + F' o α)) := dist_triangle _ _ _
        _ ≤ f₀ P + S⁻¹ ^ 4 := add_le_add (h_arg_7382 P hP E'' h_loc_129) h_loc_24339
    have h_loc_3372 : siegel_uniformization_1 (exi_114 F Q) := (uniform_pair_iff.1 hU).1
    have h_loc_8313 : siegel_uniformization_1 (exi_114 F' Q') := (uniform_pair_iff.1 hU).2.1
    have h_loc_19970 : ∑ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ S⁻¹ ^ 19 :=
      (Finset.sum_le_sum fun α _ => h_loc_13512 α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact MatrixSplittingConditions.inverse_power_error_le_2 h_loc_2220 (Nat.cast_nonneg _) hcard)
    have h_loc_4301 : ∑ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ S⁻¹ ^ 19 :=
      (Finset.sum_le_sum fun α _ => h_loc_240 α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact MatrixSplittingConditions.inverse_power_error_le_2 h_loc_2220 (Nat.cast_nonneg _) hcard)
    have h_mem_1862 : S⁻¹ ^ 19 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    have h_loc_21374 : 0 ≤ Real.log (Fintype.card ((α : σ) → ZMod (q α))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have h_le_5586 : 0 ≤ Real.log (Fintype.card ((α : σ) → ZMod (q' α))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hη : dist (witt_lift_matrix_condition (w.core P).W' Z) (witt_lift_matrix_condition (w.core P).W' (exi_114 F Q)) ≤ S⁻¹ ^ 6 :=
      (MatrixSplittingConditions.siegel_uniformization_estimate _ h_loc_8499 h_loc_3372 h_loc_12230 (h_loc_19970.trans h_mem_1862)).trans
        (MatrixSplittingConditions.twice_lex_product_le h_loc_2220 (Finset.sum_nonneg fun α _ => by positivity) h_loc_19970 h_loc_21374 h_mem_1333.2)
    have complex_coordinates : dist (witt_lift_matrix_condition (w.core P).W' X') (witt_lift_matrix_condition (w.core P).W' (exi_114 F' Q')) ≤ S⁻¹ ^ 6 :=
      (MatrixSplittingConditions.siegel_uniformization_estimate _ h_loc_20584 h_loc_8313 h_loc_24831 (h_loc_4301.trans h_mem_1862)).trans
        (MatrixSplittingConditions.twice_lex_product_le h_loc_2220 (Finset.sum_nonneg fun α _ => by positivity) h_loc_4301 h_le_5586 h_cont_93.2)
    have h_le_3913 : ∀ α i μ, a P α i μ ≤ T := fun α i μ => by
      rw [← NNReal.coe_le_coe, hTS]; exact h_ne_162 α i μ
    have h3 := w.disjoint_prime_weight_estimate P h_le_1176 (θ := θ) h_loc_21082 (fun α μ => h_le_3913 α 0 μ) h_le_3913 hd h_loc_8499.1 h_loc_20584.1 h_loc_18991 h_loc_2342 hXI hIX hU hη complex_coordinates
      (f := fun β z => (((z β).val : ℕ) : ZMod ((P : ℕ) ^ n)))
      (f' := fun β z => (((z β).val : ℕ) : ZMod ((P : ℕ) ^ n))) (τ' := local_component_lifting S / 4) (by positivity)
      (by linarith)
      (fun α => (MatrixSplittingConditions.residual_ne_add_modulus h_loc_12230 α).trans (h_loc_13512 α))
      (fun α => (MatrixSplittingConditions.residual_ne_add_modulus h_loc_24831 α).trans (h_loc_240 α))
    have h4 : 4 * S * Fintype.card σ * int_to_lex_product (2 * (local_component_lifting S / 4)) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith)) (h_le_4696 _ _)).trans ?_
      exact scaled_entropy_error_le_inv_pow h_loc_2220 (by positivity) (by linarith) h_le_110 h_loc_25213
    have hsplit : w.homogeneous_mem_span_of_degree_gt P n (Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ))
        (fun β => Sum.elim (fun α o => F o α) (fun α o => F' o α) β) =
        w.homogeneous_mem_span_of_degree_gt P n (fun α i μ => min (a P α i μ) θ) (fun α o => F o α) ⊞₂
          w.homogeneous_mem_span_of_degree_gt P n (fun α i μ => a P α i μ - θ) (fun α o => F' o α) :=
      FlatUltrafilterModel.sum_type_family_decomposition w P h_le_1176 (hst'.1 P hP).1 h_loc_1940.1
    rw [hsplit]
    have h2 := dist_box_add_four_le (w.A.map_105 P y₀) (w.homogeneous_mem_span_of_degree_gt P n (a P) (fun α o => F o α + F' o α))
      (θ • witt_lift_matrix_condition (w.A.res P) X') (T • witt_lift_matrix_condition (w.A.res P) Z) (T • finite_coordinate_element (w.A.res P) I) (θ • finite_coordinate_element (w.A.res P) I')
    have hfin := MatrixSplittingConditions.valuation_derivation_change_le (f := f₀ P) h_loc_2220 θ.2 hθ
    have h_loc_22623 := dist_triangle4 (w.A.map_105 P y)
      ((((w.A.map_105 P y₀ ⊞₂ θ • witt_lift_matrix_condition (w.A.res P) X') ⊞₂ T • witt_lift_matrix_condition (w.A.res P) Z) ⊞₂ T • finite_coordinate_element (w.A.res P) I) ⊞₂
        θ • finite_coordinate_element (w.A.res P) I')
      ((((w.homogeneous_mem_span_of_degree_gt P n (a P) (fun α o => F o α + F' o α) ⊞₂ θ • witt_lift_matrix_condition (w.A.res P) X') ⊞₂ T • witt_lift_matrix_condition (w.A.res P) Z) ⊞₂
        T • finite_coordinate_element (w.A.res P) I) ⊞₂ θ • finite_coordinate_element (w.A.res P) I')
      (w.homogeneous_mem_span_of_degree_gt P n (fun α i μ => min (a P α i μ) θ) (fun α o => F o α) ⊞₂
          w.homogeneous_mem_span_of_degree_gt P n (fun α i μ => a P α i μ - θ) (fun α o => F' o α))
    rw [hTS] at h3
    have h5 := h_loc_22623.trans (add_le_add (add_le_add hlo_168 h2) h3)
    have abv_100 := h5.trans (add_le_add (add_le_add le_rfl h1) (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
    exact abv_100.trans hfin
  choose! E hE nonvanishing_on_closed_ball_of_frequently using key
  refine w.rational_scale_sum_estimate hreg (uniformization_of_encoding_bounds (by linarith) hst' h_loc_4263 (MatrixSplittingConditions.siegel_uniformization_trace_residues h_loc_11117)) hy le_rfl E hE
    hf₀ (by linarith) h_loc_11045 ?_
  exact indexed_polynomial_family_parameter_condition.hol_101.mono ω h_loc_22551 le_rfl fun P hP hg => nonvanishing_on_closed_ball_of_frequently P hP hg

end com_125
