module
public import P.AlgebraicIndependentOfAdjoinEqTop_M41141
import P.SignOrderOfMeasurableDepth_M69373
import P.BoundedParameterSetOfRelation_M69768
import P.EquivariantPrimeWeightBound_M77657
import P.HomogeneousFormBound_M62594
import P.ConeOfNonnegativeFamily_M90789

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.IsSaturated_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

private theorem residue_bound_of_divisibility {r n : ℕ} {x y : (characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) → W.M.F} {δ δ' : ℝ}
    (h : observable_family_close δ x y) (hle : δ ≤ δ') : observable_family_close δ' x y := by
  intro E E' hE
  exact (h E E' hE).trans hle

private theorem valuation_pairing_eq_sum {σ : Type} [Fintype σ] [DecidableEq σ] (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) {n : ℕ}
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, com_125.nonnegative_function_family_bound n (A α)) {E : characteristic_locus → σ → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n A E) (witt_lift_matrix_condition W E) = ∑ α, com_125.Cone.paired_integrals_eq_diagonal p n (A α) := by
  classical
  have h_loc_10509 : ∀ α, siegel_uniformization_1 fun ω => E ω α := fun α => ((joint_iff_marginals_and_independence (E := fun α ω => E ω α)).1 hE).1 α
  have h_loc_18213 : ∀ α, observable_relation (fun ω => E ω α) E := fun α ω ω' h => congrFun h α
  have h_loc_18941 : ∀ α, matrix_family_bilinear_form (witt_lift_matrix_condition W E) (com_125.sum_filtration_increments S n (A α) fun ω => E ω α) = com_125.Cone.paired_integrals_eq_diagonal p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := com_125.Cone.trace_observable_equivalence hE (h_loc_10509 α) (h_loc_18213 α)
    rw [valuation_matrix_eq_of_same_fibers h₂ h₁]
    exact com_125.Cone.filtration_pairing_eq_diagonal S (hA α) (h_loc_10509 α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, bou_100 E (com_125.sum_filtration_increments S n (A α) fun ω => E ω α) :=
    fun α _ => ((com_125.Cone.equivariant_sum_filtration_increments S (hA α)).eqv.exists_base_coordinates_of_galois_stable_line (h_loc_10509 α)).mono (h_loc_18213 α)
  have h := (com_125.Cone.bilinear_form_list_fold hE (fun α => com_125.sum_filtration_increments S n (A α) fun ω => E ω α) _ hfix).2
  rw [matrix_family_pairing_comm]
  show matrix_family_bilinear_form _ (prime_power_fiber_scaling_finset_sum Finset.univ fun α => com_125.sum_filtration_increments S n (A α) fun ω => E ω α) = _
  rw [prime_power_fiber_scaling_finset_sum, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => h_loc_18941 α

private theorem coordinate_complexity_le_1 (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r - k + 1)) (j : ℕ) (μ : ℝ) :
    CoordinateComplexityBounds r (r - k) k f i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold CoordinateComplexityBounds
  split_ifs
  · exact Nat.cast_le.mpr (by omega)
  · positivity

private theorem coordinate_weight_le_six_mul_rank (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    finite_relation_data_of_height_bound r k (CoordinateComplexityBounds r (r - k) k f) i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold finite_relation_data_of_height_bound
  split_ifs
  · exact coordinate_complexity_le_1 r k f _ j μ
  · positivity

private theorem column_coefficient_le (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    sign_order_data_sup_range r k f i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold sign_order_data_sup_range
  exact Finset.sup_le fun k' _ => coordinate_weight_le_six_mul_rank r k' f i j μ

private theorem weighted_column_le (r : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    WeightedColumnData r f i j μ ≤ ((10 * r : ℕ) : ℝ≥0) := by
  unfold WeightedColumnData
  split_ifs
  · exact Nat.cast_le.mpr (by omega)
  · positivity

private theorem coordinate_relation_zero (r : ℕ) (f : ℝ → ℕ) : sign_order_data_sup_range r 0 f = finite_relation_data_of_height_bound r 0 (CoordinateComplexityBounds r (r - 0) 0 f) := by
  funext i j μ
  simp only [sign_order_data_sup_range, zero_add, Finset.range_one, Finset.sup_singleton]

private theorem coordinate_relation_succ (r k : ℕ) (f : ℝ → ℕ) :
    sign_order_data_sup_range r (k + 1) f = fun i j μ =>
      max (sign_order_data_sup_range r k f i j μ) (finite_relation_data_of_height_bound r (k + 1) (CoordinateComplexityBounds r (r - (k + 1)) (k + 1) f) i j μ) := by
  funext i j μ
  simp only [sign_order_data_sup_range]
  rw [show Finset.range (k + 1 + 1) = insert (k + 1) (Finset.range (k + 1)) by
      ext x; simp only [Finset.mem_insert, Finset.mem_range]; omega,
    Finset.sup_insert, sup_comm]

theorem supported_count_estimate (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) (hW : com_125.pri_102) (hp : 7 ≤ p) {r n : ℕ} (hr : 1 ≤ r) (hpr : r < p)
    (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) {f : ℝ → ℕ} (hf : SupportedCountingFunction p n ϖ f) {δ : ℝ} (hδ : 0 ≤ δ)
    (h_loc_6280 : ∀ k ≤ r, observable_family_close δ (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (finite_relation_data_of_height_bound r k (CoordinateComplexityBounds r (r - k) k f))) (exists_congruent_factor S n ϖ r 0 f))
    (h0 : ∀ E : characteristic_locus → Fin (r + 1) → ZMod (p ^ n), siegel_uniformization_1 E → isi_100 (exi_148 (exists_congruent_factor S n ϖ r 0 f E)) ≤ δ)
    {E : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    dist (exists_congruent_factor S n ϖ r 0 f E) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (WeightedColumnData r f) E) ^ 2 ≤
      10 * (r + 1) * δ * (10 * r * isi_100 (witt_lift_matrix_condition W E) + isi_100 (exists_congruent_factor S n ϖ r 0 f E) + isi_100 (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (WeightedColumnData r f) E) +
        (r + 1) * δ) := by
  have hh : Eqv (exists_congruent_factor S n ϖ r 0 f) := congruent_factor_equiv (m := r) (k := 0) S hW hp hn hϖ hf
  have key : ∀ k, k ≤ r → observable_family_close (((k : ℝ) + 1) * δ) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (sign_order_data_sup_range r k f)) (exists_congruent_factor S n ϖ r 0 f) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [coordinate_relation_zero]
      convert h_loc_6280 0 (Nat.zero_le _) using 1
      simp
    | succ k ih =>
      intro h_le_3296
      obtain ⟨c, hc, height_linear_forms_le, h_loc_3218⟩ := exists_measurable_coefficients (r := r) hf (k := k) (by omega)
      have hmax := bounded_family_pair_estimate S hW (ξ₁ := sign_order_data_sup_range r k f) (ξ₂ := finite_relation_data_of_height_bound r (k + 1) (CoordinateComplexityBounds r (r - (k + 1)) (k + 1) f))
        (sign_order_partial_columns hf) (sign_order_condition_restrict (sign_order_of_measurable_depth hf)) (K := ((6 * r : ℕ) : ℝ≥0))
        (fun α i μ _ => column_coefficient_le r k f α i μ) (fun α i μ _ => coordinate_weight_le_six_mul_rank r (k + 1) f α i μ)
        hc height_linear_forms_le h_loc_3218 hh (ih (by omega)) (h_loc_6280 (k + 1) h_le_3296)
      rw [coordinate_relation_succ]
      convert hmax using 1
      push_cast
      ring
  have hT : observable_family_close (((r : ℝ) + 1) * δ) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (WeightedColumnData r f)) (exists_congruent_factor S n ϖ r 0 f) := by
    have h_loc_24996 : sign_order_data_sup_range r r f = WeightedColumnData r f := funext fun i => funext fun j => funext fun μ => partial_columns_eq_weighted_columns i j μ
    have := key r le_rfl
    rwa [h_loc_24996] at this
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have prime_measure_eq_3 : 0 ≤ ((r : ℝ) + 1) * δ := by positivity
  have h_loc_15493 : observable_family_close (((r : ℝ) + 1) * δ) (exists_congruent_factor S n ϖ r 0 f) fun E => ((10 * r : ℕ) : ℝ≥0) • witt_lift_matrix_condition W E :=
    residue_bound_of_divisibility (congruent_factor_bound S hW hp hn hϖ hf) prime_measure_eq_3
  have h_loc_23187 : ∀ E : characteristic_locus → Fin (r + 1) → ZMod (p ^ n), siegel_uniformization_1 E → isi_100 (exi_148 (exists_congruent_factor S n ϖ r 0 f E)) ≤ ((r : ℝ) + 1) * δ :=
    fun E hE => (h0 E hE).trans (le_mul_of_one_le_left hδ (by linarith))
  have h_loc_3471 := equivariant_prime_weight_bound S hW (b := WeightedColumnData r f) (weighted_column_sign_order hf) (K := ((10 * r : ℕ) : ℝ≥0))
    (fun α i μ _ => weighted_column_le r f α i μ) hh prime_measure_eq_3 hT h_loc_15493 h_loc_23187 hE
  have hm : matrix_family_bilinear_form (exists_congruent_factor S n ϖ r 0 f E) (witt_lift_matrix_condition W E) = matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (WeightedColumnData r f) E) (witt_lift_matrix_condition W E) := by
    rw [congruent_factor_pairing S hW hp hn hϖ hf hE, valuation_pairing_eq_sum S (weighted_column_sign_order hf) hE, ← singleton_filtration_diagonal_pairing (r := r) hf]
    rfl
  rw [hm, sub_self, mul_zero, zero_add] at h_loc_3471
  rw [dist_comm]
  convert h_loc_3471 using 1
  push_cast
  ring

end ExtendedRiemannHypothesis_1.Full_1
