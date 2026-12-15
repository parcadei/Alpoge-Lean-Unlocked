module

public import P.ProjectiveKobayashiChainMono_M32402

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.NumberFieldMeasure_20

open Ari_102 com_125 com_125.Field MetricCone ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring

open NumberFieldMeasure_17

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem lift_subspace_double {k : ℕ} (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ)
    (hu : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (u v) b) :
    ∃ σ : Fin (k * b) ⊕ (Fin (antilinear_part_eq k b) ⊕ Fin (k * b)) ≃ Fin (antilinear_part_eq k (2 * b)),
      lift_subspace_1 h E u (2 * b) =
        ((⊤ : h.W.M.Sub (Fin (k * b))).sum_index_submodule ((lift_subspace_1 h E u b).sum_index_submodule (⊥ : h.W.M.Sub (Fin (k * b))))).map
          (reindexing_matrix L σ) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨sig 0 b, ?_⟩
    apply int_102.Sub.ext
    intro x
    have hx : x = 0 := funext fun i => absurd i.2 (by simp [antilinear_part_eq])
    subst hx
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
  refine ⟨sig k b, ?_⟩
  have hbot : ∀ v (a : ℝ), (b : ℝ) + 1 ≤ a → (u v).step a = ⊥ := fun v a ha =>
    le_bot_iff.mp ((hu v).2.2 ▸ (u v).anti ha)
  have htop : ∀ v (a : ℝ), a ≤ -(b : ℝ) → (u v).step a = ⊤ := fun v a ha =>
    top_le_iff.mp ((hu v).2.1 ▸ (u v).anti ha)
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hu2 : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (u v) (2 * b) := fun v =>
    ⟨(hu v).1, htop v _ (by push_cast; linarith), hbot v _ (by push_cast; linarith)⟩
  have hG : ∀ c, (∀ v, weighted_atlas_transform.is_bounded_integral_filtration (u v) c) →
      lift_subspace_1 h E u c = int_102.Sub.exi_108 (toF (map_polynomial_family_comp E c)) (⨅ v, unimodular_lift_subspace E u v (c : ℤ) (antilinear_part_eq k c)) := fun c hc => by
    unfold lift_subspace_1
    rw [recursive_filtration_eq_iinf h E u c hc]
  let Z : ℕ → h.W.M.Sub Unit := fun j => if j < b then ⊥ else ⊤
  have h_exists_100 : Monotone Z := by
    intro i j hij
    by_cases hj : j < b
    · have hi : i < b := lt_of_le_of_lt hij hj
      simp only [Z, hi, hj, if_true, le_refl]
    · simp only [Z, hj, if_false]
      exact le_top
  have h_loc_15685 : ∀ v, unimodular_lift_subspace E u v ((2 * b : ℕ) : ℤ) (antilinear_part_eq k (2 * b)) ≤ weighted_atlas_transform.PolynomialMatrices_2.prime_ideal_extension_step (E.g v) Z (antilinear_part_eq k (2 * b)) :=
    fun v => ideal_extension_step_mono (E.g v) (U := fun j : ℕ => (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - (j : ℝ))) (U' := Z)
      (fun j => by
        by_cases hj : j < b
        · simp only [Z, hj, if_true]
          refine le_of_eq (hbot v _ ?_)
          have : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
          push_cast
          linarith
        · simp only [Z, hj, if_false]
          exact le_top) _
  have hA1 : ∀ v (y : Fin (k * b) → h.W.M.W),
      arithmeticAction_1 h.W.M.W (rectangular_block_matrix E b) y ∈ (unimodular_lift_subspace E u v ((2 * b : ℕ) : ℤ) (antilinear_part_eq k (2 * b))).1 := fun v y => by
    rw [weighted_power_product_bound E hk, matrix_mul_action_eq_comp_apply]
    have hle := weighted_transform_degree_bound E hk b v (fun j : ℕ => (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - (j : ℝ)))
      (fun j => htop v _ (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))
    exact int_102.Sub.le_iff_pointwise.mp hle (int_102.Sub.variable_pow_eq_sum_iff_map.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have map_zeta_ratio : ∀ v (y : Fin (k * b) → h.W.M.W),
      arithmeticAction_1 h.W.M.W (rectangular_block_matrix E b) y ∈ (weighted_atlas_transform.PolynomialMatrices_2.prime_ideal_extension_step (E.g v) Z (antilinear_part_eq k (2 * b))).1 := fun v y => by
    rw [weighted_power_product_bound E hk, matrix_mul_action_eq_comp_apply]
    have hle := weighted_transform_degree_bound E hk b v Z (fun j => by simp only [Z]; rw [if_neg (by omega)])
    exact int_102.Sub.le_iff_pointwise.mp hle (int_102.Sub.variable_pow_eq_sum_iff_map.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have hZ2 : ∀ v (y : Fin (antilinear_part_eq k b) → h.W.M.W),
      arithmeticAction_1 h.W.M.W (degree_doubling_matrix E b) y ∈ (weighted_atlas_transform.PolynomialMatrices_2.prime_ideal_extension_step (E.g v) Z (antilinear_part_eq k (2 * b))).1 := fun v y => by
    rw [realization_matrix_bound E hk, matrix_mul_action_eq_comp_apply]
    have hle := lift_power_matrix_decomposition E hk b v Z (fun j => by simp only [Z]; rw [if_neg (by omega)])
    exact int_102.Sub.le_iff_pointwise.mp hle (int_102.Sub.variable_pow_eq_sum_iff_map.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have hA2 : ∀ v (y : Fin (antilinear_part_eq k b) → h.W.M.W),
      arithmeticAction_1 h.W.M.W (degree_doubling_matrix E b) y ∈ (unimodular_lift_subspace E u v ((2 * b : ℕ) : ℤ) (antilinear_part_eq k (2 * b))).1 ↔
        arithmeticAction_1 h.W.M.W (toF (map_polynomial_family_comp E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin (antilinear_part_eq k b)) L) y ∈ (unimodular_lift_subspace E u v (b : ℤ) (antilinear_part_eq k b)).1 :=
    fun v y => by
      rw [realization_matrix_bound E hk, matrix_mul_action_eq_comp_apply, ← lift_polynomial_matrix_entry E hk h₀ u b v, int_102.Sub.mem_matrix_preimage_iff]
  have complex_derivative_eq : ∀ y : Fin (k * b) → h.W.M.W,
      (∀ v, arithmeticAction_1 h.W.M.W (unimodular_lift_block_matrix E b) y ∈ (weighted_atlas_transform.PolynomialMatrices_2.prime_ideal_extension_step (E.g v) Z (antilinear_part_eq k (2 * b))).1) → y = 0 := by
    intro y H
    let block_matrix_data : Matrix (Fin (k * b)) (Fin (k * b)) L :=
      weighted_atlas_transform.PolynomialMatrixAction.exists_independent_test_columns (fun m : Fin (k * b) => unimodular_lift_polynomial E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)) (k * b)
    have blo_104 : ∀ v, arithmeticAction_1 h.W.M.W (weighted_atlas_transform.induced_rectangular_matrix (E.g v) b (k * b)) (arithmeticAction_1 h.W.M.W block_matrix_data y) = 0 := fun v => by
      have h1 := H v
      rw [lift_power_columns_identity E hk, matrix_mul_action_eq_comp_apply, ← int_102.Sub.mem_matrix_preimage_iff, weighted_polynomial_matrix_reindex E h₀ b v h_exists_100,
        weighted_atlas_transform.PolynomialMatrices_2.rectangular_matrix_bound (E.det v) h_exists_100 (q := b) (by simp [Z]) (k * b),
        polynomial_lift_eq_bot (U := Z) (q := b) (fun j hj => by simp [Z, hj]), int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.bot_val,
        Submodule.mem_bot] at h1
      exact h1
    have hB0 := block_action_kernel_trivial E.g E.det E.exists_uniform_weight_relation b (k * b) (by simp [mul_comm]) _ blo_104
    refine mul_vec_eq_zero_of_triangular block_matrix_data (fun i j hij => ?_) (fun i => ?_) y hB0
    · simp only [block_matrix_data, weighted_atlas_transform.PolynomialMatrixAction.exists_independent_test_columns]
      rw [coeff_mul_X_pow', if_neg (by have := Fin.lt_def.mp hij; omega)]
    · simp only [block_matrix_data, weighted_atlas_transform.PolynomialMatrixAction.exists_independent_test_columns]
      rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact pow_ne_zero _ (lift_polynomial_constant_coeff_ne_zero E h₀)
  have key : ∀ y : Fin (k * b) ⊕ (Fin (antilinear_part_eq k b) ⊕ Fin (k * b)) → h.W.M.W,
      (∀ v, arithmeticAction_1 h.W.M.W (toF (map_polynomial_family_comp E (2 * b)) : Matrix (Fin (antilinear_part_eq k (2 * b))) (Fin (antilinear_part_eq k (2 * b))) L)
        (y ∘ (sig k b).symm) ∈ (unimodular_lift_subspace E u v ((2 * b : ℕ) : ℤ) (antilinear_part_eq k (2 * b))).1) ↔
      y ∈ ((⊤ : h.W.M.Sub (Fin (k * b))).sum_index_submodule ((int_102.Sub.exi_108 (toF (map_polynomial_family_comp E b))
        (⨅ v, unimodular_lift_subspace E u v (b : ℤ) (antilinear_part_eq k b))).sum_index_submodule (⊥ : h.W.M.Sub (Fin (k * b))))).1 := by
    intro y
    rw [reindex_matrix_by_sig, int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.top_carrier, int_102.Sub.bot_val, int_102.Sub.mem_matrix_preimage_iff,
      weighted_atlas_transform.PolynomialMatrixAction.mem_iinf_iff, Submodule.mem_bot]
    simp only [Submodule.mem_top, true_and]
    constructor
    · intro H
      have h3 : (fun m => y (Sum.inr (Sum.inr m))) = 0 := complex_derivative_eq _ fun v => by
        have hs := int_102.Sub.le_iff_pointwise.mp (h_loc_15685 v) (H v)
        have := Submodule.sub_mem _ (Submodule.sub_mem _ hs (map_zeta_ratio v (fun m => y (Sum.inl m))))
          (hZ2 v (fun m => y (Sum.inr (Sum.inl m))))
        convert this using 1
        abel
      refine ⟨fun v => (hA2 v _).mp ?_, h3⟩
      have := Submodule.sub_mem _ (H v) (hA1 v (fun m => y (Sum.inl m)))
      rw [h3, map_zero, add_zero, add_sub_cancel_left] at this
      exact this
    · rintro ⟨h2, h3⟩ v
      rw [h3, map_zero, add_zero]
      exact Submodule.add_mem _ (hA1 v _) ((hA2 v _).mpr (h2 v))
  rw [com_125.Field.GaloisBasis.reindexing_matrix_eq_inverse, hG (2 * b) hu2, hG b hu]
  apply int_102.Sub.ext
  intro x
  rw [int_102.Sub.mem_map_reindex_iff, int_102.Sub.mem_matrix_preimage_iff, weighted_atlas_transform.PolynomialMatrixAction.mem_iinf_iff]
  constructor
  · intro hx
    refine ⟨x ∘ sig k b, (key _).mp ?_, ?_⟩
    · have e : (x ∘ sig k b) ∘ (sig k b).symm = x := by funext i; simp
      rw [e]
      exact hx
    · funext i
      simp
  · rintro ⟨y, hy, rfl⟩
    exact (key y).mpr hy

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.NumberFieldMeasure_20
