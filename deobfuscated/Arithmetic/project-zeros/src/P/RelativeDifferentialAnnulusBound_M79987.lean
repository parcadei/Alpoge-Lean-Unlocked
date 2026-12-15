module

public import P.ExtendedAuxiliaryPolynomialBounds_M14356
public import P.IntervalIndexUnique_M43692
public import P.WeightBoundOfPointwiseLe_M11702
public import P.ResidueReindexOfCoordinateAgreement_M27845
public import P.GaloisPowerSeriesBound_M56326
public import P.SizeSumLeSumSize_M22994

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_6.WittRootEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Defs

variable {E : BlowupSequenceOpenCover L}

open Classical in
def polynomial_bounds_of_measure_indices (F : E.ArithmeticMeasureIndices) : PolynomialListBounds L :=
  fun τ' j => if j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ', j) = (τ', j) ∧ (τ', j) ≠ F.V then F.r else 0

def indexed_polynomial_bounds (F : E.ArithmeticMeasureIndices) : PolynomialListBounds L := galois_polynomial_bounds F.τ F.i F.f + galois_polynomial_bounds F.V.1 F.V.2 F.r

end Defs

section Lemmas

variable {E : BlowupSequenceOpenCover L}

theorem galois_index_step_idempotent (x : (L ≃ₐ[ℚ] L) × ℕ) : E.galois_index_step (E.galois_index_step x) = E.galois_index_step x := by
  have hm : 0 < E.m₁ := E.one_le_initial_index
  have hq : (E.preserves_product_and_polynomial - 1 - (E.galois_index_step x).2) / E.m₁ = 0 := by
    show (E.preserves_product_and_polynomial - 1 - (x.2 + (E.preserves_product_and_polynomial - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0
    rw [← Nat.sub_sub]
    generalize E.preserves_product_and_polynomial - 1 - x.2 = a
    apply Nat.div_eq_of_lt
    have h1 := Nat.div_add_mod a E.m₁
    have h2 := Nat.mod_lt a hm
    rw [mul_comm] at h1
    generalize a / E.m₁ * E.m₁ = t at h1 ⊢
    omega
  rw [show E.galois_index_step (E.galois_index_step x) = (E.DifferentialGeneratingSystem⁻¹ ^ ((E.preserves_product_and_polynomial - 1 - (E.galois_index_step x).2) / E.m₁) * (E.galois_index_step x).1,
    (E.galois_index_step x).2 + (E.preserves_product_and_polynomial - 1 - (E.galois_index_step x).2) / E.m₁ * E.m₁) from rfl, hq]
  simp

theorem measure_index_lt (F : E.ArithmeticMeasureIndices) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.one_le_initial_index
  have hq : 0 < (E.preserves_product_and_polynomial - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.relfinrank_and_pow_lt_char; omega) hm
  show F.i < F.i + (E.preserves_product_and_polynomial - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.preserves_product_and_polynomial - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem measure_indices_evaluation_condition (F : E.ArithmeticMeasureIndices) : galois_weight_type.power_series_evaluation_condition E.g F.m F.c := by
  unfold ArithmeticMeasureIndices.c
  refine NumberFieldDistributions.NumberFieldMeasures_1.frame_power_series_condition_1 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact NumberFieldDistributions.NumberFieldMeasures_1.galois_weight_le_one E F.r (fun _ _ k => F.sigma_le_beta_mul_z k) τ j k
  · split_ifs
    · exact le_rfl
    · exact NumberFieldDistributions.NumberFieldMeasures_1.prime_data_succ_le E F.r (fun _ _ => F.scale_witness) τ j k
  · split_ifs
    · rfl
    · exact NumberFieldDistributions.NumberFieldMeasures_1.prime_data_eq_zero_of_le E _ (F.r_le.trans hk) τ j

theorem polynomial_index_le_rank (F : E.ArithmeticMeasureIndices) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : polynomial_bounds_of_measure_indices F τ j ≤ F.r := by
  unfold polynomial_bounds_of_measure_indices
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem indexed_polynomial_bounds_le (F : E.ArithmeticMeasureIndices) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : indexed_polynomial_bounds F τ j ≤ F.r := by
  have hV := measure_index_lt F
  have hf := F.valuation_eval_le_one
  simp only [indexed_polynomial_bounds, Pi.add_apply, galois_polynomial_bounds]
  split_ifs with h1 h2 h2
  · exfalso
    have e1 := h1.2
    have e2 := h2.2
    omega
  · omega
  · omega
  · omega

theorem polynomial_weight_lower_bound (F : E.ArithmeticMeasureIndices) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    F.c τ k μ ≤ E.exists_multiple_of_eigenvalue_mem (polynomial_bounds_of_measure_indices F) τ k μ := by
  simp only [ArithmeticMeasureIndices.c, BlowupSequenceOpenCover.frame_vanishing_and_independence, BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases hV : (τ, j) = F.V
  · rw [if_pos hV, zero_mul]
    split_ifs
    · exact zero_le
    · exact le_rfl
  · rw [if_neg hV]
    by_cases hc : j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ, j) = (τ, j) ∧ k < F.r
    · have hg : polynomial_bounds_of_measure_indices F τ j = F.r := by
        unfold polynomial_bounds_of_measure_indices
        rw [if_pos ⟨hc.1, hc.2.1, hV⟩]
      rw [if_pos (by rw [hg]; exact hc.2.2)]
      exact (mul_le_mul_of_nonneg_right
        (NumberFieldDistributions.NumberFieldMeasures_1.galois_weight_le_one E F.r (fun _ _ k => F.sigma_le_beta_mul_z k) τ j k)
        (zero_le)).trans_eq (one_mul _)
    · rw [NumberFieldDistributions.NumberFieldMeasures_1.interval_weight_eq, if_neg hc, zero_mul]
      exact zero_le

theorem compatible_indexed_polynomial_bounds (F : E.ArithmeticMeasureIndices) : E.compatible_polynomial_bounds (indexed_polynomial_bounds F) (polynomial_bounds_of_measure_indices F) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ _ _ hfx hgy
  have hy : E.galois_index_step (c, d) = (c, d) ∧ (c, d) ≠ F.V := by
    unfold polynomial_bounds_of_measure_indices at hgy
    split_ifs at hgy with h
    · exact ⟨h.2.1, h.2.2⟩
    · exact absurd rfl hgy
  have hx : E.galois_index_step (a, b) = F.V := by
    simp only [indexed_polynomial_bounds, Pi.add_apply, galois_polynomial_bounds] at hfx
    by_cases h1 : a = F.τ ∧ b = F.i
    · rw [h1.1, h1.2]
      rfl
    · rw [if_neg h1, zero_add] at hfx
      split_ifs at hfx with h2
      · have : (a, b) = F.V := Prod.ext h2.1 h2.2
        rw [this]
        exact galois_index_step_idempotent (F.τ, F.i)
      · exact absurd rfl hfx
  rw [hx, hy.1]
  exact fun h => hy.2 h.symm

theorem galois_polynomial_complexity_le (E : BlowupSequenceOpenCover L) (τ₀ : L ≃ₐ[ℚ] L) (i f : ℕ) : E.lie_word_functional_of_graph_condition (galois_polynomial_bounds τ₀ i f) ≤ f := by
  classical
  unfold BlowupSequenceOpenCover.lie_word_functional_of_graph_condition galois_polynomial_bounds
  calc (∑ τ, ∑ j ∈ Finset.range E.preserves_product_and_polynomial, if τ = τ₀ ∧ j = i then f else 0)
      ≤ ∑ τ, if τ = τ₀ then f else 0 := by
        refine Finset.sum_le_sum fun τ _ => ?_
        by_cases h : τ = τ₀
        · rw [if_pos h]
          calc (∑ j ∈ Finset.range E.preserves_product_and_polynomial, if τ = τ₀ ∧ j = i then f else 0)
              ≤ ∑ j ∈ Finset.range E.preserves_product_and_polynomial, if j = i then f else 0 :=
                Finset.sum_le_sum fun j _ => by
                  by_cases hj : j = i
                  · simp [h, hj]
                  · simp [hj]
            _ ≤ f := by
                rw [Finset.sum_ite_eq']
                split_ifs <;> simp
        · simp [h]
    _ ≤ f := by
        rw [Finset.sum_ite_eq']
        simp

theorem indexed_polynomial_complexity_le (F : E.ArithmeticMeasureIndices) : E.lie_word_functional_of_graph_condition (indexed_polynomial_bounds F) ≤ F.f + F.r := by
  have h1 := galois_polynomial_complexity_le E F.τ F.i F.f
  have h2 := galois_polynomial_complexity_le E F.V.1 F.V.2 F.r
  have he : E.lie_word_functional_of_graph_condition (indexed_polynomial_bounds F) = E.lie_word_functional_of_graph_condition (galois_polynomial_bounds F.τ F.i F.f) + E.lie_word_functional_of_graph_condition (galois_polynomial_bounds F.V.1 F.V.2 F.r) := by
    simp only [BlowupSequenceOpenCover.lie_word_functional_of_graph_condition, indexed_polynomial_bounds, Pi.add_apply, Finset.sum_add_distrib]
  omega

theorem sum_polynomial_bounds_le (F : E.ArithmeticMeasureIndices) :
    E.lie_word_functional_of_graph_condition (polynomial_bounds_of_measure_indices F) ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.preserves_product_and_polynomial * F.r) := by
  unfold BlowupSequenceOpenCover.lie_word_functional_of_graph_condition
  calc (∑ τ, ∑ j ∈ Finset.range E.preserves_product_and_polynomial, polynomial_bounds_of_measure_indices F τ j) ≤ ∑ h_arg_5252 : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.preserves_product_and_polynomial, F.r :=
        Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => polynomial_index_le_rank F τ j
    _ = _ := by simp

theorem polynomial_conjugate_index_le_rank (F : E.ArithmeticMeasureIndices) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.conjugate_index_1 (polynomial_bounds_of_measure_indices F) V ≤ F.r := by
  classical
  unfold BlowupSequenceOpenCover.conjugate_index_1
  calc (∑ x ∈ (Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial).filter (fun x => E.galois_index_step x = V), polynomial_bounds_of_measure_indices F x.1 x.2)
      ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial).filter (fun x => E.galois_index_step x = V),
          if V = x then F.r else 0 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' := (Finset.mem_filter.mp hx).2
        unfold polynomial_bounds_of_measure_indices
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          have e : E.galois_index_step x = x := by simpa only [Prod.mk.eta] using h1.2.1
          exact h2 (hx'.symm.trans e)
        · exact Nat.zero_le _
        · exact le_rfl
    _ ≤ F.r := by
        rw [Finset.sum_ite_eq]
        split_ifs <;> simp

theorem conjugate_index_le_complexity_1 (f : PolynomialListBounds L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.conjugate_index_1 f V ≤ E.lie_word_functional_of_graph_condition f := by
  classical
  unfold BlowupSequenceOpenCover.conjugate_index_1 BlowupSequenceOpenCover.lie_word_functional_of_graph_condition
  rw [← Finset.sum_product' (f := fun τ j => f τ j)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem four_le_root_scale (E : BlowupSequenceOpenCover L) : (4 : ℝ) ≤ E.Z := by
  have h1 : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  linarith [NumberFieldMeasure_3.card_galois_le_quarter E]

end Lemmas

theorem fiber_count_rigidity : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices,
    (∀ τ j μ, F.c τ j μ ≤ E.exists_multiple_of_eigenvalue_mem (polynomial_bounds_of_measure_indices F) τ j μ) ∧ E.compatible_polynomial_bounds (indexed_polynomial_bounds F) (polynomial_bounds_of_measure_indices F) ∧
      (∀ V, E.conjugate_index_1 (indexed_polynomial_bounds F) V ≤ 2 * F.r) ∧ (∀ V, E.conjugate_index_1 (polynomial_bounds_of_measure_indices F) V ≤ 2 * F.r) ∧
      ((E.lie_word_functional_of_graph_condition (indexed_polynomial_bounds F) + E.lie_word_functional_of_graph_condition (polynomial_bounds_of_measure_indices F) : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ (∀ τ j, indexed_polynomial_bounds F τ j ≤ F.m) ∧
      ∀ τ j, polynomial_bounds_of_measure_indices F τ j ≤ F.m := by
  refine ⟨0, fun E _ F => ?_⟩
  have hf := F.valuation_eval_le_one
  have hr := F.r_le
  refine ⟨polynomial_weight_lower_bound F, compatible_indexed_polynomial_bounds F, fun V => ?_, fun V => ?_, ?_, fun τ j => (indexed_polynomial_bounds_le F τ j).trans hr,
    fun τ j => (polynomial_index_le_rank F τ j).trans hr⟩
  · have := (conjugate_index_le_complexity_1 (indexed_polynomial_bounds F) V).trans (indexed_polynomial_complexity_le F)
    omega
  · have := polynomial_conjugate_index_le_rank F V
    omega
  · have int_109 := four_le_root_scale E
    have hG := NumberFieldMeasure_3.card_galois_le_quarter E
    have hK := NumberFieldMeasure_3.index_le_half_scale E
    have hs := indexed_polynomial_complexity_le F
    have hg := sum_polynomial_bounds_le F
    have h_loc_17113 := F.m_le_z
    have hrR : (F.r : ℝ) ≤ F.m := by exact_mod_cast hr
    have hfR : (F.f : ℝ) ≤ F.r := by exact_mod_cast hf
    have h_lt_54 : (E.lie_word_functional_of_graph_condition (indexed_polynomial_bounds F) : ℝ) ≤ F.f + F.r := by exact_mod_cast hs
    have h_loc_23712 : (E.lie_word_functional_of_graph_condition (polynomial_bounds_of_measure_indices F) : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.preserves_product_and_polynomial * F.r) := by exact_mod_cast hg
    have hr0 : (0 : ℝ) ≤ F.r := Nat.cast_nonneg _
    have hK0 : (0 : ℝ) ≤ E.preserves_product_and_polynomial := Nat.cast_nonneg _
    have hKr : (E.preserves_product_and_polynomial : ℝ) * F.r ≤ E.Z / 2 * E.Z := mul_le_mul hK (hrR.trans h_loc_17113) hr0 (by linarith)
    have h_loc_10756 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.preserves_product_and_polynomial * F.r) ≤ E.Z / 4 * (E.Z / 2 * E.Z) :=
      mul_le_mul hG hKr (mul_nonneg hK0 hr0) (by linarith)
    push_cast
    nlinarith

theorem relative_differential_annulus_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k' : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices,
    E.galois_weight_bound_1 F.m (2 * F.r) (E.Z ^ k')⁻¹ F.c ∧ E.galois_weight_bound_1 F.m (2 * F.r) (E.Z ^ k')⁻¹ F.y := by
  intro k'
  obtain ⟨c, hc⟩ := BlowupSequenceOpenCover.galois_power_series_bound hH k'
  refine ⟨c, fun E hE F => ?_⟩
  have int_109 := four_le_root_scale E
  have h_loc_17113 := F.m_le_z
  have hrR : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
  have h_le_4404 : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h_linIndep_34 : (F.r : ℝ) ≤ E.Z := hrR.trans h_loc_17113
    have h3 : 2 * E.Z ≤ E.Z ^ 3 := by
      have e : E.Z ^ 3 = E.Z ^ 2 * E.Z := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    push_cast
    linarith
  have hf := F.valuation_eval_le_one
  have hr := F.r_le
  constructor
  · exact hc E hE F.m (2 * F.r) _ (polynomial_bounds_of_measure_indices F) F.one_le_m F.m_le_z F.m_le_n h_le_4404
      (fun τ j => (polynomial_index_le_rank F τ j).trans hr) (measure_indices_evaluation_condition F) (polynomial_weight_lower_bound F)
      (fun V => (polynomial_conjugate_index_le_rank F V).trans (by omega))
  · have h_linIndep_45 : ∀ τ j, galois_polynomial_bounds F.τ F.i F.f τ j ≤ F.m := fun τ j => by
      simp only [galois_polynomial_bounds]
      split_ifs
      · omega
      · exact Nat.zero_le _
    have key := hc E hE F.m (2 * F.r) (LocalFieldMeasure_1.prime_parameters_of_polynomial_bounds (galois_polynomial_bounds F.τ F.i F.f)) (galois_polynomial_bounds F.τ F.i F.f)
      F.one_le_m F.m_le_z F.m_le_n h_le_4404 h_linIndep_45
      (by rw [LocalFieldMeasure_1.frame_vanishing_transform_eq]; exact NumberFieldMeasure_10.weight_bound_of_pointwise_le E h_linIndep_45)
      (fun τ j μ => by rw [LocalFieldMeasure_1.frame_vanishing_transform_eq])
      (fun V => ((conjugate_index_le_complexity_1 _ V).trans (galois_polynomial_complexity_le E _ _ _)).trans (by omega))
    rw [LocalFieldMeasure_1.frame_vanishing_transform_eq] at key
    exact key

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_6.WittRootEstimates

end
