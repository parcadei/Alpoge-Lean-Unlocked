module

public import P.SmoothHomogeneousPresentation_M15920
public import P.BaseChangeBoundMono_M26611
public import P.ClsEqOfEventuallyEq_M22297
public import P.GaloisWeightBoundOfChain_M80671
public import P.PowerSeriesWeightEstimate_M48712
public import P.UniformizationOfEncodingBounds_M69489
public import P.WeightBoundOfPointwiseLe_M11702
public import P.ResidueAlgebraMapMul_M37888

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_10
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem det_augmented_integer_matrix (μ : Type) [Fintype μ] [DecidableEq μ] : (augmented_integer_matrix_1 μ).det = 1 := by
  let e : Option μ ≃ μ ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit μ
  rw [← Matrix.det_reindex_self e]
  have h : Matrix.reindex e e (augmented_integer_matrix_1 μ) = Matrix.fromBlocks 1 (Matrix.of fun _ _ => 1) 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.reindex_apply, e, augmented_integer_matrix_1, Matrix.one_apply, Matrix.fromBlocks,
        Matrix.of_apply]
  rw [h, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

theorem galois_measure_affine_relation_estimate (hH : Quantitative_1.galois_field_measure_condition L) (h_loc_2977 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (f f' : PolynomialListBounds L) (q : ι → ℕ) [∀ i, NeZero (q i)]
        (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
        (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.compatible_polynomial_bounds f f' →
        ((E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, SmallRangeSequence E.w E.sc m (q i)) →
        (∀ i, E.RelativeDifferentialPointData m (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') (q i)) → E.coordinate_extension_condition X →
        matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem f) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem f') q X)) ≤
          (E.Z ^ k)⁻¹) :
    ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (f f' : PolynomialListBounds L) (a c : Option μ → galois_weight_type L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (W : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i)), G = 1 ∨ G = augmented_integer_matrix_1 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.compatible_polynomial_bounds f f' →
      ((E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, E.EncodingSizeBounds m (a i) (q i)) → (∀ i, E.EncodingSizeBounds m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.exists_multiple_of_eigenvalue_mem f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.exists_multiple_of_eigenvalue_mem f' τ j μ') →
      (∀ i, E.RelativeDifferentialPointData m (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') (q i)) → (∀ i, E.RelativeDifferentialPointData m (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') (q' i)) →
      E.coordinate_extension_condition X → E.coordinate_extension_condition W →
      (∀ i, thi_100 (fun ω => E.exists_residue_specialization (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') (W i) ω ≠
        E.matrix_prime_power_coordinates G (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') X i ω) ≤ E.sc.τ / 16) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) ≤ (E.Z ^ k)⁻¹  := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := base_change_bound_mono (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := exists_affine_relation_constants (L := L) κ (k + κ + 2)
  obtain ⟨k₃, c₃, h₃⟩ := power_series_weight_estimate (L := L) k₁
  obtain ⟨c₄, h₄⟩ := h_loc_2977 κ (k + 1)
  obtain ⟨h_loc_8047, h₅⟩ := galois_weight_bound_of_chain hH (max (max k₁ k₂) k₃)
  obtain ⟨c₆, h₆⟩ := exists_uniform_index_card_bound (L := L) κ
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_loc_8047 + c₆, ?_⟩
  intro E hE μ _ _ m f f' a c G q q' _ _ X W hG hcard hm1 h_loc_17113 hmn hf hf' h_mem_380 h_le_3987 hFa hFc hac hcc h_loc_16225 h_arg_13565 hX hW
    hres
  have h_loc_852 : ∀ c' : ℕ, c' ≤ c₁ + c₂ + c₃ + c₄ + h_loc_8047 + c₆ → E.AffineRelationSystem c' := fun c' h => hE.mono h
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos map_zeta_ratio
  have hinv : ∀ i j : ℕ, i ≤ j → (E.Z ^ j)⁻¹ ≤ (E.Z ^ i)⁻¹ := fun i j h =>
    inv_anti₀ (pow_pos h_diff _) (pow_le_pow_right₀ map_zeta_ratio h)
  have val_151 : k₁ ≤ max (max k₁ k₂) k₃ := le_trans (le_max_left _ _) (le_max_left _ _)
  have valuation_condition_of_analytic_hypotheses : k₂ ≤ max (max k₁ k₂) k₃ := le_trans (le_max_right _ _) (le_max_left _ _)
  have prime_measure_eq_4 : k₃ ≤ max (max k₁ k₂) k₃ := le_max_right _ _
  have h_loc_8586 : ∀ g : PolynomialListBounds L, (∀ τ j, g τ j ≤ m) → ∀ q₀ : ℕ, SmallRangeSequence E.w E.sc m q₀ → E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem g) q₀ :=
    fun g hg q₀ hq => ⟨hm1, hmn, h_loc_17113, NumberFieldMeasure_10.weight_bound_of_pointwise_le E hg, hq⟩
  have h_loc_13829 : ∀ g : PolynomialListBounds L, (∀ τ j, g τ j ≤ m) → E.lie_word_functional_of_graph_condition g ≤ E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f' →
      E.galois_weight_bound_1 m (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') (E.Z ^ max (max k₁ k₂) k₃)⁻¹ (E.exists_multiple_of_eigenvalue_mem g) := by
    intro g hg hgt
    obtain ⟨F, h_arg_10969, h_lt_1145⟩ := exists_bounded_matrix_chain E m g hg
    have h_lt_797 : (E.lie_word_functional_of_graph_condition g : ℝ) ≤ E.Z ^ 3 :=
      le_trans (by exact_mod_cast hgt : (E.lie_word_functional_of_graph_condition g : ℝ) ≤ ((E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f' : ℕ) : ℝ)) h_le_3987
    have hR := h₅ E (h_loc_852 h_loc_8047 (by omega)) m (E.lie_word_functional_of_graph_condition g) (F (E.lie_word_functional_of_graph_condition g)) hm1 h_loc_17113 hmn h_lt_797 ⟨F, h_arg_10969, rfl⟩
    rw [cls_eq_of_eventually_eq E h_lt_1145] at hR
    exact galois_weight_bound_1.mono le_rfl hgt le_rfl hR
  have h_loc_22674 := h_loc_13829 f hf (Nat.le_add_right _ _)
  have h_loc_14954 := h_loc_13829 f' hf' (Nat.le_add_left _ _)
  have h_loc_13567 : ∀ i, E.galois_weight_bound_1 m (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') (E.Z ^ k₁)⁻¹ (a i) := fun i =>
    h₃ E (h_loc_852 c₃ (by omega)) m _ (a i) (E.exists_multiple_of_eigenvalue_mem f) hm1 h_loc_17113 hmn (hFa i).2.2.2.1 (NumberFieldMeasure_10.weight_bound_of_pointwise_le E hf) h_le_3987 (hac i)
      (galois_weight_bound_1.mono le_rfl le_rfl (hinv _ _ prime_measure_eq_4) h_loc_22674)
  have h_le_7125 : ∀ i, E.galois_weight_bound_1 m (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') (E.Z ^ k₁)⁻¹ (c i) := fun i =>
    h₃ E (h_loc_852 c₃ (by omega)) m _ (c i) (E.exists_multiple_of_eigenvalue_mem f') hm1 h_loc_17113 hmn (hFc i).2.2.2.1 (NumberFieldMeasure_10.weight_bound_of_pointwise_le E hf') h_le_3987
      (hcc i) (galois_weight_bound_1.mono le_rfl le_rfl (hinv _ _ prime_measure_eq_4) h_loc_14954)
  have h_loc_7160 := galois_weight_bound_1.mono le_rfl le_rfl (hinv _ _ val_151) h_loc_22674
  have h_loc_4069 := galois_weight_bound_1.mono le_rfl le_rfl (hinv _ _ val_151) h_loc_14954
  have h_loc_9328 : ∀ i j, G i j = 0 ∨ G i j = 1 := by
    rcases hG with rfl | rfl <;> intro i j
    · by_cases h : i = j <;> simp [Matrix.one_apply, h]
    · unfold augmented_integer_matrix_1; split_ifs <;> simp
  have h_le_3674 : G.det = 1 := by
    rcases hG with rfl | rfl
    · exact Matrix.det_one
    · exact det_augmented_integer_matrix μ
  have h_loc_25141 : ∀ i j, (1 : Matrix (Option μ) (Option μ) ℤ) i j = 0 ∨ (1 : Matrix (Option μ) (Option μ) ℤ) i j = 1 :=
    fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have h_loc_21614 : ∀ i, thi_100 (fun ω => E.exists_residue_specialization (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') (W i) ω ≠
      E.matrix_prime_power_coordinates 1 (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') W i ω) ≤ E.sc.τ / 16 := by
    intro i
    have h1 : ∀ ω, E.matrix_prime_power_coordinates 1 (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') W i ω = E.exists_residue_specialization (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') (W i) ω := by
      intro ω
      simp [matrix_prime_power_coordinates, Matrix.one_apply]
    simp only [h1, ne_eq, not_true_eq_false]
    simp only [thi_100, Set.setOf_false, measureReal_empty]
    exact div_nonneg E.sc.tau_pos.le (by norm_num)
  have s1 := h₁ E (h_loc_852 c₁ (by omega)) m (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') a c (E.exists_multiple_of_eigenvalue_mem f) G q q' q' X W W hcard h_le_3987 h_loc_9328
    h_le_3674 hFa (fun i => h_loc_8586 f hf (q i) (hFa i).2.2.2.2) hFc hFc hac h_loc_13567 h_loc_7160 h_le_7125 h_loc_16225 h_arg_13565 h_arg_13565 hX hW hW hres hres
  have s2 := h₂ E (h_loc_852 c₂ (by omega)) m (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') (E.exists_multiple_of_eigenvalue_mem f) G q q' X W hG hcard h_le_3987
    (fun i => h_loc_8586 f hf (q i) (hFa i).2.2.2.2) (fun i => h_loc_8586 f hf (q' i) (hFc i).2.2.2.2)
    (galois_weight_bound_1.mono le_rfl le_rfl (hinv _ _ valuation_condition_of_analytic_hypotheses) h_loc_22674) h_loc_16225 h_arg_13565 hX hW hres
  have h_loc_18354 := h₆ E (h_loc_852 c₆ (by omega)) m c q' W hcard hFc
    (fun i => (joint_iff_marginals_and_independence.mp (show siegel_uniformization_1 (fun o i => W i o) from hW)).1 i)
  have twice_const_le : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) ≤ E.Z ^ (κ + 1) := by
    rw [EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value (S := E.S)]
    exact h_loc_18354
  have e2 : E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 2 = (k + 1) + (κ + 1) by omega, pow_add E.Z (k + 1) (κ + 1), mul_inv, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero _ h_diff.ne'), mul_one]
  have hmid : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) *
      dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem f) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem f) q' W)) ≤
        (E.Z ^ (k + 1))⁻¹ := by
    rw [← e2]
    exact mul_le_mul twice_const_le (by rw [dist_comm]; exact s2) dist_nonneg (by positivity)
  have s2' := Ari_102.MetricCone.pairing_sub_le_dist_mul_norm (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem f) q X))
    (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem f) q' W))
  have mul_vec_eq_zero_of_det_ne_zero := h₁ E (h_loc_852 c₁ (by omega)) m (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') c (fun _ => E.exists_multiple_of_eigenvalue_mem f) (E.exists_multiple_of_eigenvalue_mem f') 1 q' q' q' W W W
    hcard h_le_3987 h_loc_25141 Matrix.det_one hFc (fun i => h_loc_8586 f' hf' (q' i) (hFc i).2.2.2.2)
    (fun i => h_loc_8586 f hf (q' i) (hFc i).2.2.2.2) (fun i => h_loc_8586 f hf (q' i) (hFc i).2.2.2.2) hcc h_le_7125 h_loc_4069
    (fun _ => h_loc_7160) h_arg_13565 h_arg_13565 h_arg_13565 hW hW hW h_loc_21614 h_loc_21614
  have determinant_product_equations_of_pos := h₄ E (h_loc_852 c₄ (by omega)) m f f' q' W hcard hm1 h_loc_17113 hmn hf hf' h_mem_380 h_le_3987 (fun i => (hFc i).2.2.2.2)
    h_arg_13565 hW
  have c1 := matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem f) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W))
  have c2 := matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem f') q' W)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem f) q' W))
  have hε : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h_loc_5685 : 4 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_diff]
      linarith [E.number_field_measure_eq]
    calc 4 * (E.Z ^ (k + 1))⁻¹ = (4 * E.Z⁻¹) * (E.Z ^ k)⁻¹ := by rw [pow_succ, mul_inv]; ring
      _ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h_loc_5685 (by positivity)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_10

end
