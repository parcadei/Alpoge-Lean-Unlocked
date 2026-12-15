module
public import P.LeJumpOfLeIterate_M54223
public import P.FiniteFamilyHeightEstimate_M09657
public import P.ExistsBranchCoordinateData_M81326
public import P.ExistsBranchCoordinateData_M80485
public import P.EncardRelationGeneratorSetLe_M05600
public import P.UltrascaleErrorBounds_M56608
public import P.NormalizedScalingMap_M80301
public import P.UniformBasisBoundMap_M52955
public import P.UniformBasisBoundComposition_M93987
public import P.UniformBasisBoundComposition_M66772

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1
open w_arith.translated_modular_norm (number_field_log_bound)

variable {Γ : ℕ → ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ} {b : ℕ} {s : WeightedBasisData} {ψ φ : Type} [Finite ψ]
  [Finite φ]

theorem WeightedThetaTable.uniform_bound_of_normalized_scaling (hΓ : polynomial_system_local_height_estimate Γ) (hb : 0 < b) (hd : finrank ℚ F ≤ b) (blo_104 : 1 ≤ J)
    (hs : s.UniformBasisBound b) (hφ : Nat.card φ ≤ b) {c : PivotLineSystem s φ} (hc : c.UniformBasisBound b) {t : WeightedThetaTable s φ F}
    (ht : t.IsNormalizedClassScaling c) (exists_weighted_homogeneous_monic_relation : t.UniformBasisBound (weighted_degree_filtration_3 F) b)
    (h_loc_14439 : ∀ f, ∀ z ∈ t.relation_generator_set c f, (field_weight_filtration F J).size z ≤ b) (h_loc_2456 : ∀ f, (field_weight_filtration F J).size (t.encard_ge_of_short_vector c f) ≤ b)
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : number_field_log_bound F ≤ J / jump_1^[3] Γ b)
    (hw : ∀ l, ∀ z ∈ t.relation_generator_set c (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ t.relation_generator_set c (u v), v z ≤ Real.exp (J / jump_1^[3] Γ b)) :
    place_selection_height (t.encard_ge_of_short_vector c) u w < J / b := by
  have hG : Num_100 Γ := hΓ.1
  have h_loc_18270 : (jump_1 Γ b : ℝ) ≤ (jump_1^[3] Γ b : ℕ) :=
    Nat.cast_le.2 (hG.le_jump_iterate_of_le (k := 1) le_rfl (by norm_num))
  have hpos : (0 : ℝ) < jump_1 Γ b := Nat.cast_pos.2 ((Nat.zero_le b).trans_lt (hG.jump_1.weight_lt_of_boundary_bound b))
  have h_loc_13515 : J / (jump_1^[3] Γ b : ℕ) ≤ J / jump_1 Γ b := div_le_div_of_nonneg_left (by linarith) hpos h_loc_18270
  obtain ⟨W, hW, hreach⟩ := exists_weighted_homogeneous_monic_relation.exists_branch_coordinate_data hG (i := 0) hs hφ
  refine finite_family_height_estimate hΓ (i := 100) hb (hG.hei_100 100 hd) blo_104 (hG.hei_100 100 hφ)
    (hW.trans (by exact_mod_cast hG.iterate_le_size_add_mul (by norm_num) le_rfl))
    (fun f => (exists_weighted_homogeneous_monic_relation.encard_relation_generator_set_le hG (i := 0) hs c f).trans (by exact_mod_cast hG.iterate_le_size_add_mul (by norm_num) le_rfl))
    (fun f z hz => hG.hei_100 100 (h_loc_14439 f z hz)) (fun f => hG.hei_100 100 (h_loc_2456 f))
    (fun f => (ht.is_unit_normalized_scaling f).ne_zero) (fun R _ ν ρ hR => ?_) u w (hD.trans h_loc_13515) (by norm_num) hw
    fun v z hz => (hu v z hz).trans (Real.exp_le_exp.2 h_loc_13515)
  obtain ⟨t₀, heq, ht₀⟩ := hreach R ν ρ hR
  have h_loc_19471 : t₀.UniformBasisBound ν (Γ^[5] b) := ht₀.mono (hG.iterate_le_size_add_mul (by omega) le_rfl)
  have h_loc_2360 : s.UniformBasisBound (Γ^[5] b) := hs.mono (hG.hei_100 5 le_rfl)
  have h_loc_11719 : c.UniformBasisBound (Γ^[5] b) := hc.mono (hG.hei_100 5 le_rfl)
  refine ⟨t₀.relation_generator_set c, t₀.encard_ge_of_short_vector c, fun f => by rw [← heq, WeightedThetaTable.map_relation_generator_set],
    fun f => by rw [← heq, WeightedThetaTable.map_point_coordinate], fun f z hz => hG.up (h_loc_19471.relation_generator_size_bound hG c f z hz) (by omega),
    fun f => hG.up (h_loc_19471.tensor_subspace_measure_bound hG c f) (by omega), fun A _ π hK => ?_⟩
  have h_loc_16015 : (t₀.map_abelian_variety_points π).IsNormalizedClassScaling c :=
    indexed_coordinate_family_condition.normalized_scaling_map_1 hG (i := 5) (hK.exists_prime_le_of_derivative_det_not_mem hG (by omega)) h_loc_2360 h_loc_11719 h_loc_19471 (heq ▸ ht)
  have h_loc_17562 := (h_loc_16015.uniform_basis_bound_composition hG (i := 5) h_loc_2360 h_loc_11719 (h_loc_19471.uniform_basis_bound_map π)).mono
    (hG.iterate_le_size_add_mul (j := 100) (by omega) le_rfl)
  have e₁ : (t₀.map_abelian_variety_points π).relation_generator_set c = fun f => π '' t₀.relation_generator_set c f := funext fun f => by rw [WeightedThetaTable.map_relation_generator_set]
  have e₂ : (t₀.map_abelian_variety_points π).encard_ge_of_short_vector c = fun f => π (t₀.encard_ge_of_short_vector c f) := funext fun f => by rw [WeightedThetaTable.map_point_coordinate]
  rwa [e₁, e₂] at h_loc_17562

theorem WeightedBranchData.uniform_bound_of_normalized_scaling (hΓ : polynomial_system_local_height_estimate Γ) (hT : FramePoleHypotheses) (hb : 0 < b) (hd : finrank ℚ F ≤ b)
    (blo_104 : 1 ≤ J) (hs : s.UniformBasisBound b) (hψ : Nat.card ψ ≤ b) (hφ : Nat.card φ ≤ b) {c : PivotPairData s ψ φ} (hc : c.UniformBasisBound b)
    {t : WeightedBranchData s ψ φ F} (ht : t.IsNormalizedClassScaling c) (exists_weighted_homogeneous_monic_relation : t.UniformBasisBound (weighted_degree_filtration_3 F) b)
    (h_loc_14439 : ∀ f, ∀ z ∈ t.relation_generator_set c f, (field_weight_filtration F J).size z ≤ b) (h_loc_2456 : ∀ f, (field_weight_filtration F J).size (t.encard_ge_of_short_vector c f) ≤ b)
    (u : InfinitePlace F → ψ ⊕ φ) (w : FinitePlace F → ψ ⊕ φ) (hD : number_field_log_bound F ≤ J / jump_1^[3] Γ b)
    (hw : ∀ l, ∀ z ∈ t.relation_generator_set c (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ t.relation_generator_set c (u v), v z ≤ Real.exp (J / jump_1^[3] Γ b)) :
    place_selection_height (t.encard_ge_of_short_vector c) u w < J / b := by
  have hG : Num_100 Γ := hΓ.1
  have h_loc_18270 : (jump_1 Γ b : ℝ) ≤ (jump_1^[3] Γ b : ℕ) :=
    Nat.cast_le.2 (hG.le_jump_iterate_of_le (k := 1) le_rfl (by norm_num))
  have hpos : (0 : ℝ) < jump_1 Γ b := Nat.cast_pos.2 ((Nat.zero_le b).trans_lt (hG.jump_1.weight_lt_of_boundary_bound b))
  have h_loc_13515 : J / (jump_1^[3] Γ b : ℕ) ≤ J / jump_1 Γ b := div_le_div_of_nonneg_left (by linarith) hpos h_loc_18270
  obtain ⟨W, hW, hreach⟩ := exists_weighted_homogeneous_monic_relation.exists_branch_coordinate_data hG (i := 0) hs hψ hφ
  refine finite_family_height_estimate hΓ (i := 100) hb (hG.hei_100 100 hd) blo_104 (hG.up (hG.card_sum_le_iterate (i := 0) hψ hφ) (by omega))
    (hW.trans (by exact_mod_cast hG.iterate_le_size_add_mul (by norm_num) le_rfl))
    (fun f => (exists_weighted_homogeneous_monic_relation.encard_relation_generator_set_le hG (i := 0) hs hc f).trans (by exact_mod_cast hG.iterate_le_size_add_mul (by norm_num) le_rfl))
    (fun f z hz => hG.hei_100 100 (h_loc_14439 f z hz)) (fun f => hG.hei_100 100 (h_loc_2456 f))
    (fun f => (ht.is_unit_normalized_scaling f).ne_zero) (fun R _ ν ρ hR => ?_) u w (hD.trans h_loc_13515) (by norm_num) hw
    fun v z hz => (hu v z hz).trans (Real.exp_le_exp.2 h_loc_13515)
  obtain ⟨t₀, heq, ht₀⟩ := hreach R ν ρ hR
  have h_loc_19471 : t₀.UniformBasisBound ν (Γ^[5] b) := ht₀.mono (hG.iterate_le_size_add_mul (by omega) le_rfl)
  have h_loc_2360 : s.UniformBasisBound (Γ^[5] b) := hs.mono (hG.hei_100 5 le_rfl)
  have h_loc_11719 : c.UniformBasisBound (Γ^[5] b) := hc.mono (hG.hei_100 5 le_rfl)
  refine ⟨t₀.relation_generator_set c, t₀.encard_ge_of_short_vector c, fun f => by rw [← heq, WeightedBranchData.map_relation_generator_set],
    fun f => by rw [← heq, WeightedBranchData.map_point_coordinate], fun f z hz => hG.up (h_loc_19471.relation_generator_size_bound hG h_loc_2360 h_loc_11719 f z hz) (by omega),
    fun f => hG.up (h_loc_19471.tensor_subspace_measure_bound hG c f) (by omega), fun A _ π hK => ?_⟩
  have h_loc_16015 : (t₀.map_abelian_variety_points π).IsNormalizedClassScaling c :=
    indexed_coordinate_family_condition.normalized_scaling_pushforward hG (i := 5) (hK.exists_prime_le_of_derivative_det_not_mem hG (by omega)) h_loc_2360 h_loc_11719 h_loc_19471 (heq ▸ ht)
  have h_loc_17562 := (h_loc_16015.uniform_basis_bound_composition hG (i := 5) hT h_loc_2360 h_loc_11719 (h_loc_19471.uniform_basis_bound_map π)).mono
    (hG.iterate_le_size_add_mul (j := 100) (by omega) le_rfl)
  have e₁ : (t₀.map_abelian_variety_points π).relation_generator_set c = fun f => π '' t₀.relation_generator_set c f := funext fun f => by rw [WeightedBranchData.map_relation_generator_set]
  have e₂ : (t₀.map_abelian_variety_points π).encard_ge_of_short_vector c = fun f => π (t₀.encard_ge_of_short_vector c f) := funext fun f => by rw [WeightedBranchData.map_point_coordinate]
  rwa [e₁, e₂] at h_loc_17562

end w_arith.scalar_extension_condition_1
