module
public import P.SizeRestrictToLineLe_M22638
public import P.LeSixfoldJump_M41122
public import P.PolynomialIndexSizeBound_M90636
import all P.LogModulusLe_M07797

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {G : ℕ → ℕ} {hT : FramePoleHypotheses} {s : WeightedBasisData} {d b : ℕ} {Ω : Type} {ψ φ : Type}

theorem LocalHeightFamily.UniformBasisBound.fiber_series_compatibility (hG : Num_100 G) (hs : s.SeparatedBasisData) (hb : s.UniformBasisBound b) (hd : d ≤ b)
    {V : LocalHeightFamily hT s d Ω} (hV : V.UniformBasisBound b) (c : PivotPairData s ψ φ) (hp : c.power = s.weighted_basis_size) {δ : ℝ}
    (hδ : 0 < δ) (prime_measure_eq_3 : δ ≤ 1) (F : ∀ o, (V.C o).PlaceAssignment c (V.lam o) (δ * V.J o)) :
    ∃ t : WeightedBranchData s ψ φ V.dedekind_fiber, ∀ o, (t.map_abelian_variety_points (V.value_1 o)).IsNormalizedClassScaling c ∧
      (V.C o).PolynomialBaseCompatibility c (V.f o) (F o).U (F o).q (t.map_abelian_variety_points (V.value_1 o)) ∧
      (t.map_abelian_variety_points (V.value_1 o)).base.UniformBasisBound (weighted_degree_filtration_3 _) (jump_1^[6] G b) ∧
      (∀ p, ((t.map_abelian_variety_points (V.value_1 o)).pair p).UniformBasisBound (weighted_degree_filtration_3 _) (jump_1^[6] G b)) ∧
      ∀ p, ∀ z ∈ (t.map_abelian_variety_points (V.value_1 o)).relation_generator_set c (.inl p),
        (field_weight_filtration (V.X o).F (V.J o)).size z ≤ jump_1^[6] G b := by
  classical
  have hB1 : ∀ o, 0 ≤ V.J o := fun o => zero_le_one.trans (V.one_le_log_norm_discr_sum o)
  have hB : ∀ o, 0 ≤ δ * V.J o := fun o => mul_nonneg hδ.le (hB1 o)
  have hmax : ∀ o, δ * V.J o ≤ δ * max 1 (V.J o) := fun o =>
    mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le
  let action_order_condition : V.dedekind_fiber := ⟨fun o => ((F o).U : (V.X o).F),
    compatible_sections_subring.nat_cast_mem_of_log_bound (fun o => (F o).U) δ fun o => ((F o).log_height_parameter_bound (hB o)).trans (hmax o)⟩
  let h_loc_7808 : V.dedekind_fiber := ⟨fun o => ((F o).U : (V.X o).F)⁻¹, compatible_sections_subring.inv_mem_of_residue_ne_zero action_order_condition.2⟩
  let exists_positive_trace_ratio : V.dedekind_fiber := ⟨fun o => ((F o).q : (V.X o).F),
    compatible_sections_subring.nat_cast_mem_of_log_bound (fun o => (F o).q) δ fun o => (F o).log_modulus_le.trans (hmax o)⟩
  let h_loc_23232 : V.dedekind_fiber := ⟨fun o => ((F o).q : (V.X o).F)⁻¹, compatible_sections_subring.inv_mem_of_residue_ne_zero exists_positive_trace_ratio.2⟩
  have hU : action_order_condition * h_loc_7808 = 1 := compatible_sections_subring.section_evaluation_family.eq fun o => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by have := (F o).two_le_scale_1; omega))
  have hq : exists_positive_trace_ratio * h_loc_23232 = 1 := compatible_sections_subring.section_evaluation_family.eq fun o => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by have := (F o).two_le_prime_pow_succ; omega))
  obtain ⟨e, h_subset_15, h_arg_12927, hbq, h_le_985, he, uniform_points_of_dehomogenization⟩ := V.exists_branch_coordinate_data_1 hG hs hb hU hq
  obtain ⟨cls, aev_102, h_loc_16015, hcan⟩ := V.exists_scaled_coefficient_table he fun f => c.eval_weighted_homogeneous_scale exists_positive_trace_ratio h_loc_23232 f
  have h1 : 1 ≤ b := by have := s.σ.two_le; have := hb.model.prime_matrix_condition_of_siegel_geometry; omega
  have hUs : ∀ o, (field_weight_filtration (V.X o).F (V.J o)).size (V.value_1 o e.U) ≤ b := fun o => by
    rw [h_subset_15]
    exact ((F o).auxiliary_index_card_le (hB o) (mul_le_of_le_one_left (hB1 o) prime_measure_eq_3)).1.trans h1
  choose P hP using fun p => hV.weight_filtration_comparison hG hb hd he hUs (c.first p) (c.second p) fun o => (F o).used p
  let cont_diff_at_smul_fderiv_apply : φ → V.dedekind_fiber := fun f => if c.ε f = 0 then action_order_condition else h_loc_7808
  let h_loc_18418 : φ → V.dedekind_fiber := fun f => if c.ε f = 0 then h_loc_7808 else action_order_condition
  let ar : Fin s.β.r → V.dedekind_fiber := fun i => ⟨fun o => (V.C o).a i, V.weighted_phase_mem i⟩
  let pt : φ → Fin s.β.r → Fin s.β.r → V.dedekind_fiber := fun f i j =>
    (ar j - ar i) * cont_diff_at_smul_fderiv_apply f ^ c.raise f i j * h_loc_18418 f ^ c.lower f i j
  let cp : φ → Fin s.β.r → Fin s.β.r → V.dedekind_fiber := fun f i j =>
    cont_diff_at_smul_fderiv_apply f * ⟨fun o => ((pt f i j).1 o)⁻¹, compatible_sections_subring.inv_mem_of_residue_ne_zero (pt f i j).2⟩
  set t : WeightedBranchData s ψ φ V.dedekind_fiber := ⟨e, cls, P, pt, cp⟩ with ht
  refine ⟨t, fun o => ?_⟩
  set v := V.value_1 o with wed_100
  have eval2_smul_of_is_homogeneous : ∀ f, (t.map_abelian_variety_points v).small c f = v (cont_diff_at_smul_fderiv_apply f) := fun f => by
    rw [WeightedBranchData.map_small]
    show v (if c.ε f = 0 then e.U else e.size_le_2) = v (if c.ε f = 0 then action_order_condition else h_loc_7808)
    rw [h_subset_15, h_arg_12927]
  have hinv : ∀ f, v (cont_diff_at_smul_fderiv_apply f) * v (h_loc_18418 f) = 1 := fun f => by
    show v (if c.ε f = 0 then action_order_condition else h_loc_7808) * v (if c.ε f = 0 then h_loc_7808 else action_order_condition) = 1
    split_ifs
    · rw [← map_mul, hU, map_one]
    · rw [← map_mul, mul_comm, hU, map_one]
  have h_loc_23841 : ∀ f, v (h_loc_18418 f) = (v (cont_diff_at_smul_fderiv_apply f))⁻¹ := fun f => eq_inv_of_mul_eq_one_right (hinv f)
  have hva : ∀ i, v (e.value_1 i) = (V.C o).a i := fun i => congrFun (he o).value i
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ f i j, v (pt f i j) =
      ((V.C o).a j - (V.C o).a i) * v (cont_diff_at_smul_fderiv_apply f) ^ c.raise f i j * v (h_loc_18418 f) ^ c.lower f i j := fun f i j => by
    show v ((ar j - ar i) * cont_diff_at_smul_fderiv_apply f ^ c.raise f i j * h_loc_18418 f ^ c.lower f i j) = _
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    rfl
  have hcp : ∀ f i j, v (cp f i j) = v (cont_diff_at_smul_fderiv_apply f) * (v (pt f i j))⁻¹ := fun f i j => by
    show v (cont_diff_at_smul_fderiv_apply f * _) = _
    rw [map_mul]
    rfl
  have hle_119 : ∀ l, FinitePlace.mk l (v e.U) ≤ 1 := fun l => by
    rw [h_subset_15, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    apply NumberField.HeightOneSpectrum.adicAbv_natCast_le_one
  refine ⟨⟨(he o).polynomial_condition_of_genus_bound, h_loc_16015 o c.toWeightedLineSystem, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨he o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (uniform_points_of_dehomogenization o).mono (hG.le_jump_iterate_of_le le_rfl (by norm_num)),
    fun p => (hP p o).2.2.1, fun p z hz => ?_⟩
  · intro f
    rw [hp]
    exact (hP f o).1
  · intro f
    show v (cls.scale f (.inl c.pivot_index)) = v e.q ^ _
    rw [aev_102, hbq]
    simp [PivotPairData.eval_weighted_homogeneous_scale]
  · intro f i hi
    show v (cls.scale f (.inl i)) = v e.computable_inv ^ _
    have eva_108 : i ≠ c.pivot_index := by
      rintro rfl
      simp [ValuationUnitChart.exists_bounded_power_expansion] at hi
    rw [aev_102, h_le_985]
    simp [PivotPairData.eval_weighted_homogeneous_scale, eva_108]
  · intro f i j hij
    rw [eval2_smul_of_is_homogeneous]
    show (v (e.value_1 j) - v (e.value_1 i)) * _ = _ * v (pt f i j)
    rw [hva, hva, exists_ad_nilpotent_eigenvector_of_row_pairings]
    calc _ = ((V.C o).a j - (V.C o).a i) * v (cont_diff_at_smul_fderiv_apply f) ^ c.raise f i j * (v (cont_diff_at_smul_fderiv_apply f) * v (h_loc_18418 f)) ^ c.lower f i j := by
          rw [hinv, one_pow, mul_one]
      _ = _ := by ring
  · intro f i j hij
    rw [eval2_smul_of_is_homogeneous]
    show v (pt f i j) * v (cp f i j) = _
    have hu : v (cont_diff_at_smul_fderiv_apply f) ≠ 0 := left_ne_zero_of_mul_eq_one (hinv f)
    have hu' : v (h_loc_18418 f) ≠ 0 := right_ne_zero_of_mul_eq_one (hinv f)
    have eva_108 : v (pt f i j) ≠ 0 := by
      rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 ((V.C o).injective.ne hij.symm)) (pow_ne_zero _ hu))
        (pow_ne_zero _ hu')
    rw [hcp, mul_left_comm, mul_inv_cancel₀ eva_108, mul_one]
  · show v e.U = _
    rw [h_subset_15]
    rfl
  · show v e.size_le_2 = _
    rw [h_arg_12927]
    rfl
  · show v e.q = _
    rw [hbq]
    rfl
  · show v e.computable_inv = _
    rw [h_le_985]
    rfl
  · intro f η
    have h := hcan o f η
    simp only [c.weighted_evaluation_map_1] at h
    exact h
  · intro f i j
    rw [eval2_smul_of_is_homogeneous]
    show v (pt f i j) = _
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings, two_variable_power_term, div_eq_mul_inv, h_loc_23841, inv_pow]
  · intro f i j
    rw [eval2_smul_of_is_homogeneous]
    show v (cp f i j) = v (cont_diff_at_smul_fderiv_apply f) / v (pt f i j)
    rw [hcp, div_eq_mul_inv]
  · intro p l hl mat_106 z hz
    have hz' : z ∈ ((P p).map_abelian_variety_points v).relation_generator_set (e.map_abelian_variety_points v) (c.first p) c.power := hz
    rw [hp] at hz'
    exact (hP p o).2.1 l hl mat_106 (hle_119 l) z hz'
  · have hz' : z ∈ ((P p).map_abelian_variety_points v).relation_generator_set (e.map_abelian_variety_points v) (c.first p) c.power := hz
    rw [hp] at hz'
    exact (hP p o).2.2.2 z hz'

end w_arith.scalar_extension_condition_1
