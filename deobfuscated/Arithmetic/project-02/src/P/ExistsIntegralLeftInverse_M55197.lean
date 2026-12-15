module
public import P.EvalWeightedHomogeneousScale_M39248
public import P.ExistsCompatibleLocalBasis_M02281
public import P.MulVecEqSumSmulCol_M82621

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

private theorem MarkedLineFamily.weighted_eval_map {s : WeightedBasisData} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (t : MarkedLineFamily s) (A : ℕ) (tendsto_inv_one : chart_finite_index s.σ.g → R) (computable_inv : R) (i : dimension_indexed_polynomial_indices s.σ.g) :
    φ (t.eval_weighted_homogeneous_scale A tendsto_inv_one computable_inv i) = t.eval_weighted_homogeneous_scale A (fun j => φ (tendsto_inv_one j)) (φ computable_inv) i := by
  rcases i with i | (_ | _) <;> simp only [MarkedLineFamily.eval_weighted_homogeneous_scale] <;> (try split_ifs) <;> simp

variable {hT : FramePoleHypotheses} {s : WeightedBasisData} {d : ℕ} {Ω : Type} {V : LocalHeightFamily hT s d Ω} {pivot : Fin (two_mul_sub_one_mul_pred s.σ.g 4)} {A : ℕ} {c δ : ℝ}
  {Λ : Set (MarkedLineFamily s)}

private theorem LocalHeightFamily.exists_common_denominator_presentation (V : LocalHeightFamily hT s d Ω) (x : ∀ o, (V.X o).F)
    (hx : ∀ o, ht (x o) ≤ c * V.J o) : ∃ y : V.dedekind_fiber, ∀ o, V.value_1 o y = x o := by
  refine ⟨⟨x, compatible_sections_subring.valuation_base_change_of_order_one.mpr ⟨max c 0, fun o => (hx o).trans ?_⟩⟩, fun o => rfl⟩
  have h1 := V.toWeightedTranslationFamily.one_le_log_norm_discr_sum o
  calc c * V.J o ≤ max c 0 * V.J o := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    _ ≤ max c 0 * max 1 (V.J o) := mul_le_mul_of_nonneg_left (le_max_right _ _) (le_max_right _ _)

private theorem LocalHeightFamily.exists_integral_left_inverse (V : LocalHeightFamily hT s d Ω) (x : V.dedekind_fiber) :
    ∃ y : V.dedekind_fiber, ∀ o, V.value_1 o y = (V.value_1 o x)⁻¹ :=
  ⟨⟨_, compatible_sections_subring.inv_mem_of_residue_ne_zero x.2⟩, fun _ => rfl⟩

theorem LocalMarkedLineData.exists_weighted_monomial_system (hs : s.SeparatedBasisData) (h : ∀ o, LocalMarkedLineData V pivot A c δ o)
    (hΛ : ∀ o, (h o).filtration_pair_component = Λ) :
    ∃ D : WeightedThetaTable s Λ V.dedekind_fiber, ∀ o, (D.map_abelian_variety_points (V.value_1 o)).IsNormalizedClassScaling (MarkedLineFamily.affine_chart_of_stalk_condition Λ A pivot) ∧
      (h o).Isw_100 (D.map_abelian_variety_points (V.value_1 o)) := by
  classical
  obtain ⟨U, h_loc_6472⟩ := V.exists_common_denominator_presentation (c := c) (fun o => ((h o).U : (V.X o).F)) fun o =>
    (ht_nat_cast_le_log _).trans (h o).log_height_parameter_bound
  obtain ⟨q, hqv⟩ := V.exists_common_denominator_presentation (c := c) (fun o => ((h o).q : (V.X o).F)) fun o =>
    (ht_nat_cast_le_log _).trans (h o).log_modulus_le
  obtain ⟨size_le_2, hUinv⟩ := V.exists_integral_left_inverse U
  obtain ⟨computable_inv, h_loc_19775⟩ := V.exists_integral_left_inverse q
  choose t htv using fun i => V.exists_common_denominator_presentation (c := c) (fun o => (h o).t i) fun o => (h o).field_data_eq i
  choose tendsto_inv_one h_loc_3363 using fun i => V.exists_integral_left_inverse (t i)
  simp only [h_loc_6472, hqv, htv] at hUinv h_loc_19775 h_loc_3363
  have h_loc_12483 : U * size_le_2 = 1 := Subtype.ext <| funext fun o => by
    change V.value_1 o (U * size_le_2) = V.value_1 o 1
    rw [map_mul, map_one, h_loc_6472, hUinv, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (h o).dedekind_data_eq.ne')]
  have hlo_172 : q * computable_inv = 1 := Subtype.ext <| funext fun o => by
    change V.value_1 o (q * computable_inv) = V.value_1 o 1
    rw [map_mul, map_one, hqv, h_loc_19775, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (h o).q_pos.ne')]
  obtain ⟨b, h_subset_15, h_arg_14119, hbq, h_arg_11990, hb⟩ := V.exists_compatible_local_basis hs h_loc_12483 hlo_172
  let sc : Λ → dimension_indexed_polynomial_indices s.σ.g → V.dedekind_fiber := fun f => f.1.eval_weighted_homogeneous_scale A tendsto_inv_one computable_inv
  have aev_102 : ∀ o (f : Λ) i, V.value_1 o (sc f i) = (h o).eval_weighted_homogeneous_scale f.1 i := fun o f i => by
    simp only [sc, MarkedLineFamily.weighted_eval_map, h_loc_3363, h_loc_19775]
  obtain ⟨cl, nonvanishing_on_closed_ball_of_frequently, h_loc_16015, hcan⟩ := V.exists_scaled_coefficient_table hb sc
  let B : Λ → Matrix (Fin (two_mul_sub_one_mul_pred s.σ.g 4)) (Fin (two_mul_sub_one_mul_pred s.σ.g 4)) V.dedekind_fiber := fun f =>
    Matrix.of fun l a => ((cl.table f (f.1.line l)).τ (f.1.exists_smooth_cutoff_ball l a)).coeff (f.1.index l)
  have hB : ∀ o (f : Λ), (B f).map (V.value_1 o) = (V.C o).period_matrix (V.f o) f.1 ((h o).eval_weighted_homogeneous_scale f.1) := by
    intro o f
    ext l a
    have := (hcan o f (f.1.line l)).trace (f.1.exists_smooth_cutoff_ball l a)
    simp only [WeightedCoefficientTable.map_abelian_variety_points, AdjoinedPolynomialFamily.map_abelian_variety_points, aev_102] at this
    simp only [B, Matrix.map_apply, Matrix.of_apply, LocalPolynomialData.period_matrix, ← this, Polynomial.coeff_map]
  have hinv : ∀ o (f : Λ), ∃ N : Matrix (Fin (two_mul_sub_one_mul_pred s.σ.g 4)) (Fin (two_mul_sub_one_mul_pred s.σ.g 4)) (V.X o).F, N * (V.C o).period_matrix (V.f o) f.1 ((h o).eval_weighted_homogeneous_scale f.1) = 1 := by
    intro o f
    have hf : f.1 ∈ (h o).filtration_pair_component := (hΛ o).symm ▸ f.2
    rcases hf with ⟨l, hl⟩ | ⟨v, wed_100⟩
    · obtain ⟨N, hN, -⟩ := ((h o).ideal_data_eq l).inverse
      exact ⟨N, by rw [← hl]; exact hN⟩
    · obtain ⟨N, hN, -⟩ := ((h o).inherited_eq v).inverse
      exact ⟨N, by rw [← wed_100]; exact hN⟩
  have hleft : ∀ f : Λ, ∃ N : Matrix _ _ V.dedekind_fiber, N * B f = 1 := fun f =>
    compatible_sections_subring.exists_left_inverse_of_injective_mul_vec (B f) fun o => by
      rw [Matrix.linearIndependent_cols_iff_isUnit]
      change IsUnit ((B f).map (V.value_1 o))
      rw [hB o f]
      obtain ⟨N, hN⟩ := hinv o f
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hN)
  choose N' hN' using hleft
  let θ : Λ → Fin (two_mul_sub_one_mul_pred s.σ.g 4) → V.dedekind_fiber := fun f a =>
    if f.1.infinite then t ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩ * computable_inv ^ 8 else 1
  let M : Λ → Fin (two_mul_sub_one_mul_pred s.σ.g 4) → V.dedekind_fiber := fun f j =>
    U * q ^ (8 * f.1.place_degree_bound) * sc f (s.weighted_basis_entry pivot) * N' f pivot j
  have h_loc_16134 : ∀ (f : Λ) a, ∑ l, M f l * B f l a =
      if a = pivot then U * q ^ (8 * f.1.place_degree_bound) * sc f (s.weighted_basis_entry a) else 0 := by
    intro f a
    have := congr_fun (congr_fun (hN' f) pivot) a
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [M, mul_assoc, ← Finset.mul_sum, this]
    by_cases ha : a = pivot
    · subst ha
      simp
    · simp [ha, Ne.symm ha]
  have h_loc_20578 : ∀ o (f : Λ), V.value_1 o (cl.scale f (.inr true)) = 1 := fun o f => by
    rw [nonvanishing_on_closed_ball_of_frequently, aev_102]
    simp [MarkedLineFamily.eval_weighted_homogeneous_scale]
  refine ⟨⟨b, cl, θ, M⟩, fun o => ⟨⟨(hb o).polynomial_condition_of_genus_bound, h_loc_16015 o _, fun f => h_loc_20578 o f, fun f a => ?_,
    fun f i hi hi' => ?_, fun f a => ?_⟩, ⟨?_, ?_, fun f η => ?_, fun f a => ?_, fun f N hN j => ?_⟩⟩⟩
  · change V.value_1 o (θ f a) * V.value_1 o (cl.scale f (s.weighted_basis_entry a)) = V.value_1 o b.computable_inv ^ (8 * f.1.place_degree_bound)
    rw [nonvanishing_on_closed_ball_of_frequently, aev_102, h_arg_11990, h_loc_19775]
    simp only [θ, MarkedLineFamily.eval_weighted_homogeneous_scale, MarkedLineFamily.place_degree_bound, ValuationUnitChart.exists_admissible_scale_index]
    split_ifs with hinf
    · rw [map_mul, map_pow, htv, h_loc_19775, mul_one, mul_assoc, mul_left_comm,
        mul_inv_cancel₀ ((h o).laurent_single_one_ne_zero _), mul_one]
    · simp
  · change V.value_1 o (cl.scale f (.inl i)) = V.value_1 o b.computable_inv ^ (A * f.1.place_degree_bound)
    rw [nonvanishing_on_closed_ball_of_frequently, aev_102, h_arg_11990, h_loc_19775]
    simp only [MarkedLineFamily.eval_weighted_homogeneous_scale, MarkedLineFamily.place_degree_bound]
    split_ifs with hinf h4
    · omega
    · simp
    · simp
  · have := congrArg (V.value_1 o) (h_loc_16134 f a)
    simp only [map_sum, map_mul, map_pow, apply_ite (V.value_1 o), map_zero] at this
    change ∑ l, V.value_1 o (M f l) * (((cl.table f (f.1.line l)).τ (f.1.exists_smooth_cutoff_ball l a)).map (V.value_1 o)).coeff
        (f.1.index l) = if a = pivot then V.value_1 o b.U * V.value_1 o b.q ^ (8 * f.1.place_degree_bound) *
          V.value_1 o (cl.scale f (s.weighted_basis_entry a)) else 0
    rw [h_subset_15, hbq, nonvanishing_on_closed_ball_of_frequently]
    simpa only [B, Matrix.of_apply, Polynomial.coeff_map] using this
  · change V.value_1 o b.size_le_2 = _
    rw [h_arg_14119, hUinv]
  · change V.value_1 o b.computable_inv = _
    rw [h_arg_11990, h_loc_19775]
  · have := hcan o f η
    simp only [aev_102] at this
    exact this
  · change V.value_1 o (θ f a) = _
    simp only [θ]
    split_ifs
    · rw [map_mul, map_pow, htv, h_loc_19775]
    · exact map_one _
  · have is_unit_of_matrix_base_change : (N' f).map (V.value_1 o) * (V.C o).period_matrix (V.f o) f.1 ((h o).eval_weighted_homogeneous_scale f.1) = 1 := by
      rw [← hB o f, ← Matrix.map_mul, hN' f, Matrix.map_one _ (map_zero _) (map_one _)]
    have h_loc_21775 := Matrix.left_inv_eq_left_inv hN is_unit_of_matrix_base_change
    change V.value_1 o (M f j) = _
    rw [h_loc_21775]
    simp only [M, map_mul, map_pow, h_loc_6472, hqv, aev_102, Matrix.map_apply]

end w_arith.scalar_extension_condition_1
