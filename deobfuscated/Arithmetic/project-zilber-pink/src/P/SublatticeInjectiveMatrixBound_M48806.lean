module

public import P.CompactChartDensityGluing_M69642
public import P.DisjointAverageNormDistBounds_M28661
public import P.DegreeBoundOfCoordinatesMem_M44989
public import P.ExistsBoundedIndexSpanningFamily_M22145
public import P.MemReindexIff_M97536
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089
public import P.MatrixMulActionEqCompApply_M68111

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone PrimeLocalAnalysis

section Elements
variable {A : DenseRationalPlaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem map_sum_submodule_from_cols {S : A.M.Sub ι} {B : A.M.Sub κ} (G : Matrix κ ι ℚ) (hB : B ≤ S.map G) :
    (S.sum_index_submodule B).map (Matrix.fromCols G 1) = S.map G := by
  apply le_antisymm
  · rw [int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.le_iff_pointwise]
    intro x hx
    rw [int_102.Sub.mem_sum_index_submodule_iff] at hx
    rw [int_102.Sub.mem_matrix_preimage_iff, arithmetic_action_from_cols, one_matrix_action]
    refine Submodule.add_mem _ (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨_, hx.1, rfl⟩) ?_
    exact (int_102.Sub.le_iff_pointwise.1 hB) hx.2
  · rw [int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.le_iff_pointwise]
    intro a ha
    rw [int_102.Sub.mem_matrix_preimage_iff]
    refine int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨Sum.elim a 0, ?_, ?_⟩
    · rw [int_102.Sub.mem_sum_index_submodule_iff]
      exact ⟨ha, Submodule.zero_mem _⟩
    · rw [arithmetic_action_from_cols, one_matrix_action]
      ext k
      simp

theorem projection_preimage_bot (S : A.M.Sub ι) (B : A.M.Sub κ) (G : Matrix κ ι ℚ) :
    S.sum_index_submodule B ⊓ int_102.Sub.exi_108 (Matrix.fromCols G 1) ⊥ ⊓
        int_102.Sub.exi_108 (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) ⊥ = ⊥ := by
  ext x
  simp only [int_102.Sub.inf_val, int_102.Sub.bot_val, Submodule.mem_inf, int_102.Sub.mem_matrix_preimage_iff, Submodule.mem_bot,
    arithmetic_action_from_cols, one_matrix_action, zero_matrix_action, add_zero]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    rw [h2, map_zero, zero_add] at h1
    funext j
    cases j with
    | inl i => exact congrFun h2 i
    | inr k => exact congrFun h1 k
  · rintro rfl
    refine ⟨⟨Submodule.zero_mem _, ?_⟩, rfl⟩
    show arithmeticAction_1 A.M.W G 0 + 0 = 0
    simp

theorem graph_projection_map {S S' : A.M.Sub ι} (hle : S' ≤ S) (G : Matrix κ ι ℚ) :
    S' ≤ (S.sum_index_submodule (S'.map G) ⊓ int_102.Sub.exi_108 (Matrix.fromCols G 1) ⊥).map
      (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) := by
  rw [int_102.Sub.le_iff_pointwise]
  intro a ha
  refine int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨Sum.elim a (-(arithmeticAction_1 A.M.W G a)), ?_, ?_⟩
  · simp only [int_102.Sub.inf_val, Submodule.mem_inf, int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.bot_val,
      Submodule.mem_bot, arithmetic_action_from_cols, one_matrix_action]
    refine ⟨⟨(int_102.Sub.le_iff_pointwise.1 hle) ha, ?_⟩, ?_⟩
    · exact Submodule.neg_mem _ (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨a, ha, rfl⟩)
    · funext k
      simp
  · rw [arithmetic_action_from_cols, one_matrix_action, zero_matrix_action]
    simp

end Elements

theorem sublattice_injective_matrix_bound {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {S S' : A.M.Sub ι} (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') (hle : S' ≤ S) (g : Matrix κ ι ℤ)
    (hg : Function.Injective g.mulVec) {N : ℕ} (hN : 1 ≤ N) (h_loc_11898 : rational_matrix_height_bound (cast_int_matrix ℚ g) N) :
    d.deg S - d.deg S' - (Fin_101.eta_100 S - Fin_101.eta_100 S') * Real.log N -
        3 * scaled_observable_preserves_invariant_tensors (Fintype.card ι + 2 * Fintype.card κ) ≤
      d.deg (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix g S) - d.deg (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix g S') := by
  classical
  set G : Matrix κ ι ℚ := cast_int_matrix ℚ g with h_loc_7129
  set B : A.M.Sub κ := DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix g S' with h_arg_4920
  set X : A.M.Sub (ι ⊕ κ) := DenseRationalPlaceSystem.is_big_o_finset_sum S B with h_loc_21112
  have hB : A.GeneratedSublattice B := DenseRationalPlaceSystem.generated_sublattice_map_2 _ hS'
  have hX : A.GeneratedSublattice X := DenseRationalPlaceSystem.generated_sublattice_combine hS hB
  have h_loc_22652 : B ≤ S.map G := int_102.Sub.map_monomial_1 _ hle
  have h_loc_16262 : Fin_101.eta_100 B = Fin_101.eta_100 S' := FiniteMatrixWeights.auxiliary_space_measure_eq hg S'
  have h_le_5901 : Fin_101.eta_100 (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix g S) = Fin_101.eta_100 S := FiniteMatrixWeights.auxiliary_space_measure_eq hg S
  have lie_103 : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have key := d.generated_sublattice_inf_matrix hS hB G (1 : Matrix κ κ ℚ) lie_103
  set is_term_binary_nat : Matrix κ (ι ⊕ κ) ℚ := Matrix.fromCols G ((N : ℚ) • (1 : Matrix κ κ ℚ)) with h_loc_4764
  have hnorm : rational_matrix_height_bound is_term_binary_nat N := by
    intro k j
    cases j with
    | inl i => simpa [h_loc_4764] using h_loc_11898 k i
    | inr k' =>
      by_cases hk : k = k'
      · subst hk; simp [h_loc_4764]
      · simp [h_loc_4764, Matrix.one_apply_ne hk]
  have h_loc_22161 : X.map is_term_binary_nat ≤ S.map G := by
    rw [int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.le_iff_pointwise]
    intro x hx
    rw [h_loc_21112, int_102.Sub.mem_sum_index_submodule_iff] at hx
    rw [int_102.Sub.mem_matrix_preimage_iff, h_loc_4764, arithmetic_action_from_cols, matrix_action_smul, one_matrix_action]
    refine Submodule.add_mem _ (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨_, hx.1, rfl⟩) (Submodule.smul_mem _ _ ?_)
    exact (int_102.Sub.le_iff_pointwise.1 h_loc_22652) hx.2
  have h_loc_2676 : Fin_101.eta_100 (X.map is_term_binary_nat) ≤ Fin_101.eta_100 S := (Fin_101.ratio_multiplier_mono h_loc_22161).trans_eq h_le_5901
  have bN := d.matrix_weight_le_rank_bound hX h_le_1119 hnorm
  have augmented_witt_coordinate := d.matrix_size_le_reciprocal_bound (X := X ⊓ int_102.Sub.exi_108 is_term_binary_nat ⊥)
    (DenseRationalPlaceSystem.generated_sublattice_inf hX (DenseRationalPlaceSystem.generated_sublattice_comap _ DenseRationalPlaceSystem.generated_sublattice_bot_1))
  set t1 : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g 1 with mem_base_of_mem_dvr_localizations
  set pr : Matrix ι (ι ⊕ κ) ℤ := Matrix.fromCols 1 0 with hpr
  have h_loc_9429 : cast_int_matrix ℚ t1 = Matrix.fromCols G 1 := by rw [mem_base_of_mem_dvr_localizations, has_hilbert_growth.cast_int_matrix_from_cols_1, has_hilbert_growth.map_int_cast_one_matrix]
  have h_loc_4376 : cast_int_matrix ℚ pr = Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ) := by
    rw [hpr, has_hilbert_growth.cast_int_matrix_from_cols_1, has_hilbert_growth.map_int_cast_one_matrix, has_hilbert_growth.cast_int_matrix_zero]
  set K : A.M.Sub (ι ⊕ κ) := X ⊓ int_102.Sub.exi_108 (Matrix.fromCols G 1) ⊥ with h_loc_10744
  have hK : A.GeneratedSublattice K := DenseRationalPlaceSystem.generated_sublattice_inf hX (DenseRationalPlaceSystem.generated_sublattice_comap _ DenseRationalPlaceSystem.generated_sublattice_bot_1)
  have v1 : d.rational_matrix_weight_1 X (Matrix.fromCols G 1) = d.compact_chart_density_gluing X t1 := by rw [← h_loc_9429, d.density_cast_int_matrix hX]
  have v2 : d.rational_matrix_weight_1 K (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) = d.compact_chart_density_gluing K pr := by
    rw [← h_loc_4376, d.density_cast_int_matrix hK]
  have h_loc_16501 : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t1 X = DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix g S := by
    show X.map (cast_int_matrix ℚ t1) = S.map G
    rw [h_loc_9429]; exact map_sum_submodule_from_cols G h_loc_22652
  have h_loc_4434 : DenseRationalPlaceSystem.local_bound_matrix_image t1 X = K := by
    show X ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ t1) ⊥ = K
    rw [h_loc_9429]
  have h_loc_3751 : DenseRationalPlaceSystem.local_bound_matrix_image pr K = ⊥ := by
    show K ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ pr) ⊥ = ⊥
    rw [h_loc_4376]; exact projection_preimage_bot S B G
  have h_le_7556 : Fin_101.eta_100 K = Fin_101.eta_100 S' := by
    have h1 := Fin_101.weight_eq_map_add_inf_ker (Matrix.fromCols G 1) X
    rw [map_sum_submodule_from_cols G h_loc_22652] at h1
    have h2 : Fin_101.eta_100 X = Fin_101.eta_100 S + Fin_101.eta_100 B := Fin_101.measure_sum_index_submodule S B
    have h3 : Fin_101.eta_100 (S.map G) = Fin_101.eta_100 S := h_le_5901
    rw [h_loc_10744]; linarith
  have h_loc_14678 : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix pr K = S' := by
    have hle' : S' ≤ DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix pr K := by
      show S' ≤ K.map (cast_int_matrix ℚ pr)
      rw [h_loc_4376]; exact graph_projection_map hle G
    have h_le_2981 : Fin_101.eta_100 (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix pr K) ≤ Fin_101.eta_100 S' := by
      have h1 := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ pr) K
      have h2 : K ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ pr) ⊥ = ⊥ := h_loc_3751
      rw [h2, Fin_101.bottom_weight_eq_zero] at h1
      show Fin_101.eta_100 (K.map (cast_int_matrix ℚ pr)) ≤ Fin_101.eta_100 S'
      linarith
    exact (Fin_101.eq_of_le_of_rank_ge hle' h_le_2981).symm
  have h_loc_4084 : d.deg X = d.deg S + d.deg B := d.sum_index_submodule S B hS hB
  have hτ1 := FiniteMatrixWeights.local_component_lifting_nonneg_1 t1 hX
  have hτ2 := FiniteMatrixWeights.local_component_lifting_nonneg_1 pr hK
  have e1 : d.compact_chart_density_gluing X t1 = d.deg S + d.deg B - d.deg K - d.deg (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix g S) + A.local_component_lifting t1 X := by
    unfold SubspaceDegree.compact_chart_density_gluing; rw [h_loc_4434, h_loc_16501, h_loc_4084]
  have e2 : d.compact_chart_density_gluing K pr = d.deg K - d.deg S' + A.local_component_lifting pr K := by
    unfold SubspaceDegree.compact_chart_density_gluing; rw [h_loc_3751, h_loc_14678, has_hilbert_growth.degree_bound_of_coordinates_mem d]; ring
  have exh_100 : Real.log |((N : ℚ) : ℝ)| = Real.log N := by
    rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg N)]
  rw [int_102.Sub.map_one_1, h_loc_16262, exh_100, v1, v2, e1, e2] at key
  have hcard : Fintype.card (ι ⊕ κ) = Fintype.card ι + Fintype.card κ := Fintype.card_sum
  rw [hcard] at bN
  have h_le_8615 : scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card κ) ≤ scaled_observable_preserves_invariant_tensors (Fintype.card ι + 2 * Fintype.card κ) :=
    integral_bound_mono_1 (by omega)
  have h_loc_19116 : scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card κ + Fintype.card κ) =
      scaled_observable_preserves_invariant_tensors (Fintype.card ι + 2 * Fintype.card κ) := by congr 1; ring
  rw [h_loc_19116] at bN
  have h_le_5243 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have h_le_4067 : Fin_101.eta_100 (X.map is_term_binary_nat) * Real.log N ≤ Fin_101.eta_100 S * Real.log N :=
    mul_le_mul_of_nonneg_right h_loc_2676 h_le_5243
  nlinarith [hτ1, hτ2, bN, augmented_witt_coordinate, key, h_le_8615, h_le_4067]

end com_125
