module

public import P.IntegralLieMatrixRealization_M45919
public import P.FieldRangeLeOfRatiosGenerate_M06834
public import P.MemProductFiltrationIff_M78263
public import P.TaylorCoeffEqBinomialSum_M94537
public import P.MonicAuxiliaryIntPolynomial_M55086
public import P.WittLevelRepresentationBound_M08736
public import P.EventuallyCommonZeroCondition_M35098
public import P.FiberInvariantAtInfinity_M33027
public import P.SubmoduleValueEqLimit_M04575
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089
public import P.DegreeBoundOfCoordinatesMem_M44989

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

namespace PolynomialDeterminants

open ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.PolynomialMatrix_5

variable {k : ℕ}

def fin_block_equiv (R : ℕ) : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := (box_index_equiv R).trans Fin.revPerm

theorem val_reverse_index {R : ℕ} (p : Fin (2 * R) × Fin k) :
    ((fin_block_equiv R p : Fin (2 * R * k)) : ℕ) = 2 * R * k - 1 - (box_index_equiv R p : ℕ) := by
  simp [fin_block_equiv, Fin.val_rev]
  omega

theorem reindexing_matrix_action {W : Type*} [AddCommGroup W] [Module ℚ W] {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : ι → W) (j : κ) : arithmeticAction_1 W (reindexing_matrix ℚ e) x j = x (e.symm j) := by
  rw [Ari_102.binary_map_apply_eq_sum, Finset.sum_eq_single (e.symm j)]
  · simp [reindexing_matrix]
  · intro i _ hi
    have : e i ≠ j := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [reindexing_matrix, this]
  · simp

theorem binary_monomial_action_eq_last {W : Type*} [AddCommGroup W] [Module ℚ W] (d : ℕ) (y : Fin (d + 1) → W) (u : Unit) :
    arithmeticAction_1 W (binary_monomial_row ((1 : ℚ), 0) (d + 1)) y u = y (Fin.last d) := by
  rw [Ari_102.binary_map_apply_eq_sum, Finset.sum_eq_single (Fin.last d)]
  · simp [binary_monomial_row]
  · intro i _ hi
    have hi' : (i : ℕ) < d := Fin.val_lt_last hi
    simp [binary_monomial_row]
    left
    omega
  · simp

theorem ternary_matrix_action_above_degree {W : Type*} [AddCommGroup W] [Module ℚ W] (node : Fin k → ℤ) {R d : ℕ}
    (x : Fin (2 * R) × Fin k → W) (hx : ∀ p, d < (box_index_equiv R p : ℕ) → x p = 0) (m : Fin (2 * R * k))
    (hm : d < (m : ℕ)) : arithmeticAction_1 W (cast_int_matrix ℚ (ternary_matrix_1 node R)) x m = 0 := by
  rw [Ari_102.binary_map_apply_eq_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rcases lt_or_ge (box_index_equiv R p : ℕ) m with h | h
  · simp [cast_int_matrix, ternary_matrix_eq_zero_of_lt node h]
  · simp [hx p (by omega)]

theorem ternary_matrix_action_apply {W : Type*} [AddCommGroup W] [Module ℚ W] (node : Fin k → ℤ) {R d : ℕ}
    (x : Fin (2 * R) × Fin k → W) (hx : ∀ p, d < (box_index_equiv R p : ℕ) → x p = 0) (hd : d < 2 * R * k) :
    arithmeticAction_1 W (cast_int_matrix ℚ (ternary_matrix_1 node R)) x ⟨d, hd⟩ = x ((box_index_equiv R).symm ⟨d, hd⟩) := by
  rw [Ari_102.binary_map_apply_eq_sum, Finset.sum_eq_single ((box_index_equiv R).symm ⟨d, hd⟩)]
  · have h1 := ternary_matrix_diagonal node ((box_index_equiv R).symm ⟨d, hd⟩)
    rw [Equiv.apply_symm_apply] at h1
    simp [cast_int_matrix, h1]
  · intro p _ hp
    have eva_108 : (box_index_equiv R p : ℕ) ≠ d := fun h => hp (by rw [Equiv.eq_symm_apply]; exact Fin.ext h)
    rcases lt_or_gt_of_ne eva_108 with h | h
    · simp [cast_int_matrix, ternary_matrix_eq_zero_of_lt node (n := ⟨d, hd⟩) h]
    · simp [hx p h]
  · simp

theorem pull_filtration_value {A : DenseRationalPlaceSystem} (E : IntegralUnimodularTuple A k) (node : Fin k → ℤ) (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = gal_200 (node v))
    {R : ℕ} (hR : ∀ v, E.R v = R) {n : ℕ} (hn : n < 2 * R * k) :
    com_125.submodule_value_eq_limit n (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (fin_block_equiv R) (pull node R (paired_block_subspace E.z R))) =
      (E.map_111 (2 * R * k - 1 - n + 1)).map (binary_monomial_row ((1 : ℚ), 0) (2 * R * k - 1 - n + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, 2 * R * k - 1 - n = d := ⟨_, rfl⟩
  rw [hd]
  have h_le_4383 : d < 2 * R * k := by omega
  have hP := degree_filtration_matrix_preimage E node hg hR
  have hsymm : (fin_block_equiv R).symm ⟨n, hn⟩ = (box_index_equiv R).symm ⟨d, h_le_4383⟩ := by
    rw [Equiv.symm_apply_eq]
    ext
    rw [val_reverse_index, Equiv.apply_symm_apply]
    simp only
    omega
  ext c
  rw [com_125.mem_coordinate_image_iff_2 hn, int_102.Sub.variable_pow_eq_sum_iff_map]
  constructor
  · rintro ⟨g, h_le_7478, h0, hc⟩
    obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 h_le_7478
    have hxv : ∀ p, d < (box_index_equiv R p : ℕ) → x p = 0 := fun p hp => by
      have h := h0 (fin_block_equiv R p) (by rw [val_reverse_index]; omega)
      rwa [reindexing_matrix_action, Equiv.symm_apply_apply] at h
    rw [hP, int_102.Sub.mem_matrix_preimage_iff] at hx
    refine ⟨fun m => arithmeticAction_1 A.M.W (cast_int_matrix ℚ (ternary_matrix_1 node R)) x (Fin.castLE h_le_4383 m),
      (mem_degree_filtration_iff_truncate E node hg hR h_le_4383 _ (ternary_matrix_action_above_degree node x hxv)).1 hx, ?_⟩
    funext u
    rw [binary_monomial_action_eq_last, ← hc, reindexing_matrix_action, hsymm, ← ternary_matrix_action_apply node x hxv h_le_4383]
    rfl
  · rintro ⟨y', hy', hc⟩
    let y : Fin (2 * R * k) → A.M.W := fun m => if h : (m : ℕ) ≤ d then y' ⟨m, by omega⟩ else 0
    have hyv : ∀ m : Fin (2 * R * k), d < (m : ℕ) → y m = 0 := fun m hm => by
      simp [y, not_le.2 hm]
    have trace_bound_of_entry_bounds : (fun m : Fin (d + 1) => y (Fin.castLE h_le_4383 m)) = y' := by
      funext m
      have hm : (m : ℕ) ≤ d := Nat.lt_succ_iff.1 m.isLt
      simp [y, hm]
    have hy : y ∈ (E.map_111 (2 * R * k)).1 := (mem_degree_filtration_iff_truncate E node hg hR h_le_4383 y hyv).2 (trace_bound_of_entry_bounds ▸ hy')
    obtain ⟨x, hxB, hxv⟩ := exists_local_matrix_preimage node y d hyv
    refine ⟨arithmeticAction_1 A.M.W (reindexing_matrix ℚ (fin_block_equiv R)) x,
      int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨x, by rw [hP, int_102.Sub.mem_matrix_preimage_iff, hxB]; exact hy, rfl⟩, fun j hj => ?_, ?_⟩
    · rw [reindexing_matrix_action]
      refine hxv _ ?_
      have h := val_reverse_index (R := R) ((fin_block_equiv R).symm j)
      rw [Equiv.apply_symm_apply] at h
      omega
    · rw [reindexing_matrix_action, hsymm, ← ternary_matrix_action_apply node x hxv h_le_4383, hxB, ← hc, binary_monomial_action_eq_last]
      simp [y]
      rfl

theorem uniform_radius_degree_bound : ∃ C : ℝ, ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (k : ℕ) (E : IntegralUnimodularTuple A k) (node : Fin k → ℤ)
    (R : ℕ), 1 ≤ k → Function.Injective node → (∀ v, E.exists_factorial_unit_threshold_of_std v = gal_200 (node v)) → (∀ v, E.R v = R) → 1 ≤ R →
      d.D (E.exi_113 (1, 0)) ≤ -d.deg (pull node R (paired_block_subspace E.z R)) + C * k * R * Real.log (2 * k * R) := by
  refine ⟨4, fun A d k E node R hk _ hg hR hR1 => ?_⟩
  have hN2 : 2 ≤ 2 * R * k := by
    calc 2 = 2 * 1 * 1 := rfl
      _ ≤ 2 * R * k := by gcongr
  have h_loc_2631 : A.GeneratedSublattice (pull node R (paired_block_subspace E.z R)) :=
    DenseRationalPlaceSystem.generated_sublattice_comap _ (DenseRationalPlaceSystem.generated_sublattice_weighted_product_1 fun v => DenseRationalPlaceSystem.generated_sublattice_product fun m => (E.fin v).2 _)
  have h_loc_2234 : A.GeneratedSublattice (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (fin_block_equiv R) (pull node R (paired_block_subspace E.z R))) := DenseRationalPlaceSystem.generated_sublattice_map_2 _ h_loc_2631
  have h_loc_10960 := com_125.sum_degree_ge_clog d h_loc_2234
  rw [d.reindex _ _ h_loc_2631] at h_loc_10960
  have residue_pair_value_1 : E.uniform_polynomial_criterion ((1 : ℚ), 0) := by
    refine ⟨by simp, fun v => ?_⟩
    simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, E.cast v, hg v, gal_200, cast_int_matrix]
  have h_loc_6553 : ∑ n ∈ Finset.range (2 * R * k),
      d.deg (com_125.submodule_value_eq_limit n (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (fin_block_equiv R) (pull node R (paired_block_subspace E.z R)))) =
        ∑ j ∈ Finset.range (2 * R * k), d.deg ((E.exi_113 ((1 : ℚ), 0)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - (j : ℕ))) := by
    rw [← Finset.sum_range_reflect (fun j : ℕ => d.deg ((E.exi_113 ((1 : ℚ), 0)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - (j : ℕ))))]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [pull_filtration_value E node hg hR hn, PrimeMatrixMethods.filtration_map_binary_row E.toData_1 residue_pair_value_1]
  have h_loc_4634 : 2 * E.arithmetic_compatibility_of_three_comparisons = 2 * R * k := by
    simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hq : eventually_bounded_family_relation_of_mem_adjoin ((1 : ℤ), (0 : ℤ)) = ((1 : ℚ), (0 : ℚ)) := by simp [eventually_bounded_family_relation_of_mem_adjoin]
  have hD := com_125.IntegrableFunctions_5.filtration_step_of_adjoined_constants d E (p := ((1 : ℤ), (0 : ℤ))) isCoprime_one_left (hq ▸ residue_pair_value_1)
  rw [hq, Finset.sum_neg_distrib, h_loc_4634] at hD
  have hc1 : 1 ≤ Nat.clog 2 (2 * R * k) := Nat.clog_pos (by norm_num) hN2
  have ten_101 : 2 ^ (Nat.clog 2 (2 * R * k) - 1) < 2 * R * k := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hN2
    simpa [Nat.pred_eq_sub_one] using this
  have exh_100 : ((Nat.clog 2 (2 * R * k) : ℝ) - 1) * Real.log 2 < Real.log ((2 * R * k : ℕ) : ℝ) := by
    have h := Real.log_lt_log (by positivity)
      (show ((2 : ℝ) ^ (Nat.clog 2 (2 * R * k) - 1)) < ((2 * R * k : ℕ) : ℝ) by exact_mod_cast ten_101)
    rw [Real.log_pow, Nat.cast_sub hc1, Nat.cast_one] at h
    exact h
  have exc_100 : Real.log 2 ≤ Real.log ((2 * R * k : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
  have h_loc_19003 : ((2 * R * k : ℕ) : ℝ) = 2 * k * R := by push_cast; ring
  have hconst : ((2 * R * k : ℕ) : ℝ) * (Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2 ≤
      4 * k * R * Real.log (2 * k * R) := by
    calc ((2 * R * k : ℕ) : ℝ) * (Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2
        = ((2 * R * k : ℕ) : ℝ) * ((Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2) := by ring
      _ ≤ ((2 * R * k : ℕ) : ℝ) * (2 * Real.log ((2 * R * k : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sub_mul, one_mul] at exh_100
        linarith
      _ = 4 * k * R * Real.log (2 * k * R) := by rw [h_loc_19003]; ring
  linarith

theorem sum_fin_eq_sum_ioc (f : ℝ → ℝ) (R : ℕ) :
    ∑ m : Fin (2 * R), f ((R : ℝ) - (m : ℕ)) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f (i : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => f ((R : ℝ) - (m : ℕ)))]
  refine Finset.sum_nbij' (fun m : ℕ => (R : ℤ) - m) (fun i : ℤ => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ioc] at hm ⊢
    omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro m _
    simp
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_Ioc] at hi
    omega
  · intro m _
    push_cast
    rfl

theorem degree_paired_block_subspace {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {k : ℕ} (E : IntegralUnimodularTuple A k) {R : ℕ} (hR : ∀ v, E.R v = R) :
    d.deg (paired_block_subspace E.z R) = -∑ v, d.D (E.z v) := by
  have hw : ∀ v (m : Fin (2 * R)), A.GeneratedSublattice ((E.z v).step ((R : ℝ) - (m : ℕ))) := fun v m => (E.fin v).2 _
  rw [paired_block_subspace, d.degree_product_eq_sum (fun v => DenseRationalPlaceSystem.generated_sublattice_product (hw v)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hint : weighted_atlas_transform.is_bounded_integral_filtration (E.z v) R := hR v ▸ E.int v
  rw [d.sum_transform_degree (hw v), com_125.degree_eq_neg_sum_steps d (E.fin v) hint, neg_neg]
  exact sum_fin_eq_sum_ioc (fun a => d.deg ((E.z v).step a)) R

end PolynomialDeterminants

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
