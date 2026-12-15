module

public import P.FinitePolynomialSystemEstimate_M44771
public import P.RelSupAddRelInf_M21322

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace Ari_102
namespace PrimeMatrixFamilies
open DenseRationalPlaceSystem int_102.Sub Matrix
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}

theorem generated_inf_matrix_image (h₀ : A.GeneratedSublattice S₀) (hU : A.GeneratedSublattice U) : A.GeneratedSublattice (S₀ ⊓ U.exi_108 t) := generated_sublattice_inf h₀ (generated_sublattice_comap t hU)

theorem map_inf_preimage_of_surjective (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) : (S₀ ⊓ U.exi_108 t).map t = U := by
  rw [map_inf_comap, ht, top_inf_eq]

theorem abs_log_norm_sub_le (h₀ : A.GeneratedSublattice S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.GeneratedSublattice U) {q : ℚ} (hq : 0 < q)
    (hn : rational_matrix_height_bound t q) : |d.finite_support_mul_log_norm S₀ t U - (d.rational_matrix_weight_1 S₀ t - d.rational_matrix_weight_1 (is_big_o_finset_sum S₀ U) (fromCols t (q • 1)) +
      Fin_101.eta_100 U * Real.log q)| ≤ 3 * scaled_observable_preserves_invariant_tensors (2 * Fintype.card ι + 1) := by
  classical
  set K := is_big_o_finset_sum S₀ U ⊓ int_102.Sub.exi_108 (fromCols t (q • (1 : Matrix Unit Unit ℚ))) ⊥ with h_loc_10744
  have hK : A.GeneratedSublattice K := generated_sublattice_inf_kernel (generated_sublattice_combine h₀ hU) _
  have hq' : (0 : ℝ) < q := Rat.cast_pos.2 hq
  have mem_iff_height_zero : ∀ {x}, x ∈ K.1 ↔ ((fun i => x (.inl i)) ∈ S₀.1 ∧ (fun k => x (.inr k)) ∈ U.1) ∧
      arithmeticAction_1 A.M.W t (fun i => x (.inl i)) = -q • fun k => x (.inr k) := by
    intro x
    simp only [h_loc_10744, mem_inf_iff_1, mem_sum_index_submodule_iff, mem_matrix_preimage_iff, mem_bot_of_empty_variables, arithmetic_action_from_cols, matrix_action_smul, one_matrix_action, neg_smul,
      eq_neg_iff_add_eq_zero]
  have fst : K.map (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ)) ≤ S₀ ⊓ U.exi_108 t := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨ha, hu⟩, e⟩ := mem_iff_height_zero.1 hx
    rw [arithmetic_action_from_cols, one_matrix_action, zero_matrix_action, add_zero]
    exact ⟨ha, mem_matrix_preimage_iff.2 (e ▸ U.1.smul_mem _ hu)⟩
  have graph : (S₀ ⊓ U.exi_108 t).map (fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t)) ≤ K := by
    rintro _ ⟨a, ha, rfl⟩
    rw [arithmetic_action_from_rows, one_matrix_action, matrix_action_smul]
    refine mem_iff_height_zero.2 ⟨⟨ha.1, U.1.smul_mem _ ha.2⟩, ?_⟩
    exact (smul_inv_smul₀ (neg_ne_zero.2 hq.ne') (arithmeticAction_1 A.M.W t a)).symm
  have e₁ : fromCols t (0 : Matrix Unit Unit ℚ) = t * fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ) := by
    rw [mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
  have e₂ : t = fromCols t (0 : Matrix Unit Unit ℚ) * fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t) := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.zero_mul, add_zero]
  have image : K.map (fromCols t (0 : Matrix Unit Unit ℚ)) = (S₀ ⊓ U.exi_108 t).map t := by
    refine le_antisymm ?_ ?_
    · rw [e₁, ← int_102.Sub.ring_map_comp_compatible]; exact map_monomial_1 t fst
    · exact (congrArg (int_102.Sub.map · _) e₂).trans_le ((int_102.Sub.ring_map_comp_compatible _ _ _).symm.trans_le (map_monomial_1 _ graph))
  have up := compare_compatible_matrix_images d (generated_inf_matrix_image h₀ hU) hK one_pos
    (show rational_matrix_height_bound (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ)) 1 by
      rintro k (i | i)
      exacts [rational_height_identity k i, zero_matrix_height_le_one k i])
    fst (by rw [← e₁, sub_self, matrix_preimage_zero]; exact le_top) image
  have down := compare_compatible_matrix_images d hK (generated_inf_matrix_image h₀ hU) one_pos
    (show rational_matrix_height_bound (fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t)) 1 by
      rintro (k | k) i
      · exact rational_height_identity k i
      · refine rational_matrix_height_bound_mono (matrix_height_bound_smul hn _) (le_of_eq ?_) k i
        rw [Rat.cast_inv, abs_inv, Rat.cast_neg, abs_neg, abs_of_pos hq', inv_mul_cancel₀ hq'.ne'])
    graph (by rw [← e₂, sub_self, matrix_preimage_zero]; exact le_top) image.symm
  have agree : K ≤ int_102.Sub.exi_108 (fromCols t 0 - (-q) • fromCols (0 : Matrix Unit ι ℚ) 1) ⊥ := fun x hx => by
    rw [mem_matrix_preimage_iff, mem_bot_of_empty_variables, matrix_action_sub, matrix_action_smul, arithmetic_action_from_cols, arithmetic_action_from_cols, zero_matrix_action, zero_matrix_action, one_matrix_action, add_zero,
      zero_add, (mem_iff_height_zero.1 hx).2, sub_self]
  have snd : K.map (fromCols (0 : Matrix Unit ι ℚ) 1) = U := by
    rw [← map_unit_smul (neg_ne_zero.2 hq.ne').isUnit, ← map_inf_preimage_of_surjective ht U, ← image]
    refine ext_apply_of_mem fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 (agree hx))
    rw [matrix_action_sub, sub_eq_zero] at this
    rw [this]
  have scale := d.matrix_weight_congr hK agree
  have plus := d.matrix_weight_from_cols h₀ hU t (q • 1) (ht ▸ le_top)
  rw [d.rational_weight_bound hK _ (neg_ne_zero.2 hq.ne'), snd, Rat.cast_neg, abs_neg, abs_of_pos hq'] at scale
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, Fintype.card_unit] at up down
  rw [← add_assoc, ← two_mul] at up
  rw [add_right_comm (Fintype.card ι), ← two_mul] at down
  rw [SubspaceDegree.finite_support_mul_log_norm, abs_le, plus]
  constructor <;> linarith

theorem generated_sublattice_congruence_bound (h₀ : A.GeneratedSublattice S₀) (hS' : A.GeneratedSublattice S') {t' : Matrix Unit ι' ℚ} {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : rational_matrix_height_bound g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ int_102.Sub.exi_108 (t' - q • (t * g)) ⊥) :
    d.rational_matrix_weight_1 S' t' ≤ d.finite_support_mul_log_norm S₀ t (S'.map t') + Fin_101.eta_100 (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card ι') := by
  have image : (S'.map g).map t = S'.map t' := by
    rw [int_102.Sub.ring_map_comp_compatible, ← map_unit_smul hq.isUnit]
    refine ext_apply_of_mem fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 (h₂ hx))
    rw [matrix_action_sub, sub_eq_zero] at this
    rw [this]
  have le : S'.map g ≤ S₀ ⊓ (S'.map t').exi_108 t := le_inf h₁ (map_le_iff_le_comap_1.1 image.le)
  have image' : (S₀ ⊓ (S'.map t').exi_108 t).map t = S'.map t' :=
    le_antisymm (map_le_iff_le_comap_1.2 inf_le_right) (image.ge.trans (map_monomial_1 t le))
  have hX := generated_inf_matrix_image (t := t) h₀ (generated_sublattice_map_2 t' hS')
  have := compare_compatible_matrix_images d hX hS' (t := q • t) (t' := t') one_pos hg le (by rwa [Matrix.smul_mul])
    (by rw [map_unit_smul hq.isUnit, image'])
  rwa [d.rational_weight_bound hX t hq, image', Real.log_one, mul_zero, add_zero] at this

theorem average_bounds_sup [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.local_matrix_error ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (is_big_o_finset_sum X X') =
      (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (X ⊔ X')) (A.disjoint_average_norm_dist_bounds ℓ X ⊔ A.disjoint_average_norm_dist_bounds ℓ X') := by
  have cast : cast_int_matrix ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = fromCols 1 1 := by
    ext k (i | i) <;> simp [one_apply]
  rw [local_matrix_error, cast, A.prime_comparison_eq, map_sum_index_from_cols, map_sum_index_from_cols, int_102.Sub.map_one_1, int_102.Sub.map_one_1, int_102.Sub.map_one_1,
    int_102.Sub.map_one_1]

theorem local_matrix_error_comparison [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (h : prime_degree_bounds_map_cast_int_matrix s (X ⊓ X') = prime_degree_bounds_map_cast_int_matrix s X ⊓ prime_degree_bounds_map_cast_int_matrix s X') :
    A.local_matrix_error ℓ s X + A.local_matrix_error ℓ s X' + A.local_matrix_error ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (is_big_o_finset_sum (prime_degree_bounds_map_cast_int_matrix s X) (prime_degree_bounds_map_cast_int_matrix s X')) ≤
      A.local_matrix_error ℓ s (X ⊔ X') + A.local_matrix_error ℓ s (X ⊓ X') + A.local_matrix_error ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (is_big_o_finset_sum X X') := by
  set T := (A.pl ℓ).T.toRelativeSubmoduleMeasure
  have sym_101 := T.rel_sup_add_rel_inf (A.local_subspace_map ℓ s X) (A.local_subspace_map ℓ s X')
  have meet : T.rel (A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix s X) ⊓ A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix s X')) ((A.disjoint_average_norm_dist_bounds ℓ X).map s ⊓ (A.disjoint_average_norm_dist_bounds ℓ X').map s) ≤
      A.local_matrix_error ℓ s (X ⊓ X') := by
    rw [← prime_map_inf, ← h, local_matrix_error, prime_map_inf ℓ X X']
    exact T.rel_antitone_right_1 _ (map_inf_le_1 _ _ _)
  have join : T.rel (A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix s X ⊔ prime_degree_bounds_map_cast_int_matrix s X')) (A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix s X) ⊔ A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix s X')) +
      T.rel (A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix s X) ⊔ A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix s X')) ((A.disjoint_average_norm_dist_bounds ℓ X).map s ⊔ (A.disjoint_average_norm_dist_bounds ℓ X').map s) ≤
      A.local_matrix_error ℓ s (X ⊔ X') + T.rel (A.disjoint_average_norm_dist_bounds ℓ (X ⊔ X')) (A.disjoint_average_norm_dist_bounds ℓ X ⊔ A.disjoint_average_norm_dist_bounds ℓ X') := by
    rw [← T.rel_add (sup_le_sup (A.local_subspace_map ℓ s X) (A.local_subspace_map ℓ s X'))
      (sup_le ((A.disjoint_average_norm_dist_bounds ℓ).mono le_sup_left) ((A.disjoint_average_norm_dist_bounds ℓ).mono le_sup_right)), ← int_102.Sub.subspace_correspondence_map_sup, ← int_102.Sub.subspace_correspondence_map_sup]
    exact (T.rel_triangle_1 _ ((A.disjoint_average_norm_dist_bounds ℓ (X ⊔ X')).map s) _).trans (add_le_add_right (T.rel_map_le _ _ _) _)
  rw [average_bounds_sup, average_bounds_sup, show A.local_matrix_error ℓ s X + A.local_matrix_error ℓ s X' = _ from sym_101, add_right_comm,
    add_right_comm (A.local_matrix_error _ _ _)]
  exact add_le_add ((add_comm _ _).trans_le join) meet

include d in
theorem local_lifting_sum_formula [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι} (hX : A.GeneratedSublattice X)
    (hX' : A.GeneratedSublattice X') (h : prime_degree_bounds_map_cast_int_matrix s (X ⊓ X') = prime_degree_bounds_map_cast_int_matrix s X ⊓ prime_degree_bounds_map_cast_int_matrix s X') :
    A.local_component_lifting s X + A.local_component_lifting s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_local_discrepancy ℓ (prime_degree_bounds_map_cast_int_matrix s X) (prime_degree_bounds_map_cast_int_matrix s X') ≤
      A.local_component_lifting s (X ⊔ X') + A.local_component_lifting s (X ⊓ X') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_local_discrepancy ℓ X X' := by
  have sum : A.matrix_subspace_measure s X + A.matrix_subspace_measure s X' + A.matrix_subspace_measure (fromCols (1 : Matrix κ κ ℤ) 1) (is_big_o_finset_sum (prime_degree_bounds_map_cast_int_matrix s X) (prime_degree_bounds_map_cast_int_matrix s X')) ≤
      A.matrix_subspace_measure s (X ⊔ X') + A.matrix_subspace_measure s (X ⊓ X') + A.matrix_subspace_measure (fromCols (1 : Matrix ι ι ℤ) 1) (is_big_o_finset_sum X X') := by
    simp only [matrix_subspace_measure, ← ENNReal.tsum_add, ← mul_add]
    exact ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right (local_matrix_error_comparison ℓ s h) _
  have f₁ := d.summable s X hX
  have f₂ := d.summable s X' hX'
  have f₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) 1) _
    (generated_sublattice_combine (generated_sublattice_map_2 (cast_int_matrix ℚ s) hX) (generated_sublattice_map_2 (cast_int_matrix ℚ s) hX'))
  have f₄ := d.summable s _ (generated_sublattice_sup hX hX')
  have f₅ := d.summable s _ (generated_sublattice_inf hX hX')
  have f₆ := d.summable (fromCols (1 : Matrix ι ι ℤ) 1) _ (generated_sublattice_combine hX hX')
  have := ENNReal.toReal_mono (by finiteness) sum
  rw [ENNReal.toReal_add (by finiteness) f₃, ENNReal.toReal_add f₁ f₂, ENNReal.toReal_add (by finiteness) f₆,
    ENNReal.toReal_add f₄ f₅, ← local_component_eq_to_real f₁, ← local_component_eq_to_real f₂, ← local_component_eq_to_real f₃, ← local_component_eq_to_real f₄, ← local_component_eq_to_real f₅, ← local_component_eq_to_real f₆] at this
  simpa only [discrepancy_eq_block_weight, local_component_lifting] using this

theorem clear_denominators_map_eq (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : prime_degree_bounds_map_cast_int_matrix (clear_matrix_denominators t) X = X.map t := by
  rw [prime_degree_bounds_map_cast_int_matrix, cast_clear_denominators, map_unit_smul (IsUnit.mk0 _ (by exact_mod_cast (matrix_denominator_pos t).ne'))]

theorem mapped_degree_rank_estimate (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.finite_support_mul_log_norm S₀ t U + d.deg U = d.deg (S₀ ⊓ U.exi_108 t) - d.deg (S₀ ⊓ int_102.Sub.exi_108 t ⊥) +
      A.local_component_lifting (clear_matrix_denominators t) (S₀ ⊓ U.exi_108 t) - Fin_101.eta_100 U * Real.log (rational_matrix_denominator t) := by
  have exists_det_difference_representation : local_bound_matrix_image (clear_matrix_denominators t) (S₀ ⊓ U.exi_108 t) = S₀ ⊓ int_102.Sub.exi_108 t ⊥ := by
    rw [local_bound_matrix_image, cast_clear_denominators, matrix_map_unit_smul (IsUnit.mk0 _ (by exact_mod_cast (matrix_denominator_pos t).ne')), inf_assoc,
      ← int_102.Sub.comap_inf_1, inf_bot_eq]
  rw [SubspaceDegree.finite_support_mul_log_norm, SubspaceDegree.rational_matrix_weight_1, SubspaceDegree.compact_chart_density_gluing, exists_det_difference_representation, clear_denominators_map_eq, map_inf_preimage_of_surjective ht]
  ring

theorem sublattice_prime_discrepancy_bound (h₀ : A.GeneratedSublattice S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.GeneratedSublattice U) (hU' : A.GeneratedSublattice U') :
    (d.finite_support_mul_log_norm S₀ t U + d.deg U) + (d.finite_support_mul_log_norm S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_local_discrepancy ℓ U U' -
      4 * Fintype.card ι ≤ (d.finite_support_mul_log_norm S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.finite_support_mul_log_norm S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have meet : S₀ ⊓ (U ⊓ U').exi_108 t = (S₀ ⊓ U.exi_108 t) ⊓ (S₀ ⊓ U'.exi_108 t) := by
    rw [int_102.Sub.comap_inf_1, inf_inf_distrib_left]
  have join : S₀ ⊓ (U ⊔ U').exi_108 t = (S₀ ⊓ U.exi_108 t) ⊔ (S₀ ⊓ U'.exi_108 t) := by
    have hle : (S₀ ⊓ U.exi_108 t) ⊔ (S₀ ⊓ U'.exi_108 t) ≤ S₀ := sup_le inf_le_left inf_le_left
    have hK : int_102.Sub.exi_108 t ⊥ ⊓ S₀ ≤ (S₀ ⊓ U.exi_108 t) ⊔ (S₀ ⊓ U'.exi_108 t) :=
      le_sup_of_le_left (le_inf inf_le_right (inf_le_of_left_le (monotone_setoid_comap t bot_le)))
    conv_lhs => rw [← map_inf_preimage_of_surjective ht U, ← map_inf_preimage_of_surjective ht U', ← int_102.Sub.subspace_correspondence_map_sup, int_102.Sub.inf_comap_map_eq_sup, inf_comm,
      sup_inf_assoc_of_le _ hle, sup_eq_left.2 hK]
  have sym_101 := local_lifting_sum_formula d (clear_matrix_denominators t) (generated_inf_matrix_image (t := t) h₀ hU) (generated_inf_matrix_image (t := t) h₀ hU')
    (by rw [← meet, clear_denominators_map_eq, clear_denominators_map_eq, clear_denominators_map_eq, map_inf_preimage_of_surjective ht, map_inf_preimage_of_surjective ht, map_inf_preimage_of_surjective ht])
  have sup := d.generated_sup_and_bound (generated_inf_matrix_image (t := t) h₀ hU) (generated_inf_matrix_image (t := t) h₀ hU')
  have eta_100 := congrArg (· * Real.log (rational_matrix_denominator t)) (Fin_101.weight_sup_add_weight_inf U U')
  rw [clear_denominators_map_eq, clear_denominators_map_eq, map_inf_preimage_of_surjective ht, map_inf_preimage_of_surjective ht] at sym_101
  simp only [mapped_degree_rank_estimate d ht, meet, join]
  linarith

end PrimeMatrixFamilies
end Ari_102
