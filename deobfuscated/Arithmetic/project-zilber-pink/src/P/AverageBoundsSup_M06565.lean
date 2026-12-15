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

theorem generated_inf_matrix_image (h₀ : A.GeneratedSublattice S₀) (hU : A.GeneratedSublattice U) : A.GeneratedSublattice (S₀ ⊓ U.exi_108 t) :=
  generated_sublattice_inf h₀ (generated_sublattice_comap t hU)
theorem map_inf_preimage_of_surjective (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    (S₀ ⊓ U.exi_108 t).map t = U := by
  rw [map_inf_comap, ht, top_inf_eq]
theorem abs_log_norm_sub_le (h₀ : A.GeneratedSublattice S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.GeneratedSublattice U)
    {q : ℚ} (hq : 0 < q)
    (hn : rational_matrix_height_bound t q) : |d.finite_support_mul_log_norm S₀ t U - (d.rational_matrix_weight_1 S₀ t - d.rational_matrix_weight_1 (is_big_o_finset_sum S₀ U) (fromCols t (q • 1)) +
      Fin_101.eta_100 U * Real.log q)| ≤ 3 * scaled_observable_preserves_invariant_tensors (2 * Fintype.card ι + 1) := by
  classical
  unfold SubspaceDegree.finite_support_mul_log_norm
  have hq₀ := hq.ne'
  have hq' : (0 : ℝ) < q := Rat.cast_pos.2 hq
  have hc : (-q⁻¹ : ℚ) ≠ 0 := by simp [hq₀]
  set K := is_big_o_finset_sum S₀ U ⊓ int_102.Sub.exi_108 (fromCols t (q • (1 : Matrix Unit Unit ℚ))) ⊥
  have h_mem_587 := generated_inf_matrix_image (t := t) h₀ hU
  have hV₁ : ((S₀ ⊓ U.exi_108 t).map ((-q⁻¹) • t) : A.M.Sub Unit) = U := by
    rw [map_unit_smul hc.isUnit, map_inf_preimage_of_surjective ht]
  have ker : ∀ x ∈ K.1, arithmeticAction_1 A.M.W t (fun i => x (.inl i)) = -(q • fun k => x (.inr k)) :=
    fun x hx => eq_neg_of_add_eq_zero_left (by simpa [arithmetic_action_from_cols, matrix_action_smul] using hx.2)
  have hK₁ : (K.map (fromCols (0 : Matrix Unit ι ℚ) 1) : A.M.Sub Unit) = U := by
    refine le_antisymm ?_ fun u hu => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [arithmetic_action_from_cols, zero_matrix_action, one_matrix_action, zero_add]; exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -(q • u) ∈ (S₀.map t).1 := ht ▸ subfield_condition_top _
      exact ⟨Sum.elim x u, ⟨⟨hx, hu⟩, mem_bot_of_empty_variables.2 (by simp [arithmetic_action_from_cols, matrix_action_smul, e])⟩,
        by simp [arithmetic_action_from_cols]⟩
  have m₁ := subspace_map_comparison d h_mem_587 (generated_sublattice_inf_kernel (generated_sublattice_combine h₀ hU) _) (t := (-q⁻¹) • t)
    (t' := fromCols (0 : Matrix Unit ι ℚ) 1) (g := fromCols 1 0)
    (fun k j => by rcases j with i | _; exacts [by simpa using rational_height_identity k i, by simp])
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [arithmetic_action_from_cols, one_matrix_action, zero_matrix_action, add_zero]
      exact ⟨hx.1.1, mem_matrix_preimage_iff.2 (by rw [ker x hx]; exact U.1.neg_mem (U.1.smul_mem q hx.1.2))⟩)
    (fun x hx => mem_bot_of_empty_variables.2 (by
      simp only [matrix_action_sub, matrix_mul_action_eq_comp_apply, arithmetic_action_from_cols, one_matrix_action, zero_matrix_action, add_zero, zero_add, matrix_action_smul]
      rw [ker x hx]; simp [smul_smul, hq₀]))
    (hK₁.trans hV₁.symm)
  have m₂ := subspace_map_comparison d (generated_sublattice_inf_kernel (generated_sublattice_combine h₀ hU) _) h_mem_587 (t := fromCols (0 : Matrix Unit ι ℚ) 1)
    (t' := (-q⁻¹) • t) (g := fromRows 1 ((-q⁻¹) • t))
    (fun j i => by
      rcases j with k | u
      · simpa using rational_height_identity k i
      · simpa [abs_mul, abs_of_pos hq', inv_mul_le_iff₀ hq'] using hn u i)
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [arithmetic_action_from_rows, one_matrix_action, matrix_action_smul]
      refine ⟨⟨hx.1, U.1.smul_mem _ hx.2⟩, mem_matrix_preimage_iff.2 (mem_bot_of_empty_variables.2 ?_)⟩
      rw [arithmetic_action_from_cols, matrix_action_smul, one_matrix_action]
      change arithmeticAction_1 A.M.W t x + q • ((-q⁻¹) • arithmeticAction_1 A.M.W t x) = 0
      rw [smul_smul, mul_neg, mul_inv_cancel₀ hq₀, neg_one_smul, add_neg_cancel])
    (fun x _ => mem_bot_of_empty_variables.2 (by simp [Matrix.fromCols_mul_fromRows]))
    (hV₁.trans hK₁.symm)
  have cont_diff_at_smul_fderiv_apply := d.rational_weight_bound h_mem_587 t hc
  rw [map_inf_preimage_of_surjective ht, Rat.cast_neg, Rat.cast_inv, abs_neg, abs_inv, abs_of_pos hq', Real.log_inv] at cont_diff_at_smul_fderiv_apply
  have := d.matrix_weight_from_cols h₀ hU t (q • (1 : Matrix Unit Unit ℚ)) (ht ▸ le_top)
  have := reciprocal_integral_bound_nonneg (2 * Fintype.card ι + 1)
  rw [Fintype.card_sum, Fintype.card_unit] at m₁ m₂
  ring_nf at m₁ m₂ ⊢
  rw [abs_le]
  constructor <;> linarith
theorem generated_sublattice_congruence_bound (h₀ : A.GeneratedSublattice S₀) (hS' : A.GeneratedSublattice S') {t' : Matrix Unit ι' ℚ}
    {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : rational_matrix_height_bound g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀)
    (h₂ : S' ≤ int_102.Sub.exi_108 (t' - q • (t * g)) ⊥) :
    d.rational_matrix_weight_1 S' t' ≤ d.finite_support_mul_log_norm S₀ t (S'.map t') + Fin_101.eta_100 (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card ι') := by
  unfold SubspaceDegree.finite_support_mul_log_norm
  set V : A.M.Sub Unit := S'.map t'
  have h_mem_587 : A.GeneratedSublattice (S₀ ⊓ V.exi_108 t) := generated_inf_matrix_image h₀ (generated_sublattice_map_2 t' hS')
  have e : ∀ b ∈ S'.1, arithmeticAction_1 A.M.W t' b = q • arithmeticAction_1 A.M.W t (arithmeticAction_1 A.M.W g b) := fun b hb => by
    have := mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 (h₂ hb))
    rwa [matrix_action_sub, matrix_action_smul, matrix_mul_action_eq_comp_apply, sub_eq_zero] at this
  have h₁' : (S'.map g : A.M.Sub ι) ≤ S₀ ⊓ V.exi_108 t := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨h₁ ⟨b, hb, rfl⟩, mem_matrix_preimage_iff.2 (by
      simpa [e b hb, smul_smul, hq] using V.1.smul_mem q⁻¹ ⟨b, hb, rfl⟩)⟩
  have h₂' : S' ≤ int_102.Sub.exi_108 (t' - (q • t) * g) ⊥ := by rwa [Matrix.smul_mul]
  have h₃ : V = (S₀ ⊓ V.exi_108 t).map (q • t) := by
    rw [map_unit_smul hq.isUnit, map_inf_comap]
    refine (inf_eq_right.2 ?_).symm
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨q • arithmeticAction_1 A.M.W g b, S₀.1.smul_mem q (h₁ ⟨b, hb, rfl⟩), by rw [map_smul, e b hb]⟩
  have m := subspace_map_comparison d h_mem_587 hS' hg h₁' h₂' h₃
  rw [d.rational_weight_bound h_mem_587 t hq, ← map_unit_smul hq.isUnit, ← h₃] at m
  linarith [reciprocal_integral_bound_nonneg (Fintype.card ι + Fintype.card ι')]

theorem average_bounds_sup [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.local_matrix_error ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (is_big_o_finset_sum X X') =
      (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (X ⊔ X')) (A.disjoint_average_norm_dist_bounds ℓ X ⊔ A.disjoint_average_norm_dist_bounds ℓ X') := by
  have hc : cast_int_matrix ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) =
      fromCols (1 : Matrix ι ι ℚ) (1 : Matrix ι ι ℚ) := by
    ext i (j | j) <;> simp [cast_int_matrix, Matrix.one_apply]
  unfold local_matrix_error
  rw [hc, map_sum_index_from_cols, int_102.Sub.map_one_1, int_102.Sub.map_one_1, A.prime_comparison_eq, map_sum_index_from_cols, int_102.Sub.map_one_1,
    int_102.Sub.map_one_1]
private theorem add_add_le_of_decompositions {x₁ x₂ u w v X₁ X₂ Y₂ Y₃ : ℝ≥0∞} (h₁ : x₁ + x₂ = u + w)
    (h₂ : v + u = X₁ + X₂) (h₃ : X₂ ≤ Y₃) (h₄ : w ≤ Y₂) : x₁ + x₂ + v ≤ X₁ + Y₂ + Y₃ := by
  rw [h₁, add_right_comm, add_comm u, h₂, add_right_comm]
  exact add_le_add (add_le_add le_rfl h₄) h₃
theorem local_matrix_error_comparison [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ)
    {X X' : A.M.Sub ι}
    (h : prime_degree_bounds_map_cast_int_matrix s (X ⊓ X') = prime_degree_bounds_map_cast_int_matrix s X ⊓ prime_degree_bounds_map_cast_int_matrix s X') :
    A.local_matrix_error ℓ s X + A.local_matrix_error ℓ s X' +
        A.local_matrix_error ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (is_big_o_finset_sum (prime_degree_bounds_map_cast_int_matrix s X) (prime_degree_bounds_map_cast_int_matrix s X')) ≤
      A.local_matrix_error ℓ s (X ⊔ X') + A.local_matrix_error ℓ s (X ⊓ X') +
        A.local_matrix_error ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (is_big_o_finset_sum X X') := by
  rw [average_bounds_sup, average_bounds_sup]
  unfold local_matrix_error
  have hA := A.local_subspace_map ℓ s X
  have hB := A.local_subspace_map ℓ s X'
  have htop : int_102.Sub.map (cast_int_matrix ℚ s) (X ⊔ X') = prime_degree_bounds_map_cast_int_matrix s X ⊔ prime_degree_bounds_map_cast_int_matrix s X' := int_102.Sub.subspace_correspondence_map_sup _ _ _
  have e₂ := (A.pl ℓ).T.rel_add (map_monomial_1 s ((A.disjoint_average_norm_dist_bounds ℓ).monotone.le_map_sup X X'))
    (A.local_subspace_map ℓ s (X ⊔ X'))
  have e₃ := (A.pl ℓ).T.rel_map_le s (A.disjoint_average_norm_dist_bounds ℓ (X ⊔ X')) (A.disjoint_average_norm_dist_bounds ℓ X ⊔ A.disjoint_average_norm_dist_bounds ℓ X')
  rw [htop] at e₂
  rw [int_102.Sub.subspace_correspondence_map_sup s (A.disjoint_average_norm_dist_bounds ℓ X)] at e₂ e₃
  rw [htop]
  refine add_add_le_of_decompositions ((A.pl ℓ).T.rel_sup_add_rel_inf hA hB)
    (((A.pl ℓ).T.rel_add (sup_le_sup hA hB) ((A.disjoint_average_norm_dist_bounds ℓ).monotone.le_map_sup _ _)).symm.trans e₂)
    e₃ ?_
  rw [show int_102.Sub.map (cast_int_matrix ℚ s) (X ⊓ X') = _ from h, prime_map_inf]
  exact (A.pl ℓ).T.rel_antitone_right_1 _ (le_inf (map_monomial_1 s ((A.disjoint_average_norm_dist_bounds ℓ).monotone inf_le_left))
    (map_monomial_1 s ((A.disjoint_average_norm_dist_bounds ℓ).monotone inf_le_right)))
include d in
theorem local_lifting_sum_formula [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (hX : A.GeneratedSublattice X)
    (hX' : A.GeneratedSublattice X') (h : prime_degree_bounds_map_cast_int_matrix s (X ⊓ X') = prime_degree_bounds_map_cast_int_matrix s X ⊓ prime_degree_bounds_map_cast_int_matrix s X') :
    A.local_component_lifting s X + A.local_component_lifting s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_local_discrepancy ℓ (prime_degree_bounds_map_cast_int_matrix s X) (prime_degree_bounds_map_cast_int_matrix s X') ≤
      A.local_component_lifting s (X ⊔ X') + A.local_component_lifting s (X ⊓ X') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_local_discrepancy ℓ X X' := by
  have n₁ := d.summable s X hX
  have n₂ := d.summable s X' hX'
  have n₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ)) _
    (generated_sublattice_combine (generated_sublattice_map_2 (cast_int_matrix ℚ s) hX) (generated_sublattice_map_2 (cast_int_matrix ℚ s) hX'))
  have n₄ := d.summable s _ (generated_sublattice_sup hX hX')
  have h_le_2987 := d.summable s _ (generated_sublattice_inf hX hX')
  have h_le_2583 := d.summable (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) _ (generated_sublattice_combine hX hX')
  simp only [discrepancy_eq_block_weight]
  unfold DenseRationalPlaceSystem.local_component_lifting
  refine hasSum_le (fun ℓ => ?_)
    (((summable_log_prime_matrix_measure n₁).hasSum.add (summable_log_prime_matrix_measure n₂).hasSum).add (summable_log_prime_matrix_measure n₃).hasSum)
    (((summable_log_prime_matrix_measure n₄).hasSum.add (summable_log_prime_matrix_measure h_le_2987).hasSum).add (summable_log_prime_matrix_measure h_le_2583).hasSum)
  have r := ENNReal.toReal_mono (by simp [prime_bound_sum_ne_top, n₄, h_le_2987, h_le_2583]) (local_matrix_error_comparison ℓ s h)
  simp [ENNReal.toReal_add, prime_bound_sum_ne_top, n₁, n₂, n₃, n₄, h_le_2987, h_le_2583] at r
  simp only [matrix_weight_eq_to_real]
  nlinarith [mul_le_mul_of_nonneg_left r (Real.log_natCast_nonneg ℓ)]
theorem clear_denominators_map_eq (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : prime_degree_bounds_map_cast_int_matrix (clear_matrix_denominators t) X = X.map t := by
  have h : (rational_matrix_denominator t : ℚ) ≠ 0 := by exact_mod_cast (matrix_denominator_pos t).ne'
  rw [prime_degree_bounds_map_cast_int_matrix, cast_clear_denominators, map_unit_smul h.isUnit]
theorem mapped_degree_rank_estimate (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.finite_support_mul_log_norm S₀ t U + d.deg U = d.deg (S₀ ⊓ U.exi_108 t) - d.deg (S₀ ⊓ int_102.Sub.exi_108 t ⊥) +
      A.local_component_lifting (clear_matrix_denominators t) (S₀ ⊓ U.exi_108 t) - Fin_101.eta_100 U * Real.log (rational_matrix_denominator t) := by
  have h : (rational_matrix_denominator t : ℚ) ≠ 0 := by exact_mod_cast (matrix_denominator_pos t).ne'
  have exists_det_difference_representation : local_bound_matrix_image (clear_matrix_denominators t) (S₀ ⊓ U.exi_108 t) = S₀ ⊓ int_102.Sub.exi_108 t ⊥ := by
    rw [local_bound_matrix_image, cast_clear_denominators, matrix_map_unit_smul h.isUnit, inf_assoc, ← comap_inf_1,
      inf_eq_right.2 bot_le]
  unfold SubspaceDegree.finite_support_mul_log_norm SubspaceDegree.rational_matrix_weight_1 SubspaceDegree.compact_chart_density_gluing
  rw [exists_det_difference_representation, clear_denominators_map_eq, map_inf_preimage_of_surjective ht]
  ring
theorem sublattice_prime_discrepancy_bound (h₀ : A.GeneratedSublattice S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤)
    (hU : A.GeneratedSublattice U) (hU' : A.GeneratedSublattice U') :
    (d.finite_support_mul_log_norm S₀ t U + d.deg U) + (d.finite_support_mul_log_norm S₀ t U' + d.deg U') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_local_discrepancy ℓ U U' - 4 * Fintype.card ι ≤
      (d.finite_support_mul_log_norm S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.finite_support_mul_log_norm S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have h_loc_23815 := generated_inf_matrix_image (t := t) h₀ hU
  have h_loc_13807 := generated_inf_matrix_image (t := t) h₀ hU'
  have hsup : S₀ ⊓ (U ⊔ U').exi_108 t = (S₀ ⊓ U.exi_108 t) ⊔ (S₀ ⊓ U'.exi_108 t) := by
    refine le_antisymm (fun x hx => ?_)
      (_root_.sup_le (inf_le_inf_left _ (monotone_setoid_comap _ le_sup_left))
        (inf_le_inf_left _ (monotone_setoid_comap _ le_sup_right)))
    obtain ⟨u, hu, u', hu', e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨y, hy, specialize_coefficients⟩ : u ∈ (S₀.map t).1 := ht ▸ subfield_condition_top u
    refine Submodule.mem_sup.2 ⟨y, ⟨hy, ?_⟩, x - y, ⟨S₀.1.sub_mem hx.1 hy, ?_⟩, add_sub_cancel y x⟩
    · refine mem_matrix_preimage_iff.2 ?_
      rw [specialize_coefficients]; exact hu
    · refine mem_matrix_preimage_iff.2 ?_
      rw [map_sub, specialize_coefficients, ← e, add_sub_cancel_left]; exact hu'
  have hinf : S₀ ⊓ (U ⊓ U').exi_108 t = (S₀ ⊓ U.exi_108 t) ⊓ (S₀ ⊓ U'.exi_108 t) := by
    rw [comap_inf_1, inf_inf_distrib_left]
  have iX : ∀ V, prime_degree_bounds_map_cast_int_matrix (clear_matrix_denominators t) (S₀ ⊓ V.exi_108 t) = V := fun V => by rw [clear_denominators_map_eq, map_inf_preimage_of_surjective ht]
  have tm := local_lifting_sum_formula d (clear_matrix_denominators t) h_loc_23815 h_loc_13807 (by rw [← hinf, iX, iX, iX])
  rw [iX, iX] at tm
  have sl := d.generated_sup_and_bound h_loc_23815 h_loc_13807
  have eta_100 := congrArg (· * Real.log (rational_matrix_denominator t)) (Fin_101.weight_sup_add_weight_inf U U')
  simp only [mapped_degree_rank_estimate d ht, hsup, hinf]
  nlinarith
end PrimeMatrixFamilies
end Ari_102
