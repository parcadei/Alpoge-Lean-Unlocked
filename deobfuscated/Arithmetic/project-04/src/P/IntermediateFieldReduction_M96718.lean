import P.Algebraic_M91589

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma mem_localization_of_mem_1 {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K} (hx : x ∈ A) :
    x ∈ localization_at_prime_1 A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hx⟩

private lemma localization_at_prime_mul_mem {A : Subalgebra k K} {q : PrimeSpectrum A} {x x' : K}
    (hx : x ∈ localization_at_prime_1 A q) (hx' : x' ∈ localization_at_prime_1 A q) : x * x' ∈ localization_at_prime_1 A q := by
  obtain ⟨s, hs, h⟩ := hx
  obtain ⟨s', hs', h'⟩ := hx'
  refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
  have e : ((s * s' : A) : K) * (x * x') = ((s : K) * x) * ((s' : K) * x') := by push_cast; ring
  rw [e]
  exact A.mul_mem h h'

private lemma pow_mem_localization {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K}
    (hx : x ∈ localization_at_prime_1 A q) (m : ℕ) : x ^ m ∈ localization_at_prime_1 A q := by
  induction m with
  | zero => simpa using mem_localization_of_mem_1 (q := q) A.one_mem
  | succ m ih => rw [pow_succ]; exact localization_at_prime_mul_mem ih hx

private lemma difference_product_scale {R : Type} [CommRing R] {m : ℕ} (c : R) (y : Fin m → R) :
    field_tower_derivation_property_of_uniformity (fun i => c * y i) = c ^ (∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, 1) * field_tower_derivation_property_of_uniformity y := by
  simp only [field_tower_derivation_property_of_uniformity, ← mul_sub, Finset.prod_mul_distrib, Finset.prod_const, ← Finset.card_eq_sum_ones,
    Finset.prod_pow_eq_pow_sum]

private def rectangular_index_equiv (m d : ℕ) : Fin ((m + 1) * (d + 1) - 1 + 1) ≃ Fin (m + 1) × Fin (d + 1) :=
  (finCongr (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity)))).trans finProdFinEquiv.symm

private lemma index_pair_zero (m d : ℕ) : rectangular_index_equiv m d 0 = (0, 0) :=
  (Equiv.eq_symm_apply _).mp (Fin.ext (by simp [rectangular_index_equiv, finProdFinEquiv]))

private def projective_image_of_normalized_points (W : ProjectiveImageCriterion k K) {d : ℕ} (y : Fin (d + 2) → K) (hy : Function.Injective y)
    (h0 : y 0 = 0) (h1 : y 1 = 1) : ProjectiveImageCriterion k K where
  M := (W.M + 1) * (d + 1) - 1
  x j := W.x (rectangular_index_equiv W.M d j).1 * y (rectangular_index_equiv W.M d j).2.succ
  x_zero := by simp [index_pair_zero, W.x_zero, h1]
  x_ne j := mul_ne_zero (W.x_ne _) fun h => Fin.succ_ne_zero _ (hy (h.trans h0.symm))
  integral_comparison_eq := by
    rw [eq_top_iff, ← W.integral_comparison_eq, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    apply IntermediateField.subset_adjoin
    exact ⟨(rectangular_index_equiv W.M d).symm (a, 0), by simp [h1]⟩

private def zero_padded_block_variable (m d : ℕ) (a : Fin (m + 1)) (i : Fin (d + 2)) :
    MvPolynomial (Fin ((m + 1) * (d + 1) - 1 + 1)) k :=
  Fin.cases 0 (fun i' => X ((rectangular_index_equiv m d).symm (a, i'))) i

private lemma indexed_coordinate_polynomial_apply (m d : ℕ) (a : Fin (m + 1)) (i : Fin (d + 2)) :
    (zero_padded_block_variable (k := k) m d a i).IsHomogeneous 1 := by
  cases i using Fin.cases with
  | zero => exact isHomogeneous_zero _ _ _
  | succ i => exact isHomogeneous_X _ _

theorem intermediate_field_reduction_4 : base_condition_3 := by
  intro exh_100 k K _ _ _ _ n d y ⟨W⟩ trace_bound_of_entry_bounds hy h0 h1
  let Y₀ := projective_image_of_normalized_points W y hy h0 h1
  let D : ℕ := ∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, 1
  let g : Fin (W.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k := fun a => field_tower_derivation_property_of_uniformity (zero_padded_block_variable W.M d a)
  have hx : ∀ a i, Y₀.x ((rectangular_index_equiv W.M d).symm (a, i)) = W.x a * y i.succ := fun a i => by
    simp [Y₀, projective_image_of_normalized_points]
  have wed_100 : ∀ a i, aeval Y₀.x (zero_padded_block_variable W.M d a i) = W.x a * y i := fun a i => by
    cases i using Fin.cases with
    | zero => simp only [zero_padded_block_variable, Fin.cases_zero, h0, mul_zero]; exact map_zero _
    | succ i => simp only [zero_padded_block_variable, Fin.cases_succ]; exact (aeval_X (R := k) Y₀.x _).trans (hx a i)
  have com_102 : ∀ a, aeval Y₀.x (g a) = W.x a ^ D * field_tower_derivation_property_of_uniformity y := fun a => by
    rw [← difference_product_scale]
    simp only [g, field_tower_derivation_property_of_uniformity, map_prod]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [← wed_100 a i, ← wed_100 a j]
    exact map_sub _ _ _
  have weight_difference_bound : field_tower_derivation_property_of_uniformity y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr
    fun j hj => sub_ne_zero.mpr (hy.ne (Finset.ne_of_mem_erase hj).symm)
  have hhom : ∀ a, (g a).IsHomogeneous D := fun a =>
    IsHomogeneous.prod _ _ _ fun i _ => IsHomogeneous.prod _ _ _ fun j _ =>
      (indexed_coordinate_polynomial_apply _ _ _ _).sub (indexed_coordinate_polynomial_apply _ _ _ _)
  obtain ⟨Y, hY⟩ := exh_100 k K Y₀ n (W.M + 1) D g trace_bound_of_entry_bounds hhom
    ⟨0, by rw [com_102]; exact mul_ne_zero (pow_ne_zero _ (W.x_ne _)) weight_difference_bound⟩
  refine ⟨Y, fun b => ⟨(hY b).1.formallySmooth, fun q hq => ?_⟩⟩
  obtain ⟨b₀, hle, hb⟩ := (hY b).2
  obtain ⟨z, e, c, hz, hlo_136, -, height_linear_forms_le, h_loc_3218⟩ := hb q hq
  set p := rectangular_index_equiv W.M d b₀
  have hxb : Y₀.x b₀ = W.x p.1 * y p.2.succ := by
    rw [← hx]; exact congrArg Y₀.x ((rectangular_index_equiv W.M d).symm_apply_apply b₀).symm
  have uniform_points_of_field_descent : y p.2.succ ≠ 0 := fun h => Fin.succ_ne_zero _ (hy (h.trans h0.symm))
  have hsub : ∀ j, Y₀.x j / Y₀.x b₀ ∈ localization_at_prime_1 (Y.exists_chart_for_parameter_fiber b) q := fun j =>
    mem_localization_of_mem_1 (hle (Algebra.subset_adjoin ⟨j, rfl⟩))
  have h_loc_12721 : ∀ j, y j / y p.2.succ ∈ localization_at_prime_1 (Y.exists_chart_for_parameter_fiber b) q := fun j => by
    cases j using Fin.cases with
    | zero => rw [h0, zero_div]; exact mem_localization_of_mem_1 (Subalgebra.zero_mem _)
    | succ j =>
      have := hsub ((rectangular_index_equiv W.M d).symm (p.1, j))
      rwa [hx, hxb, mul_div_mul_left _ _ (W.x_ne _)] at this
  have hw : ∀ a, W.x a / W.x p.1 ∈ localization_at_prime_1 (Y.exists_chart_for_parameter_fiber b) q := fun a => by
    have := hsub ((rectangular_index_equiv W.M d).symm (a, p.2))
    rwa [hx, hxb, mul_div_mul_right _ _ uniform_points_of_field_descent] at this
  have eval_weighted_homogeneous_smul_1 : field_tower_derivation_property_of_uniformity (fun j => y j / y p.2.succ) = (y p.2.succ)⁻¹ ^ D * field_tower_derivation_property_of_uniformity y := by
    rw [← difference_product_scale]; simp [div_eq_inv_mul]
  have h_loc_10854 : field_tower_derivation_property_of_uniformity (fun j => y j / y p.2.succ) ≠ 0 := by
    rw [eval_weighted_homogeneous_smul_1]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero uniform_points_of_field_descent)) weight_difference_bound
  have hG : ∀ a, aeval Y₀.x (g a) / Y₀.x b₀ ^ D = (W.x a / W.x p.1) ^ D * field_tower_derivation_property_of_uniformity (fun j => y j / y p.2.succ) :=
    fun a => by
      rw [com_102, hxb, eval_weighted_homogeneous_smul_1, div_pow, inv_pow, mul_pow]
      field_simp [W.x_ne a, W.x_ne p.1, uniform_points_of_field_descent]
  refine ⟨z, e, fun i => ⟨(hz i).1, (hz i).2.1⟩, hlo_136, fun i => (hz i).2.2, p.2.succ, uniform_points_of_field_descent, h_loc_12721, ?_, ?_⟩
  · have := h_loc_3218 p.1
    rwa [hG, div_self (W.x_ne _), one_pow, one_mul] at this
  · have := localization_at_prime_mul_mem height_linear_forms_le (pow_mem_localization (hw c) D)
    rw [hG] at this
    convert this using 1
    field_simp [W.x_ne c, W.x_ne p.1, h_loc_10854]

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
