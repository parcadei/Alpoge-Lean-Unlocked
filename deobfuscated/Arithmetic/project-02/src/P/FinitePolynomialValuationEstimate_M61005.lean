import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem finite_polynomial_valuation_estimate : reduction_root_condition := by
  intro cl hK hD hL k F _ _ _ hc X σ R e e' i hσ s hs
  have := hc.field_identity_eq
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hloc := (hK k F X).1
  have hz := R.rec_101 cl.algebraic_extension_condition_3
  have h_loc_8439 := R.homogeneous_reduction_ne_zero cl.algebraic_extension_condition_3
  set z := R.exists_bounded_homogeneous_reduction
  have h0 := (X.canonical_order_of_uniformizer cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 cl.field_extension_condition_11 R hz).1
  obtain ⟨wed_100, -⟩ := hL k F X.D (X.D z)⁻¹ (z ^ (-e)) (z ^ (-e')) i s hs.2
  have hδ : ((X.D z)⁻¹ • X.D) z = 1 := by simp [h0]
  generalize (X.D z)⁻¹ • X.D = δ at wed_100 hδ
  have up : ∀ n f, R.finrank_le_sum_local_contributions n f → R.finrank_le_sum_local_contributions n (σ f) := fun n f h => h.imp (fun h => by simp [h]) fun h => by rwa [hσ]
  have down : ∀ (j : ℕ) n f, R.finrank_le_sum_local_contributions n f → R.finrank_le_sum_local_contributions (n - j) (δ^[j] f) := fun j n f h => by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have := ((hD k F X R z hz).1 0 _ (restrict_scalars_lifts_zero δ)).1 0 (by norm_num)
        (Or.inr (by simp [hδ, R.neighborhood_condition_prod cl.intermediate_field_polynomial_condition_holds_6])) _ _ ih
      exact R.place_order_antitone (by push_cast; omega) this
  have hε : ∀ j : ℕ, R.finrank_le_sum_local_contributions j ((σ z - z) ^ j) := fun j => by
    induction j with
    | zero => exact Or.inr (by simp [R.neighborhood_condition_prod cl.intermediate_field_polynomial_condition_holds_6])
    | succ j ih =>
      rw [pow_succ]
      exact R.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 ih (R.local_bound_sub cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 (up _ _ (Or.inr hz.ge)) (Or.inr hz.ge))
  let π := Algebra.TensorProduct.productMap (AlgHom.id k F) σ
  let T : F ⊗[k] F →ₗ[k] F := π.toLinearMap -
    ∑ j ∈ Finset.range i, ((j.factorial : k)⁻¹) • LinearMap.mulRight k ((σ z - z) ^ j) ∘ₗ exists_congruent_lift_of_small_coordinates δ j
  have hT : ∀ s, T s = π s - ∑ j ∈ Finset.range i, algebraMap k F (j.factorial : k)⁻¹ * (exists_congruent_lift_of_small_coordinates δ j s * (σ z - z) ^ j) :=
    fun s => by simp [T, LinearMap.sum_apply, Algebra.smul_def]
  have pol_110 : ∀ u f, T (u ⊗ₜ f) = u * T (1 ⊗ₜ f) := fun u f => by
    simp only [hT, tensor_iterate_apply, π, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, mul_sub, Finset.mul_sum,
      one_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ m j : ℕ, δ^[j] (z ^ m) = m.descFactorial j * z ^ (m - j) := fun m j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Nat.descFactorial_succ, Derivation.leibniz, Derivation.leibniz_pow, hδ]
      simp [Nat.sub_sub]
      ring
  have mono : ∀ m < i, T (1 ⊗ₜ (z ^ m)) = 0 := fun m hm => by
    have e1 : π (1 ⊗ₜ (z ^ m)) = (σ z - z + z) ^ m := by simp [π]
    rw [hT, e1, add_pow, sub_eq_zero, Finset.sum_subset (Finset.range_subset_range.2 (by omega : m + 1 ≤ i))
      fun j _ hj => by simp [Nat.choose_eq_zero_of_lt (by simpa using hj : m < j)]]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (j.factorial : F) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    rw [tensor_iterate_apply, exists_uniform_valuation_bound_of_is_algebraic, Nat.descFactorial_eq_factorial_mul_choose, map_inv₀, map_natCast]
    push_cast
    field_simp
  have taylor : ∀ d m : ℕ, m + d = i → ∀ f, R.finrank_le_sum_local_contributions m f → R.finrank_le_sum_local_contributions i (T (1 ⊗ₜ f)) := by
    intro d
    induction d with
    | zero =>
      rintro m rfl f hf
      rw [hT]
      refine R.local_bound_sub cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 (by simpa [π] using up _ _ hf) (R.local_bound_sum cl.to_add_valuation_1 _ _ _ fun j _ => ?_)
      have := R.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (R.constant_regular_at_place cl.field_algebra_condition (j.factorial : k)⁻¹)
        (R.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (down j _ _ hf) (hε j))
      rw [tensor_iterate_apply, one_mul]
      exact R.place_order_antitone (by simp) this
    | succ d ih =>
      intro m hm f hf
      have hp : R.valuation_pow_degree_le_of_total_degree_le (z ^ m) = m := by rw [R.valuation_exponent_pow cl.intermediate_field_polynomial_condition_holds_6 h_loc_8439, hz, mul_one]
      have h1 : R.finrank_le_sum_local_contributions 0 (f * (z ^ m)⁻¹) := by
        simpa using R.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 hf (Or.inr (by rw [R.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 (pow_ne_zero _ h_loc_8439), hp]) :
          R.finrank_le_sum_local_contributions (-m) (z ^ m)⁻¹)
      have h2 := R.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (R.vanishing_order_sub_value cl h1) (Or.inr hp.ge)
      rw [sub_mul, inv_mul_cancel_right₀ (pow_ne_zero _ h_loc_8439), ← Algebra.smul_def] at h2
      have := ih (m + 1) (by omega) _ (R.place_order_antitone (by push_cast; omega) h2)
      rwa [tmul_sub, tmul_smul, map_sub, map_smul, mono m (by omega), smul_zero, sub_zero] at this
  have smul_aeval_mem_of_integral : ∀ n : ℤ, R.finrank_le_sum_local_contributions n (z ^ n) := fun n => Or.inr (by rw [R.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 h_loc_8439, hz, mul_one])
  have h1 := box_induction (p := fun s => R.finrank_le_sum_local_contributions i (T s))
    (fun u hu q hq => by
      rw [pol_110]
      simpa using R.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 ((hloc _ _ _).1 hu) (taylor i 0 (by simp) q ((hloc _ _ _).1 hq)))
    (fun s s' h h' => by rw [map_add]; exact cl.to_add_valuation_1 k F R _ _ _ h h')
    (tmul_mul_mem_box (W := exists_column_choice_for_det_product R 0) (W' := exists_column_choice_for_det_product R 0)
      (fun f hf => (hloc _ _ _).2 (by simpa using R.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (smul_aeval_mem_of_integral (-e)) ((hloc _ _ _).1 hf)))
      (fun f hf => (hloc _ _ _).2 (by simpa using R.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (smul_aeval_mem_of_integral (-e')) ((hloc _ _ _).1 hf))) hs.1 :
        (z ^ (-e)) ⊗ₜ[k] (z ^ (-e')) * s ∈ _)
  rw [hT, Finset.sum_eq_zero fun j hj => by rw [mem_cone_ideal_iff_1.1 wed_100 j (Finset.mem_range.1 hj), zero_mul, mul_zero],
    sub_zero] at h1
  have h2 := R.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (R.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (smul_aeval_mem_of_integral e) (up _ _ (smul_aeval_mem_of_integral e'))) h1
  have e2 : z ^ e * σ (z ^ e') = π ((z ^ e) ⊗ₜ (z ^ e')) := rfl
  rwa [e2, ← map_mul, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, ← zpow_add₀ h_loc_8439, ← zpow_add₀ h_loc_8439,
    add_neg_cancel, add_neg_cancel, zpow_zero, ← Algebra.TensorProduct.one_def, one_mul] at h2

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
