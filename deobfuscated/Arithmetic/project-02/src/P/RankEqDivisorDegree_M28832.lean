import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem rank_eq_divisor_degree (int_109 : finite_place_support) {x : F} (hx : x ≠ 0) :
    (element_cartier_divisor k x).finrank_adjoin_le_card_of_galois_labels = (hol_100 k x).divisor_degree_1 := by
  have hfin : (Function.support fun P : Place_1 k F => max 0 (-(P.valuation_pow_degree_le_of_total_degree_le x))).Finite := by
    refine (int_109 k F x hx).subset fun P hP => ?_
    intro h0
    apply hP
    simp only [h0, neg_zero, max_self]
  have happ : ∀ P : Place_1 k F, element_cartier_divisor k x P = max 0 (-(P.valuation_pow_degree_le_of_total_degree_le x)) := fun P =>
    CartierDivisor.divisor_of_function_apply _ hfin P
  have hsub : (element_cartier_divisor k x).support ⊆ (hol_100 k x).support := by
    intro P hP
    rw [Finsupp.mem_support_iff] at hP ⊢
    rw [holomorphic_order_eq_valuation_exponent int_109 hx]
    intro h0
    apply hP
    rw [happ, h0, neg_zero, max_self]
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels CartierDivisor.divisor_degree_1
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => rfl), Finsupp.sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [happ, holomorphic_order_eq_valuation_exponent int_109 hx]

private theorem finrank_translate_bound (hM : intermediate_field_polynomial_condition_52) (int_109 : finite_place_support) (hF : polynomial_extension_condition_10)
    (hI : intermediate_field_polynomial_property) (A : CartierDivisor k F) {z : F} (hz : z ≠ 0) :
    Module.finrank k (galois_double_theta_translate k (A - hol_100 k z)) ≤ Module.finrank k (galois_double_theta_translate k A) := by
  have := hF k F A
  have is_unit_of_matrix_base_change : ∀ f ∈ galois_double_theta_translate k (A - hol_100 k z), LinearMap.mulLeft k z⁻¹ f ∈ galois_double_theta_translate k A := by
    intro f hf
    rw [hI k F] at hf ⊢
    intro P
    have hf' := hf P
    rw [Finsupp.sub_apply, holomorphic_order_eq_valuation_exponent int_109 hz] at hf'
    have hzi : P.finrank_le_sum_local_contributions (-(P.valuation_pow_degree_le_of_total_degree_le z)) z⁻¹ :=
      (P.filtration_iff_le_valuation (inv_ne_zero hz)).mpr (le_of_eq (P.valuation_exponent_inv_3 hM hz).symm)
    have h := P.place_bound_const_mul hM hzi hf'
    rw [show -P.valuation_pow_degree_le_of_total_degree_le z + -(A P - P.valuation_pow_degree_le_of_total_degree_le z) = -(A P) by ring] at h
    exact h
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.mulLeft k z⁻¹).restrict is_unit_of_matrix_base_change) ?_
  intro f g hfg
  apply Subtype.ext
  have h := congrArg Subtype.val hfg
  simp only [LinearMap.coe_restrict_apply, LinearMap.mulLeft_apply] at h
  exact mul_left_cancel₀ (inv_ne_zero hz) h

theorem intermediate_field_valuation_criterion_8 : valuation_extension_condition_52 := by
  intro hPL h_loc_22298 h_loc_1639 hF hS hI int_109 hM _ _ _ _ k F _ _ _ _
  obtain ⟨x, hxt, -⟩ := IsCurveFunctionField.group_scheme_of_fiber_conditions (k := k) (F := F)
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    rintro c rfl
    exact hxt (isAlgebraic_algebraMap c)
  have hx0 : x ≠ 0 := by simpa using hnc 0
  obtain ⟨c, hc⟩ := hPL k F x hnc
  obtain ⟨hfd, hpd⟩ := h_loc_22298 k F x hnc
  set n := Module.finrank (IntermediateField.adjoin k {x}) F with hn
  have hnpos : 0 < n := Module.finrank_pos
  have h_loc_9944 : (element_cartier_divisor k x).finrank_adjoin_le_card_of_galois_labels = n := by rw [rank_eq_divisor_degree int_109 hx0, hpd]
  refine ⟨c + 1, fun E => ?_⟩
  set B := element_cartier_divisor k x
  set A := E ⊔ 0
  have h_loc_3274 : E ≤ A := le_sup_left
  have h_ne_zero_861 : 0 ≤ A := le_sup_right
  set r : ℕ := (c + A.finrank_adjoin_le_card_of_galois_labels + 1).toNat
  have hr : c + A.finrank_adjoin_le_card_of_galois_labels + 1 ≤ (r : ℤ) * n := by
    have h1 : c + A.finrank_adjoin_le_card_of_galois_labels + 1 ≤ (r : ℤ) := Int.self_le_toNat _
    have h2 : (r : ℤ) ≤ (r : ℤ) * n := by
      have : (1 : ℤ) ≤ n := by exact_mod_cast hnpos
      nlinarith [Int.natCast_nonneg r]
    linarith
  have h_loc_7462 : ((r : ℤ) • B).finrank_adjoin_le_card_of_galois_labels = (r : ℤ) * n := by rw [CartierDivisor.integral_relation_over_fraction_field, h_loc_9944]
  have hsub : (r : ℤ) • B - A ≤ (r : ℤ) • B := sub_le_self _ h_ne_zero_861
  have h2 := hS k F _ _ hsub
  rw [sub_sub_cancel] at h2
  have hpos : 0 < Module.finrank k (galois_double_theta_translate k ((r : ℤ) • B - A)) := by
    have := hc r
    have : (0 : ℤ) < Module.finrank k (galois_double_theta_translate k ((r : ℤ) • B - A)) := by linarith
    exact_mod_cast this
  obtain ⟨z, h_mem_2075, h_loc_8439⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := galois_double_theta_translate k ((r : ℤ) • B - A))
    (by intro h; rw [h, finrank_bot] at hpos; exact lt_irrefl 0 hpos)
  have hle : A - hol_100 k z ≤ (r : ℤ) • B := by
    intro P
    rw [hI k F] at h_mem_2075
    have h := (P.filtration_iff_le_valuation h_loc_8439).mp (h_mem_2075 P)
    rw [Finsupp.sub_apply, holomorphic_order_eq_valuation_exponent int_109 h_loc_8439]
    rw [Finsupp.sub_apply] at h
    linarith
  have h3 := hS k F _ _ hle
  have h1 := hS k F _ _ h_loc_3274
  have h4 := finrank_translate_bound hM int_109 hF hI A h_loc_8439
  rw [CartierDivisor.total_degree_aeval_le_of_affine_1, CartierDivisor.total_degree_aeval_le_of_affine_1, h_loc_1639 k F z h_loc_8439, h_loc_7462] at h3
  rw [CartierDivisor.total_degree_aeval_le_of_affine_1] at h1
  have := hc r
  have h_loc_2751 : (Module.finrank k (galois_double_theta_translate k (A - hol_100 k z)) : ℤ) ≤ Module.finrank k (galois_double_theta_translate k A) := by
    exact_mod_cast h4
  linarith

end w_arith.IntermediateFieldIndependence_2
