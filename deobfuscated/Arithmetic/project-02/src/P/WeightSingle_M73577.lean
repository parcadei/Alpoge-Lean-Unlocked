import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem valuation_exponent_spec (P : Place_1 k F) (a : F) : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le a) a := Or.inr le_rfl

private theorem weight_single_1 (P : Place_1 k F) (m : ℤ) :
    CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single P m : CartierDivisor k F) = m := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  exact Finsupp.sum_single_index rfl

private theorem degree_sum_points [IsCurveFunctionField k F] (s : Finset (Place_1 k F)) (c : Place_1 k F → ℤ) :
    CartierDivisor.finrank_adjoin_le_card_of_galois_labels (∑ P ∈ s, Finsupp.single P (c P) : CartierDivisor k F) = ∑ P ∈ s, c P := by
  induction s using Finset.induction_on with
  | empty => simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, CartierDivisor.support_partial_degree_add, weight_single_1, ih]

private theorem divisor_sum_single_apply (s : Finset (Place_1 k F)) (c : Place_1 k F → ℤ) (R : Place_1 k F) :
    (∑ P ∈ s, Finsupp.single P (c P) : CartierDivisor k F) R = if R ∈ s then c R else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

private theorem exists_function_with_prescribed_places [IsCurveFunctionField k F] (h_le_986 : riemann_roch_large_degree_formula) (hI : intermediate_field_polynomial_property) (hM : intermediate_field_polynomial_condition_52)
    (hC : place_order_of_nonzero_constant_eq_zero) (Q : Place_1 k F) (S T : Finset (Place_1 k F)) (h_lt_508 : Q ∉ S) (h_loc_21966 : Q ∉ T)
    (hST : Disjoint S T) (N : ℕ) (c : Place_1 k F → ℕ) :
    ∃ u : F, (∀ P ∈ S, P.finrank_le_sum_local_contributions N (u - 1)) ∧ (∀ P ∈ T, P.finrank_le_sum_local_contributions (c P) u) ∧ ∀ P, P ≠ Q → P.finrank_le_sum_local_contributions 0 u := by
  set g : ℤ := (prime_matrix_condition_of_siegel_geometry k F : ℤ) with hg
  have hg0 : (0 : ℤ) ≤ g := Nat.cast_nonneg _
  set K : ℤ := (N : ℤ) * S.card with hK
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  set C : ℤ := ∑ P ∈ T, (c P : ℤ) with hC'
  have analytic_geometry : 0 ≤ C := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set m : ℤ := 2 * g + K + C with hm
  set valuation_extension_condition_22 : CartierDivisor k F := Finsupp.single Q m with h_arg_13025
  set bounded_power_series_subring : CartierDivisor k F := ∑ P ∈ S, Finsupp.single P (N : ℤ) with h_le_1595
  set height_parameter_space : CartierDivisor k F := ∑ P ∈ T, Finsupp.single P (c P : ℤ) with h_loc_22779
  have h_loc_16574 : ∀ R, valuation_extension_condition_22 R = if R = Q then m else 0 := by
    intro R
    simp [valuation_extension_condition_22, Finsupp.single_apply, eq_comm]
  have h_mem_2232 : ∀ R, bounded_power_series_subring R = if R ∈ S then (N : ℤ) else 0 := fun R =>
    divisor_sum_single_apply S (fun _ => (N : ℤ)) R
  have h_loc_10976 : ∀ R, height_parameter_space R = if R ∈ T then (c R : ℤ) else 0 := fun R =>
    divisor_sum_single_apply T (fun P => (c P : ℤ)) R
  have h_le_6238 : ∀ R, 0 ≤ height_parameter_space R := fun R => by rw [h_loc_10976]; split_ifs <;> simp
  have h_le_7846 : ∀ R, 0 ≤ bounded_power_series_subring R := fun R => by rw [h_mem_2232]; split_ifs <;> simp
  have theta_relation_value : valuation_extension_condition_22.finrank_adjoin_le_card_of_galois_labels = m := weight_single_1 Q m
  have weighted_characteristic_integral : bounded_power_series_subring.finrank_adjoin_le_card_of_galois_labels = K := by
    rw [h_le_1595, degree_sum_points, Finset.sum_const, nsmul_eq_mul, hK, mul_comm]
  have polynomial_bound_transform : height_parameter_space.finrank_adjoin_le_card_of_galois_labels = C := degree_sum_points T _
  have pair_eq_code_of_equality := h_le_986 k F valuation_extension_condition_22 (by rw [theta_relation_value]; linarith)
  have f1 := h_le_986 k F (valuation_extension_condition_22 - bounded_power_series_subring) (by rw [CartierDivisor.total_degree_aeval_le_of_affine_1, theta_relation_value, weighted_characteristic_integral]; linarith)
  have f2 := h_le_986 k F (valuation_extension_condition_22 - height_parameter_space) (by rw [CartierDivisor.total_degree_aeval_le_of_affine_1, theta_relation_value, polynomial_bound_transform]; linarith)
  have map_ring_bifiltration_exp_mul_exp := h_le_986 k F (valuation_extension_condition_22 - bounded_power_series_subring - height_parameter_space) (by rw [CartierDivisor.total_degree_aeval_le_of_affine_1, CartierDivisor.total_degree_aeval_le_of_affine_1, theta_relation_value, weighted_characteristic_integral, polynomial_bound_transform]; linarith)
  rw [theta_relation_value] at pair_eq_code_of_equality
  rw [CartierDivisor.total_degree_aeval_le_of_affine_1, theta_relation_value, weighted_characteristic_integral] at f1
  rw [CartierDivisor.total_degree_aeval_le_of_affine_1, theta_relation_value, polynomial_bound_transform] at f2
  rw [CartierDivisor.total_degree_aeval_le_of_affine_1, CartierDivisor.total_degree_aeval_le_of_affine_1, theta_relation_value, weighted_characteristic_integral, polynomial_bound_transform] at map_ring_bifiltration_exp_mul_exp
  have small_conjugates_bound : (0 : ℤ) < Module.finrank k (galois_double_theta_translate k valuation_extension_condition_22) := by rw [pair_eq_code_of_equality]; linarith
  have : FiniteDimensional k (galois_double_theta_translate k valuation_extension_condition_22) := Module.finite_of_finrank_pos (by exact_mod_cast small_conjugates_bound)
  have coordinate_field_of_hypersurface_1 : (0 : ℤ) < Module.finrank k (galois_double_theta_translate k (valuation_extension_condition_22 - bounded_power_series_subring)) := by rw [f1]; linarith
  have : FiniteDimensional k (galois_double_theta_translate k (valuation_extension_condition_22 - bounded_power_series_subring)) := Module.finite_of_finrank_pos (by exact_mod_cast coordinate_field_of_hypersurface_1)
  have pf2 : (0 : ℤ) < Module.finrank k (galois_double_theta_translate k (valuation_extension_condition_22 - height_parameter_space)) := by rw [f2]; linarith
  have : FiniteDimensional k (galois_double_theta_translate k (valuation_extension_condition_22 - height_parameter_space)) := Module.finite_of_finrank_pos (by exact_mod_cast pf2)
  have hinf : galois_double_theta_translate k (valuation_extension_condition_22 - bounded_power_series_subring) ⊓ galois_double_theta_translate k (valuation_extension_condition_22 - height_parameter_space) = galois_double_theta_translate k (valuation_extension_condition_22 - bounded_power_series_subring - height_parameter_space) := by
    ext f
    rw [Submodule.mem_inf, hI k F, hI k F, hI k F]
    constructor
    · rintro ⟨h1, h2⟩ R
      by_cases hRS : R ∈ S
      · have hRT : R ∉ T := Finset.disjoint_left.mp hST hRS
        have e : (valuation_extension_condition_22 - bounded_power_series_subring - height_parameter_space) R = (valuation_extension_condition_22 - bounded_power_series_subring) R := by
          simp only [Finsupp.coe_sub, Pi.sub_apply, h_loc_10976 R, hRT, ite_false, sub_zero]
        rw [e]
        exact h1 R
      · have e : (valuation_extension_condition_22 - bounded_power_series_subring - height_parameter_space) R = (valuation_extension_condition_22 - height_parameter_space) R := by
          simp only [Finsupp.coe_sub, Pi.sub_apply, h_mem_2232 R, hRS, ite_false, sub_zero]
        rw [e]
        exact h2 R
    · intro h3
      refine ⟨fun R => R.place_order_antitone ?_ (h3 R), fun R => R.place_order_antitone ?_ (h3 R)⟩
      · simp only [Finsupp.coe_sub, Pi.sub_apply]
        linarith [h_le_6238 R]
      · simp only [Finsupp.coe_sub, Pi.sub_apply]
        linarith [h_le_7846 R]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (galois_double_theta_translate k (valuation_extension_condition_22 - bounded_power_series_subring)) (galois_double_theta_translate k (valuation_extension_condition_22 - height_parameter_space))
  rw [hinf] at hsum
  have h_mem_2520 := congrArg (Nat.cast : ℕ → ℤ) hsum
  push_cast at h_mem_2520
  have hle : galois_double_theta_translate k (valuation_extension_condition_22 - bounded_power_series_subring) ⊔ galois_double_theta_translate k (valuation_extension_condition_22 - height_parameter_space) ≤ galois_double_theta_translate k valuation_extension_condition_22 :=
    sup_le (theta_translate_mono hI fun R => by simp only [Finsupp.coe_sub, Pi.sub_apply]; linarith [h_le_7846 R])
      (theta_translate_mono hI fun R => by simp only [Finsupp.coe_sub, Pi.sub_apply]; linarith [h_le_6238 R])
  have heq : galois_double_theta_translate k (valuation_extension_condition_22 - bounded_power_series_subring) ⊔ galois_double_theta_translate k (valuation_extension_condition_22 - height_parameter_space) = galois_double_theta_translate k valuation_extension_condition_22 := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have : (Module.finrank k (galois_double_theta_translate k (valuation_extension_condition_22 - bounded_power_series_subring) ⊔ galois_double_theta_translate k (valuation_extension_condition_22 - height_parameter_space) : Submodule k F) : ℤ) =
        Module.finrank k (galois_double_theta_translate k valuation_extension_condition_22) := by linarith
    exact_mod_cast this
  have h1 : (1 : F) ∈ galois_double_theta_translate k valuation_extension_condition_22 := by
    refine theta_translate_mono hI (fun R => ?_) (by simpa using constant_mem_zero_divisor_space (F := F) hI hC (1 : k))
    rw [h_loc_16574]
    split_ifs
    · simp only [Finsupp.coe_zero, Pi.zero_apply]
      linarith
    · simp
  rw [← heq] at h1
  obtain ⟨a, ha, u, hu, hau⟩ := Submodule.mem_sup.mp h1
  refine ⟨u, fun P hP => ?_, fun P hP => ?_, fun P hPQ => ?_⟩
  · have hPQ : P ≠ Q := fun h => h_lt_508 (h ▸ hP)
    have hP' := (hI k F _ a).mp ha P
    have hua : u - 1 = -a := by rw [← hau]; ring
    rw [hua]
    refine P.local_bound_neg hM (P.place_order_antitone (le_of_eq ?_) hP')
    simp only [Finsupp.coe_sub, Pi.sub_apply, h_loc_16574 P, h_mem_2232 P, hP, hPQ, ite_true, ite_false]
    ring
  · have hPQ : P ≠ Q := fun h => h_loc_21966 (h ▸ hP)
    refine P.place_order_antitone (le_of_eq ?_) ((hI k F _ u).mp hu P)
    simp only [Finsupp.coe_sub, Pi.sub_apply, h_loc_16574 P, h_loc_10976 P, hP, hPQ, ite_true, ite_false]
    ring
  · refine P.place_order_antitone ?_ ((hI k F _ u).mp hu P)
    simp only [Finsupp.coe_sub, Pi.sub_apply, h_loc_16574 P, hPQ, ite_false]
    linarith [h_le_6238 P]

theorem valuation_of_subfield_polynomial_condition : finite_place_support → valued_subfield_condition_15 := by
  intro int_109 _ h_le_986 h_le_6360 hI _ hM hA hC _ _ k F _ _ _ _ S Q h n hQ
  obtain ⟨y, hy⟩ := h_le_6360 k F S h n
  have hfin : {P : Place_1 k F | P.valuation_pow_degree_le_of_total_degree_le y ≠ 0}.Finite := by
    by_cases hy0 : y = 0
    · simp [hy0, Place_1.valuation_eq_exp_neg_order]
    · exact int_109 k F y hy0
  set T := hfin.toFinset.filter (fun P => P ∉ S ∧ P ≠ Q) with hT
  have h_mem_2350 : ∀ P, P ∈ T ↔ P.valuation_pow_degree_le_of_total_degree_le y ≠ 0 ∧ P ∉ S ∧ P ≠ Q := by
    intro P
    simp [T]
  set N : ℕ := ∑ P ∈ S, (n P - P.valuation_pow_degree_le_of_total_degree_le y).toNat with hN
  obtain ⟨u, h_subset_95, h_loc_1774, h_loc_14360⟩ := exists_function_with_prescribed_places h_le_986 hI hM hC Q S T hQ
    (fun h_loc_21966 => ((h_mem_2350 Q).mp h_loc_21966).2.2 rfl)
    (Finset.disjoint_right.mpr fun P hP => ((h_mem_2350 P).mp hP).2.1) N
    (fun P => (-P.valuation_pow_degree_le_of_total_degree_le y).toNat)
  refine ⟨y * u, fun P hP => ?_, fun P h_loc_14536 hPQ => ?_⟩
  · have h_loc_86 : n P - P.valuation_pow_degree_le_of_total_degree_le y ≤ N := by
      have h1 : (n P - P.valuation_pow_degree_le_of_total_degree_le y).toNat ≤ N :=
        Finset.single_le_sum (f := fun P => (n P - P.valuation_pow_degree_le_of_total_degree_le y).toNat) (fun _ _ => Nat.zero_le _) hP
      have h2 := Int.self_le_toNat (n P - P.valuation_pow_degree_le_of_total_degree_le y)
      omega
    have e : y * u - h P = (y - h P) + y * (u - 1) := by ring
    rw [e]
    exact hA k F P (n P) _ _ (hy P hP)
      (P.place_order_antitone (by omega) (P.place_bound_const_mul hM (valuation_exponent_spec P y) (h_subset_95 P hP)))
  · by_cases h_loc_22316 : P.valuation_pow_degree_le_of_total_degree_le y < 0
    · have h_le_7061 : P ∈ T := (h_mem_2350 P).mpr ⟨h_loc_22316.ne, h_loc_14536, hPQ⟩
      have hc : ((-P.valuation_pow_degree_le_of_total_degree_le y).toNat : ℤ) = -P.valuation_pow_degree_le_of_total_degree_le y := Int.toNat_of_nonneg (by omega)
      have := P.place_bound_const_mul hM (valuation_exponent_spec P y) (h_loc_1774 P h_le_7061)
      exact P.place_order_antitone (by simp only [hc]; omega) this
    · have := P.place_bound_const_mul hM (Or.inr (not_lt.mp h_loc_22316) : P.finrank_le_sum_local_contributions 0 y) (h_loc_14360 P hPQ)
      simpa using this

end w_arith.IntermediateFieldIndependence_2
