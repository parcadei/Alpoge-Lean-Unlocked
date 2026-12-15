import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem derivation_zpow (D : Derivation ℤ F F) {z : F} (hz : z ≠ 0) (m : ℤ) :
    D (z ^ m) = (m : F) * z ^ (m - 1) * D z := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    rcases n with _ | n
    · simp
    · push_cast
      rw [add_sub_cancel_right, zpow_natCast]
      ring
  · rw [zpow_neg, zpow_natCast, D.leibniz_inv, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    rcases n with _ | n
    · simp
    · have he : -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [he, zpow_neg, zpow_natCast, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

private theorem local_coeff_zero (hU : polynomial_condition_over_intermediate_field) (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (i : ℤ) :
    P.exists_nonzero_coeff_expansion z i 0 = 0 :=
  (hU k F P z 0 0 (i + 1) (i + 1) (fun _ => 0) hz (Or.inl rfl) le_rfl (by simp)).1 i
    (by omega)

private theorem expansion_eq_coeff (hO : interpolation_intermediate_polynomial_condition) (hU : polynomial_condition_over_intermediate_field) (P : Place_1 k F) {z : F}
    (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.exists_dual_tangent_expansion z f) (f : F)
    (i : ℤ) : P.exists_nonzero_coeff_expansion z i f = (φ f).coeff i := by
  have h_loc_15932 : (Function.support fun i => P.exists_nonzero_coeff_expansion z i f).IsPWO := by
    by_cases hf : f = 0
    · subst hf
      simp [local_coeff_zero hU P hz]
    · refine Set.isPWO_iff_isWF.mpr (BddBelow.isWF ⟨P.valuation_pow_degree_le_of_total_degree_le f, fun j hj => ?_⟩)
      by_contra hlt
      exact hj ((hO k F P z f hz hf).1 j (by omega))
  simp [hφ, Place_1.exists_dual_tangent_expansion, h_loc_15932]

private theorem vanishing_iff_initial_coeff_zero (hO : interpolation_intermediate_polynomial_condition) (hU : polynomial_condition_over_intermediate_field) (P : Place_1 k F) {z : F}
    (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (n : ℤ) (f : F) : P.finrank_le_sum_local_contributions n f ↔ ∀ i < n, P.exists_nonzero_coeff_expansion z i f = 0 := by
  by_cases hf : f = 0
  · subst hf
    exact ⟨fun _ i _ => local_coeff_zero hU P hz i, fun _ => Or.inl rfl⟩
  constructor
  · rintro (h | h) i hi
    · exact absurd h hf
    · exact (hO k F P z f hz hf).1 i (by omega)
  · intro h
    refine Or.inr (not_lt.mp fun hlt => (hO k F P z f hz hf).2 (h _ hlt))

private theorem place_bound_const_mul (hM : intermediate_field_polynomial_condition_52) (P : Place_1 k F) {n m : ℤ} {x y : F} (hx : P.finrank_le_sum_local_contributions n x)
    (hy : P.finrank_le_sum_local_contributions m y) : P.finrank_le_sum_local_contributions (n + m) (x * y) := by
  rcases hx with rfl | hx
  · exact Or.inl (zero_mul y)
  rcases hy with rfl | hy
  · exact Or.inl (mul_zero x)
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  by_cases hy0 : y = 0
  · exact Or.inl (by simp [hy0])
  exact Or.inr (by rw [hM k F P x y hx0 hy0]; omega)

omit [IsCurveFunctionField k F] in
private theorem place_order_antitone (P : Place_1 k F) {n m : ℤ} {x : F} (h : P.finrank_le_sum_local_contributions m x) (hnm : n ≤ m) :
    P.finrank_le_sum_local_contributions n x := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hnm h)

theorem rational_finset_valuation_condition : valuation_basis_condition_2 := by
  intro hB hO hU hH _ _ hM hA _ hR _ k F _ _ _ _ P z a b hz hab
  obtain ⟨φ, hφ, h_loc_21117⟩ := hH k F P z hz
  have h_loc_8439 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at h_loc_21117
    exact HahnSeries.single_ne_zero one_ne_zero h_loc_21117.symm
  have hc : ∀ f i, P.exists_nonzero_coeff_expansion z i f = (φ f).coeff i := expansion_eq_coeff hO hU P hz φ hφ
  have ten_101 : ∀ m : ℤ, φ (z ^ m) = HahnSeries.single m 1 := fun m => by
    rw [map_zpow₀, h_loc_21117, ← RatFunc.single_zpow]
  have hφc : ∀ (r : k) (x : F) (j : ℤ),
      (φ (algebraMap k F r * x)).coeff j = r * (φ x).coeff j := fun r x j => by
    rw [map_mul, AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single_mul, sub_zero]
  have h_loc_25042 : ∀ m : ℤ, P.finrank_le_sum_local_contributions m (z ^ m) := fun m => by
    rw [vanishing_iff_initial_coeff_zero hO hU P hz]
    intro i hi
    rw [hc, ten_101, HahnSeries.coeff_single_of_ne (by omega)]
  obtain ⟨c, hcb⟩ := hB k F P a b hab
  have noe_100 : ∀ f, P.finrank_le_sum_local_contributions 0 f → P.finrank_le_sum_local_contributions (-max c 0) (a f) := fun f hf =>
    place_order_antitone P (hcb f hf) (by omega)
  have h_loc_21498 : P.finrank_le_sum_local_contributions (-max c 0) (a z) := noe_100 z (Or.inr (by omega))
  have key : ∀ (f : F) (i : ℤ), P.exists_nonzero_coeff_expansion z i (a f) = b (P.exists_nonzero_coeff_expansion z i f) +
      ∑ j ∈ Finset.Icc (P.valuation_pow_degree_le_of_total_degree_le (a z)) (i + 1 - P.valuation_pow_degree_le_of_total_degree_le f),
        P.exists_nonzero_coeff_expansion z j (a z) * ((i - j + 1 : ℤ) : k) * P.exists_nonzero_coeff_expansion z (i - j + 1) f := by
    intro f i
    by_cases hf : f = 0
    · subst hf
      simp only [map_zero, local_coeff_zero hU P hz, mul_zero, Finset.sum_const_zero, add_zero]
    set L := P.valuation_pow_degree_le_of_total_degree_le (a z) with hL
    set M := P.valuation_pow_degree_le_of_total_degree_le f with h_arg_5284
    obtain ⟨N, hN⟩ : ∃ N : ℕ, |i| + |L| + max c 0 + |M| + 2 ≤ N :=
      ⟨(|i| + |L| + max c 0 + |M| + 2).toNat, Int.self_le_toNat _⟩
    have := le_abs_self i; have := neg_abs_le i; have := le_abs_self L; have := neg_abs_le L
    have := le_abs_self M; have := neg_abs_le M; have := le_max_right c 0
    set T := ∑ m ∈ Finset.Ico M (N : ℤ), algebraMap k F (P.exists_nonzero_coeff_expansion z m f) * z ^ m with hT
    have h_ne_zero_883 : ∀ i', (φ T).coeff i' = if i' ∈ Finset.Ico M (N : ℤ) then P.exists_nonzero_coeff_expansion z i' f else 0 := by
      intro i'
      rw [hT, map_sum, HahnSeries.coeff_sum]
      simp_rw [hφc, ten_101, HahnSeries.coeff_single, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    have h_le_6186 : P.finrank_le_sum_local_contributions N (f - T) := by
      rw [vanishing_iff_initial_coeff_zero hO hU P hz]
      intro i' hi'
      rw [hc, map_sub, HahnSeries.coeff_sub, h_ne_zero_883, ← hc]
      split_ifs with hm
      · ring
      · rw [Finset.mem_Ico] at hm
        rw [(hO k F P z f hz hf).1 i' (by omega), sub_zero]
    set g := (f - T) * z ^ (-(N : ℤ)) with hg
    have hg0 : P.finrank_le_sum_local_contributions 0 g := by
      have h := place_bound_const_mul hM P h_le_6186 (h_loc_25042 (-(N : ℤ)))
      rwa [add_neg_cancel] at h
    have h_le_663 : f - T = z ^ (N : ℤ) * g := by
      rw [hg, mul_comm, mul_assoc, ← zpow_add₀ h_loc_8439]
      simp
    have h_mem_925 : P.finrank_le_sum_local_contributions (N - 1 - max c 0) (a (f - T)) := by
      rw [h_le_663, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivation_zpow a h_loc_8439]
      refine hA k F P _ _ _ (place_order_antitone P (place_bound_const_mul hM P (h_loc_25042 N) (noe_100 g hg0)) (by omega)) ?_
      have hNF : P.finrank_le_sum_local_contributions 0 ((N : ℤ) : F) := (hR k F P _).1 (intCast_mem _ _)
      have h3 := place_bound_const_mul hM P (place_bound_const_mul hM P (place_bound_const_mul hM P hg0 hNF) (h_loc_25042 ((N : ℤ) - 1))) h_loc_21498
      exact place_order_antitone P (by simpa only [mul_assoc] using h3) (by omega)
    have house_zero_2 : (φ (a (f - T))).coeff i = 0 := by
      rw [← hc]
      exact (vanishing_iff_initial_coeff_zero hO hU P hz _ _).1 h_mem_925 i (by omega)
    have h_loc_5629 : ∀ m : ℤ, (φ (a (algebraMap k F (P.exists_nonzero_coeff_expansion z m f) * z ^ m))).coeff i =
        P.exists_nonzero_coeff_expansion z m f * (m : k) * P.exists_nonzero_coeff_expansion z (i - m + 1) (a z) +
          (if i = m then b (P.exists_nonzero_coeff_expansion z m f) else 0) := by
      intro m
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivation_zpow a h_loc_8439, hab,
        ← map_intCast (algebraMap k F) m]
      rw [show algebraMap k F (P.exists_nonzero_coeff_expansion z m f) * (algebraMap k F (m : k) * z ^ (m - 1) * a z) =
          algebraMap k F (P.exists_nonzero_coeff_expansion z m f * m) * (z ^ (m - 1) * a z) by rw [map_mul]; ring,
        mul_comm (z ^ m), map_add, HahnSeries.coeff_add, hφc, hφc, map_mul, ten_101, ten_101,
        HahnSeries.coeff_single_mul, HahnSeries.coeff_single, one_mul,
        show i - (m - 1) = i - m + 1 by ring, ← hc, mul_ite, mul_one, mul_zero]
      split_ifs <;> rfl
    have hsplit : a f = a T + a (f - T) := by rw [← map_add, add_sub_cancel]
    rw [hc, hsplit, map_add, HahnSeries.coeff_add, house_zero_2, add_zero, hT, map_sum, map_sum,
      HahnSeries.coeff_sum]
    simp_rw [h_loc_5629]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, add_comm]
    congr 1
    · split_ifs with has_fderiv_at_im_of_has_deriv_at
      · rfl
      · rw [Finset.mem_Ico] at has_fderiv_at_im_of_has_deriv_at
        rw [(hO k F P z f hz hf).1 i (by omega), map_zero]
    · symm
      rw [Finset.sum_nbij' (fun j => i - j + 1) (fun m => i - m + 1)
        (t := Finset.Icc M (i + 1 - L)) (g := fun m => P.exists_nonzero_coeff_expansion z m f * (m : k) *
          P.exists_nonzero_coeff_expansion z (i - m + 1) (a z))]
      · refine Finset.sum_subset (fun m hm => ?_) (fun m hm hn => ?_)
        · simp only [Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
          omega
        · simp only [Finset.mem_Icc, Finset.mem_Ico, not_and, not_le] at hm hn
          rw [(vanishing_iff_initial_coeff_zero hO hU P hz L (a z)).1 (Or.inr le_rfl) _ (by omega), mul_zero]
      · intro j hj
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm ⊢
        omega
      · intro j _
        ring
      · intro m _
        ring
      · intro j _
        simp only [show i - (i - j + 1) + 1 = j by ring]
        ring
  refine ⟨⟨fun h => h z ((hR k F P z).2 (Or.inr (by omega))), fun h_mem_1236 f hf => ?_⟩, key⟩
  have eq_zero_of_rat_mul_integral := (hR k F P f).1 hf
  have ha0 := (hR k F P (a z)).1 h_mem_1236
  rw [hR, vanishing_iff_initial_coeff_zero hO hU P hz]
  intro i hi
  rw [key, (vanishing_iff_initial_coeff_zero hO hU P hz 0 f).1 eq_zero_of_rat_mul_integral i hi, map_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j < 0
  · rw [(vanishing_iff_initial_coeff_zero hO hU P hz 0 _).1 ha0 j hj]
    ring
  by_cases hij : i - j + 1 = 0
  · rw [hij]
    simp
  · rw [(vanishing_iff_initial_coeff_zero hO hU P hz 0 f).1 eq_zero_of_rat_mul_integral (i - j + 1) (by omega)]
    ring

end w_arith.IntermediateFieldIndependence_2
