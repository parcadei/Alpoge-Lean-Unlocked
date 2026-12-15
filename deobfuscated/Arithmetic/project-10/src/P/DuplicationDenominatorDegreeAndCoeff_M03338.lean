module

public import P.FinitePrimeConditionOfWeierstrass_M83014

public section

noncomputable section

namespace Corollaries_1

open Polynomial WeierstrassCurve

private theorem weierstrass_coordinate_smul {R : Type} [CommRing R] (A B : ℤ) (c : R) (v : Fin 2 → R) :
    weierstrass_coordinate_map A B (c • v) = c ^ 4 • weierstrass_coordinate_map A B v := by
  ext k
  fin_cases k <;> simp [weierstrass_coordinate_map] <;> ring

private theorem coordinate_map_comp_1 {R S : Type} [CommRing R] [CommRing S] (A B : ℤ) (f : R →+* S)
    (v : Fin 2 → R) : weierstrass_coordinate_map A B (f ∘ v) = f ∘ weierstrass_coordinate_map A B v := by
  ext k
  fin_cases k <;> simp [weierstrass_coordinate_map, map_ofNat]

private theorem iterate_coordinate_map_comp {R S : Type} [CommRing R] [CommRing S] (A B : ℤ)
    (f : R →+* S) (v : Fin 2 → R) (i : ℕ) :
    (weierstrass_coordinate_map A B)^[i] (f ∘ v) = f ∘ (weierstrass_coordinate_map A B)^[i] v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, coordinate_map_comp_1]

private theorem exists_smul_iterate_x_rep (hD : weierstrass_polynomial_condition_11) {A B : ℤ} (hAB : weierstrass_invariant A B ≠ 0)
    (P : weierstrass_model A B) (i : ℕ) :
    ∃ s : ℚ, s ≠ 0 ∧ ((2 ^ i) • P).xRep = s • (weierstrass_coordinate_map A B)^[i] P.xRep := by
  induction i with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ i ih =>
    obtain ⟨s, hs, hi⟩ := ih
    obtain ⟨t, ht, h2⟩ := hD A B hAB ((2 ^ i) • P)
    refine ⟨t * s ^ 4, mul_ne_zero ht (pow_ne_zero 4 hs), ?_⟩
    rw [pow_succ', mul_nsmul', h2, hi, weierstrass_coordinate_smul, Function.iterate_succ_apply', smul_smul]

private def weierstrass_poly_pair (A B : ℤ) (i : ℕ) : Fin 2 → ℚ[X] :=
  (weierstrass_coordinate_map A B)^[i] ![X, 1]

private theorem polynomial_pair_succ (A B : ℤ) (i : ℕ) :
    weierstrass_poly_pair A B (i + 1) = weierstrass_coordinate_map A B (weierstrass_poly_pair A B i) :=
  Function.iterate_succ_apply' _ _ _

private theorem eval_polynomial_pair (A B : ℤ) (i : ℕ) (x : ℚ) (k : Fin 2) :
    (weierstrass_poly_pair A B i k).eval x = (weierstrass_coordinate_map A B)^[i] ![x, 1] k := by
  have h : (evalRingHom x) ∘ ![X, (1 : ℚ[X])] = ![x, 1] := by
    ext k
    fin_cases k <;> simp
  rw [← h, iterate_coordinate_map_comp]
  rfl

private theorem nat_degree_sub_sub_add_le {p q r s : ℚ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) (hr : r.natDegree ≤ n) (hs : s.natDegree ≤ n) :
    (p - q - r + s).natDegree ≤ n :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
    (max_le ((natDegree_sub_le _ _).trans (max_le hp hq)) hr)) hs)

private theorem duplication_denominator_degree_and_coeff (A B : ℤ) (i : ℕ) :
    (weierstrass_poly_pair A B i 0).natDegree ≤ 4 ^ i ∧ (weierstrass_poly_pair A B i 0).coeff (4 ^ i) = 1 ∧
      (weierstrass_poly_pair A B i 1).natDegree ≤ 4 ^ i - 1 ∧
      (weierstrass_poly_pair A B i 1).coeff (4 ^ i - 1) = 4 ^ i := by
  induction i with
  | zero => simp [weierstrass_poly_pair]
  | succ i ih =>
    obtain ⟨hu, hu1, wed_100, hv1⟩ := ih
    have hD : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have hD' : 4 ^ (i + 1) = 4 * 4 ^ i := pow_succ' 4 i
    have pow_mul_unit_identity : ((A : ℚ[X])).natDegree ≤ 0 := (natDegree_intCast A).le
    have finite_intersection_property : ((B : ℚ[X])).natDegree ≤ 0 := (natDegree_intCast B).le
    have h_loc_20080 : (2 * (A : ℚ[X])).natDegree ≤ 0 := by compute_degree
    have h_loc_6397 : (8 * (B : ℚ[X])).natDegree ≤ 0 := by compute_degree
    have h_loc_13301 : ((A : ℚ[X]) ^ 2).natDegree ≤ 0 := by compute_degree
    have scaled_product_le_scaled_sq : (4 : ℚ[X]).natDegree ≤ 0 := by compute_degree
    rw [polynomial_pair_succ]
    simp only [weierstrass_coordinate_map, Matrix.cons_val_zero, Matrix.cons_val_one]
    set u := weierstrass_poly_pair A B i 0
    set v := weierstrass_poly_pair A B i 1
    have t1 : (u ^ 4).natDegree ≤ 4 * 4 ^ i := natDegree_pow_le_of_le 4 hu
    have t2 : (2 * (A : ℚ[X]) * u ^ 2 * v ^ 2).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le h_loc_20080 (natDegree_pow_le_of_le 2 hu))
        (natDegree_pow_le_of_le 2 wed_100)).trans (by omega)
    have matrix_submodule_bound_combined : (8 * (B : ℚ[X]) * u * v ^ 3).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le h_loc_6397 hu)
        (natDegree_pow_le_of_le 3 wed_100)).trans (by omega)
    have integral_base_of_positive_level : ((A : ℚ[X]) ^ 2 * v ^ 4).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le h_loc_13301 (natDegree_pow_le_of_le 4 wed_100)).trans (by omega)
    have twm_100 : ((A : ℚ[X]) * u * v ^ 2).natDegree ≤ 3 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le pow_mul_unit_identity hu)
        (natDegree_pow_le_of_le 2 wed_100)).trans (by omega)
    have analytic_tensor_entry : ((B : ℚ[X]) * v ^ 3).natDegree ≤ 3 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le finite_intersection_property (natDegree_pow_le_of_le 3 wed_100)).trans (by omega)
    have hw : (u ^ 3 + (A : ℚ[X]) * u * v ^ 2 + (B : ℚ[X]) * v ^ 3).natDegree ≤ 3 * 4 ^ i :=
      natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (natDegree_pow_le_of_le 3 hu) (twm_100.trans (by omega))) (analytic_tensor_entry.trans (by omega))
    have hw1 : (u ^ 3 + (A : ℚ[X]) * u * v ^ 2 + (B : ℚ[X]) * v ^ 3).coeff (3 * 4 ^ i) = 1 := by
      rw [coeff_add, coeff_add, coeff_pow_of_natDegree_le hu, hu1,
        coeff_eq_zero_of_natDegree_lt (twm_100.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (analytic_tensor_entry.trans_lt (by omega))]
      norm_num
    have h4v : (4 * v).natDegree ≤ 4 ^ i - 1 :=
      (natDegree_mul_le_of_le scaled_product_le_scaled_sq wed_100).trans (by omega)
    have h_loc_16772 : (4 * v).coeff (4 ^ i - 1) = 4 * 4 ^ i := by
      rw [coeff_ofNat_mul, hv1]
    rw [hD']
    refine ⟨nat_degree_sub_sub_add_le t1 (t2.trans (by omega)) (matrix_submodule_bound_combined.trans (by omega))
      (integral_base_of_positive_level.trans (by omega)), ?_, (natDegree_mul_le_of_le h4v hw).trans (by omega), ?_⟩
    · rw [coeff_add, coeff_sub, coeff_sub, coeff_pow_of_natDegree_le hu, hu1,
        coeff_eq_zero_of_natDegree_lt (t2.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (matrix_submodule_bound_combined.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (integral_base_of_positive_level.trans_lt (by omega))]
      norm_num
    · rw [show 4 * 4 ^ i - 1 = (4 ^ i - 1) + 3 * 4 ^ i by omega,
        coeff_mul_add_eq_of_natDegree_le h4v hw, h_loc_16772, hw1]
      ring

private def curve_coordinate_polynomial (A B : ℤ) (a b : ℕ) : ℚ[X] :=
  weierstrass_poly_pair A B b 0 * weierstrass_poly_pair A B a 1 - weierstrass_poly_pair A B b 1 * weierstrass_poly_pair A B a 0

private theorem collision_polynomial_degree_le (A B : ℤ) {a b : ℕ} (hab : a < b) :
    (curve_coordinate_polynomial A B a b).natDegree ≤ 2 * 4 ^ b := by
  obtain ⟨hua, -, hva, -⟩ := duplication_denominator_degree_and_coeff A B a
  obtain ⟨valuation_polynomial_data, -, hvb, -⟩ := duplication_denominator_degree_and_coeff A B b
  have hle : 4 ^ a ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hab.le
  exact (natDegree_sub_le_of_le (natDegree_mul_le_of_le valuation_polynomial_data hva)
    (natDegree_mul_le_of_le hvb hua)).trans (max_le (by omega) (by omega))

private theorem collision_polynomial_ne_zero (A B : ℤ) {a b : ℕ} (hab : a < b) :
    curve_coordinate_polynomial A B a b ≠ 0 := by
  obtain ⟨hua, h_arg_10681, hva, h_arg_624⟩ := duplication_denominator_degree_and_coeff A B a
  obtain ⟨valuation_polynomial_data, h_mem_441, hvb, h_loc_22682⟩ := duplication_denominator_degree_and_coeff A B b
  have ha : 1 ≤ 4 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have hb : 1 ≤ 4 ^ b := Nat.one_le_pow _ _ (by norm_num)
  have e : 4 ^ b + (4 ^ a - 1) = (4 ^ b - 1) + 4 ^ a := by omega
  intro h
  have hc := congrArg (fun p : ℚ[X] => p.coeff (4 ^ b + (4 ^ a - 1))) h
  simp only [curve_coordinate_polynomial, coeff_sub, coeff_zero] at hc
  rw [coeff_mul_add_eq_of_natDegree_le valuation_polynomial_data hva, e, coeff_mul_add_eq_of_natDegree_le hvb hua,
    h_mem_441, h_arg_624, h_loc_22682, h_arg_10681] at hc
  have hlt : (4 : ℚ) ^ a < 4 ^ b := pow_lt_pow_right₀ (by norm_num) hab
  linarith

private theorem collision_polynomial_vanishes (hD : weierstrass_polynomial_condition_11) {A B : ℤ} (hAB : weierstrass_invariant A B ≠ 0)
    {x y : ℚ} (h : (curve_of_invariants A B).toAffine.Nonsingular x y) {a b : ℕ}
    (hab : (2 ^ a) • (Affine.Point.some x y h : weierstrass_model A B) =
      (2 ^ b) • Affine.Point.some x y h) :
    (curve_coordinate_polynomial A B a b).eval x = 0 := by
  obtain ⟨s, -, hsa⟩ := exists_smul_iterate_x_rep hD hAB (Affine.Point.some x y h) a
  obtain ⟨t, ht, denominator_mul_height_le_prod⟩ := exists_smul_iterate_x_rep hD hAB (Affine.Point.some x y h) b
  rw [hab, denominator_mul_height_le_prod, Affine.Point.xRep_some] at hsa
  have h0 := congrFun hsa 0
  have h1 := congrFun hsa 1
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
  simp only [curve_coordinate_polynomial, eval_sub, eval_mul, eval_polynomial_pair]
  have hm : t * ((weierstrass_coordinate_map A B)^[b] ![x, 1] 0 * (weierstrass_coordinate_map A B)^[a] ![x, 1] 1 -
      (weierstrass_coordinate_map A B)^[b] ![x, 1] 1 * (weierstrass_coordinate_map A B)^[a] ![x, 1] 0) = 0 := by
    linear_combination (weierstrass_coordinate_map A B)^[a] ![x, 1] 1 * h0 - (weierstrass_coordinate_map A B)^[a] ![x, 1] 0 * h1
  exact (mul_eq_zero.mp hm).resolve_left ht

private theorem exists_repeated_doubling {G : Type*} [AddMonoid G] {P : G}
    (hP : IsOfFinAddOrder P) {N : ℕ} (hN : addOrderOf P ≤ N) :
    ∃ a b : ℕ, a < b ∧ b ≤ N ∧ (2 ^ a) • P = (2 ^ b) • P := by
  classical
  have hpos := hP.addOrderOf_pos
  have hc : ((Finset.range (addOrderOf P)).image (· • P)).card < (Finset.range (N + 1)).card :=
    calc ((Finset.range (addOrderOf P)).image (· • P)).card
        ≤ (Finset.range (addOrderOf P)).card := Finset.card_image_le
      _ < (Finset.range (N + 1)).card := by simp only [Finset.card_range]; omega
  have hf : Set.MapsTo (fun i : ℕ => (2 ^ i) • P) (Finset.range (N + 1) : Set ℕ)
      ((Finset.range (addOrderOf P)).image (· • P) : Set G) := by
    intro i _
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨2 ^ i % addOrderOf P, Nat.mod_lt _ hpos, mod_addOrderOf_nsmul ..⟩
  obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, by omega, he⟩
  · exact ⟨j, i, h, by omega, he.symm⟩

private def encode_affine_point {A B : ℤ} : weierstrass_model A B → Option (ℚ × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (0 ≤ y))

private theorem weierstrass_encoding_injective {A B : ℤ} :
    Function.Injective (encode_affine_point (A := A) (B := B)) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [encode_affine_point] at h
  · simp [encode_affine_point] at h
  · simp only [encode_affine_point, Option.some.injEq, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨rfl, hy⟩ := h
    obtain rfl : y₁ = y₂ := by
      rcases Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with e | e
      · exact e
      · have e' : y₁ = -y₂ := by simpa [Affine.negY, curve_of_invariants] using e
        rcases le_or_gt 0 y₂ with hy2 | hy2
        · have := hy.mpr hy2
          linarith
        · have := hy.mp (by linarith)
          linarith
    rfl

theorem weierstrass_mv_polynomial_condition : curve_condition_of_torsion_order_bound := by
  rintro hD ⟨N, hN⟩
  refine ⟨2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1, fun A B hAB s hs => ?_⟩
  classical
  set encard_bounded_polynomial_pairs_le := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun norm_bound_operator_action => norm_bound_operator_action.1 < norm_bound_operator_action.2)
  set xs : Finset ℚ := encard_bounded_polynomial_pairs_le.biUnion fun norm_bound_operator_action => (curve_coordinate_polynomial A B norm_bound_operator_action.1 norm_bound_operator_action.2).roots.toFinset
  have hmaps : Set.MapsTo encode_affine_point (s : Set (weierstrass_model A B))
      (insert none ((xs ×ˢ (Finset.univ : Finset Bool)).image some) :
        Finset (Option (ℚ × Bool))) := by
    intro P hP
    have h_loc_11712 := hs P hP
    obtain ⟨a, b, hab, h_le_3292, he⟩ := exists_repeated_doubling h_loc_11712 (hN A B hAB P h_loc_11712)
    rcases P with _ | ⟨x, y, h⟩
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_product.mpr
        ⟨Finset.mem_biUnion.mpr ⟨(a, b), ?_, ?_⟩, Finset.mem_univ _⟩))
      · simp only [encard_bounded_polynomial_pairs_le, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hab⟩
      · rw [Multiset.mem_toFinset, mem_roots (collision_polynomial_ne_zero A B hab)]
        exact collision_polynomial_vanishes hD hAB h he
  have hxs : xs.card ≤ (N + 1) * (N + 1) * (2 * 4 ^ N) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ norm_bound_operator_action ∈ encard_bounded_polynomial_pairs_le, (curve_coordinate_polynomial A B norm_bound_operator_action.1 norm_bound_operator_action.2).roots.toFinset.card
        ≤ ∑ _ab ∈ encard_bounded_polynomial_pairs_le, 2 * 4 ^ N := by
          refine Finset.sum_le_sum fun norm_bound_operator_action hab => ?_
          simp only [encard_bounded_polynomial_pairs_le, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
            ((collision_polynomial_degree_le A B hab.2).trans
              (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega)))))
      _ = encard_bounded_polynomial_pairs_le.card * (2 * 4 ^ N) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (N + 1) * (N + 1) * (2 * 4 ^ N) := by
          refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
          simp
  calc s.card ≤ (insert none ((xs ×ˢ (Finset.univ : Finset Bool)).image some) :
        Finset (Option (ℚ × Bool))).card :=
        Finset.card_le_card_of_injOn _ hmaps weierstrass_encoding_injective.injOn
    _ ≤ ((xs ×ˢ (Finset.univ : Finset Bool)).image some).card + 1 := Finset.card_insert_le _ _
    _ ≤ xs.card * 2 + 1 := by
        gcongr
        exact Finset.card_image_le.trans (by simp)
    _ ≤ 2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1 := by omega

end Corollaries_1
