import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical
open Polynomial

section FixedPairDecomposition

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem one_le_order_of_mem_maximal_ideal (hM : intermediate_field_polynomial_condition_52) (hR : intermediate_field_polynomial_principle) (P : Place_1 k F) {a : F}
    (ha : a ∈ P.R) (ha0 : a ≠ 0) (hm : (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R) :
    1 ≤ P.valuation_pow_degree_le_of_total_degree_le a := by
  by_contra h
  have h0 : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le a := by
    unfold Place_1.valuation_pow_degree_le_of_total_degree_le
    simp only [ha, ↓reduceIte]
    exact Int.natCast_nonneg _
  have hinv : P.valuation_pow_degree_le_of_total_degree_le a⁻¹ = 0 := by rw [P.valuation_exponent_inv_3 hM ha0]; omega
  have hmem : a⁻¹ ∈ P.R := (hR k F P _).2 (Or.inr (by rw [hinv]))
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm
  exact hm (IsUnit.of_mul_eq_one (⟨a⁻¹, hmem⟩ : P.R) (Subtype.ext (by simp [ha0])))

private theorem mem_maximal_ideal_pow_valuation_index (hM : intermediate_field_polynomial_condition_52) (hR : intermediate_field_polynomial_principle) (P : Place_1 k F) {a : F}
    (ha : a ∈ P.R) (ha0 : a ≠ 0) :
    (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ P.valuation_index a := by
  have eva_108 : {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n}.Nonempty :=
    ⟨0, ha, by simp⟩
  have hbdd : BddAbove {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n} := by
    by_contra hb
    have hb' := hb
    rw [not_bddAbove_iff] at hb'
    obtain ⟨n, ⟨h', hn⟩, hn1⟩ := hb' 0
    have hm : (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R :=
      Ideal.pow_le_self (by omega) hn
    have h1 := one_le_order_of_mem_maximal_ideal hM hR P ha ha0 hm
    have h2 : P.valuation_index a = 0 := Nat.sSup_of_not_bddAbove hb
    unfold Place_1.valuation_pow_degree_le_of_total_degree_le at h1
    simp only [ha, ↓reduceIte, h2] at h1
    omega
  obtain ⟨_, h⟩ := Nat.sSup_mem eva_108 hbdd
  exact h

private theorem Place_1.exists_uniformizer (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hR : intermediate_field_polynomial_principle) (P : Place_1 k F) :
    ∃ π : F, P.valuation_pow_degree_le_of_total_degree_le π = 1 := by
  have hex : ∃ d : ℕ, ∃ a : F, a ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le a = d ∧ 1 ≤ d := by
    obtain ⟨x, hx⟩ : ∃ x : F, x ∉ P.R := by
      by_contra h
      push Not at h
      exact P.ne_top (eq_top_iff.2 fun x _ => h x)
    have hx0 : x ≠ 0 := fun h => hx (h ▸ P.R.zero_mem)
    have hi : x⁻¹ ∈ P.R := (P.R.mem_or_inv_mem x).resolve_left hx
    have hm : (⟨x⁻¹, hi⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hb' : x⁻¹ * (b : F) = 1 := congrArg Subtype.val hb
      rw [inv_mul_eq_one₀ hx0] at hb'
      exact hx (hb' ▸ b.2)
    have h1 := one_le_order_of_mem_maximal_ideal hM hR P hi (inv_ne_zero hx0) hm
    exact ⟨(P.valuation_pow_degree_le_of_total_degree_le x⁻¹).toNat, x⁻¹, inv_ne_zero hx0, by omega, by omega⟩
  by_contra hno
  push Not at hno
  obtain ⟨a, ha0, eventually_det_norm_controls_sum, exists_normalized_moment_derivative⟩ := Nat.find_spec hex
  have has_deriv_at_linear_mul_difference : 2 ≤ Nat.find hex := by
    rcases Nat.lt_or_ge (Nat.find hex) 2 with h | h
    · exact absurd (by rw [eventually_det_norm_controls_sum]; omega) (hno a)
    · exact h
  have stable_subspace_of_commuting_span : ∀ x : P.R, x ∈ IsLocalRing.maximalIdeal P.R → P.finrank_le_sum_local_contributions (Nat.find hex) (x : F) := by
    intro x hx
    by_cases hx0 : (x : F) = 0
    · exact Or.inl hx0
    have h1 := one_le_order_of_mem_maximal_ideal hM hR P x.2 hx0 hx
    have := Nat.find_min' hex ⟨(x : F), hx0, (Int.toNat_of_nonneg (by omega)).symm,
      by omega⟩
    exact Or.inr (by omega)
  have h_mem_925 : a ∈ P.R := (hR k F P a).2 (Or.inr (by omega))
  have polynomial_differentiation : (⟨a, h_mem_925⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ 2 := by
    have h := mem_maximal_ideal_pow_valuation_index hM hR P h_mem_925 ha0
    have hn : P.valuation_index a = Nat.find hex := by
      have : P.valuation_pow_degree_le_of_total_degree_le a = P.valuation_index a := by unfold Place_1.valuation_pow_degree_le_of_total_degree_le; simp only [h_mem_925, ↓reduceIte]
      omega
    rw [hn] at h
    exact Ideal.pow_le_pow_right has_deriv_at_linear_mul_difference h
  rw [pow_two] at polynomial_differentiation
  have key : ∀ y : P.R, y ∈ IsLocalRing.maximalIdeal P.R * IsLocalRing.maximalIdeal P.R →
      P.finrank_le_sum_local_contributions (2 * Nat.find hex) (y : F) := by
    intro y hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro x hx y hy
      have := P.place_bound_const_mul hM (stable_subspace_of_commuting_span x hx) (stable_subspace_of_commuting_span y hy)
      rw [two_mul]
      exact this
    · intro x y hx hy
      exact hA k F P _ _ _ hx hy
  rcases key _ polynomial_differentiation with h | h
  · exact ha0 h
  · simp only at h
    omega

private theorem not_mem_next_filtration_add (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (P : Place_1 k F) {r : ℤ} {a b : F}
    (ha0 : a ≠ 0) (ha : P.valuation_pow_degree_le_of_total_degree_le a = r) (hb : P.finrank_le_sum_local_contributions (r + 1) b) : ¬P.finrank_le_sum_local_contributions (r + 1) (a + b) := by
  intro h
  have h' : P.finrank_le_sum_local_contributions (r + 1) (a + b - b) := P.local_bound_sub hM hA h hb
  rw [add_sub_cancel_right] at h'
  rcases h' with h' | h'
  · exact ha0 h'
  · omega

end FixedPairDecomposition

private theorem charpoly_eq_prod_of_triangular_key {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (key : ι → ℕ ×ₗ ℕ) (hlo_102 : Function.Injective key)
    (h : ∀ i j, key j < key i → M i j = 0) : M.charpoly = ∏ i, (X - C (M i i)) := by
  let _ : LinearOrder ι := LinearOrder.lift' key hlo_102
  convert Matrix.charpoly_of_isUpperTriangular M (fun i j hij => h i j hij)

section Ext

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E]

variable (F) in
private abbrev place_indexed_space (S : Finset (Place_1 k E)) : Type := Σ Q : S, Fin (Q.1.exists_integral_tuple_nonvanishing F)

private theorem local_bound_algebra_map (h_loc_7541 : valuation_scaling_in_finite_extensions) {P : Place_1 k F} {Q : Place_1 k E} (hQ : Q.rank_preserving_evaluation_bound F = P)
    {n : ℤ} {d : F} (hd : P.finrank_le_sum_local_contributions n d) : Q.finrank_le_sum_local_contributions (Q.exists_integral_tuple_nonvanishing F * n) (algebraMap F E d) := by
  rcases hd with hd | hd
  · exact Or.inl (by simp [hd])
  by_cases has_matrix_derivative_at_ratio : d = 0
  · exact Or.inl (by simp [has_matrix_derivative_at_ratio])
  right
  rw [h_loc_7541 k F E Q d has_matrix_derivative_at_ratio, hQ]
  exact mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg _)

omit [IsCurveFunctionField k F] in
private theorem exists_place_adapted_family (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hR : intermediate_field_polynomial_principle) (hW : intermediate_polynomial_condition)
    (S : Finset (Place_1 k E)) :
    ∃ w : place_indexed_space F S → E, ∀ i, w i ≠ 0 ∧ i.1.1.valuation_pow_degree_le_of_total_degree_le (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.finrank_le_sum_local_contributions (Q.exists_integral_tuple_nonvanishing F) (w i) := by
  have h : ∀ i : place_indexed_space F S, ∃ g : E, g ≠ 0 ∧ i.1.1.valuation_pow_degree_le_of_total_degree_le g = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.finrank_le_sum_local_contributions (Q.exists_integral_tuple_nonvanishing F) g := by
    rintro ⟨⟨Q, h_lt_508⟩, j⟩
    obtain ⟨π, hπ⟩ := Q.exists_uniformizer hM hA hR
    have uniformizer_ne_zero_1 : π ≠ 0 := by
      intro h
      rw [h, Q.valuation_eq_exp_neg_order] at hπ
      omega
    obtain ⟨g, hg⟩ := hW k E S (fun Q' => if Q' = Q then π ^ (j : ℕ) else 0)
      (fun Q' => if Q' = Q then (j : ℤ) + 1 else (Q'.exists_integral_tuple_nonvanishing F : ℤ))
    have h_loc_7537 := hg Q h_lt_508
    simp only [↓reduceIte] at h_loc_7537
    have h_loc_11950 : Q.valuation_pow_degree_le_of_total_degree_le (π ^ (j : ℕ)) = (j : ℤ) := by rw [Q.valuation_exponent_pow hM uniformizer_ne_zero_1, hπ, mul_one]
    have hsplit : g = π ^ (j : ℕ) + (g - π ^ (j : ℕ)) := by ring
    have hnot := not_mem_next_filtration_add hM hA Q (pow_ne_zero _ uniformizer_ne_zero_1) h_loc_11950 h_loc_7537
    rw [← hsplit] at hnot
    have has_independent_restrictions : Q.finrank_le_sum_local_contributions (j : ℤ) g := by
      rw [hsplit]
      exact hA k E Q _ _ _ (Or.inr h_loc_11950.ge) (Q.place_order_antitone (by omega) h_loc_7537)
    have hg0 : g ≠ 0 := fun h0 => hnot (Or.inl h0)
    refine ⟨g, hg0, ?_, ?_⟩
    · rcases has_independent_restrictions with h0 | h0
      · exact absurd h0 hg0
      · have : ¬((j : ℤ) + 1 ≤ Q.valuation_pow_degree_le_of_total_degree_le g) := fun h1 => hnot (Or.inr h1)
        simp only
        omega
    · intro Q' hQ' eva_108
      have := hg Q' hQ'
      simp only [eva_108, ↓reduceIte, sub_zero] at this
      exact this
  choose w hw using h
  exact ⟨w, hw⟩

variable {P : Place_1 k F} {S : Finset (Place_1 k E)} {w : place_indexed_space F S → E}

omit [IsCurveFunctionField k F] in
private theorem place_vector_integral (hw : ∀ i, w i ≠ 0 ∧ i.1.1.valuation_pow_degree_le_of_total_degree_le (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.finrank_le_sum_local_contributions (Q.exists_integral_tuple_nonvanishing F) (w i)) (i : place_indexed_space F S) (Q : Place_1 k E)
    (hQ : Q ∈ S) : Q.finrank_le_sum_local_contributions 0 (w i) := by
  by_cases h : Q = i.1.1
  · subst h
    exact Or.inr (by rw [(hw i).2.1]; exact Int.natCast_nonneg _)
  · exact Q.place_order_antitone (Int.natCast_nonneg _) ((hw i).2.2 Q hQ h)

omit [IsCurveFunctionField k F] in
private theorem indexed_space_order_bound (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.valuation_pow_degree_le_of_total_degree_le (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.finrank_le_sum_local_contributions (Q.exists_integral_tuple_nonvanishing F) (w i))
    (c : place_indexed_space F S → k) (Q : S) (m : ℕ) (hm : m ≤ Q.1.exists_integral_tuple_nonvanishing F)
    (h : Q.1.finrank_le_sum_local_contributions m (∑ i, algebraMap k E (c i) * w i)) (j : Fin (Q.1.exists_integral_tuple_nonvanishing F)) (hj : (j : ℕ) < m) :
    c ⟨Q, j⟩ = 0 := by
  by_contra hc
  have hex : ∃ n : ℕ, ∃ hn : n < Q.1.exists_integral_tuple_nonvanishing F, c ⟨Q, ⟨n, hn⟩⟩ ≠ 0 ∧ n < m := ⟨j, j.2, hc, hj⟩
  obtain ⟨hnlt, uniform_point_valuation_bound, hnm⟩ := Nat.find_spec hex
  set n := Nat.find hex with h_arg_13580
  set i0 : place_indexed_space F S := ⟨Q, ⟨n, hnlt⟩⟩ with mul_vec_mem_kernel
  have h_mem_588 : Q.1.finrank_le_sum_local_contributions ((n : ℤ) + 1)
      (∑ i ∈ Finset.univ.erase i0, algebraMap k E (c i) * w i) := by
    apply Q.1.local_bound_sum hA
    intro i hi
    have hii : i ≠ i0 := Finset.ne_of_mem_erase hi
    obtain ⟨Q', j'⟩ := i
    by_cases hQ : Q' = Q
    · subst hQ
      by_cases hc' : c ⟨Q', j'⟩ = 0
      · rw [hc', map_zero, zero_mul]
        exact Or.inl rfl
      · have hj' : n < (j' : ℕ) := by
          have eva_108 : (j' : ℕ) ≠ n := fun h => hii (by rw [mul_vec_mem_kernel, show j' = ⟨n, hnlt⟩ from Fin.ext h])
          by_contra hlt
          have := Nat.find_min' hex ⟨j'.2, hc', by omega⟩
          omega
        right
        rw [Q'.1.valuation_mul_constant hM hC hc', (hw ⟨Q', j'⟩).2.1]
        simp only
        omega
    · have has_independent_restrictions := (hw ⟨Q', j'⟩).2.2 Q.1 Q.2 (fun h => hQ (Subtype.ext h.symm))
      have := Q.1.place_bound_const_mul hM (Q.1.constant_regular_at_place hC (c ⟨Q', j'⟩)) has_independent_restrictions
      rw [zero_add] at this
      exact Q.1.place_order_antitone (by omega) this
  have hlead : Q.1.valuation_pow_degree_le_of_total_degree_le (algebraMap k E (c i0) * w i0) = (n : ℤ) := by
    rw [Q.1.valuation_mul_constant hM hC uniform_point_valuation_bound, (hw i0).2.1]
  have h_le_3987 : Q.1.finrank_le_sum_local_contributions ((n : ℤ) + 1) (∑ i, algebraMap k E (c i) * w i) :=
    Q.1.place_order_antitone (by omega) h
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)] at h_le_3987
  exact not_mem_next_filtration_add hM hA Q.1
    (mul_ne_zero ((_root_.map_ne_zero _).2 uniform_point_valuation_bound) (hw i0).1) hlead h_mem_588 h_le_3987

private theorem local_bound_away_from_point (h_loc_7541 : valuation_scaling_in_finite_extensions) (hV : intermediate_polynomial_condition_4) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add)
    (hC : place_order_of_nonzero_constant_eq_zero) (hS : ∀ Q, Q.rank_preserving_evaluation_bound F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.valuation_pow_degree_le_of_total_degree_le (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.finrank_le_sum_local_contributions (Q.exists_integral_tuple_nonvanishing F) (w i))
    (b : place_indexed_space F S → F) (hb : ∀ i, P.finrank_le_sum_local_contributions 0 (b i)) (Q : S) (m : ℕ) (hm : m ≤ Q.1.exists_integral_tuple_nonvanishing F)
    (h : Q.1.finrank_le_sum_local_contributions m (∑ i, algebraMap F E (b i) * w i)) (j : Fin (Q.1.exists_integral_tuple_nonvanishing F)) (hj : (j : ℕ) < m) :
    P.val (b ⟨Q, j⟩) = 0 := by
  refine indexed_space_order_bound hM hA hC hw (fun i => P.val (b i)) Q m hm ?_ j hj
  have hsplit : ∑ i, algebraMap k E (P.val (b i)) * w i = ∑ i, algebraMap F E (b i) * w i -
      ∑ i, algebraMap F E (b i - algebraMap k F (P.val (b i))) * w i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
    ring
  rw [hsplit]
  refine Q.1.local_bound_sub hM hA h (Q.1.place_order_antitone (by omega : (m : ℤ) ≤ Q.1.exists_integral_tuple_nonvanishing F)
    (Q.1.local_bound_sum hA _ _ _ fun i _ => ?_))
  have h1 := local_bound_algebra_map h_loc_7541 ((hS Q.1).2 Q.2) (P.sub_residue_mem_next hV (hb i))
  have h2 := place_vector_integral hw i Q.1 Q.2
  have := Q.1.place_bound_const_mul hM h1 h2
  rwa [mul_one, add_zero] at this

private theorem exists_place_separating_family (h_loc_7541 : valuation_scaling_in_finite_extensions) (hV : intermediate_polynomial_condition_4) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add)
    (hC : place_order_of_nonzero_constant_eq_zero) (hS : ∀ Q, Q.rank_preserving_evaluation_bound F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.valuation_pow_degree_le_of_total_degree_le (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.finrank_le_sum_local_contributions (Q.exists_integral_tuple_nonvanishing F) (w i))
    {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (a : place_indexed_space F S → F)
    (ha : ∀ Q ∈ S, Q.finrank_le_sum_local_contributions 0 (∑ i, algebraMap F E (a i) * w i)) (i : place_indexed_space F S) :
    P.finrank_le_sum_local_contributions 0 (a i) := by
  by_contra hneg
  let g : place_indexed_space F S → ℤ := fun i => if a i = 0 then 0 else P.valuation_pow_degree_le_of_total_degree_le (a i)
  obtain ⟨i0, -, mul_vec_mem_kernel⟩ := Finset.exists_min_image Finset.univ g ⟨i, Finset.mem_univ i⟩
  have hai : a i ≠ 0 := fun h => hneg (Or.inl h)
  have hgi : g i < 0 := by
    simp only [g, hai, ↓reduceIte]
    exact lt_of_not_ge fun h => hneg (Or.inr h)
  have hr : g i0 < 0 := lt_of_le_of_lt (mul_vec_mem_kernel i (Finset.mem_univ _)) hgi
  have ha0 : a i0 ≠ 0 := by
    intro h
    simp [g, h] at hr
  have h_le_8294 : g i0 = P.valuation_pow_degree_le_of_total_degree_le (a i0) := by simp only [g, ha0, ↓reduceIte]
  have h_loc_8439 : z ≠ 0 := by
    intro h
    rw [h, P.valuation_eq_exp_neg_order] at hz
    omega
  set N := (-(g i0)).toNat with h_arg_2983
  have hN : (N : ℤ) = -(g i0) := Int.toNat_of_nonneg (by omega)
  let b : place_indexed_space F S → F := fun i => z ^ N * a i
  have hb : ∀ i, P.finrank_le_sum_local_contributions 0 (b i) := by
    intro i'
    by_cases h : a i' = 0
    · exact Or.inl (by simp [b, h])
    · right
      simp only [b]
      rw [hM k F P _ _ (pow_ne_zero _ h_loc_8439) h, P.valuation_exponent_pow hM h_loc_8439, hz]
      have := mul_vec_mem_kernel i' (Finset.mem_univ _)
      simp only [g, h, ↓reduceIte] at this
      omega
  have hsum : ∀ Q ∈ S, Q.finrank_le_sum_local_contributions (Q.exists_integral_tuple_nonvanishing F) (∑ i, algebraMap F E (b i) * w i) := by
    intro Q hQ
    have heq : ∑ i, algebraMap F E (b i) * w i =
        algebraMap F E (z ^ N) * ∑ i, algebraMap F E (a i) * w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [b, map_mul]
      ring
    rw [heq]
    have h_le_7404 : P.finrank_le_sum_local_contributions (N : ℤ) (z ^ N) := Or.inr (by rw [P.valuation_exponent_pow hM h_loc_8439, hz, mul_one])
    have h1 := local_bound_algebra_map h_loc_7541 ((hS Q).2 hQ) h_le_7404
    have := Q.place_bound_const_mul hM h1 (ha Q hQ)
    rw [add_zero] at this
    refine Q.place_order_antitone ?_ this
    have : (1 : ℤ) ≤ N := by omega
    nlinarith [Int.natCast_nonneg (Q.exists_integral_tuple_nonvanishing F)]
  have com_102 : P.val (b i0) = 0 :=
    local_bound_away_from_point h_loc_7541 hV hM hA hC hS hw b hb i0.1 (i0.1.1.exists_integral_tuple_nonvanishing F) le_rfl
      (hsum _ i0.1.2) i0.2 i0.2.2
  have h1 : P.finrank_le_sum_local_contributions 1 (b i0) := by
    have := P.sub_residue_mem_next hV (hb i0)
    rwa [com_102, map_zero, sub_zero] at this
  rcases h1 with h | h
  · exact ha0 (by simpa [b, pow_ne_zero _ h_loc_8439] using h)
  · simp only [b] at h
    rw [hM k F P _ _ (pow_ne_zero _ h_loc_8439) ha0, P.valuation_exponent_pow hM h_loc_8439, hz] at h
    omega

private theorem exists_family_with_prescribed_orders (h_loc_7541 : valuation_scaling_in_finite_extensions) (hV : intermediate_polynomial_condition_4) (hM : intermediate_field_polynomial_condition_52)
    (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (hS : ∀ Q, Q.rank_preserving_evaluation_bound F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.valuation_pow_degree_le_of_total_degree_le (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.finrank_le_sum_local_contributions (Q.exists_integral_tuple_nonvanishing F) (w i))
    {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : LinearIndependent F w := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i0
  by_contra eva_108
  have h_loc_8439 : z ≠ 0 := by
    intro h
    rw [h, P.valuation_eq_exp_neg_order] at hz
    omega
  let a : place_indexed_space F S → F := fun i => (g i0 * z)⁻¹ * g i
  have ha : ∀ Q ∈ S, Q.finrank_le_sum_local_contributions 0 (∑ i, algebraMap F E (a i) * w i) := by
    intro Q _
    left
    have heq : ∑ i, algebraMap F E (a i) * w i =
        algebraMap F E ((g i0 * z)⁻¹) * ∑ i, g i • w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a, map_mul, Algebra.smul_def]
      ring
    rw [heq, hg, mul_zero]
  have h := exists_place_separating_family h_loc_7541 hV hM hA hC hS hw hz a ha i0
  have hai : a i0 = z⁻¹ := by
    simp only [a]
    field_simp
  rw [hai] at h
  rcases h with h | h
  · exact inv_ne_zero h_loc_8439 h
  · rw [P.valuation_exponent_inv_3 hM h_loc_8439, hz] at h
    omega

private theorem exists_separating_valuation_basis (h_loc_7541 : valuation_scaling_in_finite_extensions) (hV : intermediate_polynomial_condition_4) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add)
    (hC : place_order_of_nonzero_constant_eq_zero) (hR : intermediate_field_polynomial_principle) (hS : ∀ Q, Q.rank_preserving_evaluation_bound F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.valuation_pow_degree_le_of_total_degree_le (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.finrank_le_sum_local_contributions (Q.exists_integral_tuple_nonvanishing F) (w i))
    {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (B : Module.Basis (place_indexed_space F S) F E) (hB : ∀ i, B i = w i)
    (f : E) (hf : ∀ Q ∈ S, Q.finrank_le_sum_local_contributions 0 f) :
    (∀ i, P.finrank_le_sum_local_contributions 0 ((LinearMap.mulLeft F f).charpoly.coeff i)) ∧
      ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
          C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i =
        ∏ Q ∈ S, (X - C (Q.val f)) ^ Q.exists_integral_tuple_nonvanishing F := by
  set A := LinearMap.toMatrix B B (LinearMap.mulLeft F f) with h_arg_14139
  have hχ : A.charpoly = (LinearMap.mulLeft F f).charpoly := LinearMap.charpoly_toMatrix _ B
  have hcol : ∀ j, f * w j = ∑ i, algebraMap F E (A i j) * w i := by
    intro j
    calc f * w j = ∑ i, B.repr (f * w j) i • B i := (B.sum_repr _).symm
      _ = ∑ i, algebraMap F E (A i j) * w i := by
        simp [A, hB, Algebra.smul_def, Algebra.leftMulMatrix_eq_repr_mul]
  have hAint : ∀ i j, P.finrank_le_sum_local_contributions 0 (A i j) := by
    intro i j
    refine exists_place_separating_family h_loc_7541 hV hM hA hC hS hw hz (fun i => A i j) (fun Q hQ => ?_) i
    rw [← hcol j]
    have := Q.place_bound_const_mul hM (hf Q hQ) (place_vector_integral hw j Q hQ)
    rwa [add_zero] at this
  let A' : Matrix (place_indexed_space F S) (place_indexed_space F S) P.R :=
    Matrix.of fun i j => ⟨A i j, (hR k F P _).2 (hAint i j)⟩
  have h_loc_18478 : A'.map P.R.subtype = A := by
    ext i j
    rfl
  let φ : P.R →+* k :=
    { toFun := fun x => P.val (x : F)
      map_one' := by simpa using P.constant_mem_and_eval hM hA hC hV 1
      map_mul' := fun x y => by
        show P.val ((x : F) * y) = P.val x * P.val y
        exact P.residue_congr_mul hM hA hC hV ((hR k F P x).1 x.2) ((hR k F P y).1 y.2)
      map_zero' := by simpa using P.constant_mem_and_eval hM hA hC hV 0
      map_add' := fun x y => by
        show P.val ((x : F) + y) = P.val x + P.val y
        exact P.has_value_at_add hM hA hC hV ((hR k F P x).1 x.2) ((hR k F P y).1 y.2) }
  have hcoeff : ∀ i, (LinearMap.mulLeft F f).charpoly.coeff i = ((A'.charpoly.coeff i : P.R) : F) := by
    intro i
    rw [← hχ, ← h_loc_18478, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  refine ⟨fun i => by rw [hcoeff]; exact (hR k F P _).1 (Subtype.mem _), ?_⟩
  have exists_weighted_homogeneous_monic_relation : (LinearMap.mulLeft F f).charpoly.natDegree = Fintype.card (place_indexed_space F S) := by
    rw [← hχ]
    exact Matrix.charpoly_natDegree_eq_dim A
  have h1 : ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
      C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i = (A'.map φ).charpoly := by
    rw [Matrix.charpoly_map]
    rw [Polynomial.as_sum_range_C_mul_X_pow' (A'.charpoly.map φ)
      (n := (LinearMap.mulLeft F f).charpoly.natDegree + 1) ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_map, hcoeff]
      rfl
    · calc (A'.charpoly.map φ).natDegree ≤ A'.charpoly.natDegree := natDegree_map_le
        _ = Fintype.card (place_indexed_space F S) := Matrix.charpoly_natDegree_eq_dim A'
        _ < _ := by omega
  have hentry : ∀ r i, (A'.map φ) r i = P.val (A r i) := fun r i => rfl
  have hoff : ∀ r i : place_indexed_space F S, r.1 ≠ i.1 → P.val (A r i) = 0 := by
    intro r i hri
    refine local_bound_away_from_point h_loc_7541 hV hM hA hC hS hw (fun r => A r i) (fun r => hAint r i) r.1
      (r.1.1.exists_integral_tuple_nonvanishing F) le_rfl ?_ r.2 r.2.2
    rw [← hcol i]
    have := r.1.1.place_bound_const_mul hM (hf r.1.1 r.1.2)
      ((hw i).2.2 r.1.1 r.1.2 (fun h => hri (Subtype.ext h)))
    rwa [zero_add] at this
  have h_loc_3813 : ∀ (Q : S) (l j : Fin (Q.1.exists_integral_tuple_nonvanishing F)), (j : ℕ) ≤ l →
      P.val (A ⟨Q, j⟩ ⟨Q, l⟩ - if j = l then algebraMap k F (Q.1.val f) else 0) = 0 := by
    intro Q l j hjl
    let c := Q.1.val f
    let i : place_indexed_space F S := ⟨Q, l⟩
    let b : place_indexed_space F S → F := fun r => A r i - if r = i then algebraMap k F c else 0
    have hb : ∀ r, P.finrank_le_sum_local_contributions 0 (b r) := fun r => by
      refine P.local_bound_sub hM hA (hAint r i) ?_
      split_ifs
      · exact P.constant_regular_at_place hC c
      · exact Or.inl rfl
    have hsum : ∑ r, algebraMap F E (b r) * w r = (f - algebraMap k E c) * w i := by
      simp only [b, map_sub, sub_mul, Finset.sum_sub_distrib, ← hcol i, apply_ite (algebraMap F E),
        map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← IsScalarTower.algebraMap_apply]
    have has_independent_restrictions : Q.1.finrank_le_sum_local_contributions ((l : ℕ) + 1 : ℕ) (∑ r, algebraMap F E (b r) * w r) := by
      rw [hsum]
      have h1 := Q.1.sub_residue_mem_next hV (hf Q.1 Q.2)
      have h2 : Q.1.finrank_le_sum_local_contributions ((l : ℕ) : ℤ) (w i) := Or.inr (hw i).2.1.ge
      have := Q.1.place_bound_const_mul hM h1 h2
      push_cast
      rwa [add_comm] at this
    have := local_bound_away_from_point h_loc_7541 hV hM hA hC hS hw b hb Q ((l : ℕ) + 1) l.2 has_independent_restrictions j
      (by omega)
    simpa [b, i, Sigma.mk.injEq] using this
  have hei_109 : ∀ (Q : S) (l j : Fin (Q.1.exists_integral_tuple_nonvanishing F)), (j : ℕ) < l → P.val (A ⟨Q, j⟩ ⟨Q, l⟩) = 0 := by
    intro Q l j hjl
    have := h_loc_3813 Q l j hjl.le
    have eva_108 : j ≠ l := fun h => by rw [h] at hjl; exact lt_irrefl _ hjl
    simpa [eva_108] using this
  have hdiag : ∀ i : place_indexed_space F S, P.val (A i i) = i.1.1.val f := by
    rintro ⟨Q, l⟩
    have h0 := h_loc_3813 Q l l le_rfl
    simp only [↓reduceIte] at h0
    have hsub : A ⟨Q, l⟩ ⟨Q, l⟩ = (A ⟨Q, l⟩ ⟨Q, l⟩ - algebraMap k F (Q.1.val f)) +
        algebraMap k F (Q.1.val f) := by ring
    rw [hsub, P.has_value_at_add hM hA hC hV (P.local_bound_sub hM hA (hAint _ _) (P.constant_regular_at_place hC _))
      (P.constant_regular_at_place hC _), h0, P.constant_mem_and_eval hM hA hC hV, zero_add]
  let key : place_indexed_space F S → ℕ ×ₗ ℕ := fun i => toLex ((S.equivFin i.1 : ℕ), (i.2 : ℕ))
  have hlo_102 : Function.Injective key := by
    rintro ⟨Q, j⟩ ⟨Q', j'⟩ h
    simp only [key, toLex_inj, Prod.mk.injEq] at h
    obtain rfl : Q = Q' := S.equivFin.injective (Fin.ext h.1)
    obtain rfl : j = j' := Fin.ext h.2
    rfl
  have h_loc_16003 : ∀ i r, key r < key i → (A'.map φ).transpose i r = 0 := by
    rintro ⟨Q, l⟩ ⟨Q', j⟩ hlt
    rw [Matrix.transpose_apply, hentry]
    by_cases hQ : Q' = Q
    · subst hQ
      apply hei_109
      simpa only [key, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, true_and, false_or] using hlt
    · exact hoff _ _ hQ
  rw [h1, ← Matrix.charpoly_transpose, charpoly_eq_prod_of_triangular_key _ key hlo_102 h_loc_16003]
  simp only [Matrix.transpose_apply, hentry, hdiag]
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Finset.prod_coe_sort S (fun Q => (X - C (Q.val f)) ^ Q.exists_integral_tuple_nonvanishing F)

end Ext

theorem intermediate_place_estimate_1 : valuation_basis_condition_7 := by
  intro hSR h_loc_7541 _ _ hV hM hA hC hR hW k F E _ _ _ _ _ _ _ _ _ _ P f hf
  obtain ⟨S, hS, hsum⟩ := hSR k F E P
  obtain ⟨z, hz⟩ := P.exists_uniformizer hM hA hR
  obtain ⟨w, hw⟩ := exists_place_adapted_family (F := F) hM hA hR hW S
  have hli := exists_family_with_prescribed_orders h_loc_7541 hV hM hA hC hS hw hz
  have hcard : Fintype.card (place_indexed_space F S) = Module.finrank F E := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort S (fun Q => Q.exists_integral_tuple_nonvanishing F)]
    exact hsum
  exact ⟨S, hS, exists_separating_valuation_basis h_loc_7541 hV hM hA hC hR hS hw hz
    (basisOfLinearIndependentOfCardEqFinrank' w hli hcard) (fun i => by simp) f
    (fun Q hQ => hf Q ((hS Q).2 hQ))⟩

end w_arith.IntermediateFieldIndependence_2
