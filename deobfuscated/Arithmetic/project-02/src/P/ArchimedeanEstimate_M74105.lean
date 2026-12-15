import P.ExistsJointModularModel_M34108

namespace w_arith.Flat.LieFactorIsomorphism

namespace archimedean_bound_4

private abbrev finite_family_of_curried_bounds {r : ℕ} (j : Fin 3) (e' k : ℕ) (he : e' < r ^ 2) (hk : k < r ^ 3 + 1) : AdmissiblePolynomialFamily r :=
  Sum.inl (j, false, ⟨e', he⟩, ⟨k, hk⟩)

private lemma weighted_degree_max_bound {r m δ y : ℕ} (j : Fin 3) (e' k : ℕ) (he : e' < r ^ 2) (hk : k < r ^ 3 + 1)
    (h1 : δ + 1 ≤ (e' + 1) * y) (h2 : y ≤ max m (δ + 1)) (h3 : k * y ≤ m)
    (h4 : r * max ((e' + 1) * y) (δ + 1 + m - k * y) ≤ r * min m 1 + (r + 2) * δ + m) :
    ∃ (f : AdmissiblePolynomialFamily r) (y : ℕ), f.valuation_comparison_of_linear_forms = j ∧ AuxiliarySizeBounds f m δ y ∧ r * local_log_height f m δ y ≤ r * min m 1 + (r + 2) * δ + m :=
  ⟨finite_family_of_curried_bounds j e' k he hk, y, rfl, ⟨rfl, h1, h2, h3⟩, h4⟩

private lemma mul_max_le_1 {r a b c : ℕ} (ha : r * a ≤ c) (hb : r * b ≤ c) : r * max a b ≤ c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

end archimedean_bound_4

open archimedean_bound_4 in
theorem archimedean_estimate_4 : archimedean_bound_4 := by
  intro r m δ j hr
  have rea_104 : 4 ≤ r ^ 2 := by nlinarith
  have h_le_4489 : r ^ 2 ≤ r ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h_loc_5812 : r ≤ r ^ 2 := by nlinarith
  by_cases hA : max (r ^ 2) (r * (δ + 1)) ≤ m
  ·
    have hm1 : r ^ 2 ≤ m := le_trans (le_max_left _ _) hA
    have par_101 : r * (δ + 1) ≤ m := le_trans (le_max_right _ _) hA
    have h_loc_24420 : 0 < r := by omega
    have hdm := Nat.div_add_mod m r
    have orbit_height := Nat.mod_lt m h_loc_24420
    set q := m / r
    set s := m % r
    have hq : δ + 1 ≤ q := by
      by_contra hc; push_neg at hc
      have : r * q ≤ r * δ := Nat.mul_le_mul_left r (by omega)
      nlinarith
    have stable_subspace_of_commuting_span : min m 1 = 1 := by rw [min_eq_right]; nlinarith
    refine weighted_degree_max_bound (y := q) j 0 r (by nlinarith) (by nlinarith) (by omega) ?_ ?_ ?_
    · exact le_trans (by nlinarith) (le_max_left _ _)
    · nlinarith
    · rw [stable_subspace_of_commuting_span]
      have hsub : δ + 1 + m - r * q = δ + 1 + s := by omega
      rw [hsub]
      apply mul_max_le_1
      · nlinarith
      · have : r * (δ + 1 + s) ≤ r * (δ + r) := Nat.mul_le_mul_left r (by omega)
        nlinarith
  by_cases hB : r ^ 2 ≤ δ
  ·
    push_neg at hA
    have h_loc_24420 : 0 < r := by omega
    have h_loc_14963 := Nat.div_add_mod (δ + r) r
    have h_loc_1957 := Nat.mod_lt (δ + r) h_loc_24420
    set y := (δ + r) / r
    have h_loc_23522 : r * y ≤ δ + r := by omega
    have h_le_7793 : δ + 1 ≤ r * y := by omega
    have hypos : 0 < y := by
      rcases Nat.eq_zero_or_pos y with h | h
      · rw [h] at h_le_7793; omega
      · exact h
    have h_lt_1267 : m < r * (δ + 1) := by
      rcases lt_max_iff.mp hA with h | h
      · nlinarith
      · exact h
    have hdm := Nat.div_add_mod m y
    have orbit_height := Nat.mod_lt m hypos
    set q := m / y
    set s := m % y
    have hk : q < r ^ 3 + 1 := by
      by_contra hc; push_neg at hc
      have h1 : r ^ 3 * y ≤ q * y := Nat.mul_le_mul_right y (by omega)
      have h2 : r * (δ + 1) ≤ r * (r * y) := Nat.mul_le_mul_left r h_le_7793
      have h3 : r * (r * y) = r ^ 2 * y := by ring
      have h4 : r ^ 2 * y ≤ r ^ 3 * y := Nat.mul_le_mul_right y h_le_4489
      have h5 : q * y ≤ m := by nlinarith
      omega
    refine weighted_degree_max_bound (y := y) j (r - 1) q (by omega) hk ?_ ?_ ?_ ?_
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]; exact h_le_7793
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith
    · nlinarith
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
      have hsub : δ + 1 + m - q * y = δ + 1 + s := by
        have : q * y + s = m := by rw [mul_comm]; exact hdm
        omega
      rw [hsub]
      apply mul_max_le_1
      · have h1 : r * (r * y) ≤ r * (δ + r) := Nat.mul_le_mul_left r h_loc_23522
        have h2 : r * (δ + r) = r * δ + r ^ 2 := by ring
        have h3 : (r + 2) * δ = r * δ + 2 * δ := by ring
        omega
      · have h1 : r * (δ + 1 + s) ≤ r * (δ + y) := Nat.mul_le_mul_left r (by omega)
        have h2 : r * (δ + y) = r * δ + r * y := by ring
        have h3 : (r + 2) * δ = r * δ + 2 * δ := by ring
        omega
  push_neg at hA hB
  have h_lt_614 : m < r ^ 3 + 1 := by
    rcases lt_max_iff.mp hA with h | h
    · omega
    · have : r * (δ + 1) ≤ r * r ^ 2 := Nat.mul_le_mul_left r (by omega)
      have : r * r ^ 2 = r ^ 3 := by ring
      omega
  rcases Nat.eq_zero_or_pos m with hm | hm
  ·
    subst hm
    refine ⟨Sum.inl (j, true, ⟨δ, hB⟩, ⟨1, by omega⟩), 1, rfl, ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · simp [AdmissiblePolynomialFamily.e]
    · simp
    · simp [AdmissiblePolynomialFamily.shift, AdmissiblePolynomialFamily.e, AdmissiblePolynomialFamily.k]
    · simp only [local_log_height, AdmissiblePolynomialFamily.shift, Sum.elim_inl, if_true]
      have h3 : (r + 2) * δ = r * δ + 2 * δ := by ring
      omega
  ·
    have stable_subspace_of_commuting_span : min m 1 = 1 := by rw [min_eq_right]; omega
    refine weighted_degree_max_bound (y := 1) j δ m hB h_lt_614 (by omega) (by simp) (by omega) ?_
    rw [stable_subspace_of_commuting_span]
    apply mul_max_le_1
    · nlinarith
    · have : δ + 1 + m - m * 1 = δ + 1 := by omega
      rw [this]; nlinarith

end w_arith.Flat.LieFactorIsomorphism
