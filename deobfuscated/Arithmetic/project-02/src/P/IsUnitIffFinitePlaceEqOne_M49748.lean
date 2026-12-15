import P.SubmoduleLimitModel_M79422
noncomputable section
namespace w_arith.EffectiveForm_1.IntegralPolynomialRelations_2
open MvPolynomial
open scoped Classical

theorem coefficient_product_eq_indicator_mul (a : ℂ) (i j : ℕ) : (C a * X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) ℂ) =
    monomial (Finsupp.single 0 i + Finsupp.single 1 j) a := by
  simp [X_pow_eq_monomial, C_mul_monomial]

theorem single_add_single_eq_iff (i j : ℕ) (s : Fin 2 →₀ ℕ) :
    Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j = s ↔ i = s 0 ∧ j = s 1 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨rfl, rfl⟩
    ext k; fin_cases k <;> simp

theorem coeff_truncated_bivariate (D : ℕ) (y : ℕ × ℕ → ℂ) (s : Fin 2 →₀ ℕ) :
    (cont_diff_and_polynomial_of_linear_generators D y).coeff s = if s 0 ≤ D ∧ s 1 ≤ D then y (s 0, s 1) else 0 := by
  simp only [cont_diff_and_polynomial_of_linear_generators, coeff_sum, coefficient_product_eq_indicator_mul, coeff_monomial, single_add_single_eq_iff]
  split_ifs with h
  · rw [Finset.sum_eq_single (s 0, s 1)]
    · simp
    · rintro ⟨i, j⟩ _ eva_108
      rw [if_neg]
      rintro ⟨rfl, rfl⟩; exact eva_108 rfl
    · intro hn; exfalso; apply hn
      simp only [Finset.mem_product, Finset.mem_range]; omega
  · apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hm
    simp only [Finset.mem_product, Finset.mem_range] at hm
    rw [if_neg]
    rintro ⟨rfl, rfl⟩; exact h ⟨by omega, by omega⟩

theorem linear_generator_polynomial_congr {D : ℕ} {y y' : ℕ × ℕ → ℂ} (h : ∀ i j, i ≤ D → j ≤ D → y (i, j) = y' (i, j)) :
    cont_diff_and_polynomial_of_linear_generators D y = cont_diff_and_polynomial_of_linear_generators D y' := by
  ext s; rw [coeff_truncated_bivariate, coeff_truncated_bivariate]; split_ifs with hs
  · exact h _ _ hs.1 hs.2
  · rfl

theorem conjugate_period_lattice_of_compatible_1 (s : Fin 2 →₀ ℕ) : Finsupp.equivFunOnFinite.symm ![s 0, s 1] = s := by
  ext k; fin_cases k <;> rfl

theorem polynomial_from_coefficients (p : MvPolynomial (Fin 2) ℂ) (D : ℕ) (h : ∀ j, p.degreeOf j ≤ D) :
    cont_diff_and_polynomial_of_linear_generators D (fun m => p.coeff (Finsupp.equivFunOnFinite.symm ![m.1, m.2])) = p := by
  ext s
  rw [coeff_truncated_bivariate]
  split_ifs with hs
  · simp only [conjugate_period_lattice_of_compatible_1]
  · symm
    by_contra eva_108
    have hmem : s ∈ p.support := mem_support_iff.2 eva_108
    apply hs
    exact ⟨(monomial_le_degreeOf 0 hmem).trans (h 0), (monomial_le_degreeOf 1 hmem).trans (h 1)⟩

theorem binary_total_degree_le_iff (p : MvPolynomial (Fin 2) ℂ) (n : ℕ) :
    p.totalDegree ≤ n ↔ ∀ s, p.coeff s ≠ 0 → s 0 + s 1 ≤ n := by
  rw [totalDegree, Finset.sup_le_iff]
  refine forall_congr' fun s => ?_
  rw [mem_support_iff, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem total_degree_le_twice (D : ℕ) (y : ℕ × ℕ → ℂ) : (cont_diff_and_polynomial_of_linear_generators D y).totalDegree ≤ 2 * D := by
  rw [binary_total_degree_le_iff]
  intro s hs
  rw [coeff_truncated_bivariate] at hs
  split_ifs at hs with h
  · omega
  · exact absurd rfl hs

theorem degree_of_bivariate_le (D : ℕ) (y : ℕ × ℕ → ℂ) (j : Fin 2) : (cont_diff_and_polynomial_of_linear_generators D y).degreeOf j ≤ D := by
  rw [degreeOf_le_iff]
  intro s hs
  rw [mem_support_iff, coeff_truncated_bivariate] at hs
  split_ifs at hs with h
  · fin_cases j
    · exact h.1
    · exact h.2
  · exact absurd rfl hs

theorem total_degree_le_iff_coeff_zero (D : ℕ) (y : ℕ × ℕ → ℂ) :
    (cont_diff_and_polynomial_of_linear_generators D y).totalDegree ≤ D ↔ ∀ i j : Fin (D + 1), D < (i : ℕ) + j → y (i, j) = 0 := by
  rw [binary_total_degree_le_iff]
  constructor
  · intro h i j hij
    by_contra eva_108
    let s : Fin 2 →₀ ℕ := Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (j : ℕ)
    have h0 : s 0 = i := by simp [s]
    have h1 : s 1 = j := by simp [s]
    have := h s (by
      rw [coeff_truncated_bivariate, h0, h1, if_pos ⟨by omega, by omega⟩]; exact eva_108)
    rw [h0, h1] at this
    omega
  · intro h s hs
    rw [coeff_truncated_bivariate] at hs
    split_ifs at hs with hb
    · by_contra hlt
      exact hs (h ⟨s 0, by omega⟩ ⟨s 1, by omega⟩ (by simp only; omega))
    · exact absurd rfl hs

theorem bivariate_eval_sum (D : ℕ) (y : ℕ × ℕ → ℂ) (a : Fin 2 → ℂ) :
    eval a (cont_diff_and_polynomial_of_linear_generators D y) = ∑ m ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1), y m * a 0 ^ m.1 * a 1 ^ m.2 := by
  simp [cont_diff_and_polynomial_of_linear_generators, map_sum]

def ext (D : ℕ) (u : Fin (D + 1) × Fin (D + 1) → ℂ) (m : ℕ × ℕ) : ℂ :=
  if m.1 ≤ D ∧ m.2 ≤ D then u (⟨m.1 % (D + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
    ⟨m.2 % (D + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) else 0

theorem exists_binary_polynomial_representation {D : ℕ} {a : MvPolynomial (Fin 2) ℂ} (h : a.totalDegree ≤ D) :
    ∃ u, a = cont_diff_and_polynomial_of_linear_generators D (ext D u) := by
  refine ⟨fun w => a.coeff (Finsupp.equivFunOnFinite.symm ![(w.1 : ℕ), w.2]), ?_⟩
  conv_lhs => rw [← polynomial_from_coefficients a D fun j => (degreeOf_le_totalDegree a j).trans h]
  apply linear_generator_polynomial_congr
  intro i j hi hj
  simp only [ext, if_pos (And.intro hi hj), Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj)]

theorem is_unit_iff_finite_place_eq_one (p : MvPolynomial (Fin 2) ℂ) : IsUnit p ↔ ∃ c : ℂ, c ≠ 0 ∧ p = C c := by
  rw [isUnit_iff_eq_C_of_isReduced]
  simp [isUnit_iff_ne_zero]

theorem eq_constant_of_eval_constant {p : MvPolynomial (Fin 2) ℂ} (h : ∀ t, eval t p = eval 0 p) : p = C (eval 0 p) :=
  MvPolynomial.funext fun t => by rw [h t, eval_C]

theorem exists_distinct_eval_iff_nonzero_nonunit (p : MvPolynomial (Fin 2) ℂ) :
    (∃ t, eval t p ≠ eval 0 p) ↔ p ≠ 0 ∧ ¬IsUnit p := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun h => by simp [h] at ht, fun h => ?_⟩
    obtain ⟨c, -, rfl⟩ := (is_unit_iff_finite_place_eq_one p).1 h
    simp at ht
  · rintro ⟨h0, hu⟩
    by_contra hc
    push Not at hc
    have he := eq_constant_of_eval_constant hc
    apply hu
    rw [is_unit_iff_finite_place_eq_one]
    refine ⟨eval 0 p, fun h => h0 ?_, he⟩
    rw [he, h, map_zero]

theorem exists_nonunit_chart_pair {D : ℕ} {p : MvPolynomial (Fin 2) ℂ} (hp : p.totalDegree ≤ D) :
    Irreducible p ↔ (∃ t, eval t p ≠ eval 0 p) ∧ ¬∃ u v : Fin (D + 1) × Fin (D + 1) → ℂ,
      (∃ t, eval t (cont_diff_and_polynomial_of_linear_generators D (ext D u)) ≠ eval 0 (cont_diff_and_polynomial_of_linear_generators D (ext D u))) ∧
      (∃ t, eval t (cont_diff_and_polynomial_of_linear_generators D (ext D v)) ≠ eval 0 (cont_diff_and_polynomial_of_linear_generators D (ext D v))) ∧
      ∀ t, eval t p = eval t (cont_diff_and_polynomial_of_linear_generators D (ext D u)) * eval t (cont_diff_and_polynomial_of_linear_generators D (ext D v)) := by
  constructor
  · intro hi
    refine ⟨(exists_distinct_eval_iff_nonzero_nonunit p).2 ⟨hi.ne_zero, hi.not_isUnit⟩, ?_⟩
    rintro ⟨u, v, hu, wed_100, he⟩
    have hm : p = cont_diff_and_polynomial_of_linear_generators D (ext D u) * cont_diff_and_polynomial_of_linear_generators D (ext D v) := MvPolynomial.funext fun t => by
      rw [he t, map_mul]
    rcases hi.isUnit_or_isUnit hm with h | h
    · exact ((exists_distinct_eval_iff_nonzero_nonunit _).1 hu).2 h
    · exact ((exists_distinct_eval_iff_nonzero_nonunit _).1 wed_100).2 h
  · rintro ⟨hc, hn⟩
    obtain ⟨h0, hu⟩ := (exists_distinct_eval_iff_nonzero_nonunit p).1 hc
    refine ⟨hu, fun a b hab => ?_⟩
    by_contra hab'
    push Not at hab'
    obtain ⟨ha, hb⟩ := hab'
    have ha0 : a ≠ 0 := fun h => h0 (by rw [hab, h, zero_mul])
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := fun h => h0 (by rw [hab, h, mul_zero])
    have hda : a.totalDegree ≤ D :=
      (totalDegree_le_of_dvd_of_isDomain (Dvd.intro b hab.symm) h0).trans hp
    have hdb : b.totalDegree ≤ D :=
      (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left a hab.symm) h0).trans hp
    obtain ⟨u, rfl⟩ := exists_binary_polynomial_representation hda
    obtain ⟨v, rfl⟩ := exists_binary_polynomial_representation hdb
    exact hn ⟨u, v, (exists_distinct_eval_iff_nonzero_nonunit _).2 ⟨ha0, ha⟩, (exists_distinct_eval_iff_nonzero_nonunit _).2 ⟨analytic_polynomial_condition_of_special_linear, hb⟩,
      fun t => by rw [hab, map_mul]⟩

end w_arith.EffectiveForm_1.IntegralPolynomialRelations_2
