module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section

namespace w_arith.Deduction_1.BinaryValues_1
namespace has_bounded_algebraic_relation.IntegralPolynomialRelations

open MvPolynomial
open scoped Polynomial

variable {K : Type*} [Field K]

theorem swap_coeff_coeff (p : K[X][X]) (j k : ℕ) :
    ((Polynomial.Bivariate.swap p).coeff j).coeff k = (p.coeff k).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, Polynomial.coeff_add, hf, hg]
    | monomial m r =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      by_cases hm : m = j <;> by_cases hn : n = k <;> simp [Polynomial.coeff_monomial, hm, hn]

theorem nat_degree_map_sub_const (c : K[X]) :
    (c.map Polynomial.C - Polynomial.C c).natDegree = c.natDegree := by
  rw [Polynomial.natDegree_sub_C,
    Polynomial.natDegree_map_eq_of_injective (Polynomial.C_injective) c]

theorem degree_le_of_difference_dvd {Φ : K[X][X]} {c : K[X]} {i : ℕ}
    (hi : Φ.coeff i = c) (hc : 0 < c.natDegree)
    (hdvd : Φ ∣ c.map Polynomial.C - Polynomial.C c) : c.natDegree ≤ Φ.natDegree := by
  classical
  set D : K[X][X] := c.map Polynomial.C - Polynomial.C c with hD
  obtain ⟨χ, hχ⟩ := hdvd
  have h_le_7129 : D.natDegree = c.natDegree := nat_degree_map_sub_const c
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hlc : c.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hc0
  have h_loc_12314 : D.leadingCoeff = Polynomial.C c.leadingCoeff := by
    rw [Polynomial.leadingCoeff, h_le_7129, hD, Polynomial.coeff_sub,
      Polynomial.coeff_C_of_ne_zero (Nat.pos_iff_ne_zero.mp hc), sub_zero, Polynomial.coeff_map]
    rfl
  have hD0 : D ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at h_le_7129; omega
  have h_loc_15195 : Polynomial.Bivariate.swap D = -D := by
    rw [hD, map_sub, Polynomial.Bivariate.swap_C, Polynomial.Bivariate.swap_map_C, neg_sub]
  have h_loc_3015 : Φ ≠ 0 := by rintro rfl; exact hD0 (by simpa using hχ)
  have h_le_4882 : χ ≠ 0 := by rintro rfl; exact hD0 (by simpa using hχ)
  have h_ne_zero_288 : Polynomial.Bivariate.swap Φ ≠ 0 := by
    simpa using (Polynomial.Bivariate.swap (R := K)).injective.ne h_loc_3015
  have h_ne_zero_661 : Polynomial.Bivariate.swap χ ≠ 0 := by
    simpa using (Polynomial.Bivariate.swap (R := K)).injective.ne h_le_4882
  have h_le_5945 : c.natDegree ≤ (Polynomial.Bivariate.swap Φ).natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    intro h
    have := congrArg (fun q : K[X] => q.coeff i) h
    simp only [swap_coeff_coeff, hi, Polynomial.coeff_zero] at this
    exact hlc this
  have height_bound_prod : Polynomial.Bivariate.swap D =
      Polynomial.Bivariate.swap Φ * Polynomial.Bivariate.swap χ := by
    rw [hχ, map_mul]
  have h_loc_10572 := congrArg Polynomial.natDegree height_bound_prod
  rw [Polynomial.natDegree_mul h_ne_zero_288 h_ne_zero_661, h_loc_15195, Polynomial.natDegree_neg, h_le_7129] at h_loc_10572
  have h_loc_7958 : (Polynomial.Bivariate.swap χ).natDegree = 0 := by omega
  set w := (Polynomial.Bivariate.swap χ).coeff 0 with hw
  have h_loc_14786 : Polynomial.Bivariate.swap χ = Polynomial.C w :=
    Polynomial.eq_C_of_natDegree_eq_zero h_loc_7958
  have hw0 : w ≠ 0 := by
    intro h; rw [h, map_zero] at h_loc_14786; exact h_ne_zero_661 h_loc_14786
  have h_loc_4574 := congrArg Polynomial.leadingCoeff height_bound_prod
  rw [h_loc_14786, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, h_loc_15195,
    Polynomial.leadingCoeff_neg, h_loc_12314] at h_loc_4574
  have h_loc_16253 : w.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree h_loc_4574
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_C,
      Polynomial.natDegree_mul (Polynomial.leadingCoeff_ne_zero.mpr h_ne_zero_288) hw0] at h1
    omega
  obtain ⟨e, he⟩ : ∃ e : K, w = Polynomial.C e := ⟨_, Polynomial.eq_C_of_natDegree_eq_zero h_loc_16253⟩
  have he0 : e ≠ 0 := by
    intro h; rw [h, map_zero] at he; exact hw0 he
  have h_loc_10935 : χ = Polynomial.C (Polynomial.C e) := by
    rw [← Polynomial.Bivariate.swap_swap_apply χ, h_loc_14786, he, Polynomial.Bivariate.swap_C_C]
  have hfin := congrArg Polynomial.natDegree hχ
  rw [h_loc_10935, Polynomial.natDegree_mul_C (by simpa using he0), h_le_7129] at hfin
  exact hfin.le

end has_bounded_algebraic_relation.IntegralPolynomialRelations

end w_arith.Deduction_1.BinaryValues_1
