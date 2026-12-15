module
public import P.PolynomialLiftingProperty_M44444

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.valuation_comparison_bound_2
open MvPolynomial w_arith.V.EffectiveForm_1

namespace is_specialization_condition

variable {κ : Type}

def exists_chart_for_parameter_fiber (H : MvPolynomial (Option κ) ℤ) : MvPolynomial κ ℤ :=
  ∑ m ∈ H.support, monomial (Finsupp.some m) (H.coeff m)

theorem aeval_div_coordinate {A : Type} [CommRing A] (z : κ → A) (H : MvPolynomial (Option κ) ℤ) :
    aeval (fun o => o.elim 1 z) H = aeval z (exists_chart_for_parameter_fiber H) := by
  conv_lhs => rw [H.as_sum]
  simp only [exists_chart_for_parameter_fiber, map_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [Finsupp.prod_option_index]
  · simp
  · intro o; simp
  · intro o a b; exact pow_add _ _ _

theorem degree_option_eq_add [Fintype κ] (m : Option κ →₀ ℕ) :
    Finsupp.degree m = m none + Finsupp.degree (Finsupp.some m) := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_option]
  simp [Finsupp.some_apply]

theorem some_injective_of_equal_degree [Fintype κ] (k : ℕ) {m₁ m₂ : Option κ →₀ ℕ} (h₁ : Finsupp.degree m₁ = k)
    (h₂ : Finsupp.degree m₂ = k) (h : Finsupp.some m₁ = Finsupp.some m₂) : m₁ = m₂ := by
  have e₁ := degree_option_eq_add m₁
  have e₂ := degree_option_eq_add m₂
  rw [h] at e₁
  have hn : m₁ none = m₂ none := by omega
  ext o
  cases o with
  | none => exact hn
  | some i => simpa [Finsupp.some_apply] using DFunLike.congr_fun h i

theorem degree_eq_of_mem_homogeneous_support {H : MvPolynomial (Option κ) ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {m : Option κ →₀ ℕ} (hm : m ∈ H.support) : Finsupp.degree m = k := by
  rw [Finsupp.degree_eq_weight_one]
  exact hH (mem_support_iff.mp hm)

theorem chart_coeff_some [Fintype κ] {H : MvPolynomial (Option κ) ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {m₀ : Option κ →₀ ℕ} (hm₀ : m₀ ∈ H.support) : (exists_chart_for_parameter_fiber H).coeff (Finsupp.some m₀) = H.coeff m₀ := by
  classical
  rw [exists_chart_for_parameter_fiber, coeff_sum, Finset.sum_eq_single m₀]
  · simp [coeff_monomial]
  · intro m hm eva_108
    rw [coeff_monomial, if_neg]
    intro h
    exact eva_108 (some_injective_of_equal_degree k (degree_eq_of_mem_homogeneous_support hH hm) (degree_eq_of_mem_homogeneous_support hH hm₀) h)
  · intro h
    exact absurd hm₀ h

theorem chart_support_subset [DecidableEq κ] (H : MvPolynomial (Option κ) ℤ) :
    (exists_chart_for_parameter_fiber H).support ⊆ H.support.image Finsupp.some := by
  intro m' hm'
  obtain ⟨m, hm, hm'⟩ := Finset.mem_biUnion.mp (support_sum hm')
  have h := support_monomial_subset hm'
  rw [Finset.mem_singleton] at h
  exact Finset.mem_image.mpr ⟨m, hm, h.symm⟩

theorem chart_total_degree_le [Fintype κ] (H : MvPolynomial (Option κ) ℤ) :
    (exists_chart_for_parameter_fiber H).totalDegree ≤ H.totalDegree := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun m' hm' => ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (chart_support_subset H hm')
  calc ((Finsupp.some m).sum fun _ e => e) = Finsupp.degree (Finsupp.some m) := rfl
    _ ≤ Finsupp.degree m := by rw [degree_option_eq_add m]; omega
    _ ≤ H.totalDegree := le_totalDegree hm

theorem card_support_le_of_homogeneous [Fintype κ] {H : MvPolynomial (Option κ) ℤ} {n : ℕ} (hd : H.totalDegree ≤ n) :
    H.support.card ≤ (n + 1) ^ (Fintype.card κ + 1) := by
  classical
  have key : ∀ m ∈ H.support, ∀ o, m o < n + 1 := fun m hm o =>
    Nat.lt_succ_of_le ((Finsupp.le_degree o m).trans ((le_totalDegree hm).trans hd))
  calc H.support.card ≤ (Fintype.piFinset fun _ : Option κ => Finset.range (n + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => ⇑m) ?_ ?_
        · intro m hm
          exact Fintype.mem_piFinset.mpr fun o => Finset.mem_range.mpr (key m hm o)
        · intro m₁ _ m₂ _ h
          exact DFunLike.coe_injective h
    _ = (n + 1) ^ (Fintype.card κ + 1) := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
          Fintype.card_option]

theorem chart_coeff_nat_abs_le [Fintype κ] {H : MvPolynomial (Option κ) ℤ} {k n : ℕ} (hH : H.IsHomogeneous k)
    (hc : ∀ m, (H.coeff m).natAbs ≤ n) :
    ∑ m ∈ (exists_chart_for_parameter_fiber H).support, ((exists_chart_for_parameter_fiber H).coeff m).natAbs ≤ H.support.card * n := by
  classical
  calc ∑ m ∈ (exists_chart_for_parameter_fiber H).support, ((exists_chart_for_parameter_fiber H).coeff m).natAbs
      ≤ ∑ m ∈ H.support.image Finsupp.some, ((exists_chart_for_parameter_fiber H).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset (chart_support_subset H)
    _ = ∑ m ∈ H.support, ((exists_chart_for_parameter_fiber H).coeff (Finsupp.some m)).natAbs :=
        Finset.sum_image fun m₁ h₁ m₂ h₂ h => some_injective_of_equal_degree k (degree_eq_of_mem_homogeneous_support hH h₁) (degree_eq_of_mem_homogeneous_support hH h₂) h
    _ = ∑ m ∈ H.support, (H.coeff m).natAbs :=
        Finset.sum_congr rfl fun m hm => by rw [chart_coeff_some hH hm]
    _ ≤ ∑ _m ∈ H.support, n := Finset.sum_le_sum fun m _ => hc m
    _ = H.support.card * n := by rw [Finset.sum_const, smul_eq_mul]

end is_specialization_condition

open is_specialization_condition in
public theorem polynomial_specialization_3 : is_specialization_condition := by
  unfold w_arith.AbelianHeights_1.GradedOperatorExpansion.valuation_comparison_bound_2.is_specialization_condition
  intro κ _ n k H h_ne_zero_173 hH hd hc
  classical
  have ten_101 : (n + 1) ^ (Fintype.card κ + 1) * (n + 1) = (n + 1) ^ (Fintype.card κ + 2) := by
    rw [← pow_succ]
  have hn : n ≤ (n + 1) ^ (Fintype.card κ + 2) :=
    calc n ≤ (n + 1) ^ 1 := by rw [pow_one]; omega
      _ ≤ (n + 1) ^ (Fintype.card κ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨exists_chart_for_parameter_fiber H, ?_, ?_, fun A _ z => aeval_div_coordinate z H⟩
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp h_ne_zero_173
    intro h0
    have h := chart_coeff_some hH (mem_support_iff.mpr hm)
    exact hm (by simpa [h0] using h.symm)
  · refine And.intro ((chart_total_degree_le H).trans (hd.trans hn)) ?_
    calc ∑ m ∈ (exists_chart_for_parameter_fiber H).support, ((exists_chart_for_parameter_fiber H).coeff m).natAbs ≤ H.support.card * n := chart_coeff_nat_abs_le hH hc
      _ ≤ (n + 1) ^ (Fintype.card κ + 1) * (n + 1) := Nat.mul_le_mul (card_support_le_of_homogeneous hd) (by omega)
      _ = (n + 1) ^ (Fintype.card κ + 2) := ten_101
      _ ≤ 2 ^ (n + 1) ^ (Fintype.card κ + 2) := (Nat.lt_two_pow_self (n := _)).le

end w_arith.AbelianHeights_1.GradedOperatorExpansion.valuation_comparison_bound_2
