import P.FinitePlaceNatCastLeOne_M62437
import P.AbsoluteValueNormalizationHolds_M63822

noncomputable section

open NumberField Module Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
open DenseRationalPlaceSystem

namespace odd_degree_root_approximation

theorem reverse_prod_linear {ι : Type} (s : Finset ι) (α : ι → ℂ) (h : ∀ i, α i ≠ 0) :
    (∏ i ∈ s, (X - C (α i))).reverse = C (∏ i ∈ s, -α i) * ∏ i ∈ s, (X - C (α i)⁻¹) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using reverse_C (1 : ℂ)
  | insert a s ha ih =>
    have h₁ : (X - C (α a)).reverse = C (-α a) * (X - C (α a)⁻¹) := by
      have h₂ : (X : ℂ[X]).reverse = 1 := by simp [reverse]
      rw [sub_eq_add_neg, ← C_neg, reverse_add_C, h₂, mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ (h a)]
      simp [add_comm]
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, reverse_mul_of_domain, ih, h₁, C_mul]
    ring

theorem root_ne_zero_of_coeff_zero_ne_zero {f : ℤ[X]} (h₀ : f.coeff 0 ≠ 0) {x : ℂ} (hx : x ∈ f.rootSet ℂ) : x ≠ 0 := by
  rintro rfl
  have := (mem_rootSet.1 hx).2
  rw [← coeff_zero_eq_aeval_zero'] at this
  exact h₀ (by simpa using this)

theorem inv_mem_root_set_reverse {f : ℤ[X]} {x : ℂ} (hx : x ∈ f.rootSet ℂ) (h₀ : x ≠ 0) : x⁻¹ ∈ f.reverse.rootSet ℂ := by
  obtain ⟨hf, hx⟩ := mem_rootSet.1 hx
  refine mem_rootSet.2 ⟨fun h => hf (reverse_eq_zero.1 h), ?_⟩
  let _ := invertibleOfNonzero h₀
  rw [← invOf_eq_inv, aeval_def, eval₂_reverse_eq_zero_iff]
  exact hx

theorem reverse_degree_and_discr (hD : absolute_value_bound_condition_1) {f : ℤ[X]} (hm : f.Monic) (h₀ : f.coeff 0 ≠ 0) :
    f.reverse.natDegree = f.natDegree ∧ f.reverse.discr = f.discr := by
  have hinj : Function.Injective (algebraMap ℤ ℂ) := (algebraMap ℤ ℂ).injective_int
  obtain ⟨α, hα⟩ := monic_eq_prod_linear_of_splits (hm.map (algebraMap ℤ ℂ)) (IsAlgClosed.splits _) (hm.natDegree_map _)
  have eva_108 : ∀ i, α i ≠ 0 := fun i => root_ne_zero_of_coeff_zero_ne_zero h₀ <| mem_rootSet.2 ⟨hm.ne_zero, by
    rw [← eval_map_algebraMap, hα, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)⟩
  have hg : f.reverse.map (algebraMap ℤ ℂ) = C (∏ i, -α i) * ∏ i, (X - C (α i)⁻¹) := by
    rw [← reverse_prod_linear _ α eva_108, ← hα, reverse, reverse, reflect_map, hm.natDegree_map]
  have hl : algebraMap ℤ ℂ f.reverse.leadingCoeff = ∏ i, -α i := by
    rw [← leadingCoeff_map_of_injective hinj, hg, leadingCoeff_mul, leadingCoeff_C,
      (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _).leadingCoeff, mul_one]
  obtain ⟨exists_weighted_homogeneous_monic_relation, hdisc⟩ := hD ℤ ℂ f.reverse _ (fun i => (α i)⁻¹) (fun h => hm.ne_zero (reverse_eq_zero.1 h))
    (by rw [is_root_family, hl, hg])
  refine ⟨exists_weighted_homogeneous_monic_relation, hinj ?_⟩
  rw [hdisc, (hD ℤ ℂ f _ α hm.ne_zero (root_family_of_factorization hm hα)).2, hl, hm.leadingCoeff, map_one, one_pow, one_mul,
    ← absolute_value_normalization_holds_1.squared_vandermonde_formula, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have := eva_108 i
  have := eva_108 j
  field_simp
  ring

theorem size_reverse_le (f : ℤ[X]) : size f.reverse ≤ size f := by
  refine Nat.cast_le.2 (Finset.sup_le fun i hi => ?_)
  rw [Polynomial.mem_support_iff, coeff_reverse, ← Polynomial.mem_support_iff] at hi
  rw [coeff_reverse]
  exact Finset.le_sup (f := fun i => (f.coeff i).natAbs) hi

end odd_degree_root_approximation

theorem number_field_integral_polynomial_principle : number_field_integrality_condition_36 := by
  rintro hD hF d hd ⟨e, rfl⟩
  obtain ⟨B, hB, H⟩ := hF e (by omega)
  refine ⟨B ^ 2, fun M => ?_⟩
  obtain ⟨t, f, ht, hm, exists_weighted_homogeneous_monic_relation, h₀, hs, h₁, h₂, α, hα, β, hβ, h₃, h₄⟩ := H (B * |M|)
  obtain ⟨hgd, hdisc⟩ := odd_degree_root_approximation.reverse_degree_and_discr hD hm h₀
  have hα₀ := odd_degree_root_approximation.root_ne_zero_of_coeff_zero_ne_zero h₀ hα
  have hβ₀ := odd_degree_root_approximation.root_ne_zero_of_coeff_zero_ne_zero h₀ hβ
  have hB₀ : 0 < B := by linarith
  have ha := norm_pos_iff.2 hα₀
  have hb := norm_pos_iff.2 hβ₀
  refine ⟨f.reverse, hgd.trans exists_weighted_homogeneous_monic_relation, ?_, α⁻¹, odd_degree_root_approximation.inv_mem_root_set_reverse hα hα₀, β⁻¹,
    odd_degree_root_approximation.inv_mem_root_set_reverse hβ hβ₀, 0, ?_, ?_, ?_, ?_⟩
  · rw [hdisc]
    exact (le_abs_self M).trans (le_of_mul_le_mul_left (ht.trans h₁) hB₀)
  · rw [← coeff_zero_eq_aeval_zero', coeff_zero_reverse, hm.leadingCoeff]
    simp
  · have h₅ : 2 * ‖α‖⁻¹ ≤ ‖β‖⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ ha hb, one_mul]
      exact h₄
    have h₆ := norm_sub_norm_le β⁻¹ α⁻¹
    rw [norm_sub_rev, norm_inv, norm_inv] at h₆
    rw [Rat.cast_zero, sub_zero, norm_inv]
    linarith
  · rw [hdisc, Rat.den_zero, Nat.cast_one, mul_one, sq, mul_assoc]
    exact (odd_degree_root_approximation.size_reverse_le f).trans (hs.trans (mul_le_mul_of_nonneg_left h₁ hB₀.le))
  · rw [hdisc, Rat.den_zero, Nat.cast_one, one_pow, mul_one, Rat.cast_zero, sub_zero, norm_inv,
      inv_mul_le_iff₀ ha]
    calc _ ≤ B * t := h₂
      _ ≤ B * (B * ‖α‖) := mul_le_mul_of_nonneg_left h₃ hB₀.le
      _ = _ := by ring

end w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
