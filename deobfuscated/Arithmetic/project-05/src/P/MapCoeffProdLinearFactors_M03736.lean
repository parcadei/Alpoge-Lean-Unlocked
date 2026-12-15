module
public import P.Bounded_M84184

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
open Polynomial

variable {L Γ₀ : Type} [Field L] [CharZero L] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)

theorem valuation_prod_linear_coeff_le_one {ι : Type} (s : Finset ι) (y : ι → L) (hy : ∀ i, v (y i) ≤ 1)
    (k : ℕ) : v ((∏ i ∈ s, (X - C (y i))).coeff k) ≤ 1 := by
  have key : (∏ i ∈ s, (X - C (y i))) =
      (∏ i ∈ s, (X - C (⟨y i, (v.mem_integer_iff _).2 (hy i)⟩ : v.integer))).map v.integer.subtype := by
    rw [Polynomial.map_prod]
    simp
  rw [key, Polynomial.coeff_map]
  exact (v.mem_integer_iff _).1 (SetLike.coe_mem _)

theorem map_coeff_prod_linear_factors {ι : Type} (s : Finset ι) (y : ι → L) (γ : L ≃ₐ[ℚ] L) (k : ℕ) :
    γ ((∏ i ∈ s, (X - C (y i))).coeff k) = (∏ i ∈ s, (X - C (γ (y i)))).coeff k := by
  have e : (∏ i ∈ s, (X - C (y i))).map (γ : L →+* L) = ∏ i ∈ s, (X - C (γ (y i))) := by
    rw [Polynomial.map_prod]
    simp
  rw [← e, Polynomial.coeff_map]
  rfl

theorem valuation_of_frobenius_congruence {P : L[X]} {θ : L} (hP : ∀ k, v (P.coeff k) < 1) (hθ : v θ ≤ 1) :
    v (P.eval θ) < 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine v.map_sum_lt one_ne_zero fun i _ => ?_
  rw [map_mul, map_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' hθ i)) (hP i)

theorem exists_product_coeff_valuation_witness {ι : Type} (s : Finset ι) (y : ι → L) (θ : L) (γ : L ≃ₐ[ℚ] L)
    (hy : ∀ i, v (y i) ≤ 1) (h_loc_14829 : ∀ i, v (γ (y i)) ≤ 1) (hθ : v θ ≤ 1) (house_zero_2 : ∃ i ∈ s, y i = θ)
    (hunit : ∀ i ∈ s, v (γ (y i) - θ) = 1) :
    ∃ k, v (γ ((∏ i ∈ s, (X - C (y i))).coeff k) - (∏ i ∈ s, (X - C (y i))).coeff k) = 1 := by
  by_contra eva_108
  push_neg at eva_108
  have hlt : ∀ k, v ((∏ i ∈ s, (X - C (γ (y i))) - ∏ i ∈ s, (X - C (y i))).coeff k) < 1 := by
    intro k
    rw [Polynomial.coeff_sub, ← map_coeff_prod_linear_factors]
    refine lt_of_le_of_ne ((v.map_sub _ _).trans (max_le ?_ ?_)) (eva_108 k)
    · rw [map_coeff_prod_linear_factors]
      exact valuation_prod_linear_coeff_le_one v s _ h_loc_14829 k
    · exact valuation_prod_linear_coeff_le_one v s y hy k
  have h1 := valuation_of_frobenius_congruence v hlt hθ
  have h2 : v ((∏ i ∈ s, (X - C (γ (y i))) - ∏ i ∈ s, (X - C (y i))).eval θ) = 1 := by
    obtain ⟨i₀, hi₀, hy₀⟩ := house_zero_2
    have hz : ∏ i ∈ s, (X - C (y i)).eval θ = 0 := Finset.prod_eq_zero hi₀ (by simp [hy₀])
    rw [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_prod, hz, sub_zero, map_prod]
    refine Finset.prod_eq_one fun i hi => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [show θ - γ (y i) = -(γ (y i) - θ) by ring, Valuation.map_neg]
    exact hunit i hi
  exact (ne_of_lt h1) h2

end w_arith.exists_symplectic_action_with_shift.Loc

open Polynomial w_arith.exists_symplectic_action_with_shift.Loc in
theorem w_arith.exists_symplectic_action_with_shift.Loc.local_number_field_polynomial_condition : w_arith.exists_symplectic_action_with_shift.Loc.exists_orbit_coeff_diff_valuation_one := by
  unfold w_arith.exists_symplectic_action_with_shift.Loc.exists_orbit_coeff_diff_valuation_one
  intro L _ _ w S H θ h_loc_3168 hint homogeneous_component_mem_move γ hγ
  refine exists_product_coeff_valuation_witness (w.valuation L) _ (fun h : H => (h : L ≃ₐ[ℚ] L) θ) θ γ
    (fun h => hint h) (fun h => ?_) ?_ ?_ (fun h _ => ?_)
  · simpa [AlgEquiv.mul_apply] using hint (γ * h)
  · simpa using hint 1
  · exact ⟨1, by simp, by simp⟩
  · have hS : γ * (h : L ≃ₐ[ℚ] L) ∉ S := fun hm => hγ ((Subgroup.mul_mem_cancel_right H h.2).1 (h_loc_3168 hm))
    simpa [AlgEquiv.mul_apply] using homogeneous_component_mem_move _ hS
