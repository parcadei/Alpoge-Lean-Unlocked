module
public import P.Bounded_M84184

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
open Polynomial w_arith.exists_symplectic_action_with_shift.Core

theorem pow_card_lt_prod {α ι : Type} [LinearOrderedCommGroupWithZero α] {c : α} {f : ι → α} :
    ∀ s : Finset ι, s.Nonempty → (∀ i ∈ s, c < f i) → c ^ s.card < ∏ i ∈ s, f i := by
  intro s
  induction s using Finset.cons_induction with
  | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
  | cons a s ha ih =>
    intro _ h
    rw [Finset.prod_cons, Finset.card_cons, pow_succ']
    have h1 : c < f a := h a (Finset.mem_cons_self a s)
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      simpa using h1
    · exact mul_lt_mul'' h1 (ih hs fun i hi => h i (Finset.mem_cons_of_mem hi)) zero_le' zero_le'

theorem valuation_product_lower_bound {L ι : Type} [Field L] [NumberField L] [Fintype ι] (w : IntegralFieldRealization L) (θ : L)
    (σ : ι → L ≃ₐ[ℚ] L) (i₁ : ι) (hσ : σ i₁ = 1) (γ : L ≃ₐ[ℚ] L) (hθ : w.valuation L θ ≤ 1)
    (c : WithZero (Multiplicative ℤ)) (hc : ∀ i, c < w.valuation L (γ (σ i θ) - θ)) :
    ∃ k, c ^ Fintype.card ι < w.valuation L
      (γ ((∏ i, (X - Polynomial.C (σ i θ))).coeff k) - (∏ i, (X - Polynomial.C (σ i θ))).coeff k) := by
  by_contra szp_100
  push_neg at szp_100
  set F : L[X] := ∏ i, (X - Polynomial.C (σ i θ)) with hF
  have h_loc_11825 : F.eval θ = 0 := by
    rw [hF, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i₁) (by simp [hσ])
  have h_loc_7428 : (F.map (γ : L →+* L)).eval θ = ∏ i, (θ - γ (σ i θ)) := by
    simp [hF, Polynomial.map_prod, eval_prod]
  have hle : w.valuation L ((F.map (γ : L →+* L) - F).eval θ) ≤ c ^ Fintype.card ι := by
    rw [eval_eq_sum_range]
    refine Valuation.map_sum_le _ fun k _ => ?_
    rw [map_mul, map_pow, coeff_sub, coeff_map]
    calc w.valuation L ((γ : L →+* L) (F.coeff k) - F.coeff k) * w.valuation L θ ^ k
        ≤ c ^ Fintype.card ι * 1 := mul_le_mul' (szp_100 k) (pow_le_one' hθ k)
      _ = c ^ Fintype.card ι := mul_one _
  rw [eval_sub, h_loc_7428, h_loc_11825, sub_zero, map_prod] at hle
  have hlt : c ^ (Finset.univ : Finset ι).card < ∏ i, w.valuation L (θ - γ (σ i θ)) :=
    pow_card_lt_prod _ ⟨i₁, Finset.mem_univ _⟩ fun i _ => by rw [Valuation.map_sub_swap]; exact hc i
  rw [Finset.card_univ] at hlt
  exact absurd hle (not_le.mpr hlt)

end w_arith.exists_symplectic_action_with_shift.Loc

open Polynomial w_arith.exists_symplectic_action_with_shift.Loc in
theorem w_arith.exists_symplectic_action_with_shift.Loc.ten_variable_degree_induction : w_arith.exists_symplectic_action_with_shift.Loc.homogeneous_test_restricted_valuation_condition := by
  classical
  intro L _ _ w q C S H θ _ h_loc_3168 hint homogeneous_component_mem_move γ hγ
  have hc : ∀ h : H, w.valuation L ((q : L) ^ C) < w.valuation L (γ ((h : L ≃ₐ[ℚ] L) θ) - θ) := by
    intro h
    have hout : γ * (h : L ≃ₐ[ℚ] L) ∉ S := by
      intro hm
      apply hγ
      have := H.mul_mem (h_loc_3168 hm) (H.inv_mem h.2)
      simpa using this
    have := homogeneous_component_mem_move _ hout
    unfold domain_vector_condition at this
    rw [zpow_natCast, AlgEquiv.mul_apply] at this
    exact not_le.mp this
  obtain ⟨k, hk⟩ := valuation_product_lower_bound w θ (fun h : H => (h : L ≃ₐ[ℚ] L)) 1 rfl γ (hint 1) _ hc
  refine ⟨k, ?_⟩
  unfold domain_vector_condition
  have key : w.valuation L ((q : L) ^ ((Nat.card H * C : ℕ) : ℤ)) =
      w.valuation L ((q : L) ^ C) ^ Fintype.card H := by
    rw [zpow_natCast, Nat.card_eq_fintype_card, mul_comm, pow_mul, map_pow]
  try rw [← Nat.cast_mul]
  rw [key]
  exact not_le.mpr hk
