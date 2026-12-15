module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.ExistsNormalizedIntegralCoordinates_M45269

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_valuation_condition
open MvPolynomial

variable (S : SmoothHomogeneousPresentation)

theorem integral_point_of_empty_chart (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E)
    (a : S.G.FieldValuedPoint S.E) :
    S.Integral O a := by
  classical
  have hx := HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep a
  obtain ⟨o, -, ho⟩ := hx.interior_of_base_change
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_max_image Finset.univ (fun l => O.valuation (a.1.rep l)) ⟨o, Finset.mem_univ _⟩
  have hm0 : a.1.rep m ≠ 0 := by
    intro h
    have := hm o (Finset.mem_univ _)
    rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact ho this
  refine (intermediate_polynomial_reduction.exists_normalized_integral_coordinates S O a).2 ⟨_, hx, m, hΛ m, hm0, fun l => ?_⟩
  refine (O.valuation_le_one_iff _).1 ?_
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hm0)]
  exact hm l (Finset.mem_univ _)

theorem residue_characteristic_subgroup_bound (h_loc_22470 : witt_subtraction_valuation_condition) (h_le_2234 : WittLiftSubtractionCompatibility) (h_loc_11661 : valuation_product_condition)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {O : ValuationSubring S.E} (hlo_168 : S.iterated_derivative_bound O) {p : ℕ} (hp : p.Prime)
    (h_loc_4461 : O.valuation (p : S.E) < 1) {H : AddSubgroup (S.G.FieldValuedPoint S.E)} (height_ratio_le : add_subgroup_condition H)
    {A : Set (S.G.FieldValuedPoint S.E)} {τ : S.E ≃ₐ[S.k] S.E} (h_loc_25075 : ramification_condition O 1 τ)
    (h_loc_3988 : ∀ b, b ∈ H ↔ S.arithmeticAction_1 τ b ∈ H) (hτ2 : ∀ u : S.G.FieldValuedPoint S.E, p ^ 2 • u = 0 → S.arithmeticAction_1 τ u = u)
    (h_loc_20386 : ∀ x ∈ A, S.arithmeticAction_1 τ x ∈ A) (h_loc_13670 : ∀ x ∈ A, IsOfFinAddOrder (S.arithmeticAction_1 τ x - x))
    (hsep : ∀ x ∈ A, ∀ x' ∈ A, ∀ u : S.G.FieldValuedPoint S.E, p • u = 0 → x' - x - u ∈ H → u ∈ H) :
    ∀ x ∈ A, S.arithmeticAction_1 τ x - x ∈ H := by
  classical
  obtain ⟨H', H₁, hH, hH₁, h_arg_1375⟩ := h_loc_22470 S O hlo_168
  obtain ⟨-, hL⟩ := h_le_2234 S O hlo_168
  have h_mem_711 : ∀ b ∈ H, S.arithmeticAction_1 τ b ∈ H := fun b hb => (h_loc_3988 b).1 hb
  have h2 : ∀ y, p ^ 2 • y ∈ H → S.arithmeticAction_1 τ y - y ∈ H := by
    intro y hy
    obtain ⟨h, hh, hph⟩ := height_ratio_le (p ^ 2) (pow_ne_zero 2 hp.ne_zero) _ hy
    have hfix := hτ2 (y - h) (by rw [smul_sub, hph, sub_self])
    have e : S.arithmeticAction_1 τ y - y = S.arithmeticAction_1 τ h - h := by
      rw [map_sub] at hfix
      rw [← sub_eq_zero] at hfix ⊢
      rw [← hfix]; abel
    rw [e]
    exact sub_mem (h_mem_711 h hh) hh
  have h_loc_21255 : ∀ j : ℕ, ∀ x ∈ A, (S.arithmeticAction_1 τ ^ j) x ∈ A := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih => intro x hx; rw [pow_succ, Module.End.mul_apply]; exact ih _ (h_loc_20386 x hx)
  intro x hx
  have hxi := integral_point_of_empty_chart S hΛ O x
  have hd : S.arithmeticAction_1 τ x - x ∈ H₁ :=
    (h_arg_1375 _ ((hH _).2 (intermediate_polynomial_reduction.integral_arithmetic_action S h_loc_25075 hxi)) x ((hH _).2 hxi)).2
      (intermediate_polynomial_reduction.arithmetic_action_congruent S h_loc_25075 hxi)
  obtain ⟨n, hnpos, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (h_loc_13670 x hx)
  obtain ⟨e, he⟩ := intermediate_polynomial_reduction.torsion_reduction_criterion S hp h_loc_4461 hL hH₁ hd hnpos.ne' hn
  by_contra hns
  obtain ⟨j, hj1, hj2⟩ :=
    intermediate_polynomial_reduction.prime_power_difference_mem h_loc_11661 H (S.arithmeticAction_1 τ) h_mem_711 hp h2
      (by rw [he]; exact zero_mem _) hns
  obtain ⟨h, hh, hph⟩ := height_ratio_le p hp.ne_zero _ hj2
  have hu : (S.arithmeticAction_1 τ ^ j) x - x - h ∈ H :=
    hsep x hx _ (h_loc_21255 j x hx) _ (by rw [smul_sub, hph, sub_self]) (by simpa using hh)
  exact hj1 (by simpa using add_mem hu hh)

end Corollaries_1.LogCotangent_1.nonarchimedean_valuation_condition
