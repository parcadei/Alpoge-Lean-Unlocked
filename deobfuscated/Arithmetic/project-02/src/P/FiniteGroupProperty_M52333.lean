import P.ModelLiftingPrinciples_M40020

namespace w_arith.PolynomialLinearAlgebra_1.Order

open Equiv

variable {d : ℕ}

private lemma compatible_lift_unique_1 {π : Perm (Fin d)} {φ φ' : MulAut (DirectionalValuationData d)} (h : CompatibleReductionLift π φ) (h' : CompatibleReductionLift π φ') :
    φ = φ' := by
  have : φ.toMonoidHom = φ'.toMonoidHom := PresentedGroup.ext fun i => (h i).trans (h' i).symm
  exact MulEquiv.ext fun g => DFunLike.congr_fun this g

private lemma compatible_reduction_lift_one : CompatibleReductionLift (1 : Perm (Fin d)) 1 := by
  intro p
  have : (Finset.univ.filter fun q => (1 : Perm (Fin d)) p < q ∧ (1 : Perm (Fin d))⁻¹ q < p) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun q _ h => lt_asymm h.1 (by simpa using h.2)
  rw [this]
  simp [card_le_of_derivative_lower_bound, exists_eventual_affine_exponent]

private lemma lt_of_swap_lt {a b x y : Fin d} (hab : (b : ℕ) = a + 1) (h : swap a b x < swap a b y)
    (eva_108 : ¬(x = b ∧ y = a)) : x < y := by
  rw [swap_apply_def, swap_apply_def] at h
  split_ifs at h <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

theorem finite_group_property_2 : local_condition_4 := by
  intro h_loc_16811 h_loc_20369 h_loc_10636 d
  have hex : ∀ π : Perm (Fin d), ∃ φ : MulAut (DirectionalValuationData d), CompatibleReductionLift π φ ∧ (∀ g, set_pow_induction_1 (φ g) = set_pow_induction_1 g) ∧
      ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
        φ (card_le_of_derivative_lower_bound P) = card_le_of_derivative_lower_bound (P.map π.toEmbedding) := by
    refine h_loc_10636 d _ ⟨1, compatible_reduction_lift_one, fun g => rfl, fun P _ => ?_⟩ ?_
    · have hP : P.map (1 : Perm (Fin d)).toEmbedding = P := by
        ext x
        simp only [Finset.mem_map_equiv]
        exact Iff.rfl
      rw [hP]
      rfl
    · rintro π a b hab hlt ⟨ψ, hψ, h_loc_18546, h_loc_15578⟩
      obtain ⟨φ, hφ⟩ := (h_loc_16811 d a b).1 hab
      refine ⟨φ * ψ, ((h_loc_16811 d a b).2 φ hφ).2 π ψ hlt hψ, fun g => ?_, fun P hP => ?_⟩
      · rw [MulAut.mul_apply, h_loc_20369 d a b φ hφ, h_loc_18546]
      · have h_lt_441 : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p := fun p hp q hq hqp => by
          refine lt_of_swap_lt hab (hP p hp q hq hqp) ?_
          rintro ⟨h1, h2⟩
          have e1 : q = π⁻¹ b := by rw [← h1]; simp
          have e2 : p = π⁻¹ a := by rw [← h2]; simp
          rw [e1, e2] at hqp
          exact lt_asymm hqp hlt
        have hba : b ∈ P.map π.toEmbedding → a ∈ P.map π.toEmbedding := by
          intro hb
          rw [Finset.mem_map_equiv] at hb ⊢
          by_contra ha
          have := hP _ hb _ ha hlt
          simp [Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
        rw [MulAut.mul_apply, h_loc_15578 P h_lt_441, ((h_loc_16811 d a b).2 φ hφ).1 _ hba, Finset.map_map]
        rfl
  choose lift hlift h_linIndep_17 h_arg_904 using hex
  refine ⟨lift, ?_, h_linIndep_17, h_arg_904⟩
  have key : ∀ π' : Perm (Fin d), ∀ π, perm_related π π' → ∀ ψ, CompatibleReductionLift π ψ → CompatibleReductionLift (π' * π) (lift π' * ψ) := by
    refine h_loc_10636 d (fun π' => ∀ π, perm_related π π' → ∀ ψ, CompatibleReductionLift π ψ → CompatibleReductionLift (π' * π) (lift π' * ψ)) ?_ ?_
    · intro π _ ψ hψ
      rw [compatible_lift_unique_1 (hlift 1) compatible_reduction_lift_one]
      simpa using hψ
    · rintro π' a b hab hlt IH π log_height_add_le_of_finrank_le ψ hψ
      obtain ⟨φ, hφ⟩ := (h_loc_16811 d a b).1 hab
      have h1 : lift (swap a b * π') = φ * lift π' :=
        compatible_lift_unique_1 (hlift _) (((h_loc_16811 d a b).2 φ hφ).2 π' _ hlt (hlift π'))
      have h_loc_4675 : perm_related π π' := fun p q hpq hinv => by
        refine lt_of_swap_lt hab (by simpa [Perm.mul_apply] using log_height_add_le_of_finrank_le p q hpq hinv) ?_
        rintro ⟨h1, h2⟩
        have e1 : π q = π'⁻¹ b := by rw [← h1]; simp
        have e2 : π p = π'⁻¹ a := by rw [← h2]; simp
        rw [e1, e2] at hinv
        exact lt_asymm hinv hlt
      have hlt' : (π' * π)⁻¹ a < (π' * π)⁻¹ b := by
        rcases lt_trichotomy ((π' * π)⁻¹ a) ((π' * π)⁻¹ b) with h | h | h
        · exact h
        · have := (π' * π)⁻¹.injective h
          rw [this] at hab
          omega
        · exfalso
          have := log_height_add_le_of_finrank_le _ _ h (by simpa [mul_inv_rev, Perm.mul_apply] using hlt)
          simp [mul_inv_rev, Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
      rw [h1, mul_assoc, mul_assoc]
      exact ((h_loc_16811 d a b).2 φ hφ).2 _ _ hlt' (IH π h_loc_4675 ψ hψ)
  intro π π' h
  exact compatible_lift_unique_1 (hlift _) (key π' π h (lift π) (hlift π))

end w_arith.PolynomialLinearAlgebra_1.Order
