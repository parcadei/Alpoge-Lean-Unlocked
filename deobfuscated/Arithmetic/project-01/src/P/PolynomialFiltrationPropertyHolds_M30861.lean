import P.WittCoordinateExponentBound_M85669

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.exists_symplectic_action_with_shift.Core (MonicPlaneModel)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

lemma PolynomialSubstitution_10.bounded_witt_combination (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) {p : ℕ} [Fact p.Prime] {m c N θ δ : ℕ}
    {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (u u₁ : WittVector p S) (hu : bounded_adjoin_representation p K (m + 1) w c u) (hu₁ : bounded_adjoin_representation p K (m + 1) w c u₁)
    (hδ : δ = 0 ∨ δ = 1) :
    ∀ j ≤ θ, u.coeff 0 ^ (N * p ^ m) * ((δ : S) * u₁.coeff 0 ^ p ^ m) ^ j ∈
      witt_evaluation_submodule p K (m + 1) w (((N + θ) * c : ℕ) : ℝ) := by
  intro j hj
  obtain ⟨hmono, -, hmul, -⟩ := special_linear p K (m + 1) η S w
  have h_loc_16223 := PolynomialSubstitution_10.pow_mem_witt_evaluation special_linear (m + 1) w (PolynomialSubstitution_10.constant_coefficient_power special_linear m c w hu) N
  have h_loc_18390 : (δ : S) ∈ witt_evaluation_submodule p K (m + 1) w 0 := by
    have := PolynomialSubstitution_10.int_cast_mem_witt_evaluation special_linear (K := K) m w δ
    simpa using this
  have hr := hmul _ _ _ _ h_loc_18390 (PolynomialSubstitution_10.constant_coefficient_power special_linear m c w hu₁)
  have hrj := PolynomialSubstitution_10.pow_mem_witt_evaluation special_linear (m + 1) w hr j
  rw [← pow_mul, mul_comm (p ^ m) N] at h_loc_16223
  refine hmono ?_ (hmul _ _ _ _ h_loc_16223 hrj)
  have : (j : ℝ) ≤ θ := by exact_mod_cast hj
  push_cast
  nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

theorem polynomial_filtration_property_holds : polynomial_growth_condition_16 := by
  intro special_linear hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 h_loc_4613 hu1 hei_109
    J blo_104
  classical
  obtain ⟨hΓ, hk, -, hT, hδ, ht, hxu, -, hlo_105, hUx, -⟩ := h_loc_4613
  obtain ⟨R, h_loc_23653, hR⟩ := hT
  have h_loc_15644 : δ = 0 ∨ δ = 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hεδ : ε = 0 ∨ δ = 0 := by
    rcases hδ with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hu0 : IsUnit (u.coeff 0) := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu1
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hx : ∀ l, IsUnit ((x l).coeff 0) := fun l => by
    obtain ⟨-, a', ha', -⟩ := hUx l
    have := congrArg (fun z => WittVector.constantCoeff z) ha'
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hu₁ : bounded_adjoin_representation p K (m + 1) w c u₁ := by
    obtain ⟨-, a', ha', h_arg_4404⟩ := hlo_105
    have : a' = u₁ := by
      calc a' = (u₁ * u) * a' := by rw [mul_comm u₁ u, hu1, one_mul]
        _ = u₁ := by rw [mul_assoc, ha', mul_one]
    rwa [← this]
  have hmono := (special_linear p K (m + 1) η S w).1
  set B := (θ + 1) * p ^ m with hB
  set lie_word_bound_condition := witt_lift_polynomial p m Q x u₁ e δ (B + 1) with hKC
  set F : Polynomial ℤ := (1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
    (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat) with h_loc_13165
  have hF : F.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, h_loc_13165]
    simp [Polynomial.eval_finset_sum, PolynomialSubstitution_10.sum_zero_pow_eq_one (Nat.succ_pos B)]
  have key := PolynomialSubstitution_10.witt_coordinate_exponent_bound (θ := θ) (N := N) (D := D) hSub hΓ Q e R hR x u' t u u₁
    hu1 hx hu0 ht hxu hεδ h_loc_15644
  have h_loc_16179 := PolynomialSubstitution_10.coefficient_eq_zero_of_index_le (Ideal.Quotient.eq.mp key) blo_104
  rw [coeff_sub, sub_eq_zero, coeff_C_mul] at h_loc_16179
  have hL := PolynomialSubstitution_10.witt_adjoin_polynomial_bound special_linear (by omega) w 𝔅 (((c + k + 2) ^ 5 : ℕ) : ℝ)
    (((N + θ) * c : ℕ) : ℝ) _ _ F hF lie_word_bound_condition J blo_104 hei_109
    (PolynomialSubstitution_10.bounded_witt_combination special_linear w u u₁ hlo_105.1 hu₁ h_loc_15644)
  have hW := PolynomialSubstitution_10.weight_filtration_substitution (b := B) (D := D) (θ := θ) h_loc_15644 R h_loc_23653 u u' t y J
    (lt_of_le_of_lt (PolynomialSubstitution_10.adjoint_span_bound_le_index hΓ J) blo_104)
  rw [h_loc_16179] at hL
  have hsplit : u.coeff 0 ^ (N * p ^ m) * lie_word_bound_condition.coeff J =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) * (PolynomialSubstitution_10.witt_atlas_of_coordinates p m B δ D R u u' fun l => (t l).coeff 0).coeff J -
        ((∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          (PolynomialSubstitution_10.witt_atlas_of_coordinates p m B δ D R u u' fun l => (t l).coeff 0).coeff J - u.coeff 0 ^ (N * p ^ m) * lie_word_bound_condition.coeff J) := by
    rw [Finset.prod_pow]; ring
  rw [hsplit]
  refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mul_mem_mul
    (Submodule.mem_span_singleton_self _) ((special_linear p K (m + 1) _ S _).1 ?_ hW))) (Submodule.mem_sup_right
      (mul_le_mul' le_rfl (hmono ?_) hL))
  · have h4 : 2 ^ 4 ≤ (k + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 2 * (k + 2) ≤ (k + 2) ^ 5 := by rw [pow_succ]; nlinarith
    exact_mod_cast (show k + θ + 1 ≤ (k + 2) ^ 5 by omega)
  · have h1 : k ≤ (c + k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
    have h2 : (N + θ) * c ≤ (c + k + 2) ^ 5 * (c + k + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (c + k + 2) ^ 5 + (N + θ) * c ≤ (c + k + 2) ^ 6 := by
      rw [show (c + k + 2) ^ 6 = (c + k + 2) ^ 5 * (c + k + 1) + (c + k + 2) ^ 5 by ring]; omega
    exact_mod_cast h3

end w_arith.FixedDegree_1
