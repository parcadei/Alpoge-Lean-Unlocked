import P.ReducedPeriodMatrix_M04187
import P.ResidueCongrMul_M48751

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial NumberField Module Matrix w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.translated_modular_norm
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)
open AbcStatement_1 (ht)
open Fintype (card)

namespace integrality_reduction

theorem exists_bounded_nested_representation {σ : Type} {g X : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : Bounded_1 g P) :
    projective_point_field_condition X g P :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_left hX g)⟩

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem height_polynomial_bound_mono {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : height_polynomial_bound g q)
    (hg : g ≤ g') : height_polynomial_bound g' q :=
  ⟨h.1.trans hg, fun k => effective_form_bound_mono (h.2 k) hg⟩

theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional_1 e t) (he : e ≤ e') :
    Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hb he, hz⟩

theorem polynomial_size_bounds_mono_4 {γ σ : Type} [Fintype γ] {s r : ℕ} {𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g g' : ℕ} (h : 𝒮.Pol_100 ρ g) (hg : g ≤ g') : 𝒮.Pol_100 ρ g' :=
  ⟨h.1.trans hg, height_polynomial_bound_mono h.2.1 hg, height_polynomial_bound_mono h.2.2.1 hg,
    fun l => height_polynomial_bound_mono (h.2.2.2.1 l) hg, fun i => effective_form_bound_mono (h.2.2.2.2 i) hg⟩

theorem polynomial_size_bounds_of_zero {γ σ : Type} [Fintype γ] {s r : ℕ} {𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g : ℕ} (h : 𝒮.Pol_100 0 g) (hρ : ∀ i, Bounded_1 g (ρ i)) : 𝒮.Pol_100 ρ g :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hρ⟩

theorem coefficient_height_rename_1 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    coefficient_height (rename E P) = coefficient_height P := by
  classical
  unfold coefficient_height
  rw [support_rename_of_injective E.injective, Finset.sum_image]
  · exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ E.injective]
  · intro a _ b _ h
    exact Finsupp.mapDomain_injective E.injective h

theorem projective_point_condition_rename {σ τ : Type} (E : σ ≃ τ) {X b : ℕ} {P : MvPolynomial σ ℤ} (h : projective_point_field_condition X b P) :
    projective_point_field_condition X b (rename E P) := by
  refine ⟨?_, (coefficient_height_rename_1 E P).le.trans h.2⟩
  rw [← renameEquiv_apply ℤ E, totalDegree_renameEquiv]
  exact h.1

theorem reduced_period_matrix_monotone {F ι : Type} [Field F] {s r : ℕ} {x : ι → F} {A : Matrix (Fin s) ι F}
    {ν : Matrix (Fin r) ι F} {q q' : F → Prop} (h : Med_100 x A ν q) (hq : ∀ t, q t → q' t) : Med_100 x A ν q' := by
  obtain ⟨B, hB, wed_100⟩ := h
  exact ⟨B, hB, fun b y hy l => hq _ (wed_100 b y hy l)⟩

theorem matrix_exp_bound_mono {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] {s : ℕ} {x : σ ⊕ ι → F}
    {V : Matrix σ (σ ⊕ ι) F} {A : Matrix (Fin s) (σ ⊕ ι) F} {Λ Λ' : ℝ} (h : matrix_point_bound x V A Λ) (hΛ : Λ ≤ Λ') :
    matrix_point_bound x V A Λ' := by
  obtain ⟨r, Γ, m, h1, h2, h3, h4, h5⟩ := h
  exact ⟨r, Γ, m, h1, h2, h3.trans hΛ, h4,
    fun w => reduced_period_matrix_monotone (h5 w) fun t ht => ht.trans (Real.exp_le_exp.2 hΛ)⟩

theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem two_pow_add_two_le (n : ℕ) : 2 ^ n + 2 ≤ 2 ^ (n + 2) := by
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
  have := Nat.one_le_two_pow (n := n)
  omega

theorem two_add_sq_le_two_pow (g : ℕ) : 2 + g ^ 2 ≤ 2 ^ (2 * g + 2) := by
  have h1 : g ^ 2 ≤ 2 ^ (2 * g) := by
    calc g ^ 2 ≤ (2 ^ g) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
      _ = 2 ^ (2 * g) := by rw [← pow_mul, mul_comm]
  have h2 := Nat.one_le_two_pow (n := 2 * g)
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
  omega

theorem degree_product_le_two_pow {n g Q S : ℕ} (hn : n ≤ Q) (hg : g ≤ Q) (h_lt_508 : 8 * Q + 14 ≤ S) :
    3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) ≤ 2 ^ S := by
  calc 3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2))
      ≤ 2 ^ 2 * (2 ^ (n + 2)) ^ 5 * (2 ^ n * 2 ^ (2 * g + 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (two_pow_add_two_le n) 5))
          (Nat.mul_le_mul le_rfl (two_add_sq_le_two_pow g))
    _ = 2 ^ (2 + (n + 2) * 5 + (n + (2 * g + 2))) := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem log_height_sum_bound {n g Q S X : ℕ} (hX : 2 ≤ X) (hn : n ≤ Q) (hg : g ≤ Q) (h_lt_508 : 8 * Q + 14 ≤ S) {γ : Type}
    [Fintype γ] (hγ : card γ ≤ g) (h : γ → ℝ) (hh : ∀ k, h k ≤ g * Real.log X) :
    3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (1 + ∑ k, h k)) ≤ 2 ^ S * Real.log X := by
  have exh_100 : (1 : ℝ) / 2 ≤ Real.log X :=
    (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hsum : ∑ k, h k ≤ g * (g * Real.log X) := by
    calc ∑ k, h k ≤ ∑ _k : γ, (g * Real.log X) := Finset.sum_le_sum fun k _ => hh k
      _ = card γ * (g * Real.log X) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * Real.log X) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by positivity)
  have h1 : 1 + ∑ k, h k ≤ ((2 + g ^ 2 : ℕ) : ℝ) * Real.log X := by push_cast; nlinarith
  have log_height_nat_cast_le_finrank_mul : ((3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by
    exact_mod_cast degree_product_le_two_pow hn hg h_lt_508
  calc 3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (1 + ∑ k, h k))
      ≤ 3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (((2 + g ^ 2 : ℕ) : ℝ) * Real.log X)) := by gcongr
    _ = ((3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) : ℕ) : ℝ) * Real.log X := by push_cast; ring
    _ ≤ ((2 ^ S : ℕ) : ℝ) * Real.log X := by gcongr
    _ = 2 ^ S * Real.log X := by push_cast; ring

theorem size_le_of_genus_bound (hF : siegel_generator_iteration_bounds) (a L : ℕ) :
    (power_growth_bound ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L + submodule_dimension_bound_of_span a 1 + 2 * submodule_dimension_bound_of_span a 2)) ≤
      size (L + submodule_dimension_bound_of_span a 1 + 3 * submodule_dimension_bound_of_span a 2) := by
  have h0 := (hF ((a + 1) ^ (a + 1))).2.1 (9 ^ 5) (size (L + submodule_dimension_bound_of_span a 1 + 2 * submodule_dimension_bound_of_span a 2))
  refine h0.trans ?_
  clear h0
  generalize hi : 9 ^ 5 = i
  have hi' : i = 59049 := by rw [← hi]; norm_num
  subst hi'
  generalize hM : L + submodule_dimension_bound_of_span a 1 + 2 * submodule_dimension_bound_of_span a 2 = M
  have nor_101 : submodule_dimension_bound_of_span a 2 = 1000000 * ((a + 1) * (a + 1)) := by simp only [submodule_dimension_bound_of_span]; ring
  have hL2 : L + submodule_dimension_bound_of_span a 1 + 3 * submodule_dimension_bound_of_span a 2 = M + submodule_dimension_bound_of_span a 2 := by omega
  rw [hL2]
  generalize hb : a + 1 = b at nor_101 ⊢
  generalize hB : b * b = B at nor_101
  have hb1 : 1 ≤ b := by omega
  have hB1 : 1 ≤ B := by rw [← hB]; exact Nat.mul_pos hb1 hb1
  have h_ne_zero_1195 : b ^ b ≤ 2 ^ B := by
    calc b ^ b ≤ (2 ^ b) ^ b := Nat.pow_le_pow_left Nat.lt_two_pow_self.le b
      _ = 2 ^ B := by rw [← pow_mul, hB]
  have h_le_2943 : B + 1 ≤ 2 ^ M := by
    have h4 : B + 1 ≤ M := by omega
    exact h4.trans (Nat.lt_two_pow_self (n := M)).le
  have hsize : b ^ b + 2 ≤ size M := by
    have h2 : 2 ^ B + 2 ≤ 2 ^ (B + 1) := by
      have h5 : 2 ^ 1 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB1
      rw [pow_succ]; rw [pow_one] at h5; omega
    exact (Nat.add_le_add_right h_ne_zero_1195 2).trans (h2.trans (Nat.pow_le_pow_right (by norm_num) h_le_2943))
  have hsum : b ^ b + size M + 2 ≤ 2 ^ 2 ^ (M + 1) := by
    have h3 : 2 ^ 2 ^ (M + 1) = size M * size M := by
      unfold size; rw [pow_succ, pow_mul, sq]
    rw [h3]
    have := two_le_twice_floor_exp_add_one M
    nlinarith
  have hE : (b ^ b + 11) ^ (2 * 59049) ≤ 2 ^ ((B + 4) * (2 * 59049)) := by
    have abv_100 : b ^ b + 11 ≤ 2 ^ (B + 4) := by
      rw [pow_add, show (2 : ℕ) ^ 4 = 16 by norm_num]
      have := Nat.one_le_two_pow (n := B)
      omega
    exact (Nat.pow_le_pow_left abv_100 _).trans (by rw [← pow_mul])
  unfold size
  calc (b ^ b + 2 ^ 2 ^ M + 2) ^ (b ^ b + 11) ^ (2 * 59049)
      ≤ (2 ^ 2 ^ (M + 1)) ^ 2 ^ ((B + 4) * (2 * 59049)) :=
        (Nat.pow_le_pow_left hsum _).trans (Nat.pow_le_pow_right (by positivity) hE)
    _ = 2 ^ 2 ^ (M + 1 + (B + 4) * (2 * 59049)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 2 ^ (M + submodule_dimension_bound_of_span a 2) := by
        refine Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) ?_)
        rw [nor_101]
        omega

theorem sum_sq_window_le (a : ℕ) : submodule_dimension_bound_of_span a 1 + 3 * submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 3 + 2 ≤ submodule_dimension_bound_of_span a 4 ∧ 1 ≤ submodule_dimension_bound_of_span a 1 := by
  have h1 : 1000 ≤ submodule_dimension_bound_of_span a 1 := by simp only [submodule_dimension_bound_of_span, pow_one]; omega
  have hk : ∀ k, 1000 * submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span a (k + 1) := fun k => by
    rw [genus_bound_of_span_succ]; exact Nat.mul_le_mul_right _ (by omega)
  have h2 : 1000 * submodule_dimension_bound_of_span a 1 ≤ submodule_dimension_bound_of_span a 2 := hk 1
  have h3 : 1000 * submodule_dimension_bound_of_span a 2 ≤ submodule_dimension_bound_of_span a 3 := hk 2
  have h4 : 1000 * submodule_dimension_bound_of_span a 3 ≤ submodule_dimension_bound_of_span a 4 := hk 3
  omega

theorem germ_coordinate_reindex {F σ : Type} [Field F] {r s : ℕ} (𝒢 : Germ F) (j : Fin s ≃ Fin 𝒢.s) (e : Fin s ↪ σ)
    (x : σ ⊕ Fin r → F) (ξ : σ ⊕ Fin r → 𝒢.K) (h_loc_15105 : 𝒢.z.val ∘ ξ = x) (h_loc_22751 : ξ ∘ .inl ∘ e = 𝒢.T ∘ j) {X' B : ℕ}
    (hno : ¬ ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ projective_point_field_condition X' (size B) H ∧ aeval (x ∘ .inl ∘ e) H = 0)
    {a Y L' k : ℕ} (hs : 𝒢.s ≤ a) (h_ne_zero_72 : a ≤ L') (hY : 2 ≤ Y) (hYX : Y ≤ X') (hk : L' + submodule_dimension_bound_of_span a k ≤ B) :
    𝒢.ArithmeticScaleConditions a Y L' k := by
  refine ⟨hs, h_ne_zero_72, hY, fun H hH eval2_smul_of_is_homogeneous exi_115 => hno ⟨rename j.symm H, ?_, ?_, ?_⟩⟩
  · exact fun h0 => hH (rename_injective _ j.symm.injective (by simpa using h0))
  · exact projective_point_condition_rename j.symm (projective_point_field_condition_mono_1 (by omega) hYX (polynomial_size_bounds_mono_2 hk) eval2_smul_of_is_homogeneous)
  · have h_loc_24996 : (x ∘ .inl ∘ e) ∘ j.symm = 𝒢.z.val ∘ 𝒢.T := by
      funext i
      have h1 := congrFun h_loc_22751 (j.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
      simp only [Function.comp_apply, ← h_loc_15105, h1]
    rw [aeval_rename, h_loc_24996]
    exact exi_115

end integrality_reduction

open integrality_reduction in
theorem integrality_reduction_holds : integrality_reduction := by
  intro h_arg_7129 _ h_arg_4554 h_arg_10505 h_arg_7869 h_loc_8050 h_arg_14229 h_arg_1830 h_arg_5741
  intro F σ _ _ _ _ a X L r s e ρ P x V A hcard h_ne_zero_72 hX hx hρ hT hA h_loc_4851 hP S
  obtain ⟨hlo_110, hc1⟩ := sum_sq_window_le a
  have h_loc_16077 : card σ + r ≤ a := by omega
  obtain ⟨𝒢, j, ξ, hU, h_loc_15105, h_loc_22751, h_arg_1709, hrows⟩ :=
    h_arg_4554 F σ a X L r s e ρ P x V A h_loc_16077 h_ne_zero_72 hX hx (fun i => exists_bounded_nested_representation hX (hρ i)) hT hA h_loc_4851 hP
  by_cases hrel : ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ projective_point_field_condition (X ^ 2 ^ S) S H ∧ aeval (x ∘ .inl ∘ e) H = 0
  · exact Or.inr (Or.inl hrel)
  have lie_weight_generator : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  have hss : 𝒢.s = s := by simpa using (Fintype.card_congr j).symm
  have hsa : 𝒢.s ≤ a := by omega
  have h_loc_12064 : X ≤ X ^ 2 ^ S := Nat.le_self_pow (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos S)) X
  have hX' : 2 ≤ X ^ 2 ^ S := hX.trans h_loc_12064
  have ready : ∀ {Y L' k : ℕ}, a ≤ L' → 2 ≤ Y → Y ≤ X ^ 2 ^ S → L' + submodule_dimension_bound_of_span a k ≤ L + submodule_dimension_bound_of_span a 4 →
      𝒢.ArithmeticScaleConditions a Y L' k :=
    fun h_le_3637 hY hYX hk => germ_coordinate_reindex 𝒢 j e x ξ h_loc_15105 h_loc_22751 hrel hsa h_le_3637 hY hYX hk
  obtain ⟨L1, coefficient_norm_4⟩ : ∃ L1, L1 = L + submodule_dimension_bound_of_span a 1 := ⟨_, rfl⟩
  have h_loc_20999 : 𝒢.ArithmeticScaleConditions a X L 3 := ready h_ne_zero_72 hX h_loc_12064 (by omega)
  have h_loc_7185 : 𝒢.ArithmeticScaleConditions a X L1 2 := ready (by omega) hX h_loc_12064 (by omega)
  have h_loc_3321 : 𝒢.ArithmeticScaleConditions a (X ^ 2 ^ S) (L1 + 3 * submodule_dimension_bound_of_span a 2) 3 := ready (by omega) hX' le_rfl (by omega)
  have dedekind_valuation : 𝒢.ScaleSeparationBounds a X L1 ξ := by rw [coefficient_norm_4]; exact hU
  obtain ⟨γ, _, 𝒮, c, ϑ, h_loc_18029, hc, theta_pos_1, hgen, hvalid⟩ := h_arg_10505 F σ 𝒢 a X L1 s r e j ξ h_loc_7185 dedekind_valuation h_loc_22751
  have hg2 : size (L1 + 2 * submodule_dimension_bound_of_span a 2) ≤ size (L1 + 3 * submodule_dimension_bound_of_span a 2) := polynomial_size_bounds_mono_2 (by omega)
  have h_loc_24386 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hle_124 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have h_loc_19385 : Real.log ((X ^ 2 ^ S : ℕ) : ℝ) = 2 ^ S * Real.log X := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have h_le_3053 : Real.log X ≤ Real.log ((X ^ 2 ^ S : ℕ) : ℝ) :=
    Real.log_le_log h_loc_24386 (by exact_mod_cast h_loc_12064)
  obtain ⟨hreg, h_loc_18213, h_le_7000, hlo_136⟩ := h_arg_7869 F γ σ 𝒢 a (X ^ 2 ^ S) (L1 + 3 * submodule_dimension_bound_of_span a 2) s r j ξ 𝒮 c ϑ h_loc_3321
    (𝒢.scale_separation_bounds_mono le_rfl (by omega) h_loc_12064 (by omega) dedekind_valuation) (polynomial_size_bounds_mono_4 h_loc_18029 hg2)
    (fun k => (hc k).trans (mul_le_mul (by exact_mod_cast hg2) h_le_3053 hle_124 (Nat.cast_nonneg _)))
    (𝒢.equivariant_domain_map_mono_1 (by omega) h_loc_12064 le_rfl theta_pos_1) hgen
  have ht' : (x ∘ .inl) ∘ e = 𝒢.z.val ∘ 𝒢.T ∘ j := by
    funext i
    rw [← h_loc_15105]
    exact congrArg 𝒢.z.val (congrFun h_loc_22751 i)
  have hcx : 𝒮.exists_geometric_bound_of_generators (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) = x := h_loc_18213.trans h_loc_15105
  have h_mem_2490 : L ≤ L1 + 2 * submodule_dimension_bound_of_span a 2 := by omega
  have hfin : finrank ℚ F ≤ size (L1 + 2 * submodule_dimension_bound_of_span a 2) :=
    (by omega : finrank ℚ F ≤ L).trans ((one_add_sum_pos_and_ge L).trans (polynomial_size_bounds_mono_2 h_mem_2490))
  have ten_101 : (card σ + r + 1) ^ (card σ + 1) ≤ (a + 1) ^ (a + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h_loc_14755 : 𝒮.Pol_100 ρ (size (L1 + 2 * submodule_dimension_bound_of_span a 2)) :=
    polynomial_size_bounds_of_zero h_loc_18029 fun i => effective_form_bound_mono (hρ i) (polynomial_size_bounds_mono_2 h_mem_2490)
  have h_loc_13664 : 𝒮.Regular_1 (algebraMap ℚ F ∘ c) ((x ∘ .inl) ∘ e) (𝒢.z.val ϑ) := by rw [ht']; exact hreg
  have h_loc_21385 : 𝒮.exists_geometric_bound_of_generators (algebraMap ℚ F ∘ c) ((x ∘ .inl) ∘ e) (𝒢.z.val ϑ) ∘ .inl = x ∘ .inl := by
    rw [ht', hcx]
  have h_le_2579 : (power_growth_bound ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L1 + 2 * submodule_dimension_bound_of_span a 2)) ≤ size (L1 + 3 * submodule_dimension_bound_of_span a 2) := by
    rw [coefficient_norm_4]; exact size_le_of_genus_bound h_arg_7129 a L
  have h_lt_508 : size (L1 + 3 * submodule_dimension_bound_of_span a 2) ≤ S := polynomial_size_bounds_mono_2 (by omega)
  rcases h_arg_14229 ((a + 1) ^ (a + 1)) F γ σ s r (size (L1 + 2 * submodule_dimension_bound_of_span a 2)) e 𝒮 ρ c (x ∘ .inl) (𝒢.z.val ϑ) hfin ten_101
    h_loc_14755 (hvalid ρ h_arg_1709) h_loc_13664 h_loc_21385 with hex | hw
  · exact Or.inl (exceptional_mono_1 hex (Nat.pow_le_pow_right (by norm_num) (h_le_2579.trans h_lt_508)))
  refine Or.inr (Or.inr ?_)
  generalize (power_growth_bound ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L1 + 2 * submodule_dimension_bound_of_span a 2)) = n at hw h_le_2579
  have h_loc_544 : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => ht_nonneg_of_number_field (c k)
  have h1 : (1 : ℝ) ≤ 2 ^ n * (1 + ∑ k, ht (c k)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  obtain ⟨z, h_loc_9044, hsome, h_loc_7392⟩ := h_arg_1830 γ σ s r _ 𝒮 ρ c _ h1 hw
  have hQ : 4 ≤ size (L1 + 3 * submodule_dimension_bound_of_span a 2) := by
    have := polynomial_size_bounds_mono_2 (show 1 ≤ L1 + 3 * submodule_dimension_bound_of_span a 2 by omega)
    simpa [size] using this
  have h_le_8379 : size (L1 + 3 * submodule_dimension_bound_of_span a 2) ^ 4 ≤ S := by
    have h4 : size (L1 + 3 * submodule_dimension_bound_of_span a 2) ^ 4 = size (L1 + 3 * submodule_dimension_bound_of_span a 2 + 2) := by
      generalize L1 + 3 * submodule_dimension_bound_of_span a 2 = M
      unfold size; rw [pow_add, ← pow_mul]; norm_num
    rw [h4]; exact polynomial_size_bounds_mono_2 (by omega)
  have h_le_83 : 64 * size (L1 + 3 * submodule_dimension_bound_of_span a 2) ≤ size (L1 + 3 * submodule_dimension_bound_of_span a 2) ^ 4 := by
    calc 64 * size (L1 + 3 * submodule_dimension_bound_of_span a 2) = 4 ^ 3 * size (L1 + 3 * submodule_dimension_bound_of_span a 2) := by norm_num
      _ ≤ size (L1 + 3 * submodule_dimension_bound_of_span a 2) ^ 3 * size (L1 + 3 * submodule_dimension_bound_of_span a 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ 3)
      _ = size (L1 + 3 * submodule_dimension_bound_of_span a 2) ^ 4 := by ring
  have h_loc_19166 : 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) ≤ 2 ^ S * Real.log X := by
    have h_le_6237 : 8 * size (L1 + 3 * submodule_dimension_bound_of_span a 2) + 14 ≤ S := by omega
    have hb := log_height_sum_bound hX h_le_2579 hg2 h_le_6237 h_loc_18029.1 (fun k => ht (c k)) hc
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb
  have h_le_3902 : 0 ≤ 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) :=
    mul_nonneg (by positivity) (by linarith)
  have h_loc_20888 : 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) ≤
      size (L1 + 3 * submodule_dimension_bound_of_span a 2) * Real.log ((X ^ 2 ^ S : ℕ) : ℝ) := by
    rw [h_loc_19385]
    have h_loc_3705 : (1 : ℝ) ≤ size (L1 + 3 * submodule_dimension_bound_of_span a 2) := by exact_mod_cast (by omega : 1 ≤ size (L1 + 3 * submodule_dimension_bound_of_span a 2))
    have hS0 : 0 ≤ (2 : ℝ) ^ S * Real.log X := mul_nonneg (pow_nonneg (by norm_num) _) hle_124
    calc _ ≤ (2 : ℝ) ^ S * Real.log X := h_loc_19166
      _ = 1 * ((2 : ℝ) ^ S * Real.log X) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h_loc_3705 hS0
  have h_mem_799 := h_loc_8050 𝒢.K γ σ s r 𝒮 c (𝒢.T ∘ j) ϑ ξ z hgen hsome
  have h_loc_21547 := hlo_136 z (fun b k => (h_loc_9044 b k).trans h_loc_20888) h_mem_799
  have hC := h_arg_5741 F γ σ s r e 𝒮 ρ (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ)
    (fun b k => (z b k : F)) V A _ h_le_3902 (by rw [hcx]; exact hx) (by rw [hcx]; exact hT) h_loc_4851
    (fun i l => by rw [h_le_7000 i l, hrows h_loc_20999 i, hcx, ← h_loc_15105]; rfl) h_loc_21547 (fun b => h_loc_7392 F _ _ hreg b)
  rw [hcx] at hC
  exact matrix_exp_bound_mono hC h_loc_19166

end w_arith.V.number_field_polynomial_2
