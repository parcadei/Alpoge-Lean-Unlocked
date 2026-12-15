import P.Value_M39105

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

private lemma height_zero {K : Type} [Field K] [NumberField K] : AbcStatement_1.ht (0 : K) = 0 := by
  simp [AbcStatement_1.ht, Height.logHeight₁_zero]

private lemma height_neg_one {K : Type} [Field K] [NumberField K] : AbcStatement_1.ht (-1 : K) = 0 := by
  simp [AbcStatement_1.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private lemma ht_nonneg_of_number_field {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ AbcStatement_1.ht x := by
  unfold AbcStatement_1.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma ht_nat_cast_le_log {K : Type} [Field K] [NumberField K] (n : ℕ) :
    AbcStatement_1.ht (n : K) ≤ n := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hsum := Height.logHeight₁_sum_le (Finset.range n) (fun _ => (1 : K))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    NumberField.totalWeight_eq_finrank, mul_zero, add_zero] at hsum
  unfold AbcStatement_1.ht
  rw [div_le_iff₀ hd]
  calc Height.logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := hsum
    _ ≤ finrank ℚ K * n := by gcongr; exact Real.log_le_self (Nat.cast_nonneg n)
    _ = n * finrank ℚ K := mul_comm _ _

private lemma height_constant_mul_variable_pow_le {K : Type} [Field K] [NumberField K] (l k : ℕ) :
    hP_1 (MvPolynomial.C (l : K) * MvPolynomial.X (0 : Fin 2) ^ k) ≤ l := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, hP_1,
    MvPolynomial.support_monomial]
  split_ifs with h
  · simp
  · simpa [MvPolynomial.coeff_monomial] using ht_nat_cast_le_log (K := K) l

private lemma eighth_power_estimate (x : ℝ) (hx : 2 ≤ x) : 14 * x ^ 8 + x + 2 ≤ (x + 2) ^ 10 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = u + 2 := ⟨x - 2, by linarith, by ring⟩
  have : 0 ≤ (u + 2 + 2) ^ 10 - (14 * (u + 2) ^ 8 + (u + 2) + 2) := by ring_nf; positivity
  linarith

private lemma comparison_bound_lower_estimates (x exists_continuous_polynomial_divided_difference : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ exists_continuous_polynomial_divided_difference) :
    x + 2 ≤ x * exists_continuous_polynomial_divided_difference + 2 ∧ 4 ≤ x * exists_continuous_polynomial_divided_difference + 2 := by
  have : 0 ≤ x * (exists_continuous_polynomial_divided_difference - 1) := mul_nonneg (by linarith) (by linarith)
  constructor <;> nlinarith

private lemma add_powers_le_large_power (X : ℝ) (hX : 2 ≤ X) {a b : ℕ} (hab : b ≤ a) (hac : a + 1 ≤ 200) :
    X ^ a + X ^ b ≤ X ^ 200 := by
  have hX1 : 1 ≤ X := by linarith
  have h1 : X ^ b ≤ X ^ a := pow_le_pow_right₀ hX1 hab
  have h2 : X ^ (a + 1) ≤ X ^ 200 := pow_le_pow_right₀ hX1 hac
  have h3 : 2 * X ^ a ≤ X * X ^ a := by gcongr
  rw [pow_succ'] at h2
  linarith

private lemma logarithmic_error_estimate (X h : ℝ) (hX : 2 ≤ X) (hh : 0 ≤ h) :
    X ^ 14 * (h + 1) + 1 ≤ X ^ 15 * (h + 1) := by
  have h1 : 1 ≤ X ^ 14 * (h + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
  have h2 : 2 * (X ^ 14 * (h + 1)) ≤ X * (X ^ 14 * (h + 1)) := by gcongr
  have h3 : X * (X ^ 14 * (h + 1)) = X ^ 15 * (h + 1) := by ring
  linarith

private lemma weight_difference_estimate (x X : ℝ) (hx : 2 ≤ x) (h_loc_23044 : x + 2 ≤ X) : (14 * x ^ 8 + x + 2) ^ 14 ≤
    X ^ 140 := by
  have h1 : 14 * x ^ 8 + x + 2 ≤ X ^ 10 :=
    (eighth_power_estimate x hx).trans (pow_le_pow_left₀ (by linarith) h_loc_23044 10)
  calc (14 * x ^ 8 + x + 2) ^ 14 ≤ (X ^ 10) ^ 14 := pow_le_pow_left₀ (by positivity) h1 14
    _ = X ^ 140 := by rw [← pow_mul]

private lemma pow_add_one_le_pow_succ (x X : ℝ) (hx : 2 ≤ x) (h_loc_23044 : x + 2 ≤ X) : (x + 2) ^ 12 + 1 ≤
    X ^ 13 := by
  have h1 : (x + 2) ^ 12 ≤ X ^ 12 := pow_le_pow_left₀ (by linarith) h_loc_23044 12
  have h2 : 2 * X ^ 12 ≤ X * X ^ 12 := by gcongr; linarith
  have h3 : 1 ≤ X ^ 12 := one_le_pow₀ (by linarith)
  have h4 : X * X ^ 12 = X ^ 13 := by ring
  linarith

private lemma comparison_height_estimate (x exists_continuous_polynomial_divided_difference h hg hp : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ exists_continuous_polynomial_divided_difference) (hh : 0 ≤ h)
    (hg' : hg ≤ (14 * x ^ 8 + x + 2) ^ 14 *
      ((x + 2) ^ 12 * ((x * exists_continuous_polynomial_divided_difference + 2) ^ 14 * (h + 1) + 1) + (x * exists_continuous_polynomial_divided_difference + 2) ^ 14 * (h + 1) + 1))
    (hp' : hp ≤ 2 * x ^ 4) : hg + 0 + 0 + hp ≤ (x * exists_continuous_polynomial_divided_difference + 2) ^ 200 * (h + 1) := by
  obtain ⟨h_loc_23044, h_loc_7209⟩ := comparison_bound_lower_estimates x exists_continuous_polynomial_divided_difference hx hd
  generalize x * exists_continuous_polynomial_divided_difference + 2 = X at h_loc_23044 h_loc_7209 hg' ⊢
  have h_le_3732 : 1 ≤ h + 1 := by linarith
  have hL : (x + 2) ^ 12 * (X ^ 14 * (h + 1) + 1) + X ^ 14 * (h + 1) + 1 ≤
      X ^ 13 * (X ^ 15 * (h + 1)) := by
    have e : (x + 2) ^ 12 * (X ^ 14 * (h + 1) + 1) + X ^ 14 * (h + 1) + 1
        = ((x + 2) ^ 12 + 1) * (X ^ 14 * (h + 1) + 1) := by ring
    rw [e]
    exact mul_le_mul (pow_add_one_le_pow_succ x X hx h_loc_23044) (logarithmic_error_estimate X h (by linarith) hh) (by positivity)
      (by positivity)
  have hG : hg ≤ X ^ 168 * (h + 1) := by
    have h1 := mul_le_mul (weight_difference_estimate x X hx h_loc_23044) hL (by positivity) (by positivity)
    have e : X ^ 140 * (X ^ 13 * (X ^ 15 * (h + 1))) = X ^ 168 * (h + 1) := by ring
    linarith
  have hP : hp ≤ X ^ 5 * (h + 1) := by
    have h1 : x ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : 2 * X ^ 4 ≤ X * X ^ 4 := by gcongr; linarith
    have h3 : X ^ 5 ≤ X ^ 5 * (h + 1) := le_mul_of_one_le_right (by positivity) h_le_3732
    have h4 : X * X ^ 4 = X ^ 5 := by ring
    linarith
  have h1 := add_powers_le_large_power X (by linarith) (a := 168) (b := 5) (by norm_num) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ h + 1)
  linarith

private lemma residue_monomial_bound (x exists_continuous_polynomial_divided_difference h : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ exists_continuous_polynomial_divided_difference) (hh : 0 ≤ h) :
    (x + 2) ^ 6 * (h + 1) ≤ (x * exists_continuous_polynomial_divided_difference + 2) ^ 200 * (h + 1) := by
  obtain ⟨h_loc_23044, h_loc_7209⟩ := comparison_bound_lower_estimates x exists_continuous_polynomial_divided_difference hx hd
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  exact (pow_le_pow_left₀ (by linarith) h_loc_23044 6).trans (pow_le_pow_right₀ (by linarith) (by norm_num))

private lemma comparison_power_bound (x exists_continuous_polynomial_divided_difference h t : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ exists_continuous_polynomial_divided_difference) (hh : 0 ≤ h) (exc_101 : 0 ≤ t)
    (ht : t ≤ (x * exists_continuous_polynomial_divided_difference + 2) ^ 14 * (h + 1) + 1) :
    (x + 2) ^ 6 * (h + 1 + t) ≤ (x * exists_continuous_polynomial_divided_difference + 2) ^ 200 * (h + 1) := by
  obtain ⟨h_loc_23044, h_loc_7209⟩ := comparison_bound_lower_estimates x exists_continuous_polynomial_divided_difference hx hd
  generalize x * exists_continuous_polynomial_divided_difference + 2 = X at h_loc_23044 h_loc_7209 ht ⊢
  have hΛ := logarithmic_error_estimate X h (by linarith) hh
  have h_le_3732 : h + 1 ≤ X ^ 15 * (h + 1) := le_mul_of_one_le_left (by linarith)
      (one_le_pow₀ (by linarith))
  have h_lt_382 : 2 * (X ^ 15 * (h + 1)) ≤ X * (X ^ 15 * (h + 1)) := by gcongr; linarith
  have e : X * (X ^ 15 * (h + 1)) = X ^ 16 * (h + 1) := by ring
  have hs : h + 1 + t ≤ X ^ 16 * (h + 1) := by linarith
  have h_le_2389 : (x + 2) ^ 6 ≤ X ^ 6 := pow_le_pow_left₀ (by linarith) h_loc_23044 6
  have h1 := mul_le_mul h_le_2389 hs (by positivity) (by positivity)
  have e2 : X ^ 6 * (X ^ 16 * (h + 1)) = X ^ 22 * (h + 1) := by ring
  have h2 : X ^ 22 * (h + 1) ≤ X ^ 200 * (h + 1) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by linarith)
  linarith

theorem integer_ring_field_property : height_alternative_of_auxiliary_estimates := by
  intro h_le_5382 hU h_loc_23403 hCF h_loc_2886 derivation_mem_2 δ K _ _ i G H exists_weighted_homogeneous_monic_relation h_loc_13586 hH
  classical
  obtain ⟨M, Ω, _, _, C, y, g, hgen, commuting_matrix_polynomial_relation, hg2, h_loc_17065, h_mem_1423⟩ := h_le_5382 δ K i G H exists_weighted_homogeneous_monic_relation h_loc_13586 hH
  obtain ⟨A, hA, h_loc_14159⟩ := h_loc_23403 K δ _ M i Ω C y hgen
  have h_loc_17375 : C.admissible_index_map (value_1 ((algebraMap Alg_100 Ω).comp i) C.t y A /
      value_1 ((algebraMap Alg_100 Ω).comp i) C.t y (.C M.Δ) ^ (2 * δ ^ 5 + 1)) := h_loc_14159
  set f : 𝓞 K →+* Alg_100 := i.comp (algebraMap (𝓞 K) K) with hf
  have hfinj : Function.Injective f := i.injective.comp RingOfIntegers.coe_injective
  set h_loc_20793 : Alg_100[X] := M.Δ.map f with h_ne_zero_745
  have h_ne_zero_665 : h_loc_20793 ≠ 0 := (Polynomial.map_ne_zero_iff hfinj).mpr M.ne_zero
  set S : Finset Alg_100 := h_loc_20793.roots.toFinset with hS
  have h_mem_1565 : ∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S := by
    intro v b e h_loc_8341 he
    have h0 := (hU K δ _ M i Ω C y v b e hgen h_loc_8341 he).1
    simp only [value_1, eval₂_C, coe_eval₂RingHom] at h0
    rw [hS, Multiset.mem_toFinset, mem_roots h_ne_zero_665, IsRoot.def, h_ne_zero_745, eval_map]
    exact h0
  have h_le_6955 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    simpa using (M.sized.2.2.1.2 0).1
  have h_le_2444 : S.card ≤ 2 * δ ^ 3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' h_loc_20793).trans
        ((natDegree_map_le (f := f)).trans h_le_6955))
  obtain ⟨h_le_3676, l, hl, hnorm⟩ := h_loc_2886 Ω C g _ S hg2 h_loc_17065 commuting_matrix_polynomial_relation h_loc_17375 h_mem_1565
  have h_le_1458 : C.residue_degree_eq_finrank_of_surjective ≤ δ := hgen.2.2 ▸ M.degree
  have hδ2 : 2 ≤ δ := h_le_3676.trans h_le_1458
  have hl' : l ≤ 2 * δ ^ 4 := by
    calc l ≤ S.card * C.residue_degree_eq_finrank_of_surjective := hl
      _ ≤ 2 * δ ^ 3 * δ := Nat.mul_le_mul h_le_2444 h_le_1458
      _ = 2 * δ ^ 4 := by ring
  have hnm : 2 * δ ^ 5 + 1 ≤ 14 * δ ^ 8 := by
    have h1 : δ ^ 5 ≤ δ ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨G', complex_function_pairing, h_le_6588, scaled_root_bound, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ :=
    hCF K δ (14 * δ ^ 8) (2 * δ ^ 5 + 1) _ _ M i Ω C y A hgen hA hnm h_loc_17375.1
  have ha : 2 * δ * (14 * δ ^ 8) = 28 * δ ^ 9 := by ring
  rw [ha] at complex_function_pairing
  have harnack_imaginary_part : 1 ≤ 28 * δ ^ 9 := by have := Nat.one_le_pow 9 δ (by omega); omega
  have hlo_122 := derivation_mem_2 K i Ω C _ (28 * δ ^ 9) l G' harnack_imaginary_part h_le_3676 complex_function_pairing h_loc_17375.2.1 scaled_root_bound hnorm
  have hx2 : (2 : ℝ) ≤ δ := by exact_mod_cast hδ2
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have h_ne_zero_173 : 0 ≤ H := (ht_nonneg_of_number_field _).trans (hH 0)
  refine ⟨C.residue_degree_eq_finrank_of_surjective, h_le_1458, G', 0, -1, _, hlo_122, ?_, ?_⟩
  · rw [height_zero, height_neg_one]
    have hp := height_constant_mul_variable_pow_le (K := K) l (28 * δ ^ 9 - 1)
    have h_loc_822 : (l : ℝ) ≤ 2 * (δ : ℝ) ^ 4 := by exact_mod_cast hl'
    push_cast at h_le_6588
    exact comparison_height_estimate δ (finrank ℚ K) H _ _ hx2 exists_normalized_moment_derivative h_ne_zero_173 h_le_6588 (hp.trans h_loc_822)
  · intro P hP j
    rcases h_mem_1423 P hP j with h1 | ⟨t₀, y₀, hg₀, h2⟩
    · exact Or.inl (h1.trans (residue_monomial_bound _ _ _ hx2 exists_normalized_moment_derivative h_ne_zero_173))
    · rcases exists_ad_nilpotent_eigenvector_of_row_pairings t₀ y₀ hg₀ with h3 | ⟨s₀, hs₀⟩
      · exact Or.inl (h2.trans (comparison_power_bound _ _ _ _ hx2 exists_normalized_moment_derivative h_ne_zero_173 (ht_nonneg_of_number_field t₀) h3))
      · exact Or.inr ⟨s₀, t₀, hs₀, h2⟩

end ExplicitBounds_1.NumberFieldPlaces_1
