import P.Value_M76491

section

noncomputable section
namespace ExplicitBounds_1.IntegralPolynomialModel
open MvPolynomial _root_.NumberField IsDedekindDomain
namespace uniform_growth_estimate

private theorem eq_inv_or_neg_inv_of_mul_sq {L : Type} [Field L] {a b : L} (h : (a * b) ^ 2 = 1) :
    a = b⁻¹ ∨ a = -b⁻¹ := by
  rcases mul_self_eq_one_iff.1 ((sq (a * b)).symm.trans h) with h | h
  · exact .inl (eq_inv_of_mul_eq_one_left h)
  · exact .inr (neg_eq_iff_eq_neg.1 (eq_inv_of_mul_eq_one_left (by rw [neg_mul, h, neg_neg])))

private theorem invariant_eq_neg_of_mul_sq_eq_one {L : Type} [Field L] [NumberField L] (w : number_field_prime_space L) (q : ℕ) {a b : L}
    (h : (a * b) ^ 2 = 1) : local_valuation_weight w q a = -local_valuation_weight w q b := by
  have : w.valuation L a = (w.valuation L b)⁻¹ := by
    rcases eq_inv_or_neg_inv_of_mul_sq h with rfl | rfl <;> simp
  rw [local_valuation_weight, local_valuation_weight, submodule_exponent, this, WithZero.log_inv, ← neg_div, submodule_exponent,
      submodule_exponent]
  push_cast
  rfl

private theorem log_norm_eq_neg_of_mul_sq_eq_one {L : Type} [Field L] (τ : L →+* ℂ) {a b : L} (h : (a * b) ^ 2 = 1) :
    Real.log ‖τ a‖ = -Real.log ‖τ b‖ := by
  rcases eq_inv_or_neg_inv_of_mul_sq h with rfl | rfl <;> simp

private theorem unit_valuation_power_iff {L : Type} [Field L] [NumberField L] (w : number_field_prime_space L) (y :
    L)
    {N : ℕ} (hN : N ≠ 0) : w.valuation L (y ^ N) = 1 ↔ w.valuation L y = 1 := by
  rw [map_pow]
  exact ⟨fun h => le_antisymm ((pow_le_one_iff hN).1 h.le) ((one_le_pow_iff hN).1 h.ge),
    fun h => by rw [h, one_pow]⟩

theorem card_support_le_of_homogeneous {s κ : ℕ} {H : MvPolynomial (Fin s) ℤ} (h : H.totalDegree ≤ κ) :
    H.support.card ≤ (κ + 1) ^ s := by
  have := Finset.card_le_card_of_injOn (s := H.support)
    (t := Fintype.piFinset fun _ : Fin s => Finset.range (κ + 1))
    (fun a => (a : Fin s → ℕ)) (fun a ha => ?_) fun a _ b _ e => DFunLike.coe_injective e
  · simpa using this
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_)
    exact Nat.lt_succ_of_le ((monomial_le_degreeOf i ha).trans
      ((degreeOf_le_totalDegree H i).trans h))

theorem tuple_height_implies_bounded_coordinates {s κ m X : ℕ} {J : ℝ} {t : Fin s → ℚ} (hs : 0 < s)
    (hm : 0 < m) (hX : 2 ≤ X) (blo_104 : J ≤ m * Real.log X) (h : IntegralPolynomialModel.tuple_height_bound_1 κ m J t) :
    bounded_field_coordinates X (κ * s + 1) t := by
  obtain ⟨H, H0, ⟨hd, hc⟩, lattice_hermite_polynomial⟩ := h
  refine ⟨H, H0, ⟨hd.trans ((Nat.le_mul_of_pos_right κ hs).trans (Nat.le_succ _)), ?_⟩, lattice_hermite_polynomial⟩
  have coef : ∀ a, (H.coeff a).natAbs ≤ X := fun a => by
    have h₁ : w_arith.derivation_finset_prod (H.coeff a) ≤ Real.log X :=
      le_of_mul_le_mul_left ((hc a).trans blo_104) (Nat.cast_pos.2 hm)
    have h₂ := (le_max_right _ _).trans
      ((Real.log_le_log_iff (by positivity) (Nat.cast_pos.2 (by omega : 0 < X))).1 h₁)
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h₂
    exact_mod_cast h₂
  refine (Finset.sum_le_card_nsmul _ _ X fun a _ => coef a).trans ?_
  rw [smul_eq_mul, pow_succ, pow_mul]
  exact Nat.mul_le_mul_right X ((card_support_le_of_homogeneous hd).trans
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hX κ)) s))

private theorem height_margin_inequality {s b n c : ℕ} {J Y : ℝ} (hs : 0 < s) (qua_113 : s ≤ b) (hc : c ≤ b)
    (hn : 2 * (n + 2) ≤ b) (hY : J / (n + 2) ≤ Y) (blo_104 : 100 * ((b : ℝ) + 1) ^ 5 ≤ J) :
    J / b ≤ s * Y - 4 * (s + 1) * (c + 1) ^ 2 := by
  have exi_122 : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have complex_block_matrix : 0 ≤ J := le_trans (by positivity) blo_104
  have h1 : 2 * (J / b) ≤ J / (n + 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ exi_122 (by positivity)]
    have : (2 * (n + 2) : ℝ) ≤ b := by exact_mod_cast hn
    nlinarith
  have pol_105 : 0 ≤ Y := le_trans (by positivity) hY
  have h2 : Y ≤ s * Y := le_mul_of_one_le_left pol_105 (Nat.one_le_cast.2 hs)
  have h3 : 4 * ((s : ℝ) + 1) * (c + 1) ^ 2 ≤ 4 * (b + 1) * (b + 1) ^ 2 := by gcongr
  have h4 : 4 * ((b : ℝ) + 1) * (b + 1) ^ 2 ≤ J / b := by
    rw [le_div_iff₀ exi_122]
    refine le_trans ?_ blo_104
    have : (0 : ℝ) ≤ (b + 1) ^ 3 := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (b : ℝ)), mul_nonneg this exi_122.le]
  linarith

variable {d : ℕ} {G : ℕ → ℕ} {intertwining_operator_comparison : ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {x₀ : F}

private theorem rational_shadow_estimate (hH : prime_ideal_growth_condition G) (hS : growth_majorant_condition G) (hW : uniform_arithmetic_bounds_1 d G intertwining_operator_comparison)
    (hP : complement_jacobian_log_estimate) (hF : tensor_value_fixed_by_lift) (hd : Module.finrank ℚ F = d) (h0 : x₀ ≠ 0) (h1 : x₀ ≠ 1)
    {X b s r m n : ℕ} (S₀ : RationalShadowApproximation X b s r (projective_coefficient_polynomial d x₀)) (hsr : s + r = d) (hs : 0 < s)
    (hX : 2 ≤ X) (hb : d ≤ b) (hG : b ≤ G b) (hn : 2 * (n + 2) ≤ b)
    (hY : AbcStatement_1.ht x₀ / (n + 2) ≤ AbcStatement_1.ht x₀ - AbcStatement_1.logarithmicRadical_1 x₀ - Real.log |(discr F : ℝ)| / d)
    (blo_104 : 100 * ((G b : ℝ) + 1) ^ 5 ≤ AbcStatement_1.ht x₀) (h_le_3757 : Real.log X ≤ AbcStatement_1.ht x₀)
    (ht : intertwining_operator_comparison (G b) m * Real.log X ≤ AbcStatement_1.ht x₀) :
    bounded_field_coordinates X (G b) S₀.exists_embedding_tensor_retraction ∨ IntegralPolynomialModel.tuple_height_bound_1 (G (G b)) m (AbcStatement_1.ht x₀)
        S₀.exists_embedding_tensor_retraction := by
  refine (hS X b s r d F x₀ S₀ hd hsr h0 h1 hX hb hs).imp_right ?_
  rintro ⟨L, _, _, _, σ, ζ, ϑ, g, A, S, 𝓜, eval2_smul_of_is_homogeneous, hat, hgen, dif_105, hfr⟩
  obtain ⟨w, H, τ, reduction_parameter_condition, hq, hi, -, hsum⟩ := hP L F σ x₀ ζ g A hd hgen dif_105
  choose β π hβ hph using fun q => hfr (H q) (hq q).2.1
  obtain ⟨βi, -, -, h_loc_10227⟩ := hfr reduction_parameter_condition hi
  refine hW s S 𝓜 X (G b) m _ _ L ϑ w β τ βi hs (by omega) (hb.trans hG) hX eval2_smul_of_is_homogeneous ht hat
    (hH X b s r d F x₀ S₀ hd hX hb h_le_3757) (fun q => ⟨(hq q).1, fun hlt i h hh => ?_⟩) ?_
  · obtain ⟨γ, ρ, hγ, hact, h_le_562⟩ := (hq q).2.2.2.2 (hat.card.trans_lt hlt)
    rw [hβ]
    have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H q (π q i)).value_1 ζ fun i => σ i x₀) :=
      hF L ζ _ γ _ hgen.prim ((hq q).2.2.1 _) (by rwa [h_le_562])
    exact (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
  · have eps : ∀ q, 𝓜.local_parameter_weight Empty.elim S₀.exists_embedding_tensor_retraction ϑ (w q) (β q) =
        local_tensor_height ζ (fun i => σ i x₀) (w q) (H q) := fun q => by
      rw [ParametricPolynomialPresentation.local_parameter_weight, local_tensor_height]
      refine if_congr ?_ rfl rfl
      simp only [hβ, TensorDensityOperator.value_1, unit_valuation_power_iff _ _ d.factorial_ne_zero]
      exact (π q).forall_congr_right
        (q := fun a => (w q).valuation L ((H q a).exists_valuation_adapted_coordinates ζ fun i => σ i x₀) = 1)
    simp only [fun q => invariant_eq_neg_of_mul_sq_eq_one (w q) (q : Nat.Primes) (hph q), eps, log_norm_eq_neg_of_mul_sq_eq_one τ h_loc_10227,
      sub_neg_eq_add]
    exact (height_margin_inequality hs (by omega) hat.card (hn.trans hG) hY blo_104).trans hsum

theorem algebraic_dependence_over_adjoin {J : ℝ} {Q X : ℕ} (hQ : 0 < Q) (hX : 2 ≤ X)
    (h : 4 * Q * Real.log X ≤ J) :
    ∃ X' : ℕ, X ≤ X' ∧ Q * Real.log X' ≤ J ∧ J ≤ (2 * Q : ℕ) * Real.log X' := by
  have entry_condition : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have log_product_ratio_le_matrix_bound : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have exists_square_decomposition_of_quartic : Real.log 2 ≤ Real.log X := Real.log_le_log two_pos log_product_ratio_le_matrix_bound
  have analytic_at_of_local_condition : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hy : 4 * Real.log X ≤ J / Q := (le_div_iff₀ entry_condition).2 (by linarith)
  have h_loc_12064 : X ≤ ⌊Real.exp (J / Q)⌋₊ :=
    Nat.le_floor ((Real.log_le_iff_le_exp (by linarith)).1 (by linarith))
  have h_loc_17110 : (2 : ℝ) ≤ ⌊Real.exp (J / Q)⌋₊ := log_product_ratio_le_matrix_bound.trans (Nat.cast_le.2 h_loc_12064)
  refine ⟨_, h_loc_12064, ?_, ?_⟩
  · rw [← le_div_iff₀' entry_condition, Real.log_le_iff_le_exp (by linarith)]
    exact Nat.floor_le (Real.exp_pos _).le
  · have h₁ : J / Q ≤ Real.log 2 + Real.log ⌊Real.exp (J / Q)⌋₊ := by
      rw [← Real.log_mul two_ne_zero (by linarith), Real.le_log_iff_exp_le (by linarith)]
      linarith [Nat.lt_floor_add_one (Real.exp (J / Q))]
    have h₂ : J / Q ≤ 2 * Real.log ⌊Real.exp (J / Q)⌋₊ := by linarith
    rw [div_le_iff₀ entry_condition] at h₂
    push_cast
    linarith

def exists_nonzero_generators_with_one (b : ℕ) (a : Fin d → ℚ) : RationalShadowApproximation 2 b d 0 a where
  left := (1 : Matrix (Fin d) (Fin d) ℤ).submatrix (Equiv.sumEmpty (Fin d) (Fin 0)) (Equiv.refl _)
  right := (1 : Matrix (Fin d) (Fin d) ℤ).submatrix (Equiv.refl _) (Equiv.sumEmpty (Fin d) (Fin 0))
  inv := by
    have one : ∀ i j : Fin d, ((1 : Matrix (Fin d) (Fin d) ℤ) i j).natAbs ≤ 2 ^ b := fun i j => by
      rw [Matrix.one_apply]
      split_ifs
      · exact Nat.one_le_two_pow
      · exact Nat.zero_le _
    exact ⟨by rw [Matrix.submatrix_mul_equiv, mul_one, Matrix.submatrix_one_equiv],
      by rw [Matrix.submatrix_mul_equiv, mul_one, Matrix.submatrix_one_equiv],
      fun _ _ => one _ _, fun _ _ => one _ _⟩
  scale := 1
  scale_ne_zero_and_abs_le := ⟨one_ne_zero, Nat.one_le_two_pow⟩
  eqn := Fin.elim0
  equation_spec := fun i => i.elim0

end uniform_growth_estimate
open uniform_growth_estimate

theorem uniform_growth_bound_2 : uniform_growth_estimate := by
  intro d G intertwining_operator_comparison _ hG hD int_109 hH hS hW hP hF hM n F _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have sq : ∀ b, b * b + b + 1 ≤ G b := fun b =>
    le_trans (by nlinarith [Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num : 2 ≤ 5)]) (hG b)
  have up : ∀ b, b < G b := fun b => by have := sq b; omega
  have pos : ∀ s b, 0 < recursive_bound_with_fourfold_iterate G intertwining_operator_comparison s b := by
    rintro (_ | s) b
    · exact (Nat.zero_le _).trans_lt (up b)
    · have := up (G b)
      rw [recursive_bound_with_fourfold_iterate]
      omega
  have pol_105 : 0 ≤ AbcStatement_1.logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / d :=
    add_nonneg (w_arith.logarithmic_radical_nonneg x₀) (div_nonneg
      (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg d))
  have C0 : (0 : ℝ) ≤ iterated_degree_bound_2 G intertwining_operator_comparison d n := Nat.cast_nonneg _
  have hC : (iterated_degree_bound_2 G intertwining_operator_comparison d n : ℝ) ≤ AbcStatement_1.ht x₀ := by
    have : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (AbcStatement_1.logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / d) := by
      positivity
    linarith
  have hY : AbcStatement_1.ht x₀ / (n + 2) ≤
      AbcStatement_1.ht x₀ - AbcStatement_1.logarithmicRadical_1 x₀ - Real.log |(discr F : ℝ)| / d := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : (n + 2) / (n + 1) * (AbcStatement_1.logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / d) ≤
        AbcStatement_1.ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  have exists_residue_derivation_bounds : ∀ s r b X : ℕ, s + r = d → d + 2 * n + 5 ≤ b → 2 ≤ X →
      RationalShadowApproximation X b s r (projective_coefficient_polynomial d x₀) →
      recursive_bound_with_fourfold_iterate G intertwining_operator_comparison s b * Real.log X ≤ AbcStatement_1.ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro r b X hr hb hX S blo_104
      obtain rfl : r = d := by omega
      exact (int_109 X b r F x₀ hd hX (by omega) S).not_ge blo_104
    | succ s ih =>
      intro r b X hr hb hX S blo_104
      have finite_prime_condition_of_max_valuation_diff : G^[4] b = G (G (G (G b))) := rfl
      rw [recursive_bound_with_fourfold_iterate, finite_prime_condition_of_max_valuation_diff] at blo_104
      have entry_condition := pos s (G (G (G (G b))))
      generalize hQ : recursive_bound_with_fourfold_iterate G intertwining_operator_comparison s (G (G (G (G b)))) = Q at blo_104 entry_condition
      push_cast at blo_104
      have exists_square_decomposition_of_quartic : 1 / 2 ≤ Real.log X :=
        le_trans (by linarith [Real.log_two_gt_d9])
          (Real.log_le_log two_pos (by exact_mod_cast hX))
      have analytic_at_of_local_condition : 0 ≤ Real.log X := by linarith
      have t1 : 0 ≤ intertwining_operator_comparison (G b) (2 * Q) * Real.log X := by positivity
      have t2 : Real.log X ≤ Q * Real.log X := le_mul_of_one_le_left analytic_at_of_local_condition (Nat.one_le_cast.2 entry_condition)
      have matrix_submodule_bound_combined : (G (G b) : ℝ) * (1 / 2) ≤ G (G b) * Real.log X :=
        mul_le_mul_of_nonneg_left exists_square_decomposition_of_quartic (Nat.cast_nonneg _)
      have integral_base_of_positive_level : 100 * ((G b : ℝ) + 1) ^ 5 ≤ G (G b) := by exact_mod_cast hG (G b)
      have valuation_of_lie_reduction_1 : (0 : ℝ) ≤ G (G b) := Nat.cast_nonneg _
      obtain ⟨X', h_loc_12064, hX1, hX2⟩ := algebraic_dependence_over_adjoin (J := AbcStatement_1.ht x₀) entry_condition hX (by linarith)
      have u1 := up b
      have mem_subfield_of_algebraic_sequence := up (G b)
      have triple_sub_one_mul_eq_zero := up (G (G b))
      have u4 := up (G (G (G b)))
      have hrel : bounded_field_coordinates X' (G (G (G b))) S.exists_embedding_tensor_retraction := by
        rcases rational_shadow_estimate (m := 2 * Q) hH hS hW hP hF hd h0 h1 S hr s.succ_pos hX (by omega) u1.le
          (by omega) hY (by linarith) (by linarith) (by linarith) with h | h
        · exact hM.2 _ _ _ _ _ _ hX h_loc_12064 (by omega) h
        · refine hM.2 _ _ _ _ _ _ (hX.trans h_loc_12064) le_rfl ?_
            (tuple_height_implies_bounded_coordinates s.succ_pos (by omega) (hX.trans h_loc_12064) hX2 h)
          have := Nat.mul_le_mul_left (G (G b)) (by omega : s + 1 ≤ G (G b))
          have := sq (G (G b))
          omega
      obtain ⟨S', hS'⟩ := hM.1 X X' b (G (G (G b))) _ _ _ _ S hX h_loc_12064 (by omega)
      obtain ⟨S''⟩ := hD X' _ s r d _ S' hr (hX.trans h_loc_12064) (by omega) (hS' ▸ hrel)
      exact ih (r + 1) _ X' (by omega) (by omega) (hX.trans h_loc_12064) S'' (hQ ▸ hX1)
  refine exists_residue_derivation_bounds d 0 _ 2 rfl le_rfl le_rfl (exists_nonzero_generators_with_one _ _) (le_trans (mul_le_of_le_one_right C0 ?_) hC)
  push_cast
  linarith [Real.log_two_lt_d9]

end ExplicitBounds_1.IntegralPolynomialModel
