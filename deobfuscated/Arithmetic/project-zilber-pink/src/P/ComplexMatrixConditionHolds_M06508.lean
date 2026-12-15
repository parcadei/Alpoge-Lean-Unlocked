module
public import P.SiegelFactorCondition_M49157
public import P.ExistsNonzeroSiegelFactor_M91956
public import P.DifferentialContinuityConditionHolds_M27063
public import P.PolynomialRankConditionHolds_M06244

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private lemma theta_phase_shift_transform {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (s : ℂ)
    (hs : ∀ w, theta_phase_2 τ' 0 0 (P *ᵥ w) * exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) =
      s * theta_phase_2 τ 0 0 w)
    (m₁ m₂ x y : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    theta_phase_2 τ' x y 0 =
      exp (Real.pi * I * (x ⬝ᵥ y - m₁ ⬝ᵥ m₂)) * s * theta_phase_2 τ m₁ m₂ 0 := by
  set w := τ *ᵥ m₁ + m₂ with hw
  have shifted_commutator_sandwich_eq_zero := theta_phase_translate hτ' x y 0
  have mul_106 := theta_phase_translate hτ m₁ m₂ 0
  simp only [zero_add] at shifted_commutator_sandwich_eq_zero mul_106
  rw [hx] at shifted_commutator_sandwich_eq_zero
  rw [← hw] at mul_106
  have hlo_119 : theta_phase_2 τ' 0 0 (P *ᵥ w) =
      s * theta_phase_2 τ 0 0 w * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)) := by
    rw [← hs w, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [shifted_commutator_sandwich_eq_zero, mul_106, hlo_119]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ w - x ⬝ᵥ y := by
    rw [show τ' *ᵥ x = P *ᵥ w - y by rw [← hx]; abel, dotProduct_sub]
  have paired_coordinate_locus_1 : x ⬝ᵥ P *ᵥ w = m₁ ⬝ᵥ w - w ⬝ᵥ N *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ w) w]
  have TypeARootRelations : m₁ ⬝ᵥ w = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by
    rw [hw, dotProduct_add]
  have E : Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y) +
      Real.pi * I * (w ⬝ᵥ N *ᵥ w) = Real.pi * I * (x ⬝ᵥ y - m₁ ⬝ᵥ m₂) +
        (Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ m₂)) := by
    rw [S1, paired_coordinate_locus_1, TypeARootRelations]; ring
  calc exp (Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y)) *
        (s * theta_phase_2 τ 0 0 w * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)))
      = exp (Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y) +
          Real.pi * I * (w ⬝ᵥ N *ᵥ w)) * s * theta_phase_2 τ 0 0 w := by
        simp only [Complex.exp_add]; ring
    _ = _ := by rw [E, Complex.exp_add]; ring

private abbrev real_binary_vector (u : Fin g → ℤ) : Fin g → ℂ := fun j => ((u j : ℤ) : ℂ) / 2

private lemma complex_cast_half_of_even_1 {w : Fin g → ℤ} (hw : ∀ i, 2 ∣ w i) :
    complex_of_integer_vector (fun i => w i / 2) = fun i => ((w i : ℤ) : ℂ) / 2 := by
  ext i
  obtain ⟨k, hk⟩ := hw i
  simp only [complex_of_integer_vector, hk, Int.mul_ediv_cancel_left k two_ne_zero]
  push_cast
  ring

private lemma theta_phase_siegel_transform {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h2 : matrix_congruence_condition_2 2 γ) (u v : Fin g → ℤ) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ s : ℂ,
      siegel_factor_condition γ τ s →
        theta_phase_2 (siegel_action γ τ) (real_binary_vector u) (real_binary_vector v) 0 =
          ε * s * theta_phase_2 τ (real_binary_vector u) (real_binary_vector v) 0 := by
  set MultiplicativeBifiltration := complex_of_int_matrix γ.toBlocks₁₁ with h_loc_13737
  set Int_101 := complex_of_int_matrix γ.toBlocks₁₂ with hBc
  set has_scaled_derivative_denominators := complex_of_int_matrix γ.toBlocks₂₁ with h_loc_4856
  set Dc := complex_of_int_matrix γ.toBlocks₂₂ with h_loc_1476
  have hm : ∀ X : Matrix (Fin g) (Fin g) ℤ,
      complex_of_int_matrix (X - 1) = complex_of_int_matrix X - 1 := fun X => by
    ext a b
    by_cases h : a = b <;> simp [complex_of_int_matrix, h]
  have exi_115 : ∀ (X : Matrix (Fin g) (Fin g) ℤ), (∀ i j, 2 ∣ X i j) → ∀ (p : Fin g → ℤ) i,
      2 ∣ (X *ᵥ p) i := fun X hX p i => by
    simp only [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (hX i j).mul_right _
  have hD : ∀ i j, 2 ∣ (γ.toBlocks₂₂ - 1) i j := fun i j => by
    have := h2 (Sum.inr i) (Sum.inr j)
    simpa [toBlocks₂₂, Matrix.one_apply, Matrix.sub_apply] using this
  have hA : ∀ i j, 2 ∣ (γ.toBlocks₁₁ - 1) i j := fun i j => by
    have := h2 (Sum.inl i) (Sum.inl j)
    simpa [toBlocks₁₁, Matrix.one_apply, Matrix.sub_apply] using this
  have hC : ∀ i j, 2 ∣ γ.toBlocks₂₁ i j := fun i j => by
    have := h2 (Sum.inr i) (Sum.inl j)
    simpa [toBlocks₂₁] using this
  have hB : ∀ i j, 2 ∣ γ.toBlocks₁₂ i j := fun i j => by
    have := h2 (Sum.inl i) (Sum.inr j)
    simpa [toBlocks₁₂] using this
  set kronecker_mul_vec_apply_1 : Fin g → ℤ := (γ.toBlocks₂₂ - 1) *ᵥ u - γ.toBlocks₂₁ *ᵥ v with hkv
  set lv : Fin g → ℤ := (γ.toBlocks₁₁ - 1) *ᵥ v - γ.toBlocks₁₂ *ᵥ u with hlv
  have valuation_condition_of_analytic_hypotheses : ∀ i, 2 ∣ kronecker_mul_vec_apply_1 i := fun i => by
    rw [hkv, Pi.sub_apply]; exact dvd_sub (exi_115 _ hD u i) (exi_115 _ hC v i)
  have exc_100 : ∀ i, 2 ∣ lv i := fun i => by
    rw [hlv, Pi.sub_apply]; exact dvd_sub (exi_115 _ hA v i) (exi_115 _ hB u i)
  set k : Fin g → ℤ := fun i => kronecker_mul_vec_apply_1 i / 2
  set l : Fin g → ℤ := fun i => lv i / 2
  set x : Fin g → ℂ := real_binary_vector u + complex_of_integer_vector k with h_arg_1444
  set y : Fin g → ℂ := real_binary_vector v + complex_of_integer_vector l with h_arg_2900
  have hcast : ∀ (X : Matrix (Fin g) (Fin g) ℤ) (p : Fin g → ℤ),
      (fun i => (((X *ᵥ p) i : ℤ) : ℂ) / 2) = complex_of_int_matrix X *ᵥ real_binary_vector p := by
    intro X p; ext i
    simp only [mulVec, dotProduct, complex_of_int_matrix, Matrix.map_apply, real_binary_vector]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hxe : x = Dc *ᵥ real_binary_vector u - has_scaled_derivative_denominators *ᵥ real_binary_vector v := by
    rw [h_arg_1444, complex_cast_half_of_even_1 valuation_condition_of_analytic_hypotheses]
    ext i
    have h1 := congrFun (hcast (γ.toBlocks₂₂ - 1) u) i
    have h2' := congrFun (hcast γ.toBlocks₂₁ v) i
    simp only [hkv, Pi.sub_apply, Int.cast_sub, Pi.add_apply] at h1 h2' ⊢
    rw [sub_div, h1, h2', hm, sub_mulVec, one_mulVec, h_loc_1476, h_loc_4856]
    simp only [Pi.sub_apply, real_binary_vector]
    ring
  have h_loc_11337 : y = MultiplicativeBifiltration *ᵥ real_binary_vector v - Int_101 *ᵥ real_binary_vector u := by
    rw [h_arg_2900, complex_cast_half_of_even_1 exc_100]
    ext i
    have h1 := congrFun (hcast (γ.toBlocks₁₁ - 1) v) i
    have h2' := congrFun (hcast γ.toBlocks₁₂ u) i
    simp only [hlv, Pi.sub_apply, Int.cast_sub, Pi.add_apply] at h1 h2' ⊢
    rw [sub_div, h1, h2', hm, sub_mulVec, one_mulVec, h_loc_13737, hBc]
    simp only [Pi.sub_apply, real_binary_vector]
    ring
  refine ⟨exp (-(2 * Real.pi * I * (x ⬝ᵥ complex_of_integer_vector l))) *
    exp (Real.pi * I * (x ⬝ᵥ y - real_binary_vector u ⬝ᵥ real_binary_vector v)), by
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), fun τ hτ s hs => ?_⟩
  obtain ⟨h_loc_7532, -, hP₁, hP₂, hQ, hN⟩ := period_action_inverse_transpose_unit matrix_group_condition_holds hγ hτ
  have hs' : ∀ w, theta_phase_2 (siegel_transform γ τ) 0 0 ((period_matrix_action γ τ)⁻¹ᵀ *ᵥ w) *
      exp (-(Real.pi * I * (w ⬝ᵥ (has_scaled_derivative_denominatorsᵀ * (period_matrix_action γ τ)⁻¹ᵀ) *ᵥ w))) =
        s * theta_phase_2 τ 0 0 w := fun w => hs w
  change theta_phase_2 (siegel_transform γ τ) (real_binary_vector u) (real_binary_vector v) 0 = _
  generalize (period_matrix_action γ τ)⁻¹ᵀ = P at hs' hP₁ hP₂ hQ hN
  generalize siegel_transform γ τ = τ' at hs' hP₁ hP₂ h_loc_7532 ⊢
  have h_loc_13446 : Pᵀ * has_scaled_derivative_denominators = has_scaled_derivative_denominatorsᵀ * P := by
    have := hN.eq
    rw [transpose_mul, transpose_transpose] at this
    exact this
  have h_loc_18107 : Pᵀ * Dc + Pᵀ * has_scaled_derivative_denominators * τ = 1 := by
    have := congrArg transpose hQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq,
      Matrix.mul_add, ← Matrix.mul_assoc] at this
    exact this
  have h_loc_22298 : Pᵀ * Dc = 1 - has_scaled_derivative_denominatorsᵀ * P * τ := by
    rw [← h_loc_18107, ← h_loc_13446]; abel
  have hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ real_binary_vector u + real_binary_vector v) := by
    rw [hxe, h_loc_11337, mulVec_add, mulVec_mulVec, hP₂, hP₁]
    simp only [mulVec_sub, sub_mulVec, mulVec_mulVec]
    abel
  have hy : Pᵀ *ᵥ x = real_binary_vector u - (has_scaled_derivative_denominatorsᵀ * P) *ᵥ (τ *ᵥ real_binary_vector u + real_binary_vector v) := by
    rw [hxe, mulVec_sub, mulVec_mulVec, mulVec_mulVec, h_loc_22298, h_loc_13446]
    simp only [sub_mulVec, one_mulVec, mulVec_add, mulVec_mulVec]
    abel
  have key := theta_phase_shift_transform hτ.1 h_loc_7532.1 s hs' _ _ x y hx hy
  have hshift : theta_phase_2 τ' x y 0 =
      exp (2 * Real.pi * I * (x ⬝ᵥ complex_of_integer_vector l)) * theta_phase_2 τ' (real_binary_vector u) (real_binary_vector v) 0 := by
    rw [h_arg_2900, theta_phase_integer_translation, h_arg_1444, theta_phase_add_integer_left]
  have hfin : theta_phase_2 τ' (real_binary_vector u) (real_binary_vector v) 0 =
      exp (-(2 * Real.pi * I * (x ⬝ᵥ complex_of_integer_vector l))) * theta_phase_2 τ' x y 0 := by
    rw [hshift, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [hfin, key]
  ring

private lemma theta_binary_characteristic_at_zero (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g 2) :
    theta_value_at_level 2 τ c = theta_phase_2 τ (real_binary_vector fun j => ((c.1 j : ℕ) : ℤ))
      (real_binary_vector fun j => ((c.2 j : ℕ) : ℤ)) 0 := by
  unfold theta_value_at_level
  rw [theta_value_eq_phase]
  congr 1 <;> ext j <;> simp [grid_point, real_binary_vector]

private lemma siegel_mem_period_matrix_set {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    τ ∈ period_matrix_set g := by
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]; ext i j; simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private lemma convex_siegel_domain : Convex ℝ {τ : Matrix (Fin g) (Fin g) ℂ | Siegel_1 τ} := by
  intro x hx y hy a b ha hb hab
  refine ⟨(hx.1.smul a).add (hy.1.smul b), ?_⟩
  have is_unit_of_matrix_base_change : (a • x + b • y).map Complex.im = a • x.map Complex.im + b • y.map Complex.im := by
    ext i j; simp
  rw [is_unit_of_matrix_base_change]
  rcases ha.lt_or_eq with ha' | ha'
  · exact (hx.2.smul ha').add_posSemidef (hy.2.posSemidef.smul hb)
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy.2

private lemma continuous_on_siegel_action {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    ContinuousOn (siegel_action γ) {τ : Matrix (Fin g) (Fin g) ℂ | Siegel_1 τ} := by
  intro τ hτ
  have dif_105 : IsUnit (siegel_action_denominator γ τ).det := (matrix_group_condition_holds g γ hγ τ hτ).1
  have hden : Continuous (siegel_action_denominator γ) := by
    unfold siegel_action_denominator
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt (fun σ => (siegel_action_denominator γ σ)⁻¹) τ := by
    have h1 : ContinuousAt Ring.inverse (siegel_action_denominator γ τ).det := by
      have := NormedRing.inverse_continuousAt dif_105.unit
      rwa [IsUnit.unit_spec] at this
    exact (continuousAt_matrix_inv _ h1).comp hden.continuousAt
  have hnum : Continuous fun σ : Matrix (Fin g) (Fin g) ℂ =>
      (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * σ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ :=
    (continuous_const.matrix_mul continuous_id).add continuous_const
  have : ContinuousAt (siegel_action γ) τ := by
    unfold siegel_action
    exact hnum.continuousAt.mul hinv
  exact this.continuousWithinAt

theorem complex_matrix_condition_holds_2 : complex_matrix_condition_14 := by
  classical
  intro g γ hγ h2
  obtain ⟨σ, ζ, -, orbit_height⟩ :=
    matrix_group_of_polynomial_condition_1 matrix_group_condition_holds g 2 (dvd_refl 2) two_pos γ hγ
  choose ε hε0 hε using fun c : Der_100 g 2 => theta_phase_siegel_transform hγ h2
    (fun j => ((c.1 j : ℕ) : ℤ)) (fun j => ((c.2 j : ℕ) : ℤ))
  have hθ : ∀ τ, Siegel_1 τ → ∀ s, siegel_factor_condition γ τ s → ∀ c,
      theta_value_at_level 2 (siegel_action γ τ) c = ε c * s * theta_value_at_level 2 τ c := by
    intro τ hτ s hs c
    rw [theta_binary_characteristic_at_zero, theta_binary_characteristic_at_zero]
    exact hε c τ hτ s hs
  have dif_105 : ∀ τ, Siegel_1 τ → (siegel_action_denominator γ τ).det ≠ 0 := fun τ hτ =>
    (matrix_group_condition_holds g γ hγ τ hτ).1.ne_zero
  set T : Matrix (Der_100 g 2) (Der_100 g 2) ℂ :=
    fun c d => if d = σ c then ζ c / ε c else 0 with hT
  set S : Set ℂ := ((T.charpoly.roots.map fun r => r ^ 2).toFinset : Set ℂ) with hS
  have h_finite_95 : S.Finite := Finset.finite_toSet _
  have com_102 : ∀ τ, Siegel_1 τ → ∀ s, siegel_factor_condition γ τ s →
      s ^ 2 / (siegel_action_denominator γ τ).det ∈ S := by
    intro τ hτ s hs
    obtain ⟨h, h_loc_110, hrel⟩ := orbit_height τ hτ
    have hd := dif_105 τ hτ
    have h_loc_2601 : h ^ 2 = (siegel_action_denominator γ τ).det := h_loc_110
    have log_height_linear_family : h ≠ 0 := by
      rintro rfl
      exact hd (by rw [← h_loc_2601]; ring)
    set V : Der_100 g 2 → ℂ := fun c => theta_value_at_level 2 τ c with hV
    obtain ⟨c₀, hc₀⟩ := polynomial_rank_condition_holds g 2 (dvd_refl 2) two_pos τ hτ
    have hV0 : V ≠ 0 := fun h0 => hc₀ (congrFun h0 c₀)
    have h_loc_11000 : T *ᵥ V = (s / h) • V := by
      ext c
      have e1 := hθ τ hτ s hs c
      have e2 := hrel c
      have e : ε c * s * V c = h * ζ c * V (σ c) := by
        rw [hV]; rw [← e1]; exact e2
      simp only [mulVec, dotProduct, hT, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (hε0 c) log_height_linear_family]
      linear_combination -e
    have exists_det_difference_representation : (Matrix.scalar _ (s / h) - T) *ᵥ V = 0 := by
      have aev_102 : (Matrix.scalar (Der_100 g 2) (s / h)) *ᵥ V = (s / h) • V := by
        ext c; simp [Matrix.scalar_apply, mulVec_diagonal]
      rw [sub_mulVec, aev_102, h_loc_11000, sub_self]
    have h_loc_2247 : (Matrix.scalar _ (s / h) - T).det = 0 :=
      (Matrix.exists_mulVec_eq_zero_iff).1 ⟨V, hV0, exists_det_difference_representation⟩
    have scaled_root_bound : s / h ∈ T.charpoly.roots := by
      rw [Polynomial.mem_roots (T.charpoly_monic.ne_zero), Polynomial.IsRoot, eval_charpoly]
      exact h_loc_2247
    have : s ^ 2 / (siegel_action_denominator γ τ).det = (s / h) ^ 2 := by
      rw [← h_loc_2601]; field_simp
    rw [this, hS]
    simp only [Finset.coe_sort_coe, Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_coe]
    exact ⟨s / h, scaled_root_bound, rfl⟩
  have huniq : ∀ τ, Siegel_1 τ → ∀ s s', siegel_factor_condition γ τ s → siegel_factor_condition γ τ s' →
      s = s' := by
    intro τ hτ s s' hs hs'
    obtain ⟨c₀, hc₀⟩ := polynomial_rank_condition_holds g 2 (dvd_refl 2) two_pos τ hτ
    have e := (hθ τ hτ s hs c₀).symm.trans (hθ τ hτ s' hs' c₀)
    exact mul_left_cancel₀ (hε0 c₀) (mul_right_cancel₀ hc₀ e)
  set F : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if hτ : Siegel_1 τ then
    (exists_nonzero_siegel_factor hγ h2 hτ).choose ^ 2 / (siegel_action_denominator γ τ).det else 0 with h_loc_13165
  have hF : ∀ τ (hτ : Siegel_1 τ) s, siegel_factor_condition γ τ s →
      F τ = s ^ 2 / (siegel_action_denominator γ τ).det := by
    intro τ hτ s hs
    rw [h_loc_13165]
    simp only [dif_pos hτ]
    rw [huniq τ hτ _ s (exists_nonzero_siegel_factor hγ h2 hτ).choose_spec.2 hs]
  have hdc : Continuous fun τ => (siegel_action_denominator γ τ).det := by
    unfold siegel_action_denominator
    exact ((continuous_const.matrix_mul continuous_id).add continuous_const).matrix_det
  have hcont : ContinuousOn F {τ | Siegel_1 τ} := by
    intro τ₀ h_loc_6163
    obtain ⟨c₀, hc₀⟩ := polynomial_rank_condition_holds g 2 (dvd_refl 2) two_pos τ₀ h_loc_6163
    have h_cont_15 : ContinuousOn (fun τ => theta_value_at_level 2 τ c₀) {τ | Siegel_1 τ} :=
      ((theta_and_divergence_regularity_and_continuity g 2).1 c₀).2.mono fun τ hτ => siegel_mem_period_matrix_set hτ
    have h_cont_119 : ContinuousOn (fun τ => theta_value_at_level 2 (siegel_action γ τ) c₀) {τ | Siegel_1 τ} :=
      ((theta_and_divergence_regularity_and_continuity g 2).1 c₀).2.comp (continuous_on_siegel_action hγ)
        fun τ hτ => siegel_mem_period_matrix_set (matrix_group_condition_holds g γ hγ τ hτ).2.1
    set G : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ =>
      (theta_value_at_level 2 (siegel_action γ τ) c₀ / (ε c₀ * theta_value_at_level 2 τ c₀)) ^ 2 /
        (siegel_action_denominator γ τ).det with h_loc_7129
    have hG : ContinuousWithinAt G {τ | Siegel_1 τ} τ₀ :=
      (((h_cont_119 τ₀ h_loc_6163).div (continuousWithinAt_const.mul (h_cont_15 τ₀ h_loc_6163))
        (mul_ne_zero (hε0 c₀) hc₀)).pow 2).div hdc.continuousWithinAt (dif_105 τ₀ h_loc_6163)
    have hFG : ∀ τ, Siegel_1 τ → theta_value_at_level 2 τ c₀ ≠ 0 → F τ = G τ := by
      intro τ hτ eva_108
      obtain ⟨s, -, hs⟩ := exists_nonzero_siegel_factor hγ h2 hτ
      rw [hF τ hτ s hs, h_loc_7129]
      simp only
      rw [hθ τ hτ s hs c₀]
      have hq : ε c₀ * s * theta_value_at_level 2 τ c₀ / (ε c₀ * theta_value_at_level 2 τ c₀) = s := by
        rw [div_eq_iff (mul_ne_zero (hε0 c₀) eva_108)]; ring
      rw [hq]
    have eva_108 : ∀ᶠ τ in nhdsWithin τ₀ {τ | Siegel_1 τ}, theta_value_at_level 2 τ c₀ ≠ 0 :=
      (h_cont_15 τ₀ h_loc_6163).eventually (isOpen_compl_singleton.mem_nhds hc₀)
    have exi_115 : F =ᶠ[nhdsWithin τ₀ {τ | Siegel_1 τ}] G := by
      filter_upwards [self_mem_nhdsWithin, eva_108] with τ hτ h_ne_zero_179
      exact hFG τ hτ h_ne_zero_179
    exact hG.congr_of_eventuallyEq exi_115 (hFG τ₀ h_loc_6163 hc₀)
  have h_loc_13156 : Siegel_1 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
    refine ⟨Matrix.isSymm_one.smul I, ?_⟩
    have h1 : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [h1]
    exact Matrix.PosDef.one
  have hmaps : Set.MapsTo F {τ | Siegel_1 τ} S := fun τ hτ => by
    obtain ⟨s, -, hs⟩ := exists_nonzero_siegel_factor hγ h2 hτ
    rw [hF τ hτ s hs]
    exact com_102 τ hτ s hs
  refine ⟨F (I • 1), fun τ hτ s hs => ?_⟩
  have hc := convex_siegel_domain.isPreconnected.constant_of_mapsTo h_finite_95.isDiscrete hcont hmaps hτ h_loc_13156
  rw [← hc, hF τ hτ s hs, div_mul_cancel₀ _ (dif_105 τ hτ)]

end w_arith.AbelianHeights_1

