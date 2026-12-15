import P.IntegralSubsetMonomials_M04125
import P.BivariateToIteratedCoeffCoeff_M69071
import P.RootHeightLe_M87598
import P.HouseZero_M69078

noncomputable section
namespace w_arith.IntegralPoints_1.siegel_of_weighted_submodule_criterion
open NumberField Polynomial Module PlaneModel_1
open D.CommonModulusApproximation_1 (abc_height_nonnegative)

section number_field_zeta_condition
variable {K : Type} [Field K] [NumberField K]

theorem height_mul_le_2 (x y : K) : AbcStatement_1.ht (x * y) ≤ AbcStatement_1.ht x + AbcStatement_1.ht y := by
  unfold AbcStatement_1.ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem hei_108 {ι : Type} (s : Finset ι) (x : ι → K) :
    AbcStatement_1.ht (∑ i ∈ s, x i) ≤ s.card + ∑ i ∈ s, AbcStatement_1.ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have h := Height.logHeight₁_sum_le s x
  rw [NumberField.totalWeight_eq_finrank] at h
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg s.card)) hd.le
  unfold AbcStatement_1.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

theorem height_le_of_log_house {a : 𝓞 K} {Λ : ℝ} (h : Real.log (max 1 (house (a : K))) ≤ Λ) : AbcStatement_1.ht (a : K) ≤ Λ + 1 := by
  have h0 : 0 ≤ Λ := le_trans (Real.log_nonneg (le_max_left 1 _)) h
  have h1 := root_height_le_1 (P := X + C a) (Λ := Λ) (t₀ := -(a : K)) (X_add_C_ne_zero a) (fun k => by
    rcases k with _ | _ | k
    · simpa using h
    · simpa [D.CommonModulusApproximation_1.house_one] using h0
    · simpa [coeff_X, D.CommonModulusApproximation_1.house_zero] using h0) (by simp)
  simpa only [AbcStatement_1.ht, Height.logHeight₁_neg] using h1

theorem root_height_le {g : (𝓞 K)[X][X]} (hg : g.Monic) {n : ℕ} {Λ : ℝ} (hs : PlaneModel_1.Sized_1 g n Λ) {t y : K}
    (h : value_1 (RingHom.id K) t y g = 0) :
    AbcStatement_1.ht y ≤ (n + 1) * ((n + 1) * (Λ + 2 + n * AbcStatement_1.ht t)) + 1 := by
  have h0 : 0 ≤ Λ := le_trans (Real.log_nonneg (le_max_left 1 _)) ((hs.2 0).2 0)
  have ht := abc_height_nonnegative t
  rw [value_1, ← eval_map] at h
  refine (height_root_le_coeff_sum (hg.map _).ne_zero h).trans (add_le_add ?_ (by
    linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]))
  refine (Finset.sum_le_card_nsmul _ _ ((n + 1) * (Λ + 2 + n * AbcStatement_1.ht t)) fun i _ => ?_).trans ?_
  · rw [coeff_map, coe_eval₂RingHom, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hs.2 i).1)]
    refine (hei_108 _ _).trans ((add_le_add le_rfl
      (Finset.sum_le_card_nsmul _ _ (Λ + 1 + n * AbcStatement_1.ht t) fun j hj => ?_)).trans (le_of_eq ?_))
    · refine (height_mul_le_2 _ _).trans (add_le_add (height_le_of_log_house ((hs.2 i).2 j)) ?_)
      rw [AbcStatement_1.ht, Height.logHeight₁_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) ht
    · rw [Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (card_supp_le_succ_natDegree _).trans (Nat.succ_le_succ (natDegree_map_le.trans hs.1))

theorem plane_point_coordinate_height_bound {a₀ : 𝓞 K} (ha : a₀ ≠ 0) {Λ : ℝ} (hΛ : Real.log (max 1 (house (a₀ : K))) ≤ Λ) (κ : ℕ)
    (P : Fin 2 → K) (j : Fin 2) :
    AbcStatement_1.ht (P j) ≤ AbcStatement_1.ht (a₀ * P 1) + Λ + 3 + AbcStatement_1.ht (P 0 - κ * P 1) + κ := by
  have ha' : (a₀ : K) ≠ 0 := by exact_mod_cast ha
  have h1 := height_mul_le_2 (a₀ : K)⁻¹ (a₀ * P 1)
  rw [inv_mul_cancel_left₀ ha', show AbcStatement_1.ht (a₀ : K)⁻¹ = AbcStatement_1.ht (a₀ : K) by
    rw [AbcStatement_1.ht, Height.logHeight₁_inv]; rfl] at h1
  have h2 := height_le_of_log_house hΛ
  have h3 := hei_108 Finset.univ ![P 0 - κ * P 1, κ * P 1]
  have h4 := height_mul_le_2 (κ : K) (P 1)
  have h5 := hei_108 (Finset.range κ) fun _ => (1 : K)
  have abv_100 := abc_height_nonnegative (P 0 - κ * P 1)
  have h7 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have h_loc_9582 : AbcStatement_1.ht (1 : K) = 0 := by simp [AbcStatement_1.ht]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_add_cancel, Finset.card_univ,
    Fintype.card_fin, Nat.cast_succ, Nat.cast_zero] at h3
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, h_loc_9582, mul_zero, add_zero] at h5
  fin_cases j
  · show AbcStatement_1.ht (P 0) ≤ _
    linarith
  · show AbcStatement_1.ht (P 1) ≤ _
    linarith

theorem valuation_monic_root_le_one (i : K →+* Alg_100) {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (v : Place_1 Ω) {t y : Ω}
    {g : (𝓞 K)[X][X]} (hg : g.Monic) (h : value_1 ((algebraMap Alg_100 Ω).comp i) t y g = 0) (ht : v.1 t ≤ 1) : v.1 y ≤ 1 := by
  have hc : ∀ a : Alg_100, v.1 (algebraMap Alg_100 Ω a) ≤ 1 := fun a => by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (v.2.2 a ha).le
  let φ : (𝓞 K)[X] →+* v.1.integer := eval₂RingHom
    ((((algebraMap Alg_100 Ω).comp i).comp (algebraMap (𝓞 K) K)).codRestrict v.1.integer fun a => hc _) ⟨t, ht⟩
  refine (Valuation.integer.integers v.1).mem_of_integral ⟨g.map φ, hg.map φ, ?_⟩
  rw [eval₂_map, ← h, value_1]
  congr 1
  exact Polynomial.ringHom_ext (fun a => by simp [φ]; rfl) (by simp [φ]; rfl)

end number_field_zeta_condition

theorem valuation_height_growth_estimate {X n T H Λ κ h : ℝ} (hX : 30 ≤ X) (form_nonneg_of_mem : 0 ≤ n) (hn : n + 1 ≤ X ^ 3) (hκ : κ ≤ X) (hT : 0 ≤ T)
    (hH : 0 ≤ H) (h_le_3902 : 0 ≤ Λ) (hΛ : Λ ≤ X ^ 20 * (H + 1))
    (hh : h ≤ (n + 1) * ((n + 1) * (Λ + 2 + n * T)) + 1 + Λ + 3 + T + κ) : h ≤ X ^ 200 * (1 + H + T) := by
  have h1 : 1 ≤ X := by linarith
  have a1 : X ≤ X ^ 20 := le_self_pow₀ h1 (by norm_num)
  have a2 : X ^ 3 ≤ X ^ 20 := pow_le_pow_right₀ h1 (by norm_num)
  have a3 : X ^ 27 ≤ X ^ 200 := pow_le_pow_right₀ h1 (by norm_num)
  have le_one_sub_inv_mul : 1 ≤ X ^ 3 * X ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h1)
  have e : X ^ 27 * (1 + H + T) = X * (X ^ 3 * X ^ 3 * (X ^ 20 * (1 + H + T))) := by ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a3 (by linarith))
  rw [e]
  generalize X ^ 20 = c at *
  generalize X ^ 3 = b at *
  have u1 : c ≤ c * (1 + H + T) := le_mul_of_one_le_right (by linarith) (by linarith)
  have mem_subfield_of_algebraic_sequence : Λ ≤ c * (1 + H + T) := hΛ.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have triple_sub_one_mul_eq_zero : (n + 1) * T ≤ c * (1 + H + T) := mul_le_mul (by linarith) (by linarith) hT (by linarith)
  have u0 : 0 ≤ n * T := mul_nonneg form_nonneg_of_mem hT
  generalize c * (1 + H + T) = U at *
  have u4 : (n + 1) * ((n + 1) * (Λ + 2 + n * T)) ≤ b * (b * (3 * U)) :=
    mul_le_mul hn (mul_le_mul hn (by linarith) (by positivity) (by linarith)) (by positivity) (by linarith)
  have h_loc_20248 : U ≤ b * b * U := le_mul_of_one_le_left (by linarith) le_one_sub_inv_mul
  have h_loc_7277 : 30 * (b * b * U) ≤ X * (b * b * U) := mul_le_mul_of_nonneg_right hX (by linarith)
  nlinarith

theorem degree_add_error_le_scaled_height {X δ H Λ g l : ℝ} (hδ : 2 ≤ δ) (hX : 15 * δ ≤ X) (hH : 0 ≤ H) (h_le_3902 : 0 ≤ Λ)
    (hΛ : Λ ≤ X ^ 20 * (H + 1)) (hg : g ≤ (14 * δ ^ 8 + δ + 2) ^ 14 * ((δ + 2) ^ 12 * (Λ + 1) + Λ + 1))
    (hl : l ≤ 2 * δ ^ 4) : g + l ≤ X ^ 200 * (1 + H) := by
  have h1 : 1 ≤ X := by linarith
  have evr_100 : δ ≤ δ ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
  have blm_100 : δ ^ 4 ≤ δ ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have def_100 : (15 * δ) ^ 8 ≤ X ^ 8 := pow_le_pow_left₀ (by linarith) hX 8
  rw [mul_pow] at def_100
  have par_102 : (14 * δ ^ 8 + δ + 2) ^ 14 ≤ (X ^ 8) ^ 14 := pow_le_pow_left₀ (by positivity) (by linarith) 14
  have auxiliary_height_bound : (δ + 2) ^ 12 ≤ X ^ 12 := pow_le_pow_left₀ (by linarith) (by linarith) 12
  have polynomial_matrix_data_1 : X ^ 8 ≤ X ^ 20 := pow_le_pow_right₀ h1 (by norm_num)
  have ideal_polynomial_data : X ^ 145 ≤ X ^ 200 := pow_le_pow_right₀ h1 (by norm_num)
  have hlo_149 : 1 ≤ X ^ 12 := one_le_pow₀ h1
  have assemble_block_matrix : 1 ≤ (X ^ 8) ^ 14 := one_le_pow₀ (one_le_pow₀ h1)
  have e : X ^ 145 * (1 + H) = X * ((X ^ 8) ^ 14 * (X ^ 12 * (X ^ 20 * (H + 1)))) := by ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ideal_polynomial_data (by linarith))
  rw [e]
  have u1 : X ^ 20 ≤ X ^ 20 * (H + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
  generalize X ^ 20 * (H + 1) = V at *
  have mem_subfield_of_algebraic_sequence : V ≤ X ^ 12 * V := le_mul_of_one_le_left (by linarith) hlo_149
  have triple_sub_one_mul_eq_zero : (δ + 2) ^ 12 * (Λ + 1) ≤ X ^ 12 * (2 * V) := mul_le_mul auxiliary_height_bound (by linarith) (by linarith) (by linarith)
  have u4 := hg.trans (mul_le_mul par_102 (show _ ≤ 4 * (X ^ 12 * V) by linarith) (by positivity) (by linarith))
  have h_loc_20248 : X ^ 12 * V ≤ (X ^ 8) ^ 14 * (X ^ 12 * V) := le_mul_of_one_le_left (by linarith) assemble_block_matrix
  have h_loc_7277 := mul_le_mul_of_nonneg_right (show 30 ≤ X by linarith) (show 0 ≤ (X ^ 8) ^ 14 * (X ^ 12 * V) by linarith)
  rw [mul_left_comm] at u4
  generalize (X ^ 8) ^ 14 * (X ^ 12 * V) = Z at *
  generalize X ^ 12 * V = Y at *
  linarith

end w_arith.IntegralPoints_1.siegel_of_weighted_submodule_criterion
