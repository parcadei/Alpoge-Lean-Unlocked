import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace LevelSevenPolynomials

theorem exists_lex_value (γ : Γ) :
    γ = 0 ∨ ∃ (r : ℝ) (n : ℤ), γ = ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rcases eq_or_ne γ 0 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
      (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
    conv_lhs => rw [← WithZero.coe_unzero h]
    rfl

theorem real_coordinate_mk_1 (r : ℝ) (n : ℤ) :
    eta_100 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold eta_100
  split_ifs with h
  · exact absurd h WithZero.coe_ne_zero
  · rw [WithZero.unzero_coe]
    rfl

theorem order_of_add_lex (r : ℝ) (n : ℤ) :
    sum_109 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold sum_109
  split_ifs with h
  · exact absurd h WithZero.coe_ne_zero
  · rw [WithZero.unzero_coe]
    rfl

theorem map_eq_of_log_eq : ∃ φ : Γ →*₀ Γ, Monotone φ ∧ (∀ γ, sum_109 γ = 0 → φ γ = γ) ∧
    ∀ a b : Γ, eta_100 a = eta_100 b → (a = 0 ↔ b = 0) → φ a = φ b := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
        congr 1 }
  have hf : Monotone f := by
    intro x y hxy
    have hxy' := Multiplicative.toAdd_le.mpr hxy
    rw [← Multiplicative.toAdd_le]
    show (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)) : ℝ ×ₗ ℤ) ≤
      toLex ((ofLex (Multiplicative.toAdd y)).1, (0 : ℤ))
    rw [Prod.Lex.toLex_le_toLex']
    exact ⟨Prod.Lex.monotone_fst (Multiplicative.toAdd x) (Multiplicative.toAdd y) hxy',
      fun _ => le_rfl⟩
  have uniform_intermediate_valuation_condition_1 : ∀ (r : ℝ) (n : ℤ), WithZero.map' f ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := fun r n => rfl
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, fun γ hγ => ?_, fun a b hab hz => ?_⟩
  · rcases exists_lex_value γ with h | ⟨r, n, rfl⟩
    · rw [h]; rfl
    · rw [order_of_add_lex] at hγ
      have hn : n = 0 := by omega
      rw [uniform_intermediate_valuation_condition_1, hn]
  · rcases exists_lex_value a with ha | ⟨r, n, rfl⟩
    · have hb : b = 0 := hz.mp ha
      rw [ha, hb]
    · rcases exists_lex_value b with hb | ⟨r', n', rfl⟩
      · exact absurd (hz.mpr hb) WithZero.coe_ne_zero
      · rw [real_coordinate_mk_1, real_coordinate_mk_1] at hab
        rw [uniform_intermediate_valuation_condition_1, uniform_intermediate_valuation_condition_1, hab]

theorem derivation_change_estimate (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) :
    S.w d 2 < 1 ∧ S.wei_121 2 < 1 ∧
      ∀ v : Fin 4 → F, o153732 D S.wei_121 v < f670928 D S.wei_121 v → o153732 D (S.w d) v < f670928 D (S.w d) v := by
  obtain ⟨φ, h_measurable_34, h_arg_10476, h_loc_13238⟩ := map_eq_of_log_eq
  have hw : ∀ g, φ (S.w d g) = S.wei_121 g := by
    intro g
    rw [h_loc_13238 (S.w d g) (S.wei_121 g) (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])]
    exact h_arg_10476 _ (S.sum_compl_eq_zero_1 g)
  have h2 : S.w d 2 = S.wei_121 2 := by
    have hc := S.const d 2
    rw [map_ofNat] at hc
    rw [← h_arg_10476 _ hc, hw]
  have hs : S.wei_121 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  refine ⟨h2 ▸ hs, hs, fun v wed_100 => ?_⟩
  have analytic_polynomial_condition_of_special_linear : (⊥ : Γ) = 0 := rfl
  have hbot : φ ⊥ = ⊥ := by rw [analytic_polynomial_condition_of_special_linear, map_zero]
  have hsup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y := fun x y => h_measurable_34.map_sup x y
  have hnA : φ (n746359 (S.w d) v) = n746359 S.wei_121 v := by
    unfold w_arith.PolyValuations.n746359
    rw [Finset.apply_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun i _ => hw (v i)
  have hpp : ∀ i j, φ (pp D (S.w d) v i j) = pp D S.wei_121 v i j := by
    intro i j
    unfold w_arith.LevelSeven_1.pp
    rw [map_div₀, map_pow, hw, hnA]
  have hep : φ (f670928 D (S.w d) v) = f670928 D S.wei_121 v := by
    unfold w_arith.LevelSeven_1.f670928
    rw [Finset.apply_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun c _ => hpp c.1 c.2
  have hnn : φ (o153732 D (S.w d) v) = o153732 D S.wei_121 v := by
    unfold w_arith.LevelSeven_1.o153732
    rw [hsup, hpp, hpp]
  by_contra h
  have hle := h_measurable_34 (not_lt.mp h)
  rw [hep, hnn] at hle
  exact absurd wed_100 (not_lt.mpr hle)

theorem corrected_derivation_determinant (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    sec_103 D δ' g h - sec_103 D δ g h =
      ((δ' g - δ g - φ * D g) / g * exists_integral_adjoint_separator D h - (δ' h - δ h - φ * D h) / h * exists_integral_adjoint_separator D g) / 2 := by
  unfold sec_103 symbol exists_integral_adjoint_separator
  rw [← sub_div]
  congr 1
  field_simp
  ring

theorem dyadic_fiber_estimate_1 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g h : F) :
    S.wei_121 (sec_103 D (S.δ d) g h - sec_103 D S.δ0 g h) ≤ max (S.wei_121 (exists_integral_adjoint_separator D g)) (S.wei_121 (exists_integral_adjoint_separator D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  by_cases hg : g = 0
  · simp [hg, sec_103, symbol]
  by_cases hh : h = 0
  · simp [hh, sec_103, symbol]
  by_cases h2 : (2 : F) = 0
  · rw [corrected_derivation_determinant K F D S.δ0 (S.δ d) φ g h hg hh, h2, div_zero, map_zero]
    exact zero_le
  have exists_norm_reduction : 0 < S.wei_121 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h2)
  have he : ∀ x : F, x ≠ 0 → S.wei_121 ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.wei_121 2 := by
    intro x hx
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact hφ x
  rw [corrected_derivation_determinant K F D S.δ0 (S.δ d) φ g h hg hh, map_div₀, div_le_iff₀ exists_norm_reduction]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' (he g hg) (le_max_right _ _)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' (he h hh) (le_max_left _ _)

theorem map_congr_of_log : ∃ ρ : Γ →*₀ WithZero (Multiplicative ℝ), Monotone ρ ∧
    (∀ x y : Γ, ρ x = ρ y → eta_100 x = eta_100 y) ∧
    (∀ x y : Γ, (x = 0 ↔ y = 0) → eta_100 x = eta_100 y → ρ x = ρ y) := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1 ≤
      Multiplicative.ofAdd (ofLex (Multiplicative.toAdd y)).1
    rw [Multiplicative.ofAdd_le]
    exact Prod.Lex.monotone_fst _ _ hxy
  have hlg : ∀ a : Multiplicative (ℝ ×ₗ ℤ), eta_100 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
    intro a
    unfold eta_100
    simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, ?_, ?_⟩
  · intro x y h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · simp [WithZero.map'_coe] at h
    · simp [WithZero.map'_coe] at h
    · rename_i a b
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj] at h
      rw [hlg, hlg]
      exact Multiplicative.ofAdd.injective h
  · intro x y hz h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · exact absurd (hz.1 rfl) WithZero.coe_ne_zero
    · exact absurd (hz.2 rfl) WithZero.coe_ne_zero
    · rename_i a b
      rw [hlg, hlg] at h
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj]
      show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd a)).1 =
        Multiplicative.ofAdd (ofLex (Multiplicative.toAdd b)).1
      rw [h]

theorem map_valuation_expression_congr {F : Type} [Field F] {K : Type} [Field K] [Algebra K F]
    (D : Derivation K F F) (ρ : Γ →*₀ WithZero (Multiplicative ℝ)) (hm : Monotone ρ)
    (w w' : Valuation F Γ) (hw : ∀ g, ρ (w g) = ρ (w' g)) (v : Fin 4 → F) (X : F) :
    ρ (f670928 D w v) = ρ (f670928 D w' v) ∧
      ρ (w ((∏ i, v i) * X ^ 7) / n746359 w v ^ 4) = ρ (w' ((∏ i, v i) * X ^ 7) / n746359 w' v ^ 4) := by
  have hsup : ∀ {ι : Type} (s : Finset ι) (f : ι → Γ), ρ (s.sup f) = s.sup (ρ ∘ f) :=
    fun s f => Finset.apply_sup_eq_sup_comp_of_linearOrder ρ hm (map_zero ρ)
  have hn : ρ (n746359 w v) = ρ (n746359 w' v) := by
    unfold n746359; rw [hsup, hsup]; congr 1; funext i; exact hw _
  refine ⟨?_, ?_⟩
  · unfold f670928; rw [hsup, hsup]; congr 1; funext c
    simp only [Function.comp, pp, map_div₀, map_pow, hn, hw]
  · rw [map_div₀, map_div₀, map_pow, map_pow, hn, hw]

theorem product_seventh_power_bound {F : Type} [Field F] {K : Type} [Field K] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (X : F)
    (h : w X ≤ max (w (exists_integral_adjoint_separator D (v 1 / v 3))) (w (exists_integral_adjoint_separator D (v 2 / v 3)))) :
    w ((∏ i, v i) * X ^ 7) / n746359 w v ^ 4 ≤ f670928 D w v := by
  have hn : ∀ i, w (v i) ≤ n746359 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hpe : ∀ i j, pp D w v i j ≤ f670928 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  by_cases hN : n746359 w v = 0
  · rw [hN, zero_pow (by norm_num), div_zero]; exact zero_le
  have hN2 : (0 : Γ) < n746359 w v ^ 2 := pow_pos (zero_lt_iff.2 hN) 2
  have hq : ∀ a b, w (v a) * w (v b) / n746359 w v ^ 2 ≤ 1 := fun a b =>
    (div_le_one₀ hN2).2 (by rw [sq]; exact mul_le_mul' (hn a) (hn b))
  have h4 : n746359 w v ^ 4 = n746359 w v ^ 2 * n746359 w v ^ 2 := by rw [← pow_add]
  rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  rcases le_total (w (exists_integral_adjoint_separator D (v 1 / v 3))) (w (exists_integral_adjoint_separator D (v 2 / v 3))) with h1 | h1
  · rw [max_eq_right h1] at h
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w X ^ 7 / n746359 w v ^ 4
        ≤ w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (exists_integral_adjoint_separator D (v 2 / v 3)) ^ 7 / n746359 w v ^ 4 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
      _ = pp D w v 2 3 * (w (v 0) * w (v 1) / n746359 w v ^ 2) := by
          unfold pp; rw [div_mul_div_comm, ← h4, map_mul, map_mul, map_pow]; congr 1
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ pp D w v 2 3 * 1 := mul_le_mul_right (hq 0 1) _
      _ ≤ f670928 D w v := by rw [mul_one]; exact hpe 2 3
  · rw [max_eq_left h1] at h
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w X ^ 7 / n746359 w v ^ 4
        ≤ w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 / n746359 w v ^ 4 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
      _ = pp D w v 1 3 * (w (v 0) * w (v 2) / n746359 w v ^ 2) := by
          unfold pp; rw [div_mul_div_comm, ← h4, map_mul, map_mul, map_pow]; congr 1
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ pp D w v 1 3 * 1 := mul_le_mul_right (hq 0 2) _
      _ ≤ f670928 D w v := by rw [mul_one]; exact hpe 1 3

theorem directional_root_relation (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    eta_100 (max (f670928 D (S.w d) v) (jacobian_matrix_identity D (S.w d) (S.δ d) v)) = eta_100 (max (f670928 D S.wei_121 v) (jacobian_matrix_identity D S.wei_121 S.δ0 v)) := by
  obtain ⟨ρ, hm, hlg, hρ⟩ := map_congr_of_log
  apply hlg
  have hw : ∀ g, ρ (S.w d g) = ρ (S.wei_121 g) := fun g =>
    hρ _ _ (by rw [Valuation.zero_iff, Valuation.zero_iff]) (S.size d g)
  have hw0 : ∀ g, ρ (S.wei_121 g) = ρ (S.wei_121 g) := fun _ => rfl
  set first_variable_not_mem_ideal := sec_103 D S.δ0 (v 1 / v 3) (v 2 / v 3) with h_loc_24386
  set h_loc_23597 := sec_103 D (S.δ d) (v 1 / v 3) (v 2 / v 3) with h_mem_1673
  have h_loc_2026 : jacobian_matrix_identity D (S.w d) (S.δ d) v = S.w d ((∏ i, v i) * h_loc_23597 ^ 7) / n746359 (S.w d) v ^ 4 := rfl
  have hj0 : jacobian_matrix_identity D S.wei_121 S.δ0 v = S.wei_121 ((∏ i, v i) * first_variable_not_mem_ideal ^ 7) / n746359 S.wei_121 v ^ 4 := rfl
  obtain ⟨he, h_loc_13677⟩ := map_valuation_expression_congr D ρ hm (S.w d) S.wei_121 hw v h_loc_23597
  rw [hm.map_max, hm.map_max, he, h_loc_2026, h_loc_13677, hj0]
  have hB : S.wei_121 (h_loc_23597 - first_variable_not_mem_ideal) ≤ max (S.wei_121 (exists_integral_adjoint_separator D (v 1 / v 3))) (S.wei_121 (exists_integral_adjoint_separator D (v 2 / v 3))) :=
    dyadic_fiber_estimate_1 K F D S d (v 1 / v 3) (v 2 / v 3)
  by_cases hc : max (S.wei_121 (exists_integral_adjoint_separator D (v 1 / v 3))) (S.wei_121 (exists_integral_adjoint_separator D (v 2 / v 3))) < S.wei_121 first_variable_not_mem_ideal
  · have hx : S.wei_121 h_loc_23597 = S.wei_121 first_variable_not_mem_ideal := by
      have := Valuation.map_add_eq_of_lt_left S.wei_121 (lt_of_le_of_lt hB hc)
      rwa [add_sub_cancel] at this
    rw [map_mul, map_mul, map_pow, map_pow, hx]
  · push Not at hc
    have hd : S.wei_121 h_loc_23597 ≤ max (S.wei_121 (exists_integral_adjoint_separator D (v 1 / v 3))) (S.wei_121 (exists_integral_adjoint_separator D (v 2 / v 3))) := by
      have := Valuation.map_add S.wei_121 first_variable_not_mem_ideal (h_loc_23597 - first_variable_not_mem_ideal)
      rw [add_sub_cancel] at this
      exact this.trans (max_le hc hB)
    rw [max_eq_left (hm (product_seventh_power_bound D S.wei_121 v h_loc_23597 hd)),
      max_eq_left (hm (product_seventh_power_bound D S.wei_121 v first_variable_not_mem_ideal hc))]

theorem real_coordinate_pow_1 (γ : Γ) (n : ℕ) (hn : n ≠ 0) : eta_100 (γ ^ n) = n * eta_100 γ := by
  by_cases h : γ = 0
  · subst h; simp [eta_100, zero_pow hn]
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
    rw [← WithZero.coe_pow]
    simp [eta_100, toAdd_pow]

theorem ratio_multiplier_max {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    eta_100 (max a b) = max (eta_100 a) (eta_100 b) := by
  have key : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → x ≤ y → eta_100 x ≤ eta_100 y := by
    intro x y hx hy hxy
    obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    simp only [eta_100, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
    exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hxy))
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (key a b ha hb h)]
  · rw [max_eq_left h, max_eq_left (key b a hb ha h)]

theorem real_coordinate_sup_four (f : Fin 4 → Γ) (hf : ∀ k, f k ≠ 0) :
    eta_100 (Finset.univ.sup f) = max (eta_100 (f 0)) (max (eta_100 (f 1)) (max (eta_100 (f 2)) (eta_100 (f 3)))) := by
  have hs : Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      fin_cases k <;> simp
    · simp only [max_le_iff]
      exact ⟨Finset.le_sup (Finset.mem_univ _), Finset.le_sup (Finset.mem_univ _),
        Finset.le_sup (Finset.mem_univ _), Finset.le_sup (Finset.mem_univ _)⟩
  have eva_108 : ∀ a b : Γ, a ≠ 0 → max a b ≠ 0 := fun a b ha h =>
    ha (le_antisymm (h ▸ le_max_left a b) zero_le')
  rw [hs, ratio_multiplier_max (hf 0) (eva_108 _ _ (hf 1)), ratio_multiplier_max (hf 1) (eva_108 _ _ (hf 2)),
    ratio_multiplier_max (hf 2) (hf 3)]

theorem max_entry_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem differential_height_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [max_entry_comp_perm]; rfl
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem derivation_bound_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) : f670928 D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.mat_109
  have hij : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
  have hom : exists_integral_adjoint_separator D (u i / u j) ≠ 0 := div_ne_zero h hij
  have hnA : n746359 w u ≠ 0 := by
    intro h0
    have : w (u 0) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    rw [h0] at this
    exact (Valuation.ne_zero_iff w).mpr (hu.ne 0) (le_antisymm this zero_le')
  have hpp : pp D w u i j ≠ 0 := by
    unfold pp
    refine div_ne_zero ?_ (pow_ne_zero _ hnA)
    exact (Valuation.ne_zero_iff w).mpr
      (mul_ne_zero (mul_ne_zero (hu.ne i) (hu.ne j)) (pow_ne_zero _ hom))
  intro h0
  have : pp D w u i j ≤ f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  rw [h0] at this
  exact hpp (le_antisymm this zero_le')

theorem jacobian_sup_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) =
      Finset.univ.sup fun k =>
        max (f670928 D w (u ∘ Equiv.swap 0 k)) (jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) := by
  simp only [differential_height_perm]
  rw [show (fun k : Fin 4 => max (f670928 D w u) (jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k))) =
      (fun _ : Fin 4 => f670928 D w u) ⊔ (fun k : Fin 4 => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) from rfl,
    Finset.sup_sup, Finset.sup_const Finset.univ_nonempty]

theorem transformed_fiber_valuation_estimate (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (int_109 : ¬ exists_transformed_value_lt_threshold D (S.w d) u) :
    eta_100 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) = eta_100 (arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) := by
  have h_diff : ¬ exists_transformed_value_lt_threshold D S.wei_121 u := by
    rintro ⟨i, hi⟩
    apply int_109
    refine ⟨i, ?_⟩
    have h1 : o153732 D S.wei_121 (mul_eq_map_inv_of_inv_eq i u) < f670928 D S.wei_121 (mul_eq_map_inv_of_inv_eq i u) := by
      rw [show mul_eq_map_inv_of_inv_eq i u = u ∘ Equiv.swap 1 i.succ from rfl, differential_height_perm]; exact hi
    have h2 := (derivation_change_estimate K F D S d).2.2 _ h1
    rwa [show mul_eq_map_inv_of_inv_eq i u = u ∘ Equiv.swap 1 i.succ from rfl, differential_height_perm] at h2
  have eva_108 : ∀ (w : Valuation F Γ) (δ : F → F) (k : Fin 4),
      max (f670928 D w (u ∘ Equiv.swap 0 k)) (jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) ≠ 0 := by
    intro w δ k h
    rw [differential_height_perm] at h
    exact derivation_bound_ne_zero D w u hu (le_antisymm (h ▸ le_max_left _ _) zero_le')
  unfold arithmetic_compatibility_of_three_comparisons
  rw [dif_neg int_109, dif_neg h_diff, real_coordinate_pow_1 _ _ (by norm_num),
    real_coordinate_pow_1 _ _ (by norm_num), jacobian_sup_swap, jacobian_sup_swap,
    real_coordinate_sup_four _ (eva_108 _ _), real_coordinate_sup_four _ (eva_108 _ _)]
  simp only [directional_root_relation K F D S d]

def valuation_weight (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (eta_100 γ)

theorem log_coord_coe (x : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [eta_100]

theorem order_coe_eq_neg_snd_1 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    sum_109 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [sum_109]

theorem valuation_weight_coe (x : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_weight (x : Γ) = Real.exp (ofLex (Multiplicative.toAdd x)).1 := by
  simp [valuation_weight, log_coord_coe]

theorem valuation_weight_zero : valuation_weight 0 = 0 := by simp [valuation_weight]

theorem valuation_weight_nonneg (γ : Γ) : 0 ≤ valuation_weight γ := by
  unfold valuation_weight; split_ifs <;> positivity

theorem valuation_weight_pos {γ : Γ} (h : γ ≠ 0) : 0 < valuation_weight γ := by
  simp [valuation_weight, h, Real.exp_pos]

theorem valuation_weight_mul (a b : Γ) :
    valuation_weight (a * b) = valuation_weight a * valuation_weight b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [valuation_weight]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [valuation_weight]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [valuation_weight_coe, toAdd_mul, ofLex_add, Prod.fst_add, Real.exp_add]

theorem valuation_weight_one : valuation_weight 1 = 1 := by
  rw [← WithZero.coe_one, valuation_weight_coe]
  simp

theorem valuation_weight_inv (a : Γ) : valuation_weight a⁻¹ = (valuation_weight a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [valuation_weight]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  simp only [valuation_weight_coe, toAdd_inv, ofLex_neg, Prod.fst_neg, Real.exp_neg]

theorem valuation_weight_div (a b : Γ) :
    valuation_weight (a / b) = valuation_weight a / valuation_weight b := by
  rw [div_eq_mul_inv, valuation_weight_mul, valuation_weight_inv, div_eq_mul_inv]

theorem valuation_weight_pow_1 (a : Γ) (n : ℕ) : valuation_weight (a ^ n) = valuation_weight a ^ n := by
  induction n with
  | zero => simp [valuation_weight_one]
  | succ n ih => rw [pow_succ, valuation_weight_mul, ih, pow_succ]

theorem valuation_weight_monotone : Monotone valuation_weight := by
  intro a b h
  rcases eq_or_ne a 0 with rfl | ha
  · rw [valuation_weight_zero]; exact valuation_weight_nonneg b
  have hb : b ≠ 0 := by
    rintro rfl; exact ha (le_antisymm h zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [valuation_weight_coe, valuation_weight_coe]
  exact Real.exp_le_exp.2 (Prod.Lex.monotone_fst _ _ (WithZero.coe_le_coe.1 h))

theorem valuation_weight_max (a b : Γ) :
    valuation_weight (max a b) = max (valuation_weight a) (valuation_weight b) :=
  valuation_weight_monotone.map_max

theorem valuation_weight_min (a b : Γ) :
    valuation_weight (min a b) = min (valuation_weight a) (valuation_weight b) :=
  valuation_weight_monotone.map_min

theorem valuation_weight_lt_of_order_eq {a b : Γ} (h : a < b) (ho : sum_109 a = sum_109 b) :
    valuation_weight a < valuation_weight b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rcases eq_or_ne a 0 with rfl | ha
  · rw [valuation_weight_zero]; exact valuation_weight_pos hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [order_coe_eq_neg_snd_1, order_coe_eq_neg_snd_1, neg_inj] at ho
  rw [valuation_weight_coe, valuation_weight_coe]
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.1 h
  rcases Prod.Lex.lt_iff.1 hxy with h1 | ⟨-, h2⟩
  · exact Real.exp_lt_exp.2 h1
  · exact absurd ho (ne_of_lt h2)

theorem real_coordinate_eq_log_weight (a : Γ) : eta_100 a = Real.log (valuation_weight a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [eta_100, valuation_weight]
  · simp [valuation_weight, ha]

theorem weight_sup_congr {ι : Type} [Fintype ι] [Nonempty ι] (f g : ι → Γ)
    (h : ∀ i, valuation_weight (f i) = valuation_weight (g i)) :
    valuation_weight (Finset.univ.sup f) = valuation_weight (Finset.univ.sup g) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty g
  apply le_antisymm
  · rw [hi, h i]
    exact valuation_weight_monotone (Finset.le_sup (f := g) (Finset.mem_univ i))
  · rw [hj, ← h j]
    exact valuation_weight_monotone (Finset.le_sup (f := f) (Finset.mem_univ j))

theorem valuation_weight_direction {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : F) :
    valuation_weight (S.w d g) = valuation_weight (S.wei_121 g) := by
  by_cases hg : g = 0
  · simp [hg]
  · have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have h2 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    simp only [valuation_weight, if_neg h1, if_neg h2, S.size d g]

theorem strict_value_weight_lt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) {g h : F} (hgh : S.wei_121 g < S.wei_121 h) :
    valuation_weight (S.wei_121 g) < valuation_weight (S.wei_121 h) :=
  valuation_weight_lt_of_order_eq hgh ((S.sum_compl_eq_zero_1 g).trans (S.sum_compl_eq_zero_1 h).symm)

theorem valuation_weight_tuple_congr {F : Type} [Field F] (w w' : Valuation F Γ)
    (hw : ∀ g, valuation_weight (w g) = valuation_weight (w' g))
    (u : Fin 4 → F) : valuation_weight (n746359 w u) = valuation_weight (n746359 w' u) :=
  weight_sup_congr _ _ fun i => hw (u i)

theorem valuation_weight_minor_congr {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, valuation_weight (w g) = valuation_weight (w' g))
    (u : Fin 4 → F) (i j : Fin 4) :
    valuation_weight (pp D w u i j) = valuation_weight (pp D w' u i j) := by
  unfold pp
  rw [valuation_weight_div, valuation_weight_div, valuation_weight_pow_1, valuation_weight_pow_1, hw,
    valuation_weight_tuple_congr w w' hw]

theorem valuation_weight_derivation_congr {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, valuation_weight (w g) = valuation_weight (w' g))
    (u : Fin 4 → F) : valuation_weight (f670928 D w u) = valuation_weight (f670928 D w' u) :=
  weight_sup_congr _ _ fun c => valuation_weight_minor_congr D w w' hw u c.1 c.2

theorem valuation_weight_minor_congr_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, valuation_weight (w g) = valuation_weight (w' g))
    (u : Fin 4 → F) : valuation_weight (o153732 D w u) = valuation_weight (o153732 D w' u) := by
  unfold o153732
  rw [valuation_weight_max, valuation_weight_max, valuation_weight_minor_congr D w w' hw, valuation_weight_minor_congr D w w' hw]

theorem valuation_weight_height_congr {F : Type} [Field F] (w w' : Valuation F Γ)
    (hw : ∀ g, valuation_weight (w g) = valuation_weight (w' g))
    (u : Fin 4 → F) : valuation_weight (scaled_from_cols_weight_le w u) = valuation_weight (scaled_from_cols_weight_le w' u) := by
  unfold scaled_from_cols_weight_le
  simp only [valuation_weight_div, valuation_weight_min, valuation_weight_max, hw, valuation_weight_tuple_congr w w' hw]

theorem jacobian_weight_max_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (h : SquareCornerBounds D w u) :
    valuation_weight (strict_valuation_product_bounds D w δ u) =
      max (max ((valuation_weight (f670928 D w u) * valuation_weight (o153732 D w u)) ^ 7)
        (((valuation_weight (w (u 0 + u 1)) / valuation_weight (n746359 w u)) ^ 7 *
          valuation_weight (f670928 D w u) ^ 2 / valuation_weight (scaled_from_cols_weight_le w u) ^ 5) ^ 7))
      (max ((valuation_weight (scaled_from_cols_weight_le w u) * valuation_weight (f670928 D w u)) ^ 6 *
          (valuation_weight (w (∏ i, u i)) * valuation_weight (w (distinguished_field_element_5 D δ u)) ^ 7 *
            valuation_weight (n746359 w u) ^ 3) ^ 8)
        ((valuation_weight (w (∏ i, u i)) * valuation_weight (w (distinguished_field_element_5 D δ u)) ^ 7 *
            valuation_weight (n746359 w u) ^ 3) ^ 14)) := by
  simp only [strict_valuation_product_bounds, valuation_threshold_1, if_pos h, map_mul, map_pow, valuation_weight_max, valuation_weight_mul,
    valuation_weight_pow_1, valuation_weight_div]

theorem log_deriv_add_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h0 : u 0 ≠ 0) (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0)
    (hb : u 0 + u 1 ≠ 0) :
    (u 0 + u 1) * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) =
      u 0 * exists_integral_adjoint_separator D (u 0 / u 1) + (u 0 + u 1) * exists_integral_adjoint_separator D (u 1 / u 3) := by
  simp only [exists_integral_adjoint_separator, Derivation.leibniz_div, smul_eq_mul, map_add]
  field_simp
  ring

theorem log_deriv_add_div_neg {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h2 : u 2 ≠ 0) (h3 : u 3 ≠ 0)
    (hb : u 0 + u 1 ≠ 0) (hs : u 0 + u 1 + u 2 + u 3 = 0) :
    (u 0 + u 1) * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) = -(u 2 * exists_integral_adjoint_separator D (u 2 / u 3)) := by
  have e : u 0 + u 1 = -u 2 - u 3 := by linear_combination hs
  rw [e] at hb ⊢
  simp only [exists_integral_adjoint_separator, Derivation.leibniz_div, smul_eq_mul, map_sub, map_neg]
  field_simp
  ring

theorem max_power_comparison (E n s t Y : ℝ) (hn : 0 ≤ n) (h_loc_10796 : n ≤ E) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : 0 ≤ t) (mem_base_of_mem_dvr_localizations : t ≤ 1) (hY : 0 ≤ Y) (h_le_1457 : Y ≤ max (t ^ 7 * s * E) n) :
    max ((s * E) ^ 6 * Y ^ 8) (Y ^ 14) ≤ max ((E * n) ^ 7) ((t ^ 7 * s ^ 2 * E ^ 2) ^ 7) := by
  have hE : 0 ≤ E := hn.trans h_loc_10796
  rcases le_max_iff.1 h_le_1457 with h | h
  · have h_le_210 : t ^ 56 ≤ t ^ 49 := pow_le_pow_of_le_one ht mem_base_of_mem_dvr_localizations (by norm_num)
    have h_le_2129 : t ^ 98 ≤ t ^ 49 := pow_le_pow_of_le_one ht mem_base_of_mem_dvr_localizations (by norm_num)
    refine le_max_of_le_right (max_le ?_ ?_)
    · calc (s * E) ^ 6 * Y ^ 8 ≤ (s * E) ^ 6 * (t ^ 7 * s * E) ^ 8 := by gcongr
        _ = t ^ 56 * (s ^ 14 * E ^ 14) := by ring
        _ ≤ t ^ 49 * (s ^ 14 * E ^ 14) := by gcongr
        _ = (t ^ 7 * s ^ 2 * E ^ 2) ^ 7 := by ring
    · calc Y ^ 14 ≤ (t ^ 7 * s * E) ^ 14 := by gcongr
        _ = t ^ 98 * (s ^ 14 * E ^ 14) := by ring
        _ ≤ t ^ 49 * (s ^ 14 * E ^ 14) := by gcongr
        _ = (t ^ 7 * s ^ 2 * E ^ 2) ^ 7 := by ring
  · refine le_max_of_le_left (max_le ?_ ?_)
    · calc (s * E) ^ 6 * Y ^ 8 ≤ (1 * E) ^ 6 * n ^ 8 := by gcongr
        _ = E ^ 6 * n * n ^ 7 := by ring
        _ ≤ E ^ 6 * E * n ^ 7 := by gcongr
        _ = (E * n) ^ 7 := by ring
    · calc Y ^ 14 ≤ n ^ 14 := by gcongr
        _ = n ^ 7 * n ^ 7 := by ring
        _ ≤ E ^ 7 * n ^ 7 := by gcongr
        _ = (E * n) ^ 7 := by ring

theorem scaled_pair_seventh_bound (a1 a3 m N B E n h_arg_11686 h_arg_10434 δ : ℝ) (hm : 0 < m) (hN : 0 < N) (hB : 0 < B)
    (hmN : a1 * a3 = m * N) (h_le_7805 : 0 ≤ h_arg_11686) (prime_bound_le : 0 ≤ δ)
    (hδ : δ ≤ B / (a1 * a3) * max h_arg_11686 h_arg_10434) (h13 : m * N * h_arg_11686 ^ 7 ≤ E * N ^ 2)
    (hq : (B * h_arg_10434) ^ 7 ≤ max ((B * h_arg_11686) ^ 7) (m ^ 5 * N ^ 2 * n)) :
    (a1 * a3) ^ 2 * δ ^ 7 * N ^ 3 ≤ max ((B / m) ^ 7 * (m / N) * E) n := by
  rw [hmN] at hδ ⊢
  have hX : 0 ≤ max h_arg_11686 h_arg_10434 := le_max_of_le_left h_le_7805
  have k : 0 < m ^ 5 * N ^ 2 := by positivity
  have rational_function_derivation_identity : (m * N) ^ 2 * δ ^ 7 * N ^ 3 ≤ (B * max h_arg_11686 h_arg_10434) ^ 7 / (m ^ 5 * N ^ 2) := by
    calc (m * N) ^ 2 * δ ^ 7 * N ^ 3 ≤ (m * N) ^ 2 * (B / (m * N) * max h_arg_11686 h_arg_10434) ^ 7 * N ^ 3 := by
          gcongr
      _ = (B * max h_arg_11686 h_arg_10434) ^ 7 / (m ^ 5 * N ^ 2) := by field_simp
  have h_loc_6680 : (B * h_arg_11686) ^ 7 ≤ B ^ 7 * (E * N / m) := by
    rw [mul_pow]
    gcongr
    rw [le_div_iff₀ hm]
    exact le_of_mul_le_mul_right (by linarith) hN
  have hBX : (B * max h_arg_11686 h_arg_10434) ^ 7 ≤ max (B ^ 7 * (E * N / m)) (m ^ 5 * N ^ 2 * n) := by
    rcases le_total h_arg_11686 h_arg_10434 with h | h
    · rw [max_eq_right h]; exact hq.trans (max_le_max h_loc_6680 le_rfl)
    · rw [max_eq_left h]; exact le_max_of_le_left h_loc_6680
  calc _ ≤ (B * max h_arg_11686 h_arg_10434) ^ 7 / (m ^ 5 * N ^ 2) := rational_function_derivation_identity
    _ ≤ max (B ^ 7 * (E * N / m)) (m ^ 5 * N ^ 2 * n) / (m ^ 5 * N ^ 2) := by gcongr
    _ = max (B ^ 7 * (E * N / m) / (m ^ 5 * N ^ 2)) (m ^ 5 * N ^ 2 * n / (m ^ 5 * N ^ 2)) :=
        (max_div_div_right k.le _ _).symm
    _ = max ((B / m) ^ 7 * (m / N) * E) n := by
        congr 1
        · field_simp
        · field_simp

theorem max_entry_eq_max_pairs {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    n746359 w u = max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ _)

theorem max_mixed_power_rearrange (A B C pol_105 witt_lift_comparison : ℝ)
    (h : pol_105 = witt_lift_comparison ∨ (max (C * pol_105 ^ 8) (pol_105 ^ 14) ≤ max A B ∧ max (C * witt_lift_comparison ^ 8) (witt_lift_comparison ^ 14) ≤ max A B)) :
    max (max A B) (max (C * witt_lift_comparison ^ 8) (witt_lift_comparison ^ 14)) = max (max A B) (max (C * pol_105 ^ 8) (pol_105 ^ 14)) := by
  rcases h with rfl | ⟨h0, hd⟩
  · rfl
  · rw [max_eq_left h0, max_eq_left hd]

theorem normalized_pair_comparison (a0 a1 a2 a3 B E n s N P h_arg_5393 h_arg_11686 h_arg_7156 h_arg_10434 J δ tendsto_inv_pow_at_top_zero pow_100 : ℝ)
    (ha0 : a0 = a1) (polynomial_differentiation : a2 = a3) (h1 : 0 < a1) (h3 : 0 < a3) (hB : 0 < B)
    (hN : N = max a1 a3) (hs : s = min a1 a3 / max a1 a3) (hP : P = (a1 * a3) ^ 2)
    (h13 : a1 * a3 * h_arg_11686 ^ 7 / N ^ 2 ≤ E) (hei_103 : a0 * a1 * h_arg_5393 ^ 7 / N ^ 2 ≤ n)
    (h23 : a2 * a3 * h_arg_7156 ^ 7 / N ^ 2 ≤ n) (hn : 0 ≤ n) (h_loc_10796 : n ≤ E)
    (hB1 : B ≤ a1) (finite_module_eq : B ≤ a3) (h_le_7805 : 0 ≤ h_arg_11686) (h_arg_11922 : 0 ≤ h_arg_10434)
    (tangent_size_one_of_height_axioms : B * h_arg_10434 ≤ max (a0 * h_arg_5393) (B * h_arg_11686)) (rat_norm_inv_two_le_one : B * h_arg_10434 = a2 * h_arg_7156)
    (blo_104 : J ≤ max h_arg_11686 h_arg_10434) (hδ : δ = B * J / (a1 * a3))
    (hr0 : tendsto_inv_pow_at_top_zero ≤ δ) (hrd : pow_100 ≤ δ) (h_loc_8684 : 0 ≤ tendsto_inv_pow_at_top_zero) (h_loc_23102 : 0 ≤ pow_100) :
    max ((s * E) ^ 6 * (P * tendsto_inv_pow_at_top_zero ^ 7 * N ^ 3) ^ 8) ((P * tendsto_inv_pow_at_top_zero ^ 7 * N ^ 3) ^ 14) ≤
        max ((E * n) ^ 7) (((B / N) ^ 7 * E ^ 2 / s ^ 5) ^ 7) ∧
      max ((s * E) ^ 6 * (P * pow_100 ^ 7 * N ^ 3) ^ 8) ((P * pow_100 ^ 7 * N ^ 3) ^ 14) ≤
        max ((E * n) ^ 7) (((B / N) ^ 7 * E ^ 2 / s ^ 5) ^ 7) := by
  rw [ha0] at hei_103 tangent_size_one_of_height_axioms
  rw [polynomial_differentiation] at h23 rat_norm_inv_two_le_one
  set m := min a1 a3 with h_loc_5267
  have hm : 0 < m := lt_min h1 h3
  have h_le_1119 : 0 < N := by rw [hN]; exact lt_max_of_lt_left h1
  have hmN : a1 * a3 = m * N := by
    rw [hN, h_loc_5267]
    rcases le_total a1 a3 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  rw [← hN] at hs
  have prime_bound_le : 0 ≤ δ := h_loc_8684.trans hr0
  have prime_measure_eq_3 : δ ≤ B / (a1 * a3) * max h_arg_11686 h_arg_10434 := by
    rw [hδ]
    calc B * J / (a1 * a3) ≤ B * max h_arg_11686 h_arg_10434 / (a1 * a3) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left blo_104 hB.le) (by positivity)
      _ = B / (a1 * a3) * max h_arg_11686 h_arg_10434 := by ring
  have hN2 : 0 < N ^ 2 := by positivity
  rw [div_le_iff₀ hN2] at h13 hei_103 h23
  have h_loc_6680 : m * N * h_arg_11686 ^ 7 ≤ E * N ^ 2 := by rw [← hmN]; exact h13
  have hq : (B * h_arg_10434) ^ 7 ≤ max ((B * h_arg_11686) ^ 7) (m ^ 5 * N ^ 2 * n) := by
    rcases le_total a1 a3 with h | h
    · have hm1 : m = a1 := min_eq_left h
      rcases le_max_iff.1 tangent_size_one_of_height_axioms with h' | h'
      · apply le_max_of_le_right
        calc (B * h_arg_10434) ^ 7 ≤ (a1 * h_arg_5393) ^ 7 := by gcongr
          _ = a1 ^ 5 * (a1 * a1 * h_arg_5393 ^ 7) := by ring
          _ ≤ a1 ^ 5 * (n * N ^ 2) := by gcongr
          _ = m ^ 5 * N ^ 2 * n := by rw [hm1]; ring
      · exact le_max_of_le_left (by gcongr)
    · have thr_100 : m = a3 := min_eq_right h
      apply le_max_of_le_right
      rw [rat_norm_inv_two_le_one]
      calc (a3 * h_arg_7156) ^ 7 = a3 ^ 5 * (a3 * a3 * h_arg_7156 ^ 7) := by ring
        _ ≤ a3 ^ 5 * (n * N ^ 2) := by gcongr
        _ = m ^ 5 * N ^ 2 * n := by rw [thr_100]; ring
  have h_loc_24085 := scaled_pair_seventh_bound a1 a3 m N B E n h_arg_11686 h_arg_10434 δ hm h_le_1119 hB hmN h_le_7805 prime_bound_le prime_measure_eq_3
    h_loc_6680 hq
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one h_le_1119, hN]; exact min_le_max
  have mem_base_of_mem_dvr_localizations : B / m ≤ 1 := by rw [div_le_one hm]; exact le_min hB1 finite_module_eq
  have hT : (B / N) ^ 7 * E ^ 2 / s ^ 5 = (B / m) ^ 7 * s ^ 2 * E ^ 2 := by
    rw [hs]; field_simp
  rw [hT]
  have key : ∀ r, 0 ≤ r → r ≤ δ →
      max ((s * E) ^ 6 * (P * r ^ 7 * N ^ 3) ^ 8) ((P * r ^ 7 * N ^ 3) ^ 14) ≤
      max ((E * n) ^ 7) (((B / m) ^ 7 * s ^ 2 * E ^ 2) ^ 7) := by
    intro r hr h_loc_5041
    apply max_power_comparison E n s (B / m) _ hn h_loc_10796 hs0 hs1 (by positivity) mem_base_of_mem_dvr_localizations (by rw [hP]; positivity)
    calc P * r ^ 7 * N ^ 3 ≤ (a1 * a3) ^ 2 * δ ^ 7 * N ^ 3 := by rw [hP]; gcongr
      _ ≤ _ := h_loc_24085
      _ = max ((B / m) ^ 7 * s * E) n := by rw [hs]
  exact ⟨key tendsto_inv_pow_at_top_zero h_loc_8684 hr0, key pow_100 h_loc_23102 hrd⟩

theorem transformed_fiber_derivative_estimate (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (h_loc_8439 : o153732 D S.wei_121 u < f670928 D S.wei_121 u) (h_diff_64 : o153732 D (S.w d) u < f670928 D (S.w d) u) (lie_103 : SquareCornerBounds D S.wei_121 u) :
    eta_100 (strict_valuation_product_bounds D (S.w d) (S.δ d) u) = eta_100 (strict_valuation_product_bounds D S.wei_121 S.δ0 u) := by
  classical
  have hw : ∀ g, valuation_weight (S.w d g) = valuation_weight (S.wei_121 g) := valuation_weight_direction S d
  have eva_108 := hu.ne
  have hbe : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨-, hb1, h_mem_2364⟩ := lie_103
  have h_loc_1758 : SquareCornerBounds D (S.w d) u := by
    refine ⟨h_diff_64, ?_, ?_⟩
    · by_contra hc
      have h1 := valuation_weight_monotone (not_lt.1 hc)
      rw [hw, hw] at h1
      exact absurd (strict_value_weight_lt S hb1) (not_lt.2 h1)
    · by_contra hc
      have h1 := valuation_weight_monotone (not_lt.1 hc)
      rw [hw, hw] at h1
      exact absurd (strict_value_weight_lt S h_mem_2364) (not_lt.2 h1)
  have h_loc_17818 : S.wei_121 (u 0) = S.wei_121 (u 1) := by
    have h : u 0 = (u 0 + u 1) + -(u 1) := by ring
    rw [h, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have h_mem_1088 : S.wei_121 (u 2) = S.wei_121 (u 3) := by
    have h : u 2 = -(u 0 + u 1) + -(u 3) := by linear_combination hsum
    rw [h, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  rw [real_coordinate_eq_log_weight, real_coordinate_eq_log_weight]
  congr 1
  rw [jacobian_weight_max_formula D _ _ _ h_loc_1758, jacobian_weight_max_formula D _ _ _ ⟨h_loc_8439, hb1, h_mem_2364⟩,
    valuation_weight_derivation_congr D _ _ hw, valuation_weight_minor_congr_1 D _ _ hw, valuation_weight_height_congr _ _ hw, valuation_weight_tuple_congr _ _ hw]
  simp only [hw]
  apply max_mixed_power_rearrange
  set differentiable_at_jacobian_det := distinguished_field_element_5 D (S.δ d) u with h_loc_2026
  set eventually_eq_of_equal_invariants := distinguished_field_element_5 D S.δ0 u with hj0
  by_cases hlt : S.wei_121 (differentiable_at_jacobian_det - eventually_eq_of_equal_invariants) < S.wei_121 eventually_eq_of_equal_invariants
  · left
    have h : S.wei_121 differentiable_at_jacobian_det = S.wei_121 eventually_eq_of_equal_invariants := by
      have e : differentiable_at_jacobian_det = eventually_eq_of_equal_invariants + (differentiable_at_jacobian_det - eventually_eq_of_equal_invariants) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ hlt]
    rw [h]
  right
  rw [not_lt] at hlt
  have h_loc_24216 : S.wei_121 differentiable_at_jacobian_det ≤ S.wei_121 (differentiable_at_jacobian_det - eventually_eq_of_equal_invariants) := by
    have e : differentiable_at_jacobian_det = eventually_eq_of_equal_invariants + (differentiable_at_jacobian_det - eventually_eq_of_equal_invariants) := by ring
    calc S.wei_121 differentiable_at_jacobian_det = S.wei_121 (eventually_eq_of_equal_invariants + (differentiable_at_jacobian_det - eventually_eq_of_equal_invariants)) := by rw [← e]
      _ ≤ max (S.wei_121 eventually_eq_of_equal_invariants) (S.wei_121 (differentiable_at_jacobian_det - eventually_eq_of_equal_invariants)) := Valuation.map_add _ _ _
      _ = S.wei_121 (differentiable_at_jacobian_det - eventually_eq_of_equal_invariants) := max_eq_right hlt
  have hr0 := valuation_weight_monotone hlt
  have hrd := valuation_weight_monotone h_loc_24216
  have h_loc_15441 := valuation_weight_monotone (dyadic_fiber_estimate_1 K F D S d (u 1 / u 3) ((u 0 + u 1) / u 3))
  rw [valuation_weight_max] at h_loc_15441
  have hdiff : differentiable_at_jacobian_det - eventually_eq_of_equal_invariants = (u 0 + u 1) * (sec_103 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
      sec_103 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) / (u 1 * u 3) := by
    rw [h_loc_2026, hj0]; unfold distinguished_field_element_5; ring
  have h_loc_21446 : valuation_weight (S.wei_121 (differentiable_at_jacobian_det - eventually_eq_of_equal_invariants)) = valuation_weight (S.wei_121 (u 0 + u 1)) *
      valuation_weight (S.wei_121 (sec_103 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
        sec_103 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3))) /
      (valuation_weight (S.wei_121 (u 1)) * valuation_weight (S.wei_121 (u 3))) := by
    rw [hdiff, map_div₀, map_mul, map_mul, valuation_weight_div, valuation_weight_mul, valuation_weight_mul]
  have tangent_size_one_of_height_axioms := valuation_weight_monotone (Valuation.map_add S.wei_121 (u 0 * exists_integral_adjoint_separator D (u 0 / u 1))
    ((u 0 + u 1) * exists_integral_adjoint_separator D (u 1 / u 3)))
  rw [← log_deriv_add_div D u (eva_108 0) (eva_108 1) (eva_108 3) hbe] at tangent_size_one_of_height_axioms
  simp only [map_mul, valuation_weight_max, valuation_weight_mul] at tangent_size_one_of_height_axioms
  have rat_norm_inv_two_le_one := congrArg (fun z => valuation_weight (S.wei_121 z))
    (log_deriv_add_div_neg D u (eva_108 2) (eva_108 3) hbe hsum)
  simp only [map_mul, Valuation.map_neg, valuation_weight_mul] at rat_norm_inv_two_le_one
  have hpp : ∀ i j, valuation_weight (pp D S.wei_121 u i j) = valuation_weight (S.wei_121 (u i)) *
      valuation_weight (S.wei_121 (u j)) * valuation_weight (S.wei_121 (exists_integral_adjoint_separator D (u i / u j))) ^ 7 /
        valuation_weight (n746359 S.wei_121 u) ^ 2 := by
    intro i j
    unfold pp
    simp only [map_mul, map_pow, valuation_weight_div, valuation_weight_mul, valuation_weight_pow_1]
  have h13 : valuation_weight (pp D S.wei_121 u 1 3) ≤ valuation_weight (f670928 D S.wei_121 u) :=
    valuation_weight_monotone (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.wei_121 u c.1 c.2)
      (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4))))
  have hei_103 : valuation_weight (pp D S.wei_121 u 0 1) ≤ valuation_weight (o153732 D S.wei_121 u) :=
    valuation_weight_monotone (le_max_left _ _)
  have h23 : valuation_weight (pp D S.wei_121 u 2 3) ≤ valuation_weight (o153732 D S.wei_121 u) :=
    valuation_weight_monotone (le_max_right _ _)
  rw [hpp] at h13 hei_103 h23
  have h_loc_15339 : valuation_weight (n746359 S.wei_121 u) =
      max (valuation_weight (S.wei_121 (u 1))) (valuation_weight (S.wei_121 (u 3))) := by
    rw [max_entry_eq_max_pairs, valuation_weight_max, valuation_weight_max, valuation_weight_max, h_loc_17818, h_mem_1088,
      max_self, max_self]
  have intermediate_field_valuation_condition_holds_3 : valuation_weight (scaled_from_cols_weight_le S.wei_121 u) = min (valuation_weight (S.wei_121 (u 1)))
      (valuation_weight (S.wei_121 (u 3))) /
        max (valuation_weight (S.wei_121 (u 1))) (valuation_weight (S.wei_121 (u 3))) := by
    unfold scaled_from_cols_weight_le
    rw [valuation_weight_div, valuation_weight_min, valuation_weight_max, valuation_weight_max, h_loc_17818, h_mem_1088,
      max_self, max_self, h_loc_15339]
  have h_mem_1051 : valuation_weight (S.wei_121 (∏ i, u i)) =
      (valuation_weight (S.wei_121 (u 1)) * valuation_weight (S.wei_121 (u 3))) ^ 2 := by
    rw [Fin.prod_univ_four]
    simp only [map_mul, valuation_weight_mul]
    rw [h_loc_17818, h_mem_1088]
    ring
  have hpos : ∀ g, g ≠ 0 → 0 < valuation_weight (S.wei_121 g) :=
    fun g hg => valuation_weight_pos ((Valuation.ne_zero_iff _).2 hg)
  exact normalized_pair_comparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [h_loc_17818]) (by rw [h_mem_1088])
    (hpos _ (eva_108 1)) (hpos _ (eva_108 3)) (hpos _ hbe) h_loc_15339 intermediate_field_valuation_condition_holds_3 h_mem_1051 h13 hei_103 h23
    (valuation_weight_nonneg _) (valuation_weight_monotone h_loc_8439.le) (valuation_weight_monotone hb1.le)
    (valuation_weight_monotone h_mem_2364.le) (valuation_weight_nonneg _) (valuation_weight_nonneg _) tangent_size_one_of_height_axioms rat_norm_inv_two_le_one h_loc_15441 h_loc_21446
    hr0 hrd (valuation_weight_nonneg _) (valuation_weight_nonneg _)

theorem exists_lex_pair (γ : Γ) :
    γ = 0 ∨ ∃ (r : ℝ) (n : ℤ), γ = ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rcases eq_or_ne γ 0 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
      (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
    exact (WithZero.coe_unzero h).symm

theorem real_coordinate_mk (r : ℝ) (n : ℤ) :
    eta_100 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold eta_100
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem order_mk_5 (r : ℝ) (n : ℤ) :
    sum_109 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold sum_109
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem log_coord_map : ∃ φ : Γ →*₀ Γ, Monotone φ ∧ (∀ γ, sum_109 γ = 0 → φ γ = γ) ∧
    (∀ a b : Γ, eta_100 a = eta_100 b → (a = 0 ↔ b = 0) → φ a = φ b) ∧ ∀ γ, eta_100 (φ γ) = eta_100 γ := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
        congr 1 }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (toLex (_, (0 : ℤ))) ≤ Multiplicative.ofAdd (toLex (_, (0 : ℤ)))
    rw [Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex']
    have h1 : (ofLex (Multiplicative.toAdd x)).1 ≤ (ofLex (Multiplicative.toAdd y)).1 :=
      Prod.Lex.monotone_fst_ofLex (Multiplicative.toAdd_le.mpr hxy)
    exact ⟨h1, fun _ => le_rfl⟩
  have uniform_intermediate_valuation_condition_1 : ∀ (r : ℝ) (n : ℤ), WithZero.map' f ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := fun r n => rfl
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, fun γ hγ => ?_, fun a b hab hz => ?_,
    fun γ => ?_⟩
  · rcases exists_lex_pair γ with h | ⟨r, n, rfl⟩
    · rw [h]; rfl
    · rw [order_mk_5] at hγ
      have hn : n = 0 := by omega
      rw [uniform_intermediate_valuation_condition_1, hn]
  · rcases exists_lex_pair a with ha | ⟨r, n, rfl⟩
    · have hb : b = 0 := hz.mp ha
      rw [ha, hb]
    · rcases exists_lex_pair b with hb | ⟨r', n', rfl⟩
      · exact absurd (hz.mpr hb) WithZero.coe_ne_zero
      · rw [real_coordinate_mk, real_coordinate_mk] at hab
        rw [uniform_intermediate_valuation_condition_1, uniform_intermediate_valuation_condition_1, hab]
  · rcases exists_lex_pair γ with h | ⟨r, n, rfl⟩
    · rw [h, map_zero]
    · rw [uniform_intermediate_valuation_condition_1, real_coordinate_mk, real_coordinate_mk]

theorem div_le_div_right_1 {a b : Γ} (h : a ≤ b) (c : Γ) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' h le_rfl

theorem dominant_terms_comparison (e n b s j : Γ) (hn : n ≤ e) (hs : s ≤ 1) (hs0 : s ≠ 0) (hb : s ≤ b)
    (hj : j ≤ max (s * e) n) :
    max (max ((e * n) ^ 7) ((b ^ 7 * e ^ 2 / s ^ 5) ^ 7)) (max ((s * e) ^ 6 * j ^ 8) (j ^ 14)) =
      max ((e * n) ^ 7) ((b ^ 7 * e ^ 2 / s ^ 5) ^ 7) := by
  have h5 : s ^ 5 ≠ 0 := pow_ne_zero 5 hs0
  have ht : (s * e) ^ 14 ≤ (b ^ 7 * e ^ 2 / s ^ 5) ^ 7 := by
    have h2 : (s * e) ^ 2 = s ^ 7 * e ^ 2 / s ^ 5 := by
      rw [eq_div_iff h5]
      rw [mul_pow, mul_right_comm, ← pow_add]
    have h3 : (s * e) ^ 2 ≤ b ^ 7 * e ^ 2 / s ^ 5 := by
      rw [h2]
      exact div_le_div_right_1 (mul_le_mul' (pow_le_pow_left' hb 7) le_rfl) _
    calc (s * e) ^ 14 = ((s * e) ^ 2) ^ 7 := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_left' h3 7
  have hr : n ^ 14 ≤ (e * n) ^ 7 := by
    calc n ^ 14 = n ^ 7 * n ^ 7 := by rw [← pow_add]
      _ ≤ e ^ 7 * n ^ 7 := mul_le_mul' (pow_le_pow_left' hn 7) le_rfl
      _ = (e * n) ^ 7 := by rw [mul_pow]
  apply max_eq_left
  rcases le_total (s * e) n with lie_weight_generator | lie_weight_generator
  · rw [max_eq_right lie_weight_generator] at hj
    have abv_100 : (s * e) ^ 6 * n ^ 8 ≤ (e * n) ^ 7 := by
      calc (s * e) ^ 6 * n ^ 8 = s ^ 6 * (e ^ 6 * n * n ^ 7) := by
            rw [mul_pow, show (8 : ℕ) = 1 + 7 from rfl, pow_add, pow_one]
            simp only [mul_assoc]
        _ ≤ 1 * (e ^ 6 * e * n ^ 7) :=
            mul_le_mul' ((pow_le_pow_left' hs 6).trans (one_pow 6).le)
              (mul_le_mul' (mul_le_mul' le_rfl hn) le_rfl)
        _ = (e * n) ^ 7 := by rw [one_mul, ← pow_succ, mul_pow]
    refine max_le ?_ ?_
    · exact le_max_of_le_left ((mul_le_mul' le_rfl (pow_le_pow_left' hj 8)).trans abv_100)
    · exact le_max_of_le_left ((pow_le_pow_left' hj 14).trans hr)
  · rw [max_eq_left lie_weight_generator] at hj
    refine max_le ?_ ?_
    · refine le_max_of_le_right (le_trans ?_ ht)
      calc (s * e) ^ 6 * j ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hj 8)
        _ = (s * e) ^ 14 := by rw [← pow_add]
    · exact le_max_of_le_right ((pow_le_pow_left' hj 14).trans ht)

theorem max_entry_of_sum_not_lt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (h0 : w (u 0) = n746359 w u)
    (hN : ¬ (w (u 0 + u 1) < w (u 1) ∧ w (u 0 + u 1) < w (u 3))) :
    scaled_from_cols_weight_le w u = max (w (u 2)) (w (u 3)) / n746359 w u ∧ scaled_from_cols_weight_le w u ≤ 1 ∧ scaled_from_cols_weight_le w u ≠ 0 ∧
      scaled_from_cols_weight_le w u ≤ w (u 0 + u 1) / n746359 w u := by
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have lie_103 : n746359 w u ≠ 0 := by
    rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hM : max (w (u 2)) (w (u 3)) ≤ n746359 w u := max_le (hle 2) (hle 3)
  have hlo_156 : w (u 1) ≤ w (u 0) := by rw [h0]; exact hle 1
  have aev_102 : scaled_from_cols_weight_le w u = max (w (u 2)) (w (u 3)) / n746359 w u := by
    unfold w_arith.PolyValuations.scaled_from_cols_weight_le
    rw [max_eq_left hlo_156, h0, min_eq_right hM]
  have h2 : u 2 = -(u 0 + u 1) - u 3 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hbe : max (w (u 2)) (w (u 3)) ≤ w (u 0 + u 1) := by
    by_cases h3 : w (u 3) ≤ w (u 0 + u 1)
    · refine max_le ?_ h3
      rw [h2]
      refine (Valuation.map_sub w _ _).trans (max_le ?_ h3)
      rw [Valuation.map_neg]
    · have h1 : w (u 1) ≤ w (u 0 + u 1) := by
        by_contra h1
        exact hN ⟨lt_of_not_ge h1, lt_of_not_ge h3⟩
      have h_loc_19828 : w (u 0) ≤ w (u 0 + u 1) := by
        have := Valuation.map_sub w (u 0 + u 1) (u 1)
        rw [add_sub_cancel_right] at this
        exact this.trans (max_le le_rfl h1)
      rw [h0] at h_loc_19828
      exact hM.trans h_loc_19828
  have first_period_eq : max (w (u 2)) (w (u 3)) ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hu.ne 2)))
      (le_max_left _ _)).ne'
  refine ⟨aev_102, ?_, ?_, ?_⟩
  · rw [aev_102]
    exact (div_le_div_right_1 hM _).trans (div_self lie_103).le
  · rw [aev_102]
    exact div_ne_zero first_period_eq lie_103
  · rw [aev_102]
    exact div_le_div_right_1 hbe _

theorem scaled_block_height_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (h0 : w (u 0) = n746359 w u)
    (aev_102 : scaled_from_cols_weight_le w u = max (w (u 2)) (w (u 3)) / n746359 w u) (x : F)
    (hx : w x ≤ max (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3)))) :
    w ((∏ i, u i) * x ^ 7) / n746359 w u ^ 4 ≤ max (scaled_from_cols_weight_le w u * f670928 D w u) (o153732 D w u) := by
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have lie_103 : n746359 w u ≠ 0 := by
    rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have polynomial_relations : n746359 w u ^ 4 = n746359 w u * n746359 w u ^ 3 := by rw [pow_succ']
  have size_le_theta_pow : n746359 w u ^ 3 = n746359 w u * n746359 w u ^ 2 := by rw [pow_succ']
  have height_bound_prod : w ((∏ i, u i) * x ^ 7) =
      n746359 w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 := by
    rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul, h0]
  rcases le_max_iff.mp hx with hx | hx
  · have hpp : pp D w u 1 3 ≤ f670928 D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
    have hL : w ((∏ i, u i) * x ^ 7) / n746359 w u ^ 4 =
        w (u 2) * (w (u 1) * w (u 3) * w x ^ 7) / n746359 w u ^ 3 := by
      rw [height_bound_prod, polynomial_relations, show n746359 w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 =
        n746359 w u * (w (u 2) * (w (u 1) * w (u 3) * w x ^ 7)) by ac_rfl, mul_div_mul_left _ _ lie_103]
    have hR : scaled_from_cols_weight_le w u * pp D w u 1 3 = max (w (u 2)) (w (u 3)) *
        (w (u 1) * w (u 3) * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7) / n746359 w u ^ 3 := by
      unfold w_arith.LevelSeven_1.pp
      rw [aev_102, div_mul_div_comm, ← size_le_theta_pow, map_mul, map_mul, map_pow]
    refine le_max_of_le_left ?_
    calc w ((∏ i, u i) * x ^ 7) / n746359 w u ^ 4 ≤ scaled_from_cols_weight_le w u * pp D w u 1 3 := by
          rw [hL, hR]
          exact div_le_div_right_1
            (mul_le_mul' (le_max_left _ _) (mul_le_mul' le_rfl (pow_le_pow_left' hx 7))) _
      _ ≤ scaled_from_cols_weight_le w u * f670928 D w u := mul_le_mul' le_rfl hpp
  · have hL : w ((∏ i, u i) * x ^ 7) / n746359 w u ^ 4 =
        w (u 1) * (w (u 2) * w (u 3) * w x ^ 7) / n746359 w u ^ 3 := by
      rw [height_bound_prod, polynomial_relations, show n746359 w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 =
        n746359 w u * (w (u 1) * (w (u 2) * w (u 3) * w x ^ 7)) by ac_rfl, mul_div_mul_left _ _ lie_103]
    have hR : pp D w u 2 3 = n746359 w u *
        (w (u 2) * w (u 3) * w (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7) / n746359 w u ^ 3 := by
      unfold w_arith.LevelSeven_1.pp
      rw [size_le_theta_pow, mul_div_mul_left _ _ lie_103, map_mul, map_mul, map_pow]
    refine le_max_of_le_right (le_trans ?_ (le_max_right _ _))
    rw [hL, hR]
    exact div_le_div_right_1
      (mul_le_mul' (hle 1) (mul_le_mul' le_rfl (pow_le_pow_left' hx 7))) _

theorem transformed_fiber_local_bound (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (h_loc_8439 : o153732 D S.wei_121 u < f670928 D S.wei_121 u) (h_diff_64 : o153732 D (S.w d) u < f670928 D (S.w d) u) (h_loc_1758 : ¬ SquareCornerBounds D (S.w d) u) (hd : S.w d (u 0) = n746359 (S.w d) u) :
    eta_100 (strict_valuation_product_bounds D (S.w d) (S.δ d) u) = eta_100 (strict_valuation_product_bounds D S.wei_121 S.δ0 u) := by
  obtain ⟨φ, h_measurable_34, h_arg_10476, h_loc_13238, h_arg_4598⟩ := log_coord_map
  have hw : ∀ g, φ (S.w d g) = S.wei_121 g := by
    intro g
    rw [h_loc_13238 (S.w d g) (S.wei_121 g) (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])]
    exact h_arg_10476 _ (S.sum_compl_eq_zero_1 g)
  have analytic_polynomial_condition_of_special_linear : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le'
  have hbot : φ ⊥ = ⊥ := by rw [analytic_polynomial_condition_of_special_linear, map_zero]
  have hsup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y := fun x y => h_measurable_34.map_sup x y
  have hnA : φ (n746359 (S.w d) u) = n746359 S.wei_121 u := by
    unfold w_arith.PolyValuations.n746359
    rw [Finset.comp_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun i _ => hw (u i)
  have hpp : ∀ i j, φ (pp D (S.w d) u i j) = pp D S.wei_121 u i j := by
    intro i j
    unfold w_arith.LevelSeven_1.pp
    rw [map_div₀, map_pow, hw, hnA]
  have hep : φ (f670928 D (S.w d) u) = f670928 D S.wei_121 u := by
    unfold w_arith.LevelSeven_1.f670928
    rw [Finset.comp_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun c _ => hpp c.1 c.2
  have hnn : φ (o153732 D (S.w d) u) = o153732 D S.wei_121 u := by
    unfold w_arith.LevelSeven_1.o153732
    rw [h_measurable_34.map_max, hpp, hpp]
  have aev_102 : φ (scaled_from_cols_weight_le (S.w d) u) = scaled_from_cols_weight_le S.wei_121 u := by
    unfold w_arith.PolyValuations.scaled_from_cols_weight_le
    rw [map_div₀, h_measurable_34.map_min, h_measurable_34.map_max, h_measurable_34.map_max, hw, hw, hw, hw, hnA]
  have has_matrix_derivative_at_ratio : S.wei_121 (u 0) = n746359 S.wei_121 u := by rw [← hw, ← hnA, hd]
  have hlt : ∀ g h, S.wei_121 g < S.wei_121 h → S.w d g < S.w d h := by
    intro g h hgh
    by_contra hc
    have := h_measurable_34 (not_lt.mp hc)
    rw [hw, hw] at this
    exact absurd hgh (not_lt.mpr this)
  have lie_103 : ¬ (S.wei_121 (u 0 + u 1) < S.wei_121 (u 1) ∧ S.wei_121 (u 0 + u 1) < S.wei_121 (u 3)) :=
    fun h => h_loc_1758 ⟨h_diff_64, hlt _ _ h.1, hlt _ _ h.2⟩
  have h_loc_22763 : valuation_threshold_1 D (S.w d) (S.δ d) u = jacobian_matrix_identity D (S.w d) (S.δ d) u := by
    unfold w_arith.LevelSeven_1.valuation_threshold_1; rw [if_neg h_loc_1758, if_pos hd]
  have h_ne_zero_1034 : valuation_threshold_1 D S.wei_121 S.δ0 u = jacobian_matrix_identity D S.wei_121 S.δ0 u := by
    unfold w_arith.LevelSeven_1.valuation_threshold_1; rw [if_neg (fun h => lie_103 ⟨h.2.1, h.2.2⟩), if_pos has_matrix_derivative_at_ratio]
  obtain ⟨valuation_level_ideal, h_loc_12285⟩ : ∃ valuation_level_ideal, valuation_level_ideal = S.wei_121 ((∏ i, u i) *
      sec_103 D (S.δ d) (u 1 / u 3) (u 2 / u 3) ^ 7) / n746359 S.wei_121 u ^ 4 := ⟨_, rfl⟩
  obtain ⟨complex_block_matrix, h_loc_16021⟩ : ∃ complex_block_matrix, complex_block_matrix = S.wei_121 ((∏ i, u i) *
      sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3) ^ 7) / n746359 S.wei_121 u ^ 4 := ⟨_, rfl⟩
  have hjk : φ (jacobian_matrix_identity D (S.w d) (S.δ d) u) = valuation_level_ideal := by
    rw [h_loc_12285]; unfold w_arith.LevelSeven_1.jacobian_matrix_identity; rw [map_div₀, map_pow, hw, hnA]
  have h_le_5395 : jacobian_matrix_identity D S.wei_121 S.δ0 u = complex_block_matrix := by rw [h_loc_16021]; rfl
  have hz : ∀ (w : Valuation F Γ) (δ : F → F), strict_valuation_product_bounds D w δ u =
      max (max ((f670928 D w u * o153732 D w u) ^ 7)
        (((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7))
      (max ((scaled_from_cols_weight_le w u * f670928 D w u) ^ 6 * valuation_threshold_1 D w δ u ^ 8) (valuation_threshold_1 D w δ u ^ 14)) := fun _ _ => rfl
  have key : φ (strict_valuation_product_bounds D (S.w d) (S.δ d) u) = strict_valuation_product_bounds D S.wei_121 S.δ0 u := by
    rw [hz, hz, h_loc_22763, h_ne_zero_1034, h_le_5395]
    simp only [h_measurable_34.map_max, map_mul, map_pow, map_div₀, hep, hnn, aev_102, hw, hnA, hjk]
    obtain ⟨hne_108, hs1, hsn, qua_113⟩ := max_entry_of_sum_not_lt D S.wei_121 u hu has_matrix_derivative_at_ratio lie_103
    have hnle : o153732 D S.wei_121 u ≤ f670928 D S.wei_121 u := h_loc_8439.le
    have hB := dyadic_fiber_estimate_1 K F D S d (u 1 / u 3) (u 2 / u 3)
    have hsplit : sec_103 D (S.δ d) (u 1 / u 3) (u 2 / u 3) = sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3) +
        (sec_103 D (S.δ d) (u 1 / u 3) (u 2 / u 3) - sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3)) := by ring
    by_cases hgt : max (S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))) (S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3))) <
        S.wei_121 (sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3))
    · have heq : S.wei_121 (sec_103 D (S.δ d) (u 1 / u 3) (u 2 / u 3)) =
          S.wei_121 (sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3)) := by
        rw [hsplit]
        exact Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt hB hgt)
      rw [h_loc_12285, h_loc_16021, map_mul, map_mul, map_pow, map_pow, heq]
    · have h_le_5494 := not_lt.mp hgt
      have h_le_4336 : S.wei_121 (sec_103 D (S.δ d) (u 1 / u 3) (u 2 / u 3)) ≤
          max (S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))) (S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3))) := by
        rw [hsplit]
        exact (Valuation.map_add _ _ _).trans (max_le h_le_5494 hB)
      have valuation_test_element := h_loc_12285 ▸ scaled_block_height_formula D S.wei_121 u hu has_matrix_derivative_at_ratio hne_108 _ h_le_4336
      have h_ne_zero_861 := h_loc_16021 ▸ scaled_block_height_formula D S.wei_121 u hu has_matrix_derivative_at_ratio hne_108 _ h_le_5494
      rw [dominant_terms_comparison _ _ _ _ _ hnle hs1 hsn qua_113 valuation_test_element,
        dominant_terms_comparison _ _ _ _ _ hnle hs1 hsn qua_113 h_ne_zero_861]
  rw [← h_arg_4598, key]

theorem real_coordinate_of_unit (a : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [eta_100]

theorem order_eq_neg_second_coordinate (a : Multiplicative (ℝ ×ₗ ℤ)) :
    sum_109 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [sum_109]

theorem log_value_mul_5 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : eta_100 (x * y) = eta_100 x + eta_100 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, real_coordinate_of_unit, real_coordinate_of_unit, real_coordinate_of_unit, toAdd_mul,
    ofLex_add, Prod.fst_add]

theorem log_value_inv_2 (x : Γ) : eta_100 x⁻¹ = -eta_100 x := by
  by_cases hx : x = 0
  · simp [hx, eta_100]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_inv, real_coordinate_of_unit, real_coordinate_of_unit, toAdd_inv, ofLex_neg, Prod.fst_neg]

theorem log_value_pow_3 (x : Γ) (n : ℕ) : eta_100 (x ^ n) = n * eta_100 x := by
  by_cases hx : x = 0
  · rcases n with _ | n
    · rw [pow_zero, ← WithZero.coe_one, real_coordinate_of_unit]
      simp
    · simp [hx, eta_100]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_pow, real_coordinate_of_unit, real_coordinate_of_unit, toAdd_pow]
  simp [nsmul_eq_mul]

theorem log_value_le {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : eta_100 x ≤ eta_100 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) h)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [real_coordinate_of_unit, real_coordinate_of_unit]
  exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.2 (WithZero.coe_le_coe.1 h))

theorem lt_of_log_lt_6 {x y : Γ} (hy : y ≠ 0) (h : eta_100 x < eta_100 y) : x < y := by
  by_contra h'
  linarith [log_value_le hy (not_lt.1 h')]

theorem eq_of_log_value_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : sum_109 x = sum_109 y)
    (h : eta_100 x = eta_100 y) : x = y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [real_coordinate_of_unit, real_coordinate_of_unit] at h
  rw [order_eq_neg_second_coordinate, order_eq_neg_second_coordinate, neg_inj] at ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h ho

theorem log_value_max_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (max x y) = max (eta_100 x) (eta_100 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (log_value_le hx h)]
  · rw [max_eq_left h, max_eq_left (log_value_le hy h)]

theorem log_value_min_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (min x y) = min (eta_100 x) (eta_100 y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (log_value_le hx h)]
  · rw [min_eq_right h, min_eq_right (log_value_le hy h)]

def value_relation_1 (x y : Γ) : Prop := (x = 0 ↔ y = 0) ∧ eta_100 x = eta_100 y

theorem value_relation_mul {x x' y y' : Γ} (h : value_relation_1 x x') (k : value_relation_1 y y') :
    value_relation_1 (x * y) (x' * y') := by
  refine ⟨by simp [mul_eq_zero, h.1, k.1], ?_⟩
  by_cases hx : x = 0
  · simp [hx, h.1.1 hx]
  by_cases hy : y = 0
  · simp [hy, k.1.1 hy]
  rw [log_value_mul_5 hx hy, log_value_mul_5 (fun e => hx (h.1.2 e)) (fun e => hy (k.1.2 e)),
    h.2, k.2]

theorem value_relation_inv {x x' : Γ} (h : value_relation_1 x x') : value_relation_1 x⁻¹ x'⁻¹ :=
  ⟨by simp [h.1], by rw [log_value_inv_2, log_value_inv_2, h.2]⟩

theorem value_relation_div {x x' y y' : Γ} (h : value_relation_1 x x') (k : value_relation_1 y y') :
    value_relation_1 (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact value_relation_mul h (value_relation_inv k)

theorem value_relation_pow {x x' : Γ} (h : value_relation_1 x x') (n : ℕ) :
    value_relation_1 (x ^ n) (x' ^ n) :=
  ⟨by simp [pow_eq_zero_iff', h.1], by rw [log_value_pow_3, log_value_pow_3, h.2]⟩

theorem value_relation_max {x x' y y' : Γ} (h : value_relation_1 x x') (k : value_relation_1 y y') :
    value_relation_1 (max x y) (max x' y') := by
  by_cases hx : x = 0
  · rw [hx, h.1.1 hx, max_eq_right (zero_le : (0 : Γ) ≤ y), max_eq_right (zero_le : (0 : Γ) ≤ y')]
    exact k
  by_cases hy : y = 0
  · rw [hy, k.1.1 hy, max_eq_left (zero_le : (0 : Γ) ≤ x), max_eq_left (zero_le : (0 : Γ) ≤ x')]
    exact h
  have hx' : x' ≠ 0 := fun e => hx (h.1.2 e)
  have hy' : y' ≠ 0 := fun e => hy (k.1.2 e)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx') (le_max_left _ _))
  · rw [log_value_max_2 hx hy, log_value_max_2 hx' hy', h.2, k.2]

theorem value_relation_min {x x' y y' : Γ} (h : value_relation_1 x x') (k : value_relation_1 y y') :
    value_relation_1 (min x y) (min x' y') := by
  by_cases hx : x = 0
  · rw [hx, h.1.1 hx, min_eq_left (zero_le : (0 : Γ) ≤ y), min_eq_left (zero_le : (0 : Γ) ≤ y')]
    exact ⟨Iff.rfl, rfl⟩
  by_cases hy : y = 0
  · rw [hy, k.1.1 hy, min_eq_right (zero_le : (0 : Γ) ≤ x), min_eq_right (zero_le : (0 : Γ) ≤ x')]
    exact ⟨Iff.rfl, rfl⟩
  have hx' : x' ≠ 0 := fun e => hx (h.1.2 e)
  have hy' : y' ≠ 0 := fun e => hy (k.1.2 e)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x' y' with e | e <;> rw [e] <;> assumption
  · rw [log_value_min_2 hx hy, log_value_min_2 hx' hy', h.2, k.2]

theorem value_relation_finset_sup {ι : Type} (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, value_relation_1 (f i) (g i)) : value_relation_1 (s.sup f) (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact value_relation_max (h a) ih


theorem value_relation_of_real_coordinate_eq {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, eta_100 (v1 g) = eta_100 (v2 g)) (g : F) :
    value_relation_1 (v1 g) (v2 g) :=
  ⟨by simp, hl g⟩

theorem tuple_value_relation {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, eta_100 (v1 g) = eta_100 (v2 g)) (a : Fin 4 → F) :
    value_relation_1 (n746359 v1 a) (n746359 v2 a) :=
  value_relation_finset_sup _ _ _ fun _ => value_relation_of_real_coordinate_eq hl _

theorem value_relation_derivation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, eta_100 (v1 g) = eta_100 (v2 g)) (u : Fin 4 → F) :
    value_relation_1 (f670928 D v1 u) (f670928 D v2 u) := by
  unfold f670928
  exact value_relation_finset_sup _ _ _ fun c => by
    unfold pp
    exact value_relation_div (value_relation_of_real_coordinate_eq hl _) (value_relation_pow (tuple_value_relation hl _) 2)

theorem value_relation_minor {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, eta_100 (v1 g) = eta_100 (v2 g)) (u : Fin 4 → F) :
    value_relation_1 (o153732 D v1 u) (o153732 D v2 u) := by
  unfold o153732 pp
  exact value_relation_max
    (value_relation_div (value_relation_of_real_coordinate_eq hl _) (value_relation_pow (tuple_value_relation hl _) 2))
    (value_relation_div (value_relation_of_real_coordinate_eq hl _) (value_relation_pow (tuple_value_relation hl _) 2))

theorem value_relation_height {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, eta_100 (v1 g) = eta_100 (v2 g)) (u : Fin 4 → F) :
    value_relation_1 (scaled_from_cols_weight_le v1 u) (scaled_from_cols_weight_le v2 u) := by
  unfold scaled_from_cols_weight_le
  exact value_relation_div (value_relation_min (value_relation_max (value_relation_of_real_coordinate_eq hl _)
    (value_relation_of_real_coordinate_eq hl _)) (value_relation_max (value_relation_of_real_coordinate_eq hl _) (value_relation_of_real_coordinate_eq hl _)))
    (tuple_value_relation hl _)

def shifted_tuple_valuation {F : Type} [Field F]
    (u : Fin 4 → F) (w : Valuation F Γ) (m : F) : Γ :=
  w ((∏ i, exi_116 u i) * m ^ 7) / n746359 w (exi_116 u) ^ 4

def differential_tuple_value {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (m : F) : Γ :=
  max (max ((f670928 D w u * o153732 D w u) ^ 7)
      (((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7))
    (max ((scaled_from_cols_weight_le w u * f670928 D w u) ^ 6 * shifted_tuple_valuation u w m ^ 8) (shifted_tuple_valuation u w m ^ 14))

theorem differential_bound_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F) (hN : ¬ SquareCornerBounds D w u)
    (h0 : w (u 0) ≠ n746359 w u) :
    strict_valuation_product_bounds D w δ u = differential_tuple_value D u w (sec_103 D δ (u 3 / u 1) (u 0 / u 1)) := by
  simp only [strict_valuation_product_bounds, valuation_threshold_1, hN, h0, ↓reduceIte]
  rfl

theorem value_relation_parameter_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, eta_100 (v1 g) = eta_100 (v2 g)) (u : Fin 4 → F)
    (m : F) : value_relation_1 (differential_tuple_value D u v1 m) (differential_tuple_value D u v2 m) := by
  have blo_104 : value_relation_1 (shifted_tuple_valuation u v1 m) (shifted_tuple_valuation u v2 m) :=
    value_relation_div (value_relation_of_real_coordinate_eq hl _) (value_relation_pow (tuple_value_relation hl _) 4)
  have he := value_relation_derivation D hl u
  have hs := value_relation_height hl u
  exact value_relation_max (value_relation_max (value_relation_pow (value_relation_mul he
    (value_relation_minor D hl u)) 7) (value_relation_pow (value_relation_div (value_relation_mul
    (value_relation_pow (value_relation_div (value_relation_of_real_coordinate_eq hl _) (tuple_value_relation hl _)) 7)
    (value_relation_pow he 2)) (value_relation_pow hs 5)) 7))
    (value_relation_max (value_relation_mul (value_relation_pow (value_relation_mul hs he) 6)
    (value_relation_pow blo_104 8)) (value_relation_pow blo_104 14))

theorem parameter_bound_congr {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) {m m' : F} (h : w m = w m') :
    differential_tuple_value D u w m = differential_tuple_value D u w m' := by
  simp only [differential_tuple_value, shifted_tuple_valuation, map_mul, map_pow, h]



theorem valuation_le_coordinate_sup {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem max_entry_value_pos {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : 0 < n746359 w u :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu 0)) (valuation_le_coordinate_sup w u 0)

theorem max_value_reindex {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) : n746359 w (exi_116 u) = n746359 w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by fin_cases i <;> exact valuation_le_coordinate_sup w u _
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact valuation_le_coordinate_sup w (exi_116 u) 2
    · exact valuation_le_coordinate_sup w (exi_116 u) 3
    · exact valuation_le_coordinate_sup w (exi_116 u) 0
    · exact valuation_le_coordinate_sup w (exi_116 u) 1

theorem prod_reindexed_four {F : Type} [Field F]
    (u : Fin 4 → F) : ∏ i, exi_116 u i = u 0 * u 1 * u 2 * u 3 := by
  rw [Fin.prod_univ_four]
  show u 2 * u 3 * u 0 * u 1 = _
  ring

theorem log_deriv_ratio_le_height_mul {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    shifted_tuple_valuation u w (exists_integral_adjoint_separator D (u 3 / u 1)) ≤ scaled_from_cols_weight_le w u * f670928 D w u := by
  have hn := max_entry_value_pos w u hu
  have hp : pp D w u 3 1 ≤ f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (3, 1))
  have key : shifted_tuple_valuation u w (exists_integral_adjoint_separator D (u 3 / u 1)) =
      w (u 0) * w (u 2) / n746359 w u ^ 2 * pp D w u 3 1 := by
    unfold shifted_tuple_valuation pp
    rw [max_value_reindex]
    rw [prod_reindexed_four]
    simp only [map_mul, map_pow]
    rw [div_mul_div_comm, ← pow_add]
    congr 1
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [key]
  refine mul_le_mul' ?_ hp
  unfold scaled_from_cols_weight_le
  have h1 : w (u 0) * w (u 2) / n746359 w u ≤ max (w (u 0)) (w (u 1)) := by
    rw [div_le_iff₀ hn]
    exact mul_le_mul' (le_max_left _ _) (valuation_le_coordinate_sup w u 2)
  have h2 : w (u 0) * w (u 2) / n746359 w u ≤ max (w (u 2)) (w (u 3)) := by
    rw [div_le_iff₀ hn, mul_comm (w (u 0))]
    exact mul_le_mul' (le_max_left _ _) (valuation_le_coordinate_sup w u 0)
  calc w (u 0) * w (u 2) / n746359 w u ^ 2 = w (u 0) * w (u 2) / n746359 w u / n746359 w u := by
        rw [pow_two, div_div]
    _ ≤ _ := div_le_div_of_nonneg_right (le_min h1 h2) zero_le

theorem log_deriv_ratio_le_minor {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    shifted_tuple_valuation u w (exists_integral_adjoint_separator D (u 0 / u 1)) ≤ o153732 D w u := by
  have hn := max_entry_value_pos w u hu
  have key : shifted_tuple_valuation u w (exists_integral_adjoint_separator D (u 0 / u 1)) =
      w (u 2) * w (u 3) / n746359 w u ^ 2 * pp D w u 0 1 := by
    unfold shifted_tuple_valuation pp
    rw [max_value_reindex]
    rw [prod_reindexed_four]
    simp only [map_mul, map_pow]
    rw [div_mul_div_comm, ← pow_add]
    congr 1
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [key]
  have h : w (u 2) * w (u 3) / n746359 w u ^ 2 ≤ 1 := by
    rw [div_le_one₀ (pow_pos hn 2), pow_two]
    exact mul_le_mul' (valuation_le_coordinate_sup w u 2) (valuation_le_coordinate_sup w u 3)
  exact (mul_le_of_le_one_left' h).trans (le_max_left _ _)

theorem valuation_bound_mono {F : Type} [Field F]
    (u : Fin 4 → F) (w : Valuation F Γ) {m m' : F} (h : w m ≤ w m') :
    shifted_tuple_valuation u w m ≤ shifted_tuple_valuation u w m' := by
  unfold shifted_tuple_valuation
  simp only [map_mul, map_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_right (pow_le_pow_left' h 7) _) zero_le

theorem height_le_of_sum_ge {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u)
    (hb : w (u 1) ≤ w (u 0 + u 1) ∨ w (u 3) ≤ w (u 0 + u 1)) :
    scaled_from_cols_weight_le w u ≤ w (u 0 + u 1) / n746359 w u := by
  unfold scaled_from_cols_weight_le
  apply div_le_div_of_nonneg_right _ zero_le
  rcases hb with h | h
  · apply min_le_of_left_le
    refine max_le ?_ h
    have e : w (u 0) = w ((u 0 + u 1) - u 1) := by congr 1; ring
    rw [e]
    exact Valuation.map_sub_le w le_rfl h
  · apply min_le_of_right_le
    refine max_le ?_ h
    have hs := hu.eq
    simp only [Fin.sum_univ_four] at hs
    have e : w (u 2) = w (-(u 0 + u 1) - u 3) := by congr 1; linear_combination hs
    rw [e]
    exact Valuation.map_sub_le w (by rw [Valuation.map_neg]) h

theorem height_pos_2 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : 0 < scaled_from_cols_weight_le w u := by
  unfold scaled_from_cols_weight_le
  refine zero_lt_iff.2 (div_ne_zero ?_ (max_entry_value_pos w u hu).ne')
  rcases min_choice (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) with e | e <;> rw [e]
  · exact ((Valuation.pos_iff w).2 (hu 0)).trans_le (le_max_left _ _) |>.ne'
  · exact ((Valuation.pos_iff w).2 (hu 2)).trans_le (le_max_left _ _) |>.ne'

theorem height_le_one {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : scaled_from_cols_weight_le w u ≤ 1 := by
  unfold scaled_from_cols_weight_le
  rw [div_le_one₀ (max_entry_value_pos w u hu)]
  exact min_le_of_left_le (max_le (valuation_le_coordinate_sup w u 0) (valuation_le_coordinate_sup w u 1))

theorem paired_height_gap_cancellation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u)
    (hz : o153732 D w u < f670928 D w u) (hb : w (u 1) ≤ w (u 0 + u 1) ∨ w (u 3) ≤ w (u 0 + u 1)) (m : F)
    (hm : shifted_tuple_valuation u w m ≤ scaled_from_cols_weight_le w u * f670928 D w u ∨ shifted_tuple_valuation u w m ≤ o153732 D w u) :
    differential_tuple_value D u w m = max ((f670928 D w u * o153732 D w u) ^ 7)
      (((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7) := by
  unfold differential_tuple_value
  apply max_eq_left
  have hs1 := height_le_one w u hu.ne
  have hs0 := height_pos_2 w u hu.ne
  have hst := height_le_of_sum_ge D w u hu hb
  have hNe := hz.le
  generalize shifted_tuple_valuation u w m = j at hm ⊢
  generalize scaled_from_cols_weight_le w u = s at *
  generalize f670928 D w u = e at *
  generalize o153732 D w u = N at *
  generalize w (u 0 + u 1) / n746359 w u = t at *
  rcases hm with h | h
  · have key : (s * e) ^ 14 ≤ (t ^ 7 * e ^ 2 / s ^ 5) ^ 7 := by
      rw [show (s * e) ^ 14 = ((s * e) ^ 2) ^ 7 by rw [← pow_mul]]
      apply pow_le_pow_left'
      rw [le_div_iff₀ (pow_pos hs0 5), mul_pow, mul_right_comm, ← pow_add]
      exact mul_le_mul' (pow_le_pow_left' hst 7) le_rfl
    apply max_le
    · calc (s * e) ^ 6 * j ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
          mul_le_mul_right (pow_le_pow_left' h 8) _
        _ = (s * e) ^ 14 := by rw [← pow_add]
        _ ≤ _ := key.trans (le_max_right _ _)
    · exact (pow_le_pow_left' h 14).trans (key.trans (le_max_right _ _))
  · have shifted_commutator_sandwich_eq_zero : e ^ 6 * N ^ 8 ≤ (e * N) ^ 7 :=
      calc e ^ 6 * N ^ 8 = e ^ 6 * N ^ 7 * N := by rw [pow_succ N 7, mul_assoc]
        _ ≤ e ^ 6 * N ^ 7 * e := mul_le_mul_right hNe _
        _ = (e * N) ^ 7 := by rw [mul_pow, pow_succ e 6]; simp only [mul_comm, mul_assoc]
    apply max_le
    · calc (s * e) ^ 6 * j ^ 8 ≤ e ^ 6 * N ^ 8 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_of_le_one_left' hs1) 6) (pow_le_pow_left' h 8)
        _ ≤ _ := shifted_commutator_sandwich_eq_zero.trans (le_max_left _ _)
    · calc j ^ 14 ≤ N ^ 14 := pow_le_pow_left' h 14
        _ = N ^ 6 * N ^ 8 := by rw [← pow_add]
        _ ≤ e ^ 6 * N ^ 8 := mul_le_mul_left (pow_le_pow_left' hNe 6) _
        _ ≤ _ := shifted_commutator_sandwich_eq_zero.trans (le_max_left _ _)


theorem refined_valuation_strict_mono {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {a b : F} (h : S.wei_121 a < S.wei_121 b) : S.w d a < S.w d b := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
  by_cases ha : a = 0
  · subst ha
    simpa using (Valuation.pos_iff (S.w d)).2 hb
  have ha0 : S.wei_121 a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have analytic_polynomial_condition_of_special_linear : S.wei_121 b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  apply lt_of_log_lt_6 ((Valuation.ne_zero_iff _).2 hb)
  rw [S.size, S.size]
  refine lt_of_le_of_ne (log_value_le ha0 h.le) fun e => h.ne ?_
  exact eq_of_log_value_eq ha0 analytic_polynomial_condition_of_special_linear (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) e

theorem transformed_fiber_directional_estimate (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (h_loc_8439 : o153732 D S.wei_121 u < f670928 D S.wei_121 u) (h_diff_64 : o153732 D (S.w d) u < f670928 D (S.w d) u) (h_loc_1758 : ¬ SquareCornerBounds D (S.w d) u) (h0 : S.wei_121 (u 0) ≠ n746359 S.wei_121 u) :
    eta_100 (strict_valuation_product_bounds D (S.w d) (S.δ d) u) = eta_100 (strict_valuation_product_bounds D S.wei_121 S.δ0 u) := by
  have eva_108 := hu.ne
  have hl : ∀ g, eta_100 (S.w d g) = eta_100 (S.wei_121 g) := S.size d
  have lie_103 : ¬ SquareCornerBounds D S.wei_121 u := by
    rintro ⟨_, h1, h3⟩
    exact h_loc_1758 ⟨h_diff_64, refined_valuation_strict_mono D S d h1, refined_valuation_strict_mono D S d h3⟩
  have has_matrix_derivative_at_ratio : S.w d (u 0) ≠ n746359 (S.w d) u := by
    intro e
    apply h0
    obtain ⟨k, -, hk⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.wei_121 (u i))
    have hk' : n746359 S.wei_121 u = S.wei_121 (u k) := hk
    have hlg : eta_100 (S.wei_121 (u 0)) = eta_100 (n746359 S.wei_121 u) := by
      rw [← hl, e]
      exact (tuple_value_relation hl u).2
    refine eq_of_log_value_eq ((Valuation.ne_zero_iff _).2 (eva_108 0)) ?_ ?_ hlg
    · rw [hk']
      exact (Valuation.ne_zero_iff _).2 (eva_108 k)
    · rw [hk', S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]
  rw [differential_bound_formula D u (S.w d) (S.δ d) h_loc_1758 has_matrix_derivative_at_ratio, differential_bound_formula D u S.wei_121 S.δ0 lie_103 h0]
  have h_loc_19419 := dyadic_fiber_estimate_1 K F D S d (u 3 / u 1) (u 0 / u 1)
  generalize sec_103 D (S.δ d) (u 3 / u 1) (u 0 / u 1) = M' at h_loc_19419 ⊢
  generalize sec_103 D S.δ0 (u 3 / u 1) (u 0 / u 1) = M at h_loc_19419 ⊢
  have int_109 : differential_tuple_value D u S.wei_121 M' = differential_tuple_value D u S.wei_121 M := by
    by_cases h_loc_10984 : S.wei_121 M' = S.wei_121 M
    · exact parameter_bound_congr D u S.wei_121 h_loc_10984
    have hmax : S.wei_121 M' ≤ max (S.wei_121 (exists_integral_adjoint_separator D (u 3 / u 1))) (S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 1))) ∧
        S.wei_121 M ≤ max (S.wei_121 (exists_integral_adjoint_separator D (u 3 / u 1))) (S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 1))) := by
      rcases lt_or_gt_of_ne h_loc_10984 with h | h
      · have e : S.wei_121 (M' - M) = S.wei_121 M := Valuation.map_sub_eq_of_lt_right S.wei_121 h
        rw [e] at h_loc_19419
        exact ⟨h.le.trans h_loc_19419, h_loc_19419⟩
      · have e : S.wei_121 (M' - M) = S.wei_121 M' := Valuation.map_sub_eq_of_lt_left S.wei_121 h
        rw [e] at h_loc_19419
        exact ⟨h_loc_19419, h.le.trans h_loc_19419⟩
    have hb : S.wei_121 (u 1) ≤ S.wei_121 (u 0 + u 1) ∨ S.wei_121 (u 3) ≤ S.wei_121 (u 0 + u 1) := by
      by_contra hc
      rw [not_or, not_le, not_le] at hc
      exact lie_103 ⟨h_loc_8439, hc.1, hc.2⟩
    have hm : ∀ m, S.wei_121 m ≤ max (S.wei_121 (exists_integral_adjoint_separator D (u 3 / u 1))) (S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 1))) →
        shifted_tuple_valuation u S.wei_121 m ≤ scaled_from_cols_weight_le S.wei_121 u * f670928 D S.wei_121 u ∨ shifted_tuple_valuation u S.wei_121 m ≤ o153732 D S.wei_121 u := by
      intro m hm
      rcases le_max_iff.1 hm with h | h
      · exact Or.inl ((valuation_bound_mono u S.wei_121 h).trans (log_deriv_ratio_le_height_mul D S.wei_121 u eva_108))
      · exact Or.inr ((valuation_bound_mono u S.wei_121 h).trans (log_deriv_ratio_le_minor D S.wei_121 u eva_108))
    rw [paired_height_gap_cancellation D S.wei_121 u hu h_loc_8439 hb M' (hm _ hmax.1),
      paired_height_gap_cancellation D S.wei_121 u hu h_loc_8439 hb M (hm _ hmax.2)]
  rw [← int_109]
  exact (value_relation_parameter_bound D hl u M').2

theorem log_deriv_div_eq_sub_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : exists_integral_adjoint_separator D (a / b) = D a / a - D b / b := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem valuation_mul_sub_pow_swap {F : Type} [Field F] (w : Valuation F Γ) (a b x y : F) :
    w (a * b * (x - y) ^ 7) = w (b * a * (y - x) ^ 7) := by
  rw [show b * a * (y - x) ^ 7 = -(a * b * (x - y) ^ 7) by ring, Valuation.map_neg]

theorem seventh_power_product_le_1 (m a b c x A : Γ) (hm : m ≠ 0) (hb : b ≤ m) (hc : c ≤ m)
    (h : m * x ≤ c * A) : a * b * x ^ 7 ≤ a * c * A ^ 7 := by
  have h7 : (m * x) ^ 7 ≤ (c * A) ^ 7 := pow_le_pow_left' h 7
  have hk : b * c ^ 6 ≤ m ^ 7 := by
    calc b * c ^ 6 ≤ m * m ^ 6 := mul_le_mul' hb (pow_le_pow_left' hc 6)
      _ = m ^ 7 := by rw [pow_succ' m 6]
  have h_loc_3471 : m ^ 7 * (a * b * x ^ 7) ≤ m ^ 7 * (a * c * A ^ 7) := by
    calc m ^ 7 * (a * b * x ^ 7) = a * b * (m * x) ^ 7 := by rw [mul_pow]; ac_rfl
      _ ≤ a * b * (c * A) ^ 7 := mul_le_mul' le_rfl h7
      _ = (b * c ^ 6) * (a * c * A ^ 7) := by
        rw [mul_pow, pow_succ c 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ m ^ 7 * (a * c * A ^ 7) := mul_le_mul' hk le_rfl
  have h_le_2842 : m ^ 7 ≠ 0 := pow_ne_zero _ hm
  calc a * b * x ^ 7 = (m ^ 7)⁻¹ * (m ^ 7 * (a * b * x ^ 7)) := (inv_mul_cancel_left₀ h_le_2842 _).symm
    _ ≤ (m ^ 7)⁻¹ * (m ^ 7 * (a * c * A ^ 7)) := mul_le_mul' le_rfl h_loc_3471
    _ = a * c * A ^ 7 := inv_mul_cancel_left₀ h_le_2842 _

theorem balanced_four_term_estimate {F : Type} [Field F] (w : Valuation F Γ) (m P Q : Γ)
    (a b c e la lb lc le : F) (hm : w (a + b) = m) (hm0 : m ≠ 0) (ha : w a ≤ m) (hb : w b ≤ m)
    (hc : w c ≤ m) (he : w e ≤ m) (hs : c + e = -(a + b))
    (hl : a * la + b * lb + c * lc + e * le = 0)
    (hP : w (a * b * (la - lb) ^ 7) = P) (hQ : w (c * e * (lc - le) ^ 7) = Q) :
    w (a * c * (la - lc) ^ 7) ≤ max P Q := by
  have local_valuation_transfer_of_variable_family : (a + b) * (la - lc) = -(b * (lb - la) + e * (le - lc)) := by
    linear_combination hl - lc * hs
  have hx : m * w (la - lc) ≤ max (w b * w (la - lb)) (w e * w (lc - le)) := by
    rw [← hm, ← Valuation.map_mul, local_valuation_transfer_of_variable_family, Valuation.map_neg]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_sub_swap w lb la,
      Valuation.map_sub_swap w le lc]
  rw [← hP, ← hQ]
  simp only [Valuation.map_mul, Valuation.map_pow]
  rcases le_max_iff.mp hx with h | h
  · exact le_max_of_le_left (seventh_power_product_le_1 m (w a) (w c) (w b) _ _ hm0 hc hb h)
  · refine le_max_of_le_right ?_
    calc w a * w c * w (la - lc) ^ 7 = w c * w a * w (la - lc) ^ 7 := by ac_rfl
      _ ≤ _ := seventh_power_product_le_1 m (w c) (w a) (w e) _ _ hm0 ha he h

theorem coordinate_le_four_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem pair_sum_value_of_height_gap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u)
    (hz : w_arith.LevelSeven_1.o153732 D w u < w_arith.LevelSeven_1.f670928 D w u) : w (u 0 + u 1) < n746359 w u := by
  have hle : w (u 0 + u 1) ≤ n746359 w u :=
    (Valuation.map_add _ _ _).trans (max_le (coordinate_le_four_max w u 0) (coordinate_le_four_max w u 1))
  rcases lt_or_eq_of_le hle with h | hm
  · exact h
  exfalso
  refine (not_le.mpr hz) ?_
  have hm0 : n746359 w u ≠ 0 := by
    rw [← hm]; exact (Valuation.ne_zero_iff w).mpr (hu.off 0 1 (by decide))
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h4, map_zero]
  have hul : ∀ i, u i * (D (u i) / u i) = D (u i) := fun i => mul_div_cancel₀ _ (hu.ne i)
  have hl : u 0 * (D (u 0) / u 0) + u 1 * (D (u 1) / u 1) + u 2 * (D (u 2) / u 2) +
      u 3 * (D (u 3) / u 3) = 0 := by rw [hul, hul, hul, hul]; exact hD
  have h_le_2175 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
  have h_le_3993 : u 3 + u 2 = -(u 0 + u 1) := by linear_combination h4
  have h_le_4050 : w (u 1 + u 0) = n746359 w u := by rw [add_comm]; exact hm
  have hb := coordinate_le_four_max w u
  have hpp : ∀ i j, w_arith.LevelSeven_1.pp D w u i j =
      w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) / n746359 w u ^ 2 := by
    intro i j
    unfold w_arith.LevelSeven_1.pp
    rw [log_deriv_div_eq_sub_4 D (hu.ne i) (hu.ne j)]
  have key : ∀ i j, w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) ≤
      max (w (u 0 * u 1 * (D (u 0) / u 0 - D (u 1) / u 1) ^ 7))
        (w (u 2 * u 3 * (D (u 2) / u 2 - D (u 3) / u 3) ^ 7)) := by
    have h_loc_12360 := balanced_four_term_estimate w _ _ _ (u 0) (u 1) (u 2) (u 3)
      (D (u 0) / u 0) (D (u 1) / u 1) (D (u 2) / u 2) (D (u 3) / u 3) hm hm0 (hb 0) (hb 1)
      (hb 2) (hb 3) h_le_2175 hl rfl rfl
    have h_loc_12659 := balanced_four_term_estimate w _ _ _ (u 0) (u 1) (u 3) (u 2)
      (D (u 0) / u 0) (D (u 1) / u 1) (D (u 3) / u 3) (D (u 2) / u 2) hm hm0 (hb 0) (hb 1)
      (hb 3) (hb 2) h_le_3993 (by linear_combination hl) rfl (valuation_mul_sub_pow_swap w _ _ _ _)
    have height_mul_size_le := balanced_four_term_estimate w _ _ _ (u 1) (u 0) (u 2) (u 3)
      (D (u 1) / u 1) (D (u 0) / u 0) (D (u 2) / u 2) (D (u 3) / u 3) h_le_4050 hm0 (hb 1) (hb 0)
      (hb 2) (hb 3) (by linear_combination h4) (by linear_combination hl)
      (valuation_mul_sub_pow_swap w _ _ _ _) rfl
    have h_loc_16737 := balanced_four_term_estimate w _ _ _ (u 1) (u 0) (u 3) (u 2)
      (D (u 1) / u 1) (D (u 0) / u 0) (D (u 3) / u 3) (D (u 2) / u 2) h_le_4050 hm0 (hb 1) (hb 0)
      (hb 3) (hb 2) (by linear_combination h4) (by linear_combination hl)
      (valuation_mul_sub_pow_swap w _ _ _ _) (valuation_mul_sub_pow_swap w _ _ _ _)
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals first
      | (simp only [sub_self]; simp)
      | exact le_max_left _ _
      | exact le_max_right _ _
      | exact (valuation_mul_sub_pow_swap w _ _ _ _).le.trans (le_max_left _ _)
      | exact (valuation_mul_sub_pow_swap w _ _ _ _).le.trans (le_max_right _ _)
      | exact h_loc_12360 | exact h_loc_12659 | exact height_mul_size_le | exact h_loc_16737
      | exact (valuation_mul_sub_pow_swap w _ _ _ _).le.trans h_loc_12360
      | exact (valuation_mul_sub_pow_swap w _ _ _ _).le.trans h_loc_12659
      | exact (valuation_mul_sub_pow_swap w _ _ _ _).le.trans height_mul_size_le
      | exact (valuation_mul_sub_pow_swap w _ _ _ _).le.trans h_loc_16737
  unfold w_arith.LevelSeven_1.f670928 w_arith.LevelSeven_1.o153732
  refine Finset.sup_le fun c _ => ?_
  have height_ratio_le : ∀ x y : Γ, x ≤ y → x / n746359 w u ^ 2 ≤ y / n746359 w u ^ 2 := fun x y h => by
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl
  rw [hpp, hpp, hpp]
  rcases le_max_iff.mp (key c.1 c.2) with h | h
  · exact le_max_of_le_left (height_ratio_le _ _ h)
  · exact le_max_of_le_right (height_ratio_le _ _ h)

theorem lt_of_log_lt_nonzero {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : eta_100 x < eta_100 y) : x < y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem log_lt_of_lt {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : sum_109 x = 0) (hy0 : sum_109 y = 0)
    (h : x < y) : eta_100 x < eta_100 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hx0 hy0
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact h
  · rw [hx0, hy0] at h; exact absurd h (lt_irrefl _)

theorem transformed_fiber_comparison (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (h_loc_8439 : o153732 D S.wei_121 u < f670928 D S.wei_121 u) (h_diff_64 : o153732 D (S.w d) u < f670928 D (S.w d) u) (h_loc_1758 : ¬ SquareCornerBounds D (S.w d) u) (h0 : S.wei_121 (u 0) = n746359 S.wei_121 u) (hd : S.w d (u 0) ≠ n746359 (S.w d) u) :
    eta_100 (strict_valuation_product_bounds D (S.w d) (S.δ d) u) = eta_100 (strict_valuation_product_bounds D S.wei_121 S.δ0 u) := by
  exfalso
  apply h_loc_1758
  have eva_108 : ∀ (v : Valuation F Γ) {g : F}, g ≠ 0 → v g ≠ 0 :=
    fun v g hg => (Valuation.ne_zero_iff v).mpr hg
  have analytic_polynomial_condition_of_special_linear := pair_sum_value_of_height_gap D S.wei_121 u hu h_loc_8439
  have noe_100 := pair_sum_value_of_height_gap D (S.w d) u hu h_diff_64
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have h1 : S.wei_121 (u 1) = n746359 S.wei_121 u := by
    have hlt : S.wei_121 (u 0 + u 1) < S.wei_121 (-u 0) := by rw [Valuation.map_neg, h0]; exact analytic_polynomial_condition_of_special_linear
    have := Valuation.map_add_eq_of_lt_right S.wei_121 hlt
    rw [show u 0 + u 1 + -u 0 = u 1 by ring, Valuation.map_neg] at this
    rw [this, h0]
  have has_matrix_derivative_at_ratio : S.w d (u 0) < n746359 (S.w d) u := lt_of_le_of_ne (coordinate_le_four_max _ u 0) hd
  have exists_normalized_moment_derivative : S.w d (u 1) < n746359 (S.w d) u := by
    refine lt_of_le_of_ne (coordinate_le_four_max _ u 1) fun h_prime_12 => ?_
    have := Valuation.map_add_eq_of_lt_right (S.w d) (has_matrix_derivative_at_ratio.trans_eq h_prime_12.symm)
    exact absurd (this.trans h_prime_12) (ne_of_lt noe_100)
  have h23 : S.w d (u 2 + u 3) < n746359 (S.w d) u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg]; exact noe_100
  have h3 : S.w d (u 3) = n746359 (S.w d) u := by
    by_contra h3
    have h_loc_24669 : S.w d (u 3) < n746359 (S.w d) u := lt_of_le_of_ne (coordinate_le_four_max _ u 3) h3
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (u i))
    change n746359 (S.w d) u = S.w d (u k) at hk
    fin_cases k
    · exact absurd hk (ne_of_gt has_matrix_derivative_at_ratio)
    · exact absurd hk (ne_of_gt exists_normalized_moment_derivative)
    · have := Valuation.map_add_eq_of_lt_left (S.w d) (h_loc_24669.trans_eq hk)
      exact absurd (this.trans hk.symm) (ne_of_lt h23)
    · exact absurd hk (ne_of_gt h_loc_24669)
  refine ⟨h_diff_64, ?_, h3 ▸ noe_100⟩
  apply lt_of_log_lt_nonzero (eva_108 _ (hu.off 0 1 (by decide))) (eva_108 _ (hu.ne 1))
  rw [S.size, S.size]
  apply log_lt_of_lt (eva_108 _ (hu.off 0 1 (by decide))) (eva_108 _ (hu.ne 1)) (S.sum_compl_eq_zero_1 _) (S.sum_compl_eq_zero_1 _)
  rw [h1]
  exact analytic_polynomial_condition_of_special_linear

theorem log_value_coe_eq_fst (x : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [eta_100]

theorem order_coe (x : Multiplicative (ℝ ×ₗ ℤ)) :
    sum_109 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [sum_109]

def value_group_real_hom : Γ →*₀ ℝ where
  toFun γ := if γ = 0 then 0 else Real.exp (eta_100 γ)
  map_zero' := by simp
  map_one' := by
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [one_ne_zero, ↓reduceIte, h1, log_value_coe_eq_fst]
    simp
  map_mul' a b := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
    rw [← WithZero.coe_mul]
    simp only [WithZero.coe_ne_zero, ↓reduceIte, log_value_coe_eq_fst, toAdd_mul, ofLex_add,
      Prod.fst_add, Real.exp_add]

theorem real_value_eq_exp_primary {a : Γ} (ha : a ≠ 0) : value_group_real_hom a = Real.exp (eta_100 a) := by
  simp [value_group_real_hom, ha]

theorem real_value_eq_zero_iff {a : Γ} : value_group_real_hom a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    rw [real_value_eq_exp_primary ha] at h
    exact (Real.exp_pos _).ne' h
  · rintro rfl
    simp

theorem value_group_real_hom_nonneg (a : Γ) : 0 ≤ value_group_real_hom a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [real_value_eq_exp_primary ha]
    exact (Real.exp_pos _).le

theorem monotone_value_group_real_hom : Monotone value_group_real_hom := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using value_group_real_hom_nonneg b
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm hab zero_le)
  rw [real_value_eq_exp_primary ha, real_value_eq_exp_primary hb]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [log_value_coe_eq_fst, log_value_coe_eq_fst]
  apply Real.exp_le_exp.mpr
  have h2 : Multiplicative.toAdd x ≤ Multiplicative.toAdd y :=
    Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hab)
  exact (Prod.Lex.le_iff'.mp h2).1

theorem real_hom_eq_of_log_eq {a b : Γ} (h : eta_100 a = eta_100 b) (hz : a = 0 ↔ b = 0) :
    value_group_real_hom a = value_group_real_hom b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [hz.mp rfl]
  · rw [real_value_eq_exp_primary ha, real_value_eq_exp_primary (fun hb => ha (hz.mpr hb)), h]

theorem real_coordinate_eq_of_comparison {a b : Γ} (h : value_group_real_hom a = value_group_real_hom b) : eta_100 a = eta_100 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 0 := real_value_eq_zero_iff.mp (by rw [← h]; simp)
    rw [hb]
  have hb : b ≠ 0 := fun hb => ha (real_value_eq_zero_iff.mp (by rw [h, hb]; simp))
  rw [real_value_eq_exp_primary ha, real_value_eq_exp_primary hb] at h
  exact Real.exp_injective h

theorem real_hom_inj_of_order_zero {a b : Γ} (ha : sum_109 a = 0) (hb : sum_109 b = 0)
    (h : value_group_real_hom a = value_group_real_hom b) : a = b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact (real_value_eq_zero_iff.mp (by rw [← h]; simp)).symm
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := fun hb => ha0 (real_value_eq_zero_iff.mp (by rw [h, hb]; simp))
  have hl := real_coordinate_eq_of_comparison h
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp analytic_polynomial_condition_of_special_linear
  rw [log_value_coe_eq_fst, log_value_coe_eq_fst] at hl
  rw [order_coe] at ha hb
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem value_group_real_hom_max (a b : Γ) :
    value_group_real_hom (max a b) = max (value_group_real_hom a) (value_group_real_hom b) :=
  monotone_value_group_real_hom.map_max

theorem real_hom_min (a b : Γ) :
    value_group_real_hom (min a b) = min (value_group_real_hom a) (value_group_real_hom b) :=
  monotone_value_group_real_hom.map_min

theorem sup_fin_four_3 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (max (max (f 0) (f 1)) (f 2)) (f 3) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · simp only [max_le_iff]
    exact ⟨⟨⟨Finset.le_sup (f := f) (Finset.mem_univ 0),
      Finset.le_sup (f := f) (Finset.mem_univ 1)⟩,
      Finset.le_sup (f := f) (Finset.mem_univ 2)⟩, Finset.le_sup (f := f) (Finset.mem_univ 3)⟩

def valuation_weight_3 {F : Type} [Field F] (w : Valuation F Γ) (x : F) : ℝ := value_group_real_hom (w x)

theorem valuation_transform_mul {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    valuation_weight_3 w (x * y) = valuation_weight_3 w x * valuation_weight_3 w y := by
  simp [valuation_weight_3]

theorem valuation_weight_div_1 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    valuation_weight_3 w (x / y) = valuation_weight_3 w x / valuation_weight_3 w y := by
  simp [valuation_weight_3, map_div₀]

theorem real_weight_inv {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    valuation_weight_3 w x⁻¹ = (valuation_weight_3 w x)⁻¹ := by
  simp [valuation_weight_3, map_inv₀]

theorem valuation_weight_pow {F : Type} [Field F] (w : Valuation F Γ) (x : F) (n : ℕ) :
    valuation_weight_3 w (x ^ n) = valuation_weight_3 w x ^ n := by
  simp [valuation_weight_3]

theorem valuation_weight_neg {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    valuation_weight_3 w (-x) = valuation_weight_3 w x := by
  simp [valuation_weight_3]

theorem weighted_valuation_one {F : Type} [Field F] (w : Valuation F Γ) : valuation_weight_3 w 1 = 1 := by
  simp [valuation_weight_3]

theorem valuation_weight_nonneg_1 {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    0 ≤ valuation_weight_3 w x := value_group_real_hom_nonneg _

theorem valuation_weight_pos_1 {F : Type} [Field F] (w : Valuation F Γ) {x : F} (hx : x ≠ 0) :
    0 < valuation_weight_3 w x := by
  refine lt_of_le_of_ne (valuation_weight_nonneg_1 w x) (fun h => hx ?_)
  exact (Valuation.zero_iff w).mp (real_value_eq_zero_iff.mp h.symm)

theorem valuation_weight_le {F : Type} [Field F] (w : Valuation F Γ) {x : F} {c : Γ} (h : w x ≤ c) :
    valuation_weight_3 w x ≤ value_group_real_hom c := monotone_value_group_real_hom h

theorem valuation_weight_add_le_max {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    valuation_weight_3 w (x + y) ≤ max (valuation_weight_3 w x) (valuation_weight_3 w y) := by
  unfold valuation_weight_3
  rw [← value_group_real_hom_max]
  exact monotone_value_group_real_hom (w.map_add x y)

theorem valuation_weight_sub_le {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    valuation_weight_3 w (x - y) ≤ max (valuation_weight_3 w x) (valuation_weight_3 w y) := by
  rw [sub_eq_add_neg, ← valuation_weight_neg w y]
  exact valuation_weight_add_le_max w x (-y)

theorem real_weight_le_max_sub {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    valuation_weight_3 w x ≤ max (valuation_weight_3 w (x - y)) (valuation_weight_3 w y) := by
  have := valuation_weight_add_le_max w (x - y) y
  rwa [sub_add_cancel] at this

theorem weight_add_le_scaled_max {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : WeightedFiberEstimate 2 w δ) (g h : F) :
    valuation_weight_3 w (δ (g + h) - δ g - δ h) ≤
      valuation_weight_3 w 2 * max (valuation_weight_3 w g) (valuation_weight_3 w h) := by
  have := monotone_value_group_real_hom (hδ.add g h)
  simpa [valuation_weight_3, value_group_real_hom_max] using this

theorem automorphy_numerator_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : WeightedFiberEstimate 2 w δ) (g h : F) :
    valuation_weight_3 w (δ (g * h) - g * δ h - h * δ g) ≤
      valuation_weight_3 w 2 * (valuation_weight_3 w g * valuation_weight_3 w h) := by
  have := monotone_value_group_real_hom (hδ.mul g h)
  simpa [valuation_weight_3] using this

theorem delta_zero_of_weight_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : WeightedFiberEstimate 2 w δ) : δ 0 = 0 := by
  have := hδ.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
  exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)

theorem weight_delta_one_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : WeightedFiberEstimate 2 w δ) : valuation_weight_3 w (δ 1) ≤ valuation_weight_3 w 2 := by
  have := automorphy_numerator_bound hδ 1 1
  simp only [weighted_valuation_one, one_mul, mul_one] at this
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, valuation_weight_neg] at this

theorem real_weight_delta_neg_one {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : WeightedFiberEstimate 2 w δ) : valuation_weight_3 w (δ (-1)) ≤ valuation_weight_3 w 2 := by
  have h1 := weight_add_le_scaled_max hδ 1 (-1)
  rw [add_neg_cancel, delta_zero_of_weight_bound hδ, valuation_weight_neg, weighted_valuation_one, max_self, mul_one] at h1
  have h2 := real_weight_le_max_sub w (δ (-1)) (-(0 - δ 1 - δ (-1)))
  rw [show δ (-1) - -(0 - δ 1 - δ (-1)) = -δ 1 by ring, valuation_weight_neg, valuation_weight_neg] at h2
  exact h2.trans (max_le (weight_delta_one_le hδ) h1)

theorem weighted_valuation_div_two_le {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) {x : F} {c : ℝ}
    (h : valuation_weight_3 w x ≤ valuation_weight_3 w 2 * c) : valuation_weight_3 w (x / 2) ≤ c := by
  rw [valuation_weight_div_1, div_le_iff₀ (valuation_weight_pos_1 w h2)]
  linarith

theorem automorphy_factor_weight_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {g h h' : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (hh' : h' ≠ 0) :
    valuation_weight_3 w (sec_103 D δ g (h * h') - sec_103 D δ g h - sec_103 D δ g h') ≤ valuation_weight_3 w (exists_integral_adjoint_separator D g) := by
  have e : sec_103 D δ g (h * h') - sec_103 D δ g h - sec_103 D δ g h' =
      (-(δ (h * h') - h * δ h' - h' * δ h) * (D g / g) / (h * h')) / 2 := by
    unfold sec_103 symbol
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e]
  apply weighted_valuation_div_two_le w h2
  rw [valuation_weight_div_1, valuation_transform_mul, valuation_weight_neg, valuation_transform_mul,
    div_le_iff₀ (mul_pos (valuation_weight_pos_1 w hh) (valuation_weight_pos_1 w hh'))]
  have := automorphy_numerator_bound hδ h h'
  have hn := valuation_weight_nonneg_1 w (exists_integral_adjoint_separator D g)
  unfold exists_integral_adjoint_separator at hn ⊢
  nlinarith [valuation_weight_nonneg_1 w (D g / g)]

theorem real_weight_factor_neg_one {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    valuation_weight_3 w (sec_103 D δ g (-1)) ≤ valuation_weight_3 w (exists_integral_adjoint_separator D g) := by
  have e : sec_103 D δ g (-1) = δ (-1) * (D g / g) / 2 := by
    unfold sec_103 symbol
    rw [map_neg, D.map_one_eq_zero]
    field_simp
    ring
  rw [e]
  apply weighted_valuation_div_two_le w h2
  rw [valuation_transform_mul]
  unfold exists_integral_adjoint_separator
  exact mul_le_mul_of_nonneg_right (real_weight_delta_neg_one hδ) (valuation_weight_nonneg_1 _ _)

theorem automorphy_neg_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    valuation_weight_3 w (sec_103 D δ g (-h) - sec_103 D δ g h) ≤ valuation_weight_3 w (exists_integral_adjoint_separator D g) := by
  have h1 := automorphy_factor_weight_bound D hδ h2 hg (neg_ne_zero.mpr one_ne_zero) hh
  rw [neg_one_mul] at h1
  have h3 := valuation_weight_add_le_max w (sec_103 D δ g (-h) - sec_103 D δ g (-1) - sec_103 D δ g h) (sec_103 D δ g (-1))
  rw [show sec_103 D δ g (-h) - sec_103 D δ g (-1) - sec_103 D δ g h + sec_103 D δ g (-1) =
    sec_103 D δ g (-h) - sec_103 D δ g h by ring] at h3
  exact h3.trans (max_le h1 (real_weight_factor_neg_one D hδ h2 hg))

theorem factor_self {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : sec_103 D δ g g = 0 := by
  unfold sec_103 symbol
  simp

theorem real_weight_factor_inv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    valuation_weight_3 w (sec_103 D δ g⁻¹ h + sec_103 D δ g h) ≤ valuation_weight_3 w (exists_integral_adjoint_separator D h) := by
  have e : sec_103 D δ g⁻¹ h + sec_103 D δ g h =
      (δ 1 - (δ (g * g⁻¹) - g * δ g⁻¹ - g⁻¹ * δ g)) * (D h / h) / 2 := by
    rw [mul_inv_cancel₀ hg]
    unfold sec_103 symbol
    rw [D.leibniz_inv, smul_eq_mul]
    field_simp
    ring
  rw [e]
  apply weighted_valuation_div_two_le w h2
  rw [valuation_transform_mul]
  unfold exists_integral_adjoint_separator
  apply mul_le_mul_of_nonneg_right _ (valuation_weight_nonneg_1 _ _)
  have hm := automorphy_numerator_bound hδ g g⁻¹
  have hgg : valuation_weight_3 w g * valuation_weight_3 w g⁻¹ = 1 := by
    rw [← valuation_transform_mul, mul_inv_cancel₀ hg, weighted_valuation_one]
  rw [hgg, mul_one] at hm
  exact (valuation_weight_sub_le w _ _).trans (max_le (weight_delta_one_le hδ) hm)

theorem weight_one_add_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (h_le_3732 : 1 + h ≠ 0) :
    valuation_weight_3 w ((1 + h) * sec_103 D δ g (1 + h) - h * sec_103 D δ g h) ≤
      max 1 (valuation_weight_3 w h) * valuation_weight_3 w (exists_integral_adjoint_separator D g) := by
  have e : (1 + h) * sec_103 D δ g (1 + h) - h * sec_103 D δ g h =
      -((δ (1 + h) - δ 1 - δ h) + δ 1) * (D g / g) / 2 := by
    unfold sec_103 symbol
    rw [map_add, D.map_one_eq_zero, zero_add]
    field_simp
    ring
  rw [e]
  apply weighted_valuation_div_two_le w h2
  rw [valuation_transform_mul, valuation_weight_neg]
  unfold exists_integral_adjoint_separator
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (valuation_weight_nonneg_1 _ _)
  have ha := weight_add_le_scaled_max hδ 1 h
  rw [weighted_valuation_one] at ha
  have h1 := weight_delta_one_le hδ
  have h2p := valuation_weight_nonneg_1 w 2
  refine (valuation_weight_add_le_max w _ _).trans (max_le ha ?_)
  nlinarith [le_max_left 1 (valuation_weight_3 w h)]

theorem log_deriv_weight_eq_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : F) :
    valuation_weight_3 w (exists_integral_adjoint_separator D x) = valuation_weight_3 w (D x) / valuation_weight_3 w x := by
  unfold exists_integral_adjoint_separator
  rw [valuation_weight_div_1]

theorem log_deriv_neg_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem real_weight_log_deriv_inv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x : F} (hx : x ≠ 0) :
    valuation_weight_3 w (exists_integral_adjoint_separator D x⁻¹) = valuation_weight_3 w (exists_integral_adjoint_separator D x) := by
  have e : exists_integral_adjoint_separator D x⁻¹ = -exists_integral_adjoint_separator D x := by
    unfold exists_integral_adjoint_separator
    rw [D.leibniz_inv, smul_eq_mul]
    field_simp
  rw [e, valuation_weight_neg]

theorem real_weight_log_deriv_mul {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation_weight_3 w (exists_integral_adjoint_separator D (x * y)) ≤ max (valuation_weight_3 w (exists_integral_adjoint_separator D x)) (valuation_weight_3 w (exists_integral_adjoint_separator D y)) := by
  have e : exists_integral_adjoint_separator D (x * y) = exists_integral_adjoint_separator D x + exists_integral_adjoint_separator D y := by
    unfold exists_integral_adjoint_separator
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e]
  exact valuation_weight_add_le_max w _ _

theorem log_deriv_one_add_weight {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {c : F} (h : valuation_weight_3 w (1 + c) = valuation_weight_3 w c) :
    valuation_weight_3 w (exists_integral_adjoint_separator D (1 + c)) = valuation_weight_3 w (exists_integral_adjoint_separator D c) := by
  rw [log_deriv_weight_eq_div, log_deriv_weight_eq_div, h, map_add, D.map_one_eq_zero, zero_add]

theorem real_weight_one_add_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ δ' : F → F} (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {U h : F}
    (hU : U ≠ 0) (hh : h ≠ 0) (hk : 1 + h ≠ 0)
    (pol_110 : valuation_weight_3 w (sec_103 D δ' U (-(1 + h)) - sec_103 D δ U (-(1 + h))) ≤
      max (valuation_weight_3 w (exists_integral_adjoint_separator D U)) (valuation_weight_3 w (exists_integral_adjoint_separator D (-(1 + h)))))
    (h_loc_1577 : valuation_weight_3 w h = 1) (hrk : valuation_weight_3 w (1 + h) = 1) :
    valuation_weight_3 w (-(1 + h) * sec_103 D δ' U (-(1 + h)) + h * sec_103 D δ U h) ≤
      max (valuation_weight_3 w (exists_integral_adjoint_separator D U)) (valuation_weight_3 w (exists_integral_adjoint_separator D h)) := by
  have h_le_4979 : valuation_weight_3 w (exists_integral_adjoint_separator D (-(1 + h))) = valuation_weight_3 w (exists_integral_adjoint_separator D h) := by
    rw [log_deriv_neg_2, log_deriv_one_add_weight D w (hrk.trans h_loc_1577.symm)]
  rw [h_le_4979] at pol_110
  have e : -(1 + h) * sec_103 D δ' U (-(1 + h)) + h * sec_103 D δ U h =
      -(1 + h) * (sec_103 D δ' U (-(1 + h)) - sec_103 D δ U (-(1 + h))) +
      (-(1 + h) * (sec_103 D δ U (-(1 + h)) - sec_103 D δ U (1 + h))) +
      -((1 + h) * sec_103 D δ U (1 + h) - h * sec_103 D δ U h) := by ring
  rw [e]
  have t2 := automorphy_neg_error_bound D hδ h2 hU hk
  have matrix_submodule_bound_combined := weight_one_add_ratio_bound D hδ h2 hU hh hk
  rw [h_loc_1577, max_self, one_mul] at matrix_submodule_bound_combined
  refine (valuation_weight_add_le_max w _ _).trans (max_le ((valuation_weight_add_le_max w _ _).trans (max_le ?_ ?_)) ?_)
  · rw [valuation_transform_mul, valuation_weight_neg, hrk, one_mul]
    exact pol_110
  · rw [valuation_transform_mul, valuation_weight_neg, hrk, one_mul]
    exact t2.trans (le_max_left _ _)
  · rw [valuation_weight_neg]
    exact matrix_submodule_bound_combined.trans (le_max_left _ _)

theorem real_weight_one_sub_ratio {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ δ' : F → F} (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {U b : F}
    (hU : U ≠ 0) (hb : b ≠ 0) (hA : 1 + -(b * U⁻¹) ≠ 0)
    (pol_110 : valuation_weight_3 w (sec_103 D δ' U b - sec_103 D δ U b) ≤
      max (valuation_weight_3 w (exists_integral_adjoint_separator D U)) (valuation_weight_3 w (exists_integral_adjoint_separator D b)))
    (computability_principle_3 : valuation_weight_3 w b = valuation_weight_3 w U) (h_le_1793 : valuation_weight_3 w (1 + -(b * U⁻¹)) ≤ 1) :
    valuation_weight_3 w (b * sec_103 D δ' U b - U * (1 + -(b * U⁻¹)) * sec_103 D δ U⁻¹ (-(1 + -(b * U⁻¹)))) ≤
      valuation_weight_3 w U * max (valuation_weight_3 w (exists_integral_adjoint_separator D U)) (valuation_weight_3 w (exists_integral_adjoint_separator D b)) := by
  set V := U⁻¹ with hV
  set m := -(b * V) with hm
  set A := 1 + m with h_arg_14139
  have hV0 : V ≠ 0 := inv_ne_zero hU
  have h_mem_1614 : b * V ≠ 0 := mul_ne_zero hb hV0
  have hm0 : m ≠ 0 := neg_ne_zero.mpr h_mem_1614
  have h_loc_5218 := valuation_weight_pos_1 w hU
  have hrm : valuation_weight_3 w m = 1 := by
    rw [hm, valuation_weight_neg, valuation_transform_mul, hV, real_weight_inv, computability_principle_3]
    field_simp
  have h_loc_15664 : valuation_weight_3 w (exists_integral_adjoint_separator D V) = valuation_weight_3 w (exists_integral_adjoint_separator D U) := real_weight_log_deriv_inv D w hU
  have e : b * sec_103 D δ' U b - U * A * sec_103 D δ V (-A) =
      b * (sec_103 D δ' U b - sec_103 D δ U b) + b * (sec_103 D δ V b + sec_103 D δ U b) +
      b * ((sec_103 D δ V (-(b * V)) - sec_103 D δ V (b * V)) +
        (sec_103 D δ V (b * V) - sec_103 D δ V b - sec_103 D δ V V) + sec_103 D δ V V) -
      U * (A * sec_103 D δ V A - m * sec_103 D δ V m) + U * A * (-(sec_103 D δ V (-A) - sec_103 D δ V A)) := by
    have h_loc_6669 : U * m = -b := by rw [hm, hV]; field_simp
    rw [h_arg_14139, ← hm]
    linear_combination (-(sec_103 D δ V m)) * h_loc_6669
  rw [e]
  have integral_base_of_positive_level := real_weight_factor_inv D hδ h2 hU hb
  have h_loc_24248 := automorphy_neg_error_bound D hδ h2 hV0 h_mem_1614
  have h_loc_1144 := automorphy_factor_weight_bound D hδ h2 hV0 hb hV0
  have polynomial_criterion_of_valuation_reduction := weight_one_add_ratio_bound D hδ h2 hV0 hm0 hA
  have prime_condition_of_torsion_uniformization := automorphy_neg_error_bound D hδ h2 hV0 hA
  rw [hrm, max_self, one_mul] at polynomial_criterion_of_valuation_reduction
  rw [factor_self] at h_loc_1144 ⊢
  rw [h_loc_15664] at h_loc_24248 h_loc_1144 polynomial_criterion_of_valuation_reduction prime_condition_of_torsion_uniformization
  set M := max (valuation_weight_3 w (exists_integral_adjoint_separator D U)) (valuation_weight_3 w (exists_integral_adjoint_separator D b))
  have hM1 : valuation_weight_3 w (exists_integral_adjoint_separator D U) ≤ M := le_max_left _ _
  have hM2 : valuation_weight_3 w (exists_integral_adjoint_separator D b) ≤ M := le_max_right _ _
  have h_loc_12930 : 0 ≤ M := (valuation_weight_nonneg_1 _ _).trans hM1
  have det_102 : valuation_weight_3 w ((sec_103 D δ V (-(b * V)) - sec_103 D δ V (b * V)) +
      (sec_103 D δ V (b * V) - sec_103 D δ V b - 0) + 0) ≤ M := by
    rw [add_zero]
    refine (valuation_weight_add_le_max w _ _).trans (max_le (h_loc_24248.trans hM1) ?_)
    rw [sub_zero]
    simpa using h_loc_1144.trans hM1
  refine (valuation_weight_add_le_max w _ _).trans (max_le ((valuation_weight_sub_le w _ _).trans (max_le
    ((valuation_weight_add_le_max w _ _).trans (max_le ((valuation_weight_add_le_max w _ _).trans
      (max_le ?_ ?_)) ?_)) ?_)) ?_)
  · rw [valuation_transform_mul, computability_principle_3]
    exact mul_le_mul_of_nonneg_left pol_110 h_loc_5218.le
  · rw [valuation_transform_mul, computability_principle_3]
    exact mul_le_mul_of_nonneg_left (integral_base_of_positive_level.trans hM2) h_loc_5218.le
  · rw [valuation_transform_mul, computability_principle_3]
    exact mul_le_mul_of_nonneg_left det_102 h_loc_5218.le
  · rw [valuation_transform_mul]
    exact mul_le_mul_of_nonneg_left (polynomial_criterion_of_valuation_reduction.trans hM1) h_loc_5218.le
  · rw [valuation_transform_mul, valuation_transform_mul, valuation_weight_neg]
    calc valuation_weight_3 w U * valuation_weight_3 w A * valuation_weight_3 w (sec_103 D δ V (-A) - sec_103 D δ V A)
        ≤ valuation_weight_3 w U * 1 * M := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h_le_1793 h_loc_5218.le) (prime_condition_of_torsion_uniformization.trans hM1)
            (valuation_weight_nonneg_1 _ _) (by positivity)
      _ = valuation_weight_3 w U * M := by ring

theorem weighted_valuation_le_max_add {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    valuation_weight_3 w x ≤ max (valuation_weight_3 w (x + y)) (valuation_weight_3 w y) := by
  have := valuation_weight_sub_le w (x + y) y
  rwa [add_sub_cancel_right] at this

theorem tuple_weight_max {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    value_group_real_hom (n746359 w v) = max (max (max (valuation_weight_3 w (v 0)) (valuation_weight_3 w (v 1)))
      (valuation_weight_3 w (v 2))) (valuation_weight_3 w (v 3)) := by
  unfold n746359
  rw [sup_fin_four_3]
  simp only [value_group_real_hom_max, valuation_weight_3]

theorem real_hom_sup_congr {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f g : ι → Γ)
    (h : ∀ i, value_group_real_hom (f i) = value_group_real_hom (g i)) :
    value_group_real_hom (s.sup f) = value_group_real_hom (s.sup g) := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup s hs f
  obtain ⟨j, hj, h_ne_zero_181⟩ := Finset.exists_mem_eq_sup s hs g
  apply le_antisymm
  · rw [hfi, h i]
    exact monotone_value_group_real_hom (Finset.le_sup hi)
  · rw [h_ne_zero_181, ← h j]
    exact monotone_value_group_real_hom (Finset.le_sup hj)

theorem normalized_log_deriv_weight {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    value_group_real_hom (w_arith.LevelSeven_1.pp D w u i j) =
      valuation_weight_3 w (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7) / value_group_real_hom (n746359 w u) ^ 2 := by
  unfold w_arith.LevelSeven_1.pp
  rw [map_div₀, map_pow]
  rfl

theorem normalized_tuple_weight {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    value_group_real_hom (scaled_from_cols_weight_le w u) = min (max (valuation_weight_3 w (u 0)) (valuation_weight_3 w (u 1)))
      (max (valuation_weight_3 w (u 2)) (valuation_weight_3 w (u 3))) / value_group_real_hom (n746359 w u) := by
  unfold scaled_from_cols_weight_le
  rw [map_div₀, real_hom_min, value_group_real_hom_max, value_group_real_hom_max]
  rfl

def weighted_scale_expression (e n b N s j : ℝ) : ℝ :=
  max (max ((e * n) ^ 7) (((b / N) ^ 7 * e ^ 2 / s ^ 5) ^ 7))
    (max ((s * e) ^ 6 * j ^ 8) (j ^ 14))

theorem real_height_polynomial_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    value_group_real_hom (w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u) = weighted_scale_expression (value_group_real_hom (w_arith.LevelSeven_1.f670928 D w u))
      (value_group_real_hom (w_arith.LevelSeven_1.o153732 D w u)) (valuation_weight_3 w (u 0 + u 1))
      (value_group_real_hom (n746359 w u)) (value_group_real_hom (scaled_from_cols_weight_le w u))
      (value_group_real_hom (w_arith.LevelSeven_1.valuation_threshold_1 D w δ u)) := by
  unfold w_arith.LevelSeven_1.strict_valuation_product_bounds weighted_scale_expression
  simp only [value_group_real_hom_max, map_mul, map_pow, map_div₀]
  rfl

theorem valuation_polynomial_congr {e n b N s j j' : ℝ} (he : 0 ≤ e) (hn : 0 ≤ n) (eva_108 : n ≤ e) (hs : 0 < s)
    (hb : b / N = s) (hj : 0 ≤ j) (hj' : 0 ≤ j')
    (h1 : j ≤ max j' (max (s * e) n)) (h2 : j' ≤ max j (max (s * e) n)) :
    weighted_scale_expression e n b N s j = weighted_scale_expression e n b N s j' := by
  have mem_base_of_mem_dvr_localizations : ((b / N) ^ 7 * e ^ 2 / s ^ 5) ^ 7 = (s * e) ^ 14 := by
    rw [hb]
    field_simp
  have lie_weight_generator : 0 ≤ s * e := mul_nonneg hs.le he
  have key : ∀ x, 0 ≤ x → x ≤ max (s * e) n →
      max ((s * e) ^ 6 * x ^ 8) (x ^ 14) ≤ max ((e * n) ^ 7) ((s * e) ^ 14) := by
    intro x hx hxm
    rcases le_total (s * e) n with hc | hc
    · rw [max_eq_right hc] at hxm
      have h_le_3817 : n ^ 14 ≤ (e * n) ^ 7 := by
        rw [mul_pow, show n ^ 14 = n ^ 7 * n ^ 7 by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn eva_108 7) (pow_nonneg hn 7)
      refine le_max_of_le_left (max_le ?_ ?_)
      · calc (s * e) ^ 6 * x ^ 8 ≤ n ^ 6 * n ^ 8 :=
              mul_le_mul (pow_le_pow_left₀ lie_weight_generator hc 6) (pow_le_pow_left₀ hx hxm 8)
                (pow_nonneg hx 8) (pow_nonneg hn 6)
          _ = n ^ 14 := by ring
          _ ≤ _ := h_le_3817
      · exact (pow_le_pow_left₀ hx hxm 14).trans h_le_3817
    · rw [max_eq_left hc] at hxm
      refine le_max_of_le_right (max_le ?_ ?_)
      · calc (s * e) ^ 6 * x ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxm 8) (pow_nonneg lie_weight_generator 6)
          _ = (s * e) ^ 14 := by ring
      · exact pow_le_pow_left₀ hx hxm 14
  unfold weighted_scale_expression
  rw [mem_base_of_mem_dvr_localizations]
  by_cases hjm : j ≤ max (s * e) n
  · by_cases h_le_3526 : j' ≤ max (s * e) n
    · rw [max_eq_left (key j hj hjm), max_eq_left (key j' hj' h_le_3526)]
    · exact absurd (h2.trans (max_le hjm le_rfl)) h_le_3526
  · have hj1 : j ≤ j' := by
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h hjm
    have h_le_3526 : ¬ j' ≤ max (s * e) n := fun h => hjm (hj1.trans h)
    have hj2 : j' ≤ j := by
      rcases le_max_iff.mp h2 with h | h
      · exact h
      · exact absurd h h_le_3526
    rw [le_antisymm hj1 hj2]

theorem seventh_power_max_comparison_1 {P N x z E M : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (h1 : x ≤ max z E) (h2 : z ≤ max x E) (hM : P * E ^ 7 * N ^ 3 ≤ M) :
    P * x ^ 7 * N ^ 3 ≤ max (P * z ^ 7 * N ^ 3) M ∧
      P * z ^ 7 * N ^ 3 ≤ max (P * x ^ 7 * N ^ 3) M := by
  have mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → P * a ^ 7 * N ^ 3 ≤ P * b ^ 7 * N ^ 3 := by
    intro a b ha hab
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 7) hP)
      (pow_nonneg hN 3)
  constructor
  · rcases le_total z E with h | h
    · rw [max_eq_right h] at h1
      exact le_max_of_le_right ((mono x E hx h1).trans hM)
    · rw [max_eq_left h] at h1
      exact le_max_of_le_left (mono x z hx h1)
  · rcases le_total x E with h | h
    · rw [max_eq_right h] at h2
      exact le_max_of_le_right ((mono z E hz h2).trans hM)
    · rw [max_eq_left h] at h2
      exact le_max_of_le_left (mono z x hz h2)

theorem order_base_max_entry {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (u : Fin 4 → F) : sum_109 (n746359 S.wei_121 u) = 0 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.wei_121 (u i))
  unfold n746359
  rw [hk]
  exact S.sum_compl_eq_zero_1 _

theorem prod_swap_blocks {F : Type} [Field F] (u : Fin 4 → F) :
    (∏ i, exi_116 u i) = ∏ i, u i := by
  simp [exi_116, Fin.prod_univ_four]
  ring

theorem real_hom_max_entry_swap {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    value_group_real_hom (n746359 w (exi_116 u)) = value_group_real_hom (n746359 w u) := by
  rw [tuple_weight_max, tuple_weight_max]
  simp only [exi_116, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_antisymm <;> refine max_le (max_le (max_le ?_ ?_) ?_) ?_ <;>
    simp only [le_max_iff, le_refl, true_or, or_true]

theorem div_mul_div_cancel_1 (a N M : ℝ) (ha : a ≠ 0) : a / N * M / a = M / N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · field_simp

theorem bounded_correspondence_fiber_estimate (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (h_loc_8439 : o153732 D S.wei_121 u < f670928 D S.wei_121 u) (h_diff_64 : o153732 D (S.w d) u < f670928 D (S.w d) u) (h_loc_1758 : SquareCornerBounds D (S.w d) u) (lie_103 : ¬ SquareCornerBounds D S.wei_121 u) :
    eta_100 (strict_valuation_product_bounds D (S.w d) (S.δ d) u) = eta_100 (strict_valuation_product_bounds D S.wei_121 S.δ0 u) := by
  have h2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have log_height_le_of_size_bound : ∀ g, valuation_weight_3 (S.w d) g = valuation_weight_3 S.wei_121 g := fun g =>
    real_hom_eq_of_log_eq (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])
  have hnA : value_group_real_hom (n746359 (S.w d) u) = value_group_real_hom (n746359 S.wei_121 u) := by
    rw [tuple_weight_max, tuple_weight_max]
    simp only [log_height_le_of_size_bound]
  have hpp : ∀ i j, value_group_real_hom (w_arith.LevelSeven_1.pp D (S.w d) u i j) =
      value_group_real_hom (w_arith.LevelSeven_1.pp D S.wei_121 u i j) := by
    intro i j
    rw [normalized_log_deriv_weight, normalized_log_deriv_weight, log_height_le_of_size_bound, hnA]
  have hep : value_group_real_hom (w_arith.LevelSeven_1.f670928 D (S.w d) u) =
      value_group_real_hom (w_arith.LevelSeven_1.f670928 D S.wei_121 u) :=
    real_hom_sup_congr _ Finset.univ_nonempty _ _ (fun c => hpp c.1 c.2)
  have hnn : value_group_real_hom (w_arith.LevelSeven_1.o153732 D (S.w d) u) =
      value_group_real_hom (w_arith.LevelSeven_1.o153732 D S.wei_121 u) := by
    unfold w_arith.LevelSeven_1.o153732
    rw [value_group_real_hom_max, value_group_real_hom_max, hpp, hpp]
  have aev_102 : value_group_real_hom (scaled_from_cols_weight_le (S.w d) u) = value_group_real_hom (scaled_from_cols_weight_le S.wei_121 u) := by
    rw [normalized_tuple_weight, normalized_tuple_weight]
    simp only [log_height_le_of_size_bound, hnA]
  have h_loc_22763 : value_group_real_hom (w_arith.LevelSeven_1.valuation_threshold_1 D (S.w d) (S.δ d) u) =
      valuation_weight_3 S.wei_121 ((∏ i, u i) * w_arith.LevelSeven_1.distinguished_field_element_5 D (S.δ d) u ^ 7) *
        value_group_real_hom (n746359 S.wei_121 u) ^ 3 := by
    unfold w_arith.LevelSeven_1.valuation_threshold_1
    simp only [h_loc_1758, ↓reduceIte]
    rw [map_mul, map_pow, hnA]
    exact congrArg (· * _) (log_height_le_of_size_bound _)
  apply real_coordinate_eq_of_comparison
  rw [real_height_polynomial_formula, real_height_polynomial_formula, hep, hnn, log_height_le_of_size_bound, hnA, aev_102, h_loc_22763]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have eva_108 := hu.ne
  have hei_103 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_loc_17818 : S.w d (u 0) = S.w d (u 1) := by
    have e : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg]; exact h_loc_1758.2.1),
      Valuation.map_neg]
  have h_mem_1088 : S.w d (u 2) = S.w d (u 3) := by
    have e : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact h_loc_1758.2.2), Valuation.map_neg]
  have h_loc_23662 : valuation_weight_3 S.wei_121 (u 0) = valuation_weight_3 S.wei_121 (u 1) := by
    rw [← log_height_le_of_size_bound (u 0), ← log_height_le_of_size_bound (u 1)]
    unfold valuation_weight_3
    rw [h_loc_17818]
  have h_loc_21724 : valuation_weight_3 S.wei_121 (u 2) = valuation_weight_3 S.wei_121 (u 3) := by
    rw [← log_height_le_of_size_bound (u 2), ← log_height_le_of_size_bound (u 3)]
    unfold valuation_weight_3
    rw [h_mem_1088]
  have hb1 : valuation_weight_3 S.wei_121 (u 0 + u 1) ≤ valuation_weight_3 S.wei_121 (u 1) := by
    rw [← log_height_le_of_size_bound (u 0 + u 1), ← log_height_le_of_size_bound (u 1)]
    exact monotone_value_group_real_hom h_loc_1758.2.1.le
  have h_mem_2364 : valuation_weight_3 S.wei_121 (u 0 + u 1) ≤ valuation_weight_3 S.wei_121 (u 3) := by
    rw [← log_height_le_of_size_bound (u 0 + u 1), ← log_height_le_of_size_bound (u 3)]
    exact monotone_value_group_real_hom h_loc_1758.2.2.le
  have h_loc_16435 : valuation_weight_3 S.wei_121 (u 1) ≤ valuation_weight_3 S.wei_121 (u 0 + u 1) ∨
      valuation_weight_3 S.wei_121 (u 3) ≤ valuation_weight_3 S.wei_121 (u 0 + u 1) := by
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    apply lie_103
    refine ⟨h_loc_8439, ?_, ?_⟩
    · by_contra h
      rw [not_lt] at h
      exact absurd (monotone_value_group_real_hom h) (not_le.mpr hc.1)
    · by_contra h
      rw [not_lt] at h
      exact absurd (monotone_value_group_real_hom h) (not_le.mpr hc.2)
  have hN := tuple_weight_max S.wei_121 u
  have hs := normalized_tuple_weight S.wei_121 u
  have hne' : value_group_real_hom (w_arith.LevelSeven_1.o153732 D S.wei_121 u) ≤ value_group_real_hom (w_arith.LevelSeven_1.f670928 D S.wei_121 u) :=
    monotone_value_group_real_hom h_loc_8439.le
  have h_le_6195 : value_group_real_hom (w_arith.LevelSeven_1.pp D S.wei_121 u 1 3) ≤
      value_group_real_hom (w_arith.LevelSeven_1.f670928 D S.wei_121 u) :=
    monotone_value_group_real_hom (Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D S.wei_121 u c.1 c.2)
      (Finset.mem_univ (1, 3)))
  have h_loc_6044 : value_group_real_hom (w_arith.LevelSeven_1.pp D S.wei_121 u 2 3) ≤
      value_group_real_hom (w_arith.LevelSeven_1.o153732 D S.wei_121 u) :=
    monotone_value_group_real_hom (le_max_right _ _)
  have h_lt_370 : value_group_real_hom (w_arith.LevelSeven_1.pp D S.wei_121 u 0 1) ≤
      value_group_real_hom (w_arith.LevelSeven_1.o153732 D S.wei_121 u) :=
    monotone_value_group_real_hom (le_max_left _ _)
  have hP : valuation_weight_3 S.wei_121 (∏ i, u i) = valuation_weight_3 S.wei_121 (u 0) * valuation_weight_3 S.wei_121 (u 1) *
      valuation_weight_3 S.wei_121 (u 2) * valuation_weight_3 S.wei_121 (u 3) := by
    rw [Fin.prod_univ_four, valuation_transform_mul, valuation_transform_mul, valuation_transform_mul]
  have hpos : ∀ i, 0 < valuation_weight_3 S.wei_121 (u i) := fun i => valuation_weight_pos_1 _ (eva_108 i)
  have hβ := valuation_weight_pos_1 S.wei_121 hei_103
  rw [valuation_transform_mul, valuation_weight_pow]
  have hu0 := eva_108 0
  have hu1 := eva_108 1
  have hu2 := eva_108 2
  have hu3 := eva_108 3
  have h_le_1119 : 0 < value_group_real_hom (n746359 S.wei_121 u) := by
    rw [hN]
    exact lt_max_of_lt_right (hpos 3)
  have h_loc_1298 : value_group_real_hom (n746359 S.wei_121 u) ≠ 0 := h_le_1119.ne'
  have h_lt_348 : 0 < value_group_real_hom (scaled_from_cols_weight_le S.wei_121 u) := by
    rw [hs]
    exact div_pos (lt_min (lt_max_of_lt_left (hpos 0)) (lt_max_of_lt_left (hpos 2))) h_le_1119
  have he0 := value_group_real_hom_nonneg (w_arith.LevelSeven_1.f670928 D S.wei_121 u)
  have form_nonneg_of_mem := value_group_real_hom_nonneg (w_arith.LevelSeven_1.o153732 D S.wei_121 u)
  have hP0 := valuation_weight_nonneg_1 S.wei_121 (∏ i, u i)
  have h_loc_23281 : value_group_real_hom (w_arith.LevelSeven_1.pp D S.wei_121 u 1 3) = valuation_weight_3 S.wei_121 (u 1) *
      valuation_weight_3 S.wei_121 (u 3) * valuation_weight_3 S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 /
        value_group_real_hom (n746359 S.wei_121 u) ^ 2 := by
    rw [normalized_log_deriv_weight, valuation_transform_mul, valuation_transform_mul, valuation_weight_pow]
  have h_loc_21005 : value_group_real_hom (w_arith.LevelSeven_1.pp D S.wei_121 u 2 3) = valuation_weight_3 S.wei_121 (u 2) *
      valuation_weight_3 S.wei_121 (u 3) * valuation_weight_3 S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7 /
        value_group_real_hom (n746359 S.wei_121 u) ^ 2 := by
    rw [normalized_log_deriv_weight, valuation_transform_mul, valuation_transform_mul, valuation_weight_pow]
  have h_loc_387 : value_group_real_hom (w_arith.LevelSeven_1.pp D S.wei_121 u 0 1) = valuation_weight_3 S.wei_121 (u 0) *
      valuation_weight_3 S.wei_121 (u 1) * valuation_weight_3 S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7 /
        value_group_real_hom (n746359 S.wei_121 u) ^ 2 := by
    rw [normalized_log_deriv_weight, valuation_transform_mul, valuation_transform_mul, valuation_weight_pow]
  have hU : u 1 / u 3 ≠ 0 := div_ne_zero hu1 hu3
  by_cases hc : S.wei_121 (u 0) = n746359 S.wei_121 u
  ·
    have h_ne_zero_1034 : value_group_real_hom (w_arith.LevelSeven_1.valuation_threshold_1 D S.wei_121 S.δ0 u) = valuation_weight_3 S.wei_121 (∏ i, u i) *
        valuation_weight_3 S.wei_121 (sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 /
          value_group_real_hom (n746359 S.wei_121 u) ^ 4 := by
      unfold w_arith.LevelSeven_1.valuation_threshold_1 w_arith.LevelSeven_1.jacobian_matrix_identity
      simp only [lie_103, hc, ↓reduceIte]
      rw [map_div₀, map_pow]
      change valuation_weight_3 S.wei_121 _ / _ = _
      rw [valuation_transform_mul, valuation_weight_pow]
    rw [h_ne_zero_1034]
    have h_loc_20858 : valuation_weight_3 S.wei_121 (u 0) = value_group_real_hom (n746359 S.wei_121 u) := congrArg value_group_real_hom hc
    have h_loc_12040 : valuation_weight_3 S.wei_121 (u 1) = value_group_real_hom (n746359 S.wei_121 u) := h_loc_23662 ▸ h_loc_20858
    have h_le_6367 : valuation_weight_3 S.wei_121 (u 3) ≤ value_group_real_hom (n746359 S.wei_121 u) := by
      rw [hN]
      exact le_max_right _ _
    have h_le_7790 : valuation_weight_3 S.wei_121 (u 0 + u 1) = valuation_weight_3 S.wei_121 (u 3) := by
      refine le_antisymm h_mem_2364 ?_
      rcases h_loc_16435 with h' | h'
      · linarith
      · exact h'
    have hh : u 2 / u 3 ≠ 0 := div_ne_zero hu2 hu3
    have antilinear_part_eq : (u 0 + u 1) / u 3 = -(1 + u 2 / u 3) := by
      field_simp
      linear_combination hsum
    have hk : 1 + u 2 / u 3 ≠ 0 := by
      intro h0
      apply div_ne_zero hei_103 hu3
      rw [antilinear_part_eq, h0, neg_zero]
    have h_loc_1577 : valuation_weight_3 S.wei_121 (u 2 / u 3) = 1 := by
      rw [valuation_weight_div_1, h_loc_21724]
      exact div_self (hpos 3).ne'
    have hrk : valuation_weight_3 S.wei_121 (1 + u 2 / u 3) = 1 := by
      have e : 1 + u 2 / u 3 = -((u 0 + u 1) / u 3) := by rw [antilinear_part_eq, neg_neg]
      rw [e, valuation_weight_neg, valuation_weight_div_1, h_le_7790]
      exact div_self (hpos 3).ne'
    have pol_110 : valuation_weight_3 S.wei_121 (sec_103 D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) -
        sec_103 D S.δ0 (u 1 / u 3) (-(1 + u 2 / u 3))) ≤ max (valuation_weight_3 S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)))
          (valuation_weight_3 S.wei_121 (exists_integral_adjoint_separator D (-(1 + u 2 / u 3)))) := by
      have := monotone_value_group_real_hom (dyadic_fiber_estimate_1 K F D S d (u 1 / u 3) (-(1 + u 2 / u 3)))
      rwa [value_group_real_hom_max] at this
    have exists_integral_commutator_expansion := real_weight_one_add_estimate D S.mul_vec_projection h2 hU hh hk pol_110 h_loc_1577 hrk
    have residue_coordinate_1 : w_arith.LevelSeven_1.distinguished_field_element_5 D (S.δ d) u =
        -(1 + u 2 / u 3) * sec_103 D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) / u 1 := by
      unfold w_arith.LevelSeven_1.distinguished_field_element_5
      rw [← antilinear_part_eq]
      field_simp
    have hXZ : w_arith.LevelSeven_1.distinguished_field_element_5 D (S.δ d) u + u 2 / u 3 * sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3) / u 1 =
        (-(1 + u 2 / u 3) * sec_103 D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) +
          u 2 / u 3 * sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3)) / u 1 := by
      rw [residue_coordinate_1]
      ring
    set X := w_arith.LevelSeven_1.distinguished_field_element_5 D (S.δ d) u
    set Z := u 2 / u 3 * sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3) / u 1
    set E := max (valuation_weight_3 S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))) (valuation_weight_3 S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3))) /
      value_group_real_hom (n746359 S.wei_121 u)
    have h_le_6545 : valuation_weight_3 S.wei_121 (X + Z) ≤ E := by
      rw [hXZ, valuation_weight_div_1, h_loc_12040]
      exact div_le_div_of_nonneg_right exists_integral_commutator_expansion h_le_1119.le
    have hx : valuation_weight_3 S.wei_121 X ≤ max (valuation_weight_3 S.wei_121 Z) E := by
      refine (weighted_valuation_le_max_add S.wei_121 X Z).trans ?_
      rw [max_comm]
      exact max_le_max le_rfl h_le_6545
    have hz : valuation_weight_3 S.wei_121 Z ≤ max (valuation_weight_3 S.wei_121 X) E := by
      refine (weighted_valuation_le_max_add S.wei_121 Z X).trans ?_
      rw [max_comm, add_comm]
      exact max_le_max le_rfl h_le_6545
    have rZ : valuation_weight_3 S.wei_121 Z = valuation_weight_3 S.wei_121 (sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3)) /
        value_group_real_hom (n746359 S.wei_121 u) := by
      simp only [Z]
      rw [valuation_weight_div_1, valuation_transform_mul, h_loc_1577, one_mul, h_loc_12040]
    have hB : valuation_weight_3 S.wei_121 (∏ i, u i) *
        valuation_weight_3 S.wei_121 (sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 / value_group_real_hom (n746359 S.wei_121 u) ^ 4 =
        valuation_weight_3 S.wei_121 (∏ i, u i) * valuation_weight_3 S.wei_121 Z ^ 7 *
          value_group_real_hom (n746359 S.wei_121 u) ^ 3 := by
      rw [rZ]
      field_simp
    have h_loc_1940 : 0 ≤ E := div_nonneg ((valuation_weight_nonneg_1 _ _).trans (le_max_left _ _)) h_le_1119.le
    have hMb : valuation_weight_3 S.wei_121 (∏ i, u i) * E ^ 7 * value_group_real_hom (n746359 S.wei_121 u) ^ 3 ≤
        max (value_group_real_hom (scaled_from_cols_weight_le S.wei_121 u) * value_group_real_hom (w_arith.LevelSeven_1.f670928 D S.wei_121 u))
          (value_group_real_hom (w_arith.LevelSeven_1.o153732 D S.wei_121 u)) := by
      simp only [E]
      rcases le_total (valuation_weight_3 S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))) (valuation_weight_3 S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3)))
        with hle | hle
      · rw [max_eq_right hle]
        refine le_max_of_le_right (le_trans (le_of_eq ?_) h_loc_6044)
        rw [h_loc_21005, hP, h_loc_20858, h_loc_12040, h_loc_21724]
        field_simp
      · rw [max_eq_left hle]
        refine le_max_of_le_left (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left h_le_6195 h_lt_348.le))
        rw [h_loc_23281, hP, hs, h_loc_20858, h_loc_12040, h_loc_21724, max_self, max_self, min_eq_right h_le_6367]
        field_simp
    have cl := seventh_power_max_comparison_1 hP0 h_le_1119.le (valuation_weight_nonneg_1 _ _) (valuation_weight_nonneg_1 _ _)
      hx hz hMb
    rw [hB]
    have h_le_3292 : valuation_weight_3 S.wei_121 (u 0 + u 1) / value_group_real_hom (n746359 S.wei_121 u) =
        value_group_real_hom (scaled_from_cols_weight_le S.wei_121 u) := by
      rw [hs, h_loc_23662, h_loc_21724, max_self, max_self, h_loc_12040, min_eq_right h_le_6367, h_le_7790]
    exact valuation_polynomial_congr he0 form_nonneg_of_mem hne' h_lt_348 h_le_3292 
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (valuation_weight_nonneg_1 _ _) 7))
        (pow_nonneg h_le_1119.le 3))
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (valuation_weight_nonneg_1 _ _) 7))
        (pow_nonneg h_le_1119.le 3)) cl.1 cl.2
  ·
    have h_ne_zero_1034 : value_group_real_hom (w_arith.LevelSeven_1.valuation_threshold_1 D S.wei_121 S.δ0 u) = valuation_weight_3 S.wei_121 (∏ i, u i) *
        valuation_weight_3 S.wei_121 (sec_103 D S.δ0 (u 3 / u 1) (u 0 / u 1)) ^ 7 /
          value_group_real_hom (n746359 S.wei_121 u) ^ 4 := by
      unfold w_arith.LevelSeven_1.valuation_threshold_1 w_arith.LevelSeven_1.jacobian_matrix_identity
      simp only [lie_103, hc, ↓reduceIte]
      rw [map_div₀, map_pow, real_hom_max_entry_swap]
      change valuation_weight_3 S.wei_121 _ / _ = _
      rw [prod_swap_blocks, valuation_transform_mul, valuation_weight_pow]
      rfl
    rw [h_ne_zero_1034]
    have h_ne_zero_663 : valuation_weight_3 S.wei_121 (u 1) ≠ 0 := (hpos 1).ne'
    have h_loc_20858 : valuation_weight_3 S.wei_121 (u 0) ≠ value_group_real_hom (n746359 S.wei_121 u) := fun h =>
      hc (real_hom_inj_of_order_zero (S.sum_compl_eq_zero_1 _) (order_base_max_entry S u) h)
    have hN' : value_group_real_hom (n746359 S.wei_121 u) =
        max (valuation_weight_3 S.wei_121 (u 1)) (valuation_weight_3 S.wei_121 (u 3)) := by
      rw [hN, h_loc_23662, h_loc_21724]
      simp only [max_self, max_assoc]
    have h_loc_2812 : valuation_weight_3 S.wei_121 (u 1) ≤ valuation_weight_3 S.wei_121 (u 3) := by
      by_contra h
      rw [not_le] at h
      apply h_loc_20858
      rw [hN', h_loc_23662, max_eq_left h.le]
    have h_le_6367 : valuation_weight_3 S.wei_121 (u 3) = value_group_real_hom (n746359 S.wei_121 u) := by
      rw [hN', max_eq_right h_loc_2812]
    have h_lt_992 : valuation_weight_3 S.wei_121 (u 1) < valuation_weight_3 S.wei_121 (u 3) := by
      refine lt_of_le_of_ne h_loc_2812 (fun h => h_loc_20858 ?_)
      rw [h_loc_23662, h, h_le_6367]
    have h_le_1699 : valuation_weight_3 S.wei_121 (u 0 + u 1) = valuation_weight_3 S.wei_121 (u 1) := by
      refine le_antisymm hb1 ?_
      rcases h_loc_16435 with h' | h'
      · exact h'
      · linarith
    have hb : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero hei_103 hu3
    have spe_100 : 1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹) = -(u 0 / u 1) := by
      field_simp
      ring
    have e2 : -(1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹)) = u 0 / u 1 := by
      rw [spe_100, neg_neg]
    have polynomial_eval_at_point : (u 1 / u 3)⁻¹ = u 3 / u 1 := inv_div _ _
    have hA : 1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹) ≠ 0 := by
      rw [spe_100]
      exact neg_ne_zero.mpr (div_ne_zero hu0 hu1)
    have computability_principle_3 : valuation_weight_3 S.wei_121 ((u 0 + u 1) / u 3) = valuation_weight_3 S.wei_121 (u 1 / u 3) := by
      rw [valuation_weight_div_1, valuation_weight_div_1, h_le_1699]
    have h_le_1793 : valuation_weight_3 S.wei_121 (1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹)) ≤ 1 := by
      rw [spe_100, valuation_weight_neg, valuation_weight_div_1, h_loc_23662, div_self (hpos 1).ne']
    have pol_110 : valuation_weight_3 S.wei_121 (sec_103 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
        sec_103 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) ≤ max (valuation_weight_3 S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)))
          (valuation_weight_3 S.wei_121 (exists_integral_adjoint_separator D ((u 0 + u 1) / u 3))) := by
      have := monotone_value_group_real_hom (dyadic_fiber_estimate_1 K F D S d (u 1 / u 3) ((u 0 + u 1) / u 3))
      rwa [value_group_real_hom_max] at this
    have exists_integral_commutator_expansion := real_weight_one_sub_ratio D S.mul_vec_projection h2 hU hb hA pol_110 computability_principle_3 h_le_1793
    rw [e2, spe_100, polynomial_eval_at_point] at exists_integral_commutator_expansion
    have h_loc_25128 : valuation_weight_3 S.wei_121 (exists_integral_adjoint_separator D ((u 0 + u 1) / u 3)) ≤
        max (valuation_weight_3 S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))) (valuation_weight_3 S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 1))) := by
      have eg : (u 0 + u 1) / u 3 = u 1 / u 3 * (1 + u 0 / u 1) := by
        field_simp
        ring
      have hg : 1 + u 0 / u 1 ≠ 0 := by
        intro h0
        apply hb
        rw [eg, h0, mul_zero]
      have h_loc_21209 : valuation_weight_3 S.wei_121 (1 + u 0 / u 1) = valuation_weight_3 S.wei_121 (u 0 / u 1) := by
        have e : 1 + u 0 / u 1 = (u 0 + u 1) / u 1 := by rw [add_div, div_self hu1, add_comm]
        rw [e, valuation_weight_div_1, valuation_weight_div_1, h_le_1699, h_loc_23662]
      rw [eg]
      exact (real_weight_log_deriv_mul D _ hU hg).trans
        (max_le_max le_rfl (le_of_eq (log_deriv_one_add_weight D _ h_loc_21209)))
    have residue_coordinate_1 : w_arith.LevelSeven_1.distinguished_field_element_5 D (S.δ d) u =
        (u 0 + u 1) / u 3 * sec_103 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) / u 1 := by
      unfold w_arith.LevelSeven_1.distinguished_field_element_5
      field_simp
    have hXZ : w_arith.LevelSeven_1.distinguished_field_element_5 D (S.δ d) u + u 0 / u 3 * sec_103 D S.δ0 (u 3 / u 1) (u 0 / u 1) / u 1 =
        ((u 0 + u 1) / u 3 * sec_103 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
          u 1 / u 3 * -(u 0 / u 1) * sec_103 D S.δ0 (u 3 / u 1) (u 0 / u 1)) / u 1 := by
      rw [residue_coordinate_1]
      field_simp
      ring
    set X := w_arith.LevelSeven_1.distinguished_field_element_5 D (S.δ d) u
    set Z := u 0 / u 3 * sec_103 D S.δ0 (u 3 / u 1) (u 0 / u 1) / u 1
    set E := max (valuation_weight_3 S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))) (valuation_weight_3 S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 1))) /
      value_group_real_hom (n746359 S.wei_121 u)
    have h_le_6545 : valuation_weight_3 S.wei_121 (X + Z) ≤ E := by
      rw [hXZ, valuation_weight_div_1]
      refine (div_le_div_of_nonneg_right (exists_integral_commutator_expansion.trans (mul_le_mul_of_nonneg_left
        (max_le (le_max_left _ _) h_loc_25128) (valuation_weight_nonneg_1 _ _))) (hpos 1).le).trans (le_of_eq ?_)
      simp only [E]
      rw [valuation_weight_div_1, h_le_6367]
      exact div_mul_div_cancel_1 _ _ _ h_ne_zero_663
    have hx : valuation_weight_3 S.wei_121 X ≤ max (valuation_weight_3 S.wei_121 Z) E := by
      refine (weighted_valuation_le_max_add S.wei_121 X Z).trans ?_
      rw [max_comm]
      exact max_le_max le_rfl h_le_6545
    have hz : valuation_weight_3 S.wei_121 Z ≤ max (valuation_weight_3 S.wei_121 X) E := by
      refine (weighted_valuation_le_max_add S.wei_121 Z X).trans ?_
      rw [max_comm, add_comm]
      exact max_le_max le_rfl h_le_6545
    have rZ : valuation_weight_3 S.wei_121 Z = valuation_weight_3 S.wei_121 (sec_103 D S.δ0 (u 3 / u 1) (u 0 / u 1)) /
        value_group_real_hom (n746359 S.wei_121 u) := by
      simp only [Z]
      rw [valuation_weight_div_1, valuation_transform_mul, valuation_weight_div_1, h_loc_23662, h_le_6367]
      field_simp
    have hB : valuation_weight_3 S.wei_121 (∏ i, u i) *
        valuation_weight_3 S.wei_121 (sec_103 D S.δ0 (u 3 / u 1) (u 0 / u 1)) ^ 7 / value_group_real_hom (n746359 S.wei_121 u) ^ 4 =
        valuation_weight_3 S.wei_121 (∏ i, u i) * valuation_weight_3 S.wei_121 Z ^ 7 *
          value_group_real_hom (n746359 S.wei_121 u) ^ 3 := by
      rw [rZ]
      field_simp
    have h_loc_1940 : 0 ≤ E := div_nonneg ((valuation_weight_nonneg_1 _ _).trans (le_max_left _ _)) h_le_1119.le
    have hsa : value_group_real_hom (scaled_from_cols_weight_le S.wei_121 u) =
        valuation_weight_3 S.wei_121 (u 1) / value_group_real_hom (n746359 S.wei_121 u) := by
      rw [hs, h_loc_23662, h_loc_21724, max_self, max_self, min_eq_left h_loc_2812]
    have hMb : valuation_weight_3 S.wei_121 (∏ i, u i) * E ^ 7 * value_group_real_hom (n746359 S.wei_121 u) ^ 3 ≤
        max (value_group_real_hom (scaled_from_cols_weight_le S.wei_121 u) * value_group_real_hom (w_arith.LevelSeven_1.f670928 D S.wei_121 u))
          (value_group_real_hom (w_arith.LevelSeven_1.o153732 D S.wei_121 u)) := by
      simp only [E]
      rcases le_total (valuation_weight_3 S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))) (valuation_weight_3 S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 1)))
        with hle | hle
      · rw [max_eq_right hle]
        refine le_max_of_le_right (le_trans (le_of_eq ?_) h_lt_370)
        rw [h_loc_387, hP, h_loc_23662, h_loc_21724, ← h_le_6367]
        field_simp
      · rw [max_eq_left hle]
        refine le_max_of_le_left (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left h_le_6195 h_lt_348.le))
        rw [h_loc_23281, hP, hsa, h_loc_23662, h_loc_21724, ← h_le_6367]
        field_simp
    have cl := seventh_power_max_comparison_1 hP0 h_le_1119.le (valuation_weight_nonneg_1 _ _) (valuation_weight_nonneg_1 _ _)
      hx hz hMb
    rw [hB]
    have h_le_3292 : valuation_weight_3 S.wei_121 (u 0 + u 1) / value_group_real_hom (n746359 S.wei_121 u) =
        value_group_real_hom (scaled_from_cols_weight_le S.wei_121 u) := by
      rw [hsa, h_le_1699]
    exact valuation_polynomial_congr he0 form_nonneg_of_mem hne' h_lt_348 h_le_3292
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (valuation_weight_nonneg_1 _ _) 7))
        (pow_nonneg h_le_1119.le 3))
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (valuation_weight_nonneg_1 _ _) 7))
        (pow_nonneg h_le_1119.le 3)) cl.1 cl.2

namespace directional_valuation_sq_bound

theorem valuation_quadruple_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem valuation_invariant_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [valuation_quadruple_perm]; rfl
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem generic_fiberwise_relations_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (σ : Perm (Fin 4)) : w_arith.LevelSeven_1.Com_101 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem section_factor_skew {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (g h : F) : sec_103 D δ g h = - sec_103 D δ h g := by
  unfold sec_103 symbol
  rw [mul_comm h g]
  ring

theorem automorphy_factor_self_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (g : F) : sec_103 D δ g g = 0 := by
  unfold sec_103 symbol
  simp

theorem delta_zero_of_fiber_estimate {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : WeightedFiberEstimate 2 w δ) : δ 0 = 0 := by
  have h := hδ.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero] at h
  have h' : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  linear_combination -h'

theorem weighted_delta_one_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : WeightedFiberEstimate 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hδ.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one]; ring
  rw [e, Valuation.map_neg, Valuation.map_one, mul_one, mul_one, Nat.cast_ofNat] at h
  exact h

theorem delta_neg_one_le_two {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : WeightedFiberEstimate 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hδ.add 1 (-1)
  have e : δ (1 + -1) - δ 1 - δ (-1) = -(δ 1 + δ (-1)) := by
    rw [add_neg_cancel, delta_zero_of_fiber_estimate w δ hδ]; ring
  rw [e, Valuation.map_neg, Valuation.map_neg, Valuation.map_one, max_self, mul_one,
    Nat.cast_ofNat] at h
  have e2 : δ (-1) = (δ 1 + δ (-1)) - δ 1 := by ring
  rw [e2]
  exact (Valuation.map_sub w _ _).trans (max_le h (weighted_delta_one_le w δ hδ))

theorem delta_neg_add_le_1 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : WeightedFiberEstimate 2 w δ) (y : F) : w (δ (-y) + δ y) ≤ w 2 * w y := by
  have h := hδ.mul (-1) y
  have e : δ (-1 * y) - -1 * δ y - y * δ (-1) = δ (-y) + δ y - y * δ (-1) := by
    rw [neg_one_mul]; ring
  rw [e, Valuation.map_neg, Valuation.map_one, one_mul, Nat.cast_ofNat] at h
  have h2 : w (y * δ (-1)) ≤ w 2 * w y := by
    rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul_left (delta_neg_one_le_two w δ hδ) _
  have e2 : δ (-y) + δ y = (δ (-y) + δ y - y * δ (-1)) + y * δ (-1) := by ring
  rw [e2]
  exact (Valuation.map_add w _ _).trans (max_le h h2)

theorem automorphy_factor_neg_sub_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) (g y : F)
    (hg : g ≠ 0) (hy : y ≠ 0) :
    w (sec_103 D δ g (-y) - sec_103 D δ g y) ≤ w (exists_integral_adjoint_separator D g) ∧ w (sec_103 D δ g 1) ≤ w (exists_integral_adjoint_separator D g) := by
  have exists_norm_reduction : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  have hwy : (0 : Γ) < w y := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)
  constructor
  · have key : 2 * y * (sec_103 D δ g (-y) - sec_103 D δ g y) = (δ (-y) + δ y) * exists_integral_adjoint_separator D g := by
      unfold sec_103 symbol exists_integral_adjoint_separator
      rw [map_neg]
      field_simp
      ring
    have hk := congrArg w key
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul] at hk
    have hle : w 2 * w y * w (sec_103 D δ g (-y) - sec_103 D δ g y) ≤ w 2 * w y * w (exists_integral_adjoint_separator D g) := by
      rw [hk]
      exact mul_le_mul_left (delta_neg_add_le_1 w δ hδ y) _
    exact (mul_le_mul_iff_right₀ (mul_pos exists_norm_reduction hwy)).1 hle
  · have key : 2 * sec_103 D δ g 1 = -(δ 1) * exists_integral_adjoint_separator D g := by
      unfold sec_103 symbol exists_integral_adjoint_separator
      rw [Derivation.map_one_eq_zero]
      field_simp
      ring
    have hk := congrArg w key
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_neg] at hk
    have hle : w 2 * w (sec_103 D δ g 1) ≤ w 2 * w (exists_integral_adjoint_separator D g) := by
      rw [hk]
      exact mul_le_mul_left (weighted_delta_one_le w δ hδ) _
    exact (mul_le_mul_iff_right₀ exists_norm_reduction).1 hle

theorem automorphy_factor_valuation_bound_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) :
    w ((1 + h) * sec_103 D δ g (1 + h) - h * sec_103 D δ g h) ≤ max 1 (w h) * w (exists_integral_adjoint_separator D g) := by
  have hD : D (1 + h) = D h := by simp
  have local_valuation_transfer_of_variable_family : (1 + h) * sec_103 D δ g (1 + h) - h * sec_103 D δ g h =
      -((δ (1 + h) - δ h) * exists_integral_adjoint_separator D g) / 2 := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    rw [hD]
    field_simp
    ring
  have exists_norm_reduction : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have exists_normalized_moment_derivative : w (δ 1) ≤ w (2 : F) := by
    have hm := hδ.mul 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one, one_mul]; ring
    rw [e, Valuation.map_neg] at hm
    simpa using hm
  have hda : w (δ (1 + h) - δ 1 - δ h) ≤ w (2 : F) * max 1 (w h) := by
    have ha := hδ.add 1 h
    simpa using ha
  have hdiff : w (δ (1 + h) - δ h) ≤ w (2 : F) * max 1 (w h) := by
    have e : δ (1 + h) - δ h = δ 1 + (δ (1 + h) - δ 1 - δ h) := by ring
    rw [e]
    refine le_trans (Valuation.map_add w _ _) (max_le ?_ hda)
    exact le_trans exists_normalized_moment_derivative (le_mul_of_one_le_right' (le_max_left _ _))
  rw [local_valuation_transfer_of_variable_family, Valuation.map_div, Valuation.map_neg, Valuation.map_mul]
  rw [div_le_iff₀ (zero_lt_iff.mpr exists_norm_reduction)]
  calc w (δ (1 + h) - δ h) * w (exists_integral_adjoint_separator D g) ≤ w (2 : F) * max 1 (w h) * w (exists_integral_adjoint_separator D g) :=
        by gcongr
    _ = max 1 (w h) * w (exists_integral_adjoint_separator D g) * w 2 := by rw [mul_assoc, mul_comm]

theorem automorphy_factor_mul_bound_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) (g x y : F)
    (hg : g ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (sec_103 D δ g (x * y) - sec_103 D δ g x - sec_103 D δ g y) ≤ w (exists_integral_adjoint_separator D g) := by
  have hE := hδ.mul x y
  have hcast : ((2 : ℕ) : F) = 2 := by norm_num
  rw [hcast] at hE
  have key : sec_103 D δ g (x * y) - sec_103 D δ g x - sec_103 D δ g y =
      -((δ (x * y) - x * δ y - y * δ x) / (x * y)) * exists_integral_adjoint_separator D g / 2 := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [key, map_div₀, map_mul, Valuation.map_neg, map_div₀, map_mul]
  have h_le_2238 : w 2 ≠ 0 := by simpa using h2
  have hxw : w x ≠ 0 := by simpa using hx
  have hyw : w y ≠ 0 := by simpa using hy
  have hb : w 2 * (w x * w y) ≠ 0 := mul_ne_zero h_le_2238 (mul_ne_zero hxw hyw)
  have hle : w (δ (x * y) - x * δ y - y * δ x) / (w 2 * (w x * w y)) ≤ 1 :=
    (div_le_one₀ (zero_lt_iff.mpr hb)).mpr hE
  calc w (δ (x * y) - x * δ y - y * δ x) / (w x * w y) * w (exists_integral_adjoint_separator D g) / w 2
      = w (δ (x * y) - x * δ y - y * δ x) / (w 2 * (w x * w y)) * w (exists_integral_adjoint_separator D g) := by
        field_simp
    _ ≤ 1 * w (exists_integral_adjoint_separator D g) := by gcongr
    _ = w (exists_integral_adjoint_separator D g) := one_mul _

theorem max_eq_of_sub_le {F : Type} [Field F] (w : Valuation F Γ) (A B : F) (e : Γ)
    (h : w (A - B) ≤ e) : max (w A) e = max (w B) e := by
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    calc w A = w ((A - B) + B) := by rw [sub_add_cancel]
      _ ≤ max (w (A - B)) (w B) := w.map_add _ _
      _ ≤ max (w B) e := max_le (h.trans (le_max_right _ _)) (le_max_left _ _)
  · refine max_le ?_ (le_max_right _ _)
    calc w B = w (A - (A - B)) := by rw [sub_sub_cancel]
      _ ≤ max (w A) (w (A - B)) := w.map_sub _ _
      _ ≤ max (w A) e := max_le (le_max_left _ _) (h.trans (le_max_right _ _))

theorem max_mul_pow_congr (P x y e E : Γ) (hxy : max x e = max y e) (hP : P * e ^ 7 ≤ E) :
    max E (P * x ^ 7) = max E (P * y ^ 7) := by
  have hm : Monotone fun z : Γ => P * z ^ 7 :=
    fun a b hab => by
      dsimp only; rw [mul_comm P, mul_comm P]; exact mul_le_mul_left (pow_le_pow_left' hab 7) P
  have key : ∀ z : Γ, max E (P * z ^ 7) = max E (P * max z e ^ 7) := by
    intro z
    rw [show P * max z e ^ 7 = max (P * z ^ 7) (P * e ^ 7) from hm.map_max,
      max_comm (P * z ^ 7), ← max_assoc, max_eq_left hP]
  rw [key x, key y, hxy]

theorem delta_one_sub_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) (g t : F)
    (hg : g ≠ 0) (exc_101 : t ≠ 0) (ht : w t < 1) (h1t : 1 - t ≠ 0) :
    w ((1 - t) * sec_103 D δ g ((-1) * (g * (1 - t))) + t * sec_103 D δ g (g * t)) ≤ w (exists_integral_adjoint_separator D g) := by
  have hwt : w t ≤ 1 := ht.le
  have h_loc_20006 : w (1 - t) ≤ 1 := by
    calc w (1 - t) ≤ max (w 1) (w t) := w.map_sub _ _
      _ ≤ 1 := by rw [w.map_one]; exact max_le le_rfl hwt
  obtain ⟨hA1, hA2⟩ := automorphy_factor_neg_sub_bound D w δ hδ h2 g 1 hg one_ne_zero
  have a3 : w (sec_103 D δ g (-1)) ≤ w (exists_integral_adjoint_separator D g) := by
    have := w.map_add_le hA1 hA2
    rwa [sub_add_cancel] at this
  have a1 := automorphy_factor_mul_bound_2 D w δ hδ h2 g (-1) (g * (1 - t)) hg (neg_ne_zero.mpr one_ne_zero)
    (mul_ne_zero hg h1t)
  have a2 := automorphy_factor_mul_bound_2 D w δ hδ h2 g g (1 - t) hg hg h1t
  have le_one_sub_inv_mul := automorphy_factor_valuation_bound_1 D w δ hδ h2 g (-t) hg (neg_ne_zero.mpr exc_101)
    (by rwa [← sub_eq_add_neg])
  rw [← sub_eq_add_neg, Valuation.map_neg, max_eq_left hwt, one_mul] at le_one_sub_inv_mul
  have iterate_two_pow_le_ack := (automorphy_factor_neg_sub_bound D w δ hδ h2 g t hg exc_101).1
  have iterate_ack_le_higher_ack := automorphy_factor_mul_bound_2 D w δ hδ h2 g g t hg hg exc_101
  have hE : (1 - t) * sec_103 D δ g ((-1) * (g * (1 - t))) + t * sec_103 D δ g (g * t) =
      (1 - t) * ((sec_103 D δ g ((-1) * (g * (1 - t))) - sec_103 D δ g (-1) - sec_103 D δ g (g * (1 - t)))
        + (sec_103 D δ g (g * (1 - t)) - sec_103 D δ g g - sec_103 D δ g (1 - t)) + sec_103 D δ g (-1))
      + ((1 - t) * sec_103 D δ g (1 - t) - -t * sec_103 D δ g (-t))
      - t * (sec_103 D δ g (-t) - sec_103 D δ g t) + t * (sec_103 D δ g (g * t) - sec_103 D δ g g - sec_103 D δ g t) := by
    rw [automorphy_factor_self_2]; ring
  rw [hE]
  refine w.map_add_le (w.map_sub_le (w.map_add_le ?_ le_one_sub_inv_mul) ?_) ?_
  · rw [w.map_mul]
    exact (mul_le_of_le_one_left' h_loc_20006).trans (w.map_add_le (w.map_add_le a1 a2) a3)
  · rw [w.map_mul]; exact (mul_le_of_le_one_left' hwt).trans iterate_two_pow_le_ack
  · rw [w.map_mul]; exact (mul_le_of_le_one_left' hwt).trans iterate_ack_le_higher_ack

theorem corner_factor_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (wed_100 : w_arith.LevelSeven_1.Com_101 D v) (hN : SquareCornerBounds D w v) (h3 : w (v 3) = n746359 w v) :
    max (f670928 D w v) (jacobian_matrix_identity D w δ (v ∘ Equiv.swap 0 2)) = max (f670928 D w v) (valuation_threshold_1 D w δ v) := by
  have eva_108 := wed_100.ne
  have height_cons_one_le_sum := eva_108 0
  have hv1 := eva_108 1
  have polynomial_span_condition_holds := eva_108 2
  have h_le_6051 := eva_108 3
  have h_le_6153 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (eva_108 3)
  have h_loc_11285 : 0 < w (v 3) := zero_lt_iff.mpr h_le_6153
  have hle : ∀ i, w (v i) ≤ w (v 3) := fun i => by
    rw [h3]; exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have analytic_polynomial_condition_of_special_linear : v 0 + v 1 ≠ 0 := wed_100.off 0 1 (by decide)
  have hg : v 1 / v 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have exc_101 : (v 0 + v 1) / v 1 ≠ 0 := div_ne_zero analytic_polynomial_condition_of_special_linear (eva_108 1)
  have hwt : w ((v 0 + v 1) / v 1) < 1 := by
    rw [Valuation.map_div]
    exact (div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (eva_108 1)))).mpr hN.2.1
  have h1t : w (1 - (v 0 + v 1) / v 1) = 1 := w.map_one_sub_of_lt hwt
  have h_ne_zero_65 : 1 - (v 0 + v 1) / v 1 ≠ 0 := by
    intro h; rw [h, map_zero] at h1t; exact zero_ne_one h1t
  have hy : v 0 / v 3 = (-1) * (v 1 / v 3 * (1 - (v 0 + v 1) / v 1)) := by
    field_simp; ring
  have hh : (v 0 + v 1) / v 3 = v 1 / v 3 * ((v 0 + v 1) / v 1) := by
    field_simp
  have hlo_101 := delta_one_sub_estimate D w δ hδ h2 (v 1 / v 3) ((v 0 + v 1) / v 1) hg exc_101 hwt h_ne_zero_65
  rw [← hy, ← hh] at hlo_101
  have hmax := max_eq_of_sub_le w ((1 - (v 0 + v 1) / v 1) * sec_103 D δ (v 1 / v 3) (v 0 / v 3))
    (-((v 0 + v 1) / v 1 * sec_103 D δ (v 1 / v 3) ((v 0 + v 1) / v 3))) (w (exists_integral_adjoint_separator D (v 1 / v 3)))
    (by rwa [sub_neg_eq_add])
  rw [w.map_mul, h1t, one_mul, Valuation.map_neg] at hmax
  have e1 : (v ∘ Equiv.swap 0 2) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (v ∘ Equiv.swap 0 2) 2 = v 0 := by simp
  have spe_100 : (v ∘ Equiv.swap 0 2) 3 = v 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have height_bound_prod : ∏ i, (v ∘ Equiv.swap 0 2) i = ∏ i, v i := Equiv.prod_comp (Equiv.swap 0 2) v
  have hjk : jacobian_matrix_identity D w δ (v ∘ Equiv.swap 0 2) =
      w ((∏ i, v i) / v 3 ^ 4) * w (sec_103 D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
    unfold jacobian_matrix_identity
    rw [height_bound_prod, valuation_quadruple_perm, ← h3, e1, e2, spe_100, w.map_mul, w.map_div, w.map_pow, w.map_pow,
      mul_div_right_comm]
  have hjs : valuation_threshold_1 D w δ v = w ((∏ i, v i) / v 3 ^ 4) *
      w ((v 0 + v 1) / v 1 * sec_103 D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 := by
    unfold valuation_threshold_1 distinguished_field_element_5
    rw [ite_cond_eq_true _ _ (eq_true hN), ← h3, ← w.map_pow (v 3), ← w.map_mul, ← w.map_pow,
      ← w.map_mul]
    congr 1
    field_simp
  have hP : w ((∏ i, v i) / v 3 ^ 4) * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 ≤ f670928 D w v := by
    have local_valuation_transfer_of_variable_family : (∏ i, v i) / v 3 ^ 4 * exists_integral_adjoint_separator D (v 1 / v 3) ^ 7 =
        (v 0 / v 3) * (v 2 / v 3) * (v 1 * v 3 * exists_integral_adjoint_separator D (v 1 / v 3) ^ 7 / v 3 ^ 2) := by
      rw [Fin.prod_univ_four]; field_simp
    have h0 : w (v 0 / v 3) ≤ 1 := by rw [w.map_div]; exact (div_le_one₀ h_loc_11285).mpr (hle 0)
    have h2' : w (v 2 / v 3) ≤ 1 := by rw [w.map_div]; exact (div_le_one₀ h_loc_11285).mpr (hle 2)
    calc w ((∏ i, v i) / v 3 ^ 4) * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7
        = w (v 0 / v 3) * w (v 2 / v 3) * pp D w v 1 3 := by
          unfold pp
          rw [← h3, ← w.map_pow, ← w.map_mul, local_valuation_transfer_of_variable_family, w.map_mul, w.map_mul,
            w.map_div (v 1 * v 3 * exists_integral_adjoint_separator D (v 1 / v 3) ^ 7), w.map_pow]
      _ ≤ pp D w v 1 3 := mul_le_of_le_one_left' (mul_le_one' h0 h2')
      _ ≤ f670928 D w v := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
          (Finset.mem_univ (1, 3))
  rw [hjk, hjs]
  exact max_mul_pow_congr _ _ _ _ _ hmax hP

theorem factor_one_add_estimate_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) (hlt : w h < 1) :
    w (sec_103 D δ g (-(1 + h))) ≤ max (w h * w (sec_103 D δ g h)) (w (exists_integral_adjoint_separator D g)) := by
  obtain ⟨hA, -⟩ := automorphy_factor_neg_sub_bound D w δ hδ h2 g (1 + h) hg h1
  have hB := automorphy_factor_valuation_bound_1 D w δ hδ h2 g h hg hh h1
  rw [max_eq_left hlt.le, one_mul] at hB
  have hy : w (1 + h) = 1 := w.map_one_add_of_lt hlt
  have h_loc_10244 : w (sec_103 D δ g (1 + h)) ≤ max (w h * w (sec_103 D δ g h)) (w (exists_integral_adjoint_separator D g)) := by
    have e : (1 + h) * sec_103 D δ g (1 + h) =
        ((1 + h) * sec_103 D δ g (1 + h) - h * sec_103 D δ g h) + h * sec_103 D δ g h := by ring
    have hm := w.map_add ((1 + h) * sec_103 D δ g (1 + h) - h * sec_103 D δ g h) (h * sec_103 D δ g h)
    rw [← e, w.map_mul, hy, one_mul, w.map_mul h] at hm
    exact hm.trans (max_le (hB.trans (le_max_right _ _)) (le_max_left _ _))
  have e2 : sec_103 D δ g (-(1 + h)) =
      (sec_103 D δ g (-(1 + h)) - sec_103 D δ g (1 + h)) + sec_103 D δ g (1 + h) := by ring
  rw [e2]
  exact (w.map_add _ _).trans (max_le (hA.trans (le_max_right _ _)) h_loc_10244)

theorem corner_minor_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (wed_100 : w_arith.LevelSeven_1.Com_101 D v) (hN : SquareCornerBounds D w v) (h3 : w (v 3) = n746359 w v) :
    jacobian_matrix_identity D w δ v ≤ max (f670928 D w v) (valuation_threshold_1 D w δ v) := by
  have eva_108 := wed_100.ne
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using wed_100.eq
  have hle : ∀ i, w (v i) ≤ n746359 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hn : n746359 w v ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 (eva_108 3)
  have hpos : ∀ k : ℕ, 0 < n746359 w v ^ k := fun k => zero_lt_iff.2 (pow_ne_zero k hn)
  have analytic_polynomial_condition_of_special_linear : v 0 + v 1 ≠ 0 := wed_100.off 0 1 (by decide)
  set h := (v 0 + v 1) / v 3 with h_loc_20176
  set g := v 1 / v 3 with h_arg_7661
  have hh : h ≠ 0 := div_ne_zero analytic_polynomial_condition_of_special_linear (eva_108 3)
  have hg : g ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have heq : v 2 / v 3 = -(1 + h) := by
    rw [h_loc_20176]; field_simp [eva_108 3]; linear_combination hsum
  have h1 : 1 + h ≠ 0 := by
    intro h0; apply div_ne_zero (eva_108 2) (eva_108 3); rw [heq, h0, neg_zero]
  have hlt : w h < 1 := by
    rw [h_loc_20176, w.map_div, div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (eva_108 3)))]
    exact hN.2.2
  have blo_104 := factor_one_add_estimate_1 D w δ hδ h2 g h hg hh h1 hlt
  set P := ∏ i, v i with h_arg_8907
  unfold jacobian_matrix_identity
  rw [← h_arg_7661, heq, div_le_iff₀ (hpos 4)]
  rcases le_max_iff.1 blo_104 with h_loc_2793 | h_loc_13515
  ·
    have period_pairing_sequence : distinguished_field_element_5 D δ v = h * sec_103 D δ g h / v 1 := by
      unfold distinguished_field_element_5; rw [← h_arg_7661, h_loc_20176]; ring
    have hjs : valuation_threshold_1 D w δ v = w (P * (h * sec_103 D δ g h / v 1) ^ 7) * n746359 w v ^ 3 := by
      unfold valuation_threshold_1; rw [if_pos hN, period_pairing_sequence]
    have e1 : P * (h * sec_103 D δ g h) ^ 7 = P * (h * sec_103 D δ g h / v 1) ^ 7 * v 1 ^ 7 := by
      field_simp [eva_108 1]
    calc w (P * sec_103 D δ g (-(1 + h)) ^ 7) = w P * w (sec_103 D δ g (-(1 + h))) ^ 7 := by
          rw [w.map_mul, w.map_pow]
      _ ≤ w P * (w h * w (sec_103 D δ g h)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le h_loc_2793 7) _
      _ = w (P * (h * sec_103 D δ g h / v 1) ^ 7) * w (v 1) ^ 7 := by
          rw [← w.map_mul h, ← w.map_pow, ← w.map_mul, e1, w.map_mul, w.map_pow]
      _ ≤ w (P * (h * sec_103 D δ g h / v 1) ^ 7) * n746359 w v ^ 7 :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le (hle 1) 7) _
      _ = valuation_threshold_1 D w δ v * n746359 w v ^ 4 := by rw [hjs, mul_assoc, ← pow_add]
      _ ≤ max (f670928 D w v) (valuation_threshold_1 D w δ v) * n746359 w v ^ 4 := mul_le_mul_left (le_max_right _ _) _
  ·
    have hpp : pp D w v 1 3 ≤ f670928 D w v :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (1, 3))
    have finite_prime_condition_of_max_valuation_diff : pp D w v 1 3 * n746359 w v ^ 4 = w (v 1) * w (v 3) * w (exists_integral_adjoint_separator D g) ^ 7 * n746359 w v ^ 2 := by
      unfold pp
      rw [← h_arg_7661, w.map_mul, w.map_mul, w.map_pow, div_mul_eq_mul_div, mul_div_assoc]
      have : n746359 w v ^ 4 / n746359 w v ^ 2 = n746359 w v ^ 2 := by
        rw [div_eq_iff (pow_ne_zero 2 hn), ← pow_add]
      rw [this]
    calc w (P * sec_103 D δ g (-(1 + h)) ^ 7) = w P * w (sec_103 D δ g (-(1 + h))) ^ 7 := by
          rw [w.map_mul, w.map_pow]
      _ ≤ w P * w (exists_integral_adjoint_separator D g) ^ 7 := mul_le_mul_right (pow_le_pow_left₀ zero_le h_loc_13515 7) _
      _ = w (v 1) * w (v 3) * w (exists_integral_adjoint_separator D g) ^ 7 * (w (v 0) * w (v 2)) := by
          rw [h_arg_8907, Fin.prod_univ_four, w.map_mul, w.map_mul, w.map_mul]; ac_rfl
      _ ≤ w (v 1) * w (v 3) * w (exists_integral_adjoint_separator D g) ^ 7 * (n746359 w v * n746359 w v) :=
          mul_le_mul_right (mul_le_mul' (hle 0) (hle 2)) _
      _ = pp D w v 1 3 * n746359 w v ^ 4 := by rw [finite_prime_condition_of_max_valuation_diff, sq]
      _ ≤ max (f670928 D w v) (valuation_threshold_1 D w δ v) * n746359 w v ^ 4 :=
          mul_le_mul_left (hpp.trans (le_max_left _ _)) _

theorem valuation_le_of_sub_le_1 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (h1 : w (x - y) ≤ M) (h2 : w y ≤ M) : w x ≤ M := by
  have := w.map_add_le h1 h2
  simpa using this

theorem valuation_add_three_le {F : Type} [Field F] (w : Valuation F Γ) {a b c : F} {M : Γ}
    (ha : w a ≤ M) (hb : w b ≤ M) (hc : w c ≤ M) : w (a + b + c) ≤ M :=
  w.map_add_le (w.map_add_le ha hb) hc

theorem valuation_div_le_one_3 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w x ≤ w y) : w (x / y) ≤ 1 := by
  have hy' : w y ≠ 0 := (Valuation.ne_zero_iff w).mpr hy
  rw [map_div₀, div_eq_mul_inv]
  calc w x * (w y)⁻¹ ≤ w y * (w y)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hy'

theorem valuation_mul_le_left {F : Type} [Field F] (w : Valuation F Γ) (x c : F) (hc : w c ≤ 1) :
    w (x * c) ≤ w x := by
  rw [map_mul]
  exact mul_le_of_le_one_right' hc

theorem valuation_mul_seventh_pow_mono {F : Type} [Field F] (w : Valuation F Γ) (P x y : F)
    (h : w x ≤ w y) : w (P * x ^ 7) ≤ w (P * y ^ 7) := by
  rw [map_mul, map_mul, map_pow, map_pow]
  gcongr

theorem factor_one_add_error {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) (hlt : w h < 1) :
    w (sec_103 D δ g (-(1 + h))) ≤ max (w (h * sec_103 D δ g h)) (w (exists_integral_adjoint_separator D g)) := by
  have hA := (automorphy_factor_neg_sub_bound D w δ hδ h2 g (1 + h) hg h1).1
  have hB := automorphy_factor_valuation_bound_1 D w δ hδ h2 g h hg hh h1
  rw [max_eq_left hlt.le, one_mul] at hB
  have hu : w (1 + h) = 1 := Valuation.map_one_add_of_lt w hlt
  have e1 : w (sec_103 D δ g (1 + h)) ≤ max (w (h * sec_103 D δ g h)) (w (exists_integral_adjoint_separator D g)) := by
    have := valuation_le_of_sub_le_1 w (x := (1 + h) * sec_103 D δ g (1 + h)) (y := h * sec_103 D δ g h)
      (hB.trans (le_max_right _ _)) (le_max_left _ _)
    rwa [map_mul, hu, one_mul] at this
  exact valuation_le_of_sub_le_1 w (hA.trans (le_max_right _ _)) e1

theorem factor_small_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (ht : w (h / g) < 1) :
    w (sec_103 D δ h (-(g * (1 - h / g)))) ≤ max (w (sec_103 D δ g h)) (w (exists_integral_adjoint_separator D h)) := by
  set M := max (w (sec_103 D δ g h)) (w (exists_integral_adjoint_separator D h)) with h_arg_5284
  set t := h / g with h_arg_10601
  have hM : w (exists_integral_adjoint_separator D h) ≤ M := le_max_right _ _
  have blo_104 : w (sec_103 D δ h g) ≤ M := by
    rw [section_factor_skew, Valuation.map_neg]
    exact le_max_left _ _
  have exc_101 : t ≠ 0 := div_ne_zero hh hg
  have hnt : w (-t) < 1 := by rwa [Valuation.map_neg]
  have hu : w (1 + -t) = 1 := Valuation.map_one_add_of_lt w hnt
  have h1t : 1 + -t ≠ 0 := by
    intro e
    rw [e, map_zero] at hu
    exact zero_ne_one hu
  have h_loc_2830 : 1 - t ≠ 0 := by rwa [sub_eq_add_neg]
  have h_le_1124 : w (sec_103 D δ h g⁻¹) ≤ M := by
    have c := automorphy_factor_mul_bound_2 D w δ hδ h2 h g g⁻¹ hh hg (inv_ne_zero hg)
    rw [mul_inv_cancel₀ hg] at c
    have a1 := (automorphy_factor_neg_sub_bound D w δ hδ h2 h 1 hh one_ne_zero).2
    have e : sec_103 D δ h g⁻¹ =
        sec_103 D δ h 1 - sec_103 D δ h g - (sec_103 D δ h 1 - sec_103 D δ h g - sec_103 D δ h g⁻¹) := by ring
    rw [e]
    exact w.map_sub_le (w.map_sub_le (a1.trans hM) blo_104) (c.trans hM)
  have eT : w (sec_103 D δ h t) ≤ M := by
    have c := automorphy_factor_mul_bound_2 D w δ hδ h2 h h g⁻¹ hh hh (inv_ne_zero hg)
    rw [automorphy_factor_self_2, sub_zero, ← div_eq_mul_inv] at c
    exact valuation_le_of_sub_le_1 w (c.trans hM) h_le_1124
  have h_le_4064 : w (sec_103 D δ h (-t)) ≤ M :=
    valuation_le_of_sub_le_1 w (((automorphy_factor_neg_sub_bound D w δ hδ h2 h t hh exc_101).1).trans hM) eT
  have h_le_7743 : w (sec_103 D δ h (1 + -t)) ≤ M := by
    have b := automorphy_factor_valuation_bound_1 D w δ hδ h2 h (-t) hh (neg_ne_zero.mpr exc_101) h1t
    rw [max_eq_left hnt.le, one_mul] at b
    have hy : w (-t * sec_103 D δ h (-t)) ≤ M := by
      rw [map_mul]
      exact (mul_le_of_le_one_left' hnt.le).trans h_le_4064
    have := valuation_le_of_sub_le_1 w (b.trans hM) hy
    rwa [map_mul, hu, one_mul] at this
  have h_loc_16674 : w (sec_103 D δ h (g * (1 - t))) ≤ M := by
    have c := automorphy_factor_mul_bound_2 D w δ hδ h2 h g (1 - t) hh hg h_loc_2830
    have e : sec_103 D δ h (g * (1 - t)) = (sec_103 D δ h (g * (1 - t)) - sec_103 D δ h g - sec_103 D δ h (1 - t)) +
        sec_103 D δ h g + sec_103 D δ h (1 - t) := by ring
    rw [e]
    refine valuation_add_three_le w (c.trans hM) blo_104 ?_
    rwa [sub_eq_add_neg]
  exact valuation_le_of_sub_le_1 w
    (((automorphy_factor_neg_sub_bound D w δ hδ h2 h (g * (1 - t)) hh (mul_ne_zero hg h_loc_2830)).1).trans hM) h_loc_16674

theorem corner_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (wed_100 : w_arith.LevelSeven_1.Com_101 D v) (hN : SquareCornerBounds D w v) (h3 : w (v 3) = n746359 w v) :
    jacobian_matrix_identity D w δ (v ∘ Equiv.swap 0 1) ≤ max (f670928 D w v) (valuation_threshold_1 D w δ v) := by
  have h_le_6153 : v 3 ≠ 0 := wed_100.ne 3
  have hlo_156 : v 1 ≠ 0 := wed_100.ne 1
  have h_loc_19828 : v 0 ≠ 0 := wed_100.ne 0
  have h_le_6587 : v 2 ≠ 0 := wed_100.ne 2
  have analytic_polynomial_condition_of_special_linear : v 0 + v 1 ≠ 0 := wed_100.off 0 1 (by decide)
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using wed_100.eq
  have hN' := hN
  unfold SquareCornerBounds at hN'
  obtain ⟨-, hb1, h_mem_2364⟩ := hN'
  have hle : ∀ i, w (v i) ≤ w (v 3) := fun i => by
    rw [h3]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have q0 : w (v 0 / v 3) ≤ 1 := valuation_div_le_one_3 w h_le_6153 (hle 0)
  have bracket_quadratic_form_le : w (v 1 / v 3) ≤ 1 := valuation_div_le_one_3 w h_le_6153 (hle 1)
  have definable_formula_exists_arrays : w (v 2 / v 3) ≤ 1 := valuation_div_le_one_3 w h_le_6153 (hle 2)
  have hep : ∀ i j, pp D w v i j ≤ f670928 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hpp : ∀ i j, pp D w v i j = w (v i * v j * exists_integral_adjoint_separator D (v i / v j) ^ 7 / v 3 ^ 2) := by
    intro i j
    unfold pp
    rw [← h3, ← map_pow, ← map_div₀]
  set P : F := v 0 * v 1 * v 2 * v 3 / v 3 ^ 4 with hP
  set h : F := (v 0 + v 1) / v 3 with h_arg_10915
  set g : F := v 1 / v 3 with h_arg_11927
  have log_height_linear_family : h ≠ 0 := div_ne_zero analytic_polynomial_condition_of_special_linear h_le_6153
  have hg0 : g ≠ 0 := div_ne_zero hlo_156 h_le_6153
  have h_loc_23988 : w h < 1 := by
    rw [h_arg_10915, map_div₀]
    have h_le_6051 : (0 : Γ) < w (v 3) := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff w).mpr h_le_6153
    exact (div_lt_one₀ h_le_6051).mpr h_mem_2364
  have core_of_structural_hypotheses : w (h / g) < 1 := by
    have e : h / g = (v 0 + v 1) / v 1 := by
      rw [h_arg_10915, h_arg_11927]
      field_simp
    rw [e, map_div₀]
    have hv1 : (0 : Γ) < w (v 1) := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff w).mpr hlo_156
    exact (div_lt_one₀ hv1).mpr hb1
  have hk : v 2 / v 3 = -(1 + h) := by
    have e : v 2 = -(v 3 + (v 0 + v 1)) := by linear_combination hsum
    rw [e, h_arg_10915, neg_div, add_div, div_self h_le_6153]
  have hg' : v 0 / v 3 = -(g * (1 - h / g)) := by
    rw [h_arg_10915, h_arg_11927]
    field_simp
    ring
  have h_loc_5968 : 1 + h ≠ 0 := by
    rw [← neg_ne_zero, ← hk]
    exact div_ne_zero h_le_6587 h_le_6153
  have hX : w (sec_103 D δ (v 0 / v 3) (v 2 / v 3)) ≤
      max (w (h * sec_103 D δ g h)) (max (w (D h)) (w (exists_integral_adjoint_separator D (v 0 / v 3)))) := by
    have s1 := factor_one_add_error D w δ hδ h2 (v 0 / v 3) h (div_ne_zero h_loc_19828 h_le_6153) log_height_linear_family h_loc_5968 h_loc_23988
    rw [← hk] at s1
    have s2 := factor_small_ratio_estimate D w δ hδ h2 g h hg0 log_height_linear_family core_of_structural_hypotheses
    rw [← hg'] at s2
    have mul_vec_eq_zero_of_det_ne_zero : w (h * sec_103 D δ (v 0 / v 3) h) ≤ max (w (h * sec_103 D δ g h)) (w (D h)) := by
      have lie_derivation_defects : D h = h * exists_integral_adjoint_separator D h := by
        unfold exists_integral_adjoint_separator
        field_simp
      rw [map_mul, section_factor_skew, Valuation.map_neg, lie_derivation_defects, map_mul, map_mul]
      rcases le_max_iff.mp s2 with c | c
      · exact le_max_of_le_left (by gcongr)
      · exact le_max_of_le_right (by gcongr)
    refine s1.trans (max_le ?_ (le_max_of_le_right (le_max_right _ _)))
    exact mul_vec_eq_zero_of_det_ne_zero.trans (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
  have h_loc_17854 : w (D h) ≤
      max (w (v 0 / v 3 * exists_integral_adjoint_separator D (v 0 / v 3))) (w (v 1 / v 3 * exists_integral_adjoint_separator D (v 1 / v 3))) := by
    have e : D h = v 0 / v 3 * exists_integral_adjoint_separator D (v 0 / v 3) + v 1 / v 3 * exists_integral_adjoint_separator D (v 1 / v 3) := by
      unfold exists_integral_adjoint_separator
      rw [h_arg_10915, add_div, map_add]
      field_simp
    rw [e]
    exact w.map_add _ _
  have hjk : jacobian_matrix_identity D w δ (v ∘ Equiv.swap 0 1) = w (P * sec_103 D δ (v 0 / v 3) (v 2 / v 3) ^ 7) := by
    have s0 : (Equiv.swap (0 : Fin 4) 1) 0 = 1 := by decide
    have s1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := by decide
    have s2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
    have mul_vec_eq_zero_of_det_ne_zero : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
    unfold jacobian_matrix_identity
    rw [valuation_quadruple_perm, ← h3, ← map_pow, ← map_div₀]
    simp only [Function.comp_apply, s0, s1, s2, mul_vec_eq_zero_of_det_ne_zero, Fin.prod_univ_four]
    congr 1
    rw [hP]
    field_simp
  have hjs : valuation_threshold_1 D w δ v = w (v 0 * v 1 * v 2 * v 3 * distinguished_field_element_5 D δ v ^ 7 * v 3 ^ 3) := by
    unfold valuation_threshold_1
    simp only [hN, ↓reduceIte]
    rw [← h3, ← map_pow, ← map_mul, Fin.prod_univ_four]
  rw [hjk, hjs]
  have c1 : w (P * (h * sec_103 D δ g h) ^ 7) ≤ w (v 0 * v 1 * v 2 * v 3 * distinguished_field_element_5 D δ v ^ 7 * v 3 ^ 3) := by
    have e : P * (h * sec_103 D δ g h) ^ 7 =
        v 0 * v 1 * v 2 * v 3 * distinguished_field_element_5 D δ v ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 7 := by
      unfold distinguished_field_element_5
      rw [hP, h_arg_10915, h_arg_11927]
      field_simp
    rw [e]
    exact valuation_mul_le_left w _ _ (by rw [map_pow]; exact pow_le_one' bracket_quadratic_form_le 7)
  have curve_point_vanishing_of_fiber_hypotheses : w (P * exists_integral_adjoint_separator D (v 0 / v 3) ^ 7) ≤ f670928 D w v := by
    have e : P * exists_integral_adjoint_separator D (v 0 / v 3) ^ 7 =
        v 0 * v 3 * exists_integral_adjoint_separator D (v 0 / v 3) ^ 7 / v 3 ^ 2 * (v 1 / v 3 * (v 2 / v 3)) := by
      rw [hP]
      field_simp
    rw [e]
    refine (valuation_mul_le_left w _ _ ?_).trans ((hpp 0 3).symm.le.trans (hep 0 3))
    rw [map_mul]
    exact mul_le_one' bracket_quadratic_form_le definable_formula_exists_arrays
  have h_loc_21176 : w (P * (v 0 / v 3 * exists_integral_adjoint_separator D (v 0 / v 3)) ^ 7) ≤ f670928 D w v := by
    have e : P * (v 0 / v 3 * exists_integral_adjoint_separator D (v 0 / v 3)) ^ 7 =
        v 0 * v 3 * exists_integral_adjoint_separator D (v 0 / v 3) ^ 7 / v 3 ^ 2 *
          (v 1 / v 3 * (v 2 / v 3) * (v 0 / v 3) ^ 7) := by
      rw [hP]
      field_simp
    rw [e]
    refine (valuation_mul_le_left w _ _ ?_).trans ((hpp 0 3).symm.le.trans (hep 0 3))
    rw [map_mul, map_mul, map_pow]
    exact mul_le_one' (mul_le_one' bracket_quadratic_form_le definable_formula_exists_arrays) (pow_le_one' q0 7)
  have h_loc_17239 : w (P * (v 1 / v 3 * exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7) ≤ f670928 D w v := by
    have e : P * (v 1 / v 3 * exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 =
        v 1 * v 3 * exists_integral_adjoint_separator D (v 1 / v 3) ^ 7 / v 3 ^ 2 *
          (v 0 / v 3 * (v 2 / v 3) * (v 1 / v 3) ^ 7) := by
      rw [hP]
      field_simp
    rw [e]
    refine (valuation_mul_le_left w _ _ ?_).trans ((hpp 1 3).symm.le.trans (hep 1 3))
    rw [map_mul, map_mul, map_pow]
    exact mul_le_one' (mul_le_one' q0 definable_formula_exists_arrays) (pow_le_one' bracket_quadratic_form_le 7)
  rcases le_max_iff.mp hX with c | c
  · exact le_max_of_le_right ((valuation_mul_seventh_pow_mono w P _ _ c).trans c1)
  rcases le_max_iff.mp c with c | c
  · rcases le_max_iff.mp (c.trans h_loc_17854) with c' | c'
    · exact le_max_of_le_left ((valuation_mul_seventh_pow_mono w P _ _ c').trans h_loc_21176)
    · exact le_max_of_le_left ((valuation_mul_seventh_pow_mono w P _ _ c').trans h_loc_17239)
  · exact le_max_of_le_left ((valuation_mul_seventh_pow_mono w P _ _ c).trans curve_point_vanishing_of_fiber_hypotheses)

theorem factor_product_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ)
    (h2 : (2 : F) ≠ 0) (g k x r : F) (hg : g ≠ 0) (hk : k ≠ 0) (hx : x ≠ 0) (hr : r ≠ 0)
    (hxr : x * r = 1) :
    w (sec_103 D δ (g * r) (k * r) - (sec_103 D δ g k - sec_103 D δ g x - sec_103 D δ x k)) ≤
      max (max (w (exists_integral_adjoint_separator D (g * r))) (w (exists_integral_adjoint_separator D k))) (max (w (exists_integral_adjoint_separator D r)) (w (exists_integral_adjoint_separator D g))) := by
  have hgr : g * r ≠ 0 := mul_ne_zero hg hr
  have e1 := automorphy_factor_mul_bound_2 D w δ hδ h2 (g * r) k r hgr hk hr
  have e2 := automorphy_factor_mul_bound_2 D w δ hδ h2 k g r hk hg hr
  have spe_100 := automorphy_factor_mul_bound_2 D w δ hδ h2 r g r hr hg hr
  have finite_prime_condition_of_max_valuation_diff := automorphy_factor_mul_bound_2 D w δ hδ h2 g x r hg hx hr
  have integral_polynomial_hypothesis_of_aux_conditions := automorphy_factor_mul_bound_2 D w δ hδ h2 k x r hk hx hr
  have le_one_sub_inv_mul := (automorphy_factor_neg_sub_bound D w δ hδ h2 g 1 hg one_ne_zero).2
  have iterate_two_pow_le_ack := (automorphy_factor_neg_sub_bound D w δ hδ h2 k 1 hk one_ne_zero).2
  rw [hxr] at finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions
  have key : sec_103 D δ (g * r) (k * r) - (sec_103 D δ g k - sec_103 D δ g x - sec_103 D δ x k) =
      (sec_103 D δ (g * r) (k * r) - sec_103 D δ (g * r) k - sec_103 D δ (g * r) r)
      - (sec_103 D δ k (g * r) - sec_103 D δ k g - sec_103 D δ k r)
      + (sec_103 D δ k 1 - sec_103 D δ k x - sec_103 D δ k r)
      - (sec_103 D δ r (g * r) - sec_103 D δ r g - sec_103 D δ r r)
      - (sec_103 D δ g 1 - sec_103 D δ g x - sec_103 D δ g r) + sec_103 D δ g 1 - sec_103 D δ k 1 := by
    have s1 := section_factor_skew D δ (g * r) k
    have s2 := section_factor_skew D δ (g * r) r
    have mul_vec_eq_zero_of_det_ne_zero := section_factor_skew D δ k g
    have determinant_product_equations_of_pos := section_factor_skew D δ k x
    have det_102 := automorphy_factor_self_2 D δ r
    have dominates_ackermann_of_graded_generators := section_factor_skew D δ r g
    linear_combination s1 + s2 - dominates_ackermann_of_graded_generators - mul_vec_eq_zero_of_det_ne_zero + determinant_product_equations_of_pos - det_102
  rw [key]
  refine w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_add_le
    (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact e1.trans (le_max_of_le_left (le_max_left _ _))
  · exact e2.trans (le_max_of_le_left (le_max_right _ _))
  · exact integral_polynomial_hypothesis_of_aux_conditions.trans (le_max_of_le_left (le_max_right _ _))
  · exact spe_100.trans (le_max_of_le_right (le_max_left _ _))
  · exact finite_prime_condition_of_max_valuation_diff.trans (le_max_of_le_right (le_max_right _ _))
  · exact le_one_sub_inv_mul.trans (le_max_of_le_right (le_max_right _ _))
  · exact iterate_two_pow_le_ack.trans (le_max_of_le_left (le_max_right _ _))

theorem mul_div_fourth_le_div_sq (X Y N : Γ) (hN : N ≠ 0) (hY : Y ≤ N ^ 2) :
    X * Y / N ^ 4 ≤ X / N ^ 2 := by
  calc X * Y / N ^ 4 ≤ X * N ^ 2 / N ^ 4 := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul' (mul_le_mul' le_rfl hY) le_rfl
    _ = X / N ^ 2 := by
        rw [show N ^ 4 = N ^ 2 * N ^ 2 by rw [← pow_add],
          mul_div_mul_right _ _ (pow_ne_zero 2 hN)]

theorem valuation_prod_four_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (wed_100 : w_arith.LevelSeven_1.Com_101 D v)
    (i j a b : Fin 4) (hp : ∏ l, v l = v i * v j * (v a * v b)) :
    w (∏ l, v l) * w (exists_integral_adjoint_separator D (v i / v j)) ^ 7 / n746359 w v ^ 4 ≤ f670928 D w v := by
  have hle : ∀ l, w (v l) ≤ n746359 w v := fun l =>
    Finset.le_sup (f := fun l => w (v l)) (Finset.mem_univ l)
  have hN : n746359 w v ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact wed_100.ne 0 ((Valuation.zero_iff w).1 (le_antisymm h0 zero_le))
  have hab : w (v a * v b) ≤ n746359 w v ^ 2 := by
    rw [map_mul, sq]
    exact mul_le_mul' (hle a) (hle b)
  have h1 : w (∏ l, v l) * w (exists_integral_adjoint_separator D (v i / v j)) ^ 7 / n746359 w v ^ 4 ≤ pp D w v i j := by
    unfold pp
    have hq : w (∏ l, v l) * w (exists_integral_adjoint_separator D (v i / v j)) ^ 7 =
        w (v i * v j * exists_integral_adjoint_separator D (v i / v j) ^ 7) * w (v a * v b) := by
      rw [hp]
      simp only [map_mul, map_pow]
      ac_rfl
    rw [hq]
    exact mul_div_fourth_le_div_sq _ _ _ hN hab
  exact h1.trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
    (Finset.mem_univ (i, j)))

theorem jacobian_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (wed_100 : w_arith.LevelSeven_1.Com_101 D v) :
    jacobian_matrix_identity D w δ (v ∘ Equiv.swap 0 3) ≤ max (f670928 D w v) (max (jacobian_matrix_identity D w δ v)
      (max (jacobian_matrix_identity D w δ (v ∘ Equiv.swap 0 1)) (jacobian_matrix_identity D w δ (v ∘ Equiv.swap 0 2)))) := by
  have eva_108 := wed_100.ne
  have h0 := eva_108 0
  have h3 := eva_108 3
  have e1 : v 1 / v 0 = v 1 / v 3 * (v 3 / v 0) := by field_simp
  have e2 : v 2 / v 0 = v 2 / v 3 * (v 3 / v 0) := by field_simp
  have hxr : v 0 / v 3 * (v 3 / v 0) = 1 := by field_simp
  have hS := factor_product_comparison D w δ hδ h2 (v 1 / v 3) (v 2 / v 3) (v 0 / v 3) (v 3 / v 0)
    (div_ne_zero (eva_108 1) h3) (div_ne_zero (eva_108 2) h3) (div_ne_zero h0 h3) (div_ne_zero h3 h0) hxr
  rw [← e1, ← e2] at hS
  set A := w (∏ l, v l)
  set N := n746359 w v
  let f : Γ → Γ := fun t => A * t ^ 7 / N ^ 4
  have hf : Monotone f := fun s t hst => by
    simp only [f, div_eq_mul_inv]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hst 7)) le_rfl
  have hjk : ∀ (σ : Perm (Fin 4)) (y : F),
      sec_103 D δ ((v ∘ σ) 1 / (v ∘ σ) 3) ((v ∘ σ) 2 / (v ∘ σ) 3) = y →
      jacobian_matrix_identity D w δ (v ∘ σ) = f (w y) := by
    intro σ y hy
    unfold jacobian_matrix_identity
    rw [hy, valuation_quadruple_perm, map_mul, map_pow]
    simp only [f, A, N]
    rw [show ∏ i, (v ∘ σ) i = ∏ i, v i from Equiv.prod_comp σ v]
  have tensor_valuation_bound := hjk (Equiv.swap 0 3) (sec_103 D δ (v 1 / v 0) (v 2 / v 0)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  have eventually_eq_of_equal_invariants := hjk 1 (sec_103 D δ (v 1 / v 3) (v 2 / v 3)) (by simp)
  have derivation_coordinate_eq_sum := hjk (Equiv.swap 0 1) (sec_103 D δ (v 0 / v 3) (v 2 / v 3)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  have deriv_eq_sub_base_value := hjk (Equiv.swap 0 2) (sec_103 D δ (v 1 / v 3) (v 0 / v 3)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  simp only [Perm.coe_one, Function.comp_id] at eventually_eq_of_equal_invariants
  rw [tensor_valuation_bound, eventually_eq_of_equal_invariants, derivation_coordinate_eq_sum, deriv_eq_sub_base_value]
  set T := sec_103 D δ (v 1 / v 3) (v 2 / v 3) - sec_103 D δ (v 1 / v 3) (v 0 / v 3) -
    sec_103 D δ (v 0 / v 3) (v 2 / v 3)
  have blo_104 : w (sec_103 D δ (v 1 / v 0) (v 2 / v 0)) ≤
      max (max (max (w (sec_103 D δ (v 1 / v 3) (v 2 / v 3))) (w (sec_103 D δ (v 1 / v 3) (v 0 / v 3))))
        (w (sec_103 D δ (v 0 / v 3) (v 2 / v 3))))
      (max (max (w (exists_integral_adjoint_separator D (v 1 / v 0))) (w (exists_integral_adjoint_separator D (v 2 / v 3))))
        (max (w (exists_integral_adjoint_separator D (v 3 / v 0))) (w (exists_integral_adjoint_separator D (v 1 / v 3))))) := by
    calc w (sec_103 D δ (v 1 / v 0) (v 2 / v 0))
        = w (T + (sec_103 D δ (v 1 / v 0) (v 2 / v 0) - T)) := by ring_nf
      _ ≤ max (w T) (w (sec_103 D δ (v 1 / v 0) (v 2 / v 0) - T)) := w.map_add _ _
      _ ≤ _ := max_le_max ((w.map_sub _ _).trans (max_le_max (w.map_sub _ _) le_rfl)) hS
  refine (hf blo_104).trans ?_
  simp only [hf.map_max]
  have hep : ∀ (i j a b : Fin 4), ∏ l, v l = v i * v j * (v a * v b) →
      f (w (exists_integral_adjoint_separator D (v i / v j))) ≤ f670928 D w v := fun i j a b hp =>
    valuation_prod_four_bound D w v wed_100 i j a b hp
  have height_bound_prod := Fin.prod_univ_four v
  refine max_le (max_le (max_le ?_ ?_) ?_) (max_le (max_le ?_ ?_) (max_le ?_ ?_))
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · exact le_max_of_le_left (hep 1 0 2 3 (by rw [height_bound_prod]; ring))
  · exact le_max_of_le_left (hep 2 3 0 1 (by rw [height_bound_prod]; ring))
  · exact le_max_of_le_left (hep 3 0 1 2 (by rw [height_bound_prod]; ring))
  · exact le_max_of_le_left (hep 1 3 0 2 (by rw [height_bound_prod]; ring))

theorem log_value_lex (x : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [eta_100]

theorem ratio_multiplier_mono_1 {a b : Γ} (ha : a ≠ 0) (hab : a ≤ b) : eta_100 a ≤ eta_100 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha) hab)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [log_value_lex, log_value_lex]
  exact Prod.Lex.monotone_fst_ofLex (WithZero.coe_le_coe.mp hab)

theorem log_coordinate_mul {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a * b) = eta_100 a + eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, log_value_lex, log_value_lex, log_value_lex]
  rfl

theorem log_coordinate_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, log_value_lex]
    rfl
  | succ n ih =>
    rw [pow_succ, log_coordinate_mul (pow_ne_zero n ha) ha, ih]
    push_cast; ring

theorem product_bound_le_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (wed_100 : w_arith.LevelSeven_1.Com_101 D v) (hN : SquareCornerBounds D w v) :
    strict_valuation_product_bounds D w δ v ≤ max (f670928 D w v) (valuation_threshold_1 D w δ v) ^ 14 := by
  set e := f670928 D w v
  set j := valuation_threshold_1 D w δ v
  set M := max e j
  have hA : n746359 w v ≠ 0 := by
    have h0 : w (v 0) ≠ 0 := (map_ne_zero w).mpr (wed_100.ne 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h0)
      (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)))
  have hle : ∀ i, w (v i) ≤ n746359 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hs1 : scaled_from_cols_weight_le w v ≤ 1 := by
    unfold scaled_from_cols_weight_le
    rw [div_eq_mul_inv, ← mul_inv_cancel₀ hA]
    exact mul_le_mul_left (le_trans (min_le_left _ _) (max_le (hle 0) (hle 1))) _
  have hbs : w (v 0 + v 1) / n746359 w v ≤ scaled_from_cols_weight_le w v := by
    unfold scaled_from_cols_weight_le
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_left (le_min ?_ ?_) _
    · exact le_trans hN.2.1.le (le_max_right _ _)
    · exact le_trans hN.2.2.le (le_max_right _ _)
  have h_mem_1342 : e ≤ M := le_max_left _ _
  have h_loc_12511 : j ≤ M := le_max_right _ _
  have h_le_6398 : o153732 D w v ≤ M := le_trans hN.1.le h_mem_1342
  have lie_weight_generator : scaled_from_cols_weight_le w v * e ≤ M := le_trans (mul_le_of_le_one_left' hs1) h_mem_1342
  have h_le_3817 : M ^ 14 = (M ^ 2) ^ 7 := by rw [← pow_mul]
  have h2 : (w (v 0 + v 1) / n746359 w v) ^ 7 * e ^ 2 / scaled_from_cols_weight_le w v ^ 5 ≤ M ^ 2 := by
    by_cases hs0 : scaled_from_cols_weight_le w v = 0
    · simp [hs0]
    · calc (w (v 0 + v 1) / n746359 w v) ^ 7 * e ^ 2 / scaled_from_cols_weight_le w v ^ 5
            ≤ scaled_from_cols_weight_le w v ^ 7 * e ^ 2 / scaled_from_cols_weight_le w v ^ 5 := by
              rw [div_eq_mul_inv, div_eq_mul_inv (scaled_from_cols_weight_le w v ^ 7 * e ^ 2)]
              exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hbs 7) _) _
        _ = (scaled_from_cols_weight_le w v * e) ^ 2 := by
              rw [div_eq_mul_inv, show scaled_from_cols_weight_le w v ^ 7 = scaled_from_cols_weight_le w v ^ 2 * scaled_from_cols_weight_le w v ^ 5 by rw [← pow_add],
                mul_pow]
              calc scaled_from_cols_weight_le w v ^ 2 * scaled_from_cols_weight_le w v ^ 5 * e ^ 2 * (scaled_from_cols_weight_le w v ^ 5)⁻¹
                  = scaled_from_cols_weight_le w v ^ 2 * e ^ 2 * (scaled_from_cols_weight_le w v ^ 5 * (scaled_from_cols_weight_le w v ^ 5)⁻¹) := by ac_rfl
                _ = scaled_from_cols_weight_le w v ^ 2 * e ^ 2 := by rw [mul_inv_cancel₀ (pow_ne_zero 5 hs0), mul_one]
        _ ≤ M ^ 2 := pow_le_pow_left' lie_weight_generator 2
  unfold strict_valuation_product_bounds
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · rw [h_le_3817]; exact pow_le_pow_left' ((mul_le_mul' h_mem_1342 h_le_6398).trans_eq (pow_two M).symm) 7
  · rw [h_le_3817]; exact pow_le_pow_left' h2 7
  · calc (scaled_from_cols_weight_le w v * e) ^ 6 * j ^ 8 ≤ M ^ 6 * M ^ 8 :=
          mul_le_mul' (pow_le_pow_left' lie_weight_generator 6) (pow_le_pow_left' h_loc_12511 8)
      _ = M ^ 14 := by rw [← pow_add]
  · exact pow_le_pow_left' h_loc_12511 14

theorem minor_log_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (wed_100 : w_arith.LevelSeven_1.Com_101 D v) (hN : SquareCornerBounds D w v)
    (hn : o153732 D w v ≠ 0) (hl : eta_100 (o153732 D w v) = eta_100 (f670928 D w v)) :
    eta_100 (strict_valuation_product_bounds D w δ v) = eta_100 (max (f670928 D w v) (valuation_threshold_1 D w δ v) ^ 14) := by
  have he : f670928 D w v ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hN.1)
  have h1 : (f670928 D w v * o153732 D w v) ^ 7 ≤ strict_valuation_product_bounds D w δ v := by
    unfold strict_valuation_product_bounds; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h4 : valuation_threshold_1 D w δ v ^ 14 ≤ strict_valuation_product_bounds D w δ v := by
    unfold strict_valuation_product_bounds; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have h_ne_zero_93 : (f670928 D w v * o153732 D w v) ^ 7 ≠ 0 := pow_ne_zero 7 (mul_ne_zero he hn)
  have hz : strict_valuation_product_bounds D w δ v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_ne_zero_93) h1)
  apply le_antisymm (ratio_multiplier_mono_1 hz (product_bound_le_max D w δ v wed_100 hN))
  rcases le_total (valuation_threshold_1 D w δ v) (f670928 D w v) with h_le_7686 | h_loc_24662
  · rw [max_eq_left h_le_7686]
    calc eta_100 (f670928 D w v ^ 14) = eta_100 ((f670928 D w v * o153732 D w v) ^ 7) := by
          rw [log_coordinate_pow he, log_coordinate_pow (mul_ne_zero he hn),
            log_coordinate_mul he hn, hl]
          push_cast; ring
      _ ≤ eta_100 (strict_valuation_product_bounds D w δ v) := ratio_multiplier_mono_1 h_ne_zero_93 h1
  · rw [max_eq_right h_loc_24662]
    have hj : valuation_threshold_1 D w δ v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr he) h_loc_24662)
    exact ratio_multiplier_mono_1 (pow_ne_zero 14 hj) h4

theorem real_map_log_congr : ∃ ρ : Γ →*₀ WithZero (Multiplicative ℝ), Monotone ρ ∧
    (∀ x y : Γ, ρ x = ρ y → eta_100 x = eta_100 y) ∧
    (∀ x y : Γ, (x = 0 ↔ y = 0) → eta_100 x = eta_100 y → ρ x = ρ y) := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1 ≤
      Multiplicative.ofAdd (ofLex (Multiplicative.toAdd y)).1
    rw [Multiplicative.ofAdd_le]
    exact Prod.Lex.monotone_fst _ _ hxy
  have hlg : ∀ a : Multiplicative (ℝ ×ₗ ℤ),
      eta_100 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
    intro a
    unfold eta_100
    simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, ?_, ?_⟩
  · intro x y h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · simp [WithZero.map'_coe] at h
    · simp [WithZero.map'_coe] at h
    · rename_i a b
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj] at h
      rw [hlg, hlg]
      exact Multiplicative.ofAdd.injective h
  · intro x y hz h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · exact absurd (hz.1 rfl) WithZero.coe_ne_zero
    · exact absurd (hz.2 rfl) WithZero.coe_ne_zero
    · rename_i a b
      rw [hlg, hlg] at h
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj]
      show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd a)).1 =
        Multiplicative.ofAdd (ofLex (Multiplicative.toAdd b)).1
      rw [h]

theorem map_derivation_bound_congr {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (ρ : Γ →*₀ WithZero (Multiplicative ℝ)) (hm : Monotone ρ)
    (w w' : Valuation F Γ) (hw : ∀ g, ρ (w g) = ρ (w' g)) (v : Fin 4 → F) :
    ρ (f670928 D w v) = ρ (f670928 D w' v) ∧ ρ (o153732 D w v) = ρ (o153732 D w' v) := by
  have hsup : ∀ {ι : Type} (s : Finset ι) (f : ι → Γ), ρ (s.sup f) = s.sup (ρ ∘ f) :=
    fun s f => Finset.apply_sup_eq_sup_comp_of_linearOrder ρ hm (map_zero ρ)
  have hn : ρ (n746359 w v) = ρ (n746359 w' v) := by
    unfold n746359; rw [hsup, hsup]; congr 1; funext i; exact hw _
  have hp : ∀ a b, ρ (pp D w v a b) = ρ (pp D w' v a b) := by
    intro a b
    simp only [pp, map_div₀, map_pow, hn, hw]
  refine ⟨?_, ?_⟩
  · unfold f670928; rw [hsup, hsup]; congr 1; funext c
    exact hp c.1 c.2
  · unfold o153732; rw [hm.map_max, hm.map_max, hp, hp]

theorem minor_le_derivation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (wed_100 : w_arith.LevelSeven_1.Com_101 D v) :
    o153732 D w v ≤ f670928 D w v ∧ f670928 D w v ≠ 0 := by
  have hpe : ∀ a b, pp D w v a b ≤ f670928 D w v := fun a b =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, b))
  refine ⟨max_le (hpe 0 1) (hpe 2 3), ?_⟩
  obtain ⟨a, b, hab⟩ := wed_100.mat_109
  have hx : v a / v b ≠ 0 := div_ne_zero (wed_100.ne a) (wed_100.ne b)
  have hom : exists_integral_adjoint_separator D (v a / v b) ≠ 0 := div_ne_zero hab hx
  have hnA : n746359 w v ≠ 0 := by
    have h1 : w (v 0) ≤ n746359 w v := Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
    have h2 : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (wed_100.ne 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h2) h1)
  have hpp : pp D w v a b ≠ 0 := by
    unfold pp
    refine div_ne_zero ((Valuation.ne_zero_iff w).2 ?_) (pow_ne_zero _ hnA)
    exact mul_ne_zero (mul_ne_zero (wed_100.ne a) (wed_100.ne b)) (pow_ne_zero _ hom)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hpp) (hpe a b))

theorem directional_minor_comparison (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (i : Fin 3)
    (h0 : ¬ exists_transformed_value_lt_threshold D S.wei_121 u) :
    o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq i u) ≠ 0 ∧ eta_100 (o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq i u)) = eta_100 (f670928 D (S.w d) (mul_eq_map_inv_of_inv_eq i u)) := by
  obtain ⟨ρ, hm, hlg, hρ⟩ := real_map_log_congr
  have hw : ∀ g, ρ (S.w d g) = ρ (S.wei_121 g) := fun g =>
    hρ _ _ (by rw [Valuation.zero_iff, Valuation.zero_iff]) (S.size d g)
  have wed_100 : w_arith.LevelSeven_1.Com_101 D (mul_eq_map_inv_of_inv_eq i u) := generic_fiberwise_relations_comp_perm hu (Equiv.swap 1 i.succ)
  obtain ⟨h_le_5681, h_ne_zero_207⟩ := minor_le_derivation_bound D S.wei_121 (mul_eq_map_inv_of_inv_eq i u) wed_100
  have hep : f670928 D S.wei_121 (mul_eq_map_inv_of_inv_eq i u) = f670928 D S.wei_121 u := valuation_invariant_perm D S.wei_121 u (Equiv.swap 1 i.succ)
  have h_loc_24718 : o153732 D S.wei_121 (mul_eq_map_inv_of_inv_eq i u) = f670928 D S.wei_121 (mul_eq_map_inv_of_inv_eq i u) := by
    refine le_antisymm h_le_5681 ?_
    rw [hep]
    exact not_lt.1 fun h => h0 ⟨i, h⟩
  obtain ⟨he, hn⟩ := map_derivation_bound_congr D ρ hm (S.w d) S.wei_121 hw (mul_eq_map_inv_of_inv_eq i u)
  have h_loc_4956 : ρ (o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq i u)) = ρ (f670928 D (S.w d) (mul_eq_map_inv_of_inv_eq i u)) := by
    rw [hn, h_loc_24718, he]
  refine ⟨?_, hlg _ _ h_loc_4956⟩
  refine (map_ne_zero ρ).1 ?_
  rw [hn, h_loc_24718]
  exact (map_ne_zero ρ).2 h_ne_zero_207

theorem swap_pair_cases :
    ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∃ i : Fin 3,
      ((((a = (Equiv.swap (1 : Fin 4) i.succ) 0 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 1) ∨
          (a = (Equiv.swap (1 : Fin 4) i.succ) 1 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 0)) ∧
        ((c = (Equiv.swap (1 : Fin 4) i.succ) 2 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 3) ∨
          (c = (Equiv.swap (1 : Fin 4) i.succ) 3 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 2))) ∨
      (((a = (Equiv.swap (1 : Fin 4) i.succ) 2 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 3) ∨
          (a = (Equiv.swap (1 : Fin 4) i.succ) 3 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 2)) ∧
        ((c = (Equiv.swap (1 : Fin 4) i.succ) 0 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 1) ∨
          (c = (Equiv.swap (1 : Fin 4) i.succ) 1 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 0)))) := by
  intro a b c d hab hac eventually_det_norm_controls_sum hbc noe_100 hcd
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl eventually_det_norm_controls_sum
    | exact absurd rfl hbc | exact absurd rfl noe_100 | exact absurd rfl hcd
    | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

theorem log_deriv_inv_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : exists_integral_adjoint_separator D x⁻¹ = -exists_integral_adjoint_separator D x := by
  by_cases hx : x = 0
  · subst hx; simp [exists_integral_adjoint_separator]
  · unfold exists_integral_adjoint_separator
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem pair_value_comm_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  congr 1
  rw [← inv_div (u i) (u j), log_deriv_inv_3, Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem paired_height_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) :
    o153732 D w (u ∘ ρ) = max (pp D w u (ρ 0) (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
  have hp : ∀ i j, pp D w (u ∘ ρ) i j = pp D w u (ρ i) (ρ j) := by
    intro i j; unfold pp; rw [valuation_quadruple_perm]; rfl
  unfold o153732; rw [hp, hp]

theorem not_finite_condition_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (h0 : ¬ exists_transformed_value_lt_threshold D w u) (π : Perm (Fin 4)) :
    ¬ exists_transformed_value_lt_threshold D w (u ∘ π) := by
  rintro ⟨i, hi⟩
  apply h0
  have hT : mul_eq_map_inv_of_inv_eq i (u ∘ π) = u ∘ ⇑(π * Equiv.swap (1 : Fin 4) i.succ) := by
    unfold mul_eq_map_inv_of_inv_eq; rfl
  rw [hT, paired_height_comp_perm, valuation_invariant_perm] at hi
  set σ := π * Equiv.swap (1 : Fin 4) i.succ
  have eva_108 : ∀ x y : Fin 4, x ≠ y → σ x ≠ σ y := fun x y h e => h (σ.injective e)
  obtain ⟨j, hj⟩ := swap_pair_cases (σ 0) (σ 1) (σ 2) (σ 3) (eva_108 _ _ (by decide))
    (eva_108 _ _ (by decide)) (eva_108 _ _ (by decide)) (eva_108 _ _ (by decide)) (eva_108 _ _ (by decide))
    (eva_108 _ _ (by decide))
  refine ⟨j, ?_⟩
  have hT' : mul_eq_map_inv_of_inv_eq j u = u ∘ ⇑(Equiv.swap (1 : Fin 4) j.succ) := rfl
  rw [hT', paired_height_comp_perm]
  refine lt_of_eq_of_lt ?_ hi
  set τ := Equiv.swap (1 : Fin 4) j.succ
  have h_loc_9688 := pair_value_comm_1 D w u (τ 1) (τ 0)
  have h_loc_5711 := pair_value_comm_1 D w u (τ 3) (τ 2)
  rcases hj with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩ <;>
    rw [h1.1, h1.2, h2.1, h2.2]
  · rw [h_loc_5711]
  · rw [h_loc_9688]
  · rw [h_loc_9688, h_loc_5711]
  · rw [max_comm]
  · rw [h_loc_9688, max_comm]
  · rw [h_loc_5711, max_comm]
  · rw [h_loc_9688, h_loc_5711, max_comm]

theorem corner_pair_valuations {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (wed_100 : w_arith.LevelSeven_1.Com_101 D v) (hN : SquareCornerBounds D w v) :
    w (v 0) = w (v 1) ∧ w (v 2) = w (v 3) ∧ (w (v 3) = n746359 w v ∨ w (v 1) = n746359 w v) ∧
      SquareCornerBounds D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) ∧
      o153732 D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) = o153732 D w v := by
  have hs : v 0 + v 1 + (v 2 + v 3) = 0 := by
    have := wed_100.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  obtain ⟨hnn, h1, h3⟩ := hN
  have e0 : w (v 0) = w (v 1) := by
    have := Valuation.map_sub_eq_of_lt_right w h1
    rwa [add_sub_cancel_right] at this
  have h_loc_24669 : w (-(v 0 + v 1)) < w (v 3) := by rwa [Valuation.map_neg]
  have e2 : w (v 2) = w (v 3) := by
    have := Valuation.map_sub_eq_of_lt_right w h_loc_24669
    have polynomial_span_condition_holds : -(v 0 + v 1) - v 3 = v 2 := by linear_combination -hs
    rwa [polynomial_span_condition_holds] at this
  have hA : n746359 w v = max (w (v 1)) (w (v 3)) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact (show w (v 0) ≤ _ from e0.le.trans (le_max_left _ _))
      · exact (show w (v 1) ≤ _ from le_max_left _ _)
      · exact (show w (v 2) ≤ _ from e2.le.trans (le_max_right _ _))
      · exact (show w (v 3) ≤ _ from le_max_right _ _)
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have s0 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have s2 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have mul_vec_eq_zero_of_det_ne_zero : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  have hp : ∀ (σ : Perm (Fin 4)) i j, pp D w (v ∘ ⇑σ) i j = pp D w v (σ i) (σ j) := by
    intro σ i j; unfold pp; rw [valuation_quadruple_perm]; rfl
  have hn : o153732 D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) = o153732 D w v := by
    unfold o153732
    rw [hp, hp, s0, s1, s2, mul_vec_eq_zero_of_det_ne_zero, max_comm]
  have hb : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hs
  refine ⟨e0, e2, ?_, ⟨?_, ?_, ?_⟩, hn⟩
  · rcases le_total (w (v 1)) (w (v 3)) with h | h
    · left; rw [hA, max_eq_right h]
    · right; rw [hA, max_eq_left h]
  · rw [hn, valuation_invariant_perm]; exact hnn
  · simp only [Function.comp_apply, s0, s1]
    rw [hb, Valuation.map_neg]; exact h3
  · simp only [Function.comp_apply, s0, s1, mul_vec_eq_zero_of_det_ne_zero]
    rw [hb, Valuation.map_neg]; exact h1

theorem log_coord_mono {a b : Γ} (ha : a ≠ 0) (hab : a ≤ b) : eta_100 a ≤ eta_100 b := by
  have hb : b ≠ 0 := by
    intro hb; rw [hb] at hab; exact ha (le_antisymm hab zero_le')
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  unfold eta_100
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe]
  have h1 : x ≤ y := WithZero.coe_le_coe.mp hab
  have h2 : toLex (ofLex (Multiplicative.toAdd x)) ≤ toLex (ofLex (Multiplicative.toAdd y)) := h1
  rcases Prod.Lex.toLex_le_toLex.mp h2 with h | h
  · exact h.le
  · exact h.1.le

theorem real_projection_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  unfold eta_100
  rw [← WithZero.coe_pow, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_pow]
  rw [← nsmul_eq_mul]
  rfl

theorem derivative_height_ne_zero_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : Fin 4 → F) (hx : w_arith.LevelSeven_1.Com_101 D x) : f670928 D w x ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hx.mat_109
  have hn : n746359 w x ≠ 0 := by
    intro h
    have h0 : w (x 0) ≤ n746359 w x :=
      Finset.le_sup (f := fun i => w (x i)) (Finset.mem_univ 0)
    rw [h] at h0
    exact ((Valuation.ne_zero_iff w).mpr (hx.ne 0)) (le_antisymm h0 zero_le')
  have hpp : pp D w x i j ≠ 0 := by
    unfold pp
    refine div_ne_zero ?_ (pow_ne_zero _ hn)
    rw [Valuation.ne_zero_iff]
    refine mul_ne_zero (mul_ne_zero (hx.ne i) (hx.ne j)) (pow_ne_zero _ ?_)
    unfold exists_integral_adjoint_separator
    exact div_ne_zero hij (div_ne_zero (hx.ne i) (hx.ne j))
  intro h
  apply hpp
  apply le_antisymm _ zero_le'
  rw [← h]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w x c.1 c.2) (Finset.mem_univ (i, j))

theorem log_max_sup_le (e0 e1 : Γ) (pair_eq_code_of_equality f1 : Fin 4 → Γ) (he : e1 ≠ 0)
    (h : ∀ k, eta_100 (max e0 (pair_eq_code_of_equality k)) = eta_100 (max e1 (f1 k))) :
    eta_100 (max e0 (Finset.univ.sup pair_eq_code_of_equality)) ≤ eta_100 (max e1 (Finset.univ.sup f1)) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty pair_eq_code_of_equality
  rw [hk, h k]
  refine log_coord_mono ?_ (max_le_max le_rfl (Finset.le_sup (Finset.mem_univ k)))
  intro h0
  exact he (le_antisymm (h0 ▸ le_max_left e1 (f1 k)) zero_le')

theorem directional_log_max (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (x : Fin 4 → F) (hx : w_arith.LevelSeven_1.Com_101 D x) :
    eta_100 (max (f670928 D (S.w d) x) (Finset.univ.sup fun k => jacobian_matrix_identity D (S.w d) (S.δ d) (x ∘ Equiv.swap 0 k)) ^ 14) =
      eta_100 (max (f670928 D S.wei_121 x) (Finset.univ.sup fun k => jacobian_matrix_identity D S.wei_121 S.δ0 (x ∘ Equiv.swap 0 k)) ^ 14) := by
  have hC : ∀ k, eta_100 (max (f670928 D (S.w d) x) (jacobian_matrix_identity D (S.w d) (S.δ d) (x ∘ Equiv.swap 0 k))) =
      eta_100 (max (f670928 D S.wei_121 x) (jacobian_matrix_identity D S.wei_121 S.δ0 (x ∘ Equiv.swap 0 k))) := by
    intro k
    have := directional_root_relation K F D S d (x ∘ Equiv.swap 0 k)
    rwa [valuation_invariant_perm, valuation_invariant_perm] at this
  have hd := derivative_height_ne_zero_2 D (S.w d) x hx
  have h0 := derivative_height_ne_zero_2 D S.wei_121 x hx
  have hM : ∀ (e : Γ) (f : Fin 4 → Γ), e ≠ 0 → max e (Finset.univ.sup f) ≠ 0 := by
    intro e f he h
    exact he (le_antisymm (h ▸ le_max_left e (Finset.univ.sup f)) zero_le')
  rw [real_projection_pow (hM _ _ hd), real_projection_pow (hM _ _ h0)]
  congr 1
  exact le_antisymm (log_max_sup_le _ _ _ _ h0 hC)
    (log_max_sup_le _ _ _ _ hd fun k => (hC k).symm)

theorem corner_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (wed_100 : w_arith.LevelSeven_1.Com_101 D v) (hN : SquareCornerBounds D w v) (h3 : w (v 3) = n746359 w v) :
    max (f670928 D w v) (valuation_threshold_1 D w δ v) =
      max (f670928 D w v) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (v ∘ Equiv.swap 0 k)) := by
  have hD := corner_factor_bound D w δ hδ h2 v wed_100 hN h3
  have h_loc_1940 := corner_minor_comparison D w δ hδ h2 v wed_100 hN h3
  have number_field_polynomial_4 := corner_ratio_bound D w δ hδ h2 v wed_100 hN h3
  have hF := jacobian_swap D w δ hδ h2 v wed_100
  have h_le_4976 : jacobian_matrix_identity D w δ (v ∘ Equiv.swap 0 2) ≤ max (f670928 D w v) (valuation_threshold_1 D w δ v) := by
    rw [← hD]; exact le_max_right _ _
  apply le_antisymm
  · rw [← hD]
    exact max_le_max le_rfl
      (Finset.le_sup (f := fun k => jacobian_matrix_identity D w δ (v ∘ Equiv.swap 0 k)) (Finset.mem_univ 2))
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    fin_cases k
    · show jacobian_matrix_identity D w δ (v ∘ ⇑(Equiv.swap (0 : Fin 4) 0)) ≤ _
      rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id]
      exact h_loc_1940
    · exact number_field_polynomial_4
    · exact h_le_4976
    · exact hF.trans (max_le (le_max_left _ _) (max_le h_loc_1940 (max_le number_field_polynomial_4 h_le_4976)))

end directional_valuation_sq_bound

theorem directional_valuation_sq_bound (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq i u) < f670928 D (S.w d) u) (h0 : ¬ exists_transformed_value_lt_threshold D S.wei_121 u) (hN : SquareCornerBounds D (S.w d) (mul_eq_map_inv_of_inv_eq i u)) :
    eta_100 (strict_valuation_product_bounds D (S.w d) (S.δ d) (mul_eq_map_inv_of_inv_eq i u)) = eta_100 (arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) := by
  obtain ⟨h_loc_17252, h_le_6587, -⟩ := derivation_change_estimate K F D S d
  have h2 : (2 : F) ≠ 0 := by
    intro h
    apply (two_ne_zero : (2 : K) ≠ 0)
    apply (algebraMap K F).injective
    rw [map_ofNat, map_zero]
    exact h
  have hS0 := hS K F D u hu S.wei_121 S.δ0 q0 h_le_6587 S.mul_vec_projection tan_101
  have key : ∀ (x : Fin 4 → F) (π : Perm (Fin 4)), x = u ∘ π → w_arith.LevelSeven_1.Com_101 D x →
      SquareCornerBounds D (S.w d) x → S.w d (x 3) = n746359 (S.w d) x → o153732 D (S.w d) x ≠ 0 →
      eta_100 (o153732 D (S.w d) x) = eta_100 (f670928 D (S.w d) x) →
      eta_100 (strict_valuation_product_bounds D (S.w d) (S.δ d) x) = eta_100 (arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) := by
    intro x π h_loc_24056 hx h_le_3333 h3 hn hl
    rw [directional_valuation_sq_bound.minor_log_comparison D (S.w d) (S.δ d) x hx h_le_3333 hn hl,
      directional_valuation_sq_bound.corner_product_estimate D (S.w d) (S.δ d) (S.ap d) h2 x hx h_le_3333 h3,
      directional_valuation_sq_bound.directional_log_max K F D S d x hx, ← hS0.2.1 π, ← h_loc_24056, arithmetic_compatibility_of_three_comparisons, dif_neg]
    rw [h_loc_24056]
    exact directional_valuation_sq_bound.not_finite_condition_comp_perm D S.wei_121 u h0 π
  have wed_100 : w_arith.LevelSeven_1.Com_101 D (mul_eq_map_inv_of_inv_eq i u) := directional_valuation_sq_bound.generic_fiberwise_relations_comp_perm hu (Equiv.swap 1 i.succ)
  obtain ⟨hn, hl⟩ := directional_valuation_sq_bound.directional_minor_comparison K F D S d u hu i h0
  obtain ⟨-, -, h31, h_le_5838, h_arg_8254⟩ := directional_valuation_sq_bound.corner_pair_valuations D (S.w d) (mul_eq_map_inv_of_inv_eq i u) wed_100 hN
  rcases h31 with h3 | h1
  · exact key (mul_eq_map_inv_of_inv_eq i u) (Equiv.swap 1 i.succ) rfl wed_100 hN h3 hn hl
  · have h_loc_8438 := directional_valuation_sq_bound.generic_fiberwise_relations_comp_perm wed_100 (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))
    have h_loc_24510 := hS K F D _ wed_100 (S.w d) (S.δ d) (q d) h_loc_17252 (S.ap d) (hq d)
    have h_loc_11474 := hS K F D _ h_loc_8438 (S.w d) (S.δ d) (q d) h_loc_17252 (S.ap d) (hq d)
    have h_lt_376 : strict_valuation_product_bounds D (S.w d) (S.δ d) (mul_eq_map_inv_of_inv_eq i u ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) =
        strict_valuation_product_bounds D (S.w d) (S.δ d) (mul_eq_map_inv_of_inv_eq i u) := by
      rw [← h_loc_11474.2.2 h_le_5838.1, h_loc_24510.2.1, h_loc_24510.2.2 hN.1]
    rw [← h_lt_376]
    refine key _ ((Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)).trans (Equiv.swap 1 i.succ)) rfl h_loc_8438 h_le_5838 ?_
      (by rwa [h_arg_8254]) (by rw [h_arg_8254, directional_valuation_sq_bound.valuation_invariant_perm]; exact hl)
    rw [directional_valuation_sq_bound.valuation_quadruple_perm]
    have h_mem_1640 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
    show S.w d (mul_eq_map_inv_of_inv_eq i u ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3)) = _
    rw [h_mem_1640]
    exact h1

theorem primary_value_eq_fst (x : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [eta_100]

theorem log_value_mul_eq_add {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a * b) = eta_100 a + eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, primary_value_eq_fst, primary_value_eq_fst, primary_value_eq_fst]
  rfl

theorem log_value_monotone {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : eta_100 a ≤ eta_100 b := by
  have hb : b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe] at h
  rw [primary_value_eq_fst, primary_value_eq_fst]
  have h' : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := h
  rcases (Prod.Lex.le_iff).mp h' with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

theorem le_of_log_le_2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h_le_4113 : sum_109 a = 0) (h_loc_25128 : sum_109 b = 0)
    (h : eta_100 a ≤ eta_100 b) : a ≤ b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h_le_4113 h_loc_25128
  rw [primary_value_eq_fst, primary_value_eq_fst] at h
  rw [WithZero.coe_le_coe]
  show Multiplicative.toAdd x ≤ Multiplicative.toAdd y
  rw [Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [h_le_4113, h_loc_25128]⟩

theorem log_value_one : eta_100 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, primary_value_eq_fst]
  rfl

theorem real_coordinate_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  induction n with
  | zero => simp [log_value_one]
  | succ n ih =>
    rw [pow_succ, log_value_mul_eq_add (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem real_projection_inv {a : Γ} (ha : a ≠ 0) : eta_100 a⁻¹ = - eta_100 a := by
  have h := log_value_mul_eq_add ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at h
  have h1 := log_value_one
  linarith

theorem ratio_multiplier_sup {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    eta_100 (max a b) = max (eta_100 a) (eta_100 b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (log_value_monotone ha h)]
  · rw [max_eq_left h, max_eq_left (log_value_monotone hb h)]

theorem log_mul_congr {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ eta_100 a = eta_100 a')
    (h' : (b = 0 ↔ b' = 0) ∧ eta_100 b = eta_100 b') :
    (a * b = 0 ↔ a' * b' = 0) ∧ eta_100 (a * b) = eta_100 (a' * b') := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simp [ha, this]
  by_cases hb : b = 0
  · have : b' = 0 := h'.1.mp hb
    simp [hb, this]
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  have hb' : b' ≠ 0 := fun e => hb (h'.1.mpr e)
  refine ⟨by simp [ha, hb, ha', hb'], ?_⟩
  rw [log_value_mul_eq_add ha hb, log_value_mul_eq_add ha' hb', h.2, h'.2]

theorem log_inv_congr {a a' : Γ} (h : (a = 0 ↔ a' = 0) ∧ eta_100 a = eta_100 a') :
    (a⁻¹ = 0 ↔ a'⁻¹ = 0) ∧ eta_100 a⁻¹ = eta_100 a'⁻¹ := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simp [ha, this]
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  refine ⟨by simp [ha, ha'], ?_⟩
  rw [real_projection_inv ha, real_projection_inv ha', h.2]

theorem log_pow_congr {a a' : Γ} (h : (a = 0 ↔ a' = 0) ∧ eta_100 a = eta_100 a') (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ eta_100 (a ^ n) = eta_100 (a' ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact log_mul_congr ih h

theorem log_max_congr_3 {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ eta_100 a = eta_100 a')
    (h' : (b = 0 ↔ b' = 0) ∧ eta_100 b = eta_100 b') :
    (max a b = 0 ↔ max a' b' = 0) ∧ eta_100 (max a b) = eta_100 (max a' b') := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simpa [ha, this] using h'
  by_cases hb : b = 0
  · have : b' = 0 := h'.1.mp hb
    simpa [hb, this] using h
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  have hb' : b' ≠ 0 := fun e => hb (h'.1.mpr e)
  have hm : max a b ≠ 0 := fun e => ha (le_antisymm (e ▸ le_max_left a b) zero_le)
  have hm' : max a' b' ≠ 0 := fun e => ha' (le_antisymm (e ▸ le_max_left a' b') zero_le)
  refine ⟨by simp [hm, hm'], ?_⟩
  rw [ratio_multiplier_sup ha hb, ratio_multiplier_sup ha' hb', h.2, h'.2]

theorem log_sup_congr_1 {ι : Type} (s : Finset ι) (f f' : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ f' i = 0) ∧ eta_100 (f i) = eta_100 (f' i)) :
    (s.sup f = 0 ↔ s.sup f' = 0) ∧ eta_100 (s.sup f) = eta_100 (s.sup f') := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact log_max_congr_3 (h a) ih

def differential_quotient {F : Type} [Field F] (δ : F → F) (g : F) : F := δ g / (2 * g)

def differential_difference_det {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x y c : F) : F :=
  (differential_quotient δ x - differential_quotient δ c) * (exists_integral_adjoint_separator D y - exists_integral_adjoint_separator D c) -
    (differential_quotient δ y - differential_quotient δ c) * (exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D c)

def weighted_tuple_valuation {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (γ : Γ) : Γ :=
  w (∏ i, u i) * γ ^ 7 / n746359 w u ^ 4

theorem weighted_tuple_valuation_monotone {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    Monotone (weighted_tuple_valuation w u) := by
  intro a b h
  unfold weighted_tuple_valuation
  gcongr
  exact zero_le

theorem factor_eq_cross_difference {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    sec_103 D δ g h = differential_quotient δ g * exists_integral_adjoint_separator D h - differential_quotient δ h * exists_integral_adjoint_separator D g := by
  unfold sec_103 symbol exists_integral_adjoint_separator differential_quotient
  field_simp

theorem log_deriv_div_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x c : F} (hx : x ≠ 0) (hc : c ≠ 0) : exists_integral_adjoint_separator D (x / c) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D c := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem differential_quotient_mul_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (differential_quotient δ (g * h) - differential_quotient δ g - differential_quotient δ h) ≤ 1 := by
  have e : differential_quotient δ (g * h) - differential_quotient δ g - differential_quotient δ h =
      (δ (g * h) - g * δ h - h * δ g) / (2 * (g * h)) := by
    unfold differential_quotient
    field_simp
    ring
  have hm := hδ.mul g h
  simp only [Nat.cast_ofNat] at hm
  rw [e, map_div₀, map_mul, map_mul]
  have hpos : w 2 * (w g * w h) ≠ 0 := by simp [h2, hg, hh]
  rw [div_le_one₀ (zero_lt_iff.mpr hpos)]
  exact hm

theorem valuation_differential_quotient_one {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ)
    (h2 : (2 : F) ≠ 0) : w (differential_quotient δ 1) ≤ 1 := by
  have hm := hδ.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, map_one] at hm
  have e : δ 1 - δ 1 - δ 1 = - δ 1 := by ring
  rw [e, Valuation.map_neg] at hm
  unfold differential_quotient
  rw [mul_one, map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simp [h2]))]
  exact hm

theorem differential_quotient_div_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ)
    (h2 : (2 : F) ≠ 0) {x c : F} (hx : x ≠ 0) (hc : c ≠ 0) :
    w (differential_quotient δ (x / c) - (differential_quotient δ x - differential_quotient δ c)) ≤ 1 := by
  have h1 := differential_quotient_mul_error w δ hδ h2 hx (inv_ne_zero hc)
  have h3 := differential_quotient_mul_error w δ hδ h2 hc (inv_ne_zero hc)
  have h4 := valuation_differential_quotient_one w δ hδ h2
  rw [mul_inv_cancel₀ hc] at h3
  have e : differential_quotient δ (x / c) - (differential_quotient δ x - differential_quotient δ c) =
      (differential_quotient δ (x * c⁻¹) - differential_quotient δ x - differential_quotient δ c⁻¹) -
        (differential_quotient δ 1 - differential_quotient δ c - differential_quotient δ c⁻¹) + differential_quotient δ 1 := by
    rw [div_eq_mul_inv]; ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ h1 h3) h4

theorem automorphy_div_common {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {x y c : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0) :
    w (sec_103 D δ (x / c) (y / c) - differential_difference_det D δ x y c) ≤
      max (w (exists_integral_adjoint_separator D (x / c))) (w (exists_integral_adjoint_separator D (y / c))) := by
  have e : sec_103 D δ (x / c) (y / c) - differential_difference_det D δ x y c =
      (differential_quotient δ (x / c) - (differential_quotient δ x - differential_quotient δ c)) * exists_integral_adjoint_separator D (y / c) -
        (differential_quotient δ (y / c) - (differential_quotient δ y - differential_quotient δ c)) * exists_integral_adjoint_separator D (x / c) := by
    rw [factor_eq_cross_difference D δ h2 (div_ne_zero hx hc) (div_ne_zero hy hc), differential_difference_det,
      log_deriv_div_7 D hx hc, log_deriv_div_7 D hy hc]
    ring
  rw [e]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul]
    refine le_max_of_le_right ?_
    calc _ ≤ 1 * w (exists_integral_adjoint_separator D (y / c)) := mul_le_mul_left (differential_quotient_div_error w δ hδ h2 hx hc) _
      _ = _ := one_mul _
  · rw [map_mul]
    refine le_max_of_le_left ?_
    calc _ ≤ 1 * w (exists_integral_adjoint_separator D (x / c)) := mul_le_mul_left (differential_quotient_div_error w δ hδ h2 hy hc) _
      _ = _ := one_mul _

theorem generic_relations_comp_perm_5 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (σ : Perm (Fin 4)) : w_arith.LevelSeven_1.Com_101 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem max_entry_value_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem derivation_bound_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [max_entry_value_perm]; rfl
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem valuation_le_quadruple_norm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem le_max_trans {a b c e : Γ} (h1 : a ≤ max b e) (h2 : b ≤ max c e) : a ≤ max c e :=
  h1.trans (max_le h2 (le_max_right _ _))

theorem valuation_tuple_le_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) {γ α m e : Γ}
    (h : γ ≤ max α m) (hm : weighted_tuple_valuation w u m ≤ e) :
    weighted_tuple_valuation w u γ ≤ max (weighted_tuple_valuation w u α) e := by
  refine (weighted_tuple_valuation_monotone w u h).trans ?_
  rw [(weighted_tuple_valuation_monotone w u).map_max]
  exact max_le_max le_rfl hm

theorem pair_contribution_le_height {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) {x y : Fin 4} (hxy : x ≠ y) :
    weighted_tuple_valuation w u (w (exists_integral_adjoint_separator D (u x / u y))) ≤ f670928 D w u := by
  have hN : n746359 w u ≠ 0 := fun h => hu 0 ((map_eq_zero w).mp
    (le_antisymm (h ▸ valuation_le_quadruple_norm w u 0) zero_le))
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.2 ⟨hxy.symm, Finset.mem_univ y⟩
  have h_mem_588 : w (∏ i ∈ (Finset.univ.erase x).erase y, u i) ≤ n746359 w u ^ 2 := by
    rw [map_prod]
    have hc : ((Finset.univ.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ x)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => valuation_le_quadruple_norm w u i
  have height_bound_prod : ∏ i, u i = u x * (u y * ∏ i ∈ (Finset.univ.erase x).erase y, u i) := by
    rw [Finset.mul_prod_erase _ u hy, Finset.mul_prod_erase _ u (Finset.mem_univ x)]
  have h4 : n746359 w u ^ 4 = n746359 w u ^ 2 * n746359 w u ^ 2 := by rw [← pow_add]
  calc weighted_tuple_valuation w u (w (exists_integral_adjoint_separator D (u x / u y)))
      ≤ w (u x) * w (u y) * w (exists_integral_adjoint_separator D (u x / u y)) ^ 7 * n746359 w u ^ 2 / (n746359 w u ^ 2 * n746359 w u ^ 2) := by
        unfold weighted_tuple_valuation
        rw [height_bound_prod, map_mul, map_mul, ← h4]
        refine div_le_div_of_nonneg_right ?_ zero_le
        calc w (u x) * (w (u y) * w (∏ i ∈ (Finset.univ.erase x).erase y, u i)) *
              w (exists_integral_adjoint_separator D (u x / u y)) ^ 7
            ≤ w (u x) * (w (u y) * n746359 w u ^ 2) * w (exists_integral_adjoint_separator D (u x / u y)) ^ 7 :=
              mul_le_mul_left (mul_le_mul_right (mul_le_mul_right h_mem_588 _) _) _
          _ = _ := by ac_rfl
    _ = pp D w u x y := by
        rw [mul_div_mul_right _ _ (pow_ne_zero 2 hN)]
        unfold pp
        rw [map_mul, map_mul, map_pow]
    _ ≤ f670928 D w u :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (x, y))

theorem permuted_automorphy_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    jacobian_matrix_identity D w δ (u ∘ σ) =
      weighted_tuple_valuation w u (w (sec_103 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)))) := by
  unfold jacobian_matrix_identity weighted_tuple_valuation
  rw [max_entry_value_perm, map_mul, map_pow]
  have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hp]
  rfl

theorem distinct_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) {x y c : Fin 4} (hxc : x ≠ c) (hyc : y ≠ c) :
    weighted_tuple_valuation w u (w (sec_103 D δ (u x / u c) (u y / u c))) ≤
        max (weighted_tuple_valuation w u (w (differential_difference_det D δ (u x) (u y) (u c)))) (f670928 D w u) ∧
      weighted_tuple_valuation w u (w (differential_difference_det D δ (u x) (u y) (u c))) ≤
        max (weighted_tuple_valuation w u (w (sec_103 D δ (u x / u c) (u y / u c)))) (f670928 D w u) := by
  have h := automorphy_div_common D w δ hδ h2 (hu x) (hu y) (hu c)
  have hm : weighted_tuple_valuation w u (max (w (exists_integral_adjoint_separator D (u x / u c))) (w (exists_integral_adjoint_separator D (u y / u c)))) ≤ f670928 D w u := by
    rw [(weighted_tuple_valuation_monotone w u).map_max]
    exact max_le (pair_contribution_le_height D w u hu hxc) (pair_contribution_le_height D w u hu hyc)
  constructor
  · refine valuation_tuple_le_max w u ?_ hm
    have e : sec_103 D δ (u x / u c) (u y / u c) = differential_difference_det D δ (u x) (u y) (u c) +
        (sec_103 D δ (u x / u c) (u y / u c) - differential_difference_det D δ (u x) (u y) (u c)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le_max le_rfl h)
  · refine valuation_tuple_le_max w u ?_ hm
    have e : differential_difference_det D δ (u x) (u y) (u c) = sec_103 D δ (u x / u c) (u y / u c) -
        (sec_103 D δ (u x / u c) (u y / u c) - differential_difference_det D δ (u x) (u y) (u c)) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le_max le_rfl h)

theorem local_generator_valuation_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hK : LocalGeneratingSystemBounds) (D : Derivation K F F) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u)
    (w : Valuation F Γ) (δ q : F → F) (h_le_2238 : w 2 < 1) (hδ : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q)
    (h2 : (2 : F) ≠ 0) (σ : Perm (Fin 4)) {a e c : Fin 4} (ha : σ 0 = a) (h1 : σ 1 = 0)
    (he : σ 2 = e) (hc : σ 3 = c) (hu0 : w (u 0) = n746359 w u) (huc : w (u c) = n746359 w u) :
    weighted_tuple_valuation w u (w (differential_difference_det D δ (u 0) (u e) (u c))) ≤
      max (weighted_tuple_valuation w u (w (differential_difference_det D δ (u a) (u e) (u c)))) (f670928 D w u) := by
  have hc3 : w ((u ∘ σ) 3) = n746359 w (u ∘ σ) := by
    rw [max_entry_value_perm]
    show w (u (σ 3)) = _
    rw [hc]
    exact huc
  have hk := (hK K F D (u ∘ σ) (generic_relations_comp_perm_5 hu σ) w δ q h_le_2238 hδ hq hc3).1
  simp only [Function.comp_apply, ha, h1, he, hc] at hk
  have eva_108 := hu.ne
  have hac : a ≠ c := by rw [← ha, ← hc]; exact σ.injective.ne (by decide)
  have normalized_weight_parameter_eq : e ≠ c := by rw [← he, ← hc]; exact σ.injective.ne (by decide)
  have h_loc_12695 : (0 : Fin 4) ≠ c := by rw [← h1, ← hc]; exact σ.injective.ne (by decide)
  have hA := automorphy_div_common D w δ hδ h2 (eva_108 0) (eva_108 e) (eva_108 c)
  have hB := automorphy_div_common D w δ hδ h2 (eva_108 a) (eva_108 e) (eva_108 c)
  have e1 : u 0 * differential_difference_det D δ (u 0) (u e) (u c) =
      (u 0 * sec_103 D δ (u 0 / u c) (u e / u c) + u a * sec_103 D δ (u a / u c) (u e / u c)) -
        u a * differential_difference_det D δ (u a) (u e) (u c) -
        u a * (sec_103 D δ (u a / u c) (u e / u c) - differential_difference_det D δ (u a) (u e) (u c)) -
        u 0 * (sec_103 D δ (u 0 / u c) (u e / u c) - differential_difference_det D δ (u 0) (u e) (u c)) := by ring
  have hN : n746359 w u ≠ 0 := by rw [← hu0]; exact (map_ne_zero w).mpr (eva_108 0)
  have parabolic_automorphism_of_scale : w (u a) ≤ n746359 w u := valuation_le_quadruple_norm w u a
  have key : n746359 w u * w (differential_difference_det D δ (u 0) (u e) (u c)) ≤
      n746359 w u * max (w (differential_difference_det D δ (u a) (u e) (u c)))
        (max (max (w (exists_integral_adjoint_separator D (u 0 / u c))) (w (exists_integral_adjoint_separator D (u e / u c)))) (w (exists_integral_adjoint_separator D (u a / u c)))) := by
    rw [← hu0, ← map_mul, e1, hu0]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · refine hk.trans ?_
      rw [map_mul, huc]
      exact mul_le_mul_right (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))) _
    · rw [map_mul]
      exact (mul_le_mul_left parabolic_automorphism_of_scale _).trans (mul_le_mul_right (le_max_left _ _) _)
    · rw [map_mul]
      refine (mul_le_mul_left parabolic_automorphism_of_scale _).trans (mul_le_mul_right ?_ _)
      refine hB.trans (max_le ?_ ?_)
      · exact le_max_of_le_right (le_max_right _ _)
      · exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
    · rw [map_mul, hu0]
      exact mul_le_mul_right (hA.trans (le_max_of_le_right (le_max_left _ _))) _
  have commutator_of_weight_vector := (mul_le_mul_iff_of_pos_left (zero_lt_iff.mpr hN)).mp key
  refine valuation_tuple_le_max w u commutator_of_weight_vector ?_
  rw [(weighted_tuple_valuation_monotone w u).map_max, (weighted_tuple_valuation_monotone w u).map_max]
  exact max_le (max_le (pair_contribution_le_height D w u eva_108 h_loc_12695) (pair_contribution_le_height D w u eva_108 normalized_weight_parameter_eq))
    (pair_contribution_le_height D w u eva_108 hac)

theorem derivation_expression_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x y c : F) : differential_difference_det D δ y c x = differential_difference_det D δ x y c := by
  unfold differential_difference_det; ring

theorem exists_other_max_entry {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (hu0 : w (u 0) = n746359 w u) :
    ∃ c, c ≠ 0 ∧ w (u c) = n746359 w u := by
  by_contra hcon
  push_neg at hcon
  have hlt : ∀ c, c ≠ 0 → w (u c) < n746359 w u :=
    fun c hc => lt_of_le_of_ne (valuation_le_quadruple_norm w u c) (hcon c hc)
  have hs := hu.eq
  rw [Fin.sum_univ_four] at hs
  have e : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hs
  have h' : w (u 0) < n746359 w u := by
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hlt 1 (by decide)) (hlt 2 (by decide)))
      (hlt 3 (by decide))
  exact h'.ne hu0

theorem tuple_weight_bound_of_sum {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) {e : Γ}
    {P X Y Z : F} (h : P = X + Y + Z) (hP : weighted_tuple_valuation w u (w P) ≤ e)
    (hX : weighted_tuple_valuation w u (w X) ≤ e) (hY : weighted_tuple_valuation w u (w Y) ≤ e) :
    weighted_tuple_valuation w u (w Z) ≤ e := by
  have specialize_integer_variables : Z = P - X - Y := by rw [h]; ring
  have hw : w Z ≤ max (max (w P) (w X)) (w Y) := by
    rw [specialize_integer_variables]
    exact (Valuation.map_sub _ _ _).trans (max_le_max (Valuation.map_sub _ _ _) le_rfl)
  refine (weighted_tuple_valuation_monotone w u hw).trans ?_
  rw [(weighted_tuple_valuation_monotone w u).map_max, (weighted_tuple_valuation_monotone w u).map_max]
  exact max_le (max_le hP hX) hY

theorem local_generators_quadratic_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hK : LocalGeneratingSystemBounds) (D : Derivation K F F) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u)
    (w : Valuation F Γ) (δ q : F → F) (h_le_2238 : w 2 < 1) (hδ : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q)
    (h2 : (2 : F) ≠ 0) (hu0 : w (u 0) = n746359 w u) :
    weighted_tuple_valuation w u (w (differential_difference_det D δ (u 0) (u 2) (u 3))) ≤
        max (weighted_tuple_valuation w u (w (differential_difference_det D δ (u 1) (u 2) (u 3)))) (f670928 D w u) ∧
      weighted_tuple_valuation w u (w (differential_difference_det D δ (u 1) (u 0) (u 3))) ≤
        max (weighted_tuple_valuation w u (w (differential_difference_det D δ (u 1) (u 2) (u 3)))) (f670928 D w u) ∧
      weighted_tuple_valuation w u (w (differential_difference_det D δ (u 1) (u 2) (u 0))) ≤
        max (weighted_tuple_valuation w u (w (differential_difference_det D δ (u 1) (u 2) (u 3)))) (f670928 D w u) := by
  have hsum : differential_difference_det D δ (u 1) (u 2) (u 3) = differential_difference_det D δ (u 0) (u 2) (u 3) +
      differential_difference_det D δ (u 1) (u 0) (u 3) + differential_difference_det D δ (u 1) (u 2) (u 0) := by
    unfold differential_difference_det; ring
  have hP : weighted_tuple_valuation w u (w (differential_difference_det D δ (u 1) (u 2) (u 3))) ≤
      max (weighted_tuple_valuation w u (w (differential_difference_det D δ (u 1) (u 2) (u 3)))) (f670928 D w u) :=
    le_max_left _ _
  obtain ⟨c, hc0, huc⟩ := exists_other_max_entry w u hu hu0
  fin_cases c
  · exact absurd rfl hc0
  · have mul_106 := local_generator_valuation_bound hK D u hu w δ q h_le_2238 hδ hq h2
      (Equiv.ofBijective ![2, 0, 3, 1] (by decide)) (a := 2) (e := 3) (c := 1)
      rfl rfl rfl rfl hu0 huc
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := local_generator_valuation_bound hK D u hu w δ q h_le_2238 hδ hq h2
      (Equiv.ofBijective ![3, 0, 2, 1] (by decide)) (a := 3) (e := 2) (c := 1)
      rfl rfl rfl rfl hu0 huc
    have e1 : differential_difference_det D δ (u 0) (u 3) (u 1) = differential_difference_det D δ (u 1) (u 0) (u 3) := by
      unfold differential_difference_det; ring
    have e2 : differential_difference_det D δ (u 2) (u 3) (u 1) = differential_difference_det D δ (u 1) (u 2) (u 3) := by
      unfold differential_difference_det; ring
    have spe_100 : differential_difference_det D δ (u 0) (u 2) (u 1) = - differential_difference_det D δ (u 1) (u 2) (u 0) := by
      unfold differential_difference_det; ring
    have finite_prime_condition_of_max_valuation_diff : differential_difference_det D δ (u 3) (u 2) (u 1) = - differential_difference_det D δ (u 1) (u 2) (u 3) := by
      unfold differential_difference_det; ring
    rw [e1, e2] at mul_106
    rw [spe_100, finite_prime_condition_of_max_valuation_diff] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    simp only [Valuation.map_neg] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    exact ⟨tuple_weight_bound_of_sum w u (by linear_combination hsum) hP mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩
  · have shifted_commutator_sandwich_eq_zero := local_generator_valuation_bound hK D u hu w δ q h_le_2238 hδ hq h2
      (Equiv.ofBijective ![1, 0, 3, 2] (by decide)) (a := 1) (e := 3) (c := 2)
      rfl rfl rfl rfl hu0 huc
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := local_generator_valuation_bound hK D u hu w δ q h_le_2238 hδ hq h2
      (Equiv.ofBijective ![3, 0, 1, 2] (by decide)) (a := 3) (e := 1) (c := 2)
      rfl rfl rfl rfl hu0 huc
    have e1 : differential_difference_det D δ (u 0) (u 3) (u 2) = - differential_difference_det D δ (u 0) (u 2) (u 3) := by
      unfold differential_difference_det; ring
    have e2 : differential_difference_det D δ (u 1) (u 3) (u 2) = - differential_difference_det D δ (u 1) (u 2) (u 3) := by
      unfold differential_difference_det; ring
    have spe_100 : differential_difference_det D δ (u 0) (u 1) (u 2) = differential_difference_det D δ (u 1) (u 2) (u 0) := by
      unfold differential_difference_det; ring
    have finite_prime_condition_of_max_valuation_diff : differential_difference_det D δ (u 3) (u 1) (u 2) = differential_difference_det D δ (u 1) (u 2) (u 3) := by
      unfold differential_difference_det; ring
    rw [e1, e2] at shifted_commutator_sandwich_eq_zero
    rw [spe_100, finite_prime_condition_of_max_valuation_diff] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    simp only [Valuation.map_neg] at shifted_commutator_sandwich_eq_zero
    exact ⟨shifted_commutator_sandwich_eq_zero, tuple_weight_bound_of_sum w u (by linear_combination hsum) hP shifted_commutator_sandwich_eq_zero ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩
  · have shifted_commutator_sandwich_eq_zero := local_generator_valuation_bound hK D u hu w δ q h_le_2238 hδ hq h2
      (Equiv.ofBijective ![1, 0, 2, 3] (by decide)) (a := 1) (e := 2) (c := 3)
      rfl rfl rfl rfl hu0 huc
    have mul_106 := local_generator_valuation_bound hK D u hu w δ q h_le_2238 hδ hq h2
      (Equiv.ofBijective ![2, 0, 1, 3] (by decide)) (a := 2) (e := 1) (c := 3)
      rfl rfl rfl rfl hu0 huc
    have e1 : differential_difference_det D δ (u 0) (u 1) (u 3) = - differential_difference_det D δ (u 1) (u 0) (u 3) := by
      unfold differential_difference_det; ring
    have e2 : differential_difference_det D δ (u 2) (u 1) (u 3) = - differential_difference_det D δ (u 1) (u 2) (u 3) := by
      unfold differential_difference_det; ring
    rw [e1, e2] at mul_106
    simp only [Valuation.map_neg] at mul_106
    exact ⟨shifted_commutator_sandwich_eq_zero, mul_106, tuple_weight_bound_of_sum w u (by linear_combination hsum) hP shifted_commutator_sandwich_eq_zero mul_106⟩

theorem local_generators_dyadic_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (hK : LocalGeneratingSystemBounds) (D : Derivation K F F) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u)
    (w : Valuation F Γ) (δ q : F → F) (h_le_2238 : w 2 < 1) (hδ : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q)
    (h2 : (2 : F) ≠ 0) (hu0 : w (u 0) = n746359 w u) (i : Fin 3) :
    max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) =
      max (f670928 D w u) (jacobian_matrix_identity D w δ (mul_eq_map_inv_of_inv_eq i u)) := by
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := local_generators_quadratic_bound hK D u hu w δ q h_le_2238 hδ hq h2 hu0
  have eva_108 := hu.ne
  set B := weighted_tuple_valuation w u (w (differential_difference_det D δ (u 1) (u 2) (u 3))) with h_arg_4920
  set E := f670928 D w u
  have blo_104 : jacobian_matrix_identity D w δ (mul_eq_map_inv_of_inv_eq i u) ≤ max B E ∧ B ≤ max (jacobian_matrix_identity D w δ (mul_eq_map_inv_of_inv_eq i u)) E := by
    have ht : mul_eq_map_inv_of_inv_eq i u = u ∘ Equiv.swap 1 i.succ := rfl
    rw [ht, permuted_automorphy_bound]
    fin_cases i
    · have e1 : (Equiv.swap (1 : Fin 4) 1) 1 = 1 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 1) 2 = 2 := rfl
      have spe_100 : (Equiv.swap (1 : Fin 4) 1) 3 = 3 := rfl
      show weighted_tuple_valuation w u (w (sec_103 D δ (u ((Equiv.swap (1 : Fin 4) 1) 1) /
          u ((Equiv.swap (1 : Fin 4) 1) 3))
        (u ((Equiv.swap (1 : Fin 4) 1) 2) / u ((Equiv.swap (1 : Fin 4) 1) 3)))) ≤ max B E ∧ _
      rw [e1, e2, spe_100]
      have := distinct_ratio_estimate D w δ hδ h2 u eva_108 (x := 1) (y := 2) (c := 3) (by decide) (by decide)
      exact this
    · have e1 : (Equiv.swap (1 : Fin 4) 2) 1 = 2 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 2) 2 = 1 := rfl
      have spe_100 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := rfl
      show weighted_tuple_valuation w u (w (sec_103 D δ (u ((Equiv.swap (1 : Fin 4) 2) 1) /
          u ((Equiv.swap (1 : Fin 4) 2) 3))
        (u ((Equiv.swap (1 : Fin 4) 2) 2) / u ((Equiv.swap (1 : Fin 4) 2) 3)))) ≤ max B E ∧ _
      rw [e1, e2, spe_100]
      have := distinct_ratio_estimate D w δ hδ h2 u eva_108 (x := 2) (y := 1) (c := 3) (by decide) (by decide)
      have e : differential_difference_det D δ (u 2) (u 1) (u 3) = - differential_difference_det D δ (u 1) (u 2) (u 3) := by
        unfold differential_difference_det; ring
      rw [e, Valuation.map_neg] at this
      exact this
    · have e1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := rfl
      have spe_100 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := rfl
      show weighted_tuple_valuation w u (w (sec_103 D δ (u ((Equiv.swap (1 : Fin 4) 3) 1) /
          u ((Equiv.swap (1 : Fin 4) 3) 3))
        (u ((Equiv.swap (1 : Fin 4) 3) 2) / u ((Equiv.swap (1 : Fin 4) 3) 3)))) ≤ max B E ∧ _
      rw [e1, e2, spe_100]
      have := distinct_ratio_estimate D w δ hδ h2 u eva_108 (x := 3) (y := 2) (c := 1) (by decide) (by decide)
      have e : differential_difference_det D δ (u 3) (u 2) (u 1) = - differential_difference_det D δ (u 1) (u 2) (u 3) := by
        unfold differential_difference_det; ring
      rw [e, Valuation.map_neg] at this
      exact this
  have hT : ∀ k, jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k) ≤ max B E := by
    intro k
    rw [permuted_automorphy_bound]
    fin_cases k
    · have e1 : (Equiv.swap (0 : Fin 4) 0) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 0) 2 = 2 := rfl
      have spe_100 : (Equiv.swap (0 : Fin 4) 0) 3 = 3 := rfl
      show weighted_tuple_valuation w u (w (sec_103 D δ (u ((Equiv.swap (0 : Fin 4) 0) 1) /
          u ((Equiv.swap (0 : Fin 4) 0) 3))
        (u ((Equiv.swap (0 : Fin 4) 0) 2) / u ((Equiv.swap (0 : Fin 4) 0) 3)))) ≤ max B E
      rw [e1, e2, spe_100]
      exact (distinct_ratio_estimate D w δ hδ h2 u eva_108 (x := 1) (y := 2) (c := 3) (by decide) (by decide)).1
    · have e1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := rfl
      have spe_100 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := rfl
      show weighted_tuple_valuation w u (w (sec_103 D δ (u ((Equiv.swap (0 : Fin 4) 1) 1) /
          u ((Equiv.swap (0 : Fin 4) 1) 3))
        (u ((Equiv.swap (0 : Fin 4) 1) 2) / u ((Equiv.swap (0 : Fin 4) 1) 3)))) ≤ max B E
      rw [e1, e2, spe_100]
      exact le_max_trans
        (distinct_ratio_estimate D w δ hδ h2 u eva_108 (x := 0) (y := 2) (c := 3) (by decide) (by decide)).1 p1
    · have e1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := rfl
      have spe_100 : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := rfl
      show weighted_tuple_valuation w u (w (sec_103 D δ (u ((Equiv.swap (0 : Fin 4) 2) 1) /
          u ((Equiv.swap (0 : Fin 4) 2) 3))
        (u ((Equiv.swap (0 : Fin 4) 2) 2) / u ((Equiv.swap (0 : Fin 4) 2) 3)))) ≤ max B E
      rw [e1, e2, spe_100]
      exact le_max_trans
        (distinct_ratio_estimate D w δ hδ h2 u eva_108 (x := 1) (y := 0) (c := 3) (by decide) (by decide)).1 p2
    · have e1 : (Equiv.swap (0 : Fin 4) 3) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 3) 2 = 2 := rfl
      have spe_100 : (Equiv.swap (0 : Fin 4) 3) 3 = 0 := rfl
      show weighted_tuple_valuation w u (w (sec_103 D δ (u ((Equiv.swap (0 : Fin 4) 3) 1) /
          u ((Equiv.swap (0 : Fin 4) 3) 3))
        (u ((Equiv.swap (0 : Fin 4) 3) 2) / u ((Equiv.swap (0 : Fin 4) 3) 3)))) ≤ max B E
      rw [e1, e2, spe_100]
      exact le_max_trans
        (distinct_ratio_estimate D w δ hδ h2 u eva_108 (x := 1) (y := 2) (c := 0) (by decide) (by decide)).1 projection_eq_of_bracket_eq_zero
  have adj_101 : B ≤ max (jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 0)) E := by
    rw [permuted_automorphy_bound]
    have e1 : (Equiv.swap (0 : Fin 4) 0) 1 = 1 := rfl
    have e2 : (Equiv.swap (0 : Fin 4) 0) 2 = 2 := rfl
    have spe_100 : (Equiv.swap (0 : Fin 4) 0) 3 = 3 := rfl
    show B ≤ max (weighted_tuple_valuation w u (w (sec_103 D δ (u ((Equiv.swap (0 : Fin 4) 0) 1) /
        u ((Equiv.swap (0 : Fin 4) 0) 3))
      (u ((Equiv.swap (0 : Fin 4) 0) 2) / u ((Equiv.swap (0 : Fin 4) 0) 3))))) E
    rw [e1, e2, spe_100]
    exact (distinct_ratio_estimate D w δ hδ h2 u eva_108 (x := 1) (y := 2) (c := 3) (by decide) (by decide)).2
  apply le_antisymm
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    rw [max_comm]
    exact le_max_trans (hT k) blo_104.2
  · refine max_le (le_max_left _ _) ?_
    have h1 := le_max_trans blo_104.1 adj_101
    refine h1.trans (max_le ?_ (le_max_left _ _))
    exact le_max_of_le_right (Finset.le_sup (f := fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k))
      (Finset.mem_univ 0))

theorem log_div_congr_1 {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ eta_100 a = eta_100 a')
    (h' : (b = 0 ↔ b' = 0) ∧ eta_100 b = eta_100 b') :
    (a / b = 0 ↔ a' / b' = 0) ∧ eta_100 (a / b) = eta_100 (a' / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact log_mul_congr h (log_inv_congr h')

theorem coarsened_log_value_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : F) :
    (S.w d g = 0 ↔ S.wei_121 g = 0) ∧ eta_100 (S.w d g) = eta_100 (S.wei_121 g) :=
  ⟨by simp only [map_eq_zero], S.size d g⟩

theorem log_directional_derivation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (u : Fin 4 → F) :
    ((f670928 D (S.w d) u = 0 ↔ f670928 D S.wei_121 u = 0) ∧ eta_100 (f670928 D (S.w d) u) = eta_100 (f670928 D S.wei_121 u)) ∧
      ((o153732 D (S.w d) u = 0 ↔ o153732 D S.wei_121 u = 0) ∧ eta_100 (o153732 D (S.w d) u) = eta_100 (o153732 D S.wei_121 u)) := by
  have hA : (n746359 (S.w d) u = 0 ↔ n746359 S.wei_121 u = 0) ∧ eta_100 (n746359 (S.w d) u) = eta_100 (n746359 S.wei_121 u) :=
    log_sup_congr_1 _ _ _ fun i => coarsened_log_value_eq S d (u i)
  have hp : ∀ i j, (pp D (S.w d) u i j = 0 ↔ pp D S.wei_121 u i j = 0) ∧
      eta_100 (pp D (S.w d) u i j) = eta_100 (pp D S.wei_121 u i j) := by
    intro i j
    unfold pp
    exact log_div_congr_1 (coarsened_log_value_eq S d _) (log_pow_congr hA 2)
  unfold f670928 o153732
  exact ⟨log_sup_congr_1 _ _ _ fun c => hp c.1 c.2, log_max_congr_3 (hp 0 1) (hp 2 3)⟩

theorem paired_height_le_derivative_height {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) : o153732 D w u ≤ f670928 D w u := by
  unfold o153732
  exact max_le
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 1)))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (2, 3)))

theorem generic_derivation_bound_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) : f670928 D w u ≠ 0 := by
  obtain ⟨a, b, hab⟩ := hu.mat_109
  have eva_108 := hu.ne
  have hN : n746359 w u ≠ 0 := fun h => eva_108 0 ((map_eq_zero w).mp
    (le_antisymm (h ▸ valuation_le_quadruple_norm w u 0) zero_le))
  intro h
  have hle : pp D w u a b ≤ f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (a, b))
  rw [h] at hle
  have h0 : pp D w u a b = 0 := le_antisymm hle zero_le
  unfold pp at h0
  rcases div_eq_zero_iff.mp h0 with h1 | h1
  · rw [map_eq_zero] at h1
    have hom : exists_integral_adjoint_separator D (u a / u b) ≠ 0 := div_ne_zero hab (div_ne_zero (eva_108 a) (eva_108 b))
    exact mul_ne_zero (mul_ne_zero (eva_108 a) (eva_108 b)) (pow_ne_zero 7 hom) h1
  · exact pow_ne_zero 2 hN h1

theorem parametric_directional_estimate (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq i u) < f670928 D (S.w d) u) (h0 : ¬ exists_transformed_value_lt_threshold D S.wei_121 u) (hN : ¬ SquareCornerBounds D (S.w d) (mul_eq_map_inv_of_inv_eq i u))
    (hd : S.w d (mul_eq_map_inv_of_inv_eq i u 0) = n746359 (S.w d) (mul_eq_map_inv_of_inv_eq i u)) :
    eta_100 (strict_valuation_product_bounds D (S.w d) (S.δ d) (mul_eq_map_inv_of_inv_eq i u)) = eta_100 (arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) := by
  classical
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hK : LocalGeneratingSystemBounds := hA.2.2.1
  have eva_108 := hu.ne
  have h_lt_1120 : S.wei_121 2 < 1 := by simpa using S.small
  have height_cons_one_le_sum : mul_eq_map_inv_of_inv_eq i u 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have h_loc_20734 : ∀ w : Valuation F Γ, f670928 D w (mul_eq_map_inv_of_inv_eq i u) = f670928 D w u :=
    fun w => derivation_bound_comp_perm D w u _
  have h_loc_14972 : ∀ w : Valuation F Γ, n746359 w (mul_eq_map_inv_of_inv_eq i u) = n746359 w u := fun w => max_entry_value_perm w u _
  have hd' : S.w d (u 0) = n746359 (S.w d) u := by rw [← h_loc_14972, ← hd, height_cons_one_le_sum]
  have hu0 : S.wei_121 (u 0) = n746359 S.wei_121 u := by
    apply le_antisymm (valuation_le_quadruple_norm _ u 0)
    refine Finset.sup_le fun j _ => ?_
    have hj : S.w d (u j) ≤ S.w d (u 0) := (valuation_le_quadruple_norm _ u j).trans hd'.ge
    have hl := log_value_monotone ((_root_.map_ne_zero _).mpr (eva_108 j)) hj
    rw [S.size, S.size] at hl
    exact le_of_log_le_2 ((_root_.map_ne_zero _).mpr (eva_108 j))
      ((_root_.map_ne_zero _).mpr (eva_108 0))
      (S.sum_compl_eq_zero_1 _) (S.sum_compl_eq_zero_1 _) hl
  have hP := local_generators_dyadic_estimate hK D u hu S.wei_121 S.δ0 q0 h_lt_1120 S.mul_vec_projection tan_101 h2 hu0 i
  have h_loc_4634 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u =
      max (f670928 D S.wei_121 (mul_eq_map_inv_of_inv_eq i u)) (jacobian_matrix_identity D S.wei_121 S.δ0 (mul_eq_map_inv_of_inv_eq i u)) ^ 14 := by
    unfold arithmetic_compatibility_of_three_comparisons
    rw [dif_neg h0, hP, h_loc_20734]
  have intermediate_field_valuation_condition_holds_3 : w_arith.LevelSeven_1.Com_101 D (mul_eq_map_inv_of_inv_eq i u) := generic_relations_comp_perm_5 hu _
  have h_loc_1940 : f670928 D S.wei_121 (mul_eq_map_inv_of_inv_eq i u) ≠ 0 := generic_derivation_bound_ne_zero D S.wei_121 _ intermediate_field_valuation_condition_holds_3
  have h_loc_4778 : o153732 D S.wei_121 (mul_eq_map_inv_of_inv_eq i u) = f670928 D S.wei_121 (mul_eq_map_inv_of_inv_eq i u) := by
    refine le_antisymm (paired_height_le_derivative_height D _ _) ?_
    rw [h_loc_20734]
    exact not_lt.mp fun h => h0 ⟨i, h⟩
  obtain ⟨h_loc_18923, hNe⟩ := log_directional_derivation_bound D S d (mul_eq_map_inv_of_inv_eq i u)
  have h_le_3797 : f670928 D (S.w d) (mul_eq_map_inv_of_inv_eq i u) ≠ 0 := fun h => h_loc_1940 (h_loc_18923.1.mp h)
  have h_loc_1758 : o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq i u) ≠ 0 := fun h => h_loc_1940 (h_loc_4778 ▸ hNe.1.mp h)
  have h_loc_2676 : eta_100 (o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq i u)) = eta_100 (f670928 D (S.w d) (mul_eq_map_inv_of_inv_eq i u)) := by
    rw [hNe.2, h_loc_18923.2, h_loc_4778]
  have hC := directional_root_relation K F D S d (mul_eq_map_inv_of_inv_eq i u)
  have hjs : valuation_threshold_1 D (S.w d) (S.δ d) (mul_eq_map_inv_of_inv_eq i u) = jacobian_matrix_identity D (S.w d) (S.δ d) (mul_eq_map_inv_of_inv_eq i u) := by
    unfold valuation_threshold_1
    rw [if_neg hN, if_pos hd]
  set v := mul_eq_map_inv_of_inv_eq i u with h_arg_12360
  set E := f670928 D (S.w d) v with h_loc_18443
  set J := jacobian_matrix_identity D (S.w d) (S.δ d) v with h_loc_2352
  set M := max E J with h_arg_5284
  set s := scaled_from_cols_weight_le (S.w d) v with h_arg_579
  have h_loc_15339 : n746359 (S.w d) v ≠ 0 := by
    rw [h_loc_14972, ← hd']; exact (_root_.map_ne_zero _).mpr (eva_108 0)
  have hs1 : s ≤ 1 := by
    rw [h_arg_579, scaled_from_cols_weight_le, div_le_one₀ (zero_lt_iff.mpr h_loc_15339)]
    exact min_le_left _ _ |>.trans (max_le (valuation_le_quadruple_norm _ v 0) (valuation_le_quadruple_norm _ v 1))
  have hs0 : s ≠ 0 := by
    rw [h_arg_579, scaled_from_cols_weight_le]
    refine div_ne_zero ?_ h_loc_15339
    refine ne_of_gt (lt_min ?_ ?_)
    · exact lt_max_of_lt_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (intermediate_field_valuation_condition_holds_3.ne 0)))
    · exact lt_max_of_lt_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (intermediate_field_valuation_condition_holds_3.ne 2)))
  have hx : S.w d (v 0 + v 1) / n746359 (S.w d) v ≤ s := by
    rw [h_arg_579, scaled_from_cols_weight_le]
    refine div_le_div_of_nonneg_right (le_min (Valuation.map_add _ _ _) ?_) zero_le
    have hs := intermediate_field_valuation_condition_holds_3.eq
    rw [Fin.sum_univ_four] at hs
    have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add _ _ _
  have h_le_7173 : E ≤ M := le_max_left _ _
  have h_loc_2800 : J ≤ M := le_max_right _ _
  have height_linear_forms_le : strict_valuation_product_bounds D (S.w d) (S.δ d) v ≤ M ^ 14 := by
    unfold strict_valuation_product_bounds
    rw [hjs]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · calc (f670928 D (S.w d) v * o153732 D (S.w d) v) ^ 7 ≤ (M * M) ^ 7 :=
            pow_le_pow_left' (mul_le_mul' h_le_7173 ((paired_height_le_derivative_height D _ v).trans h_le_7173)) 7
        _ = M ^ 14 := by rw [← pow_two, ← pow_mul]
    · have h1 : (S.w d (v 0 + v 1) / n746359 (S.w d) v) ^ 7 ≤ s ^ 5 := by
        calc (S.w d (v 0 + v 1) / n746359 (S.w d) v) ^ 7 ≤ s ^ 7 := pow_le_pow_left' hx 7
          _ = s ^ 5 * s ^ 2 := by rw [← pow_add]
          _ ≤ s ^ 5 := mul_le_of_le_one_right' (pow_le_one' hs1 2)
      have h2' : (S.w d (v 0 + v 1) / n746359 (S.w d) v) ^ 7 * E ^ 2 / s ^ 5 ≤ M ^ 2 := by
        rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 5 hs0)), mul_comm (M ^ 2)]
        exact mul_le_mul' h1 (pow_le_pow_left' h_le_7173 2)
      calc ((S.w d (v 0 + v 1) / n746359 (S.w d) v) ^ 7 * f670928 D (S.w d) v ^ 2 / s ^ 5) ^ 7
          ≤ (M ^ 2) ^ 7 := pow_le_pow_left' h2' 7
        _ = M ^ 14 := by rw [← pow_mul]
    · calc (s * f670928 D (S.w d) v) ^ 6 * J ^ 8 ≤ M ^ 6 * M ^ 8 :=
            mul_le_mul' (pow_le_pow_left' ((mul_le_of_le_one_left' hs1).trans h_le_7173) 6)
              (pow_le_pow_left' h_loc_2800 8)
        _ = M ^ 14 := by rw [← pow_add]
    · exact pow_le_pow_left' h_loc_2800 14
  have h_loc_20768 : (E * o153732 D (S.w d) v) ^ 7 ≤ strict_valuation_product_bounds D (S.w d) (S.δ d) v := by
    unfold strict_valuation_product_bounds
    exact le_max_of_le_left (le_max_left _ _)
  have h_lt_1020 : J ^ 14 ≤ strict_valuation_product_bounds D (S.w d) (S.δ d) v := by
    unfold strict_valuation_product_bounds
    rw [hjs]
    exact le_max_of_le_right (le_max_right _ _)
  have h_loc_13491 : E * o153732 D (S.w d) v ≠ 0 := mul_ne_zero h_le_3797 h_loc_1758
  have h_loc_8439 : strict_valuation_product_bounds D (S.w d) (S.δ d) v ≠ 0 := fun h =>
    pow_ne_zero 7 h_loc_13491 (le_antisymm (h ▸ h_loc_20768) zero_le)
  have first_period_eq : M ≠ 0 := fun h => h_le_3797 (le_antisymm (h ▸ h_le_7173) zero_le)
  have h_le_6248 : eta_100 (strict_valuation_product_bounds D (S.w d) (S.δ d) v) = 14 * eta_100 M := by
    have hu1 := log_value_monotone h_loc_8439 height_linear_forms_le
    have level_ne_one := log_value_monotone (pow_ne_zero 7 h_loc_13491) h_loc_20768
    rw [real_coordinate_pow first_period_eq] at hu1
    rw [real_coordinate_pow h_loc_13491, log_value_mul_eq_add h_le_3797 h_loc_1758, h_loc_2676] at level_ne_one
    push_cast at hu1 level_ne_one
    by_cases blo_104 : J = 0
    · have h_le_5382 : M = E := by rw [h_arg_5284, blo_104]; exact max_eq_left zero_le
      rw [h_le_5382] at hu1 ⊢
      linarith
    · have exc_100 := log_value_monotone (pow_ne_zero 14 blo_104) h_lt_1020
      rw [real_coordinate_pow blo_104] at exc_100
      push_cast at exc_100
      rw [h_arg_5284, ratio_multiplier_sup h_le_3797 blo_104] at hu1 ⊢
      rcases le_total (eta_100 E) (eta_100 J) with h | h
      · rw [max_eq_right h] at hu1 ⊢; linarith
      · rw [max_eq_left h] at hu1 ⊢; linarith
  have h_le_7479 : max (f670928 D S.wei_121 v) (jacobian_matrix_identity D S.wei_121 S.δ0 v) ≠ 0 := fun h =>
    h_loc_1940 (le_antisymm (h ▸ le_max_left _ _) zero_le)
  rw [h_le_6248, h_loc_4634, real_coordinate_pow h_le_7479, ← hC]
  push_cast
  ring


def real_valuation_weight (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def valuation_group_transform (γ : Γ) : Γ := if γ = 0 then 0 else real_valuation_weight (eta_100 γ)

theorem real_coordinate_coe_1 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [eta_100]

theorem order_eq_neg_snd_1 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    sum_109 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [sum_109]

theorem real_coordinate_lift_1 (r : ℝ) : eta_100 (real_valuation_weight r) = r := by
  simp [real_valuation_weight, real_coordinate_coe_1]

theorem real_lift_ne_zero (r : ℝ) : real_valuation_weight r ≠ 0 := by
  simp [real_valuation_weight]

theorem real_lift_add (r s : ℝ) :
    real_valuation_weight (r + s) = real_valuation_weight r * real_valuation_weight s := by
  simp only [real_valuation_weight, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2

theorem real_lift_mono {r s : ℝ} (h : r ≤ s) : real_valuation_weight r ≤ real_valuation_weight s := by
  simp only [real_valuation_weight, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases h.lt_or_eq with h | h
  · exact (Prod.Lex.lt_iff.2 (Or.inl (by simpa using h))).le
  · subst h; exact le_rfl

theorem real_projection_mul {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a * b) = eta_100 a + eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [real_coordinate_coe_1, toAdd_mul]
  rfl

theorem log_mono_of_le {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : eta_100 a ≤ eta_100 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [real_coordinate_coe_1]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.1 h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem eq_lift_of_order_zero {a : Γ} (ha : a ≠ 0) (h0 : sum_109 a = 0) : a = real_valuation_weight (eta_100 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [order_eq_neg_snd_1] at h0
  simp only [real_valuation_weight, real_coordinate_coe_1, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  simp only [toAdd_ofAdd, ofLex_toLex]
  ext
  · rfl
  · simp; omega

theorem valuation_group_transform_zero : valuation_group_transform 0 = 0 := by simp [valuation_group_transform]

theorem valuation_transform_eq {a : Γ} (ha : a ≠ 0) : valuation_group_transform a = real_valuation_weight (eta_100 a) := by
  simp [valuation_group_transform, ha]

theorem log_transform (a : Γ) : eta_100 (valuation_group_transform a) = eta_100 a := by
  by_cases ha : a = 0
  · simp [ha, valuation_group_transform_zero]
  · rw [valuation_transform_eq ha, real_coordinate_lift_1]

theorem transform_of_order_zero {a : Γ} (h0 : sum_109 a = 0) : valuation_group_transform a = a := by
  by_cases ha : a = 0
  · simp [ha, valuation_group_transform_zero]
  · rw [valuation_transform_eq ha, ← eq_lift_of_order_zero ha h0]

def lex_value_transform : Γ →*₀ Γ where
  toFun := valuation_group_transform
  map_zero' := valuation_group_transform_zero
  map_one' := by
    rw [valuation_transform_eq one_ne_zero]
    have : eta_100 (1 : Γ) = 0 := by
      have h := real_projection_mul (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
      rw [one_mul] at h; linarith
    rw [this]; rfl
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha, valuation_group_transform_zero]
    by_cases hb : b = 0
    · simp [hb, valuation_group_transform_zero]
    rw [valuation_transform_eq ha, valuation_transform_eq hb, valuation_transform_eq (mul_ne_zero ha hb),
      real_projection_mul ha hb, real_lift_add]

theorem valuation_map_eq_transform (a : Γ) : lex_value_transform a = valuation_group_transform a := rfl

theorem monotone_value_transform : Monotone valuation_group_transform := by
  intro a b h
  by_cases ha : a = 0
  · simp [ha, valuation_group_transform_zero]
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  rw [valuation_transform_eq ha, valuation_transform_eq hb]
  exact real_lift_mono (log_mono_of_le ha h)

theorem value_transform_max (a b : Γ) :
    valuation_group_transform (max a b) = max (valuation_group_transform a) (valuation_group_transform b) :=
  monotone_value_transform.map_max

theorem transform_min (a b : Γ) :
    valuation_group_transform (min a b) = min (valuation_group_transform a) (valuation_group_transform b) :=
  monotone_value_transform.map_min

theorem value_transform_div (a b : Γ) :
    valuation_group_transform (a / b) = valuation_group_transform a / valuation_group_transform b :=
  map_div₀ lex_value_transform a b

theorem transform_mul (a b : Γ) :
    valuation_group_transform (a * b) = valuation_group_transform a * valuation_group_transform b :=
  map_mul lex_value_transform a b

theorem valuation_transform_pow (a : Γ) (n : ℕ) : valuation_group_transform (a ^ n) = valuation_group_transform a ^ n :=
  map_pow lex_value_transform a n

theorem valuation_transform_sup {ι : Type} (s : Finset ι) (f : ι → Γ) :
    valuation_group_transform (s.sup f) = s.sup fun i => valuation_group_transform (f i) :=
  Finset.apply_sup_eq_sup_comp_of_linearOrder _ monotone_value_transform (by
    show valuation_group_transform ⊥ = ⊥
    exact valuation_group_transform_zero)

theorem transform_eq_of_log_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : eta_100 a = eta_100 b) :
    valuation_group_transform a = valuation_group_transform b := by
  rw [valuation_transform_eq ha, valuation_transform_eq hb, h]

theorem transform_direction {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : F) : valuation_group_transform (S.w d g) = S.wei_121 g := by
  by_cases hg : g = 0
  · simp [hg, valuation_group_transform_zero]
  have h1 : S.w d g ≠ 0 := by simpa using hg
  have h2 : S.wei_121 g ≠ 0 := by simpa using hg
  rw [valuation_transform_eq h1, S.size d g, ← eq_lift_of_order_zero h2 (S.sum_compl_eq_zero_1 g)]

theorem transform_base_1 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (g : F) : valuation_group_transform (S.wei_121 g) = S.wei_121 g :=
  transform_of_order_zero (S.sum_compl_eq_zero_1 g)

theorem value_transform_four_max {F : Type} [Field F] {w' w : Valuation F Γ}
    (hw : ∀ g, valuation_group_transform (w' g) = w g) (v : Fin 4 → F) : valuation_group_transform (n746359 w' v) = n746359 w v := by
  unfold n746359; rw [valuation_transform_sup]; simp only [hw]

theorem valuation_transform_minor {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, valuation_group_transform (w' g) = w g) (v : Fin 4 → F) (i j : Fin 4) :
    valuation_group_transform (pp D w' v i j) = pp D w v i j := by
  unfold pp; rw [value_transform_div, valuation_transform_pow, hw, value_transform_four_max hw]

theorem value_transform_differential_height {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, valuation_group_transform (w' g) = w g) (v : Fin 4 → F) :
    valuation_group_transform (f670928 D w' v) = f670928 D w v := by
  unfold f670928; rw [valuation_transform_sup]; simp only [valuation_transform_minor D hw]

theorem valuation_transform_paired_height {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, valuation_group_transform (w' g) = w g) (v : Fin 4 → F) :
    valuation_group_transform (o153732 D w' v) = o153732 D w v := by
  unfold o153732; rw [value_transform_max, valuation_transform_minor D hw, valuation_transform_minor D hw]

theorem transform_height {F : Type} [Field F] {w' w : Valuation F Γ}
    (hw : ∀ g, valuation_group_transform (w' g) = w g) (v : Fin 4 → F) : valuation_group_transform (scaled_from_cols_weight_le w' v) = scaled_from_cols_weight_le w v := by
  unfold scaled_from_cols_weight_le
  rw [value_transform_div, transform_min, value_transform_max, value_transform_max,
    value_transform_four_max hw]
  simp only [hw]

theorem transform_jacobian {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, valuation_group_transform (w' g) = w g) (δ : F → F) (v : Fin 4 → F) :
    valuation_group_transform (jacobian_matrix_identity D w' δ v) = jacobian_matrix_identity D w δ v := by
  unfold jacobian_matrix_identity; rw [value_transform_div, valuation_transform_pow, hw, value_transform_four_max hw]

theorem transform_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, valuation_group_transform (w' g) = w g) (δ : F → F) (v : Fin 4 → F) :
    valuation_group_transform (strict_valuation_product_bounds D w' δ v) = max (max ((f670928 D w v * o153732 D w v) ^ 7)
      (((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / scaled_from_cols_weight_le w v ^ 5) ^ 7))
      (max ((scaled_from_cols_weight_le w v * f670928 D w v) ^ 6 * valuation_group_transform (valuation_threshold_1 D w' δ v) ^ 8)
        (valuation_group_transform (valuation_threshold_1 D w' δ v) ^ 14)) := by
  unfold strict_valuation_product_bounds
  simp only [value_transform_max, valuation_transform_pow, transform_mul, value_transform_div,
    value_transform_differential_height D hw, valuation_transform_paired_height D hw, transform_height hw, value_transform_four_max hw, hw]

theorem mul_le_mul_left_1 {a b c : Γ} (h : b ≤ c) : a * b ≤ a * c := by gcongr

theorem mul_le_mul_right_1 {a b c : Γ} (h : b ≤ c) : b * a ≤ c * a := by gcongr

theorem integral_adjoint_separator_div_eq_sub_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

def binary_differential_factor {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (x y : F) : F := δ x / x * (D y / y) - δ y / y * (D x / x)

def ternary_differential_factor {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (x y z : F) : F :=
  (binary_differential_factor D δ x y + binary_differential_factor D δ y z + binary_differential_factor D δ z x) / 2

theorem delta_div_leibniz_error {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : WeightedFiberEstimate 2 w δ) {x z : F} (hz : z ≠ 0) :
    w (δ x - x / z * δ z - z * δ (x / z)) ≤ w 2 * w x := by
  have h := ha.mul (x / z) z
  rw [div_mul_cancel₀ x hz, ← map_mul, div_mul_cancel₀ x hz, Nat.cast_ofNat] at h
  exact h

theorem valuation_factor_div_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ha : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {x y z : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (sec_103 D δ (x / z) (y / z) - ternary_differential_factor D δ x y z) ≤
      max (w (exists_integral_adjoint_separator D (x / z))) (w (exists_integral_adjoint_separator D (y / z))) := by
  set ex := δ x - x / z * δ z - z * δ (x / z) with hex
  set specialize_coefficients := δ y - y / z * δ z - z * δ (y / z) with h_loc_17223
  have key : sec_103 D δ (x / z) (y / z) - ternary_differential_factor D δ x y z =
      (specialize_coefficients / y * exists_integral_adjoint_separator D (x / z) - ex / x * exists_integral_adjoint_separator D (y / z)) / 2 := by
    rw [integral_adjoint_separator_div_eq_sub_1 D hx hz, integral_adjoint_separator_div_eq_sub_1 D hy hz, hex, h_loc_17223]
    unfold sec_103 symbol ternary_differential_factor binary_differential_factor exists_integral_adjoint_separator
    rw [Derivation.leibniz_div, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
    ring
  have exists_norm_reduction : w 2 ≠ 0 := by simpa using h2
  have uniform_arithmetic_bounds : w (ex / x) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 (by simpa using hx))]; exact delta_div_leibniz_error ha hz
  have h_loc_18709 : w (specialize_coefficients / y) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 (by simpa using hy))]; exact delta_div_leibniz_error ha hz
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_norm_reduction)]
  refine (Valuation.map_sub _ _ _).trans ?_
  rw [map_mul, map_mul]
  refine max_le ?_ ?_
  · calc w (specialize_coefficients / y) * w (exists_integral_adjoint_separator D (x / z)) ≤ w 2 * w (exists_integral_adjoint_separator D (x / z)) := mul_le_mul_right_1 h_loc_18709
      _ ≤ max (w (exists_integral_adjoint_separator D (x / z))) (w (exists_integral_adjoint_separator D (y / z))) * w 2 := by
        rw [mul_comm]; exact mul_le_mul_right_1 (le_max_left _ _)
  · calc w (ex / x) * w (exists_integral_adjoint_separator D (y / z)) ≤ w 2 * w (exists_integral_adjoint_separator D (y / z)) := mul_le_mul_right_1 uniform_arithmetic_bounds
      _ ≤ max (w (exists_integral_adjoint_separator D (x / z))) (w (exists_integral_adjoint_separator D (y / z))) * w 2 := by
        rw [mul_comm]; exact mul_le_mul_right_1 (le_max_right _ _)

theorem delta_zero_of_estimate {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : WeightedFiberEstimate 2 w δ) : δ 0 = 0 := by
  have h := ha.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at h
  simpa using h

theorem valuation_delta_sum_four {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : WeightedFiberEstimate 2 w δ) (a0 a1 a2 a3 : F) (hs : a0 + a1 + a2 + a3 = 0) (N : Γ)
    (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2 : w a2 ≤ N) (h3 : w a3 ≤ N) :
    w (δ a0 + δ a1 + δ a2 + δ a3) ≤ w 2 * N := by
  have e1 := ha.add a0 a1
  have e2 := ha.add (a0 + a1) a2
  have spe_100 := ha.add (a0 + a1 + a2) a3
  rw [hs, delta_zero_of_estimate ha] at spe_100
  have s1 : w (a0 + a1) ≤ N := Valuation.map_add_le _ h0 h1
  have s2 : w (a0 + a1 + a2) ≤ N := Valuation.map_add_le _ s1 h2
  have evr_100 : w (δ (a0 + a1) - δ a0 - δ a1) ≤ w 2 * N := e1.trans (mul_le_mul_left_1 (max_le h0 h1))
  have blm_100 : w (δ (a0 + a1 + a2) - δ (a0 + a1) - δ a2) ≤ w 2 * N :=
    e2.trans (mul_le_mul_left_1 (max_le s1 h2))
  have def_100 : w (0 - δ (a0 + a1 + a2) - δ a3) ≤ w 2 * N := spe_100.trans (mul_le_mul_left_1 (max_le s2 h3))
  have : δ a0 + δ a1 + δ a2 + δ a3 = -((0 - δ (a0 + a1 + a2) - δ a3) +
      (δ (a0 + a1 + a2) - δ (a0 + a1) - δ a2) + (δ (a0 + a1) - δ a0 - δ a1)) := by ring
  rw [this, Valuation.map_neg]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ def_100 blm_100) evr_100

def three_index_expression {F : Type} [Field F] (e o : Fin 4 → F) (p q r : Fin 4) : F :=
  ((e p * o q - e q * o p) + (e q * o r - e r * o q) + (e r * o p - e p * o r)) / 2

theorem symbol_eq_three_index_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (p q r : Fin 4) :
    ternary_differential_factor D δ (a p) (a q) (a r) =
      three_index_expression (fun i => δ (a i) / a i) (fun i => D (a i) / a i) p q r := rfl

theorem weighted_sum_four_identity {F : Type} [Field F] (a e o : Fin 4 → F)
    (hS : a 0 + a 1 + a 2 + a 3 = 0) (hO : a 0 * o 0 + a 1 * o 1 + a 2 * o 2 + a 3 * o 3 = 0) :
    let s := a 0 * e 0 + a 1 * e 1 + a 2 * e 2 + a 3 * e 3
    let T := three_index_expression e o
    a 0 * T 0 2 3 + a 1 * T 1 2 3 = s * (o 2 - o 3) / 2 ∧
    a 0 * T 1 0 3 + a 2 * T 1 2 3 = s * (o 3 - o 1) / 2 ∧
    a 2 * T 0 2 3 - a 1 * T 1 0 3 = s * (o 3 - o 0) / 2 ∧
    a 3 * T 0 2 3 - a 1 * T 1 2 0 = s * (o 0 - o 2) / 2 ∧
    a 3 * T 1 0 3 - a 2 * T 1 2 0 = s * (o 1 - o 0) / 2 := by
  intro s T
  simp only [s, T, three_index_expression]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (e 2 * o 3 - e 3 * o 2) / 2 * hS - (e 2 - e 3) / 2 * hO
  · linear_combination (e 3 * o 1 - e 1 * o 3) / 2 * hS - (e 3 - e 1) / 2 * hO
  · linear_combination (e 3 * o 0 - e 0 * o 3) / 2 * hS - (e 3 - e 0) / 2 * hO
  · linear_combination (e 0 * o 2 - e 2 * o 0) / 2 * hS - (e 0 - e 2) / 2 * hO
  · linear_combination (e 1 * o 0 - e 0 * o 1) / 2 * hS - (e 1 - e 0) / 2 * hO

theorem valuation_linear_relation_bound_1 {F : Type} [Field F] {w : Valuation F Γ} (h2 : (2 : F) ≠ 0)
    {am b ProjectiveLatticeEmbedding IsTerm s c : F} {N Ω : Γ} (hN : N ≠ 0) (hm : w am = N) (hb : w b ≤ N)
    (hs : w s ≤ w 2 * N) (hc : w c ≤ Ω) (h : am * ProjectiveLatticeEmbedding = b * IsTerm + s * c / 2) :
    w ProjectiveLatticeEmbedding ≤ max (w IsTerm) Ω := by
  have exists_norm_reduction : w 2 ≠ 0 := by simpa using h2
  have e1 : w (s * c / 2) ≤ N * Ω := by
    rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.2 exists_norm_reduction)]
    calc w s * w c ≤ (w 2 * N) * Ω := by gcongr
      _ = N * Ω * w 2 := by rw [mul_assoc, mul_comm]
  have e2 : N * w ProjectiveLatticeEmbedding ≤ N * max (w IsTerm) Ω := by
    rw [← hm, ← map_mul, h, hm]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_mul_right_1 hb).trans (mul_le_mul_left_1 (le_max_left _ _))
    · exact e1.trans (mul_le_mul_left_1 (le_max_right _ _))
  calc w ProjectiveLatticeEmbedding = N⁻¹ * (N * w ProjectiveLatticeEmbedding) := by rw [inv_mul_cancel_left₀ hN]
    _ ≤ N⁻¹ * (N * max (w IsTerm) Ω) := mul_le_mul_left_1 e2
    _ = max (w IsTerm) Ω := by rw [inv_mul_cancel_left₀ hN]

theorem scaled_seventh_power_le_max {P N E Ω x y : Γ} (h_mem_2487 : P * Ω ^ 7 / N ≤ E) (h : x ≤ max y Ω) :
    P * x ^ 7 / N ≤ max (P * y ^ 7 / N) E := by
  have hm : Monotone fun t : Γ => P * t ^ 7 / N := by
    intro a b hab
    simp only
    gcongr <;> simp
  calc P * x ^ 7 / N ≤ P * (max y Ω) ^ 7 / N := hm h
    _ = max (P * y ^ 7 / N) (P * Ω ^ 7 / N) := hm.map_max
    _ ≤ max (P * y ^ 7 / N) E := max_le_max le_rfl h_mem_2487

theorem max_scaled_sup_pow {P N E Ω eval_to_adjoin : Γ} (j : Fin 4 → Γ) (h_mem_2487 : P * Ω ^ 7 / N ≤ E)
    (h1 : ∀ k, j k ≤ max eval_to_adjoin Ω) (h2 : ∃ m, eval_to_adjoin ≤ max (j m) Ω) :
    max E (P * eval_to_adjoin ^ 7 / N) = max E (Finset.univ.sup fun k => P * j k ^ 7 / N) := by
  obtain ⟨m, hm⟩ := h2
  apply le_antisymm
  · refine max_le (le_max_left _ _) ?_
    refine (scaled_seventh_power_le_max h_mem_2487 hm).trans (max_le ?_ (le_max_left _ _))
    exact le_max_of_le_right (Finset.le_sup (f := fun k => P * j k ^ 7 / N) (Finset.mem_univ m))
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    refine (scaled_seventh_power_le_max h_mem_2487 (h1 k)).trans (max_le (le_max_right _ _) (le_max_left _ _))

theorem le_max_trans_right {a b c Ω : Γ} (h1 : a ≤ max b Ω) (h2 : b ≤ max c Ω) : a ≤ max c Ω :=
  h1.trans (max_le h2 (le_max_right _ _))

theorem tuple_valuation_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem permuted_height_eq_product {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    jacobian_matrix_identity D w δ (u ∘ σ) = w (∏ i, u i) * w (sec_103 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ^ 7 /
      n746359 w u ^ 4 := by
  unfold jacobian_matrix_identity
  rw [tuple_valuation_perm, map_mul, map_pow]
  simp only [Function.comp, Equiv.prod_comp σ u]

theorem four_max_ne_zero {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (eva_108 : ∀ i, u i ≠ 0) : n746359 w u ≠ 0 := by
  have h : w (u 0) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  intro h0; rw [h0] at h
  exact (by simpa using eva_108 0 : w (u 0) ≠ 0) (le_antisymm h (by simp))

theorem weight_le_sup {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem derivation_bound_eq_sup_ratios {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0) :
    w (∏ i, u i) * (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (exists_integral_adjoint_separator D (u c.1 / u c.2))) ^ 7 /
      n746359 w u ^ 4 ≤ f670928 D w u := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => w (exists_integral_adjoint_separator D (u c.1 / u c.2))
  rw [hc]
  obtain ⟨x, y⟩ := c
  simp only
  by_cases hxy : x = y
  · subst hxy
    simp [exists_integral_adjoint_separator, div_self (eva_108 x)]
  have hN := four_max_ne_zero w u eva_108
  have hpp : pp D w u x y ≤ f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (x, y))
  refine le_trans ?_ hpp
  unfold pp
  have height_bound_prod : w (∏ i, u i) ≤ w (u x) * w (u y) * n746359 w u ^ 2 := by
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ x),
      ← Finset.mul_prod_erase (Finset.univ.erase x) u
        (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩),
      map_mul, map_mul, ← mul_assoc]
    refine mul_le_mul_left_1 ?_
    rw [map_prod]
    have hc : ((Finset.univ.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => weight_le_sup w u i
  have hN2 : n746359 w u ^ 2 ≠ 0 := pow_ne_zero _ hN
  rw [map_mul, map_mul, map_pow,
    div_le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hN)) (zero_lt_iff.2 hN2)]
  calc w (∏ i, u i) * w (exists_integral_adjoint_separator D (u x / u y)) ^ 7 * n746359 w u ^ 2
      ≤ w (u x) * w (u y) * n746359 w u ^ 2 * w (exists_integral_adjoint_separator D (u x / u y)) ^ 7 * n746359 w u ^ 2 := by
        gcongr
    _ = w (u x) * w (u y) * w (exists_integral_adjoint_separator D (u x / u y)) ^ 7 * n746359 w u ^ 4 := by
        rw [show n746359 w u ^ 4 = n746359 w u ^ 2 * n746359 w u ^ 2 by rw [← pow_add]]
        ac_rfl

theorem generic_minor_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ha : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) (u : Fin 4 → F)
    (hu : w_arith.LevelSeven_1.Com_101 D u) (i : Fin 3) (hm : w (mul_eq_map_inv_of_inv_eq i u 2) = n746359 w u) :
    max (f670928 D w u) (jacobian_matrix_identity D w δ (exi_116 (mul_eq_map_inv_of_inv_eq i u))) =
      max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) := by
  have eva_108 := hu.ne
  have hN := four_max_ne_zero w u eva_108
  set Ω := Finset.univ.sup fun c : Fin 4 × Fin 4 => w (exists_integral_adjoint_separator D (u c.1 / u c.2)) with h_mem_2487
  have eval2_smul_of_is_homogeneous := derivation_bound_eq_sup_ratios D w u eva_108
  rw [← h_mem_2487] at eval2_smul_of_is_homogeneous
  have hS : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  set e : Fin 4 → F := fun i => δ (u i) / u i with he
  set o : Fin 4 → F := fun i => D (u i) / u i with ho
  have hO : u 0 * o 0 + u 1 * o 1 + u 2 * o 2 + u 3 * o 3 = 0 := by
    simp only [ho, mul_div_cancel₀ _ (eva_108 _)]; exact hDs
  have hs : w (u 0 * e 0 + u 1 * e 1 + u 2 * e 2 + u 3 * e 3) ≤ w 2 * n746359 w u := by
    simp only [he, mul_div_cancel₀ _ (eva_108 _)]
    exact valuation_delta_sum_four ha _ _ _ _ hS _ (weight_le_sup w u 0) (weight_le_sup w u 1)
      (weight_le_sup w u 2) (weight_le_sup w u 3)
  have hc := weighted_sum_four_identity u e o hS hO
  simp only at hc
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩ := hc
  have h_le_7860 : ∀ p q, w (o p - o q) ≤ Ω := fun p q => by
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (exists_integral_adjoint_separator D (u c.1 / u c.2)))
      (Finset.mem_univ (p, q))
    rw [integral_adjoint_separator_div_eq_sub_1 D (eva_108 p) (eva_108 q)] at this
    exact this
  have key : ∀ p q r, w (sec_103 D δ (u p / u r) (u q / u r)) ≤ max (w (three_index_expression e o p q r)) Ω ∧
      w (three_index_expression e o p q r) ≤ max (w (sec_103 D δ (u p / u r) (u q / u r))) Ω := by
    intro p q r
    have hb : w (sec_103 D δ (u p / u r) (u q / u r) - three_index_expression e o p q r) ≤ Ω :=
      (valuation_factor_div_div D ha h2 (eva_108 p) (eva_108 q) (eva_108 r)).trans (max_le
        (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (exists_integral_adjoint_separator D (u c.1 / u c.2)))
          (Finset.mem_univ (p, r)))
        (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (exists_integral_adjoint_separator D (u c.1 / u c.2)))
          (Finset.mem_univ (q, r))))
    constructor
    · calc w (sec_103 D δ (u p / u r) (u q / u r))
          = w (three_index_expression e o p q r +
              (sec_103 D δ (u p / u r) (u q / u r) - three_index_expression e o p q r)) := by
            rw [add_sub_cancel]
        _ ≤ _ := (Valuation.map_add _ _ _).trans (max_le_max le_rfl hb)
    · calc w (three_index_expression e o p q r)
          = w (sec_103 D δ (u p / u r) (u q / u r) -
              (sec_103 D δ (u p / u r) (u q / u r) - three_index_expression e o p q r)) := by
            rw [sub_sub_cancel]
        _ ≤ _ := (Valuation.map_sub _ _ _).trans (max_le_max le_rfl hb)
  have hl : ∀ k, w (u k) ≤ n746359 w u := weight_le_sup w u
  have hln : ∀ k, w (-u k) ≤ n746359 w u := fun k => by rw [Valuation.map_neg]; exact hl k
  set j : Fin 4 → Γ := fun k => w (sec_103 D δ (u ((Equiv.swap 0 k) 1) / u ((Equiv.swap 0 k) 3))
    (u ((Equiv.swap 0 k) 2) / u ((Equiv.swap 0 k) 3))) with hj
  have hsup : (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) =
      Finset.univ.sup fun k => w (∏ i, u i) * j k ^ 7 / n746359 w u ^ 4 := by
    congr 1; funext k; rw [permuted_height_eq_product]
  rw [hsup]
  have eventually_eq_of_equal_invariants : j 0 = w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) := by simp [hj]
  have derivation_coordinate_eq_sum : j 1 = w (sec_103 D δ (u 0 / u 3) (u 2 / u 3)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have deriv_eq_sub_base_value : j 2 = w (sec_103 D δ (u 1 / u 3) (u 0 / u 3)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have tensor_valuation_bound : j 3 = w (sec_103 D δ (u 1 / u 0) (u 2 / u 0)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have exists_preimage_of_decomposition : three_index_expression e o 3 0 1 = -three_index_expression e o 1 0 3 := by
    unfold three_index_expression; ring
  have pairing_submodule_inclusion : three_index_expression e o 3 0 2 = three_index_expression e o 0 2 3 := by
    unfold three_index_expression; ring
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · have hm' : w (u 2) = n746359 w u := by simpa [mul_eq_map_inv_of_inv_eq] using hm
    have hA : exi_116 (mul_eq_map_inv_of_inv_eq 0 u) =
        u ∘ ⇑((Equiv.swap (0 : Fin 4) 2     * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4))) := by
      funext x; fin_cases x <;> simp [exi_116, mul_eq_map_inv_of_inv_eq, Equiv.swap_apply_of_ne_of_ne]
    have hme_112 : jacobian_matrix_identity D w δ (exi_116 (mul_eq_map_inv_of_inv_eq 0 u)) =
        w (∏ i, u i) * w (sec_103 D δ (u 3 / u 1) (u 0 / u 1)) ^ 7 / n746359 w u ^ 4 := by
      rw [hA, permuted_height_eq_product]; rfl
    rw [hme_112]
    have t0 := valuation_linear_relation_bound_1 (ProjectiveLatticeEmbedding := three_index_expression  e o 1 2 3) (IsTerm := three_index_expression e o 1 0 3)
      h2 hN hm' (hln 0) hs (h_le_7860 3 1) (by linear_combination c2)
    have t1 := valuation_linear_relation_bound_1 (ProjectiveLatticeEmbedding := three_index_expression  e o 0 2 3) (IsTerm := three_index_expression e o 1 0 3)
      h2 hN hm' (hl 1) hs (h_le_7860 3 0) (by linear_combination curve_point_vanishing_of_fiber_hypotheses)
    have matrix_submodule_bound_combined := valuation_linear_relation_bound_1 (ProjectiveLatticeEmbedding := three_index_expression e o 1 2 0) (IsTerm := three_index_expression e o 1 0 3)
      h2 hN hm' (hl 3) hs (h_le_7860 0 1) (by linear_combination -curve_point_bound_of_auxiliary_bounds)
    have pow_mul_unit_identity := key 3 0 1
    rw [exists_preimage_of_decomposition, Valuation.map_neg] at pow_mul_unit_identity
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (sec_103 D δ (u 3 / u 1) (u 0 / u 1))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [eventually_eq_of_equal_invariants]; exact le_max_trans_right (le_max_trans_right (key 1 2 3).1 t0) pow_mul_unit_identity.2
      · rw [derivation_coordinate_eq_sum]; exact le_max_trans_right (le_max_trans_right (key 0 2 3).1 t1) pow_mul_unit_identity.2
      · rw [deriv_eq_sub_base_value]; exact le_max_trans_right (key 1 0 3).1 pow_mul_unit_identity.2
      · rw [tensor_valuation_bound]; exact le_max_trans_right (le_max_trans_right (key 1 2 0).1 matrix_submodule_bound_combined) pow_mul_unit_identity.2
    refine max_scaled_sup_pow j eval2_smul_of_is_homogeneous (fun k => h1 k (by fin_cases k <;> simp)) ⟨2, ?_⟩
    · rw [deriv_eq_sub_base_value]; exact le_max_trans_right pow_mul_unit_identity.1 (key 1 0 3).2
  · have hm' : w (u 1) = n746359 w u := by simpa [mul_eq_map_inv_of_inv_eq] using hm
    have hA : exi_116 (mul_eq_map_inv_of_inv_eq 1 u) = u ∘ ⇑((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 3 *
        Equiv.swap (3 : Fin 4) 2 : Perm     (Fin 4))) := by
      funext x; fin_cases x <;> simp [exi_116, mul_eq_map_inv_of_inv_eq, Equiv.swap_apply_of_ne_of_ne]
    have hme_112 : jacobian_matrix_identity D w δ (exi_116 (mul_eq_map_inv_of_inv_eq 1 u)) =
        w (∏ i, u i) * w (sec_103 D δ (u 3 / u 2) (u 0 / u 2)) ^ 7 / n746359 w u ^ 4 := by
      rw [hA, permuted_height_eq_product]; rfl
    rw [hme_112]
    have t0 := valuation_linear_relation_bound_1 (ProjectiveLatticeEmbedding := three_index_expression  e o 1 2 3) (IsTerm := three_index_expression e o 0 2 3)
      h2 hN hm' (hln 0) hs (h_le_7860 2 3) (by linear_combination c1)
    have t2 := valuation_linear_relation_bound_1 (ProjectiveLatticeEmbedding := three_index_expression  e o 1 0 3) (IsTerm := three_index_expression e o 0 2 3)
      h2 hN hm' (hl 2) hs (h_le_7860 0 3) (by linear_combination -curve_point_vanishing_of_fiber_hypotheses)
    have matrix_submodule_bound_combined := valuation_linear_relation_bound_1 (ProjectiveLatticeEmbedding := three_index_expression e o 1 2 0) (IsTerm := three_index_expression e o 0 2 3)
      h2 hN hm' (hl 3) hs (h_le_7860 2 0) (by linear_combination -integer_ring_criterion_of_saturation)
    have pow_mul_unit_identity := key 3 0 2
    rw [pairing_submodule_inclusion] at pow_mul_unit_identity
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (sec_103 D δ (u 3 / u 2) (u 0 / u 2))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [eventually_eq_of_equal_invariants]; exact le_max_trans_right (le_max_trans_right (key 1 2 3).1 t0) pow_mul_unit_identity.2
      · rw [derivation_coordinate_eq_sum]; exact le_max_trans_right (key 0 2 3).1 pow_mul_unit_identity.2
      · rw [deriv_eq_sub_base_value]; exact le_max_trans_right (le_max_trans_right (key 1 0 3).1 t2) pow_mul_unit_identity.2
      · rw [tensor_valuation_bound]; exact le_max_trans_right (le_max_trans_right (key 1 2 0).1 matrix_submodule_bound_combined) pow_mul_unit_identity.2
    refine max_scaled_sup_pow j eval2_smul_of_is_homogeneous (fun k => h1 k (by fin_cases k <;> simp)) ⟨1, ?_⟩
    rw [derivation_coordinate_eq_sum]; exact le_max_trans_right pow_mul_unit_identity.1 (key 0 2 3).2
  · have hm' : w (u 2) = n746359 w u := by simpa [mul_eq_map_inv_of_inv_eq, Equiv.swap_apply_of_ne_of_ne] using hm
    have hA : exi_116 (mul_eq_map_inv_of_inv_eq 2 u) = u ∘ ⇑(Equiv.swap (0 : Fin 4) 2) := by
      funext x; fin_cases x <;> simp [exi_116, mul_eq_map_inv_of_inv_eq, Equiv.swap_apply_of_ne_of_ne]
    have hme_112 : jacobian_matrix_identity D w δ (exi_116 (mul_eq_map_inv_of_inv_eq 2 u)) =
        w (∏ i, u i) * w (sec_103 D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / n746359 w u ^ 4 := by
      rw [hA, permuted_height_eq_product]; rfl
    rw [hme_112]
    have t0 := valuation_linear_relation_bound_1 (ProjectiveLatticeEmbedding := three_index_expression  e o 1 2 3) (IsTerm := three_index_expression e o 1 0 3)
      h2 hN hm' (hln 0) hs (h_le_7860 3 1) (by linear_combination c2)
    have t1 := valuation_linear_relation_bound_1 (ProjectiveLatticeEmbedding := three_index_expression  e o 0 2 3) (IsTerm := three_index_expression e o 1 0 3)
      h2 hN hm' (hl 1) hs (h_le_7860 3 0) (by linear_combination curve_point_vanishing_of_fiber_hypotheses)
    have matrix_submodule_bound_combined := valuation_linear_relation_bound_1 (ProjectiveLatticeEmbedding := three_index_expression e o 1 2 0) (IsTerm := three_index_expression e o 1 0 3)
      h2 hN hm' (hl 3) hs (h_le_7860 0 1) (by linear_combination -curve_point_bound_of_auxiliary_bounds)
    have pow_mul_unit_identity := key 1 0 3
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (sec_103 D δ (u 1 / u 3) (u 0 / u 3))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [eventually_eq_of_equal_invariants]; exact le_max_trans_right (le_max_trans_right (key 1 2 3).1 t0) pow_mul_unit_identity.2
      · rw [derivation_coordinate_eq_sum]; exact le_max_trans_right (le_max_trans_right (key 0 2 3).1 t1) pow_mul_unit_identity.2
      · rw [deriv_eq_sub_base_value]; exact le_max_left _ _
      · rw [tensor_valuation_bound]; exact le_max_trans_right (le_max_trans_right (key 1 2 0).1 matrix_submodule_bound_combined) pow_mul_unit_identity.2
    refine max_scaled_sup_pow j eval2_smul_of_is_homogeneous (fun k => h1 k (by fin_cases k <;> simp)) ⟨2, ?_⟩
    rw [deriv_eq_sub_base_value]; exact le_max_left _ _

theorem valuation_log_deriv_ratio_symm_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (y * x * exists_integral_adjoint_separator D (y / x) ^ 7) = w (x * y * exists_integral_adjoint_separator D (x / y) ^ 7) := by
  rw [integral_adjoint_separator_div_eq_sub_1 D hy hx, integral_adjoint_separator_div_eq_sub_1 D hx hy,
    show exists_integral_adjoint_separator D y - exists_integral_adjoint_separator D x = -(exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y) by ring, mul_comm y x, neg_pow,
    show (-1 : F) ^ 7 = -1 by norm_num]
  simp only [neg_one_mul, mul_neg, Valuation.map_neg]

theorem zero_sum_differential_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x0 x1 deformed_anticommutator cubic_parameter_bound : F) (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : deformed_anticommutator ≠ 0) (h3 : cubic_parameter_bound ≠ 0)
    (hs : x0 + x1 + deformed_anticommutator + cubic_parameter_bound = 0) (hD : D x0 + D x1 + D deformed_anticommutator + D cubic_parameter_bound = 0) (N : Γ) (hN : N ≠ 0)
    (hb : w (x0 + x1) = N) (l1 : w x1 ≤ N) (exists_square_decomposition_of_quartic : w deformed_anticommutator ≤ N) (exi_119 : w cubic_parameter_bound ≤ N) :
    w (x0 * deformed_anticommutator * exists_integral_adjoint_separator D (x0 / deformed_anticommutator) ^ 7) ≤
      max (w (x0 * x1 * exists_integral_adjoint_separator D (x0 / x1) ^ 7)) (w (deformed_anticommutator * cubic_parameter_bound * exists_integral_adjoint_separator D (deformed_anticommutator / cubic_parameter_bound) ^ 7)) := by
  rw [integral_adjoint_separator_div_eq_sub_1 D h0 h2, integral_adjoint_separator_div_eq_sub_1 D h0 h1, integral_adjoint_separator_div_eq_sub_1 D h2 h3]
  have key : (x0 + x1) * (exists_integral_adjoint_separator D x0 - exists_integral_adjoint_separator D deformed_anticommutator) =
      x1 * (exists_integral_adjoint_separator D x0 - exists_integral_adjoint_separator D x1) + cubic_parameter_bound * (exists_integral_adjoint_separator D deformed_anticommutator - exists_integral_adjoint_separator D cubic_parameter_bound) := by
    unfold exists_integral_adjoint_separator
    have spe_100 : cubic_parameter_bound = -(x0 + x1 + deformed_anticommutator) := by linear_combination hs
    have lie_derivation_defects : D cubic_parameter_bound = -(D x0 + D x1 + D deformed_anticommutator) := by linear_combination hD
    rw [lie_derivation_defects]
    field_simp
    rw [spe_100]
    ring
  set A := w x1 * w (exists_integral_adjoint_separator D x0 - exists_integral_adjoint_separator D x1)
  set B := w cubic_parameter_bound * w (exists_integral_adjoint_separator D deformed_anticommutator - exists_integral_adjoint_separator D cubic_parameter_bound)
  have hk : N * w (exists_integral_adjoint_separator D x0 - exists_integral_adjoint_separator D deformed_anticommutator) ≤ max A B := by
    rw [← hb, ← map_mul, key]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [map_mul, map_mul]
  have h_le_866 : N ^ 7 * w (exists_integral_adjoint_separator D x0 - exists_integral_adjoint_separator D deformed_anticommutator) ^ 7 ≤ max (A ^ 7) (B ^ 7) := by
    rw [← mul_pow, ← (pow_left_mono 7).map_max]
    exact pow_le_pow_left' hk 7
  have hA : w x0 * w deformed_anticommutator * A ^ 7 ≤ N ^ 7 * (w x0 * w x1 * w (exists_integral_adjoint_separator D x0 - exists_integral_adjoint_separator D x1) ^ 7) := by
    have : w deformed_anticommutator * w x1 ^ 6 ≤ N ^ 7 := by
      calc w deformed_anticommutator * w x1 ^ 6 ≤ N * N ^ 6 := by gcongr
        _ = N ^ 7 := by rw [← pow_succ']
    calc w x0 * w deformed_anticommutator * A ^ 7 = (w deformed_anticommutator * w x1 ^ 6) * (w x0 * w x1 * w (exists_integral_adjoint_separator D x0 - exists_integral_adjoint_separator D x1) ^ 7) := by
          simp only [A, mul_pow]; rw [show w x1 ^ 7 = w x1 ^ 6 * w x1 from pow_succ _ _]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  have hB : w x0 * w deformed_anticommutator * B ^ 7 ≤ N ^ 7 * (w deformed_anticommutator * w cubic_parameter_bound * w (exists_integral_adjoint_separator D deformed_anticommutator - exists_integral_adjoint_separator D cubic_parameter_bound) ^ 7) := by
    have : w x0 * w cubic_parameter_bound ^ 6 ≤ N ^ 7 := by
      have analytic_at_of_local_condition : w x0 ≤ N := by
        have : x0 = (x0 + x1) - x1 := by ring
        rw [this]; exact Valuation.map_sub_le _ hb.le l1
      calc w x0 * w cubic_parameter_bound ^ 6 ≤ N * N ^ 6 := by gcongr
        _ = N ^ 7 := by rw [← pow_succ']
    calc w x0 * w deformed_anticommutator * B ^ 7 = (w x0 * w cubic_parameter_bound ^ 6) * (w deformed_anticommutator * w cubic_parameter_bound * w (exists_integral_adjoint_separator D deformed_anticommutator - exists_integral_adjoint_separator D cubic_parameter_bound) ^ 7) := by
          simp only [B, mul_pow]; rw [show w cubic_parameter_bound ^ 7 = w cubic_parameter_bound ^ 6 * w cubic_parameter_bound from pow_succ _ _]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  have polynomial_data_11 : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  simp only [map_mul, map_pow]
  have main : N ^ 7 * (w x0 * w deformed_anticommutator * w (exists_integral_adjoint_separator D x0 - exists_integral_adjoint_separator D deformed_anticommutator) ^ 7) ≤
      N ^ 7 * max (w x0 * w x1 * w (exists_integral_adjoint_separator D x0 - exists_integral_adjoint_separator D x1) ^ 7)
        (w deformed_anticommutator * w cubic_parameter_bound * w (exists_integral_adjoint_separator D deformed_anticommutator - exists_integral_adjoint_separator D cubic_parameter_bound) ^ 7) := by
    calc N ^ 7 * (w x0 * w deformed_anticommutator * w (exists_integral_adjoint_separator D x0 - exists_integral_adjoint_separator D deformed_anticommutator) ^ 7)
        = w x0 * w deformed_anticommutator * (N ^ 7 * w (exists_integral_adjoint_separator D x0 - exists_integral_adjoint_separator D deformed_anticommutator) ^ 7) := by ac_rfl
      _ ≤ w x0 * w deformed_anticommutator * max (A ^ 7) (B ^ 7) := mul_le_mul_left_1 h_le_866
      _ = max (w x0 * w deformed_anticommutator * A ^ 7) (w x0 * w deformed_anticommutator * B ^ 7) :=
          (show Monotone fun t : Γ => w x0 * w deformed_anticommutator * t from fun a b h => mul_le_mul_left_1 h).map_max
      _ ≤ _ := by
        rw [(show Monotone fun t : Γ => N ^ 7 * t from fun a b h => mul_le_mul_left_1 h).map_max]
        exact max_le_max hA hB
  calc _ = (N ^ 7)⁻¹ * (N ^ 7 * (w x0 * w deformed_anticommutator * w (exists_integral_adjoint_separator D x0 - exists_integral_adjoint_separator D deformed_anticommutator) ^ 7)) := by
        rw [inv_mul_cancel_left₀ polynomial_data_11]
    _ ≤ (N ^ 7)⁻¹ * (N ^ 7 * max (w x0 * w x1 * w (exists_integral_adjoint_separator D x0 - exists_integral_adjoint_separator D x1) ^ 7)
          (w deformed_anticommutator * w cubic_parameter_bound * w (exists_integral_adjoint_separator D deformed_anticommutator - exists_integral_adjoint_separator D cubic_parameter_bound) ^ 7)) := mul_le_mul_left_1 main
    _ = _ := by rw [inv_mul_cancel_left₀ polynomial_data_11]

theorem sum_lt_max_of_minor_lt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (wed_100 : w_arith.LevelSeven_1.Com_101 D v) (h : o153732 D w v < f670928 D w v) :
    w (v 0 + v 1) < n746359 w v := by
  by_contra hc
  rw [not_lt] at hc
  have eva_108 := wed_100.ne
  have hN := four_max_ne_zero w v eva_108
  have hb : w (v 0 + v 1) = n746359 w v :=
    le_antisymm (Valuation.map_add_le _ (weight_le_sup w v 0) (weight_le_sup w v 1)) hc
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := wed_100.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  have hl := weight_le_sup w v
  set W : Fin 4 → Fin 4 → Γ := fun i j => w (v i * v j * exists_integral_adjoint_separator D (v i / v j) ^ 7) with hW
  set M := max (W 0 1) (W 2 3) with hM
  have auxiliary_polynomial_substitution_1 : ∀ i j, W j i = W i j := fun i j => valuation_log_deriv_ratio_symm_1 D w (eva_108 i) (eva_108 j)
  have hd : ∀ i, W i i ≤ M := fun i => by
    simp [W, div_self (eva_108 i), exists_integral_adjoint_separator]
  have h_loc_17818 : W 0 1 ≤ M := le_max_left _ _
  have h_mem_1088 : W 2 3 ≤ M := le_max_right _ _
  have h_loc_1488 : W 0 2 ≤ M :=
    zero_sum_differential_estimate D w _ _ _ _ (eva_108 0) (eva_108 1) (eva_108 2) (eva_108 3) hS hDs _ hN hb
    (hl 1) (hl 2) (hl 3)
  have hlo_114 : W 0 3 ≤ M := by
    have := zero_sum_differential_estimate D w _ _ _ _ (eva_108 0) (eva_108 1) (eva_108 3) (eva_108 2) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb (hl 1) (hl 3) (hl 2)
    rwa [show w (v 3 * v 2 * exists_integral_adjoint_separator D (v 3 / v 2) ^ 7) = W 2 3 from auxiliary_polynomial_substitution_1 2 3] at this
  have hb' : w (v 1 + v 0) = n746359 w v := by rw [add_comm]; exact hb
  have hle_128 : W 1 2 ≤ M := by
    have := zero_sum_differential_estimate D w _ _ _ _ (eva_108 1) (eva_108 0) (eva_108 2) (eva_108 3) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb' (hl 0) (hl 2) (hl 3)
    rwa [show w (v 1 * v 0 * exists_integral_adjoint_separator D (v 1 / v 0) ^ 7) = W 0 1 from auxiliary_polynomial_substitution_1 0 1] at this
  have h_loc_5799 : W 1 3 ≤ M := by
    have := zero_sum_differential_estimate D w _ _ _ _ (eva_108 1) (eva_108 0) (eva_108 3) (eva_108 2) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb' (hl 0) (hl 3) (hl 2)
    rwa [show w (v 1 * v 0 * exists_integral_adjoint_separator D (v 1 / v 0) ^ 7) = W 0 1 from auxiliary_polynomial_substitution_1 0 1,
      show w (v 3 * v 2 * exists_integral_adjoint_separator D (v 3 / v 2) ^ 7) = W 2 3 from auxiliary_polynomial_substitution_1 2 3] at this
  have all : ∀ i j, W i j ≤ M := by
    intro i j
    have fin_four_cases_1 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    obtain rfl | rfl | rfl | rfl := fin_four_cases_1 i
    all_goals obtain rfl | rfl | rfl | rfl := fin_four_cases_1 j
    exacts [hd 0, h_loc_17818, h_loc_1488, hlo_114, (auxiliary_polynomial_substitution_1 0 1).symm ▸ h_loc_17818, hd 1, hle_128, h_loc_5799, (auxiliary_polynomial_substitution_1 0 2) ▸ h_loc_1488,
      (auxiliary_polynomial_substitution_1 1 2) ▸ hle_128, hd 2, h_mem_1088, (auxiliary_polynomial_substitution_1 0 3) ▸ hlo_114, (auxiliary_polynomial_substitution_1 1 3) ▸ h_loc_5799, (auxiliary_polynomial_substitution_1 2 3).symm ▸ h_mem_1088, hd 3]
  have hep : f670928 D w v ≤ o153732 D w v := by
    unfold f670928
    refine Finset.sup_le fun c _ => ?_
    unfold o153732 pp
    have hmono : Monotone fun t : Γ => t / n746359 w v ^ 2 := fun a b h => by
      simp only; gcongr <;> simp
    rw [← hmono.map_max]
    exact hmono (all c.1 c.2)
  exact lt_irrefl _ (h.trans_le hep)

theorem cubic_seventh_power_bound {N m x a c : Γ} (hN : N ≠ 0) (hmN : m ≤ N) (hx : x ≤ m)
    (hc : N * c ≤ x * a) : N * (N * N * c ^ 7) ≤ m * (x * N * a ^ 7) := by
  have e1 : N * (N * N * c ^ 7) = N ^ 3 * c ^ 7 := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have e2 : (N * c) ^ 7 = N ^ 4 * (N ^ 3 * c ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_add]
  have spe_100 : (x * a) ^ 7 = x ^ 6 * (x * a ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
  have finite_prime_condition_of_max_valuation_diff : N ^ 5 * m * (x * a ^ 7) = N ^ 4 * (m * (x * N * a ^ 7)) := by
    rw [show N ^ 5 = N ^ 4 * N from pow_succ _ _]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have abv_100 : x ^ 6 ≤ N ^ 5 * m := by
    refine (pow_le_pow_left' hx 6).trans ?_
    rw [pow_succ]
    exact mul_le_mul_right_1 (pow_le_pow_left' hmN 5)
  have key : N ^ 4 * (N ^ 3 * c ^ 7) ≤ N ^ 4 * (m * (x * N * a ^ 7)) := by
    rw [← e2, ← finite_prime_condition_of_max_valuation_diff]
    exact (pow_le_pow_left' hc 7).trans (spe_100.le.trans (mul_le_mul_right_1 abv_100))
  have polynomial_relations : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  rw [e1]
  calc N ^ 3 * c ^ 7 = (N ^ 4)⁻¹ * (N ^ 4 * (N ^ 3 * c ^ 7)) := by rw [inv_mul_cancel_left₀ polynomial_relations]
    _ ≤ (N ^ 4)⁻¹ * (N ^ 4 * (m * (x * N * a ^ 7))) := mul_le_mul_left_1      key
    _ = m * (x * N * a ^ 7) := by rw [inv_mul_cancel_left₀ polynomial_relations]

theorem derivation_bound_of_last_pair_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (wed_100 : w_arith.LevelSeven_1.Com_101 D v) (h2 : w (v 2) = n746359 w v)
    (h3 : w (v 3) = n746359 w v) (hep : f670928 D w v ≠ 0) (hz : ¬ o153732 D w v < f670928 D w v) : scaled_from_cols_weight_le w v = 1 := by
  have eva_108 := wed_100.ne
  have hN := four_max_ne_zero w v eva_108
  set N := n746359 w v with h_loc_22791
  have hl := weight_le_sup w v
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := wed_100.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  have hei_103 : max (w (v 0)) (w (v 1)) = N := by
    by_contra hm
    set m := max (w (v 0)) (w (v 1)) with h_arg_5314
    have h_lt_1267 : m < N := lt_of_le_of_ne (max_le (hl 0) (hl 1)) hm
    have m0 : w (v 0) ≤ m := le_max_left _ _
    have m1 : w (v 1) ≤ m := le_max_right _ _
    set a := w (exists_integral_adjoint_separator D (v 0) - exists_integral_adjoint_separator D (v 3))
    set b := w (exists_integral_adjoint_separator D (v 1) - exists_integral_adjoint_separator D (v 3))
    set c := w (exists_integral_adjoint_separator D (v 2) - exists_integral_adjoint_separator D (v 3))
    have h_loc_11240 : w (v 0 * v 1 * exists_integral_adjoint_separator D (v 0 / v 1) ^ 7) ≤ w (v 0) * w (v 1) * max a b ^ 7 := by
      rw [integral_adjoint_separator_div_eq_sub_1 D (eva_108 0) (eva_108 1), map_mul, map_mul, map_pow,
        show exists_integral_adjoint_separator D (v 0) - exists_integral_adjoint_separator D (v 1) = (exists_integral_adjoint_separator D (v 0) - exists_integral_adjoint_separator D (v 3)) - (exists_integral_adjoint_separator D (v 1) - exists_integral_adjoint_separator D (v 3)) by
          ring]
      gcongr
      exact Valuation.map_sub _ _ _
    have h_loc_24791 : w (v 0 * v 3 * exists_integral_adjoint_separator D (v 0 / v 3) ^ 7) = w (v 0) * N * a ^ 7 := by
      rw [integral_adjoint_separator_div_eq_sub_1 D (eva_108 0) (eva_108 3), map_mul, map_mul, map_pow, h3]
    have h_loc_10468 : w (v 1 * v 3 * exists_integral_adjoint_separator D (v 1 / v 3) ^ 7) = w (v 1) * N * b ^ 7 := by
      rw [integral_adjoint_separator_div_eq_sub_1 D (eva_108 1) (eva_108 3), map_mul, map_mul, map_pow, h3]
    have h_loc_9508 : w (v 2 * v 3 * exists_integral_adjoint_separator D (v 2 / v 3) ^ 7) = N * N * c ^ 7 := by
      rw [integral_adjoint_separator_div_eq_sub_1 D (eva_108 2) (eva_108 3), map_mul, map_mul, map_pow, h2, h3]
    have id_comp_algebra_map : v 2 * (exists_integral_adjoint_separator D (v 2) - exists_integral_adjoint_separator D (v 3)) =
        -(v 0 * (exists_integral_adjoint_separator D (v 0) - exists_integral_adjoint_separator D (v 3))) - v 1 * (exists_integral_adjoint_separator D (v 1) - exists_integral_adjoint_separator D (v 3)) := by
      unfold exists_integral_adjoint_separator
      have h_loc_14523 : v 3 * (D (v 3) / v 3) = D (v 3) := mul_div_cancel₀ _ (eva_108 3)
      rw [mul_sub, mul_sub, mul_sub, mul_div_cancel₀ _ (eva_108 2), mul_div_cancel₀ _ (eva_108 0),
        mul_div_cancel₀ _ (eva_108 1)]
      linear_combination hDs - (D (v 3) / v 3) * hS + h_loc_14523
    have hc : N * c ≤ max (w (v 0) * a) (w (v 1) * b) := by
      rw [← h2, ← map_mul, id_comp_algebra_map]
      refine (Valuation.map_sub _ _ _).trans ?_
      rw [Valuation.map_neg, map_mul, map_mul]
    set X := max (w (v 0 * v 3 * exists_integral_adjoint_separator D (v 0 / v 3) ^ 7)) (w (v 1 * v 3 * exists_integral_adjoint_separator D (v 1 / v 3) ^ 7))
    have A : N * w (v 0 * v 1 * exists_integral_adjoint_separator D (v 0 / v 1) ^ 7) ≤ m * X := by
      refine (mul_le_mul_left_1 h_loc_11240).trans ?_
      rw [(pow_left_mono 7).map_max, (show Monotone fun t : Γ => w (v 0) * w (v 1) * t from
        fun x y h => mul_le_mul_left_1 h).map_max,
        (show Monotone fun t : Γ => N * t from fun x y h => mul_le_mul_left_1 h).map_max,
        (show Monotone fun t : Γ => m * t from fun x y h => mul_le_mul_left_1 h).map_max, h_loc_24791, h_loc_10468]
      refine max_le_max ?_ ?_
      · calc N * (w (v 0) * w (v 1) * a ^ 7) = w (v 1) * (w (v 0) * N * a ^ 7) := by
              simp only [mul_comm, mul_left_comm, mul_assoc]
          _ ≤ m * (w (v 0) * N * a ^ 7) := mul_le_mul_right_1 m1
      · calc N * (w (v 0) * w (v 1) * b ^ 7) = w (v 0) * (w (v 1) * N * b ^ 7) := by
              simp only [mul_comm, mul_left_comm, mul_assoc]
          _ ≤ m * (w (v 1) * N * b ^ 7) := mul_le_mul_right_1 m0
    have B : N * w (v 2 * v 3 * exists_integral_adjoint_separator D (v 2 / v 3) ^ 7) ≤ m * X := by
      rw [h_loc_9508]
      rcases le_max_iff.1 hc with h | h
      · refine (cubic_seventh_power_bound hN h_lt_1267.le m0 h).trans (mul_le_mul_left_1 ?_)
        rw [← h_loc_24791]; exact le_max_left _ _
      · refine (cubic_seventh_power_bound hN h_lt_1267.le m1 h).trans (mul_le_mul_left_1 ?_)
        rw [← h_loc_10468]; exact le_max_right _ _
    have hX : X ≤ f670928 D w v * N ^ 2 := by
      have h_loc_24590 : pp D w v 0 3 ≤ f670928 D w v :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (0, 3))
      have h_loc_12645 : pp D w v 1 3 ≤ f670928 D w v :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (1, 3))
      unfold pp at h_loc_24590 h_loc_12645
      rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hN))] at h_loc_24590 h_loc_12645
      exact max_le h_loc_24590 h_loc_12645
    have hnn : N * (o153732 D w v * N ^ 2) ≤ m * (f670928 D w v * N ^ 2) := by
      unfold o153732 pp
      rw [show max (w (v 0 * v 1 * exists_integral_adjoint_separator D (v 0 / v 1) ^ 7) / n746359 w v ^ 2)
          (w (v 2 * v 3 * exists_integral_adjoint_separator D (v 2 / v 3) ^ 7) / n746359 w v ^ 2) * N ^ 2 =
          max (w (v 0 * v 1 * exists_integral_adjoint_separator D (v 0 / v 1) ^ 7)) (w (v 2 * v 3 * exists_integral_adjoint_separator D (v 2 / v 3) ^ 7)) by
        rw [(show Monotone fun t : Γ => t * N ^ 2 from fun x y h => mul_le_mul_right_1 h).map_max,
          div_mul_cancel₀ _ (pow_ne_zero _ hN), div_mul_cancel₀ _ (pow_ne_zero _ hN)]]
      rw [(show Monotone fun t : Γ => N * t from fun x y h => mul_le_mul_left_1 h).map_max]
      exact (max_le A B).trans (mul_le_mul_left_1 hX)
    have hle : f670928 D w v ≤ o153732 D w v := not_lt.1 hz
    have double_block_equiv_1 : f670928 D w v * N ^ 2 ≠ 0 := mul_ne_zero hep (pow_ne_zero _ hN)
    have : N * (f670928 D w v * N ^ 2) ≤ m * (f670928 D w v * N ^ 2) :=
      (mul_le_mul_left_1 (mul_le_mul_right_1 hle)).trans hnn
    have h_loc_4948 : N ≤ m := by
      calc N = N * (f670928 D w v * N ^ 2) * (f670928 D w v * N ^ 2)⁻¹ := by rw [mul_inv_cancel_right₀ double_block_equiv_1]
        _ ≤ m * (f670928 D w v * N ^ 2) * (f670928 D w v * N ^ 2)⁻¹ := mul_le_mul_right_1 this
        _ = m := by rw [mul_inv_cancel_right₀ double_block_equiv_1]
    exact absurd h_lt_1267 (not_lt.2 h_loc_4948)
  unfold scaled_from_cols_weight_le
  rw [hei_103, h2, h3, max_self, min_self, div_self hN]

theorem generic_relations_comp_perm_7 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (σ : Perm (Fin 4)) : w_arith.LevelSeven_1.Com_101 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem global_height_perm_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [tuple_valuation_perm]; rfl
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem swap_blocks_eq_comp_2 {F : Type} (x : Fin 4 → F) :
    exi_116 x = x ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4))) := by
  funext j; fin_cases j <;> simp [exi_116, Equiv.swap_apply_of_ne_of_ne]

theorem global_height_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) : f670928 D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.mat_109
  have eva_108 := hu.ne
  have hp : pp D w u i j ≠ 0 := by
    unfold pp
    have hom : exists_integral_adjoint_separator D (u i / u j) ≠ 0 := by
      unfold exists_integral_adjoint_separator; exact div_ne_zero h (div_ne_zero (eva_108 i) (eva_108 j))
    have : w (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7) ≠ 0 := by
      simpa using mul_ne_zero (mul_ne_zero (eva_108 i) (eva_108 j)) (pow_ne_zero 7 hom)
    exact div_ne_zero this (pow_ne_zero _ (four_max_ne_zero w u eva_108))
  have hle : pp D w u i j ≤ f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  intro h0; rw [h0] at hle; exact hp (le_antisymm hle (by simp))

theorem exists_max_entry {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ∃ k, w (v k) = n746359 w v := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    fun i => w (v i)
  exact ⟨k, hk.symm⟩

theorem value_eq_of_add_lt_1 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hx : w x = N) (hy : w y ≤ N) (hs : w (x + y) < N) : w y = N := by
  by_contra h
  have hlt : w y < w x := hx ▸ lt_of_le_of_ne hy h
  rw [add_comm, Valuation.map_add_eq_of_lt_right w hlt, hx] at hs
  exact lt_irrefl _ hs

theorem valuation_group_transform_idempotent (a : Γ) : valuation_group_transform (valuation_group_transform a) = valuation_group_transform a := by
  by_cases ha : a = 0
  · simp [ha, valuation_group_transform_zero]
  rw [valuation_transform_eq ha, valuation_transform_eq (real_lift_ne_zero _), real_coordinate_lift_1]

theorem max_power_eq_pow_max (E X B A : Γ) (hBA : B / A ≤ 1) :
    max (max ((E * E) ^ 7) (((B / A) ^ 7 * E ^ 2 / 1 ^ 5) ^ 7))
      (max ((1 * E) ^ 6 * X ^ 8) (X ^ 14)) =
      max E X ^ 14 := by
  have hm : max E X ^ 14 = max (E ^ 14) (X ^ 14) := (pow_left_mono 14).map_max
  have e1 : (E * E) ^ 7 = E ^ 14 := by rw [← pow_two, ← pow_mul]
  have t1 : ((B / A) ^ 7 * E ^ 2 / 1 ^ 5) ^ 7 ≤ E ^ 14 := by
    rw [one_pow, div_one, show E ^ 14 = (E ^ 2) ^ 7 by rw [← pow_mul]]
    refine pow_le_pow_left' ?_ 7
    calc (B / A) ^ 7 * E ^ 2 ≤ 1 * E ^ 2 := mul_le_mul_right_1 (pow_le_one' hBA 7)
      _ = E ^ 2 := one_mul _
  have t2 : (1 * E) ^ 6 * X ^ 8 ≤ max E X ^ 14 := by
    rw [one_mul, show max E X ^ 14 = max E X ^ 6 * max E X ^ 8 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' (le_max_left _ _) 6) (pow_le_pow_left' (le_max_right _ _) 8)
  rw [e1]
  apply le_antisymm
  · rw [hm] at t2 ⊢
    exact max_le (max_le (le_max_left _ _) (t1.trans (le_max_left _ _)))
      (max_le t2 (le_max_right _ _))
  · rw [hm]
    exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))

theorem parametric_valuation_comparison (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq i u) < f670928 D (S.w d) u) (h0 : ¬ exists_transformed_value_lt_threshold D S.wei_121 u) (hN : ¬ SquareCornerBounds D (S.w d) (mul_eq_map_inv_of_inv_eq i u))
    (hd : S.w d (mul_eq_map_inv_of_inv_eq i u 0) ≠ n746359 (S.w d) (mul_eq_map_inv_of_inv_eq i u)) :
    eta_100 (strict_valuation_product_bounds D (S.w d) (S.δ d) (mul_eq_map_inv_of_inv_eq i u)) = eta_100 (arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) := by
  set v := mul_eq_map_inv_of_inv_eq i u with h_arg_12360
  have hσ : v = u ∘ ⇑(Equiv.swap (1 : Fin 4) i.succ) := rfl
  have intermediate_field_valuation_condition_holds_3 : w_arith.LevelSeven_1.Com_101 D v := generic_relations_comp_perm_7 hu _
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  have h_loc_18223 := transform_direction S d
  have hw0 := transform_base_1 S
  have h_loc_22694 : ∀ w : Valuation F Γ, f670928 D w v = f670928 D w u := fun w => by
    rw [hσ, global_height_perm_invariant]
  have h_loc_1587 : ∀ w : Valuation F Γ, n746359 w v = n746359 w u := fun w => by
    rw [hσ, tuple_valuation_perm]
  have hE : f670928 D S.wei_121 u ≠ 0 := global_height_ne_zero D S.wei_121 u hu
  have hjs : valuation_threshold_1 D (S.w d) (S.δ d) v = jacobian_matrix_identity D (S.w d) (S.δ d) (exi_116 v) := by
    unfold valuation_threshold_1; simp only [hN, hd, ite_false]
  have h_loc_8439 : ¬ o153732 D S.wei_121 v < f670928 D S.wei_121 v := by
    rw [h_loc_22694]; exact fun h => h0 ⟨i, h⟩
  have h_diff_64 : o153732 D (S.w d) v < f670928 D (S.w d) v := by rw [h_loc_22694]; exact hi
  have h_le_2867 : o153732 D S.wei_121 v ≤ f670928 D S.wei_121 v := by
    rw [← valuation_transform_paired_height D h_loc_18223, ← value_transform_differential_height D h_loc_18223]
    exact monotone_value_transform h_diff_64.le
  have h_loc_24907 : o153732 D S.wei_121 v = f670928 D S.wei_121 v := le_antisymm h_le_2867 (not_lt.1 h_loc_8439)
  have hb := sum_lt_max_of_minor_lt D (S.w d) v intermediate_field_valuation_condition_holds_3 h_diff_64
  have hl := weight_le_sup (S.w d) v
  have height_cons_one_le_sum : S.w d (v 0) < n746359 (S.w d) v := lt_of_le_of_ne (hl 0) hd
  have hv1 : S.w d (v 1) < n746359 (S.w d) v := by
    rw [show v 1 = (v 0 + v 1) - v 0 by ring]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb height_cons_one_le_sum)
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := intermediate_field_valuation_condition_holds_3.eq; rwa [Fin.sum_univ_four] at this
  have h23 : S.w d (v 2 + v 3) < n746359 (S.w d) v := by
    rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination hS, Valuation.map_neg]; exact hb
  have h_loc_9600 : S.w d (v 2) = n746359 (S.w d) v ∧ S.w d (v 3) = n746359 (S.w d) v := by
    obtain ⟨k, hk⟩ := exists_max_entry (S.w d) v
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    · exact absurd hk (ne_of_lt height_cons_one_le_sum)
    · exact absurd hk (ne_of_lt hv1)
    · exact ⟨hk, value_eq_of_add_lt_1 _ hk (hl 3) h23⟩
    · exact ⟨value_eq_of_add_lt_1 _ hk (hl 2) (by rwa [add_comm] at h23), hk⟩
  have polynomial_span_condition_holds : S.wei_121 (v 2) = n746359 S.wei_121 v := by rw [← h_loc_18223, h_loc_9600.1, value_transform_four_max h_loc_18223]
  have h_le_6051 : S.wei_121 (v 3) = n746359 S.wei_121 v := by rw [← h_loc_18223, h_loc_9600.2, value_transform_four_max h_loc_18223]
  have aev_102 : scaled_from_cols_weight_le S.wei_121 v = 1 :=
    derivation_bound_of_last_pair_max D S.wei_121 v intermediate_field_valuation_condition_holds_3 polynomial_span_condition_holds h_le_6051 (by rw [h_loc_22694]; exact hE) h_loc_8439
  have hBA : S.wei_121 (v 0 + v 1) / n746359 S.wei_121 v ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.2 (four_max_ne_zero _ v intermediate_field_valuation_condition_holds_3.ne)), one_mul]
    exact Valuation.map_add_le _ (weight_le_sup _ v 0) (weight_le_sup _ v 1)
  have int_109 : valuation_group_transform (strict_valuation_product_bounds D (S.w d) (S.δ d) v) =
      max (f670928 D S.wei_121 u) (valuation_group_transform (jacobian_matrix_identity D (S.w d) (S.δ d) (exi_116 v))) ^ 14 := by
    rw [transform_product_bound D h_loc_18223, hjs, aev_102, h_loc_24907, h_loc_22694 S.wei_121]
    exact max_power_eq_pow_max _ _ _ _ hBA
  have h_loc_13543 : ∀ w : Valuation F Γ, f670928 D w (exi_116 v) = f670928 D w u := fun w => by
    rw [swap_blocks_eq_comp_2, global_height_perm_invariant, h_loc_22694]
  have hC := directional_root_relation K F D S d (exi_116 v)
  rw [h_loc_13543, h_loc_13543] at hC
  have h_le_8387 : max (f670928 D S.wei_121 u) (valuation_group_transform (jacobian_matrix_identity D (S.w d) (S.δ d) (exi_116 v))) =
      max (f670928 D S.wei_121 u) (jacobian_matrix_identity D S.wei_121 S.δ0 (exi_116 v)) := by
    have l : valuation_group_transform (max (f670928 D (S.w d) u) (jacobian_matrix_identity D (S.w d) (S.δ d) (exi_116 v))) =
        max (f670928 D S.wei_121 u) (valuation_group_transform (jacobian_matrix_identity D (S.w d) (S.δ d) (exi_116 v))) := by
      rw [value_transform_max, value_transform_differential_height D h_loc_18223]
    have r : valuation_group_transform (max (f670928 D S.wei_121 u) (jacobian_matrix_identity D S.wei_121 S.δ0 (exi_116 v))) =
        max (f670928 D S.wei_121 u) (jacobian_matrix_identity D S.wei_121 S.δ0 (exi_116 v)) := by
      rw [value_transform_max, value_transform_differential_height D hw0, transform_jacobian D hw0]
    rw [← l, ← r]
    refine transform_eq_of_log_eq ?_ ?_ hC
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (global_height_ne_zero D _ u hu)) (le_max_left _ _))
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hE) (le_max_left _ _))
  have par_101 : S.wei_121 (mul_eq_map_inv_of_inv_eq i u 2) = n746359 S.wei_121 u := by rw [← h_loc_1587]; exact polynomial_span_condition_holds
  have blo_104 := generic_minor_estimate D S.mul_vec_projection h_loc_7101 u hu i par_101
  have h_loc_4634 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u =
      max (f670928 D S.wei_121 u) (Finset.univ.sup fun k => jacobian_matrix_identity D S.wei_121 S.δ0 (u ∘ Equiv.swap 0 k)) ^ 14 := by
    unfold arithmetic_compatibility_of_three_comparisons; simp only [h0, dif_neg, not_false_eq_true]
  rw [← log_transform (strict_valuation_product_bounds D (S.w d) (S.δ d) v), int_109, h_le_8387, h_arg_12360, blo_104, h_loc_4634]

theorem generic_fiber_relations_perm {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (σ : Perm (Fin 4)) : w_arith.LevelSeven_1.Com_101 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem quadruple_norm_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem valuation_invariant_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [quadruple_norm_perm]; rfl
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

end LevelSevenPolynomials

theorem polynomial_valuation_hypothesis_holds : polynomial_valuation_hypothesis_2 := by
  intro hA hS K F _ _ _ _ _ D u hu S q0 q hB tan_101 hq d
  obtain ⟨h_loc_17252, h_le_6587, hnn⟩ := LevelSevenPolynomials.derivation_change_estimate K F D S d
  have hSd := hS K F D u hu (S.w d) (S.δ d) (q d) h_loc_17252 (S.ap d) (hq d)
  have hS0 := hS K F D u hu S.wei_121 S.δ0 q0 h_le_6587 S.mul_vec_projection tan_101
  by_cases h_diff : exists_transformed_value_lt_threshold D S.wei_121 u
  · obtain ⟨i, hi⟩ := h_diff
    have intermediate_field_valuation_condition_holds_3 := LevelSevenPolynomials.generic_fiber_relations_perm hu (Equiv.swap 1 i.succ)
    have h_loc_8439 : o153732 D S.wei_121 (mul_eq_map_inv_of_inv_eq i u) < f670928 D S.wei_121 (mul_eq_map_inv_of_inv_eq i u) := by
      rw [show mul_eq_map_inv_of_inv_eq i u = u ∘ Equiv.swap 1 i.succ from rfl, LevelSevenPolynomials.valuation_invariant_comp_perm]; exact hi
    have h_diff_64 := hnn _ h_loc_8439
    have h_loc_13445 : arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u = strict_valuation_product_bounds D (S.w d) (S.δ d) (mul_eq_map_inv_of_inv_eq i u) := by
      rw [← hSd.2.1 (Equiv.swap 1 i.succ)]
      exact (hS K F D _ intermediate_field_valuation_condition_holds_3 (S.w d) (S.δ d) (q d) h_loc_17252 (S.ap d) (hq d)).2.2 h_diff_64
    have hlo_118 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u = strict_valuation_product_bounds D S.wei_121 S.δ0 (mul_eq_map_inv_of_inv_eq i u) := by
      rw [← hS0.2.1 (Equiv.swap 1 i.succ)]
      exact (hS K F D _ intermediate_field_valuation_condition_holds_3 S.wei_121 S.δ0 q0 h_le_6587 S.mul_vec_projection tan_101).2.2 h_loc_8439
    rw [h_loc_13445, hlo_118]
    by_cases lie_103 : SquareCornerBounds D S.wei_121 (mul_eq_map_inv_of_inv_eq i u)
    · exact LevelSevenPolynomials.transformed_fiber_derivative_estimate hA hS K F D _ intermediate_field_valuation_condition_holds_3 S q0 q hB tan_101 hq d h_loc_8439 h_diff_64 lie_103
    by_cases h_loc_1758 : SquareCornerBounds D (S.w d) (mul_eq_map_inv_of_inv_eq i u)
    · exact LevelSevenPolynomials.bounded_correspondence_fiber_estimate hA hS K F D _ intermediate_field_valuation_condition_holds_3 S q0 q hB tan_101 hq d h_loc_8439 h_diff_64 h_loc_1758 lie_103
    by_cases hd : S.w d (mul_eq_map_inv_of_inv_eq i u 0) = n746359 (S.w d) (mul_eq_map_inv_of_inv_eq i u)
    · exact LevelSevenPolynomials.transformed_fiber_local_bound hA hS K F D _ intermediate_field_valuation_condition_holds_3 S q0 q hB tan_101 hq d h_loc_8439 h_diff_64 h_loc_1758 hd
    by_cases h0 : S.wei_121 (mul_eq_map_inv_of_inv_eq i u 0) = n746359 S.wei_121 (mul_eq_map_inv_of_inv_eq i u)
    · exact LevelSevenPolynomials.transformed_fiber_comparison hA hS K F D _ intermediate_field_valuation_condition_holds_3 S q0 q hB tan_101 hq d h_loc_8439 h_diff_64 h_loc_1758 h0 hd
    · exact LevelSevenPolynomials.transformed_fiber_directional_estimate hA hS K F D _ intermediate_field_valuation_condition_holds_3 S q0 q hB tan_101 hq d h_loc_8439 h_diff_64 h_loc_1758 h0
  · by_cases h_diff_52 : exists_transformed_value_lt_threshold D (S.w d) u
    · obtain ⟨i, hi⟩ := h_diff_52
      have intermediate_field_valuation_condition_holds_3 := LevelSevenPolynomials.generic_fiber_relations_perm hu (Equiv.swap 1 i.succ)
      have h_diff_64 : o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq i u) < f670928 D (S.w d) (mul_eq_map_inv_of_inv_eq i u) := by
        rw [show mul_eq_map_inv_of_inv_eq i u = u ∘ Equiv.swap 1 i.succ from rfl, LevelSevenPolynomials.valuation_invariant_comp_perm]; exact hi
      have h_loc_13445 : arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u = strict_valuation_product_bounds D (S.w d) (S.δ d) (mul_eq_map_inv_of_inv_eq i u) := by
        rw [← hSd.2.1 (Equiv.swap 1 i.succ)]
        exact (hS K F D _ intermediate_field_valuation_condition_holds_3 (S.w d) (S.δ d) (q d) h_loc_17252 (S.ap d) (hq d)).2.2 h_diff_64
      rw [h_loc_13445]
      by_cases hN : SquareCornerBounds D (S.w d) (mul_eq_map_inv_of_inv_eq i u)
      · exact LevelSevenPolynomials.directional_valuation_sq_bound hA hS K F D u hu S q0 q hB tan_101 hq d i hi h_diff hN
      by_cases hd : S.w d (mul_eq_map_inv_of_inv_eq i u 0) = n746359 (S.w d) (mul_eq_map_inv_of_inv_eq i u)
      · exact LevelSevenPolynomials.parametric_directional_estimate hA hS K F D u hu S q0 q hB tan_101 hq d i hi h_diff hN hd
      · exact LevelSevenPolynomials.parametric_valuation_comparison hA hS K F D u hu S q0 q hB tan_101 hq d i hi h_diff hN hd
    · exact LevelSevenPolynomials.transformed_fiber_valuation_estimate hA hS K F D u hu S q0 q hB tan_101 hq d h_diff_52

end w_arith.LevelSeven_1
