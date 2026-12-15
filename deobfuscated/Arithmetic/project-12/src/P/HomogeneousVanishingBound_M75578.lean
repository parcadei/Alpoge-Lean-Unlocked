import P.SeparatingFormFamily_M29179

noncomputable section

namespace w_arith.distance_configuration_condition

open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1
open Equiv

namespace valued_field_condition_holds

def hom_100 (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (eta_100 γ)

def exists_iterate_close_to_constant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (U g : F) : F :=
  δ g - δ U / U * D g / exists_integral_adjoint_separator D U

def absolute_value_operator_condition {F : Type} [Field F] (N : F → ℝ) (δ : F → F) : Prop :=
  (∀ g h, N (δ (g + h) - δ g - δ h) ≤ N 2 * max (N g) (N h)) ∧
  (∀ g h, N (δ (g * h) - g * δ h - h * δ g) ≤ N 2 * (N g * N h)) ∧ N (δ 2 - 2) ≤ N 2 * N 2

def wt {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) : ℝ :=
  (hom_100 (w (b 0)) * hom_100 (w (b 1))) ^ (1 / 4 : ℝ) / hom_100 (n746359 w b) ^ (1 / 2 : ℝ)

def exists_integral_lift_of_integer (t θ : ℝ) : ℝ := max (max (t * θ ^ (1 / 7 : ℝ)) θ) t

def select_by_norm {F : Type} [Field F] (N : F → ℝ) (b : Fin 4 → F) : F :=
  if N (b 0) < N (b 1) then 1 / 7 else 0

def orbit_approximation {K F : Type} [Field K] [Field F] [Algebra K F] (N : F → ℝ) (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (ω ω' t θ : ℝ) : ℝ :=
  max (t * θ) (max (ω * N (derivation_expansion_with_integral_remainder D δ b (select_by_norm N b))) (ω' * N (derivation_expansion_with_integral_remainder D δ (exi_116 b) (select_by_norm N (exi_116 b)))))

def CommonModulusApproximation_1 {K F : Type} [Field K] [Field F] [Algebra K F] (N : F → ℝ) (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (ω ω' t θ κ : ℝ) : Prop :=
  lam D b ≠ 0 ∧ ω * N (is_term_binary_apply D b) ≤ κ * θ ∧
  ω * N (local_parameter D b (if N (b 0) < N (b 1) then 1 / 7 else 1)) ≤ κ * θ ∧
  (N (b 0) = N (b 1) → N (is_term_binary_apply D b) < 1 ∧ N (2 * eval_to_adjoin D δ b) ≤ t) ∧
  (N (b 2) = N (b 3) → N (exists_iterate_close_to_constant D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) ≤ t ∧
    ω * N (is_term_binary_apply D b) ≤ κ * ω')

theorem exists_lex_coordinates_of_ne_zero {γ : Γ} (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ,
      γ = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  refine ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
  conv_lhs => rw [← WithZero.coe_unzero h]
  rfl

theorem primary_coordinate_mk (r : ℝ) (n : ℤ) :
    eta_100 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [eta_100]

theorem order_of_lex_pair_2 (r : ℝ) (n : ℤ) :
    sum_109 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [sum_109]

theorem lex_value_mul_1 (r r' : ℝ) (n n' : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex (r', n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (r + r', n + n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem first_coordinate_mul_3 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : eta_100 (γ * η) = eta_100 γ + eta_100 η := by
  obtain ⟨r, n, rfl⟩ := exists_lex_coordinates_of_ne_zero hγ
  obtain ⟨r', n', rfl⟩ := exists_lex_coordinates_of_ne_zero hη
  rw [lex_value_mul_1, primary_coordinate_mk, primary_coordinate_mk, primary_coordinate_mk]

theorem homogeneous_vanishing_bound_mul (a b : Γ) : hom_100 (a * b) = hom_100 a * hom_100 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [hom_100]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [hom_100]
  rw [hom_100, hom_100, hom_100, if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb, first_coordinate_mul_3 ha hb,
    Real.exp_add]

theorem vanishing_bound_one : hom_100 (1 : Γ) = 1 := by
  have h := homogeneous_vanishing_bound_mul 1 1
  rw [one_mul] at h
  have hp : hom_100 (1 : Γ) ≠ 0 := by
    rw [hom_100, if_neg one_ne_zero]
    exact Real.exp_ne_zero _
  exact mul_left_cancel₀ hp (h.symm.trans (mul_one _).symm)

theorem real_value_div (a b : Γ) : hom_100 (a / b) = hom_100 a / hom_100 b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [hom_100]
  have hi : hom_100 b⁻¹ * hom_100 b = 1 := by
    rw [← homogeneous_vanishing_bound_mul, inv_mul_cancel₀ hb, vanishing_bound_one]
  rw [div_eq_mul_inv, homogeneous_vanishing_bound_mul, div_eq_mul_inv, eq_inv_of_mul_eq_one_left hi]

theorem real_value_pow (a : Γ) (n : ℕ) : hom_100 (a ^ n) = hom_100 a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, vanishing_bound_one]
  | succ n ih => rw [pow_succ, pow_succ, homogeneous_vanishing_bound_mul, ih]

theorem homogeneous_bound_nonneg (a : Γ) : 0 ≤ hom_100 a := by
  unfold hom_100
  split_ifs
  · exact le_refl 0
  · exact (Real.exp_pos _).le

theorem vanishing_bound_eq_zero_iff (a : Γ) : hom_100 a = 0 ↔ a = 0 := by
  unfold hom_100
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e (Real.exp_ne_zero _), fun e => absurd e h⟩

theorem first_coordinate_monotone {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) (h : γ ≤ η) : eta_100 γ ≤ eta_100 η := by
  obtain ⟨r, n, rfl⟩ := exists_lex_coordinates_of_ne_zero hγ
  obtain ⟨r', n', rfl⟩ := exists_lex_coordinates_of_ne_zero hη
  rw [primary_coordinate_mk, primary_coordinate_mk]
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem vanishing_bound_mono {a b : Γ} (h : a ≤ b) : hom_100 a ≤ hom_100 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [(vanishing_bound_eq_zero_iff 0).2 rfl]
    exact homogeneous_bound_nonneg b
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm h zero_le)
  rw [hom_100, hom_100, if_neg ha, if_neg hb]
  exact Real.exp_le_exp.2 (first_coordinate_monotone ha hb h)

theorem lt_of_real_value_lt {a b : Γ} (h : hom_100 a < hom_100 b) : a < b :=
  not_le.1 fun h' => absurd h (not_lt.2 (vanishing_bound_mono h'))

theorem vanishing_bound_max (a b : Γ) : hom_100 (max a b) = max (hom_100 a) (hom_100 b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (vanishing_bound_mono h)]
  · rw [max_eq_left h, max_eq_left (vanishing_bound_mono h)]

theorem first_eq_iff_real_value_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 a = eta_100 b ↔ hom_100 a = hom_100 b := by
  rw [hom_100, hom_100, if_neg ha, if_neg hb]
  exact Real.exp_eq_exp.symm

theorem le_of_order_le_of_real_value_le {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : sum_109 a = sum_109 b)
    (hs : hom_100 a ≤ hom_100 b) : a ≤ b := by
  rw [hom_100, hom_100, if_neg ha, if_neg hb, Real.exp_le_exp] at hs
  obtain ⟨r, n, rfl⟩ := exists_lex_coordinates_of_ne_zero ha
  obtain ⟨r', n', rfl⟩ := exists_lex_coordinates_of_ne_zero hb
  rw [primary_coordinate_mk, primary_coordinate_mk] at hs
  rw [order_of_lex_pair_2, order_of_lex_pair_2] at ho
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases hs.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem exists_zero_order_of_pos (r : ℝ) (hr : 0 < r) : ∃ a : Γ, a ≠ 0 ∧ sum_109 a = 0 ∧ hom_100 a = r := by
  refine ⟨((Multiplicative.ofAdd (toLex (Real.log r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ),
    WithZero.coe_ne_zero, ?_, ?_⟩
  · rw [order_of_lex_pair_2, neg_zero]
  · rw [hom_100, if_neg WithZero.coe_ne_zero, primary_coordinate_mk, Real.exp_log hr]

theorem real_value_add_le_max {F : Type} [Field F] (w : Valuation F Γ) (g h : F) :
    hom_100 (w (g + h)) ≤ max (hom_100 (w g)) (hom_100 (w h)) := by
  rw [← vanishing_bound_max]
  exact vanishing_bound_mono (w.map_add g h)

theorem exists_nonarchimedean_absolute_value (F : Type) [Field F] (w : Valuation F Γ) :
    ∃ N : AbsoluteValue F ℝ, IsNonarchimedean N ∧ ∀ g, N g = hom_100 (w g) := by
  refine ⟨{ toFun := fun g => hom_100 (w g)
            map_mul' := fun g h => by
              show hom_100 (w (g * h)) = hom_100 (w g) * hom_100 (w h)
              rw [w.map_mul, homogeneous_vanishing_bound_mul]
            nonneg' := fun g => homogeneous_bound_nonneg _
            eq_zero' := fun g => by
              show hom_100 (w g) = 0 ↔ g = 0
              rw [vanishing_bound_eq_zero_iff, Valuation.zero_iff]
            add_le' := fun g h => by
              show hom_100 (w (g + h)) ≤ hom_100 (w g) + hom_100 (w h)
              exact (real_value_add_le_max w g h).trans
                (max_le_add_of_nonneg (homogeneous_bound_nonneg _) (homogeneous_bound_nonneg _)) },
    fun g h => real_value_add_le_max w g h, fun g => rfl⟩

theorem real_operator_condition_of_fiber_estimate (F : Type) [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : WeightedFiberEstimate 2 w δ) : absolute_value_operator_condition (fun g => hom_100 (w g)) δ := by
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := vanishing_bound_mono (hA.add g h)
    simp only [Nat.cast_ofNat] at this
    rwa [homogeneous_vanishing_bound_mul, vanishing_bound_max] at this
  · have := vanishing_bound_mono (hA.mul g h)
    simp only [Nat.cast_ofNat] at this
    rwa [homogeneous_vanishing_bound_mul, homogeneous_vanishing_bound_mul] at this
  · have := vanishing_bound_mono hA.prime
    simp only [Nat.cast_ofNat] at this
    rwa [homogeneous_vanishing_bound_mul] at this

theorem tuple_max_attained_and_bounds (F : Type) [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    (∃ i, n746359 w b = w (b i)) ∧ ∀ j, w (b j) ≤ n746359 w b := by
  refine ⟨?_, fun j => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (b i))
    exact ⟨i, hi⟩
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem real_value_directional_eq_base (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : F) : hom_100 (S.w d g) = hom_100 (S.wei_121 g) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [hom_100, hom_100, if_neg ((Valuation.ne_zero_iff _).2 hg), if_neg ((Valuation.ne_zero_iff _).2 hg),
    S.size d g]

theorem homogeneous_bound_properties :
    (∀ a b : Γ, hom_100 (a * b) = hom_100 a * hom_100 b) ∧ (∀ a b : Γ, hom_100 (a / b) = hom_100 a / hom_100 b) ∧
    (∀ (a : Γ) (n : ℕ), hom_100 (a ^ n) = hom_100 a ^ n) ∧ (∀ a : Γ, 0 ≤ hom_100 a) ∧
    (∀ a : Γ, hom_100 a = 0 ↔ a = 0) ∧ (∀ a b : Γ, a ≤ b → hom_100 a ≤ hom_100 b) ∧
    (∀ a b : Γ, hom_100 a < hom_100 b → a < b) ∧ (∀ a b : Γ, hom_100 (max a b) = max (hom_100 a) (hom_100 b)) ∧
    (∀ a b : Γ, a ≠ 0 → b ≠ 0 → (eta_100 a = eta_100 b ↔ hom_100 a = hom_100 b)) ∧
    (∀ a b : Γ, a ≠ 0 → b ≠ 0 → sum_109 a = sum_109 b → hom_100 a ≤ hom_100 b → a ≤ b) ∧
    (∀ r : ℝ, 0 < r → ∃ a : Γ, a ≠ 0 ∧ sum_109 a = 0 ∧ hom_100 a = r) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ),
      ∃ N : AbsoluteValue F ℝ, IsNonarchimedean N ∧ ∀ g, N g = hom_100 (w g)) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ) (δ : F → F),
      WeightedFiberEstimate 2 w δ → absolute_value_operator_condition (fun g => hom_100 (w g)) δ) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ) (b : Fin 4 → F),
      (∃ i, n746359 w b = w (b i)) ∧ ∀ j, w (b j) ≤ n746359 w b) ∧
    (∀ (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
      (S : DirectionalValuationData 2 K F D) d g, hom_100 (S.w d g) = hom_100 (S.wei_121 g)) := by
  exact ⟨homogeneous_vanishing_bound_mul, real_value_div, real_value_pow, homogeneous_bound_nonneg,
    vanishing_bound_eq_zero_iff, fun _ _ h => vanishing_bound_mono h, fun _ _ h => lt_of_real_value_lt h,
    vanishing_bound_max, fun _ _ ha hb => first_eq_iff_real_value_eq ha hb,
    fun _ _ ha hb ho hs => le_of_order_le_of_real_value_le ha hb ho hs, exists_zero_order_of_pos,
    fun F _ w => exists_nonarchimedean_absolute_value F w, fun F _ w δ hA => real_operator_condition_of_fiber_estimate F w δ hA,
    fun F _ w b => tuple_max_attained_and_bounds F w b, fun K F _ _ _ D S d g => real_value_directional_eq_base K F D S d g⟩

theorem abs_sub_le_max {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) : N (a - b) ≤ max (N a) (N b) := by
  rw [sub_eq_add_neg, ← AbsoluteValue.map_neg N b]
  exact hN a (-b)

theorem abs_operator_basic_bounds {F : Type} [Field F] (N : AbsoluteValue F ℝ) (δ : F → F)
    (hδ : absolute_value_operator_condition N δ) : δ 0 = 0 ∧ N (δ 1) ≤ N 2 ∧ ∀ g, N (δ (-g) + δ g) ≤ N 2 * N g := by
  have h0 : δ 0 = 0 := by
    have h := hδ.2.1 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact N.eq_zero.1 (le_antisymm h (N.nonneg _))
  refine ⟨h0, ?_, ?_⟩
  · have h := hδ.2.1 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one]; ring
    rw [e, AbsoluteValue.map_neg, AbsoluteValue.map_one, mul_one, mul_one] at h
    exact h
  · intro g
    have h := hδ.1 g (-g)
    have e : δ (g + -g) - δ g - δ (-g) = -(δ (-g) + δ g) := by rw [add_neg_cancel, h0]; ring
    rw [e, AbsoluteValue.map_neg, AbsoluteValue.map_neg, max_self] at h
    exact h

theorem abs_operator_inv_defect_le {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : absolute_value_operator_condition N δ) (U : F) (hU : U ≠ 0) : N (U * δ U⁻¹ + δ U / U) ≤ N 2 := by
  have h := hδ.2.1 U U⁻¹
  rw [mul_inv_cancel₀ hU, ← map_mul N, mul_inv_cancel₀ hU, AbsoluteValue.map_one,
    mul_one] at h
  have e : U * δ U⁻¹ + δ U / U = δ 1 - (δ 1 - U * δ U⁻¹ - U⁻¹ * δ U) := by
    rw [div_eq_inv_mul]; ring
  rw [e]
  exact (abs_sub_le_max N hN _ _).trans (max_le (abs_operator_basic_bounds N δ hδ).2.1 h)

theorem log_deriv_inv_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (U : F) (hU : U ≠ 0) : exists_integral_adjoint_separator D U⁻¹ = -exists_integral_adjoint_separator D U := by
  unfold exists_integral_adjoint_separator
  rw [D.leibniz_inv, smul_eq_mul]
  field_simp

theorem derivation_remainder_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (c : F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hl : lam D b ≠ 0) :
    derivation_expansion_with_integral_remainder D δ b c = δ (is_term_binary_apply D b) - δ (b 1 / b 3) / (b 1 / b 3) * D (is_term_binary_apply D b) / lam D b +
      c * is_term_binary_apply D b * (δ (b 0 / b 1) / (b 0 / b 1) - is_term_binary_apply D b * (δ (b 1 / b 3) / (b 1 / b 3))) := by
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have hne_103 : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
    unfold lam exists_integral_adjoint_separator; field_simp
  have h_loc_21159 : D (b 0 / b 1) = is_term_binary_apply D b * lam D b * (b 0 / b 1) := by
    unfold is_term_binary_apply exists_integral_adjoint_separator; field_simp
  unfold derivation_expansion_with_integral_remainder eval_to_adjoin sec_103 symbol
  rw [hne_103, h_loc_21159]
  field_simp

theorem derivation_remainder_sub {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (c : F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hl : lam D b ≠ 0) :
    derivation_expansion_with_integral_remainder D δ' b c - derivation_expansion_with_integral_remainder D δ b c =
      (δ' (is_term_binary_apply D b) - δ (is_term_binary_apply D b) - φ * D (is_term_binary_apply D b)) +
      c * is_term_binary_apply D b * ((δ' (b 0 / b 1) - δ (b 0 / b 1) - φ * D (b 0 / b 1)) / (b 0 / b 1)) -
      (δ' (b 1 / b 3) - δ (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
        (local_parameter D b c - is_term_binary_apply D b) := by
  rw [derivation_remainder_eq D δ' b c h2 hb hl, derivation_remainder_eq D δ b c h2 hb hl]
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have hne_103 : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
    unfold lam exists_integral_adjoint_separator; field_simp
  have h_loc_21159 : D (b 0 / b 1) = is_term_binary_apply D b * lam D b * (b 0 / b 1) := by
    unfold is_term_binary_apply exists_integral_adjoint_separator; field_simp
  unfold local_parameter
  rw [hne_103, h_loc_21159]
  field_simp
  ring

theorem weighted_derivative_estimates {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : absolute_value_operator_condition N δ) :
    (δ 0 = 0 ∧ N (δ 1) ≤ N 2 ∧ ∀ g, N (δ (-g) + δ g) ≤ N 2 * N g) ∧
    (∀ U g h, N (exists_iterate_close_to_constant D δ U (g * h) - g * exists_iterate_close_to_constant D δ U h - h * exists_iterate_close_to_constant D δ U g) ≤ N 2 * (N g * N h)) ∧
    (∀ U g h, N (exists_iterate_close_to_constant D δ U (g + h) - exists_iterate_close_to_constant D δ U g - exists_iterate_close_to_constant D δ U h) ≤ N 2 * max (N g) (N h)) ∧
    (∀ U, U ≠ 0 → exists_integral_adjoint_separator D U ≠ 0 → exists_iterate_close_to_constant D δ U U = 0) ∧
    (∀ U g, U ≠ 0 → exists_integral_adjoint_separator D U ≠ 0 → N (exists_iterate_close_to_constant D δ U⁻¹ g - exists_iterate_close_to_constant D δ U g) ≤ N 2 * N (D g / exists_integral_adjoint_separator D U)) ∧
    (∀ (δ' : F → F) (φ : F) (b : Fin 4 → F) (c : F), (∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g) →
      (∀ i, b i ≠ 0) → lam D b ≠ 0 → N c ≤ 1 →
      N (derivation_expansion_with_integral_remainder D δ' b c - derivation_expansion_with_integral_remainder D δ b c) ≤ N 2 * max (N (is_term_binary_apply D b)) (N (local_parameter D b c))) ∧
    (∀ b : Fin 4 → F, (∀ i, b i ≠ 0) → lam D b ≠ 0 →
      N (exists_iterate_close_to_constant D δ (b 1 / b 3) (exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) + derivation_expansion_with_integral_remainder D δ (exi_116 b) 0) ≤
        N 2 * max (N (exists_integral_adjoint_separator D (b 2 / b 3) / lam D b))
          (N (D (exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) / lam D b))) := by
  obtain ⟨h0, h1, hneg⟩ := abs_operator_basic_bounds N δ hδ
  refine ⟨⟨h0, h1, hneg⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U g h
    have e : exists_iterate_close_to_constant D δ U (g * h) - g * exists_iterate_close_to_constant D δ U h - h * exists_iterate_close_to_constant D δ U g =
        δ (g * h) - g * δ h - h * δ g := by
      unfold exists_iterate_close_to_constant; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [e]; exact hδ.2.1 g h
  · intro U g h
    have e : exists_iterate_close_to_constant D δ U (g + h) - exists_iterate_close_to_constant D δ U g - exists_iterate_close_to_constant D δ U h = δ (g + h) - δ g - δ h := by
      unfold exists_iterate_close_to_constant; rw [map_add]; ring
    rw [e]; exact hδ.1 g h
  · intro U hU hom
    have hD : D U ≠ 0 := by intro h; apply hom; unfold exists_integral_adjoint_separator; rw [h, zero_div]
    unfold exists_iterate_close_to_constant exists_integral_adjoint_separator
    field_simp
    ring
  · intro U g hU hom
    have e : exists_iterate_close_to_constant D δ U⁻¹ g - exists_iterate_close_to_constant D δ U g = (U * δ U⁻¹ + δ U / U) * (D g / exists_integral_adjoint_separator D U) := by
      unfold exists_iterate_close_to_constant; rw [log_deriv_inv_2 D U hU, div_inv_eq_mul]; ring
    rw [e, map_mul]
    exact mul_le_mul_of_nonneg_right (abs_operator_inv_defect_le N hN δ hδ U hU) (N.nonneg _)
  · intro δ' φ b c hφ hb hl hc
    have hr : ∀ g, g ≠ 0 → N ((δ' g - δ g - φ * D g) / g) ≤ N 2 := by
      intro g hg
      rw [map_div₀, div_le_iff₀ (N.pos hg)]
      exact hφ g
    have h_loc_7281 : 0 ≤ N 2 := N.nonneg 2
    by_cases h2 : (2 : F) = 0
    · have hN2 : N 2 = 0 := by rw [h2, map_zero]
      have prime_measure_eq_3 : ∀ g, δ' g = δ g + φ * D g := by
        intro g
        have h := hφ g
        rw [hN2, zero_mul] at h
        have h' := N.eq_zero.1 (le_antisymm h (N.nonneg _))
        linear_combination h'
      have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
      have hb1 := hb 1
      have h_mem_2364 := hb 3
      have hne_103 : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
        unfold lam exists_integral_adjoint_separator; field_simp
      have e : derivation_expansion_with_integral_remainder D δ' b c - derivation_expansion_with_integral_remainder D δ b c = 0 := by
        unfold derivation_expansion_with_integral_remainder
        simp only [prime_measure_eq_3, h2, mul_zero, zero_mul, add_zero]
        rw [hne_103]
        field_simp
        ring
      rw [e, map_zero, hN2, zero_mul]
    · rw [derivation_remainder_sub D δ δ' φ b c h2 hb hl]
      have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
      have ha : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
      have hA := hφ (is_term_binary_apply D b)
      have hB := hr _ ha
      have hC := hr _ hx
      have int_109 := abs_sub_le_max N hN (local_parameter D b c) (is_term_binary_apply D b)
      refine (abs_sub_le_max N hN _ _).trans (max_le ((hN _ _).trans (max_le ?_ ?_)) ?_)
      · exact hA.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) h_loc_7281)
      · rw [map_mul, map_mul]
        calc N c * N (is_term_binary_apply D b) * N ((δ' (b 0 / b 1) - δ (b 0 / b 1) - φ * D (b 0 / b 1)) /
              (b 0 / b 1)) ≤ 1 * N (is_term_binary_apply D b) * N 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc (N.nonneg _)) hB (N.nonneg _)
                (mul_nonneg zero_le_one (N.nonneg _))
          _ = N 2 * N (is_term_binary_apply D b) := by ring
          _ ≤ N 2 * max (N (is_term_binary_apply D b)) (N (local_parameter D b c)) :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) h_loc_7281
      · rw [map_mul]
        calc _ ≤ N 2 * max (N (local_parameter D b c)) (N (is_term_binary_apply D b)) := mul_le_mul hC int_109 (N.nonneg _) h_loc_7281
          _ = _ := by rw [max_comm]
  · intro b hb hl
    have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
    have hx' : exi_116 b 1 / exi_116 b 3 = (b 1 / b 3)⁻¹ := by simp [exi_116]
    have ha' : exi_116 b 0 / exi_116 b 1 = b 2 / b 3 := by simp [exi_116]
    have h_lt_96 : lam D (exi_116 b) = -lam D b := by
      unfold lam; rw [hx', log_deriv_inv_2 D _ hx]
    have h_mem_922 : is_term_binary_apply D (exi_116 b) = -(exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) := by
      unfold is_term_binary_apply; rw [ha', h_lt_96, div_neg]
    have e : exists_iterate_close_to_constant D δ (b 1 / b 3) (exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) + derivation_expansion_with_integral_remainder D δ (exi_116 b) 0 =
        (δ (-(exists_integral_adjoint_separator D (b 2 / b 3) / lam D b)) + δ (exists_integral_adjoint_separator D (b 2 / b 3) / lam D b)) -
        ((b 1 / b 3) * δ (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) *
          (D (exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) / lam D b) := by
      unfold exists_iterate_close_to_constant derivation_expansion_with_integral_remainder
      rw [h_mem_922, hx', h_lt_96, map_neg, div_inv_eq_mul, show exists_integral_adjoint_separator D (b 1 / b 3) = lam D b from rfl]
      ring
    rw [e]
    refine (abs_sub_le_max N hN _ _).trans (max_le ?_ ?_)
    · exact (hneg _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (N.nonneg _))
    · rw [map_mul]
      exact mul_le_mul (abs_operator_inv_defect_le N hN δ hδ _ hx) (le_max_right _ _) (N.nonneg _)
        (N.nonneg _)

theorem derivation_div_of_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hh : h ≠ 0) : D (g / h) = (D g * h - g * D h) / h ^ 2 := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem binary_application_formulas {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) :
    lam D b = (D (b 1) * b 3 - b 1 * D (b 3)) / (b 1 * b 3) ∧
    is_term_binary_apply D b = (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 / (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) ∧
    D (is_term_binary_apply D b) = (((D (D (b 0)) * b 1 - b 0 * D (D (b 1))) * b 3 +
        (D (b 0) * b 1 - b 0 * D (b 1)) * D (b 3)) * (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) -
      (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 * (D (b 0) * (D (b 1) * b 3 - b 1 * D (b 3)) +
        b 0 * (D (D (b 1)) * b 3 - b 1 * D (D (b 3))))) /
      (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) ^ 2 := by
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have hl : lam D b = (D (b 1) * b 3 - b 1 * D (b 3)) / (b 1 * b 3) := by
    unfold lam exists_integral_adjoint_separator
    rw [derivation_div_of_ne_zero D _ _ h3]
    field_simp
  have ht : is_term_binary_apply D b =
      (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 / (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) := by
    unfold is_term_binary_apply
    rw [hl]
    unfold exists_integral_adjoint_separator
    rw [derivation_div_of_ne_zero D _ _ h1]
    by_cases hQ : D (b 1) * b 3 - b 1 * D (b 3) = 0
    · rw [hQ]; simp
    · field_simp
  refine ⟨hl, ht, ?_⟩
  rw [ht]
  by_cases hQ : D (b 1) * b 3 - b 1 * D (b 3) = 0
  · rw [hQ]; simp
  · have hM : b 0 * (D (b 1) * b 3 - b 1 * D (b 3)) ≠ 0 := mul_ne_zero h0 hQ
    rw [derivation_div_of_ne_zero D _ _ hM]
    simp only [Derivation.leibniz, map_sub, smul_eq_mul]
    ring

theorem swapped_binary_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (c : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) :
    (∑ i, b i = 0 → is_term_binary_apply D (exi_116 b) = (b 0 * is_term_binary_apply D b + (b 0 + b 1)) / b 2 ∧
      local_parameter D (exi_116 b) 1 = -(b 0 / b 2) * local_parameter D b 1) ∧
    (1 + is_term_binary_apply D b ≠ 0 → is_term_binary_apply D (b ∘ Equiv.swap (0 : Fin 4) 1) = -(is_term_binary_apply D b / (1 + is_term_binary_apply D b)) ∧
      local_parameter D (b ∘ Equiv.swap (0 : Fin 4) 1) c =
        -(local_parameter D b 1 / (1 + is_term_binary_apply D b) ^ 3) + (c - 1) * (is_term_binary_apply D b / (1 + is_term_binary_apply D b)) ^ 2) ∧
    (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b ≠ 0 →
      is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3) = is_term_binary_apply D b / (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) ∧
      local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) c =
        (local_parameter D b c - is_term_binary_apply D b * (exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) +
          is_term_binary_apply D b * (D (exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) / lam D b) / (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b)) /
          (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) ^ 2) ∧
    (b 0 + b 1 ≠ 0 →
      b 1 * distinguished_field_element_5 D δ b / lam D b = -(exists_iterate_close_to_constant D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) / 2) := by
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  obtain ⟨analytic_at_of_local_condition, t0, d0⟩ := binary_application_formulas D b hb
  have ha : ∀ i, exi_116 b i ≠ 0 := by
    intro i; fin_cases i <;> simp [exi_116, hb]
  obtain ⟨l1, t1, d1⟩ := binary_application_formulas D (exi_116 b) ha
  have h_loc_10021 : exi_116 b 0 = b 2 := rfl
  have h_loc_17672 : exi_116 b 1 = b 3 := rfl
  have h_loc_22439 : exi_116 b 3 = b 1 := rfl
  rw [h_loc_10021, h_loc_17672, h_loc_22439] at t1 d1
  rw [h_loc_17672, h_loc_22439] at l1
  obtain ⟨q, h_loc_3709⟩ : ∃ q, q = D (b 1) * b 3 - b 1 * D (b 3) := ⟨_, rfl⟩
  have hqa : D (b 3) * b 1 - b 3 * D (b 1) = -q := by rw [h_loc_3709]; ring
  rw [← h_loc_3709] at analytic_at_of_local_condition t0 d0
  rw [hqa] at l1 t1 d1
  have hq : q ≠ 0 := by
    intro h; apply hl; rw [analytic_at_of_local_condition, h, zero_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs
    rw [Fin.sum_univ_four] at hs
    have hd : D (b 0) + D (b 1) + D (b 2) + D (b 3) = 0 := by
      have := congrArg D hs
      simpa [map_add] using this
    have he : D (D (b 0)) + D (D (b 1)) + D (D (b 2)) + D (D (b 3)) = 0 := by
      have := congrArg D hd
      simpa [map_add] using this
    have hx2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination hs
    have has_deriv_at_linear_mul_difference : D (b 2) = -(D (b 0) + D (b 1) + D (b 3)) := by linear_combination hd
    have intertwine_transformed_operator : D (D (b 2)) = -(D (D (b 0)) + D (D (b 1)) + D (D (b 3))) := by
      linear_combination he
    unfold local_parameter
    rw [d1, d0, t1, t0, l1, analytic_at_of_local_condition]
    constructor
    · field_simp
      rw [h_loc_3709, has_deriv_at_linear_mul_difference, hx2]
      ring
    · field_simp
      rw [h_loc_3709, intertwine_transformed_operator, has_deriv_at_linear_mul_difference, hx2]
      ring
  · intro h1t
    have hs' : ∀ i, (b ∘ Equiv.swap (0 : Fin 4) 1) i ≠ 0 := fun i => hb _
    obtain ⟨exists_square_decomposition_of_quartic, t2, d2⟩ := binary_application_formulas D (b ∘ Equiv.swap (0 : Fin 4) 1) hs'
    have h_loc_9358 : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 = b 1 := by simp
    have finite_list_principle : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 := by simp
    have integrality_of_principle : (b ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 3 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    rw [h_loc_9358, finite_list_principle, integrality_of_principle] at t2 d2
    rw [finite_list_principle, integrality_of_principle] at exists_square_decomposition_of_quartic
    obtain ⟨r, hrd⟩ : ∃ r, r = D (b 0) * b 3 - b 0 * D (b 3) := ⟨_, rfl⟩
    rw [← hrd] at t2 d2 exists_square_decomposition_of_quartic
    have h_loc_7839 : 1 + is_term_binary_apply D b = b 1 * r / (b 0 * q) := by
      rw [t0]
      field_simp
      rw [hrd, h_loc_3709]
      ring
    have hr : r ≠ 0 := by
      intro h; apply h1t; rw [h_loc_7839, h, mul_zero, zero_div]
    unfold local_parameter
    rw [h_loc_7839, d2, d0, t2, t0, exists_square_decomposition_of_quartic, analytic_at_of_local_condition]
    constructor
    · field_simp
      subst h_loc_3709 hrd
      ring
    · field_simp
      subst h_loc_3709 hrd
      ring
  · intro h1t
    have hs' : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
    obtain ⟨exi_119, matrix_submodule_bound_combined, d3⟩ := binary_application_formulas D (b ∘ Equiv.swap (2 : Fin 4) 3) hs'
    have h_loc_9358 : (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    have finite_list_principle : (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    have integrality_of_principle : (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by simp
    rw [h_loc_9358, finite_list_principle, integrality_of_principle] at matrix_submodule_bound_combined d3
    rw [finite_list_principle, integrality_of_principle] at exi_119
    obtain ⟨s, module_condition_of_valuation_and_aut⟩ : ∃ s, s = D (b 1) * b 2 - b 1 * D (b 2) := ⟨_, rfl⟩
    rw [← module_condition_of_valuation_and_aut] at matrix_submodule_bound_combined d3 exi_119
    have h_loc_9423 : exists_integral_adjoint_separator D (b 2 / b 3) / lam D b = -is_term_binary_apply D (exi_116 b) := by
      rw [t1, analytic_at_of_local_condition]
      unfold exists_integral_adjoint_separator
      rw [derivation_div_of_ne_zero D _ _ h3]
      field_simp
    have h1B : 1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b = b 3 * s / (b 2 * q) := by
      rw [h_loc_9423, t1]
      field_simp
      rw [module_condition_of_valuation_and_aut, h_loc_3709]
      ring
    have hs0 : s ≠ 0 := by
      intro h; apply h1t; rw [h1B, h, mul_zero, zero_div]
    unfold local_parameter
    rw [h1B, h_loc_9423, map_neg, d3, d1, d0, matrix_submodule_bound_combined, t1, t0, exi_119, analytic_at_of_local_condition]
    constructor
    · field_simp
    · field_simp
      subst h_loc_3709 module_condition_of_valuation_and_aut
      ring
  · intro hei_103
    have hU : D (b 1 / b 3) ≠ 0 := by
      intro h; apply hl; unfold lam exists_integral_adjoint_separator; rw [h, zero_div]
    unfold distinguished_field_element_5 sec_103 symbol exists_iterate_close_to_constant lam exists_integral_adjoint_separator
    field_simp
    ring

theorem nonarchimedean_add_sub_bound {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x + y) ≤ B ∧ N (x - y) ≤ B :=
  ⟨(hN x y).trans (max_le hx hy), by
    rw [sub_eq_add_neg]; exact (hN x (-y)).trans (max_le hx (by rwa [AbsoluteValue.map_neg]))⟩

theorem determinant_expansion_identity {F : Type} [Field F] (m : F → F) (U s v0 v2 is_term_binary_apply h_arg_6248 Y Y' : F)
    (height_cons_one_le_sum : v0 = s - U) (polynomial_span_condition_holds : v2 = -(1 + s)) (hU : m U = 0) (hY : Y = m is_term_binary_apply) (h0 : m 0 = 0)
    (hG : v2 * h_arg_6248 = v0 * is_term_binary_apply + s) :
    U * Y - Y' - (1 + is_term_binary_apply + h_arg_6248) * m s - s * (Y + Y') =
      (1 + s) * (m h_arg_6248 - Y') +
        h_arg_6248 * (m 1 + (m (v2 + (1 + s)) - m v2 - m (1 + s)) + (m (1 + s) - m 1 - m s)) -
        (m (v2 * h_arg_6248) - v2 * m h_arg_6248 - h_arg_6248 * m v2) - is_term_binary_apply * (m (v0 + U) - m v0 - m U) +
        (m (v0 * is_term_binary_apply) - v0 * m is_term_binary_apply - is_term_binary_apply * m v0) + (m (v0 * is_term_binary_apply + s) - m (v0 * is_term_binary_apply) - m s) := by
  have e1 : m (v2 * h_arg_6248) = m (v0 * is_term_binary_apply + s) := by rw [hG]
  have e2 : m (v0 + U) = m s := by rw [height_cons_one_le_sum, sub_add_cancel]
  have spe_100 : m (v2 + (1 + s)) = 0 := by rw [polynomial_span_condition_holds, neg_add_cancel, h0]
  rw [e1, e2, spe_100, hU, hY]
  subst height_cons_one_le_sum polynomial_span_condition_holds
  ring

theorem absolute_bound_of_sum_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : absolute_value_operator_condition N δ)
    (u : Fin 4 → F) (hs : ∑ i, u i = 0) (hu : ∀ i, u i ≠ 0) (hn : ∀ i, N (u i) = N (u 3))
    (hl : lam D u ≠ 0) :
    N (u 1 / u 3 * derivation_expansion_with_integral_remainder D δ u 0 - derivation_expansion_with_integral_remainder D δ (exi_116 u) 0 -
        (1 + is_term_binary_apply D u + is_term_binary_apply D (exi_116 u)) * exists_iterate_close_to_constant D δ (u 1 / u 3) ((u 0 + u 1) / u 3) -
        (u 0 + u 1) / u 3 * (derivation_expansion_with_integral_remainder D δ u 0 + derivation_expansion_with_integral_remainder D δ (exi_116 u) 0)) ≤
      N 2 * max (max (N (is_term_binary_apply D u)) (N (is_term_binary_apply D (exi_116 u))))
        (max (N ((u 0 + u 1) / u 3)) (N (D (is_term_binary_apply D (exi_116 u)) / lam D u))) := by
  obtain ⟨⟨prime_bound_le, hδ1, -⟩, hmul, log_height_add_le_of_finrank_le, h_loc_12483, hinv, -, -⟩ := weighted_derivative_estimates D N hN δ hδ
  obtain ⟨hC, -, -, -⟩ := swapped_binary_expression D δ u 0 hu hl
  have size_le_theta_pow : 0 < N (u 3) := N.pos (hu 3)
  have hq : ∀ i, N (u i / u 3) = 1 := fun i => by
    rw [map_div₀, hn i, div_self size_le_theta_pow.ne']
  have hs1 : N ((u 0 + u 1) / u 3) ≤ 1 := by
    rw [map_div₀, div_le_one size_le_theta_pow]
    exact (hN _ _).trans (max_le (hn 0).le (hn 1).le)
  have h1s : N (1 + (u 0 + u 1) / u 3) ≤ 1 :=
    (hN _ _).trans (max_le (by rw [map_one]) hs1)
  have h_loc_10578 : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← hs, Fin.sum_univ_four]
  have hY' : derivation_expansion_with_integral_remainder D δ (exi_116 u) 0 = exists_iterate_close_to_constant D δ (u 1 / u 3)⁻¹ (is_term_binary_apply D (exi_116 u)) := by
    have a1 : exi_116 u 1 = u 3 := rfl
    have a3 : exi_116 u 3 = u 1 := rfl
    simp only [derivation_expansion_with_integral_remainder, exists_iterate_close_to_constant, lam, a1, a3, inv_div, zero_mul, add_zero]
  have key := determinant_expansion_identity (exists_iterate_close_to_constant D δ (u 1 / u 3)) (u 1 / u 3) ((u 0 + u 1) / u 3) (u 0 / u 3)
    (u 2 / u 3) (is_term_binary_apply D u) (is_term_binary_apply D (exi_116 u)) (derivation_expansion_with_integral_remainder D δ u 0) (derivation_expansion_with_integral_remainder D δ (exi_116 u) 0)
    (by rw [add_div]; ring)
    (by field_simp [hu 3]; linear_combination hsum)
    (h_loc_12483 _ h_loc_10578 hl)
    (by simp only [derivation_expansion_with_integral_remainder, exists_iterate_close_to_constant, lam, zero_mul, add_zero])
    (by simp only [exists_iterate_close_to_constant, prime_bound_le, map_zero, zero_div, mul_zero, sub_zero])
    (by rw [(hC hs).1]; field_simp [hu 2, hu 3])
  rw [key]
  set M := max (max (N (is_term_binary_apply D u)) (N (is_term_binary_apply D (exi_116 u))))
    (max (N ((u 0 + u 1) / u 3)) (N (D (is_term_binary_apply D (exi_116 u)) / lam D u))) with hM
  have t0 : 0 ≤ N 2 := N.nonneg 2
  have hA : N (is_term_binary_apply D u) ≤ M := le_max_left _ _ |>.trans (le_max_left _ _)
  have hA' : N (is_term_binary_apply D (exi_116 u)) ≤ M := le_max_right _ _ |>.trans (le_max_left _ _)
  have hS : N ((u 0 + u 1) / u 3) ≤ M := le_max_left _ _ |>.trans (le_max_right _ _)
  have h_loc_1639 : N (D (is_term_binary_apply D (exi_116 u)) / lam D u) ≤ M := le_max_right _ _ |>.trans (le_max_right _ _)
  have first_period_eq : 0 ≤ M := (N.nonneg _).trans hA
  have T1 : N ((1 + (u 0 + u 1) / u 3) *
      (exists_iterate_close_to_constant D δ (u 1 / u 3) (is_term_binary_apply D (exi_116 u)) - derivation_expansion_with_integral_remainder D δ (exi_116 u) 0)) ≤ N 2 * M := by
    rw [map_mul, hY', AbsoluteValue.map_sub]
    have := hinv (u 1 / u 3) (is_term_binary_apply D (exi_116 u)) h_loc_10578 hl
    calc _ ≤ 1 * (N 2 * M) := by
          apply mul_le_mul h1s (this.trans (mul_le_mul_of_nonneg_left h_loc_1639 t0))
            (N.nonneg _) zero_le_one
      _ = _ := one_mul _
  have hm1 : N (exists_iterate_close_to_constant D δ (u 1 / u 3) 1) ≤ N 2 := by
    simp only [exists_iterate_close_to_constant, Derivation.map_one_eq_zero, mul_zero, zero_div, sub_zero]
    exact hδ1
  have adjoint_translation_formula : N (is_term_binary_apply D (exi_116 u) * (exists_iterate_close_to_constant D δ (u 1 / u 3) 1 +
      (exists_iterate_close_to_constant D δ (u 1 / u 3) (u 2 / u 3 + (1 + (u 0 + u 1) / u 3)) -
        exists_iterate_close_to_constant D δ (u 1 / u 3) (u 2 / u 3) -
        exists_iterate_close_to_constant D δ (u 1 / u 3) (1 + (u 0 + u 1) / u 3)) +
      (exists_iterate_close_to_constant D δ (u 1 / u 3) (1 + (u 0 + u 1) / u 3) - exists_iterate_close_to_constant D δ (u 1 / u 3) 1 -
        exists_iterate_close_to_constant D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))) ≤ N 2 * M := by
    rw [map_mul, mul_comm (N 2)]
    refine mul_le_mul hA' ?_ (N.nonneg _) first_period_eq
    have integral_polynomial_hypothesis_of_aux_conditions := (log_height_add_le_of_finrank_le (u 1 / u 3) (u 2 / u 3) (1 + (u 0 + u 1) / u 3)).trans
      (mul_le_of_le_one_right t0 (max_le (hq 2).le h1s))
    have eval_zero_combination_eq_sq := (log_height_add_le_of_finrank_le (u 1 / u 3) 1 ((u 0 + u 1) / u 3)).trans
      (mul_le_of_le_one_right t0 (max_le (map_one N).le hs1))
    exact (nonarchimedean_add_sub_bound N hN (nonarchimedean_add_sub_bound N hN hm1 integral_polynomial_hypothesis_of_aux_conditions).1 eval_zero_combination_eq_sq).1
  have AdjointGeneratingTriple : N (exists_iterate_close_to_constant D δ (u 1 / u 3) (u 2 / u 3 * is_term_binary_apply D (exi_116 u)) -
      u 2 / u 3 * exists_iterate_close_to_constant D δ (u 1 / u 3) (is_term_binary_apply D (exi_116 u)) -
      is_term_binary_apply D (exi_116 u) * exists_iterate_close_to_constant D δ (u 1 / u 3) (u 2 / u 3)) ≤ N 2 * M := by
    refine (hmul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ t0)
    rw [hq 2, one_mul]; exact hA'
  have multivariate_polynomial_condition_29 : N (is_term_binary_apply D u * (exists_iterate_close_to_constant D δ (u 1 / u 3) (u 0 / u 3 + u 1 / u 3) -
      exists_iterate_close_to_constant D δ (u 1 / u 3) (u 0 / u 3) - exists_iterate_close_to_constant D δ (u 1 / u 3) (u 1 / u 3))) ≤ N 2 * M := by
    rw [map_mul, mul_comm (N 2)]
    refine mul_le_mul hA ?_ (N.nonneg _) first_period_eq
    exact (log_height_add_le_of_finrank_le _ _ _).trans (mul_le_of_le_one_right t0 (max_le (hq 0).le (hq 1).le))
  have T5 : N (exists_iterate_close_to_constant D δ (u 1 / u 3) (u 0 / u 3 * is_term_binary_apply D u) -
      u 0 / u 3 * exists_iterate_close_to_constant D δ (u 1 / u 3) (is_term_binary_apply D u) - is_term_binary_apply D u * exists_iterate_close_to_constant D δ (u 1 / u 3) (u 0 / u 3)) ≤
      N 2 * M := by
    refine (hmul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ t0)
    rw [hq 0, one_mul]; exact hA
  have prime_local_pairing_lower_bounds : N (exists_iterate_close_to_constant D δ (u 1 / u 3) (u 0 / u 3 * is_term_binary_apply D u + (u 0 + u 1) / u 3) -
      exists_iterate_close_to_constant D δ (u 1 / u 3) (u 0 / u 3 * is_term_binary_apply D u) - exists_iterate_close_to_constant D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      N 2 * M := by
    refine (log_height_add_le_of_finrank_le _ _ _).trans (mul_le_mul_of_nonneg_left (max_le ?_ hS) t0)
    rw [map_mul, hq 0, one_mul]; exact hA
  exact (nonarchimedean_add_sub_bound N hN (nonarchimedean_add_sub_bound N hN (nonarchimedean_add_sub_bound N hN (nonarchimedean_add_sub_bound N hN
    (nonarchimedean_add_sub_bound N hN T1 adjoint_translation_formula).1 AdjointGeneratingTriple).2 multivariate_polynomial_condition_29).2 T5).1 prime_local_pairing_lower_bounds).1

theorem nonarchimedean_add_le_2 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x + y) ≤ B :=
  (hN x y).trans (sup_le hx hy)

theorem nonarchimedean_sub_le_of_le {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x - y) ≤ B := by
  rw [sub_eq_add_neg]
  exact nonarchimedean_add_le_2 hN hx (by rwa [AbsoluteValue.map_neg])

theorem abs_one_add_eq_one_2 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {t : F} (ht : N t < 1) : N (1 + t) = 1 := by
  apply le_antisymm
  · exact (hN 1 t).trans (sup_le (by simp) ht.le)
  · by_contra h0
    have h := not_le.mp h0
    have h1 := hN (1 + t) (-t)
    simp only [add_neg_cancel_right, AbsoluteValue.map_neg, AbsoluteValue.map_one] at h1
    exact absurd h1 (not_le.mpr (max_lt h ht))

theorem twice_section_factor_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) (h_loc_17854 : D h ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * (sec_103 D δ g h / exists_integral_adjoint_separator D h) = δ g / g - δ h / h * (exists_integral_adjoint_separator D g / exists_integral_adjoint_separator D h) := by
  unfold sec_103 symbol exists_integral_adjoint_separator
  field_simp

theorem abs_operator_one_le {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : absolute_value_operator_condition N δ) : N (δ 1) ≤ N 2 := by
  have h := hδ.2.1 1 1
  simp only [one_mul, AbsoluteValue.map_one, mul_one] at h
  rwa [sub_self, zero_sub, AbsoluteValue.map_neg] at h

theorem operator_neg_error_le {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : absolute_value_operator_condition N δ) (g : F) : N (δ (-g) + δ g) ≤ N 2 * N g := by
  have h0 : δ 0 = 0 := by
    have h := hδ.1 0 0
    simp only [add_zero, AbsoluteValue.map_zero, max_self, mul_zero] at h
    have h' : δ 0 - δ 0 - δ 0 = 0 := (AbsoluteValue.nonpos_iff N).mp h
    linear_combination -h'
  have h := hδ.1 g (-g)
  rw [add_neg_cancel, h0, AbsoluteValue.map_neg, max_self] at h
  calc N (δ (-g) + δ g) = N (0 - δ g - δ (-g)) := by
        rw [← AbsoluteValue.map_neg]; congr 1; ring
    _ ≤ N 2 * N g := h

theorem log_product_error_le_1 {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : absolute_value_operator_condition N δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    N (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ N 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, div_le_iff₀ (mul_pos (N.pos hg) (N.pos hh))]
  exact hδ.2.1 g h

theorem abs_log_operator_inv_add_le {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {δ : F → F} (hδ : absolute_value_operator_condition N δ) {g : F} (hg : g ≠ 0) :
    N (δ g⁻¹ / g⁻¹ + δ g / g) ≤ N 2 := by
  have h := hδ.2.1 g g⁻¹
  rw [mul_inv_cancel₀ hg, map_inv₀, mul_inv_cancel₀ ((N.pos hg).ne'), mul_one] at h
  have e : δ g⁻¹ / g⁻¹ + δ g / g = δ 1 - (δ 1 - g * δ g⁻¹ - g⁻¹ * δ g) := by
    field_simp
    ring
  rw [e]
  exact nonarchimedean_sub_le_of_le hN (abs_operator_one_le hδ) h

theorem operator_neg_div_one_add_error_le {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {δ : F → F} (hδ : absolute_value_operator_condition N δ) {t : F} (ht : N t < 1) :
    N (δ (-t / (1 + t)) + δ t / (1 + t) ^ 2) ≤ N 2 * N t := by
  have hs := abs_one_add_eq_one_2 hN ht
  have hs0 : (1 + t) ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at hs
    exact zero_ne_one hs
  have hi : N (1 + t)⁻¹ = 1 := by rw [map_inv₀, hs, inv_one]
  have exc_101 : 0 ≤ N t := N.nonneg t
  have mem_base_of_mem_dvr_localizations : N t ≤ 1 := ht.le
  have decode_assignment := hδ.2.1 (-t) (1 + t)⁻¹
  rw [AbsoluteValue.map_neg, hi, mul_one] at decode_assignment
  have E2 := operator_neg_error_le hδ t
  have indexed_polynomial_row := abs_log_operator_inv_add_le hN hδ hs0
  have finitary_prime_condition := hδ.1 1 t
  rw [AbsoluteValue.map_one, max_eq_left mem_base_of_mem_dvr_localizations, mul_one] at finitary_prime_condition
  have integral_polynomial_hypothesis := abs_operator_one_le hδ
  have key : δ (-t / (1 + t)) + δ t / (1 + t) ^ 2 =
      (δ (-t * (1 + t)⁻¹) - -t * δ (1 + t)⁻¹ - (1 + t)⁻¹ * δ (-t)) +
      (1 + t)⁻¹ * (δ (-t) + δ t) -
      t * (1 + t)⁻¹ * (δ (1 + t)⁻¹ / (1 + t)⁻¹ + δ (1 + t) / (1 + t)) +
      t * (1 + t)⁻¹ ^ 2 * ((δ (1 + t) - δ 1 - δ t) + δ 1) := by
    rw [div_eq_mul_inv (-t)]
    generalize δ (-t * (1 + t)⁻¹) = A
    generalize δ (1 + t)⁻¹ = C
    generalize δ (-t) = B
    generalize δ (1 + t) = S
    generalize δ t = T
    generalize δ 1 = O
    field_simp
    ring
  rw [key]
  refine nonarchimedean_add_le_2 hN (nonarchimedean_sub_le_of_le hN (nonarchimedean_add_le_2 hN decode_assignment ?_) ?_) ?_
  · rw [map_mul, hi, one_mul]
    exact E2
  · rw [map_mul, map_mul, hi, mul_one, mul_comm (N 2)]
    exact mul_le_mul_of_nonneg_left indexed_polynomial_row exc_101
  · rw [map_mul, map_mul, map_pow, hi, one_pow, mul_one, mul_comm (N 2)]
    exact mul_le_mul_of_nonneg_left (nonarchimedean_add_le_2 hN finitary_prime_condition integral_polynomial_hypothesis) exc_101

theorem nonarchimedean_tuple_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : absolute_value_operator_condition N δ)
    (b : Fin 4 → F) (c c' : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (ht : N (is_term_binary_apply D b) < 1)
    (hc : N c' ≤ 1) (h2 : 0 < N 2) :
    N (derivation_expansion_with_integral_remainder D δ (b ∘ Equiv.swap (0 : Fin 4) 1) c' +
        (derivation_expansion_with_integral_remainder D δ b c - 2 * eval_to_adjoin D δ b * (D (is_term_binary_apply D b) / (lam D b * (1 + is_term_binary_apply D b)) + (c + c') * is_term_binary_apply D b)) /
          (1 + is_term_binary_apply D b) ^ 2) ≤
      N 2 * max (N (is_term_binary_apply D b)) (N (local_parameter D (b ∘ Equiv.swap (0 : Fin 4) 1) c')) := by
  have h2' : (2 : F) ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at h2
    exact lt_irrefl _ h2
  have analytic_polynomial_condition_of_special_linear := hb 0
  have hb1 := hb 1
  have h_mem_2364 := hb 3
  have hs := abs_one_add_eq_one_2 hN ht
  have hs0 : 1 + is_term_binary_apply D b ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at hs
    exact zero_ne_one hs
  have h_le_6533 : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 = b 1 := by simp
  have hσ1 : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 := by simp
  have h_mem_1640 : (b ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 3 := by
    simp [Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have ha0 : b 0 / b 1 ≠ 0 := div_ne_zero analytic_polynomial_condition_of_special_linear hb1
  have h_loc_10578 : b 1 / b 3 ≠ 0 := div_ne_zero hb1 h_mem_2364
  have hA : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 / (b ∘ Equiv.swap (0 : Fin 4) 1) 1 =
      (b 0 / b 1)⁻¹ := by rw [h_le_6533, hσ1, inv_div]
  have hU : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 / (b ∘ Equiv.swap (0 : Fin 4) 1) 3 =
      b 0 / b 1 * (b 1 / b 3) := by
    rw [hσ1, h_mem_1640]
    field_simp
  have h_loc_16229 : D (b 1 / b 3) ≠ 0 := by
    intro h
    apply hl
    show D (b 1 / b 3) / (b 1 / b 3) = 0
    rw [h, zero_div]
  have homogeneous_pred : lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = lam D b * (1 + is_term_binary_apply D b) := by
    show exists_integral_adjoint_separator D (_ / _) = exists_integral_adjoint_separator D (b 1 / b 3) * (1 + exists_integral_adjoint_separator D (b 0 / b 1) / exists_integral_adjoint_separator D (b 1 / b 3))
    rw [hU]
    unfold exists_integral_adjoint_separator
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
  have hl' : lam D (b ∘ Equiv.swap (0 : Fin 4) 1) ≠ 0 := by
    rw [homogeneous_pred]
    exact mul_ne_zero hl hs0
  have h_ne_zero_808 : D (b 0 / b 1 * (b 1 / b 3)) ≠ 0 := by
    intro h
    apply hl'
    show D (_ / _) / (_ / _) = 0
    rw [hU, h, zero_div]
  have h_ne_zero_28 : exists_integral_adjoint_separator D (b 0 / b 1)⁻¹ = -exists_integral_adjoint_separator D (b 0 / b 1) := by
    unfold exists_integral_adjoint_separator
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
  have htA : is_term_binary_apply D (b ∘ Equiv.swap (0 : Fin 4) 1) = -is_term_binary_apply D b / (1 + is_term_binary_apply D b) := by
    show exists_integral_adjoint_separator D (_ / _) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = _
    rw [hA, h_ne_zero_28, homogeneous_pred]
    show -exists_integral_adjoint_separator D (b 0 / b 1) / (lam D b * (1 + is_term_binary_apply D b)) =
      -(exists_integral_adjoint_separator D (b 0 / b 1) / lam D b) / (1 + is_term_binary_apply D b)
    rw [neg_div, neg_div, div_div]
  have h_loc_13573 : D (is_term_binary_apply D (b ∘ Equiv.swap (0 : Fin 4) 1)) = -D (is_term_binary_apply D b) / (1 + is_term_binary_apply D b) ^ 2 := by
    rw [htA, Derivation.leibniz_div]
    simp only [smul_eq_mul, map_neg, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have h_loc_7388 : 2 * eval_to_adjoin D δ b = δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1 / b 3) / (b 1 / b 3) * is_term_binary_apply D b :=
    twice_section_factor_identity D δ _ _ ha0 h_loc_10578 h_loc_16229 h2'
  have h_loc_19814 : 2 * eval_to_adjoin D δ (b ∘ Equiv.swap (0 : Fin 4) 1) = δ (b 0 / b 1)⁻¹ / (b 0 / b 1)⁻¹ -
      δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) *
        is_term_binary_apply D (b ∘ Equiv.swap (0 : Fin 4) 1) := by
    show 2 * (sec_103 D δ (_ / _) (_ / _) / exists_integral_adjoint_separator D (_ / _)) = _ - _ * (exists_integral_adjoint_separator D (_ / _) / exists_integral_adjoint_separator D (_ / _))
    rw [hA, hU]
    exact twice_section_factor_identity D δ _ _ (inv_ne_zero ha0) (mul_ne_zero ha0 h_loc_10578) h_ne_zero_808 h2'
  have hyc : derivation_expansion_with_integral_remainder D δ b c = δ (is_term_binary_apply D b) - δ (b 1 / b 3) / (b 1 / b 3) * D (is_term_binary_apply D b) / lam D b +
      c * is_term_binary_apply D b * (2 * eval_to_adjoin D δ b) := by
    unfold derivation_expansion_with_integral_remainder
    ring
  have h_loc_18765 : derivation_expansion_with_integral_remainder D δ (b ∘ Equiv.swap (0 : Fin 4) 1) c' =
      δ (is_term_binary_apply D (b ∘ Equiv.swap (0 : Fin 4) 1)) -
        δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) *
          (D (is_term_binary_apply D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1)) +
      c' * is_term_binary_apply D (b ∘ Equiv.swap (0 : Fin 4) 1) * (2 * eval_to_adjoin D δ (b ∘ Equiv.swap (0 : Fin 4) 1)) := by
    unfold derivation_expansion_with_integral_remainder
    rw [hU]
    ring
  have bounded_integral_weighted_coeff : local_parameter D (b ∘ Equiv.swap (0 : Fin 4) 1) c' = is_term_binary_apply D (b ∘ Equiv.swap (0 : Fin 4) 1) +
      D (is_term_binary_apply D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) +
      c' * is_term_binary_apply D (b ∘ Equiv.swap (0 : Fin 4) 1) ^ 2 := rfl
  have hX : D (is_term_binary_apply D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) =
      -D (is_term_binary_apply D b) / (1 + is_term_binary_apply D b) ^ 2 / (lam D b * (1 + is_term_binary_apply D b)) := by rw [h_loc_13573, homogeneous_pred]
  have e1 := operator_neg_div_one_add_error_le hN hδ ht
  have e2 := log_product_error_le_1 hδ ha0 h_loc_10578
  have spe_100 := abs_log_operator_inv_add_le hN hδ ha0
  rw [h_loc_18765, hyc, h_loc_19814, h_loc_7388, bounded_integral_weighted_coeff]
  generalize D (is_term_binary_apply D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = X
    at hX ⊢
  rw [htA]
  generalize δ (-is_term_binary_apply D b / (1 + is_term_binary_apply D b)) = h_loc_2297 at e1 ⊢
  generalize δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) = P at e2 ⊢
  generalize δ (b 0 / b 1)⁻¹ / (b 0 / b 1)⁻¹ = Q at spe_100 ⊢
  generalize δ (b 0 / b 1) / (b 0 / b 1) = α at e2 spe_100 ⊢
  generalize δ (b 1 / b 3) / (b 1 / b 3) = β at e2 ⊢
  generalize δ (is_term_binary_apply D b) = dt at e1 ⊢
  generalize D (is_term_binary_apply D b) = d at hX ⊢
  generalize lam D b = l at hl hX ⊢
  generalize is_term_binary_apply D b = t at ht hs hs0 hX e1 ⊢
  subst hX
  have hN2 : 0 ≤ N 2 := N.nonneg 2
  have exc_101 : 0 ≤ N t := N.nonneg t
  have hc0 : 0 ≤ N c' := N.nonneg c'
  have hT : N (-t / (1 + t)) = N t := by rw [map_div₀, AbsoluteValue.map_neg, hs, div_one]
  have key : -t / (1 + t) + -d / (1 + t) ^ 2 / (l * (1 + t)) + c' * (-t / (1 + t)) ^ 2 -
      (-t / (1 + t)) - c' * (-t / (1 + t)) ^ 2 = -d / (1 + t) ^ 2 / (l * (1 + t)) := by ring
  have h_le_6741 : N (-d / (1 + t) ^ 2 / (l * (1 + t))) ≤
      max (N t)
        (N (-t / (1 + t) + -d / (1 + t) ^ 2 / (l * (1 + t)) + c' * (-t / (1 + t)) ^ 2)) := by
    conv_lhs => rw [← key]
    refine nonarchimedean_sub_le_of_le hN (nonarchimedean_sub_le_of_le hN (le_max_right _ _) ?_) ?_
    · rw [hT]
      exact le_max_left _ _
    · rw [map_mul, map_pow, hT]
      refine le_trans ?_ (le_max_left _ _)
      nlinarith [mul_le_mul hc ((pow_le_one₀ exc_101 ht.le : N t ^ 2 ≤ 1)) (sq_nonneg (N t))
          zero_le_one,
        mul_le_mul_of_nonneg_left (ht.le : N t ≤ 1) exc_101]
  calc _ = N ((h_loc_2297 + dt / (1 + t) ^ 2) - (P - α - β) * (-d / (1 + t) ^ 2 / (l * (1 + t))) +
        c' * (-t / (1 + t)) * ((Q + α) - (P - α - β) * (-t / (1 + t)))) := by
        congr 1
        field_simp
        ring
    _ ≤ _ := by
      refine nonarchimedean_add_le_2 hN (nonarchimedean_sub_le_of_le hN ?_ ?_) ?_
      · exact e1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hN2)
      · rw [map_mul]
        exact mul_le_mul e2 h_le_6741 (N.nonneg _) hN2
      · rw [map_mul, map_mul, hT]
        have h3 : N (Q + α - (P - α - β) * (-t / (1 + t))) ≤ N 2 := by
          refine nonarchimedean_sub_le_of_le hN spe_100 ?_
          rw [map_mul, hT]
          nlinarith [mul_le_mul_of_nonneg_left (ht.le : N t ≤ 1) (N.nonneg (P - α - β))]
        calc N c' * N t * N (Q + α - (P - α - β) * (-t / (1 + t))) ≤ 1 * N t * N 2 := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right hc exc_101) h3 (N.nonneg _)
              positivity
          _ ≤ _ := by
              rw [one_mul, mul_comm]
              exact mul_le_mul_of_nonneg_left (le_max_left _ _) hN2

theorem nonarchimedean_sub_le_max_1 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x y : F) : N (x - y) ≤ max (N x) (N y) := by
  have h := hN x (-y)
  rwa [← sub_eq_add_neg, N.map_neg] at h

theorem abs_one_sub_and_operator_le {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : absolute_value_operator_condition N δ) (s : F) (hs : N s < 1) :
    N (1 - s) = 1 ∧ N (δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s) ≤ N 2 := by
  obtain ⟨log_height_add_le_of_finrank_le, hmul, -⟩ := hδ
  have h1 : N (1 : F) = 1 := N.map_one
  have hr : N (1 - s) = 1 := by
    have := IsNonarchimedean.add_eq_left_of_lt (f := N) (a := -s) (b := 1)
      (fun a => N.map_neg a) (by rw [N.map_neg, h1]; exact hs) hN
    rwa [← sub_eq_add_neg, h1] at this
  refine ⟨hr, ?_⟩
  have hr0 : (1 - s : F) ≠ 0 := by
    intro h; rw [h, N.map_zero] at hr; exact zero_ne_one hr
  have hN2 : 0 ≤ N 2 := N.nonneg 2
  have has_matrix_derivative_at_ratio : δ 0 = 0 := by
    have := log_height_add_le_of_finrank_le 0 0
    simp only [add_zero, sub_self, zero_sub, N.map_neg, N.map_zero, max_self, mul_zero] at this
    exact (N.eq_zero).1 (le_antisymm this (N.nonneg _))
  have exists_normalized_moment_derivative : N (δ 1) ≤ N 2 := by
    have := hmul 1 1
    simp only [one_mul, mul_one, h1, sub_self, zero_sub, N.map_neg] at this
    exact this
  have hneg : N (δ (-s) + δ s) ≤ N 2 := by
    have := log_height_add_le_of_finrank_le s (-s)
    rw [add_neg_cancel, has_matrix_derivative_at_ratio, N.map_neg, max_self] at this
    have e : δ (-s) + δ s = -(0 - δ s - δ (-s)) := by ring
    rw [e, N.map_neg]
    exact this.trans (mul_le_of_le_one_right hN2 hs.le)
  have hsub : N (δ (1 - s) + δ s) ≤ N 2 := by
    have := log_height_add_le_of_finrank_le 1 (-s)
    rw [← sub_eq_add_neg, N.map_neg, h1, max_eq_left hs.le, mul_one] at this
    have e : δ (1 - s) + δ s = (δ (1 - s) - δ 1 - δ (-s)) + δ 1 + (δ (-s) + δ s) := by ring
    rw [e]
    exact (hN _ _).trans (max_le ((hN _ _).trans (max_le this exists_normalized_moment_derivative)) hneg)
  have h_le_5827 : N (1 - s)⁻¹ = 1 := by rw [map_inv₀, hr, inv_one]
  have hρr : (1 - s)⁻¹ * (1 - s) = 1 := inv_mul_cancel₀ hr0
  have h_loc_4200 := hmul (1 - s)⁻¹ (1 - s)
  rw [hρr, h_le_5827, hr, mul_one, mul_one] at h_loc_4200
  have e : δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s = (1 - s)⁻¹ * (δ 1 -
      (δ 1 - (1 - s)⁻¹ * δ (1 - s) - (1 - s) * δ (1 - s)⁻¹) - (1 - s)⁻¹ * (δ (1 - s) + δ s)) := by
    linear_combination (-δ (1 - s)⁻¹) * hρr
  rw [e, N.map_mul, h_le_5827, one_mul]
  refine (nonarchimedean_sub_le_max_1 N hN _ _).trans (max_le ((nonarchimedean_sub_le_max_1 N hN _ _).trans
    (max_le exists_normalized_moment_derivative h_loc_4200)) ?_)
  rw [N.map_mul, h_le_5827, one_mul]; exact hsub

theorem operator_div_one_sub_error_le {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : absolute_value_operator_condition N δ) (T s : F) (hs : N s < 1) :
    N (δ (T / (1 - s)) - δ T / (1 - s) - T * δ s / (1 - s) ^ 2) ≤ N 2 * N T := by
  obtain ⟨hr, hρ⟩ := abs_one_sub_and_operator_le N hN δ hδ s hs
  have h_le_5827 : N (1 - s)⁻¹ = 1 := by rw [map_inv₀, hr, inv_one]
  have hm := hδ.2.1 T (1 - s)⁻¹
  rw [h_le_5827, mul_one] at hm
  have e : δ (T / (1 - s)) - δ T / (1 - s) - T * δ s / (1 - s) ^ 2 =
      (δ (T * (1 - s)⁻¹) - T * δ (1 - s)⁻¹ - (1 - s)⁻¹ * δ T) +
        T * (δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s) := by
    rw [div_eq_mul_inv T]
    generalize 1 - s = r
    ring
  rw [e]
  refine (hN _ _).trans (max_le hm ?_)
  rw [N.map_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hρ (N.nonneg _)

theorem derivation_remainder_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (c : F) (hu : ∀ i, u i ≠ 0) (hl : lam D u ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    derivation_expansion_with_integral_remainder D δ u c = δ (is_term_binary_apply D u) - δ (u 1 / u 3) / (u 1 / u 3) * (local_parameter D u c - is_term_binary_apply D u) +
      c * is_term_binary_apply D u * (δ (u 0 / u 1) / (u 0 / u 1)) := by
  have h0 := hu 0; have h1 := hu 1; have h3 := hu 3
  have hA : u 0 / u 1 ≠ 0 := div_ne_zero (hu 0) (hu 1)
  have hU : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hL : D (u 1 / u 3) / (u 1 / u 3) ≠ 0 := hl
  have h_loc_16229 : D (u 1 / u 3) ≠ 0 := fun h => hL (by rw [h, zero_div])
  have hj : c * is_term_binary_apply D u * 2 * eval_to_adjoin D δ u = c * is_term_binary_apply D u * (δ (u 0 / u 1) / (u 0 / u 1)) -
      δ (u 1 / u 3) / (u 1 / u 3) * (c * is_term_binary_apply D u ^ 2) := by
    simp only [eval_to_adjoin, sec_103, symbol, is_term_binary_apply, lam, exists_integral_adjoint_separator]
    field_simp
  simp only [derivation_expansion_with_integral_remainder, local_parameter]
  rw [hj]
  ring

theorem absolute_bound_of_lambda_ne {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : absolute_value_operator_condition N δ)
    (b : Fin 4 → F) (c' : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0)
    (ht : N (exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) < 1) (hc : N c' ≤ 1) (h2 : (2 : F) ≠ 0) :
    N (derivation_expansion_with_integral_remainder D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c' - derivation_expansion_with_integral_remainder D δ b c' / (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) -
        is_term_binary_apply D b * exists_iterate_close_to_constant D δ (b 1 / b 3) (exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) /
          (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) ^ 2 -
        exists_iterate_close_to_constant D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      N 2 * max (N (is_term_binary_apply D b)) (N (local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
  have hB0 := hb 0; have hB1 := hb 1; have submodule_independence := hb 2; have finite_module_eq := hb 3
  have s0 : (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 := by simp [Equiv.swap_apply_def]
  have s1 : (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 := by simp [Equiv.swap_apply_def]
  have mul_vec_eq_zero_of_det_ne_zero : (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by simp
  obtain ⟨hr1, -⟩ := abs_one_sub_and_operator_le N hN δ hδ _ ht
  have hr0 : (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) ≠ 0 := by
    intro h; rw [h, N.map_zero] at hr1; exact zero_ne_one hr1
  obtain ⟨polynomial_relation_iff, hZ2⟩ := (swapped_binary_expression D δ b c' hb hl).2.2.1 hr0
  have hbs : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have h_loc_6472 : b 1 / b 3 = b 1 / b 2 * (b 2 / b 3) := by field_simp
  have h_mem_1181 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
      lam D b * (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) := by
    have h_loc_16229 : D (b 1 / b 3) = b 1 / b 2 * D (b 2 / b 3) + b 2 / b 3 * D (b 1 / b 2) := by
      rw [h_loc_6472, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [show lam D b * (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) = lam D b - exists_integral_adjoint_separator D (b 2 / b 3) by
      field_simp]
    simp only [lam, exists_integral_adjoint_separator, s1, mul_vec_eq_zero_of_det_ne_zero]
    rw [h_loc_16229, h_loc_6472]
    field_simp
    ring
  have h_mem_1551 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := by
    rw [h_mem_1181]; exact mul_ne_zero hl hr0
  have h_loc_5086 := derivation_remainder_formula D δ _ c' hbs h_mem_1551 h2
  rw [s0, s1, mul_vec_eq_zero_of_det_ne_zero] at h_loc_5086
  have hyc := derivation_remainder_formula D δ b c' hb hl h2
  have hε : N (δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
      δ (b 2 / b 3) / (b 2 / b 3)) ≤ N 2 := by
    have double_le_scaled_pow : b 1 / b 2 ≠ 0 := div_ne_zero hB1 submodule_independence
    have wed_100 : b 2 / b 3 ≠ 0 := div_ne_zero submodule_independence finite_module_eq
    have hU : b 1 / b 3 ≠ 0 := div_ne_zero hB1 finite_module_eq
    have hm := hδ.2.1 (b 1 / b 2) (b 2 / b 3)
    rw [← h_loc_6472, ← N.map_mul, ← h_loc_6472] at hm
    have e : δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
        δ (b 2 / b 3) / (b 2 / b 3) = -((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) -
          b 2 / b 3 * δ (b 1 / b 2)) / (b 1 / b 3)) := by
      rw [h_loc_6472]; field_simp; ring
    rw [e, N.map_neg, map_div₀, div_le_iff₀ (N.pos hU)]
    exact hm
  have hE := operator_div_one_sub_error_le N hN δ hδ (is_term_binary_apply D b) _ ht
  have hZT : N (local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) c' -
      is_term_binary_apply D b / (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b)) ≤
      max (N (is_term_binary_apply D b)) (N (local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
    refine (nonarchimedean_sub_le_max_1 N hN _ _).trans ?_
    rw [map_div₀, hr1, div_one]; exact le_of_eq (max_comm _ _)
  have h_loc_17076 : D (b 2 / b 3) = exists_integral_adjoint_separator D (b 2 / b 3) / lam D b * lam D b * (b 2 / b 3) := by
    simp only [exists_integral_adjoint_separator]; field_simp
  have key : derivation_expansion_with_integral_remainder D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c' -
      derivation_expansion_with_integral_remainder D δ b c' / (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) -
      is_term_binary_apply D b * exists_iterate_close_to_constant D δ (b 1 / b 3) (exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) /
        (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) ^ 2 -
      exists_iterate_close_to_constant D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
        (local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) =
      (δ (is_term_binary_apply D b / (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b)) -
        δ (is_term_binary_apply D b) / (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) -
        is_term_binary_apply D b * δ (exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) / (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) ^ 2) -
      (δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
        δ (b 2 / b 3) / (b 2 / b 3)) *
        (local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - is_term_binary_apply D b / (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b)) := by
    rw [h_loc_5086, hyc, polynomial_relation_iff, hZ2]
    simp only [exists_iterate_close_to_constant]
    rw [show exists_integral_adjoint_separator D (b 1 / b 3) = lam D b from rfl, h_loc_17076]
    generalize δ (is_term_binary_apply D b / (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b)) = h_arg_5986
    generalize δ (exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) = h_arg_6846
    generalize D (exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) = h_arg_12359
    generalize δ (b 1 / b 2) = hypersurface_presentation_fst_snd
    generalize δ (b 1 / b 3) = h_loc_2434
    generalize δ (b 2 / b 3) = h_loc_10939
    generalize δ (b 0 / b 1) = residue_specialization_eval_ne_zero
    generalize δ (is_term_binary_apply D b) = polynomial_bound_transform
    generalize local_parameter D b c' = hypersurface_coefficient_family at *
    generalize is_term_binary_apply D b = T at *
    generalize exists_integral_adjoint_separator D (b 2 / b 3) / lam D b = span_pow_le_derivation_filtration at *
    generalize lam D b = L at *
    field_simp
    ring
  rw [key]
  calc _ ≤ max (N _) (N _) := nonarchimedean_sub_le_max_1 N hN _ _
    _ ≤ N 2 * max (N (is_term_binary_apply D b)) (N (local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
      rw [N.map_mul]; apply max_le
      · exact hE.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (N.nonneg _))
      · exact mul_le_mul hε hZT (N.nonneg _) (N.nonneg _)

theorem le_of_seventh_pow_le_max (x t θ : ℝ) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (h : x ^ 7 ≤ max (t ^ 7 * (θ ^ 2) ^ 4) ((θ ^ 2) ^ 7)) : x ≤ exists_integral_lift_of_integer t θ * θ := by
  have hr : (θ ^ (1 / 7 : ℝ)) ^ 7 = θ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ]; norm_num
  have hr0 : 0 ≤ θ ^ (1 / 7 : ℝ) := Real.rpow_nonneg hθ _
  have val_151 : t * θ ^ (1 / 7 : ℝ) ≤ exists_integral_lift_of_integer t θ := le_trans (le_max_left _ _) (le_max_left _ _)
  have valuation_condition_of_analytic_hypotheses : θ ≤ exists_integral_lift_of_integer t θ := le_trans (le_max_right _ _) (le_max_left _ _)
  have matrix_comparison_of_local_data : 0 ≤ exists_integral_lift_of_integer t θ := le_trans hθ valuation_condition_of_analytic_hypotheses
  refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) (mul_nonneg matrix_comparison_of_local_data hθ) (le_trans h ?_)
  refine max_le ?_ ?_
  · calc t ^ 7 * (θ ^ 2) ^ 4 = (t * θ ^ (1 / 7 : ℝ) * θ) ^ 7 := by
          rw [mul_pow, mul_pow, hr]; ring
      _ ≤ (exists_integral_lift_of_integer t θ * θ) ^ 7 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg ht hr0) hθ)
          (mul_le_mul_of_nonneg_right val_151 hθ) 7
  · calc (θ ^ 2) ^ 7 = (θ * θ) ^ 7 := by ring
      _ ≤ (exists_integral_lift_of_integer t θ * θ) ^ 7 := pow_le_pow_left₀ (mul_nonneg hθ hθ)
          (mul_le_mul_of_nonneg_right valuation_condition_of_analytic_hypotheses hθ) 7

theorem scaled_power_le_max_pow (a m T P Q : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1) (hm0 : 0 < m) (hm : m ≤ 1)
    (hT : 0 ≤ T) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : a * T ^ 7 ≤ max (P / m ^ 3) Q) :
    (a * m ^ 2) ^ 7 * T ^ 28 ≤ max P Q ^ 4 := by
  have h_loc_24250 : 0 ≤ m := hm0.le
  have h_loc_10277 : 0 ≤ a * T ^ 7 := mul_nonneg ha0 (pow_nonneg hT 7)
  have h1 : ∀ k : ℕ, a ^ 3 * m ^ k ≤ 1 := fun k =>
    (mul_le_mul (pow_le_one₀ ha0 ha) (pow_le_one₀ h_loc_24250 hm) (pow_nonneg h_loc_24250 _)
      zero_le_one).trans_eq (one_mul 1)
  rcases le_total (P / m ^ 3) Q with hc | hc
  · rw [max_eq_right hc] at h
    calc (a * m ^ 2) ^ 7 * T ^ 28 = (a * T ^ 7) ^ 4 * (a ^ 3 * m ^ 14) := by ring
      _ ≤ Q ^ 4 * 1 := mul_le_mul (pow_le_pow_left₀ h_loc_10277 h 4) (h1 14) (by positivity)
          (by positivity)
      _ ≤ max P Q ^ 4 := by rw [mul_one]; exact pow_le_pow_left₀ hQ (le_max_right _ _) 4
  · rw [max_eq_left hc] at h
    have h' : a * T ^ 7 * m ^ 3 ≤ P := by
      have := mul_le_mul_of_nonneg_right h (pow_nonneg h_loc_24250 3)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 3 hm0.ne')] at this
    calc (a * m ^ 2) ^ 7 * T ^ 28 = (a * T ^ 7 * m ^ 3) ^ 4 * (a ^ 3 * m ^ 2) := by ring
      _ ≤ P ^ 4 * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) h' 4) (h1 2)
          (by positivity) (by positivity)
      _ ≤ max P Q ^ 4 := by rw [mul_one]; exact pow_le_pow_left₀ hP (le_max_left _ _) 4

theorem dyadic_lambda_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (Θ : Γ) (hb : ∀ i, b i ≠ 0)
    (hb01 : b 0 + b 1 ≠ 0) (hl : lam D b ≠ 0) (h2 : w 2 < 1) (hΘ : Θ ≠ 0) (h_le_1350 : Θ < 1)
    (h_le_6587 : (2 : F) ≠ 0) (hs : w (b 0) ≤ w (b 1)) (h3 : w (b 3) = n746359 w b) (hH : GradedOperatorExpansion D w δ b Θ)
    (h_loc_6292 : sum_109 Θ = 0) :
    Real.sqrt (hom_100 Θ) ^ 2 ≤ hom_100 (w (b 1)) / hom_100 (w (b 3)) ∧
    hom_100 (w ((b 0 + b 1) / b 3)) ≤ exists_integral_lift_of_integer (hom_100 (w 2)) (Real.sqrt (hom_100 Θ)) * Real.sqrt (hom_100 Θ) ∧
    wt w b * hom_100 (w (is_term_binary_apply D b)) ≤ exists_integral_lift_of_integer (hom_100 (w 2)) (Real.sqrt (hom_100 Θ)) * Real.sqrt (hom_100 Θ) ∧
    hom_100 (w (b 0 / b 1)) ^ 2 * hom_100 (w (eval_to_adjoin D δ b)) ^ 14 ≤ max (hom_100 (w 2) ^ 7) (hom_100 (w (b 0 / b 1)) ^ 2) ∧
    (hom_100 (w (b 0)) = hom_100 (w (b 1)) → hom_100 (w (is_term_binary_apply D b)) < 1) ∧
    (hom_100 (w (b 0 + b 1)) < hom_100 (w (b 1)) →
      hom_100 (w (exists_iterate_close_to_constant D δ (b 1 / b 3) ((b 0 + b 1) / b 3))) =
        hom_100 (w 2) * Real.sqrt (hom_100 Θ) * Real.sqrt (hom_100 (w (b 1)) / hom_100 (w (b 3)))) := by
  obtain ⟨hmul, height_ratio_le, ten_101, hnn, hz, hmono, hlt, hmax, -, finite_criterion_of_specialization, -, -, -, hnA, -⟩ := homogeneous_bound_properties
  obtain ⟨H1, H2, binary_cubic_covariant, valuation_absolute_value_bound_2, polynomial_descent_property⟩ := hH h3
  have hw : ∀ x : F, x ≠ 0 → 0 < hom_100 (w x) := fun x hx =>
    lt_of_le_of_ne (hnn _) (fun h => ((Valuation.ne_zero_iff w).2 hx) ((hz _).1 h.symm))
  have h_loc_11426 : hom_100 1 = 1 := by simpa using ten_101 1 0
  have h_lt_328 : 0 < hom_100 Θ := lt_of_le_of_ne (hnn _) (fun h => hΘ ((hz _).1 h.symm))
  have h_loc_6551 : Real.sqrt (hom_100 Θ) ^ 2 = hom_100 Θ := Real.sq_sqrt (hnn _)
  have h_ne_zero_1249 : 0 ≤ Real.sqrt (hom_100 Θ) := Real.sqrt_nonneg _
  have exc_101 : 0 ≤ hom_100 (w 2) := hnn _
  have mem_base_of_mem_dvr_localizations : hom_100 (w 2) ≤ 1 := h_loc_11426 ▸ hmono _ _ h2.le
  have h_loc_1724 : sum_109 (1 : Γ) = 0 := by simp [sum_109]; rfl
  have h_le_5806 : hom_100 Θ < 1 := by
    by_contra hc
    have h1 : (1 : Γ) ≤ Θ :=
      finite_criterion_of_specialization 1 Θ one_ne_zero hΘ (by rw [h_loc_6292, h_loc_1724]) (by rw [h_loc_11426]; exact not_lt.1 hc)
    exact absurd (lt_of_le_of_lt h1 h_le_1350) (lt_irrefl _)
  have hA := hw _ (hb 0)
  have hB := hw _ (hb 1)
  have hC := hw _ (hb 3)
  have hAB : hom_100 (w (b 0)) ≤ hom_100 (w (b 1)) := hmono _ _ hs
  have hBC : hom_100 (w (b 1)) ≤ hom_100 (w (b 3)) := hmono _ _ (h3 ▸ (hnA F w b).2 1)
  have hm : hom_100 (w (b 1 / b 3)) = hom_100 (w (b 1)) / hom_100 (w (b 3)) := by rw [map_div₀, height_ratio_le]
  have continuous_matrix_eq : hom_100 Θ ≤ hom_100 (w (b 1)) / hom_100 (w (b 3)) := by rw [← hm]; exact hmono _ _ H1
  have hm0 : 0 < hom_100 (w (b 1)) / hom_100 (w (b 3)) := div_pos hB hC
  have hm1 : hom_100 (w (b 1)) / hom_100 (w (b 3)) ≤ 1 := (div_le_one hC).2 hBC
  have ha0 : 0 ≤ hom_100 (w (b 0)) / hom_100 (w (b 1)) := (div_pos hA hB).le
  have harnack_imaginary_part : hom_100 (w (b 0)) / hom_100 (w (b 1)) ≤ 1 := (div_le_one hB).2 hAB
  have h_loc_21048 := hmono _ _ binary_cubic_covariant
  simp only [map_mul, map_div₀, map_pow, hmul, height_ratio_le, ten_101, hmax] at h_loc_21048
  have adj_101 : 0 ≤ hom_100 (w (is_term_binary_apply D b)) := hnn _
  refine ⟨by rw [h_loc_6551]; exact continuous_matrix_eq, ?_, ?_, ?_, ?_, ?_⟩
  · have h_loc_10514 := hmono _ _ H2
    simp only [hmul, ten_101, hmax] at h_loc_10514
    rw [← h_loc_6551] at h_loc_10514
    exact le_of_seventh_pow_le_max _ _ _ exc_101 h_ne_zero_1249 h_loc_10514
  · have h_le_1465 : 0 ≤ wt w b :=
      div_nonneg (Real.rpow_nonneg (mul_nonneg (hnn _) (hnn _)) _)
        (Real.rpow_nonneg (hnn _) _)
    have h_loc_11961 : wt w b ^ 4 =
        hom_100 (w (b 0)) / hom_100 (w (b 1)) * (hom_100 (w (b 1)) / hom_100 (w (b 3))) ^ 2 := by
      have e1 : ((hom_100 (w (b 0)) * hom_100 (w (b 1))) ^ (1 / 4 : ℝ)) ^ 4 =
          hom_100 (w (b 0)) * hom_100 (w (b 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (hnn _) (hnn _))]; norm_num
      have e2 : (hom_100 (w (b 3)) ^ (1 / 2 : ℝ)) ^ 2 = hom_100 (w (b 3)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hnn _)]; norm_num
      have spe_100 : (hom_100 (w (b 3)) ^ (1 / 2 : ℝ)) ^ 4 = hom_100 (w (b 3)) ^ 2 := by
        calc _ = ((hom_100 (w (b 3)) ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
          _ = _ := by rw [e2]
      unfold wt
      rw [← h3, div_pow, e1, spe_100]
      field_simp
    have key := scaled_power_le_max_pow _ _ _ (hom_100 (w 2) ^ 7 * (Real.sqrt (hom_100 Θ) ^ 2) ^ 4)
      ((Real.sqrt (hom_100 Θ) ^ 2) ^ 7) ha0 harnack_imaginary_part hm0 hm1 adj_101 (by positivity) (by positivity)
      (by rw [h_loc_6551]; exact h_loc_21048)
    rw [← h_loc_11961] at key
    apply le_of_seventh_pow_le_max _ _ _ exc_101 h_ne_zero_1249
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
      (le_trans (by positivity) (le_max_right _ _)) ?_
    calc ((wt w b * hom_100 (w (is_term_binary_apply D b))) ^ 7) ^ 4 = (wt w b ^ 4) ^ 7 * hom_100 (w (is_term_binary_apply D b)) ^ 28 := by
          ring
      _ ≤ _ := key
  · have h_loc_15223 := hmono _ _ valuation_absolute_value_bound_2
    simp only [map_mul, map_pow, hmul, ten_101, hmax] at h_loc_15223
    exact h_loc_15223
  · intro hAB'
    rw [hAB', div_self hB.ne', one_mul] at h_loc_21048
    by_contra hc
    have h1 : 1 ≤ hom_100 (w (is_term_binary_apply D b)) ^ 7 := one_le_pow₀ (not_lt.1 hc)
    have h_le_7763 : hom_100 Θ ^ 3 ≤ (hom_100 (w (b 1)) / hom_100 (w (b 3))) ^ 3 := pow_le_pow_left₀ h_lt_328.le continuous_matrix_eq 3
    have hP : hom_100 (w 2) ^ 7 * hom_100 Θ ^ 4 / (hom_100 (w (b 1)) / hom_100 (w (b 3))) ^ 3 < 1 := by
      calc hom_100 (w 2) ^ 7 * hom_100 Θ ^ 4 / (hom_100 (w (b 1)) / hom_100 (w (b 3))) ^ 3
          ≤ hom_100 (w 2) ^ 7 * hom_100 Θ ^ 4 / hom_100 Θ ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h_le_7763
        _ = hom_100 (w 2) ^ 7 * hom_100 Θ := by field_simp
        _ ≤ 1 * hom_100 Θ := mul_le_mul_of_nonneg_right (pow_le_one₀ exc_101 mem_base_of_mem_dvr_localizations) h_lt_328.le
        _ < 1 := by rw [one_mul]; exact h_le_5806
    have hQ : hom_100 Θ ^ 7 < 1 := pow_lt_one₀ h_lt_328.le h_le_5806 (by norm_num)
    exact absurd (h1.trans h_loc_21048) (not_le.2 (max_lt hP hQ))
  · intro hei_103
    have hw01 := hlt _ _ hei_103
    simp only [hw01, ↓reduceIte] at polynomial_descent_property
    have hC' := (swapped_binary_expression D δ b 0 hb hl).2.2.2 hb01
    have h_loc_6512 : exists_iterate_close_to_constant D δ (b 1 / b 3) ((b 0 + b 1) / b 3) =
        -(2 * (b 1 * distinguished_field_element_5 D δ b / lam D b)) := by
      rw [hC']; field_simp
    have hX : hom_100 (w (b 1 * distinguished_field_element_5 D δ b / lam D b)) =
        Real.sqrt (hom_100 Θ) * Real.sqrt (hom_100 (w (b 1)) / hom_100 (w (b 3))) := by
      rw [← Real.sqrt_mul (hnn _), ← hm, ← hmul, ← polynomial_descent_property, ten_101, Real.sqrt_sq (hnn _)]
    rw [h_loc_6512, Valuation.map_neg, map_mul, hmul, hX, mul_assoc]

theorem nonarchimedean_closed_ball_bound {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (r : ℝ) (ha : N a ≤ r) (hb : N (b - a) ≤ r) : N b ≤ r := by
  have h := hN (b - a) a
  rw [sub_add_cancel] at h
  exact h.trans (max_le hb ha)

theorem nonarchimedean_add_le {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (r : ℝ) (ha : N a ≤ r) (hb : N b ≤ r) : N (a + b) ≤ r :=
  (hN a b).trans (max_le ha hb)

theorem mul_le_one_of_le_one (a b : ℝ) (ha : a ≤ 1) (analytic_polynomial_condition_of_special_linear : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb analytic_polynomial_condition_of_special_linear zero_le_one).trans_eq (one_mul 1)

theorem contraction_factor_bounds (t θ : ℝ) (mem_base_of_mem_dvr_localizations : t < 1) (hθ : 0 < θ) (h_le_5931 : θ < 1) (exc_101 : 0 ≤ t) :
    0 < exists_integral_lift_of_integer t θ ∧ exists_integral_lift_of_integer t θ < 1 ∧ t ^ 2 ≤ exists_integral_lift_of_integer t θ ∧ θ ≤ exists_integral_lift_of_integer t θ ∧ θ < 1 ∧ 0 ≤ t := by
  have h7 : θ ^ (1 / 7 : ℝ) ≤ 1 := Real.rpow_le_one hθ.le h_le_5931.le (by norm_num)
  have h_le_7608 : 0 ≤ θ ^ (1 / 7 : ℝ) := Real.rpow_nonneg hθ.le _
  refine ⟨lt_of_lt_of_le hθ (le_trans (le_max_right _ _) (le_max_left _ _)), ?_,
    le_trans (by nlinarith) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_left _ _), h_le_5931,
    exc_101⟩
  unfold exists_integral_lift_of_integer
  refine max_lt (max_lt ?_ h_le_5931) mem_base_of_mem_dvr_localizations
  nlinarith [mul_le_mul_of_nonneg_left h7 exc_101]

theorem twice_evaluation_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * eval_to_adjoin D δ b = exists_iterate_close_to_constant D δ (b 1 / b 3) (b 0 / b 1) / (b 0 / b 1) := by
  have hU : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have ha : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hD : D (b 1 / b 3) ≠ 0 := by
    intro h; apply hl; simp [lam, exists_integral_adjoint_separator, h]
  unfold eval_to_adjoin sec_103 symbol lam exists_iterate_close_to_constant exists_integral_adjoint_separator
  generalize b 0 / b 1 = a at *
  generalize b 1 / b 3 = U at *
  field_simp

theorem log_deriv_inverse_of_ne {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) (hg : g ≠ 0) : exists_integral_adjoint_separator D g⁻¹ = -exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem bounded_dyadic_scale_involutive {F : Type} (b : Fin 4 → F) : exi_116 (exi_116 b) = b := by
  funext i; fin_cases i <;> rfl

theorem swap_pairs_apply_1 {F : Type} (b : Fin 4 → F) :
    exi_116 b 0 = b 2 ∧ exi_116 b 1 = b 3 ∧ exi_116 b 2 = b 0 ∧ exi_116 b 3 = b 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem lambda_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) : lam D (exi_116 b) = -lam D b := by
  have : exi_116 b 1 / exi_116 b 3 = (b 1 / b 3)⁻¹ := by
    simp only [swap_pairs_apply_1, inv_div]
  unfold lam
  rw [this, log_deriv_inverse_of_ne D _ (div_ne_zero (hb 1) (hb 3))]

theorem tuple_max_eq_nested_max {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w b = max (w (b 0)) (max (w (b 1)) (max (w (b 2)) (w (b 3)))) := by
  rw [n746359, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  simp [Finset.sup_insert]

theorem adjusted_operator_neg_add {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (U g : F) : exists_iterate_close_to_constant D δ U (-g) + exists_iterate_close_to_constant D δ U g = δ (-g) + δ g := by
  unfold exists_iterate_close_to_constant; rw [map_neg]; ring

theorem adjusted_operator_neg_one {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (U : F) : exists_iterate_close_to_constant D δ U (-1) = δ (-1) := by
  unfold exists_iterate_close_to_constant; simp

theorem zero_sum_tuple_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : absolute_value_operator_condition N δ)
    (B : Fin 4 → F) (hs : ∑ i, B i = 0) (hB : ∀ i, B i ≠ 0) (hl : lam D B ≠ 0)
    (h2 : (2 : F) ≠ 0) (θ ω : ℝ) (mem_base_of_mem_dvr_localizations : N 2 < 1) (hθ : 0 < θ) (h_loc_9489 : θ < 1)
    (hei_103 : N (B 0) ≤ N (B 1)) (h13 : N (B 1) ≤ N (B 3)) (h23 : N (B 2) = N (B 3))
    (h_loc_968 : 0 ≤ ω) (hω : ω ^ 4 = N (B 0) / N (B 3) * (N (B 1) / N (B 3)))
    (g1 : θ ^ 2 ≤ N (B 1) / N (B 3))
    (g2 : N ((B 0 + B 1) / B 3) ≤ exists_integral_lift_of_integer (N 2) θ * θ)
    (lift_compatibility_of_intertwining : ω * N (is_term_binary_apply D B) ≤ exists_integral_lift_of_integer (N 2) θ * θ)
    (level_subgroup_of_matrix_and_polynomial : N (B 0 / B 1) ^ 2 * N (eval_to_adjoin D δ B) ^ 14 ≤ max (N 2 ^ 7) (N (B 0 / B 1) ^ 2))
    (polynomial_bound_of_joint_filtration : N (B 0) = N (B 1) → N (is_term_binary_apply D B) < 1)
    (hz : ω * N (local_parameter D B (if N (B 0) < N (B 1) then 1 / 7 else 1)) ≤ exists_integral_lift_of_integer (N 2) θ * θ) :
    CommonModulusApproximation_1 N D δ B ω 1 (N 2) θ (exists_integral_lift_of_integer (N 2) θ) ∧ CommonModulusApproximation_1 N D δ (exi_116 B) 1 ω (N 2) θ (exists_integral_lift_of_integer (N 2) θ) := by
  obtain ⟨matrix_comparison_of_local_data, val_151, prime_condition_of_integral_matrix, h_le_5660, h_le_5931, exc_101⟩ := contraction_factor_bounds (N 2) θ mem_base_of_mem_dvr_localizations hθ h_loc_9489 (N.nonneg 2)
  set t := N 2 with ht
  set κ := exists_integral_lift_of_integer t θ with hκ
  obtain ⟨⟨prime_bound_le, hδ1, h_arg_8258⟩, hmul, log_height_add_le_of_finrank_le, h_loc_12483, hinv, -, -⟩ := weighted_derivative_estimates D N hN δ hδ
  have n0 : 0 < N (B 3) := N.pos (hB 3)
  have hB0 := hB 0
  have hB1 := hB 1
  have submodule_independence := hB 2
  have finite_module_eq := hB 3
  have h_lt_1308 : κ * θ < 1 := (mul_lt_mul'' val_151 h_le_5931 matrix_comparison_of_local_data.le hθ.le).trans_eq (one_mul 1)
  have h_le_4919 : κ * θ ≤ 1 := h_lt_1308.le
  have h_le_5732 : 0 ≤ κ * θ := by positivity
  set x0 := N (B 0) / N (B 3) with h_arg_1791
  set x1 := N (B 1) / N (B 3) with h_mem_1148
  have hx0 : 0 ≤ x0 := by positivity
  have h_ne_zero_926 : x0 ≤ x1 := div_le_div_of_nonneg_right hei_103 n0.le
  have hx1 : x1 ≤ 1 := (div_le_one n0).2 h13
  have h_loc_7420 : x0 ≤ ω := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) h_loc_968 ?_
    rw [hω]
    have h3 : x0 ^ 3 ≤ x1 := (pow_le_of_le_one hx0 (h_ne_zero_926.trans hx1) (by norm_num)).trans h_ne_zero_926
    calc x0 ^ 4 = x0 * x0 ^ 3 := by ring
      _ ≤ x0 * x1 := mul_le_mul_of_nonneg_left h3 hx0
  have h_le_3632 : x0 ≤ ω ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (sq_nonneg ω) ?_
    rw [← pow_mul, hω]
    calc x0 ^ 2 = x0 * x0 := by ring
      _ ≤ x0 * x1 := mul_le_mul_of_nonneg_left h_ne_zero_926 hx0
  have hα1 : N (B 0 / B 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hei_103 (N.nonneg _)
  have h_measurable_6 : N (B 0 / B 1) * N (eval_to_adjoin D δ B) ≤ 1 := by
    have h_le_3817 : (N (B 0 / B 1) * N (eval_to_adjoin D δ B)) ^ 14 ≤ 1 := by
      rw [mul_pow]
      calc N (B 0 / B 1) ^ 14 * N (eval_to_adjoin D δ B) ^ 14
          ≤ N (B 0 / B 1) ^ 2 * N (eval_to_adjoin D δ B) ^ 14 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (N.nonneg _) hα1 (by norm_num))
              (by positivity)
        _ ≤ _ := level_subgroup_of_matrix_and_polynomial
        _ ≤ 1 := max_le (pow_le_one₀ exc_101 mem_base_of_mem_dvr_localizations.le) (pow_le_one₀ (N.nonneg _) hα1)
    exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 h_le_3817
  have hU : B 1 / B 3 ≠ 0 := div_ne_zero (hB 1) (hB 3)
  have ha : B 0 / B 1 ≠ 0 := div_ne_zero (hB 0) (hB 1)
  have wed_100 : B 2 / B 3 ≠ 0 := div_ne_zero (hB 2) (hB 3)
  have h_le_1665 : exists_integral_adjoint_separator D (B 1 / B 3) = lam D B := rfl
  have h_loc_16229 : D (B 1 / B 3) ≠ 0 := by intro h; apply hl; rw [← h_le_1665]; simp [exists_integral_adjoint_separator, h]
  have h_loc_4753 : exists_iterate_close_to_constant D δ (B 1 / B 3) (B 1 / B 3) = 0 := h_loc_12483 _ hU (by rwa [h_le_1665])
  have h_loc_2156 : exists_iterate_close_to_constant D δ (B 1 / B 3) (B 0 / B 1) = B 0 / B 1 * (2 * eval_to_adjoin D δ B) := by
    rw [twice_evaluation_eq D δ B hB hl h2]; field_simp
  have h_loc_15339 : N (B 2 / B 3) = 1 := by rw [map_div₀, h23, div_self n0.ne']
  have h_loc_17169 : N (B 1 / B 3) = x1 := map_div₀ _ _ _
  have h_ne_zero_53 : N (B 0 / B 3) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (hei_103.trans h13) n0.le
  have h_mem_1729 : N ((B 0 + B 1) / B 3) ≤ 1 := g2.trans h_le_4919
  have hsum : B 0 + B 1 + B 2 + B 3 = 0 := by rw [← hs, Fin.sum_univ_four]
  have hms : N (exists_iterate_close_to_constant D δ (B 1 / B 3) ((B 0 + B 1) / B 3)) ≤ t := by
    have hsU : (B 0 + B 1) / B 3 = B 0 / B 1 * (B 1 / B 3) + B 1 / B 3 := by
      field_simp
    have e1 := log_height_add_le_of_finrank_le (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) (B 1 / B 3)
    have e2 := hmul (B 1 / B 3) (B 0 / B 1) (B 1 / B 3)
    have key : exists_iterate_close_to_constant D δ (B 1 / B 3) ((B 0 + B 1) / B 3) =
        (exists_iterate_close_to_constant D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3) + B 1 / B 3) -
          exists_iterate_close_to_constant D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) - exists_iterate_close_to_constant D δ (B 1 / B 3) (B 1 / B 3)) +
        (exists_iterate_close_to_constant D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) -
          B 0 / B 1 * exists_iterate_close_to_constant D δ (B 1 / B 3) (B 1 / B 3) -
          B 1 / B 3 * exists_iterate_close_to_constant D δ (B 1 / B 3) (B 0 / B 1)) +
        B 1 / B 3 * exists_iterate_close_to_constant D δ (B 1 / B 3) (B 0 / B 1) := by
      rw [hsU]; linear_combination (1 + B 0 / B 1) * h_loc_4753
    rw [key]
    have h_le_4977 : N (B 0 / B 1) * N (B 1 / B 3) ≤ 1 :=
      mul_le_one_of_le_one _ _ hα1 (N.nonneg _) (h_loc_17169 ▸ hx1)
    refine nonarchimedean_add_le N hN _ _ t (nonarchimedean_add_le N hN _ _ t ?_ ?_) ?_
    · refine e1.trans (mul_le_of_le_one_right exc_101 (max_le ?_ (h_loc_17169 ▸ hx1)))
      rw [map_mul]; exact h_le_4977
    · exact e2.trans (mul_le_of_le_one_right exc_101 h_le_4977)
    · rw [h_loc_2156, map_mul, map_mul, map_mul]
      calc N (B 1 / B 3) * (N (B 0 / B 1) * (N 2 * N (eval_to_adjoin D δ B)))
          = t * (N (B 1 / B 3) * (N (B 0 / B 1) * N (eval_to_adjoin D δ B))) := by rw [← ht]; ring
        _ ≤ t * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ exc_101
          exact mul_le_one_of_le_one _ _ (h_loc_17169 ▸ hx1) (by positivity) h_measurable_6
        _ = t := mul_one t
  have h_cont_63 : N (exists_iterate_close_to_constant D δ (B 1 / B 3) (B 2 / B 3)) ≤ t := by
    have hvs : B 2 / B 3 = -1 + -((B 0 + B 1) / B 3) := by
      have : B 2 = -(B 0 + B 1) - B 3 := by linear_combination hsum
      rw [this]; field_simp; ring
    rw [hvs]
    have e1 := log_height_add_le_of_finrank_le (B 1 / B 3) (-1) (-((B 0 + B 1) / B 3))
    have e2 := h_arg_8258 ((B 0 + B 1) / B 3)
    have spe_100 := h_arg_8258 1
    have hm1 : N (δ (-1)) ≤ t := by
      refine nonarchimedean_closed_ball_bound N hN (δ (-1) + δ 1) _ t ?_ ?_
      · simpa using spe_100
      · rw [show δ (-1) - (δ (-1) + δ 1) = -δ 1 by ring, AbsoluteValue.map_neg]; exact hδ1
    have key : exists_iterate_close_to_constant D δ (B 1 / B 3) (-1 + -((B 0 + B 1) / B 3)) =
        (exists_iterate_close_to_constant D δ (B 1 / B 3) (-1 + -((B 0 + B 1) / B 3)) - exists_iterate_close_to_constant D δ (B 1 / B 3) (-1) -
          exists_iterate_close_to_constant D δ (B 1 / B 3) (-((B 0 + B 1) / B 3))) + δ (-1) +
        (δ (-((B 0 + B 1) / B 3)) + δ ((B 0 + B 1) / B 3)) -
        exists_iterate_close_to_constant D δ (B 1 / B 3) ((B 0 + B 1) / B 3) := by
      rw [← adjusted_operator_neg_add D δ (B 1 / B 3), adjusted_operator_neg_one]; ring
    rw [key, sub_eq_add_neg]
    refine nonarchimedean_add_le N hN _ _ t
      (nonarchimedean_add_le N hN _ _ t (nonarchimedean_add_le N hN _ _ t ?_ hm1) ?_) ?_
    · refine e1.trans (mul_le_of_le_one_right exc_101 (max_le (by simp) ?_))
      rw [AbsoluteValue.map_neg]; exact h_mem_1729
    · exact e2.trans (mul_le_of_le_one_right exc_101 h_mem_1729)
    · rw [AbsoluteValue.map_neg]; exact hms
  have h3 : N (3 : F) ≤ 1 := by
    have h := hN 1 2
    rw [show (1 : F) + 2 = 3 by norm_num, map_one] at h
    exact h.trans (max_le le_rfl mem_base_of_mem_dvr_localizations.le)
  have abv_100 : N (6 : F) ≤ t := by
    rw [show (6 : F) = 2 * 3 by norm_num, map_mul]
    exact mul_le_of_le_one_right exc_101 h3
  have h7 : 1 ≤ N (7 : F) := by
    have h := hN 7 (-6)
    rw [show (7 : F) + -6 = 1 by norm_num, map_one, AbsoluteValue.map_neg] at h
    rcases le_max_iff.1 h with h | h
    · exact h
    · linarith
  have h_le_6345 : N (6 / 7 : F) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (by linarith) (N.nonneg _)
  obtain ⟨integral_finset, -, -, -⟩ := swapped_binary_expression D δ B 1 hB hl
  obtain ⟨h_arg_2302, h_loc_22380⟩ := integral_finset hs
  have h_mem_380 : ∀ r, x0 * N (is_term_binary_apply D B) ≤ r → N ((B 0 + B 1) / B 3) ≤ r →
      N (is_term_binary_apply D (exi_116 B)) ≤ r := by
    intro r h1 h2'
    rw [h_arg_2302, add_div]
    refine nonarchimedean_add_le N hN _ _ r ?_ ?_
    · rw [mul_div_right_comm, map_mul, map_div₀, h23]; exact h1
    · calc N ((B 0 + B 1) / B 2) = N ((B 0 + B 1) / B 3) := by rw [map_div₀, map_div₀, h23]
        _ ≤ r := h2'
  have h_le_3582 : N (is_term_binary_apply D (exi_116 B)) ≤ κ * θ :=
    h_mem_380 _ ((mul_le_mul_of_nonneg_right h_loc_7420 (N.nonneg _)).trans lift_compatibility_of_intertwining) g2
  have h_le_7293 : N (is_term_binary_apply D (exi_116 B)) < 1 := lt_of_le_of_lt h_le_3582 h_lt_1308
  have h_le_7177 : lam D (exi_116 B) ≠ 0 := by
    rw [lambda_swap_pairs D B hB]; exact neg_ne_zero.2 hl
  have hBc : ∀ i, exi_116 B i ≠ 0 := by
    intro i; fin_cases i
    exacts [hB 2, hB 3, hB 0, hB 1]
  refine ⟨⟨hl, lift_compatibility_of_intertwining, hz, ?_, ?_⟩, ⟨h_le_7177, ?_, ?_, ?_, ?_⟩⟩
  · intro heq
    refine ⟨polynomial_bound_of_joint_filtration heq, ?_⟩
    have h_loc_24857 : N (B 0 / B 1) = 1 := by rw [map_div₀, heq, div_self (N.pos hB1).ne']
    rw [h_loc_24857, one_mul] at h_measurable_6
    rw [map_mul]; exact mul_le_of_le_one_right exc_101 h_measurable_6
  · intro _
    refine ⟨?_, ?_⟩
    · rw [map_div₀, h_loc_15339, div_one]; exact h_cont_63
    · exact lift_compatibility_of_intertwining.trans (mul_le_mul_of_nonneg_left h_le_5931.le matrix_comparison_of_local_data.le)
  · rw [one_mul]; exact h_le_3582
  · have hif : (if N (exi_116 B 0) < N (exi_116 B 1) then (1 / 7 : F) else 1) = 1 :=
      (ite_eq_right_of_eq_false _ _
        (eq_false (by show ¬ N (B 2) < N (B 3); rw [h23]; exact lt_irrefl _)))
    rw [hif, h_loc_22380, one_mul, map_mul, AbsoluteValue.map_neg, map_div₀, h23]
    by_cases hlt : N (B 0) < N (B 1)
    · rw [(ite_eq_left_of_eq_true _ _ (eq_true hlt))] at hz
      have h_loc_9734 : (7 : F) ≠ 0 := fun h => by rw [h, map_zero] at h7; linarith
      have h_loc_7572 : (1 / 7 : F) + 6 / 7 = 1 := by
        rw [← add_div, div_eq_one_iff_eq h_loc_9734]; norm_num
      have coordinate_height_bound_one : local_parameter D B 1 = local_parameter D B (1 / 7) + 6 / 7 * is_term_binary_apply D B ^ 2 := by
        unfold local_parameter; linear_combination (-(is_term_binary_apply D B ^ 2)) * h_loc_7572
      rw [coordinate_height_bound_one]
      calc x0 * N (local_parameter D B (1 / 7) + 6 / 7 * is_term_binary_apply D B ^ 2)
          ≤ x0 * max (N (local_parameter D B (1 / 7))) (N (6 / 7 * is_term_binary_apply D B ^ 2)) :=
            mul_le_mul_of_nonneg_left (hN _ _) hx0
        _ = max (x0 * N (local_parameter D B (1 / 7))) (x0 * N (6 / 7 * is_term_binary_apply D B ^ 2)) :=
            mul_max_of_nonneg _ _ hx0
        _ ≤ κ * θ := by
          refine max_le ((mul_le_mul_of_nonneg_right h_loc_7420 (N.nonneg _)).trans hz) ?_
          rw [map_mul, map_pow]
          calc x0 * (N (6 / 7 : F) * N (is_term_binary_apply D B) ^ 2) ≤ ω ^ 2 * (1 * N (is_term_binary_apply D B) ^ 2) :=
                mul_le_mul h_le_3632 (mul_le_mul_of_nonneg_right h_le_6345 (by positivity))
                  (by positivity) (by positivity)
            _ = (ω * N (is_term_binary_apply D B)) ^ 2 := by ring
            _ ≤ (κ * θ) ^ 2 := pow_le_pow_left₀ (by positivity) lift_compatibility_of_intertwining 2
            _ ≤ κ * θ := pow_le_of_le_one h_le_5732 h_le_4919 two_ne_zero
    · rw [(ite_eq_right_of_eq_false _ _ (eq_false hlt))] at hz
      exact (mul_le_mul_of_nonneg_right h_loc_7420 (N.nonneg _)).trans hz
  · intro _
    refine ⟨h_le_7293, ?_⟩
    have hj := twice_evaluation_eq D δ (exi_116 B) hBc h_le_7177 h2
    simp only [swap_pairs_apply_1] at hj
    rw [hj, map_div₀, h_loc_15339, div_one, show B 3 / B 1 = (B 1 / B 3)⁻¹ from (inv_div _ _).symm]
    have e := hinv (B 1 / B 3) (B 2 / B 3) hU (by rwa [h_le_1665])
    have h_loc_17076 : D (B 2 / B 3) / exists_integral_adjoint_separator D (B 1 / B 3) = -(B 2 / B 3 * is_term_binary_apply D (exi_116 B)) := by
      simp only [is_term_binary_apply, swap_pairs_apply_1, lambda_swap_pairs D B hB]
      rw [h_le_1665]; unfold exists_integral_adjoint_separator; field_simp
    rw [h_loc_17076, AbsoluteValue.map_neg, map_mul, h_loc_15339, one_mul] at e
    exact nonarchimedean_closed_ball_bound N hN _ _ t h_cont_63 (e.trans (mul_le_of_le_one_right exc_101 h_le_7293.le))
  · intro heq
    have heq' : N (B 0) = N (B 1) := heq
    have h_loc_24857 : N (B 0 / B 1) = 1 := by rw [map_div₀, heq', div_self (N.pos hB1).ne']
    simp only [swap_pairs_apply_1]
    refine ⟨?_, ?_⟩
    · rw [map_div₀, h_loc_24857, div_one, show B 3 / B 1 = (B 1 / B 3)⁻¹ from (inv_div _ _).symm]
      have e := hinv (B 1 / B 3) (B 0 / B 1) hU (by rwa [h_le_1665])
      have h_loc_21159 : D (B 0 / B 1) / exists_integral_adjoint_separator D (B 1 / B 3) = B 0 / B 1 * is_term_binary_apply D B := by
        rw [h_le_1665]; simp only [is_term_binary_apply]; unfold exists_integral_adjoint_separator; field_simp
      rw [h_loc_21159, map_mul, h_loc_24857, one_mul] at e
      have hm : N (exists_iterate_close_to_constant D δ (B 1 / B 3) (B 0 / B 1)) ≤ t := by
        rw [h_loc_2156, map_mul, map_mul, h_loc_24857, one_mul]
        rw [h_loc_24857, one_mul] at h_measurable_6
        exact mul_le_of_le_one_right exc_101 h_measurable_6
      exact nonarchimedean_closed_ball_bound N hN _ _ t hm (e.trans (mul_le_of_le_one_right exc_101 (polynomial_bound_of_joint_filtration heq').le))
    · rw [one_mul]
      have hx : x0 = x1 := by rw [h_arg_1791, h_mem_1148, heq']
      have h_loc_7827 : ω ^ 2 = x1 := by
        have h4 : (ω ^ 2) ^ 2 = x1 ^ 2 := by rw [← pow_mul, hω, hx]; ring
        exact (pow_left_inj₀ (sq_nonneg ω) (by positivity) two_ne_zero).1 h4
      have h_le_5186 : θ ≤ ω := le_of_pow_le_pow_left₀ two_ne_zero h_loc_968 (by rw [h_loc_7827]; exact g1)
      refine h_mem_380 _ ?_ (g2.trans (mul_le_mul_of_nonneg_left h_le_5186 matrix_comparison_of_local_data.le))
      calc x0 * N (is_term_binary_apply D B) ≤ ω ^ 2 * N (is_term_binary_apply D B) := mul_le_mul_of_nonneg_right h_le_3632 (N.nonneg _)
        _ = ω * (ω * N (is_term_binary_apply D B)) := by ring
        _ ≤ ω * (κ * θ) := mul_le_mul_of_nonneg_left lift_compatibility_of_intertwining h_loc_968
        _ ≤ κ * ω := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h_loc_968 h_le_5931.le) matrix_comparison_of_local_data.le

theorem abs_eq_of_add_lt {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (m : ℝ) (hab : N a ≤ N b) (hs : N (a + b) < m) (hb : N b = m) : N a = N b := by
  by_contra h
  have h' := IsNonarchimedean.add_eq_max_of_ne (fun x => AbsoluteValue.map_neg N x) hN h
  rw [max_eq_right hab, hb] at h'
  linarith

theorem ordered_tail_cases {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ((ordered_tuple_of_valuation_lt w u 0 = u 0 ∧ ordered_tuple_of_valuation_lt w u 1 = u 1) ∨ (ordered_tuple_of_valuation_lt w u 0 = u 1 ∧ ordered_tuple_of_valuation_lt w u 1 = u 0)) ∧
    ((ordered_tuple_of_valuation_lt w u 2 = u 2 ∧ ordered_tuple_of_valuation_lt w u 3 = u 3) ∨ (ordered_tuple_of_valuation_lt w u 2 = u 3 ∧ ordered_tuple_of_valuation_lt w u 3 = u 2)) ∧
    w (ordered_tuple_of_valuation_lt w u 0) ≤ w (ordered_tuple_of_valuation_lt w u 1) ∧ w (ordered_tuple_of_valuation_lt w u 2) ≤ w (ordered_tuple_of_valuation_lt w u 3) := by
  unfold ordered_tuple_of_valuation_lt
  split_ifs <;> simp [Equiv.swap_apply_def] <;> simp_all [le_of_lt]

theorem abs_tuple_of_valuation {F : Type} [Field F] (w : Valuation F Γ) (N : AbsoluteValue F ℝ)
    (h_le_1960 : ∀ g, N g = hom_100 (w g)) (T : Fin 4 → F) (hT : ∀ i, T i ≠ 0)
    (hn : hom_100 (n746359 w T) = N (T 3)) (hn' : hom_100 (n746359 w (exi_116 T)) = N (T 3))
    (h23 : N (T 2) = N (T 3)) :
    0 ≤ wt w T ∧ wt w T ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3)) ∧
      wt w (exi_116 T) = 1 := by
  have n0 : 0 < N (T 3) := N.pos (hT 3)
  unfold wt
  rw [hn, hn']
  simp only [← h_le_1960, swap_pairs_apply_1, h23]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (N (T 3) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul n0.le]
    norm_num
    field_simp
  · rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul n0.le,
      div_eq_one_iff_eq (Real.rpow_pos_of_pos n0 _).ne']
    norm_num

theorem weighted_quad_norm_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (T : Fin 4 → F) (hT : ∀ i, T i ≠ 0) (t θ κ ω : ℝ) (exc_101 : 0 ≤ t)
    (hθ : 0 ≤ θ) (h_loc_3193 : t ≤ κ)
    (hω : ω ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3))) (h23 : N (T 2) = N (T 3)) (c : F)
    (hz : N (T 0 * T 1 * T 3 * local_parameter D T c ^ 4 / T 2 ^ 3) ≤ t ^ 4 * θ ^ 4) :
    ω * N (local_parameter D T c) ≤ κ * θ := by
  have n0 : N (T 3) ≠ 0 := (N.pos (hT 3)).ne'
  have h4 : (ω * N (local_parameter D T c)) ^ 4 ≤ (t * θ) ^ 4 := by
    have e : (ω * N (local_parameter D T c)) ^ 4 = N (T 0 * T 1 * T 3 * local_parameter D T c ^ 4 / T 2 ^ 3) := by
      rw [mul_pow, hω]
      simp only [map_div₀, map_mul, map_pow, h23]
      field_simp
    rw [e]
    calc _ ≤ t ^ 4 * θ ^ 4 := hz
      _ = _ := by ring
  have h := le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) h4
  exact h.trans (mul_le_mul_of_nonneg_right h_loc_3193 hθ)

theorem lambda_parameter_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (N : AbsoluteValue F ℝ) (T : Fin 4 → F)
    (hT : ∀ i, T i ≠ 0) (hs : ∑ i, T i = 0) (hl : lam D T ≠ 0) (t θ κ ω : ℝ) (exc_101 : 0 ≤ t)
    (hθ : 0 ≤ θ) (h_loc_3193 : t ≤ κ)
    (hω : ω ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3))) (h23 : N (T 2) = N (T 3))
    (h_exists_3 : N (T 0) = N (T 1))
    (hz : N (exi_116 T 0 * exi_116 T 1 * exi_116 T 3 *
      local_parameter D (exi_116 T) (if N (exi_116 T 0) < N (exi_116 T 1) then 1 / 7 else 1) ^ 4 /
        exi_116 T 2 ^ 3) ≤ t ^ 4 * θ ^ 4) :
    ω * N (local_parameter D T (if N (T 0) < N (T 1) then 1 / 7 else 1)) ≤ κ * θ := by
  have adj_101 : N (T 0) ≠ 0 := (N.pos (hT 0)).ne'
  have combined_bound_eq : N (T 3) ≠ 0 := (N.pos (hT 3)).ne'
  rw [(ite_eq_right_of_eq_false _ _ (eq_false (by rw [h_exists_3]; exact lt_irrefl _)))]
  simp only [swap_pairs_apply_1] at hz
  rw [(ite_eq_right_of_eq_false _ _ (eq_false (by rw [h23]; exact lt_irrefl _)))] at hz
  obtain ⟨integral_finset, -, -, -⟩ := swapped_binary_expression D δ T 1 hT hl
  rw [(integral_finset hs).2] at hz
  refine weighted_quad_norm_estimate D N T hT t θ κ ω exc_101 hθ h_loc_3193 hω h23 1 (le_of_eq_of_le ?_ hz)
  simp only [map_div₀, map_mul, map_pow, AbsoluteValue.map_neg, h23, ← h_exists_3]
  field_simp

theorem two_ne_zero_of_char_zero_base (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
  rwa [map_ofNat] at h

theorem real_value_lt_one_of_zero_order (Θ : Γ) (hΘ : Θ ≠ 0) (h_loc_6292 : sum_109 Θ = 0) (h1 : Θ < 1) : hom_100 Θ < 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, finite_criterion_of_specialization, -, -, -, -, -⟩ := homogeneous_bound_properties
  have h_loc_1724 : sum_109 (1 : Γ) = 0 := by simp [sum_109]; rfl
  by_contra hc
  have h_loc_21736 : (1 : Γ) ≤ Θ :=
    finite_criterion_of_specialization 1 Θ one_ne_zero hΘ (by rw [h_loc_6292, h_loc_1724]) (by rw [vanishing_bound_one]; exact not_lt.1 hc)
  exact absurd (lt_of_le_of_lt h_loc_21736 h1) (lt_irrefl _)

theorem generic_directional_estimate (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) (L Θ : Γ)
    (hN : w_arith.distance_configuration_condition.valuation_pair_condition_1 u S L Θ) (int_109 : w_arith.distance_configuration_condition.value_group_condition_1 u S Θ) :
    hom_100 (S.wei_121 2) < 1 ∧ 0 < Real.sqrt (hom_100 Θ) ∧ (Real.sqrt (hom_100 Θ) < 1 ∧ 0 < hom_100 (S.wei_121 2)) ∧
    exists_integral_lift_of_integer (hom_100 (S.wei_121 2)) (Real.sqrt (hom_100 Θ)) < 1 ∧
    ∀ b ∈ [ordered_tuple_of_valuation_lt S.wei_121 u, exi_116 (ordered_tuple_of_valuation_lt S.wei_121 u)],
      hom_100 (S.wei_121 (b 0)) ≤ hom_100 (S.wei_121 (b 1)) ∧ hom_100 (S.wei_121 (b 2)) ≤ hom_100 (S.wei_121 (b 3)) ∧
      CommonModulusApproximation_1 (fun g => hom_100 (S.wei_121 g)) D S.δ0 b (wt S.wei_121 b) (wt S.wei_121 (exi_116 b)) (hom_100 (S.wei_121 2))
        (Real.sqrt (hom_100 Θ)) (exists_integral_lift_of_integer (hom_100 (S.wei_121 2)) (Real.sqrt (hom_100 Θ))) := by
  obtain ⟨h_arg_10640, -, h_arg_4959, h_loc_20439, h_arg_779, hmono, -, h_arg_3337, -, h_arg_6285, -, h_arg_14518, h_loc_7204, h_arg_11020, -⟩ :=
    homogeneous_bound_properties
  obtain ⟨N, h_loc_24857, h_le_1960⟩ := h_arg_14518 F S.wei_121
  have h_loc_24996 : (fun g => hom_100 (S.wei_121 g)) = ⇑N := funext fun g => (h_le_1960 g).symm
  have hδ : absolute_value_operator_condition N S.δ0 := by have h := h_loc_7204 F S.wei_121 S.δ0 S.mul_vec_projection; rwa [h_loc_24996] at h
  have hle : ∀ g h : F, S.wei_121 g ≤ S.wei_121 h ↔ N g ≤ N h := by
    intro g h
    refine ⟨fun hgh => by rw [h_le_1960, h_le_1960]; exact hmono _ _ hgh, fun hgh => ?_⟩
    by_cases hg : g = 0
    · rw [hg, map_zero]; simp
    by_cases hh : h = 0
    · rw [hh, map_zero] at hgh; exact absurd (N.pos hg) (not_lt.2 hgh)
    exact h_arg_6285 _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
      (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) (by rw [← h_le_1960, ← h_le_1960]; exact hgh)
  have hlt : ∀ g h : F, S.wei_121 g < S.wei_121 h ↔ N g < N h := by
    intro g h; rw [← not_le, ← not_le, hle]
  have heqv : ∀ g h : F, S.wei_121 g = S.wei_121 h ↔ N g = N h := by
    intro g h; rw [le_antisymm_iff, le_antisymm_iff, hle, hle]
  have h_loc_18716 : S.wei_121 2 < 1 := by simpa using S.small
  obtain ⟨h_lt_325, -, h_le_3767, h_arg_7616, h_le_1350, h_ne_79, -⟩ := hN
  obtain ⟨homogeneous_pred, h_arg_11169, h_loc_4524, h_arg_8055⟩ := h_ne_79
  have mem_base_of_mem_dvr_localizations : N 2 < 1 := by
    by_contra h
    have h' := (hle 1 2).2 (by rw [map_one]; exact not_lt.1 h)
    rw [map_one] at h'
    exact absurd h_loc_18716 (not_lt.2 h')
  have h_lt_1328 : 0 < hom_100 Θ := lt_of_le_of_ne (h_loc_20439 Θ) (fun h => h_le_3767 ((h_arg_779 Θ).1 h.symm))
  have hθ : 0 < Real.sqrt (hom_100 Θ) := Real.sqrt_pos.2 h_lt_1328
  have h_loc_15200 : Real.sqrt (hom_100 Θ) ^ 2 = hom_100 Θ := Real.sq_sqrt (h_loc_20439 Θ)
  have h_loc_9489 : Real.sqrt (hom_100 Θ) < 1 :=
    (Real.sqrt_lt_sqrt (h_loc_20439 Θ) (real_value_lt_one_of_zero_order Θ h_le_3767 h_arg_7616 h_le_1350)).trans_eq Real.sqrt_one
  set θ := Real.sqrt (hom_100 Θ) with h_loc_20070
  obtain ⟨matrix_comparison_of_local_data, val_151, prime_condition_of_integral_matrix, h_le_5660, h_le_5931, exc_101⟩ := contraction_factor_bounds (N 2) θ mem_base_of_mem_dvr_localizations hθ h_loc_9489 (N.nonneg 2)
  have h_loc_3193 : N 2 ≤ exists_integral_lift_of_integer (N 2) θ := le_max_right _ _
  have h_loc_7101 : (2 : F) ≠ 0 := two_ne_zero_of_char_zero_base K F
  simp only [← h_le_1960]
  refine ⟨mem_base_of_mem_dvr_localizations, hθ, ⟨h_loc_9489, N.pos h_loc_7101⟩, val_151, ?_⟩
  obtain ⟨h_loc_22019, h_lt_235, h_arg_13418, h_arg_1204⟩ := ordered_tail_cases S.wei_121 u
  set B := ordered_tuple_of_valuation_lt S.wei_121 u with h_le_2249
  have h_loc_10124 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← hu.eq, Fin.sum_univ_four]
  have h_exists_12 : ∀ i, B i ≠ 0 := fun i => hu.ne _
  have h_loc_7443 : B 0 + B 1 = u 0 + u 1 := by
    rcases h_loc_22019 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, add_comm]
  have h_loc_18487 : B 2 + B 3 = u 2 + u 3 := by
    rcases h_lt_235 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, add_comm]
  have h_loc_18543 : ∑ i, B i = 0 := by
    rw [Fin.sum_univ_four]; linear_combination h_loc_7443 + h_loc_18487 + h_loc_10124
  have h_ne_zero_161 : B 0 + B 1 ≠ 0 := h_loc_7443 ▸ hu.off 0 1 (by decide)
  have h_ne_zero_736 : B 2 + B 3 ≠ 0 := h_loc_18487 ▸ hu.off 2 3 (by decide)
  have h_loc_4277 : n746359 S.wei_121 B = n746359 S.wei_121 u := by
    rw [tuple_max_eq_nested_max, tuple_max_eq_nested_max]
    rcases h_loc_22019 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h_lt_235 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
      rw [h0, h1, h2, h3] <;> ac_rfl
  have h_loc_12971 : n746359 S.wei_121 (exi_116 B) = n746359 S.wei_121 B := by
    rw [tuple_max_eq_nested_max, tuple_max_eq_nested_max]; simp only [swap_pairs_apply_1]; ac_rfl
  obtain ⟨⟨k, hk⟩, -⟩ := h_arg_11020 F S.wei_121 u
  have h_loc_13430 : hom_100 (n746359 S.wei_121 u) = N (u k) := by rw [hk, ← h_le_1960]
  have weight_le : ∀ j, N (B j) ≤ N (u k) := fun j =>
    (hle _ _).1 (by rw [← hk, ← h_loc_4277]; exact (h_arg_11020 F S.wei_121 B).2 j)
  have h_loc_10447 : N (B 0 + B 1) < N (u k) := by
    rw [h_loc_7443]; exact (hlt _ _).1 (hk ▸ h_arg_11169)
  have h_le_2175 : N (B 2 + B 3) < N (u k) := by
    rw [h_loc_18487, show u 2 + u 3 = -(u 0 + u 1) by linear_combination h_loc_10124,
      AbsoluteValue.map_neg, ← h_loc_7443]
    exact h_loc_10447
  have h_le_7713 : N (B 0) ≤ N (B 1) := (hle _ _).1 h_arg_13418
  have h_le_2265 : N (B 2) ≤ N (B 3) := (hle _ _).1 h_arg_1204
  have hle_127 : lam D B ≠ 0 := fun h => h_lt_325 (by rw [← homogeneous_pred, h, map_zero])
  obtain ⟨h_diff, -⟩ := int_109
  have h_loc_12931 : hom_100 (adjoint_conjugate_bracket_coordinates D S.wei_121 u) ≤ N 2 ^ 4 * θ ^ 4 := by
    have h := hmono _ _ h_diff
    rw [h_arg_10640, h_arg_4959, h_arg_4959, ← h_le_1960, ← h_loc_15200] at h
    refine h.trans (le_of_eq ?_)
    ring
  unfold adjoint_conjugate_bracket_coordinates at h_loc_12931
  have h_le_1496 : N (u k) = max (N (B 0)) (max (N (B 1)) (max (N (B 2)) (N (B 3)))) := by
    rw [← h_loc_13430, ← h_loc_4277, tuple_max_eq_nested_max, h_arg_3337, h_arg_3337, h_arg_3337, ← h_le_1960, ← h_le_1960, ← h_le_1960, ← h_le_1960]
  have h_ne_zero_334 : lam D (exi_116 B) ≠ 0 := by
    rw [lambda_swap_pairs D B h_exists_12]; exact neg_ne_zero.2 hle_127
  have h_ne_zero_555 : ∀ i, exi_116 B i ≠ 0 := by
    intro i; fin_cases i
    exacts [h_exists_12 2, h_exists_12 3, h_exists_12 0, h_exists_12 1]
  have h_loc_10346 : ∑ i, exi_116 B i = 0 := by
    rw [Fin.sum_univ_four] at h_loc_18543 ⊢
    simp only [swap_pairs_apply_1]
    linear_combination h_loc_18543
  have hmem : ∀ b, b ∈ [B, exi_116 B] → b = B ∨ b = exi_116 B := by
    intro b hb; simpa using hb
  by_cases hc : N (B 3) = N (u k)
  ·
    have h23 : N (B 2) = N (B 3) := abs_eq_of_add_lt N h_loc_24857 (B 2) (B 3) _ h_le_2265 h_le_2175 hc
    have h_loc_20288 : S.wei_121 (u 2) = S.wei_121 (u 3) := by
      rw [heqv]
      rcases h_lt_235 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [← h2, ← h3]; exact h23
      · rw [← h2, ← h3]; exact h23.symm
    rw [(ite_eq_left_of_eq_true _ _ (eq_true h_loc_20288))] at h_loc_12931
    have hn : hom_100 (n746359 S.wei_121 B) = N (B 3) := by rw [h_loc_4277, h_loc_13430, hc]
    have hn' : hom_100 (n746359 S.wei_121 (exi_116 B)) = N (B 3) := by rw [h_loc_12971, hn]
    obtain ⟨h_loc_968, hω, hwc⟩ := abs_tuple_of_valuation S.wei_121 N h_le_1960 B h_exists_12 hn hn' h23
    have hz := weighted_quad_norm_estimate D N B h_exists_12 (N 2) θ _ _ exc_101 hθ.le h_loc_3193 hω h23 _
      (by unfold four_tuple_coordinates at h_loc_12931; simp only [← h_le_1960, hlt] at h_loc_12931; exact h_loc_12931)
    have h3 : S.wei_121 (B 3) = n746359 S.wei_121 B :=
      le_antisymm ((h_arg_11020 F S.wei_121 B).2 3) (by rw [h_loc_4277, hk]; exact (hle _ _).2 hc.ge)
    obtain ⟨g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, -⟩ :=
      dyadic_lambda_estimate D S.wei_121 S.δ0 B Θ h_exists_12 h_ne_zero_161 hle_127 h_loc_18716 h_le_3767 h_le_1350 h_loc_7101 h_arg_13418 h3 h_loc_4524 h_arg_7616
    simp only [← h_le_1960] at g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration
    have h_loc_9143 := zero_sum_tuple_estimate D N h_loc_24857 S.δ0 hδ B h_loc_18543 h_exists_12 hle_127 h_loc_7101 θ (wt S.wei_121 B) mem_base_of_mem_dvr_localizations hθ h_loc_9489
      h_le_7713 (hc ▸ weight_le 1) h23 h_loc_968 hω g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration hz
    intro b hb
    rcases hmem b hb with rfl | rfl
    · exact ⟨h_le_7713, h_le_2265, by rw [hwc]; exact h_loc_9143.1⟩
    · exact ⟨h_le_2265, h_le_7713, by rw [bounded_dyadic_scale_involutive, hwc]; exact h_loc_9143.2⟩
  ·
    have h_loc_20368 : N (B 1) = N (u k) := by
      have par_101 : N (u k) = max (N (B 1)) (N (B 3)) := by
        rw [h_le_1496, max_eq_right h_le_2265, max_eq_right (le_max_of_le_left h_le_7713)]
      rcases max_choice (N (B 1)) (N (B 3)) with h | h
      · rw [par_101, h]
      · exact absurd (par_101.trans h).symm hc
    have hei_103 : N (B 0) = N (B 1) := abs_eq_of_add_lt N h_loc_24857 (B 0) (B 1) _ h_le_7713 h_loc_10447 h_loc_20368
    set T := exi_116 B with h_loc_10579
    have h_loc_18755 : N (T 2) = N (T 3) := hei_103
    have hn : hom_100 (n746359 S.wei_121 T) = N (T 3) := by rw [h_loc_12971, h_loc_4277, h_loc_13430]; exact h_loc_20368.symm
    have hn' : hom_100 (n746359 S.wei_121 (exi_116 T)) = N (T 3) := by
      rw [bounded_dyadic_scale_involutive, h_loc_4277, h_loc_13430]; exact h_loc_20368.symm
    obtain ⟨h_loc_968, hω, hwc⟩ := abs_tuple_of_valuation S.wei_121 N h_le_1960 T h_ne_zero_555 hn hn' h_loc_18755
    rw [bounded_dyadic_scale_involutive] at hwc
    have hz : wt S.wei_121 T * N (local_parameter D T (if N (T 0) < N (T 1) then 1 / 7 else 1)) ≤
        exists_integral_lift_of_integer (N 2) θ * θ := by
      by_cases h_loc_20288 : S.wei_121 (u 2) = S.wei_121 (u 3)
      · rw [(ite_eq_left_of_eq_true _ _ (eq_true h_loc_20288))] at h_loc_12931
        have h_exists_3 : N (T 0) = N (T 1) := by
          show N (B 2) = N (B 3)
          rw [heqv] at h_loc_20288
          rcases h_lt_235 with ⟨h2, h3⟩ | ⟨h2, h3⟩
          · rw [h2, h3]; exact h_loc_20288
          · rw [h2, h3]; exact h_loc_20288.symm
        have e : ordered_tuple_of_valuation_lt S.wei_121 u = exi_116 T := (bounded_dyadic_scale_involutive B).symm
        rw [e] at h_loc_12931
        unfold four_tuple_coordinates at h_loc_12931
        simp only [← h_le_1960, hlt] at h_loc_12931
        exact lambda_parameter_bound D S.δ0 N T h_ne_zero_555 h_loc_10346 h_ne_zero_334 (N 2) θ _ _ exc_101 hθ.le h_loc_3193 hω
          h_loc_18755 h_exists_3 h_loc_12931
      · rw [(ite_eq_right_of_eq_false _ _ (eq_false h_loc_20288))] at h_loc_12931
        unfold four_tuple_coordinates at h_loc_12931
        simp only [← h_le_1960, hlt] at h_loc_12931
        exact weighted_quad_norm_estimate D N T h_ne_zero_555 (N 2) θ _ _ exc_101 hθ.le h_loc_3193 hω h_loc_18755 _ h_loc_12931
    have h3 : S.wei_121 (T 3) = n746359 S.wei_121 T :=
      le_antisymm ((h_arg_11020 F S.wei_121 T).2 3)
        (by rw [h_loc_12971, h_loc_4277, hk]; exact (hle _ _).2 h_loc_20368.ge)
    obtain ⟨g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, -⟩ :=
      dyadic_lambda_estimate D S.wei_121 S.δ0 T Θ h_ne_zero_555 h_ne_zero_736 h_ne_zero_334 h_loc_18716 h_le_3767 h_le_1350 h_loc_7101 h_arg_1204 h3 h_arg_8055 h_arg_7616
    simp only [← h_le_1960] at g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration
    have h_loc_9143 := zero_sum_tuple_estimate D N h_loc_24857 S.δ0 hδ T h_loc_10346 h_ne_zero_555 h_ne_zero_334 h_loc_7101 θ (wt S.wei_121 T) mem_base_of_mem_dvr_localizations hθ
      h_loc_9489 h_le_2265 ((weight_le 3).trans h_loc_20368.ge) h_loc_18755 h_loc_968 hω g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration hz
    rw [bounded_dyadic_scale_involutive] at h_loc_9143
    intro b hb
    rcases hmem b hb with rfl | rfl
    · exact ⟨h_le_7713, h_le_2265, by rw [hwc]; exact h_loc_9143.2⟩
    · exact ⟨h_le_2265, h_le_7713, by rw [bounded_dyadic_scale_involutive, hwc]; exact h_loc_9143.1⟩

theorem order_mul_10 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [sum_109, ← WithZero.coe_mul]
  ring

theorem real_base_value_strict_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (x y : F) (h : S.wei_121 x < S.wei_121 y) : hom_100 (S.wei_121 x) < hom_100 (S.wei_121 y) := by
  obtain ⟨-, -, -, hnn, hz, -, -, -, -, hle, -⟩ := homogeneous_bound_properties
  have hy : S.wei_121 y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  by_contra hc
  push Not at hc
  by_cases hx : S.wei_121 x = 0
  · rw [hx, (hz 0).2 rfl] at hc
    exact hy ((hz _).1 (le_antisymm hc (hnn _)))
  · exact absurd (hle _ _ hy hx (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) hc) (not_le.2 h)

theorem tuple_norm_eq_of_constant {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (m : Γ)
    (hb : ∀ i, w (b i) = m) : n746359 w b = m :=
  le_antisymm (Finset.sup_le fun i _ => (hb i).le)
    ((hb 0).symm.le.trans (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))

theorem weight_eq_one_of_constant {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (m : Γ)
    (hm : m ≠ 0) (hb : ∀ i, w (b i) = m) : wt w b = 1 := by
  obtain ⟨-, -, -, hnn, hz, -⟩ := homogeneous_bound_properties
  have hpos : 0 < hom_100 m := lt_of_le_of_ne (hnn m) (fun h => hm ((hz m).1 h.symm))
  rw [wt, hb, hb, tuple_norm_eq_of_constant w b m hb, Real.mul_rpow hpos.le hpos.le, ← Real.rpow_add hpos,
    show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
  exact div_self (Real.rpow_pos_of_pos hpos _).ne'

theorem lambda_pair_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0) : lam D (exi_116 u) = -lam D u := by
  have h := D.leibniz (u 1 / u 3) (u 3 / u 1)
  rw [show u 1 / u 3 * (u 3 / u 1) = 1 by field_simp, Derivation.map_one_eq_zero, smul_eq_mul,
    smul_eq_mul] at h
  have e1 : exi_116 u 1 = u 3 := rfl
  have spe_100 : exi_116 u 3 = u 1 := rfl
  simp only [lam, exists_integral_adjoint_separator]
  rw [e1, spe_100]
  rw [div_eq_mul_inv, div_eq_mul_inv (D (u 1 / u 3)), inv_div, inv_div]
  linear_combination -h

theorem translated_frame_of_small_sum {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (u : Fin 4 → F) (hs : ∑ i, u i = 0) (hu : ∀ i, u i ≠ 0)
    (hei_103 : S.wei_121 (u 0 + u 1) < n746359 S.wei_121 u) (hM : TranslatedFrame u S) : ∀ i, S.wei_121 (u i) = n746359 S.wei_121 u := by
  have h23 : S.wei_121 (u 2 + u 3) < n746359 S.wei_121 u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by
      rw [Fin.sum_univ_four] at hs
      linear_combination hs
    rw [e, Valuation.map_neg]
    exact hei_103
  have pair : ∀ a b : F, S.wei_121 (a + b) < n746359 S.wei_121 u → S.wei_121 a = n746359 S.wei_121 u →
      S.wei_121 b = n746359 S.wei_121 u := by
    intro a b hab ha
    have e : b = (a + b) + -a := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, ha]),
      Valuation.map_neg, ha]
  by_contra eva_108
  push Not at eva_108
  obtain ⟨k, hk⟩ := eva_108
  have key : (S.wei_121 (u 0) = n746359 S.wei_121 u ∨ S.wei_121 (u 1) = n746359 S.wei_121 u) →
      (S.wei_121 (u 2) = n746359 S.wei_121 u ∨ S.wei_121 (u 3) = n746359 S.wei_121 u) → False := by
    intro h1 h2
    have a0 : S.wei_121 (u 0) = n746359 S.wei_121 u := h1.elim id (pair _ _ (by rwa [add_comm]))
    have a1 : S.wei_121 (u 1) = n746359 S.wei_121 u := pair _ _ hei_103 a0
    have a2 : S.wei_121 (u 2) = n746359 S.wei_121 u := h2.elim id (pair _ _ (by rwa [add_comm]))
    have a3 : S.wei_121 (u 3) = n746359 S.wei_121 u := pair _ _ h23 a2
    fin_cases k
    all_goals first | exact hk a0 | exact hk a1 | exact hk a2 | exact hk a3
  obtain ⟨i, j, hi, hj⟩ := hM
  suffices hc : ∃ c : K, S.wei_121 (u j / u i - algebraMap K F c) < 1 by
    obtain ⟨c, hc⟩ := hc
    exact hj c hc
  have form_nonneg_of_mem : n746359 S.wei_121 u ≠ 0 := by
    rw [← hi]
    exact (Valuation.ne_zero_iff _).2 (hu i)
  have hlt : ∀ x : F, S.wei_121 x < n746359 S.wei_121 u → S.wei_121 (x / u i) < 1 := by
    intro x hx
    rw [Valuation.map_div, hi, div_lt_one₀ (lt_of_le_of_ne zero_le (Ne.symm form_nonneg_of_mem))]
    exact hx
  by_cases hjn : S.wei_121 (u j) = n746359 S.wei_121 u
  · by_cases hij : j = i
    · subst hij
      refine ⟨1, ?_⟩
      rw [div_self (hu j), map_one, sub_self, Valuation.map_zero]
      exact zero_lt_one
    · refine ⟨-1, ?_⟩
      have hsum : S.wei_121 (u j + u i) < n746359 S.wei_121 u := by
        fin_cases i <;> fin_cases j
        all_goals first
          | exact absurd rfl hij
          | exact hei_103
          | exact h23
          | (rw [add_comm]; exact hei_103)
          | (rw [add_comm]; exact h23)
          | exact (key (Or.inl hi) (Or.inl hjn)).elim
          | exact (key (Or.inl hi) (Or.inr hjn)).elim
          | exact (key (Or.inr hi) (Or.inl hjn)).elim
          | exact (key (Or.inr hi) (Or.inr hjn)).elim
          | exact (key (Or.inl hjn) (Or.inl hi)).elim
          | exact (key (Or.inl hjn) (Or.inr hi)).elim
          | exact (key (Or.inr hjn) (Or.inl hi)).elim
          | exact (key (Or.inr hjn) (Or.inr hi)).elim
      have e : u j / u i - algebraMap K F (-1) = (u j + u i) / u i := by
        rw [map_neg, map_one]
        field_simp [hu i]
        ring
      rw [e]
      exact hlt _ hsum
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact hlt _ (lt_of_le_of_ne (Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ j))
      hjn)

theorem directional_bound_of_constant_value {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (δ : F → F) (b : Fin 4 → F) (m : Γ) (hm : m ≠ 0)
    (hb : ∀ i, S.wei_121 (b i) = m) :
    sum_109 (distinguished_value_2 D S.wei_121 δ b) = 0 ∧ hom_100 (distinguished_value_2 D S.wei_121 δ b) = hom_100 (S.wei_121 (derivation_expansion_with_integral_remainder D δ b 0)) ^ 4 := by
  obtain ⟨hmul, height_ratio_le, ten_101, hnn, hz, -⟩ := homogeneous_bound_properties
  have hpos : 0 < hom_100 m := lt_of_le_of_ne (hnn m) (fun h => hm ((hz m).1 h.symm))
  have hc : ¬ S.wei_121 (b 0) < S.wei_121 (b 1) := by rw [hb, hb]; exact lt_irrefl _
  have hnA := tuple_norm_eq_of_constant S.wei_121 b m hb
  refine ⟨?_, ?_⟩
  · unfold distinguished_value_2
    rw [hnA, ← hb 0, ← map_pow, ← Valuation.map_div]
    exact S.sum_compl_eq_zero_1 _
  · unfold distinguished_value_2
    rw [if_neg hc, hnA, height_ratio_le, ten_101, map_mul, map_mul, map_pow, hmul, hmul, ten_101, hb 0, hb 1]
    field_simp

theorem valuation_pair_estimate_3 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) (L Θ : Γ)
    (hN : w_arith.distance_configuration_condition.valuation_pair_condition_1 u S L Θ) (int_109 : w_arith.distance_configuration_condition.value_group_condition_1 u S Θ) :
    TranslatedFrame u S → S.wei_121 2 ^ 4 * Θ ^ 2 ≤ analytic_jet_coordinates D S.wei_121 S.δ0 u := by
  intro hM
  have lie_103 := hN
  obtain ⟨-, -, h_le_3767, h_arg_7616, h_le_1350, ⟨-, hei_103, h_loc_4524, -⟩, -⟩ := lie_103
  obtain ⟨hmul, -, ten_101, hnn, hz, -, -, hmax, -, hle, -, habs, hap, -⟩ := homogeneous_bound_properties
  obtain ⟨padic_matrix_condition, hna, h_loc_15339⟩ := habs F S.wei_121
  have szp_100 := translated_frame_of_small_sum S u hu.eq hu.ne hei_103 hM
  have h_mem_2285 : ∀ i, S.wei_121 (exi_116 u i) = n746359 S.wei_121 u := by
    intro i
    fin_cases i <;> simp [exi_116, szp_100]
  have h_loc_1661 : ordered_tuple_of_valuation_lt S.wei_121 u = u := by simp [ordered_tuple_of_valuation_lt, szp_100]
  have h_loc_1266 : ordered_tuple_of_valuation_lt S.wei_121 (exi_116 u) = exi_116 u := by simp [ordered_tuple_of_valuation_lt, h_mem_2285]
  have form_nonneg_of_mem : n746359 S.wei_121 u ≠ 0 := by
    rw [← szp_100 0]
    exact (Valuation.ne_zero_iff _).2 (hu.ne 0)
  obtain ⟨mem_base_of_mem_dvr_localizations, h_ne_zero_1249, h_loc_9489, h_le_1469, hb⟩ := generic_directional_estimate K F D u hu S L Θ hN int_109
  rw [h_loc_1661] at hb h_loc_4524
  obtain ⟨-, -, h_ne_zero_275⟩ := hb u (by simp)
  obtain ⟨-, -, h_lt_1192⟩ := hb (exi_116 u) (by simp)
  rw [weight_eq_one_of_constant S.wei_121 u _ form_nonneg_of_mem szp_100] at h_ne_zero_275
  rw [weight_eq_one_of_constant S.wei_121 (exi_116 u) _ form_nonneg_of_mem h_mem_2285] at h_lt_1192
  obtain ⟨homogeneous_pred, htA, -, -, -⟩ := h_ne_zero_275
  obtain ⟨-, h_mem_922, h_ne_zero_473, -, -⟩ := h_lt_1192
  have hc' : ¬ hom_100 (S.wei_121 (exi_116 u 0)) < hom_100 (S.wei_121 (exi_116 u 1)) := by
    rw [h_mem_2285, h_mem_2285]
    exact lt_irrefl _
  simp only [one_mul] at htA h_mem_922 h_ne_zero_473
  rw [if_neg hc'] at h_ne_zero_473
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  obtain ⟨-, hsG, -, -, -, h_loc_6512⟩ := dyadic_lambda_estimate D S.wei_121 S.δ0 u Θ hu.ne (hu.off 0 1 (by decide))
    homogeneous_pred h2 h_le_3767 h_le_1350 (two_ne_zero_of_char_zero_base K F) (by rw [szp_100, szp_100]) (szp_100 3) h_loc_4524 h_arg_7616
  have h_loc_13430 : hom_100 (n746359 S.wei_121 u) ≠ 0 := fun h => form_nonneg_of_mem ((hz _).1 h)
  have h_loc_22172 := h_loc_6512 (real_base_value_strict_comparison S _ _ (by rw [szp_100 1]; exact hei_103))
  rw [szp_100 1, szp_100 3, div_self h_loc_13430, Real.sqrt_one, mul_one] at h_loc_22172
  have h_loc_17525 : absolute_value_operator_condition padic_matrix_condition S.δ0 := by
    have h := hap F S.wei_121 S.δ0 S.mul_vec_projection
    rwa [show (fun g => hom_100 (S.wei_121 g)) = ⇑padic_matrix_condition from funext fun g => (h_loc_15339 g).symm] at h
  have hD := absolute_bound_of_sum_zero D padic_matrix_condition hna S.δ0 h_loc_17525 u hu.eq hu.ne (fun i => by rw [h_loc_15339, h_loc_15339, szp_100, szp_100])
    homogeneous_pred
  simp only [← h_loc_15339] at htA h_mem_922 h_ne_zero_473 hsG h_loc_22172 h_loc_9489 h_le_1469 mem_base_of_mem_dvr_localizations
  set θ := Real.sqrt (hom_100 Θ) with h_arg_9025
  set κ := exists_integral_lift_of_integer (padic_matrix_condition 2) θ with h_loc_12486
  have h_loc_8506 : 0 ≤ κ := le_trans h_ne_zero_1249.le (le_trans (le_max_right _ _) (le_max_left _ _))
  have exc_101 : 0 < padic_matrix_condition 2 := h_loc_9489.2
  have h_le_5931 : θ < 1 := h_loc_9489.1
  have h_le_2775 : κ * θ < 1 := by nlinarith
  have h_lt_784 : κ * θ < θ := by nlinarith
  have hneg : ∀ x, padic_matrix_condition (-x) = padic_matrix_condition x := fun x => AbsoluteValue.map_neg padic_matrix_condition x
  have hsub : ∀ x y r, padic_matrix_condition x ≤ r → padic_matrix_condition y ≤ r → padic_matrix_condition (x - y) ≤ r := fun x y r hx hy => by
    rw [sub_eq_add_neg]
    exact (hna _ _).trans (max_le hx (by rwa [hneg]))
  have h_loc_11251 : ∀ x y r, padic_matrix_condition x < r → padic_matrix_condition y < r → padic_matrix_condition (x - y) < r := fun x y r hx hy => by
    rw [sub_eq_add_neg]
    exact (hna _ _).trans_lt (max_lt hx (by rwa [hneg]))
  have h_diff_20 : padic_matrix_condition (D (is_term_binary_apply D (exi_116 u)) / lam D u) ≤ κ * θ := by
    have e : D (is_term_binary_apply D (exi_116 u)) / lam D u =
        -(local_parameter D (exi_116 u) 1 - is_term_binary_apply D (exi_116 u) - is_term_binary_apply D (exi_116 u) ^ 2) := by
      rw [local_parameter, lambda_pair_swap D u (hu.ne 1) (hu.ne 3), div_neg]
      ring
    rw [e, hneg]
    refine hsub _ _ _ (hsub _ _ _ h_ne_zero_473 h_mem_922) ?_
    rw [AbsoluteValue.map_pow]
    nlinarith [padic_matrix_condition.nonneg (is_term_binary_apply D (exi_116 u))]
  have hU : padic_matrix_condition (u 1 / u 3) = 1 := by
    rw [map_div₀, h_loc_15339, h_loc_15339, szp_100, szp_100, div_self h_loc_13430]
  have hc1 : padic_matrix_condition (1 + is_term_binary_apply D u + is_term_binary_apply D (exi_116 u)) = 1 := by
    have h_lt_299 : padic_matrix_condition (is_term_binary_apply D u + is_term_binary_apply D (exi_116 u)) < padic_matrix_condition 1 := by
      rw [AbsoluteValue.map_one]
      exact lt_of_le_of_lt ((hna _ _).trans (max_le htA h_mem_922)) h_le_2775
    rw [add_assoc, IsNonarchimedean.add_eq_left_of_lt hneg h_lt_299 hna, AbsoluteValue.map_one]
  set Y := derivation_expansion_with_integral_remainder D S.δ0 u 0 with h_loc_21456
  set Y' := derivation_expansion_with_integral_remainder D S.δ0 (exi_116 u) 0 with h_arg_11979
  set M := exists_iterate_close_to_constant D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3) with h_arg_5284
  have hY : padic_matrix_condition 2 * θ ≤ max (padic_matrix_condition Y) (padic_matrix_condition Y') := by
    by_contra hcon
    push Not at hcon
    have h_le_6454 := lt_of_le_of_lt (le_max_left _ _) hcon
    have h_le_5311 := lt_of_le_of_lt (le_max_right _ _) hcon
    have e : (1 + is_term_binary_apply D u + is_term_binary_apply D (exi_116 u)) * M =
        u 1 / u 3 * Y - Y' - (u 0 + u 1) / u 3 * (Y + Y') -
          (u 1 / u 3 * Y - Y' - (1 + is_term_binary_apply D u + is_term_binary_apply D (exi_116 u)) * M -
            (u 0 + u 1) / u 3 * (Y + Y')) := by ring
    have hlt : padic_matrix_condition ((1 + is_term_binary_apply D u + is_term_binary_apply D (exi_116 u)) * M) < padic_matrix_condition 2 * θ := by
      rw [e]
      refine h_loc_11251 _ _ _ (h_loc_11251 _ _ _ (h_loc_11251 _ _ _ ?_ h_le_5311) ?_) ?_
      · rw [AbsoluteValue.map_mul, hU, one_mul]
        exact h_le_6454
      · rw [AbsoluteValue.map_mul]
        have h3 : padic_matrix_condition (Y + Y') < padic_matrix_condition 2 * θ := (hna _ _).trans_lt (max_lt h_le_6454 h_le_5311)
        have hs1 : padic_matrix_condition ((u 0 + u 1) / u 3) ≤ 1 := hsG.trans h_le_2775.le
        calc _ ≤ 1 * padic_matrix_condition (Y + Y') := mul_le_mul_of_nonneg_right hs1 (padic_matrix_condition.nonneg _)
          _ < _ := by rw [one_mul]; exact h3
      · refine hD.trans_lt (mul_lt_mul_of_pos_left ?_ exc_101)
        exact (max_le (max_le htA h_mem_922) (max_le hsG h_diff_20)).trans_lt h_lt_784
    rw [AbsoluteValue.map_mul, hc1, one_mul, h_loc_22172] at hlt
    exact lt_irrefl _ hlt
  have h_loc_99 := directional_bound_of_constant_value D S S.δ0 u _ form_nonneg_of_mem szp_100
  have hya := directional_bound_of_constant_value D S S.δ0 (exi_116 u) _ form_nonneg_of_mem h_mem_2285
  have h_loc_7969 : analytic_jet_coordinates D S.wei_121 S.δ0 u = max (distinguished_value_2 D S.wei_121 S.δ0 u) (distinguished_value_2 D S.wei_121 S.δ0 (exi_116 u)) := by
    simp only [analytic_jet_coordinates, distinguished_group_element, h_loc_1661, h_loc_1266]
  have adj_101 : 0 ≤ padic_matrix_condition 2 * θ := mul_nonneg exc_101.le h_ne_zero_1249.le
  have h_le_3665 : (padic_matrix_condition 2 * θ) ^ 4 ≤ hom_100 (analytic_jet_coordinates D S.wei_121 S.δ0 u) := by
    rw [h_loc_7969, hmax, h_loc_99.2, hya.2, ← h_loc_15339, ← h_loc_15339]
    rcases le_max_iff.1 hY with h | h
    · exact (pow_le_pow_left₀ adj_101 h 4).trans (le_max_left _ _)
    · exact (pow_le_pow_left₀ adj_101 h 4).trans (le_max_right _ _)
  have h_loc_5616 : hom_100 (S.wei_121 2 ^ 4 * Θ ^ 2) = (padic_matrix_condition 2 * θ) ^ 4 := by
    rw [hmul, ten_101, ten_101, ← h_loc_15339, mul_pow, show θ ^ 4 = (θ ^ 2) ^ 2 by ring, h_arg_9025,
      Real.sq_sqrt (hnn Θ)]
  have h_lt_801 : 0 < (padic_matrix_condition 2 * θ) ^ 4 := pow_pos (mul_pos exc_101 h_ne_zero_1249) 4
  have h_lt_325 : S.wei_121 2 ^ 4 * Θ ^ 2 ≠ 0 := by
    intro h
    rw [h, (hz 0).2 rfl] at h_loc_5616
    linarith
  have hlo_118 : analytic_jet_coordinates D S.wei_121 S.δ0 u ≠ 0 := by
    intro h
    rw [h, (hz 0).2 rfl] at h_le_3665
    linarith
  have h_loc_20154 : sum_109 (S.wei_121 2 ^ 4 * Θ ^ 2) = 0 := by
    have h_le_6587 : S.wei_121 2 ^ 4 ≠ 0 := left_ne_zero_of_mul h_lt_325
    rw [order_mul_10 _ _ h_le_6587 (pow_ne_zero _ h_le_3767), ← map_pow, S.sum_compl_eq_zero_1, pow_two,
      order_mul_10 _ _ h_le_3767 h_le_3767, h_arg_7616]
    rfl
  have h_loc_14074 : sum_109 (analytic_jet_coordinates D S.wei_121 S.δ0 u) = 0 := by
    rw [h_loc_7969]
    rcases max_choice (distinguished_value_2 D S.wei_121 S.δ0 u) (distinguished_value_2 D S.wei_121 S.δ0 (exi_116 u)) with h | h <;> rw [h]
    · exact h_loc_99.1
    · exact hya.1
  exact hle _ _ h_lt_325 hlo_118 (by rw [h_loc_20154, h_loc_14074]) (h_loc_5616 ▸ h_le_3665)

theorem weighted_max_eq_of_unit_error {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x x0 ε : F) (ω M : ℝ) (hω : 0 ≤ ω) (hε : N ε = 1) (h : ω * N (x - ε * x0) ≤ M) :
    max (ω * N x) M = max (ω * N x0) M := by
  have h0 : N (ε * x0) = N x0 := by rw [N.map_mul, hε, one_mul]
  have h1 : N x ≤ max (N (x - ε * x0)) (N x0) := by
    have := hN (x - ε * x0) (ε * x0)
    rwa [sub_add_cancel, h0] at this
  have h2 : N x0 ≤ max (N (x - ε * x0)) (N x) := by
    have := hN (ε * x0 - x) x
    rwa [sub_add_cancel, h0, N.map_sub] at this
  apply le_antisymm
  · apply max_le _ (le_max_right _ _)
    rcases le_max_iff.mp h1 with h3 | h3
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left h3 hω).trans h)
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h3 hω)
  · apply max_le _ (le_max_right _ _)
    rcases le_max_iff.mp h2 with h3 | h3
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left h3 hω).trans h)
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h3 hω)

theorem abs_seven_eq_one_of_two_lt_one {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (h2 : N 2 < 1) : N 7 = 1 := by
  have h_loc_9582 : N 8 < 1 := by
    have e : (8 : F) = 2 ^ 3 := by norm_num
    rw [e, map_pow]
    exact pow_lt_one₀ (N.nonneg 2) h2 (by norm_num)
  have ha := hN 7 (-8)
  have hb := hN 8 (-1)
  have e1 : (7 : F) + -8 = -1 := by norm_num
  have e2 : (8 : F) + -1 = 7 := by norm_num
  rw [e1] at ha
  rw [e2] at hb
  simp only [AbsoluteValue.map_neg, AbsoluteValue.map_one] at ha hb
  apply le_antisymm (hb.trans (max_le h_loc_9582.le le_rfl))
  rcases le_max_iff.mp ha with h | h
  · exact h
  · linarith

theorem abs_one_add_eq_one {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x : F) (hx : N x < 1) : N (1 + x) = 1 := by
  have ha := hN (1 + x) (-x)
  have hb := hN 1 x
  rw [add_neg_cancel_right, N.map_neg, N.map_one] at ha
  rw [N.map_one] at hb
  apply le_antisymm (hb.trans (max_le le_rfl hx.le))
  rcases le_max_iff.mp ha with h | h
  · exact h
  · linarith

theorem mul_error_le_of_bounds (e X t θ κ ω M : ℝ) (hω : 0 ≤ ω) (ht : 0 ≤ t) (hκ : 0 ≤ κ)
    (he : e ≤ t * X) (hX : ω * X ≤ κ * θ) (hM : t * θ ≤ M) : ω * e ≤ κ * M := by
  calc ω * e ≤ ω * (t * X) := mul_le_mul_of_nonneg_left he hω
    _ = t * (ω * X) := by ring
    _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left hX ht
    _ = κ * (t * θ) := by ring
    _ ≤ κ * M := mul_le_mul_of_nonneg_left hM hκ

theorem weighted_norm_add_le {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (ω M : ℝ) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a + b) ≤ M := by
  rcases le_max_iff.mp (hN a b) with h | h
  · exact (mul_le_mul_of_nonneg_left h hω).trans ha
  · exact (mul_le_mul_of_nonneg_left h hω).trans hb

theorem log_deriv_mul_of_ne {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) : exists_integral_adjoint_separator D (g * h) = exists_integral_adjoint_separator D g + exists_integral_adjoint_separator D h := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring


theorem operator_comparison_of_derivation_shift {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ δ' : F → F) (hδ : absolute_value_operator_condition N δ)
    (prime_measure_eq_3 : absolute_value_operator_condition N δ') (hφ : ∃ φ : F, ∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g)
    (b : Fin 4 → F) (hs : ∑ i, b i = 0) (hb : ∀ i, b i ≠ 0) (hei_103 : N (b 0) ≤ N (b 1))
    (h23 : N (b 2) ≤ N (b 3)) (t θ κ ω ω' : ℝ) (ht : N 2 = t) (mem_base_of_mem_dvr_localizations : t < 1) (hθ : 0 < θ)
    (h_loc_9489 : θ < 1 ∧ 0 < t) (h_loc_8506 : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω) (h_loc_10146 : 0 ≤ ω')
    (hS : CommonModulusApproximation_1 N D δ b ω ω' t θ κ) (hS' : CommonModulusApproximation_1 N D δ (exi_116 b) ω' ω t θ κ)
    (π : Equiv.Perm (Fin 4)) (hπ : π = 1 ∨ (π = Equiv.swap 0 1 ∧ N (b 0) = N (b 1))) (c : F)
    (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1))) :
    max (ω * N (derivation_expansion_with_integral_remainder D δ' (b ∘ π) c)) (κ * orbit_approximation N D δ b ω ω' t θ) =
      max (ω * N (derivation_expansion_with_integral_remainder D δ b (select_by_norm N b))) (κ * orbit_approximation N D δ b ω ω' t θ) := by
  obtain ⟨hl, htA, bounded_integral_weighted_coeff, h_arg_5732, -⟩ := hS
  obtain ⟨φ, hφ⟩ := hφ
  have h_le_2249 := (weighted_derivative_estimates D N hN δ hδ).2.2.2.2.2.1 δ' φ
  have exc_101 : 0 ≤ t := by rw [← ht]; exact N.nonneg 2
  have h7 : N 7 = 1 := abs_seven_eq_one_of_two_lt_one N hN (by rw [ht]; exact mem_base_of_mem_dvr_localizations)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · rw [map_div₀, N.map_one, h7]; norm_num
    · rw [N.map_zero]; norm_num
  have h_loc_6215 : t * θ ≤ orbit_approximation N D δ b ω ω' t θ := le_max_left _ _
  have hlo_101 : ∀ e X : ℝ, e ≤ t * X → ω * X ≤ κ * θ → ω * e ≤ κ * orbit_approximation N D δ b ω ω' t θ :=
    fun e X he hX => mul_error_le_of_bounds e X t θ κ ω _ hω exc_101 h_loc_8506 he hX h_loc_6215
  have hmax : ∀ A B : ℝ, ω * A ≤ κ * θ → ω * B ≤ κ * θ → ω * max A B ≤ κ * θ := by
    intro A B hA hB
    rw [mul_max_of_nonneg _ _ hω]
    exact max_le hA hB
  rcases lt_or_eq_of_le hei_103 with hlt | heq
  · have h_loc_6046 : π = 1 := by
      rcases hπ with h | ⟨-, h⟩
      · exact h
      · exact absurd h (ne_of_lt hlt)
    have h_le_6282 : c = 1 / 7 := by
      rcases hc with h | ⟨-, h⟩
      · exact h
      · exact absurd h (ne_of_lt hlt)
    subst h_loc_6046 h_le_6282
    rw [if_pos hlt] at bounded_integral_weighted_coeff
    have h_mem_2362 : select_by_norm N b = 1 / 7 := by unfold select_by_norm; rw [if_pos hlt]
    rw [Equiv.Perm.coe_one, Function.comp_id, h_mem_2362]
    apply weighted_max_eq_of_unit_error N hN _ _ 1 ω _ hω N.map_one
    rw [one_mul]
    have hB := h_le_2249 b (1 / 7) hφ hb hl hc1
    rw [ht] at hB
    exact hlo_101 _ _ hB (hmax _ _ htA bounded_integral_weighted_coeff)
  obtain ⟨h_le_7293, h_le_6828⟩ := h_arg_5732 heq
  rw [if_neg (not_lt.mpr heq.ge)] at bounded_integral_weighted_coeff
  have h_mem_2362 : select_by_norm N b = 0 := by unfold select_by_norm; rw [if_neg (not_lt.mpr heq.ge)]
  have h_le_2913 : N (is_term_binary_apply D b ^ 2) ≤ N (is_term_binary_apply D b) := by
    rw [map_pow]; nlinarith [N.nonneg (is_term_binary_apply D b)]
  have h_loc_8133 : ∀ c : F, N c ≤ 1 → N (c - 1) ≤ 1 := by
    intro c hc
    have := hN c (-1)
    rw [← sub_eq_add_neg, N.map_neg, N.map_one] at this
    exact this.trans (max_le hc le_rfl)
  have h_loc_22380 : ∀ c : F, N c ≤ 1 → ω * N (local_parameter D b c) ≤ κ * θ := by
    intro c hc
    have e : local_parameter D b c = local_parameter D b 1 + (c - 1) * is_term_binary_apply D b ^ 2 := by unfold local_parameter; ring
    rw [e]
    have h1 : N ((c - 1) * is_term_binary_apply D b ^ 2) ≤ N (is_term_binary_apply D b) := by
      rw [N.map_mul]
      calc N (c - 1) * N (is_term_binary_apply D b ^ 2) ≤ 1 * N (is_term_binary_apply D b ^ 2) :=
            mul_le_mul_of_nonneg_right (h_loc_8133 c hc) (N.nonneg _)
        _ ≤ N (is_term_binary_apply D b) := by rw [one_mul]; exact h_le_2913
    calc ω * N (local_parameter D b 1 + (c - 1) * is_term_binary_apply D b ^ 2)
        ≤ ω * max (N (local_parameter D b 1)) (N (is_term_binary_apply D b)) :=
          mul_le_mul_of_nonneg_left ((hN _ _).trans (max_le_max le_rfl h1)) hω
      _ ≤ κ * θ := hmax _ _ bounded_integral_weighted_coeff htA
  rw [h_mem_2362]
  rcases hπ with h_loc_6046 | ⟨h_surj_33, -⟩
  · subst h_loc_6046
    rw [Equiv.Perm.coe_one, Function.comp_id]
    apply weighted_max_eq_of_unit_error N hN _ _ 1 ω _ hω N.map_one
    have e : derivation_expansion_with_integral_remainder D δ' b c - 1 * derivation_expansion_with_integral_remainder D δ b 0 =
        (derivation_expansion_with_integral_remainder D δ' b c - derivation_expansion_with_integral_remainder D δ b c) + c * is_term_binary_apply D b * (2 * eval_to_adjoin D δ b) := by unfold derivation_expansion_with_integral_remainder; ring
    rw [e]
    apply weighted_norm_add_le N hN _ _ ω _ hω
    · have hB := h_le_2249 b c hφ hb hl hc1
      rw [ht] at hB
      exact hlo_101 _ _ hB (hmax _ _ htA (h_loc_22380 c hc1))
    · apply hlo_101 _ (N (is_term_binary_apply D b)) _ htA
      rw [N.map_mul (c * is_term_binary_apply D b), N.map_mul c]
      have := mul_le_mul (mul_le_mul_of_nonneg_right hc1 (N.nonneg (is_term_binary_apply D b))) h_le_6828
        (N.nonneg _) (mul_nonneg zero_le_one (N.nonneg _))
      calc N c * N (is_term_binary_apply D b) * N (2 * eval_to_adjoin D δ b) ≤ 1 * N (is_term_binary_apply D b) * t := this
        _ = t * N (is_term_binary_apply D b) := by ring
  · subst h_surj_33
    have hu1 : N (1 + is_term_binary_apply D b) = 1 := abs_one_add_eq_one N hN _ h_le_7293
    have h1t : 1 + is_term_binary_apply D b ≠ 0 := by
      intro h; rw [h, N.map_zero] at hu1; norm_num at hu1
    obtain ⟨h_le_350, h_loc_13822⟩ := (swapped_binary_expression D δ b c hb hl).2.1 h1t
    have hb' : ∀ i, (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) i ≠ 0 := fun i => hb _
    have hl' : lam D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) ≠ 0 := by
      have e1 : (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 1 = b 0 := by simp
      have spe_100 : (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 3 = b 3 := by
        simp [Equiv.swap_apply_of_ne_of_ne]
      have homogeneous_pred : lam D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) = exists_integral_adjoint_separator D (b 0 / b 3) := by
        unfold lam; rw [e1, spe_100]
      have hq : b 0 / b 3 = b 0 / b 1 * (b 1 / b 3) := by
        field_simp [hb 1, hb 3]
      have core_of_structural_hypotheses : exists_integral_adjoint_separator D (b 0 / b 1) = is_term_binary_apply D b * lam D b := by
        unfold is_term_binary_apply; rw [div_mul_cancel₀ _ hl]
      rw [homogeneous_pred, hq, log_deriv_mul_of_ne D _ _ (div_ne_zero (hb 0) (hb 1)) (div_ne_zero (hb 1) (hb 3)),
        core_of_structural_hypotheses]
      change is_term_binary_apply D b * lam D b + lam D b ≠ 0
      have e : is_term_binary_apply D b * lam D b + lam D b = lam D b * (1 + is_term_binary_apply D b) := by ring
      rw [e]
      exact mul_ne_zero hl h1t
    have h_mem_922 : ω * N (is_term_binary_apply D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1))) ≤ κ * θ := by
      rw [h_le_350, N.map_neg, map_div₀, hu1, div_one]; exact htA
    have h_ne_zero_473 : ω * N (local_parameter D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c) ≤ κ * θ := by
      rw [h_loc_13822]
      have h1 : N (-(local_parameter D b 1 / (1 + is_term_binary_apply D b) ^ 3)) = N (local_parameter D b 1) := by
        rw [N.map_neg, map_div₀, map_pow, hu1, one_pow, div_one]
      have h2 : N ((c - 1) * (is_term_binary_apply D b / (1 + is_term_binary_apply D b)) ^ 2) ≤ N (is_term_binary_apply D b) := by
        rw [div_pow, N.map_mul, map_div₀, map_pow N (1 + is_term_binary_apply D b) 2, hu1, one_pow, div_one]
        calc N (c - 1) * N (is_term_binary_apply D b ^ 2) ≤ 1 * N (is_term_binary_apply D b ^ 2) :=
              mul_le_mul_of_nonneg_right (h_loc_8133 c hc1) (N.nonneg _)
          _ ≤ N (is_term_binary_apply D b) := by rw [one_mul]; exact h_le_2913
      calc ω * N (-(local_parameter D b 1 / (1 + is_term_binary_apply D b) ^ 3) + (c - 1) * (is_term_binary_apply D b / (1 + is_term_binary_apply D b)) ^ 2)
          ≤ ω * max (N (local_parameter D b 1)) (N (is_term_binary_apply D b)) :=
            mul_le_mul_of_nonneg_left ((hN _ _).trans (by rw [h1]; exact max_le_max le_rfl h2)) hω
        _ ≤ κ * θ := hmax _ _ bounded_integral_weighted_coeff htA
    have h_loc_9617 : ω * N (D (is_term_binary_apply D b) / lam D b) ≤ κ * θ := by
      have e : D (is_term_binary_apply D b) / lam D b = local_parameter D b 0 + -is_term_binary_apply D b := by unfold local_parameter; ring
      rw [e]
      calc ω * N (local_parameter D b 0 + -is_term_binary_apply D b) ≤ ω * max (N (local_parameter D b 0)) (N (is_term_binary_apply D b)) :=
            mul_le_mul_of_nonneg_left ((hN _ _).trans (by rw [N.map_neg])) hω
        _ ≤ κ * θ := hmax _ _ (h_loc_22380 0 (by rw [N.map_zero]; norm_num)) htA
    have hε : N (-1 / (1 + is_term_binary_apply D b) ^ 2) = 1 := by
      rw [map_div₀, N.map_neg, N.map_one, map_pow, hu1]; norm_num
    have hE := nonarchimedean_tuple_estimate D N hN δ hδ b 0 c hb hl h_le_7293 hc1 (by nlinarith)
    have hB := h_le_2249 _ c hφ hb' hl' hc1
    rw [ht] at hE hB
    apply weighted_max_eq_of_unit_error N hN _ _ (-1 / (1 + is_term_binary_apply D b) ^ 2) ω _ hω hε
    have e : derivation_expansion_with_integral_remainder D δ' (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c - -1 / (1 + is_term_binary_apply D b) ^ 2 * derivation_expansion_with_integral_remainder D δ b 0 =
        (derivation_expansion_with_integral_remainder D δ' (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c - derivation_expansion_with_integral_remainder D δ (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c) +
        (derivation_expansion_with_integral_remainder D δ (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c +
          (derivation_expansion_with_integral_remainder D δ b 0 - 2 * eval_to_adjoin D δ b * (D (is_term_binary_apply D b) / (lam D b * (1 + is_term_binary_apply D b)) + (0 + c) * is_term_binary_apply D b)) /
            (1 + is_term_binary_apply D b) ^ 2) +
        2 * eval_to_adjoin D δ b * (D (is_term_binary_apply D b) / (lam D b * (1 + is_term_binary_apply D b)) + (0 + c) * is_term_binary_apply D b) /
          (1 + is_term_binary_apply D b) ^ 2 := by
      ring
    rw [e]
    apply weighted_norm_add_le N hN _ _ ω _ hω
    apply weighted_norm_add_le N hN _ _ ω _ hω
    · exact hlo_101 _ _ hB (hmax _ _ h_mem_922 h_ne_zero_473)
    · exact hlo_101 _ _ hE (hmax _ _ htA h_ne_zero_473)
    · apply hlo_101 _ (max (N (D (is_term_binary_apply D b) / lam D b)) (N (is_term_binary_apply D b))) _ (hmax _ _ h_loc_9617 htA)
      rw [map_div₀, map_pow, hu1, one_pow, div_one, N.map_mul]
      have hX : N (D (is_term_binary_apply D b) / (lam D b * (1 + is_term_binary_apply D b)) + (0 + c) * is_term_binary_apply D b) ≤
          max (N (D (is_term_binary_apply D b) / lam D b)) (N (is_term_binary_apply D b)) := by
        refine (hN _ _).trans (max_le_max ?_ ?_)
        · rw [← div_div, map_div₀, hu1, div_one]
        · rw [zero_add, N.map_mul]
          calc N c * N (is_term_binary_apply D b) ≤ 1 * N (is_term_binary_apply D b) :=
                mul_le_mul_of_nonneg_right hc1 (N.nonneg _)
            _ = N (is_term_binary_apply D b) := one_mul _
      exact mul_le_mul h_le_6828 hX (N.nonneg _) exc_101

theorem max_weighted_abs_eq_of_sub_le {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (x y : F) (hω : 0 ≤ ω) (h : ω * N (x - y) ≤ M) :
    max (ω * N x) M = max (ω * N y) M := by
  have h1 : N x ≤ max (N y) (N (x - y)) := by
    have := hN y (x - y); rwa [add_sub_cancel] at this
  have h2 : N y ≤ max (N x) (N (x - y)) := by
    have := hN x (-(x - y)); rwa [neg_sub, add_sub_cancel, AbsoluteValue.map_sub] at this
  have shifted_commutator_sandwich_eq_zero : ω * N x ≤ max (ω * N y) M :=
    (mul_le_mul_of_nonneg_left h1 hω).trans (by
      rw [mul_max_of_nonneg _ _ hω]; exact max_le_max le_rfl h)
  have mul_106 : ω * N y ≤ max (ω * N x) M :=
    (mul_le_mul_of_nonneg_left h2 hω).trans (by
      rw [mul_max_of_nonneg _ _ hω]; exact max_le_max le_rfl h)
  apply le_antisymm
  · exact max_le shifted_commutator_sandwich_eq_zero (le_max_right _ _)
  · exact max_le mul_106 (le_max_right _ _)

theorem weighted_norm_add_le_2 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (a b : F) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a + b) ≤ M :=
  (mul_le_mul_of_nonneg_left (hN a b) hω).trans (by
    rw [mul_max_of_nonneg _ _ hω]; exact max_le ha hb)

theorem weighted_sub_bound {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (a b : F) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a - b) ≤ M := by
  rw [sub_eq_add_neg]
  exact weighted_norm_add_le_2 N hN ω M a (-b) hω ha (by rwa [AbsoluteValue.map_neg])

theorem abs_one_add_sub_eq_one {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (s : F) (hs : N s < 1) : N (1 - s) = 1 ∧ N (1 + s) = 1 := by
  have key : ∀ r : F, N r < 1 → N (1 + r) = 1 := by
    intro r hr
    have a1 : N (1 + r) ≤ 1 := (hN 1 r).trans (by rw [map_one]; exact max_le le_rfl hr.le)
    have a2 : (1 : ℝ) ≤ max (N (1 + r)) (N r) := by
      have := hN (1 + r) (-r)
      rwa [add_neg_cancel_right, map_one, AbsoluteValue.map_neg] at this
    rcases le_max_iff.mp a2 with h | h
    · exact le_antisymm a1 h
    · exact absurd h (not_le.mpr hr)
  refine ⟨?_, key s hs⟩
  rw [sub_eq_add_neg]; exact key (-s) (by rwa [AbsoluteValue.map_neg])

theorem abs_one_div_seven {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (h2 : N 2 < 1) : N (1 / 7) = 1 := by
  have h_loc_9582 : N (2 * 2 * 2) < 1 := by
    rw [map_mul, map_mul]
    have := N.nonneg 2
    nlinarith [mul_le_mul_of_nonneg_left h2.le this]
  have h7 : N 7 = 1 := by
    have e : (7 : F) = -(1 - 2 * 2 * 2) := by norm_num
    rw [e, AbsoluteValue.map_neg]; exact (abs_one_add_sub_eq_one N hN _ h_loc_9582).1
  rw [map_div₀, map_one, h7, div_one]

theorem logarithmic_derivative_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  have h : D x = x / y * D y + y * D (x / y) := by
    have := D.leibniz (x / y) y
    rwa [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at this
  unfold exists_integral_adjoint_separator
  rw [h]
  field_simp
  ring

theorem weighted_norm_mul_le_2 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (ω κ θ t M : ℝ) (e f : F)
    (hω : 0 ≤ ω) (h_loc_8506 : 0 ≤ κ) (hθ : 0 < θ) (he : ω * N e ≤ κ * θ) (hf : N f ≤ t)
    (hM : t * θ ≤ M) : ω * N (e * f) ≤ κ * M := by
  rw [map_mul, ← mul_assoc]
  have h0 : 0 ≤ ω * N e := mul_nonneg hω (N.nonneg _)
  calc ω * N e * N f ≤ κ * θ * t := mul_le_mul he hf (N.nonneg _) (by positivity)
    _ = κ * (t * θ) := by ring
    _ ≤ κ * M := mul_le_mul_of_nonneg_left hM h_loc_8506

theorem weighted_mul_le {F : Type} [Field F] (N : AbsoluteValue F ℝ) (ω M : ℝ) (e f : F)
    (hω : 0 ≤ ω) (he : ω * N e ≤ M) (hf : N f ≤ 1) : ω * N (e * f) ≤ M := by
  rw [map_mul, ← mul_assoc]
  calc ω * N e * N f ≤ ω * N e * 1 :=
        mul_le_mul_of_nonneg_left hf (mul_nonneg hω (N.nonneg _))
    _ = ω * N e := mul_one _
    _ ≤ M := he

theorem swap_last_pair_apply {F : Type} (b : Fin 4 → F) :
    (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 ∧ (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 ∧
    (b ∘ Equiv.swap (2 : Fin 4) 3) 2 = b 3 ∧ (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by
  simp [Equiv.swap_apply_def]

theorem pair_swap_apply_1 {F : Type} (b : Fin 4 → F) :
    exi_116 b 0 = b 2 ∧ exi_116 b 1 = b 3 ∧ exi_116 b 2 = b 0 ∧ exi_116 b 3 = b 1 := by
  simp [exi_116]

theorem twice_evaluation_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hl : lam D u ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * eval_to_adjoin D δ u = δ (u 0 / u 1) / (u 0 / u 1) - δ (u 1 / u 3) / (u 1 / u 3) * is_term_binary_apply D u := by
  have hl' := hl
  unfold lam exists_integral_adjoint_separator at hl'
  unfold eval_to_adjoin sec_103 symbol is_term_binary_apply lam exists_integral_adjoint_separator
  have h0 := hu 0; have h1 := hu 1; have h3 := hu 3
  have hD : D (u 1 / u 3) ≠ 0 := by
    intro h; apply hl'; rw [h, zero_div]
  field_simp

theorem ordered_pair_absolute_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : absolute_value_operator_condition N δ)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (hei_103 : N (b 0) ≤ N (b 1)) (t θ κ ω ω' : ℝ)
    (ht : N 2 = t) (mem_base_of_mem_dvr_localizations : t < 1) (hθ : 0 < θ) (h_loc_8506 : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω)
    (h_loc_10146 : 0 ≤ ω') (hS : CommonModulusApproximation_1 N D δ b ω ω' t θ κ) (hS' : CommonModulusApproximation_1 N D δ (exi_116 b) ω' ω t θ κ)
    (h23 : N (b 2) = N (b 3)) (c : F) (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1)))
    (h2 : (2 : F) ≠ 0) :
    lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = lam D b * (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) ∧
    N (exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) < 1 ∧
    is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3) = is_term_binary_apply D b / (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) ∧
    (∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) →
      ω * N (local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) x) ≤ κ * θ) ∧
    ω * N (derivation_expansion_with_integral_remainder D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
      derivation_expansion_with_integral_remainder D δ b (select_by_norm N b) / (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b)) ≤ κ * orbit_approximation N D δ b ω ω' t θ := by
  obtain ⟨hl, hSt, h_loc_18029, h_le_3001, h_loc_1171⟩ := hS
  obtain ⟨-, h_loc_15263, h_loc_3008, h_arg_2519, -⟩ := hS'
  obtain ⟨h_arg_145, h_arg_964⟩ := h_loc_1171 h23
  have ac := pair_swap_apply_1 b
  have ope_100 := swap_last_pair_apply b
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  have h_loc_12474 : N (exi_116 b 0) = N (exi_116 b 1) := by rw [ac.1, ac.2.1, h23]
  have h_loc_589 := (h_arg_2519 h_loc_12474).1
  have hL' : lam D (exi_116 b) = -lam D b := by
    unfold lam
    rw [ac.2.1, ac.2.2.2, logarithmic_derivative_div D _ _ (hb 3) (hb 1), logarithmic_derivative_div D _ _ (hb 1) (hb 3)]
    ring
  have h_mem_922 : is_term_binary_apply D (exi_116 b) = -(exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) := by
    unfold is_term_binary_apply; rw [hL', ac.1, ac.2.1, div_neg]
  have h_mem_149 : D (exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) / lam D b =
      local_parameter D (exi_116 b) 1 + exists_integral_adjoint_separator D (b 2 / b 3) / lam D b - (exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) ^ 2 := by
    unfold local_parameter; rw [h_mem_922, hL', map_neg, neg_div_neg_eq]; ring
  have h_loc_8676 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
      lam D b * (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) := by
    have e : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = exists_integral_adjoint_separator D (b 1 / b 2) := by
      unfold lam; rw [ope_100.2.1, ope_100.2.2.2]
    rw [e, mul_sub, mul_one, mul_div_cancel₀ _ hl, logarithmic_derivative_div D _ _ (hb 1) (hb 2)]
    unfold lam
    rw [logarithmic_derivative_div D _ _ (hb 1) (hb 3), logarithmic_derivative_div D _ _ (hb 2) (hb 3)]
    ring
  have h_loc_24619 : t * θ ≤ orbit_approximation N D δ b ω ω' t θ := le_max_left _ _
  have h_loc_15322 : select_by_norm N (exi_116 b) = 0 := by
    unfold select_by_norm; simp only [h_loc_12474, lt_self_iff_false, ↓reduceIte]
  have h_loc_5836 : ω' * N (derivation_expansion_with_integral_remainder D δ (exi_116 b) 0) ≤ orbit_approximation N D δ b ω ω' t θ := by
    unfold orbit_approximation; rw [h_loc_15322]; exact (le_max_right _ _).trans (le_max_right _ _)
  generalize hL : lam D b = L at *
  generalize h_loc_9423 : exists_integral_adjoint_separator D (b 2 / b 3) / L = span_pow_le_derivation_filtration at *
  generalize hT : is_term_binary_apply D b = T at *
  have h_lt_1026 : N span_pow_le_derivation_filtration < 1 := by rw [h_mem_922, AbsoluteValue.map_neg] at h_loc_589; exact h_loc_589
  obtain ⟨hu1, -⟩ := abs_one_add_sub_eq_one N hN span_pow_le_derivation_filtration h_lt_1026
  have eva_108 : 1 - span_pow_le_derivation_filtration ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  have hu2 : N ((1 - span_pow_le_derivation_filtration) ^ 2) = 1 := by rw [map_pow, hu1, one_pow]
  have h7 := abs_one_div_seven N hN (ht ▸ mem_base_of_mem_dvr_localizations)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · exact h7.le
    · simp
  have h_loc_12836 : ω' * N span_pow_le_derivation_filtration ≤ κ * θ := by
    have := h_loc_15263; rwa [h_mem_922, AbsoluteValue.map_neg] at this
  have h_le_2223 : ω' * N (span_pow_le_derivation_filtration ^ 2) ≤ κ * θ := by
    rw [pow_two]; exact weighted_mul_le N _ _ _ _ h_loc_10146 h_loc_12836 h_lt_1026.le
  have hz' : ω' * N (local_parameter D (exi_116 b) 1) ≤ κ * θ := by
    have := h_loc_3008; simp only [h_loc_12474, lt_self_iff_false, ↓reduceIte] at this; exact this
  have h_mem_1693 : ω' * N (D span_pow_le_derivation_filtration / L) ≤ κ * θ := by
    rw [h_mem_149]
    exact weighted_sub_bound N hN _ _ _ _ h_loc_10146 (weighted_norm_add_le_2 N hN _ _ _ _ h_loc_10146 hz' h_loc_12836) h_le_2223
  have matrix_geometry_identity : ∀ x, is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3) = T / (1 - span_pow_le_derivation_filtration) ∧
      local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) x =
        (local_parameter D b x - T * span_pow_le_derivation_filtration + T * (D span_pow_le_derivation_filtration / L) / (1 - span_pow_le_derivation_filtration)) / (1 - span_pow_le_derivation_filtration) ^ 2 := by
    intro x
    have := (swapped_binary_expression D δ b x hb (by rw [hL]; exact hl)).2.2.1
    rw [hL, h_loc_9423, hT] at this
    exact this eva_108
  have h_loc_4581 : ω * N (is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by
    rw [(matrix_geometry_identity 0).1, map_div₀, hu1, div_one]; exact hSt
  have hzb : ∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) → ω * N (local_parameter D b x) ≤ κ * θ := by
    intro x hx
    by_cases he : N (b 0) = N (b 1)
    · have hx1 : N x ≤ 1 := by
        rcases hx with rfl | ⟨-, h⟩
        · exact hc1
        · exact h
      have coordinate_height_bound_one := h_loc_18029
      simp only [he, lt_self_iff_false, ↓reduceIte] at coordinate_height_bound_one
      have pol_110 := (h_le_3001 he).1
      have e : local_parameter D b x = local_parameter D b 1 + T * ((x - 1) * T) := by unfold local_parameter; rw [hT]; ring
      rw [e]
      refine weighted_norm_add_le_2 N hN _ _ _ _ hω coordinate_height_bound_one (weighted_mul_le N _ _ _ _ hω hSt ?_)
      rw [map_mul]
      have : N (x - 1) ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (hN _ _).trans (by rw [AbsoluteValue.map_neg, map_one]; exact max_le hx1 le_rfl)
      nlinarith [N.nonneg (x - 1), N.nonneg T]
    · have hx' : x = c := hx.resolve_right (fun h => he h.1)
      have hc' : c = 1 / 7 := hc.resolve_right (fun h => he h.2)
      have hlt : N (b 0) < N (b 1) := lt_of_le_of_ne hei_103 he
      have coordinate_height_bound_one := h_loc_18029
      simp only [hlt, ↓reduceIte] at coordinate_height_bound_one
      rw [hx', hc']; exact coordinate_height_bound_one
  have h_loc_20426 : ∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) →
      ω * N (local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) x) ≤ κ * θ := by
    intro x hx
    rw [(matrix_geometry_identity x).2, map_div₀, hu2, div_one]
    refine weighted_norm_add_le_2 N hN _ _ _ _ hω (weighted_sub_bound N hN _ _ _ _ hω (hzb x hx)
      (weighted_mul_le N _ _ _ _ hω hSt h_lt_1026.le)) ?_
    rw [mul_div_assoc, map_mul, map_div₀, hu1, div_one, ← mul_assoc]
    calc ω * N T * N (D span_pow_le_derivation_filtration / L) ≤ κ * ω' * N (D span_pow_le_derivation_filtration / L) :=
          mul_le_mul_of_nonneg_right h_arg_964 (N.nonneg _)
      _ = κ * (ω' * N (D span_pow_le_derivation_filtration / L)) := by ring
      _ ≤ κ * (κ * θ) := mul_le_mul_of_nonneg_left h_mem_1693 h_loc_8506
      _ ≤ 1 * (κ * θ) := mul_le_mul_of_nonneg_right hκ.le (mul_nonneg h_loc_8506 hθ.le)
      _ = κ * θ := one_mul _
  have hF := absolute_bound_of_lambda_ne D N hN δ hδ b c hb (by rw [hL]; exact hl) (by rw [hL, h_loc_9423]; exact h_lt_1026)
    hc1 h2
  rw [hL, h_loc_9423, hT] at hF
  have h_le_1064 := (weighted_derivative_estimates D N hN δ hδ).2.2.2.2.2.2 b hb (by rw [hL]; exact hl)
  rw [hL, h_loc_9423] at h_le_1064
  have h_loc_6512 : ω' * N (exists_iterate_close_to_constant D δ (b 1 / b 3) span_pow_le_derivation_filtration) ≤ orbit_approximation N D δ b ω ω' t θ := by
    have e : exists_iterate_close_to_constant D δ (b 1 / b 3) span_pow_le_derivation_filtration =
        (exists_iterate_close_to_constant D δ (b 1 / b 3) span_pow_le_derivation_filtration + derivation_expansion_with_integral_remainder D δ (exi_116 b) 0) - derivation_expansion_with_integral_remainder D δ (exi_116 b) 0 := by ring
    rw [e]
    refine weighted_sub_bound N hN _ _ _ _ h_loc_10146 ?_ h_loc_5836
    calc ω' * N (exists_iterate_close_to_constant D δ (b 1 / b 3) span_pow_le_derivation_filtration + derivation_expansion_with_integral_remainder D δ (exi_116 b) 0)
        ≤ ω' * (t * max (N span_pow_le_derivation_filtration) (N (D span_pow_le_derivation_filtration / L))) := by
          rw [← ht]; exact mul_le_mul_of_nonneg_left h_le_1064 h_loc_10146
      _ = t * max (ω' * N span_pow_le_derivation_filtration) (ω' * N (D span_pow_le_derivation_filtration / L)) := by
          rw [← mul_max_of_nonneg _ _ h_loc_10146]; ring
      _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le h_loc_12836 h_mem_1693) t0
      _ ≤ t * θ := mul_le_mul_of_nonneg_left (by nlinarith) t0
      _ ≤ _ := h_loc_24619
  have h_loc_4251 : ω * N (T * exists_iterate_close_to_constant D δ (b 1 / b 3) span_pow_le_derivation_filtration / (1 - span_pow_le_derivation_filtration) ^ 2) ≤
      κ * orbit_approximation N D δ b ω ω' t θ := by
    rw [map_div₀, hu2, div_one, map_mul, ← mul_assoc]
    calc ω * N T * N (exists_iterate_close_to_constant D δ (b 1 / b 3) span_pow_le_derivation_filtration) ≤ κ * ω' * N (exists_iterate_close_to_constant D δ (b 1 / b 3) span_pow_le_derivation_filtration) :=
          mul_le_mul_of_nonneg_right h_arg_964 (N.nonneg _)
      _ = κ * (ω' * N (exists_iterate_close_to_constant D δ (b 1 / b 3) span_pow_le_derivation_filtration)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_loc_6512 h_loc_8506
  have h_monic_44 : ω * N (derivation_expansion_with_integral_remainder D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - derivation_expansion_with_integral_remainder D δ b c / (1 - span_pow_le_derivation_filtration) -
        T * exists_iterate_close_to_constant D δ (b 1 / b 3) span_pow_le_derivation_filtration / (1 - span_pow_le_derivation_filtration) ^ 2 -
        exists_iterate_close_to_constant D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) c - is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      κ * orbit_approximation N D δ b ω ω' t θ := by
    calc _ ≤ ω * (t * max (N T) (N (local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) c))) := by
          rw [← ht]; exact mul_le_mul_of_nonneg_left hF hω
      _ = t * max (ω * N T) (ω * N (local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) c)) := by
          rw [← mul_max_of_nonneg _ _ hω]; ring
      _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le hSt (h_loc_20426 c (Or.inl rfl))) t0
      _ = κ * (t * θ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_loc_24619 h_loc_8506
  have hlast : ω * N (exists_iterate_close_to_constant D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
      (local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) c - is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      κ * orbit_approximation N D δ b ω ω' t θ := by
    rw [mul_comm (exists_iterate_close_to_constant D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3))]
    exact weighted_norm_mul_le_2 N ω κ θ t _ _ _ hω h_loc_8506 hθ
      (weighted_sub_bound N hN _ _ _ _ hω (h_loc_20426 c (Or.inl rfl)) h_loc_4581) h_arg_145 h_loc_24619
  have hcc : ω * N ((derivation_expansion_with_integral_remainder D δ b c - derivation_expansion_with_integral_remainder D δ b (select_by_norm N b)) / (1 - span_pow_le_derivation_filtration)) ≤
      κ * orbit_approximation N D δ b ω ω' t θ := by
    rw [map_div₀, hu1, div_one]
    unfold select_by_norm
    by_cases hlt : N (b 0) < N (b 1)
    · have hc' : c = 1 / 7 := hc.resolve_right (fun h => (ne_of_lt hlt) h.2)
      simp only [hlt, ↓reduceIte, hc', sub_self, map_zero, mul_zero]
      exact mul_nonneg h_loc_8506 (le_trans (mul_nonneg t0 hθ.le) h_loc_24619)
    · have he : N (b 0) = N (b 1) := le_antisymm hei_103 (not_lt.mp hlt)
      simp only [hlt, ↓reduceIte]
      have e : derivation_expansion_with_integral_remainder D δ b c - derivation_expansion_with_integral_remainder D δ b 0 = T * (c * (2 * eval_to_adjoin D δ b)) := by
        unfold derivation_expansion_with_integral_remainder; rw [hT]; ring
      rw [e]
      refine weighted_norm_mul_le_2 N ω κ θ t _ _ _ hω h_loc_8506 hθ hSt ?_ h_loc_24619
      rw [map_mul]
      calc N c * N (2 * eval_to_adjoin D δ b) ≤ 1 * t := mul_le_mul hc1 (h_le_3001 he).2 (N.nonneg _) zero_le_one
        _ = t := one_mul t
  refine ⟨h_loc_8676, h_lt_1026, (matrix_geometry_identity 0).1, h_loc_20426, ?_⟩
  have e : derivation_expansion_with_integral_remainder D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - derivation_expansion_with_integral_remainder D δ b (select_by_norm N b) / (1 - span_pow_le_derivation_filtration) =
      (derivation_expansion_with_integral_remainder D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - derivation_expansion_with_integral_remainder D δ b c / (1 - span_pow_le_derivation_filtration) -
        T * exists_iterate_close_to_constant D δ (b 1 / b 3) span_pow_le_derivation_filtration / (1 - span_pow_le_derivation_filtration) ^ 2 -
        exists_iterate_close_to_constant D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) c - is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
      (derivation_expansion_with_integral_remainder D δ b c - derivation_expansion_with_integral_remainder D δ b (select_by_norm N b)) / (1 - span_pow_le_derivation_filtration) +
      T * exists_iterate_close_to_constant D δ (b 1 / b 3) span_pow_le_derivation_filtration / (1 - span_pow_le_derivation_filtration) ^ 2 +
      exists_iterate_close_to_constant D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
              (local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) c - is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) := by
    ring
  rw [e]
  exact weighted_norm_add_le_2 N hN _ _ _ _ hω (weighted_norm_add_le_2 N hN _ _ _ _ hω
    (weighted_norm_add_le_2 N hN _ _ _ _ hω h_monic_44 hcc) h_loc_4251) hlast

theorem double_swap_apply {F : Type} (b : Fin 4 → F) :
    ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 ∧
    ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 2 := by
  simp [Equiv.swap_apply_def]

theorem absolute_lambda_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : absolute_value_operator_condition N δ)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (t : ℝ) (ht : N 2 = t) (hl : lam D b ≠ 0)
    (exc_100 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0)
    (hT : is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) = is_term_binary_apply D b)
    (pol_110 : N (is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ 1) (hj : N (2 * eval_to_adjoin D δ b) ≤ t)
    (hm : N (exists_iterate_close_to_constant D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) ≤ t) :
    N (2 * eval_to_adjoin D δ (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ t := by
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  by_cases h2 : (2 : F) = 0
  · rw [h2, zero_mul, map_zero]; exact t0
  have ope_100 := swap_last_pair_apply b
  have hb2 : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have e1 := twice_evaluation_formula D δ b hb hl h2
  have e2 := twice_evaluation_formula D δ _ hb2 exc_100 h2
  rw [ope_100.1, ope_100.2.1, ope_100.2.2.2] at e2
  have h0 := hb 0; have h1 := hb 1; have h2' := hb 2; have h3 := hb 3
  have hl' := hl
  unfold lam exists_integral_adjoint_separator at hl'
  have hD : D (b 1 / b 3) ≠ 0 := fun h => hl' (by rw [h, zero_div])
  have h_loc_6512 : exists_iterate_close_to_constant D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) =
      δ (b 2 / b 3) / (b 2 / b 3) -
        δ (b 1 / b 3) / (b 1 / b 3) * (exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) := by
    unfold exists_iterate_close_to_constant lam exists_integral_adjoint_separator
    field_simp
    try ring
  have hE : δ (b 1 / b 3) / (b 1 / b 3) - δ (b 1 / b 2) / (b 1 / b 2) -
      δ (b 2 / b 3) / (b 2 / b 3) =
      (δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
        (b 1 / b 2 * (b 2 / b 3)) := by
    field_simp
    try ring
  have key : 2 * eval_to_adjoin D δ (b ∘ Equiv.swap (2 : Fin 4) 3) = 2 * eval_to_adjoin D δ b +
      is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3) * (exists_iterate_close_to_constant D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) +
      is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3) *
        ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
          (b 1 / b 2 * (b 2 / b 3))) := by
    rw [e1, e2, h_loc_6512, ← hT]
    linear_combination is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3) * hE
  have hd := hδ.2.1 (b 1 / b 2) (b 2 / b 3)
  rw [show b 1 / b 2 * (b 2 / b 3) = b 1 / b 3 by field_simp, ht] at hd
  have h_loc_3752 : N ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
      (b 1 / b 2 * (b 2 / b 3))) ≤ t := by
    rw [map_div₀, div_le_iff₀ (N.pos (mul_ne_zero (div_ne_zero h1 h2') (div_ne_zero h2' h3))),
      map_mul]
    exact hd
  rw [key]
  refine (hN _ _).trans (max_le ((hN _ _).trans (max_le hj ?_)) ?_)
  · rw [map_mul]
    nlinarith [N.nonneg (is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)),
      N.nonneg (exists_iterate_close_to_constant D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3))]
  · rw [map_mul]
    nlinarith [N.nonneg (is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)),
      N.nonneg ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
        (b 1 / b 2 * (b 2 / b 3)))]

theorem operator_shift_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ δ' : F → F) (hδ : absolute_value_operator_condition N δ)
    (prime_measure_eq_3 : absolute_value_operator_condition N δ') (hφ : ∃ φ : F, ∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g)
    (b : Fin 4 → F) (hs : ∑ i, b i = 0) (hb : ∀ i, b i ≠ 0) (hei_103 : N (b 0) ≤ N (b 1))
    (h23 : N (b 2) ≤ N (b 3)) (t θ κ ω ω' : ℝ) (ht : N 2 = t) (mem_base_of_mem_dvr_localizations : t < 1) (hθ : 0 < θ)
    (h_loc_9489 : θ < 1 ∧ 0 < t) (h_loc_8506 : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω) (h_loc_10146 : 0 ≤ ω')
    (hS : CommonModulusApproximation_1 N D δ b ω ω' t θ κ) (hS' : CommonModulusApproximation_1 N D δ (exi_116 b) ω' ω t θ κ)
    (π : Equiv.Perm (Fin 4))
    (hπ : (π = Equiv.swap 2 3 ∧ N (b 2) = N (b 3)) ∨
      (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ N (b 0) = N (b 1) ∧ N (b 2) = N (b 3))) (c : F)
    (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1))) (h2 : (2 : F) ≠ 0) :
    max (ω * N (derivation_expansion_with_integral_remainder D δ' (b ∘ π) c)) (κ * orbit_approximation N D δ b ω ω' t θ) =
      max (ω * N (derivation_expansion_with_integral_remainder D δ b (select_by_norm N b))) (κ * orbit_approximation N D δ b ω ω' t θ) := by
  obtain ⟨φ, hφ⟩ := hφ
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  have h7 := abs_one_div_seven N hN (ht ▸ mem_base_of_mem_dvr_localizations)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · exact h7.le
    · simp
  have h_loc_24619 : t * θ ≤ orbit_approximation N D δ b ω ω' t θ := le_max_left _ _
  have h23 : N (b 2) = N (b 3) := by rcases hπ with ⟨-, h⟩ | ⟨-, -, h⟩ <;> exact h
  obtain ⟨h_loc_8676, h_lt_1026, h_arg_7556, h_loc_20426, h_loc_9143⟩ :=
    ordered_pair_absolute_estimate D N hN δ hδ b hb hei_103 t θ κ ω ω' ht mem_base_of_mem_dvr_localizations hθ h_loc_8506 hκ hω h_loc_10146 hS hS' h23 c hc h2
  have hl := hS.1
  obtain ⟨hu1, -⟩ := abs_one_add_sub_eq_one N hN _ h_lt_1026
  have eva_108 : 1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b ≠ 0 := fun h => by
    rw [h, map_zero] at hu1; exact zero_ne_one hu1
  have exc_100 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := by rw [h_loc_8676]; exact mul_ne_zero hl eva_108
  have hb2 : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have h_loc_17737 : N (is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) = N (is_term_binary_apply D b) := by
    rw [h_arg_7556, map_div₀, hu1, div_one]
  have h_loc_23694 : ω * N (is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by rw [h_loc_17737]; exact hS.2.1
  have h_loc_13110 := (weighted_derivative_estimates D N hN δ hδ).2.2.2.2.2.1 δ' φ
  rcases hπ with ⟨rfl, -⟩ | ⟨rfl, h_arg_571, -⟩
  · have hlo_101 : ω * N (derivation_expansion_with_integral_remainder D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c -
        derivation_expansion_with_integral_remainder D δ b (select_by_norm N b) / (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b)) ≤ κ * orbit_approximation N D δ b ω ω' t θ := by
      have e : derivation_expansion_with_integral_remainder D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c -
          derivation_expansion_with_integral_remainder D δ b (select_by_norm N b) / (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b) =
          (derivation_expansion_with_integral_remainder D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c - derivation_expansion_with_integral_remainder D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c) +
          (derivation_expansion_with_integral_remainder D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
            derivation_expansion_with_integral_remainder D δ b (select_by_norm N b) / (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b)) := by ring
      rw [e]
      refine weighted_norm_add_le_2 N hN _ _ _ _ hω ?_ h_loc_9143
      calc _ ≤ ω * (t * max (N (is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)))
              (N (local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) c))) := by
            rw [← ht]; exact mul_le_mul_of_nonneg_left (h_loc_13110 _ c hφ hb2 exc_100 hc1) hω
        _ = t * max (ω * N (is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)))
              (ω * N (local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) c)) := by
            rw [← mul_max_of_nonneg _ _ hω]; ring
        _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le h_loc_23694 (h_loc_20426 c (Or.inl rfl))) t0
        _ = κ * (t * θ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h_loc_24619 h_loc_8506
    rw [max_weighted_abs_eq_of_sub_le N hN ω _ _ _ hω hlo_101, map_div₀, hu1, div_one]
  · have hcomp : b ∘ ⇑(Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) =
        (b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1 := by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    rw [hcomp]
    have ope_100 := swap_last_pair_apply b
    have h_loc_6241 := double_swap_apply b
    have polynomial_relation_iff : N (is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) < 1 := h_loc_17737 ▸ (hS.2.2.2.1 h_arg_571).1
    obtain ⟨-, hv1⟩ := abs_one_add_sub_eq_one N hN _ polynomial_relation_iff
    have hne1 : 1 + is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := fun h => by
      rw [h, map_zero] at hv1; exact zero_ne_one hv1
    have polynomial_span_condition_holds : N ((1 + is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) = 1 := by
      rw [map_pow, hv1, one_pow]
    have finite_group_eq := (swapped_binary_expression D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c hb2 exc_100).2.1 hne1
    have h_loc_15651 : ω * N (local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) 1) ≤ κ * θ :=
      h_loc_20426 1 (Or.inr ⟨h_arg_571, by simp⟩)
    have hq : ω * N (is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3) /
        (1 + is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤ κ * θ := by
      rw [map_div₀, hv1, div_one]; exact h_loc_23694
    have module_condition_of_extension : N (is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3) /
        (1 + is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤ 1 := by
      rw [map_div₀, hv1, div_one]; exact polynomial_relation_iff.le
    have commute_adjoin_of_commute_pow : N (c - 1) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (hN _ _).trans (by rw [AbsoluteValue.map_neg, map_one]; exact max_le hc1 le_rfl)
    have h_loc_21027 : ω * N (local_parameter D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c) ≤
        κ * θ := by
      rw [finite_group_eq.2]
      refine weighted_norm_add_le_2 N hN _ _ _ _ hω ?_ ?_
      · rw [AbsoluteValue.map_neg, map_div₀, map_pow, hv1, one_pow, div_one]; exact h_loc_15651
      · rw [show (c - 1) * (is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3) /
            (1 + is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3))) ^ 2 =
            is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3) / (1 + is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) *
            ((c - 1) * (is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3) /
              (1 + is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)))) by ring]
        refine weighted_mul_le N _ _ _ _ hω hq ?_
        rw [map_mul]; nlinarith [N.nonneg (c - 1), N.nonneg (is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3) /
              (1 + is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)))]
    have h_loc_3112 : ω * N (is_term_binary_apply D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1)) ≤
        κ * θ := by
      rw [finite_group_eq.1, AbsoluteValue.map_neg]; exact hq
    have h_loc_12444 : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) =
        lam D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 + is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) := by
      have e1 : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) =
          exists_integral_adjoint_separator D (b 0 / b 2) := by unfold lam; rw [h_loc_6241.1, h_loc_6241.2]
      have e2 : is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3) =
          exists_integral_adjoint_separator D (b 0 / b 1) / lam D (b ∘ Equiv.swap (2 : Fin 4) 3) := by
        unfold is_term_binary_apply; rw [ope_100.1, ope_100.2.1]
      have spe_100 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = exists_integral_adjoint_separator D (b 1 / b 2) := by
        unfold lam; rw [ope_100.2.1, ope_100.2.2.2]
      rw [e1, e2, mul_add, mul_one, mul_div_cancel₀ _ exc_100, spe_100, logarithmic_derivative_div D _ _ (hb 0) (hb 2),
        logarithmic_derivative_div D _ _ (hb 1) (hb 2), logarithmic_derivative_div D _ _ (hb 0) (hb 1)]
      ring
    have h_le_1906 : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) ≠ 0 := by
      rw [h_loc_12444]; exact mul_ne_zero exc_100 hne1
    have h_mem_2364 : ∀ i, ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) i ≠ 0 :=
      fun i => hb _
    have hj2 : N (2 * eval_to_adjoin D δ (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ t :=
      absolute_lambda_estimate D N hN δ hδ b hb t ht hl exc_100 (by rw [h_arg_7556, div_mul_cancel₀ _ eva_108])
        polynomial_relation_iff.le (hS.2.2.2.1 h_arg_571).2 (hS.2.2.2.2 h23).1
    have hE := nonarchimedean_tuple_estimate D N hN δ hδ (b ∘ Equiv.swap (2 : Fin 4) 3) c c hb2 exc_100 polynomial_relation_iff hc1
      (N.pos h2)
    have h_loc_19016 : ω * N (D (is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
        (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 + is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
        (c + c) * is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by
      refine weighted_norm_add_le_2 N hN _ _ _ _ hω ?_ ?_
      · rw [← div_div, map_div₀, hv1, div_one]
        have e : D (is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) / lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
            local_parameter D (b ∘ Equiv.swap (2 : Fin 4) 3) 1 - is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3) -
              is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3) * is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3) := by
          unfold local_parameter; ring
        rw [e]
        exact weighted_sub_bound N hN _ _ _ _ hω (weighted_sub_bound N hN _ _ _ _ hω h_loc_15651 h_loc_23694)
          (weighted_mul_le N _ _ _ _ hω h_loc_23694 polynomial_relation_iff.le)
      · rw [mul_comm (c + c)]
        refine weighted_mul_le N _ _ _ _ hω h_loc_23694 ((hN _ _).trans (max_le hc1 hc1))
    have hlo_101 : ω * N (derivation_expansion_with_integral_remainder D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
        -(derivation_expansion_with_integral_remainder D δ b (select_by_norm N b) / (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b)) /
          (1 + is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) ≤ κ * orbit_approximation N D δ b ω ω' t θ := by
      have e : derivation_expansion_with_integral_remainder D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
          -(derivation_expansion_with_integral_remainder D δ b (select_by_norm N b) / (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b)) /
            (1 + is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 =
          (derivation_expansion_with_integral_remainder D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
            derivation_expansion_with_integral_remainder D δ ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c) +
          (derivation_expansion_with_integral_remainder D δ ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c +
            (derivation_expansion_with_integral_remainder D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - 2 * eval_to_adjoin D δ (b ∘ Equiv.swap (2 : Fin 4) 3) *
              (D (is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
                (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) *
                  (1 + is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
                (c + c) * is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3))) /
              (1 + is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) +
          2 * eval_to_adjoin D δ (b ∘ Equiv.swap (2 : Fin 4) 3) *
              (D (is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
                (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) *
                  (1 + is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
                (c + c) * is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
              (1 + is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 -
          (derivation_expansion_with_integral_remainder D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
            derivation_expansion_with_integral_remainder D δ b (select_by_norm N b) / (1 - exists_integral_adjoint_separator D (b 2 / b 3) / lam D b)) /
              (1 + is_term_binary_apply D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 := by ring
      rw [e]
      have eval2_smul_of_is_homogeneous : ∀ z a a' : F, N z ≤ N 2 * max (N a) (N a') →
          ω * N a ≤ κ * θ → ω * N a' ≤ κ * θ → ω * N z ≤ κ * orbit_approximation N D δ b ω ω' t θ := by
        intro z a a' h ha ha'
        calc ω * N z ≤ ω * (t * max (N a) (N a')) := by
              rw [← ht]; exact mul_le_mul_of_nonneg_left h hω
          _ = t * max (ω * N a) (ω * N a') := by rw [← mul_max_of_nonneg _ _ hω]; ring
          _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le ha ha') t0
          _ = κ * (t * θ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h_loc_24619 h_loc_8506
      refine weighted_sub_bound N hN _ _ _ _ hω (weighted_norm_add_le_2 N hN _ _ _ _ hω
        (weighted_norm_add_le_2 N hN _ _ _ _ hω ?_ ?_) ?_) ?_
      · exact eval2_smul_of_is_homogeneous _ _ _ (h_loc_13110 _ c hφ h_mem_2364 h_le_1906 hc1) h_loc_3112 h_loc_21027
      · exact eval2_smul_of_is_homogeneous _ _ _ hE h_loc_23694 h_loc_21027
      · rw [map_div₀, polynomial_span_condition_holds, div_one, mul_comm (2 * eval_to_adjoin D δ (b ∘ Equiv.swap (2 : Fin 4) 3))]
        exact weighted_norm_mul_le_2 N ω κ θ t _ _ _ hω h_loc_8506 hθ h_loc_19016 hj2 h_loc_24619
      · rw [map_div₀, polynomial_span_condition_holds, div_one]; exact h_loc_9143
    rw [max_weighted_abs_eq_of_sub_le N hN ω _ _ _ hω hlo_101, map_div₀, polynomial_span_condition_holds, div_one, AbsoluteValue.map_neg,
      map_div₀, hu1, div_one]


theorem pair_swap_involutive {F : Type} (b : Fin 4 → F) : exi_116 (exi_116 b) = b := by
  funext i; fin_cases i <;> rfl

theorem order_tuple_swap_blocks {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w (exi_116 b) = exi_116 (ordered_tuple_of_valuation_lt w b) := by
  funext i
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    fin_cases i <;> simp [ordered_tuple_of_valuation_lt, exi_116, h1, h3, Equiv.swap_apply_def]

theorem pair_swap_ordered_eq_perm {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    (∃ σ : Perm (Fin 4), ordered_tuple_of_valuation_lt w v = v ∘ σ) ∧ ∃ σ : Perm (Fin 4), exi_116 (ordered_tuple_of_valuation_lt w v) = v ∘ σ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin 4), ordered_tuple_of_valuation_lt w v = v ∘ σ := ⟨_ * _, rfl⟩
  refine ⟨⟨σ, hσ⟩, σ * (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3), ?_⟩
  have e : exi_116 (ordered_tuple_of_valuation_lt w v) =
      ordered_tuple_of_valuation_lt w v ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4)) := by
    funext i; fin_cases i <;> simp [exi_116, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  rw [e, hσ]; rfl

theorem valuation_lt_iff_real_value_lt {F : Type} [Field F] (w : Valuation F Γ) (finite_criterion_of_specialization : ∀ g, sum_109 (w g) = 0)
    (a b : F) : w a < w b ↔ hom_100 (w a) < hom_100 (w b) := by
  obtain ⟨-, -, -, h0, hz, -, hlt, -, -, h_arg_6285, -⟩ := homogeneous_bound_properties
  refine ⟨fun hab => ?_, hlt _ _⟩
  by_contra hc
  push_neg at hc
  have hb : w b ≠ 0 := (lt_of_le_of_lt zero_le hab).ne'
  by_cases ha : w a = 0
  · rw [ha, (hz 0).mpr rfl] at hc
    exact hb ((hz _).mp (le_antisymm hc (h0 _)))
  · exact absurd (h_arg_6285 _ _ hb ha (by rw [finite_criterion_of_specialization, finite_criterion_of_specialization]) hc) (not_le.mpr hab)

theorem ordered_tuple_pair_bounds {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (ordered_tuple_of_valuation_lt w b 0) ≤ w (ordered_tuple_of_valuation_lt w b 1) ∧ w (ordered_tuple_of_valuation_lt w b 2) ≤ w (ordered_tuple_of_valuation_lt w b 3) := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    simp [ordered_tuple_of_valuation_lt, h1, h3, Equiv.swap_apply_def] <;>
    exact ⟨by first | exact h1.le | exact not_lt.mp h1, by first | exact h3.le | exact not_lt.mp h3⟩

theorem max_fourth_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max (a ^ 4) (b ^ 4) = max a b ^ 4 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha h 4)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb h 4)]

theorem wt_nonneg_1 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    0 ≤ wt w b := by
  obtain ⟨-, -, -, h0, -⟩ := homogeneous_bound_properties
  exact div_nonneg (Real.rpow_nonneg (mul_nonneg (h0 _) (h0 _)) _) (Real.rpow_nonneg (h0 _) _)

theorem real_distinguished_value {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) :
    hom_100 (distinguished_value_2 D w δ v) =
      (wt w v * hom_100 (w (derivation_expansion_with_integral_remainder D δ v (if w (v 0) < w (v 1) then 1 / 7 else 0)))) ^ 4 := by
  obtain ⟨hmul, height_ratio_le, ten_101, h0, -⟩ := homogeneous_bound_properties
  have hx := mul_nonneg (h0 (w (v 0))) (h0 (w (v 1)))
  have hy := h0 (n746359 w v)
  have e1 : ((hom_100 (w (v 0)) * hom_100 (w (v 1))) ^ (1 / 4 : ℝ)) ^ 4 = hom_100 (w (v 0)) * hom_100 (w (v 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have e2 : (hom_100 (n746359 w v) ^ (1 / 2 : ℝ)) ^ 4 = hom_100 (n746359 w v) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  unfold distinguished_value_2 wt
  rw [height_ratio_le, map_mul, map_mul, map_pow, hmul, hmul, ten_101, ten_101, mul_pow, div_pow, e1, e2]
  ring

theorem ordered_tuple_change_perm {F : Type} [Field F] (w w' : Valuation F Γ)
    (log_height_le_of_size_bound : ∀ g, hom_100 (w' g) = hom_100 (w g)) (finite_criterion_of_specialization : ∀ g, sum_109 (w g) = 0) (b : Fin 4 → F) :
    ∃ π : Perm (Fin 4), ordered_tuple_of_valuation_lt w' b = ordered_tuple_of_valuation_lt w b ∘ π ∧
      ((π = 1 ∨ (π = Equiv.swap 0 1 ∧ hom_100 (w (ordered_tuple_of_valuation_lt w b 0)) = hom_100 (w (ordered_tuple_of_valuation_lt w b 1)))) ∨
       ((π = Equiv.swap 2 3 ∧ hom_100 (w (ordered_tuple_of_valuation_lt w b 2)) = hom_100 (w (ordered_tuple_of_valuation_lt w b 3))) ∨
        (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ hom_100 (w (ordered_tuple_of_valuation_lt w b 0)) = hom_100 (w (ordered_tuple_of_valuation_lt w b 1)) ∧
          hom_100 (w (ordered_tuple_of_valuation_lt w b 2)) = hom_100 (w (ordered_tuple_of_valuation_lt w b 3))))) := by
  obtain ⟨-, -, -, -, -, hmono, hlt, -⟩ := homogeneous_bound_properties
  have hA : ∀ i j, w (b i) < w (b j) → w' (b i) < w' (b j) := fun i j h =>
    hlt _ _ (by rw [log_height_le_of_size_bound, log_height_le_of_size_bound]; exact (valuation_lt_iff_real_value_lt w finite_criterion_of_specialization _ _).mp h)
  have hB : ∀ i j, w' (b i) < w' (b j) → ¬ w (b i) < w (b j) →
      hom_100 (w (b i)) = hom_100 (w (b j)) := fun i j h h' => by
    have e1 := hmono _ _ h.le
    rw [log_height_le_of_size_bound, log_height_le_of_size_bound] at e1
    exact le_antisymm e1 (hmono _ _ (not_lt.mp h'))
  by_cases h1 : w (b 1) < w (b 0)
  · have h_loc_21736 := hA _ _ h1
    by_cases h3 : w (b 3) < w (b 2)
    · have h_loc_24669 := hA _ _ h3
      exact ⟨1, by funext i; fin_cases i <;> simp [ordered_tuple_of_valuation_lt, h1, h_loc_21736, h3, h_loc_24669], Or.inl (Or.inl rfl)⟩
    · by_cases h_loc_24669 : w' (b 3) < w' (b 2)
      · have e := hB _ _ h_loc_24669 h3
        exact ⟨Equiv.swap 2 3, by
          funext i; fin_cases i <;> simp [ordered_tuple_of_valuation_lt, h1, h_loc_21736, h3, h_loc_24669, Equiv.swap_apply_def],
          Or.inr (Or.inl ⟨rfl, by simp [ordered_tuple_of_valuation_lt, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
      · exact ⟨1, by funext i; fin_cases i <;> simp [ordered_tuple_of_valuation_lt, h1, h_loc_21736, h3, h_loc_24669], Or.inl (Or.inl rfl)⟩
  · by_cases h_loc_21736 : w' (b 1) < w' (b 0)
    · have e1 := hB _ _ h_loc_21736 h1
      by_cases h3 : w (b 3) < w (b 2)
      · have h_loc_24669 := hA _ _ h3
        exact ⟨Equiv.swap 0 1, by
          funext i; fin_cases i <;> simp [ordered_tuple_of_valuation_lt, h1, h_loc_21736, h3, h_loc_24669, Equiv.swap_apply_def],
          Or.inl (Or.inr ⟨rfl, by simp [ordered_tuple_of_valuation_lt, h1, h3, Equiv.swap_apply_def, e1]⟩)⟩
      · by_cases h_loc_24669 : w' (b 3) < w' (b 2)
        · have e := hB _ _ h_loc_24669 h3
          exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
            funext i; fin_cases i <;> simp [ordered_tuple_of_valuation_lt, h1, h_loc_21736, h3, h_loc_24669, Equiv.swap_apply_def],
            Or.inr (Or.inr ⟨rfl, by simp [ordered_tuple_of_valuation_lt, h1, h3, Equiv.swap_apply_def, e1],
              by simp [ordered_tuple_of_valuation_lt, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
        · exact ⟨Equiv.swap 0 1, by
            funext i; fin_cases i <;> simp [ordered_tuple_of_valuation_lt, h1, h_loc_21736, h3, h_loc_24669, Equiv.swap_apply_def],
            Or.inl (Or.inr ⟨rfl, by simp [ordered_tuple_of_valuation_lt, h1, h3, Equiv.swap_apply_def, e1]⟩)⟩
    · by_cases h3 : w (b 3) < w (b 2)
      · have h_loc_24669 := hA _ _ h3
        exact ⟨1, by funext i; fin_cases i <;> simp [ordered_tuple_of_valuation_lt, h1, h_loc_21736, h3, h_loc_24669], Or.inl (Or.inl rfl)⟩
      · by_cases h_loc_24669 : w' (b 3) < w' (b 2)
        · have e := hB _ _ h_loc_24669 h3
          exact ⟨Equiv.swap 2 3, by
            funext i; fin_cases i <;> simp [ordered_tuple_of_valuation_lt, h1, h_loc_21736, h3, h_loc_24669, Equiv.swap_apply_def],
            Or.inr (Or.inl ⟨rfl, by simp [ordered_tuple_of_valuation_lt, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
        · exact ⟨1, by funext i; fin_cases i <;> simp [ordered_tuple_of_valuation_lt, h1, h_loc_21736, h3, h_loc_24669],
            Or.inl (Or.inl rfl)⟩

theorem exists_perm_of_zero_order {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (log_height_le_of_size_bound : ∀ g, hom_100 (w' g) = hom_100 (w g)) (finite_criterion_of_specialization : ∀ g, sum_109 (w g) = 0)
    (δ' : F → F) (b : Fin 4 → F) :
    ∃ π : Perm (Fin 4), ∃ c : F,
      ((π = 1 ∨ (π = Equiv.swap 0 1 ∧ hom_100 (w (ordered_tuple_of_valuation_lt w b 0)) = hom_100 (w (ordered_tuple_of_valuation_lt w b 1)))) ∨
       ((π = Equiv.swap 2 3 ∧ hom_100 (w (ordered_tuple_of_valuation_lt w b 2)) = hom_100 (w (ordered_tuple_of_valuation_lt w b 3))) ∨
        (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ hom_100 (w (ordered_tuple_of_valuation_lt w b 0)) = hom_100 (w (ordered_tuple_of_valuation_lt w b 1)) ∧
          hom_100 (w (ordered_tuple_of_valuation_lt w b 2)) = hom_100 (w (ordered_tuple_of_valuation_lt w b 3))))) ∧
      (c = 1 / 7 ∨ (c = 0 ∧ hom_100 (w (ordered_tuple_of_valuation_lt w b 0)) = hom_100 (w (ordered_tuple_of_valuation_lt w b 1)))) ∧
      hom_100 (distinguished_value_2 D w' δ' (ordered_tuple_of_valuation_lt w' b)) = (wt w (ordered_tuple_of_valuation_lt w b) * hom_100 (w (derivation_expansion_with_integral_remainder D δ' (ordered_tuple_of_valuation_lt w b ∘ π) c))) ^ 4 := by
  obtain ⟨-, -, -, -, -, hmono, -, -, -, -, -, -, -, hnA, -⟩ := homogeneous_bound_properties
  obtain ⟨π, h_loc_15252, hπ⟩ := ordered_tuple_change_perm w w' log_height_le_of_size_bound finite_criterion_of_specialization b
  have hs' := (ordered_tuple_pair_bounds w' b).1
  rw [h_loc_15252] at hs'
  set B := ordered_tuple_of_valuation_lt w b with h_arg_4920
  have hlo_119 : hom_100 (w' (B (π 0))) * hom_100 (w' (B (π 1))) = hom_100 (w (B 0)) * hom_100 (w (B 1)) := by
    rw [log_height_le_of_size_bound, log_height_le_of_size_bound]
    rcases hπ with (rfl | ⟨rfl, -⟩) | (⟨rfl, -⟩ | ⟨rfl, -⟩) <;>
      simp [Equiv.swap_apply_def, mul_comm]
  have h_loc_21040 : hom_100 (n746359 w' (B ∘ π)) = hom_100 (n746359 w B) := by
    obtain ⟨⟨i, hi⟩, hle⟩ := hnA F w B
    obtain ⟨⟨j, hj⟩, hle'⟩ := hnA F w' (B ∘ π)
    apply le_antisymm
    · rw [hj, log_height_le_of_size_bound]; exact hmono _ _ (hle _)
    · rw [hi, show B i = (B ∘ π) (π.symm i) by simp, ← log_height_le_of_size_bound]; exact hmono _ _ (hle' _)
  have hwt : wt w' (B ∘ π) = wt w B := by
    unfold wt; rw [h_loc_21040]; simp only [Function.comp_apply]; rw [hlo_119]
  refine ⟨π, if w' ((B ∘ π) 0) < w' ((B ∘ π) 1) then 1 / 7 else 0, hπ, ?_, ?_⟩
  · by_cases hc : w' ((B ∘ π) 0) < w' ((B ∘ π) 1)
    · left; rw [if_pos hc]
    · right
      refine ⟨by rw [if_neg hc], ?_⟩
      have heq : w' ((B ∘ π) 0) = w' ((B ∘ π) 1) := le_antisymm hs' (not_lt.mp hc)
      have e := congrArg hom_100 heq
      rw [log_height_le_of_size_bound, log_height_le_of_size_bound] at e
      rcases hπ with (rfl | ⟨rfl, h⟩) | (⟨rfl, -⟩ | ⟨rfl, h, -⟩)
      · simpa using e
      · exact h
      · simpa [Equiv.swap_apply_def] using e
      · exact h
  · rw [h_loc_15252, real_distinguished_value, hwt, log_height_le_of_size_bound]


theorem directional_valuation_pair_bound (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) (L Θ : Γ)
    (hN : w_arith.distance_configuration_condition.valuation_pair_condition_1 u S L Θ) (int_109 : w_arith.distance_configuration_condition.value_group_condition_1 u S Θ) :
    ∃ Y, Y ≠ 0 ∧ sum_109 Y = 0 ∧ Y < max (analytic_jet_coordinates D S.wei_121 S.δ0 u) (S.wei_121 2 ^ 4 * Θ ^ 2) ∧
      ∀ d, ∀ b ∈ [u, exi_116 u],
        eta_100 (max (distinguished_group_element D (S.w d) (S.δ d) b) Y) = eta_100 (max (distinguished_group_element D S.wei_121 S.δ0 b) Y) := by
  obtain ⟨hmul, -, ten_101, h0, -, -, hlt, hmax, hlg, -, hex, habs, happ, -, h_loc_6437⟩ := homogeneous_bound_properties
  obtain ⟨mem_base_of_mem_dvr_localizations, hθ, h_loc_9489, hκ, hH⟩ := generic_directional_estimate K F D u hu S L Θ hN int_109
  obtain ⟨N, h_arg_9756, h_le_1960⟩ := habs F S.wei_121
  set t := hom_100 (S.wei_121 2) with h_arg_6956
  set θ := Real.sqrt (hom_100 Θ) with h_arg_5842
  set κ := exists_integral_lift_of_integer t θ with h_arg_9161
  have h_loc_23878 : (⇑N : F → ℝ) = fun g => hom_100 (S.wei_121 g) := funext h_le_1960
  have ht : N 2 = t := h_le_1960 2
  have h_lt_269 : 0 < t := h_loc_9489.2
  have h_lt_659 : 0 < κ := lt_of_lt_of_le hθ (le_trans (le_max_right _ _) (le_max_left _ _))
  have prime_bound_le : absolute_value_operator_condition N S.δ0 := by rw [h_loc_23878]; exact happ F S.wei_121 S.δ0 S.mul_vec_projection
  have h_loc_7233 : ∀ d, absolute_value_operator_condition N (S.δ d) := fun d => by
    have e : (fun g => hom_100 (S.w d g)) = (⇑N : F → ℝ) :=
      funext fun g => (h_loc_6437 K F D S d g).trans (h_le_1960 g).symm
    rw [← e]; exact happ F (S.w d) (S.δ d) (S.ap d)
  have h_diff_31 : ∀ d, ∃ φ : F, ∀ g, N (S.δ d g - S.δ0 g - φ * D g) ≤ N 2 * N g := fun d => by
    obtain ⟨φ, hφ⟩ := S.compat d
    refine ⟨φ, fun g => ?_⟩
    have e := homogeneous_bound_properties.2.2.2.2.2.1 _ _ (hφ g)
    rw [hmul] at e
    simpa only [h_le_1960, Nat.cast_ofNat] using e
  have h_mem_2362 : ∀ B : Fin 4 → F,
      select_by_norm (⇑N) B = if S.wei_121 (B 0) < S.wei_121 (B 1) then (1 / 7 : F) else 0 := fun B => by
    unfold select_by_norm; rw [h_le_1960, h_le_1960]; exact if_congr (valuation_lt_iff_real_value_lt S.wei_121 S.sum_compl_eq_zero_1 _ _).symm rfl rfl
  have h_loc_20637 : ∀ b, hom_100 (distinguished_group_element D S.wei_121 S.δ0 b) = (wt S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 b) *
      N (derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b) (select_by_norm (⇑N) (ordered_tuple_of_valuation_lt S.wei_121 b)))) ^ 4 := fun b => by
    rw [h_mem_2362, h_le_1960]; exact real_distinguished_value D S.wei_121 S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 b)
  simp only [← h_le_1960] at hH
  have h_loc_19585 := hH (ordered_tuple_of_valuation_lt S.wei_121 u) (by simp)
  have h_analytic_40 := hH (exi_116 (ordered_tuple_of_valuation_lt S.wei_121 u)) (by simp)
  have h_loc_4251 := pair_swap_involutive (ordered_tuple_of_valuation_lt S.wei_121 u)
  rw [h_loc_4251] at h_analytic_40
  obtain ⟨valuation_intertwining_error_le, h_loc_10337⟩ : ∃ M, M = orbit_approximation N D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 u) (wt S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 u))
      (wt S.wei_121 (exi_116 (ordered_tuple_of_valuation_lt S.wei_121 u))) t θ := ⟨_, rfl⟩
  have h_lt_1269 : 0 < valuation_intertwining_error_le := by
    rw [h_loc_10337]; simp only [orbit_approximation]; exact lt_of_lt_of_le (mul_pos h_lt_269 hθ) (le_max_left _ _)
  have h_le_4837 : 0 ≤ κ * valuation_intertwining_error_le := (mul_pos h_lt_659 h_lt_1269).le
  have key : ∀ B ∈ [ordered_tuple_of_valuation_lt S.wei_121 u, exi_116 (ordered_tuple_of_valuation_lt S.wei_121 u)], ∀ b, ordered_tuple_of_valuation_lt S.wei_121 b = B → ∀ d,
      ∃ X : ℝ, 0 ≤ X ∧ hom_100 (distinguished_group_element D (S.w d) (S.δ d) b) = (wt S.wei_121 B * X) ^ 4 ∧
        max (wt S.wei_121 B * X) (κ * valuation_intertwining_error_le) =
          max (wt S.wei_121 B * N (derivation_expansion_with_integral_remainder D S.δ0 B (select_by_norm (⇑N) B))) (κ * valuation_intertwining_error_le) := by
    intro B hB b h_le_1937 d
    obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin 4), B = u ∘ σ := by
      obtain ⟨⟨σ, hσ⟩, ⟨σ', hσ'⟩⟩ := pair_swap_ordered_eq_perm S.wei_121 u
      rcases List.mem_pair.mp hB with rfl | rfl
      exacts [⟨σ, hσ⟩, ⟨σ', hσ'⟩]
    have hs : ∑ i, B i = 0 := by
      rw [hσ]; simp only [Function.comp_apply]; rw [Equiv.sum_comp σ u]; exact hu.eq
    have hne_101 : ∀ i, B i ≠ 0 := fun i => by rw [hσ]; exact hu.ne (σ i)
    have h_gt_5 : N (B 0) ≤ N (B 1) ∧ N (B 2) ≤ N (B 3) ∧
        CommonModulusApproximation_1 N D S.δ0 B (wt S.wei_121 B) (wt S.wei_121 (exi_116 B)) t θ κ ∧
        CommonModulusApproximation_1 N D S.δ0 (exi_116 B) (wt S.wei_121 (exi_116 B)) (wt S.wei_121 B) t θ κ ∧
        orbit_approximation N D S.δ0 B (wt S.wei_121 B) (wt S.wei_121 (exi_116 B)) t θ = valuation_intertwining_error_le := by
      rcases List.mem_pair.mp hB with rfl | rfl
      · exact ⟨h_loc_19585.1, h_loc_19585.2.1, h_loc_19585.2.2, h_analytic_40.2.2, h_loc_10337.symm⟩
      · rw [h_loc_4251]
        refine ⟨h_analytic_40.1, h_analytic_40.2.1, h_analytic_40.2.2, h_loc_19585.2.2, ?_⟩
        rw [h_loc_10337]; simp only [orbit_approximation, h_loc_4251]; congr 1; exact max_comm _ _
    obtain ⟨hei_103, h23, hS, hS', h_loc_24619⟩ := h_gt_5
    obtain ⟨π, c, hπ, hc, hy⟩ :=
      exists_perm_of_zero_order D S.wei_121 (S.w d) (h_loc_6437 K F D S d) S.sum_compl_eq_zero_1 (S.δ d) b
    rw [h_le_1937] at hπ hc hy
    refine ⟨N (derivation_expansion_with_integral_remainder D (S.δ d) (B ∘ π) c), N.nonneg _, ?_, ?_⟩
    · rw [← h_le_1960] at hy; exact hy
    · rw [← h_loc_24619]
      simp only [← h_le_1960] at hπ hc
      rcases hπ with hπ | hπ
      · exact operator_comparison_of_derivation_shift D N h_arg_9756 S.δ0 (S.δ d) prime_bound_le (h_loc_7233 d) (h_diff_31 d) B hs hne_101 hei_103 h23 t θ κ _ _
          ht mem_base_of_mem_dvr_localizations hθ h_loc_9489 h_lt_659.le hκ
          (wt_nonneg_1 _ _) (wt_nonneg_1 _ _) hS hS' π hπ c hc
      · exact operator_shift_estimate D N h_arg_9756 S.δ0 (S.δ d) prime_bound_le (h_loc_7233 d) (h_diff_31 d) B hs hne_101 hei_103 h23 t θ κ _ _
          ht mem_base_of_mem_dvr_localizations hθ h_loc_9489 h_lt_659.le hκ (wt_nonneg_1 _ _) (wt_nonneg_1 _ _) hS hS' π hπ c hc
          (N.pos_iff.mp (by rw [ht]; exact h_lt_269))
  obtain ⟨Y, h_mem_1528, h_arg_10316, h_le_6899⟩ := hex ((κ * valuation_intertwining_error_le) ^ 4) (pow_pos (mul_pos h_lt_659 h_lt_1269) 4)
  have eva_108 : ∀ a : Γ, max a Y ≠ 0 := fun a h => by
    have e := le_max_right a Y
    rw [h] at e
    exact h_mem_1528 (le_antisymm e zero_le)
  refine ⟨Y, h_mem_1528, h_arg_10316, ?_, ?_⟩
  · apply hlt
    have hΘ : hom_100 Θ = θ ^ 2 := (Real.sq_sqrt (h0 Θ)).symm
    simp only [analytic_jet_coordinates]
    rw [h_le_6899, hmax, hmax, h_loc_20637, h_loc_20637, order_tuple_swap_blocks,
      hmul, ten_101, ten_101, hΘ, max_fourth_pow _ _ (mul_nonneg (wt_nonneg_1 _ _) (N.nonneg _))
        (mul_nonneg (wt_nonneg_1 _ _) (N.nonneg _)),
      show t ^ 4 * (θ ^ 2) ^ 2 = (t * θ) ^ 4 by ring,
      max_fourth_pow _ _ (le_max_of_le_left (mul_nonneg (wt_nonneg_1 _ _) (N.nonneg _)))
        (mul_pos h_lt_269 hθ).le, max_comm (max _ _) (t * θ)]
    have e : max (t * θ) (max (wt S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 u) *
        N (derivation_expansion_with_integral_remainder D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 u) (select_by_norm (⇑N) (ordered_tuple_of_valuation_lt S.wei_121 u))))
        (wt S.wei_121 (exi_116 (ordered_tuple_of_valuation_lt S.wei_121 u)) *
          N (derivation_expansion_with_integral_remainder D S.δ0 (exi_116 (ordered_tuple_of_valuation_lt S.wei_121 u)) (select_by_norm (⇑N) (exi_116 (ordered_tuple_of_valuation_lt S.wei_121 u)))))) = valuation_intertwining_error_le := by
      rw [h_loc_10337]; rfl
    rw [e, mul_pow]
    exact mul_lt_of_lt_one_left (pow_pos h_lt_1269 4) (pow_lt_one₀ h_lt_659.le hκ (by norm_num))
  · intro d b hb
    apply (hlg _ _ (eva_108 _) (eva_108 _)).mpr
    have hb' : ordered_tuple_of_valuation_lt S.wei_121 b ∈ [ordered_tuple_of_valuation_lt S.wei_121 u, exi_116 (ordered_tuple_of_valuation_lt S.wei_121 u)] := by
      rcases List.mem_pair.mp hb with rfl | rfl
      · simp
      · rw [order_tuple_swap_blocks]; simp
    obtain ⟨X, h_loc_24386, h_arg_13012, h_loc_8452⟩ := key _ hb' b rfl d
    rw [hmax, hmax, h_le_6899, h_arg_13012, h_loc_20637 b,
      max_fourth_pow _ _ (mul_nonneg (wt_nonneg_1 _ _) h_loc_24386) h_le_4837,
      max_fourth_pow _ _ (mul_nonneg (wt_nonneg_1 _ _) (N.nonneg _)) h_le_4837, h_loc_8452]

end valued_field_condition_holds

theorem valued_field_condition_holds : invariant_family_valued_field_condition := by
  intro K F _ _ _ _ _ D u hu S L Θ hN int_109
  exact ⟨w_arith.distance_configuration_condition.valued_field_condition_holds.valuation_pair_estimate_3 K F D u hu S L Θ hN int_109,
    w_arith.distance_configuration_condition.valued_field_condition_holds.directional_valuation_pair_bound K F D u hu S L Θ hN int_109⟩

end w_arith.distance_configuration_condition
