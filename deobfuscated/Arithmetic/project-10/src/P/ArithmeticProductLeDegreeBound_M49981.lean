module
public import P.CompareCompatibleMatrixImages_M43053
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound

open MvPolynomial

namespace weighted_degree_descent

def variable_coordinate {σ : Type} {κ : ℕ} (a : polynomial_variable_index_1 σ κ) (s : σ) : Fin (κ + 1) :=
  ⟨a.1 s, Nat.lt_succ_of_le (by have h := Finsupp.le_degree s a.1; rw [a.2] at h; exact h)⟩

theorem variable_index_injective_1 (σ : Type) (κ : ℕ) :
    Function.Injective (variable_coordinate : polynomial_variable_index_1 σ κ → σ → Fin (κ + 1)) := by
  intro a b h
  apply Subtype.ext
  ext s
  exact congrArg Fin.val (congrFun h s)

theorem finite_polynomial_variable_index (σ : Type) [Fintype σ] (κ : ℕ) : Finite (polynomial_variable_index_1 σ κ) :=
  Finite.of_injective _ (variable_index_injective_1 σ κ)

theorem card_polynomial_variable_index_le (σ : Type) [Fintype σ] (κ : ℕ) [Fintype (polynomial_variable_index_1 σ κ)] :
    Fintype.card (polynomial_variable_index_1 σ κ) ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  have h := Fintype.card_le_of_injective _ (variable_index_injective_1 σ κ)
  simpa [Fintype.card_fun, Fintype.card_fin] using h

noncomputable def polynomial_of_bounded_coefficients {σ : Type} {κ : ℕ} [Fintype (polynomial_variable_index_1 σ κ)] (μ : polynomial_variable_index_1 σ κ → ℤ) : MvPolynomial σ ℤ :=
  ∑ i, monomial i.1 (μ i)

theorem coeff_polynomial_of_bounded_coefficients {σ : Type} {κ : ℕ} [Fintype (polynomial_variable_index_1 σ κ)] (μ : polynomial_variable_index_1 σ κ → ℤ)
    (i : polynomial_variable_index_1 σ κ) : (polynomial_of_bounded_coefficients μ).coeff i.1 = μ i := by
  classical
  unfold polynomial_of_bounded_coefficients
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right_iff]
    intro e
    exact absurd (Subtype.ext e) hj
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem coeff_eq_zero_or_exists {σ : Type} {κ : ℕ} [Fintype (polynomial_variable_index_1 σ κ)] (μ : polynomial_variable_index_1 σ κ → ℤ)
    (a : σ →₀ ℕ) : (polynomial_of_bounded_coefficients μ).coeff a = 0 ∨ ∃ i, (polynomial_of_bounded_coefficients μ).coeff a = μ i := by
  classical
  by_cases h : ∃ i : polynomial_variable_index_1 σ κ, i.1 = a
  · obtain ⟨i, rfl⟩ := h
    exact Or.inr ⟨i, coeff_polynomial_of_bounded_coefficients μ i⟩
  · left
    unfold polynomial_of_bounded_coefficients
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_monomial, ite_eq_right_iff]
    intro e
    exact absurd ⟨j, e⟩ h

theorem bounded_polynomial_is_homogeneous {σ : Type} {κ : ℕ} [Fintype (polynomial_variable_index_1 σ κ)] (μ : polynomial_variable_index_1 σ κ → ℤ) :
    (polynomial_of_bounded_coefficients μ).IsHomogeneous κ :=
  IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_monomial _ i.2)

theorem eval_bounded_polynomial {σ : Type} {κ : ℕ} [Fintype (polynomial_variable_index_1 σ κ)] (μ : polynomial_variable_index_1 σ κ → ℤ) (x : σ → ℤ) :
    eval x (polynomial_of_bounded_coefficients μ) = ∑ i, μ i * eval x (monomial i.1 1) := by
  unfold polynomial_of_bounded_coefficients
  rw [map_sum]
  simp [eval_monomial]

theorem rational_weight_eq_log_abs {v : ℤ} (wed_100 : 1 ≤ v) : derivation_finset_prod v = Real.log v := by
  have h : (1 : ℝ) ≤ v := by exact_mod_cast wed_100
  show Real.log (max 1 |(v : ℝ)|) = _
  rw [abs_of_nonneg (by linarith), max_eq_right h]

theorem arithmetic_product_le_degree_bound {x : ℤ} {A : ℝ} (hA : 0 ≤ A) (h : |(x : ℝ)| ≤ Real.exp A) : derivation_finset_prod x ≤ A := by
  show Real.log (max 1 |(x : ℝ)|) ≤ A
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact max_le (Real.one_le_exp hA) h

theorem abs_eval_monomial_le_exp {σ : Type} (x : σ → ℤ) (a : σ →₀ ℕ) (T : ℝ)
    (hx : ∀ s, derivation_finset_prod (x s) ≤ T) : |((eval x (monomial a 1) : ℤ) : ℝ)| ≤ Real.exp (a.degree * T) := by
  rw [eval_monomial, one_mul, Finsupp.prod, Int.cast_prod, Finset.abs_prod]
  have hs : ∀ s, |(x s : ℝ)| ≤ Real.exp T := fun s =>
    (le_max_right _ _).trans
      ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left 1 |(x s : ℝ)|))).1 (hx s))
  calc ∏ s ∈ a.support, |((x s ^ a s : ℤ) : ℝ)| ≤ ∏ s ∈ a.support, Real.exp T ^ a s := by
        apply Finset.prod_le_prod₀ (fun s _ => abs_nonneg _)
        intro s _
        rw [Int.cast_pow, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hs s) _
    _ = Real.exp (a.degree * T) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul]
        rfl

def recursive_complexity_bound (M m : ℕ) : ℕ := (2 * m * M + 1) * (M + 1) ^ 2 + 1

def factorial_add_self (M : ℕ) : ℕ := M.factorial + M

end weighted_degree_descent

open weighted_degree_descent in
theorem weighted_degree_descent_criterion : weighted_degree_descent := by
  intro hSM σ _ κ m k hm
  have : Finite (polynomial_variable_index_1 σ κ) := finite_polynomial_variable_index σ κ
  let : Fintype (polynomial_variable_index_1 σ κ) := Fintype.ofFinite _
  let : DecidableEq (polynomial_variable_index_1 σ κ) := Classical.decEq _
  have h_loc_3835 : Fintype.card (polynomial_variable_index_1 σ κ) ≤ (κ + 1) ^ Fintype.card σ := card_polynomial_variable_index_le σ κ
  generalize (κ + 1) ^ Fintype.card σ = M at h_loc_3835
  refine ⟨recursive_complexity_bound M m, factorial_add_self M, ‹_›, ‹_›, ?_⟩
  intro J x v blo_104 hx wed_100 h_le_771 hH
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (polynomial_variable_index_1 σ κ) = N := ⟨_, rfl⟩
  rw [hN] at h_loc_3835
  have hNM : (N : ℝ) ≤ M := by exact_mod_cast h_loc_3835
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_le_2507 : ((recursive_complexity_bound M m : ℕ) : ℝ) = 2 * m * M * (M + 1) ^ 2 + (M + 1) ^ 2 + 1 := by
    unfold recursive_complexity_bound; push_cast; ring
  rw [h_le_2507] at blo_104
  have hP0 : (0 : ℝ) ≤ 2 * m * M * (M + 1) ^ 2 := by positivity
  have first_period_eq : (0 : ℝ) ≤ M := by positivity
  have hQ : (M : ℝ) + 1 ≤ (M + 1) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  have hJ1 : 1 ≤ J := by linarith
  have h_loc_16021 : 0 ≤ J := by linarith
  have h_le_3282 : (N : ℝ) < J := by linarith
  have h_mem_999 : (N : ℝ) * (N + 1) ^ 2 * (2 * m) ≤ J := by
    have h1 : (N : ℝ) * (N + 1) ^ 2 ≤ M * (M + 1) ^ 2 := by gcongr
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * m)
    linarith [show (M : ℝ) * (M + 1) ^ 2 * (2 * m) = 2 * m * M * (M + 1) ^ 2 by ring]
  have h_loc_9870 : ((N : ℝ) + 1) ^ 2 ≤ 2 * J := by
    have : ((N : ℝ) + 1) ^ 2 ≤ (M + 1) ^ 2 := by gcongr
    linarith
  obtain ⟨X, hX⟩ : ∃ X, Real.exp (J / (2 * m)) = X := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, Real.exp (J / (4 * m)) = E := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ⌊Real.exp (J / m)⌋₊ = B := ⟨_, rfl⟩
  have hX2 : X ^ 2 = Real.exp (J / m) := by
    rw [← hX, sq, ← Real.exp_add]; congr 1; field_simp; ring
  have double_block_equiv_1 : E ^ 2 = X := by
    rw [← hE, ← hX, sq, ← Real.exp_add]; congr 1; field_simp; ring
  have number_field_polynomial_4 : 1 ≤ E := by rw [← hE]; exact Real.one_le_exp (by positivity)
  have hc0 : (0 : ℝ) ≤ N * (N + 1) ^ 2 := by positivity
  have h_loc_8274 : (N : ℝ) * (N + 1) ^ 2 + 1 ≤ X := by
    have h1 : (N : ℝ) * (N + 1) ^ 2 ≤ J / (2 * m) := by
      rw [le_div_iff₀ (by positivity)]; exact h_mem_999
    have h2 := Real.add_one_le_exp (J / (2 * m))
    rw [hX] at h2
    linarith
  have h_loc_22652 : (B : ℝ) ≤ Real.exp (J / m) := by rw [← hB]; exact Nat.floor_le (Real.exp_pos _).le
  have h_lt_159 : Real.exp (J / m) < B + 1 := by rw [← hB]; exact Nat.lt_floor_add_one _
  have hX1 : 1 ≤ X := by linarith
  have h_subset_83 : (N : ℝ) * (N + 1) ^ 2 * X ≤ B := by
    have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ X - N * (N + 1) ^ 2 by linarith)
      (by linarith : (0 : ℝ) ≤ X)
    have h3 : X * (X - N * (N + 1) ^ 2) = X ^ 2 - N * (N + 1) ^ 2 * X := by ring
    have h4 : X ^ 2 < B + 1 := by rw [hX2]; exact h_lt_159
    linarith
  have h_loc_14452 : (0 : ℝ) < B := by
    have h1 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
    have h4 : X ^ 2 < B + 1 := by rw [hX2]; exact h_lt_159
    linarith
  have h_lt_849 : 0 < B := by exact_mod_cast h_loc_14452
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (show (1 : ℤ) ≤ v from wed_100)
  rw [rational_weight_eq_log_abs (show (1 : ℤ) ≤ v from wed_100)] at h_le_771 ⊢
  have h_le_178 : Real.exp ((κ * k + 2) * J) ≤ v := (Real.le_log_iff_exp_le (by linarith)).1 h_le_771
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ κ * k := by positivity
  have h_le_58 : 2 * J ≤ Real.log v := by
    have h1 : ((κ : ℝ) * k + 2) * J = κ * k * J + 2 * J := by ring
    have h2 : (0 : ℝ) ≤ κ * k * J := mul_nonneg matrix_comparison_of_local_data h_loc_16021
    linarith
  have h_lt_451 : J ≤ Real.log v := by linarith
  have hle_124 : 0 ≤ Real.log v := by linarith
  have hU' : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg wed_100.le
  have h_loc_3192 : ((v.toNat : ℕ) : ℝ) = v := by rw [← Int.cast_natCast, hU']
  obtain ⟨ξ, h_arg_10529⟩ : ∃ ξ : polynomial_variable_index_1 σ κ → ℤ, ξ = fun i => eval x (monomial i.1 1) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, Real.exp (κ * (k * J)) = P := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [← hP]; exact Real.one_le_exp (by positivity)
  have hξ : ∀ i, |(ξ i : ℝ)| ≤ P := by
    intro i
    have h := abs_eval_monomial_le_exp x i.1 (k * J) hx
    rw [i.2, hP] at h
    rw [h_arg_10529]
    exact h
  have hind : ∀ μ : polynomial_variable_index_1 σ κ → ℤ, (∀ i, |μ i| ≤ (B : ℤ)) → ∑ i, μ i * ξ i = 0 → μ = 0 := by
    intro μ hμ hsum
    by_contra eva_108
    apply hH
    refine ⟨polynomial_of_bounded_coefficients μ, ?_, bounded_polynomial_is_homogeneous μ,
      ⟨(bounded_polynomial_is_homogeneous μ).totalDegree_le, ?_⟩, ?_⟩
    · obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
        by_contra h
        exact eva_108 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
      intro h0
      apply hi
      rw [← coeff_polynomial_of_bounded_coefficients μ i, h0]
      simp
    · intro a
      have h_loc_16179 : |((polynomial_of_bounded_coefficients μ).coeff a : ℝ)| ≤ Real.exp (J / m) := by
        rcases coeff_eq_zero_or_exists μ a with h | ⟨i, h⟩
        · rw [h]; simp only [Int.cast_zero, abs_zero]; exact (Real.exp_pos _).le
        · rw [h]
          have : |(μ i : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hμ i
          linarith
      have h := arithmetic_product_le_degree_bound (by positivity) h_loc_16179
      rw [le_div_iff₀ hm0] at h
      linarith
    · rw [eval_bounded_polynomial]
      simpa [h_arg_10529] using hsum
  have h_mem_1513 : (B : ℝ) * ∑ i, |(ξ i : ℝ)| < v := by
    have hs : ∑ i, |(ξ i : ℝ)| ≤ N * P := by
      calc ∑ i, |(ξ i : ℝ)| ≤ ∑ _i : polynomial_variable_index_1 σ κ, P := Finset.sum_le_sum (fun i _ => hξ i)
        _ = N * P := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (J / m) ≤ Real.exp J := Real.exp_le_exp.2 (div_le_self h_loc_16021 hm1)
    have h_loc_10798 : (N : ℝ) < Real.exp J := lt_of_lt_of_le h_le_3282 (by linarith [Real.add_one_le_exp J])
    calc (B : ℝ) * ∑ i, |(ξ i : ℝ)| ≤ Real.exp (J / m) * (N * P) :=
          mul_le_mul h_loc_22652 hs (Finset.sum_nonneg (fun i _ => abs_nonneg _)) (Real.exp_pos _).le
      _ ≤ Real.exp J * (N * P) := mul_le_mul_of_nonneg_right parabolic_lie_automorphism_exp_of_nilpotent_ad (by positivity)
      _ < Real.exp J * (Real.exp J * P) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h_loc_10798 (by linarith)) (Real.exp_pos _)
      _ = Real.exp ((κ * k + 2) * J) := by rw [← hP, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ v := h_le_178
  have h_mem_2520 : (B : ℤ) * ∑ i, |ξ i| < ((v.toNat : ℕ) : ℤ) := by
    rw [hU']
    exact_mod_cast h_mem_1513
  obtain ⟨t, w, ht, dif_105, hy, hw⟩ := hSM (polynomial_variable_index_1 σ κ) ξ v.toNat B h_lt_849 h_mem_2520 hind
  rw [hN] at hy hw
  have hlo_102 : ((N : ℝ) + 1) * √((N : ℝ) / B) * E ≤ 1 := by
    have hs : √((N : ℝ) / B) ≤ 1 / ((N + 1) * E) := by
      rw [show (1 : ℝ) / ((N + 1) * E) = √((1 / ((N + 1) * E)) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt
      rw [div_pow, one_pow, mul_pow, double_block_equiv_1, div_le_div_iff₀ h_loc_14452 (by positivity)]
      calc (N : ℝ) * (((N : ℝ) + 1) ^ 2 * X) = (N : ℝ) * ((N : ℝ) + 1) ^ 2 * X := by ring
        _ ≤ (B : ℝ) := h_subset_83
        _ = 1 * (B : ℝ) := by ring
    calc ((N : ℝ) + 1) * √((N : ℝ) / B) * E ≤ (N + 1) * (1 / ((N + 1) * E)) * E := by gcongr
      _ = 1 := by field_simp
  have h_loc_18099 : ∀ b i, |((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)| * E ≤ v := by
    intro b i
    have h := hy b i
    rw [hU', h_loc_3192] at h
    calc |((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)| * E ≤ (v * ((N + 1) * √((N : ℝ) / B))) * E :=
          mul_le_mul_of_nonneg_right h (by linarith)
      _ = v * ((N + 1) * √((N : ℝ) / B) * E) := by ring
      _ ≤ v * 1 := mul_le_mul_of_nonneg_left hlo_102 (by linarith)
      _ = v := mul_one _
  have hyv : ∀ b i, |((t b : ℤ) * ξ i + v * w b i)| ≤ v := by
    intro b i
    have h := h_loc_18099 b i
    have h0 := abs_nonneg ((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)
    have : |((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)| ≤ v := (le_mul_of_one_le_right h0 number_field_polynomial_4).trans h
    exact_mod_cast this
  refine ⟨fun b => (t b : ℤ), w, fun b i => (t b : ℤ) * ξ i + v * w b i, ?_, ?_, ?_, ?_⟩
  · intro b i
    simp only [h_arg_10529]
  · rw [hU'] at dif_105
    exact dif_105
  ·
    have h_ne_zero_1139 := Matrix.det_le (abv := AbsoluteValue.abs)
      (A := Matrix.of fun b i => (t b : ℤ) * ξ i + v * w b i) (x := v)
      (fun b i => by rw [AbsoluteValue.abs_apply, Matrix.of_apply]; exact hyv b i)
    rw [AbsoluteValue.abs_apply, hN, nsmul_eq_mul] at h_ne_zero_1139
    have h_loc_7508 : |(((Matrix.of fun b i => (t b : ℤ) * ξ i + v * w b i).det : ℤ) : ℝ)| ≤
        (N.factorial : ℝ) * (v : ℝ) ^ N := by exact_mod_cast h_ne_zero_1139
    apply arithmetic_product_le_degree_bound (mul_nonneg (Nat.cast_nonneg _) hle_124)
    rw [show ((factorial_add_self M : ℕ) : ℝ) = (M.factorial : ℝ) + M by unfold factorial_add_self; push_cast; ring]
    rw [add_mul, Real.exp_add, Real.exp_nat_mul (Real.log v) M, Real.exp_log (by linarith)]
    have h_loc_12726 : 1 ≤ Real.log v := by linarith
    have hf1 : (N.factorial : ℝ) ≤ M.factorial := by exact_mod_cast Nat.factorial_le h_loc_3835
    have hf2 : (M.factorial : ℝ) + 1 ≤ Real.exp (M.factorial * Real.log v) := by
      have h1 := Real.add_one_le_exp (M.factorial : ℝ)
      have h2 : Real.exp (M.factorial : ℝ) ≤ Real.exp (M.factorial * Real.log v) := by
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ M.factorial := by positivity
        exact le_mul_of_one_le_right this h_loc_12726
      linarith
    have ten_101 : (v : ℝ) ^ N ≤ (v : ℝ) ^ M := pow_le_pow_right₀ hv1 h_loc_3835
    calc |(((Matrix.of fun b i => (t b : ℤ) * ξ i + v * w b i).det : ℤ) : ℝ)|
        ≤ (N.factorial : ℝ) * (v : ℝ) ^ N := h_loc_7508
      _ ≤ Real.exp (M.factorial * Real.log v) * (v : ℝ) ^ M :=
          mul_le_mul (by linarith) ten_101 (by positivity) (Real.exp_pos _).le
  · intro b i
    refine ⟨?_, ?_, ?_⟩
    ·
      have hA : 0 ≤ Real.log v - J / (4 * m) := by
        have : J / (4 * m) ≤ J := div_le_self h_loc_16021 (by linarith)
        linarith
      apply arithmetic_product_le_degree_bound hA
      rw [Real.exp_sub, Real.exp_log (by linarith), hE, le_div_iff₀ (by linarith)]
      exact h_loc_18099 b i
    ·
      apply arithmetic_product_le_degree_bound hle_124
      rw [Real.exp_log (by linarith), Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), ← h_loc_3192]
      exact_mod_cast (ht b).le
    ·
      apply arithmetic_product_le_degree_bound hle_124
      rw [Real.exp_log (by linarith)]
      have hw' : |(w b i : ℝ)| ≤ |(ξ i : ℝ)| + ((N : ℝ) + 1) ^ 2 := by exact_mod_cast hw b i
      have h_le_3087 : P * Real.exp (2 * J) ≤ v := by
        calc P * Real.exp (2 * J) = Real.exp ((κ * k + 2) * J) := by
              rw [← hP, ← Real.exp_add]; congr 1; ring
          _ ≤ v := h_le_178
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * J)) (by linarith : (0 : ℝ) ≤ P)
      have h2 := mul_nonneg (sub_nonneg.2 hP1) h_loc_16021
      have h3 : P * (2 * J + 1) = 2 * (P * J) + P := by ring
      have h4 : (P - 1) * J = P * J - J := by ring
      linarith [hξ i]

end w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
