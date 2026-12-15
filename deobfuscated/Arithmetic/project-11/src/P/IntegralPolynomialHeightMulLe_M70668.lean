import P.IntegerInvariantNonneg_M52899
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField w_arith MvPolynomial NumberFieldCoordinates

section Field
variable {F : Type} [Field F] [NumberField F]

namespace NumberFieldCoordinates
variable {σ : Type}

theorem integral_polynomial_height_mul_le_1 {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : integral_polynomial_height p ≤ a)
    (hq : integral_polynomial_height q ≤ b) : integral_polynomial_height (p * q) ≤ a * b :=
  (integral_height_mul_le p q).trans (mul_le_mul hp hq (integral_polynomial_height_nonneg q) ((integral_polynomial_height_nonneg p).trans
      hp))

theorem integral_height_add_bound {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : integral_polynomial_height p ≤ a)
    (hq : integral_polynomial_height q ≤ b) : integral_polynomial_height (p + q) ≤ a + b :=
  (integral_height_add_le p q).trans (add_le_add hp hq)

theorem poly_size_sub_le {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : integral_polynomial_height p ≤ a)
    (hq : integral_polynomial_height q ≤ b) : integral_polynomial_height (p - q) ≤ a + b :=
  (integral_height_sub_le p q).trans (add_le_add hp hq)

theorem integral_polynomial_height_pow_le {p : MvPolynomial σ (𝓞 F)} {a : ℝ} (hp : integral_polynomial_height p ≤ a) (n : ℕ) :
    integral_polynomial_height (p ^ n) ≤ a ^ n :=
  (integral_height_pow_le p n).trans (pow_le_pow_left₀ (integral_polynomial_height_nonneg p) hp n)

theorem height_variable_pow_le_one (v : σ) (n : ℕ) : integral_polynomial_height ((X v : MvPolynomial σ (𝓞 F)) ^ n) ≤ 1 :=
  (integral_polynomial_height_pow_le (variable_size_le_one_1 v) n).trans (by rw [one_pow])

theorem integer_constant_height_le_exponential (M : ℤ) : integral_polynomial_height (C (M : 𝓞 F) : MvPolynomial σ (𝓞
    F)) ≤ Real.exp (w_arith.derivation_finset_prod M) := by
  rw [height_const_eq_house]
  exact house_int_le_exp M

end NumberFieldCoordinates

theorem entry_house_le_matrix_height {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin
    q) (i j : Fin N) :
    house ((B f i j : 𝓞 F) : F) ≤ integral_matrix_family_height B := by
  unfold integral_matrix_family_height
  refine le_max_of_le_right ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove f
    (le_ciSup_of_le (Set.finite_range _).bddAbove i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Set.finite_range _).bddAbove j))

theorem one_le_matrix_family_height {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : 1 ≤ integral_matrix_family_height B :=
  le_max_left _ _

variable {N q d r₁ : ℕ}

private theorem matrix_polynomial_height_le (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i :
    Fin N) (b : Fin (N - 1)) :
    integral_polynomial_height (indexed_auxiliary_polynomial_2 (𝓞 F) B f i b : MvPolynomial (polynomial_index_family_1 N q d r₁) (𝓞 F)) ≤ N * integral_matrix_family_height B := by
  unfold indexed_auxiliary_polynomial_2
  refine (integral_polynomial_height_sum_le _ _).trans ?_
  calc ∑ j : Fin N, integral_polynomial_height (C (B f i j) * X (polynomial_index_family_1.y b j) : MvPolynomial (polynomial_index_family_1 N q d r₁) (𝓞 F))
      ≤ ∑ _j : Fin N, integral_matrix_family_height B * 1 := Finset.sum_le_sum fun j _ =>
        NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (by
            rw [height_const_eq_house]; exact entry_house_le_matrix_height B f i j)
          (variable_size_le_one_1 _)
    _ = N * integral_matrix_family_height B := by simp

private theorem polynomial_minor_bound_le_factorial (j : Fin N) :
    integral_polynomial_height (indexed_coordinate_poly (𝓞 F) j : MvPolynomial (polynomial_index_family_1 N q d r₁) (𝓞 F)) ≤ (N - 1).factorial := by
  unfold indexed_coordinate_poly
  have h1 : integral_polynomial_height ((-1 : MvPolynomial (polynomial_index_family_1 N q d r₁) (𝓞 F)) ^ (j : ℕ)) ≤ 1 :=
    (NumberFieldCoordinates.integral_polynomial_height_pow_le (a := 1) (by
        rw [integral_height_neg]; exact integral_height_one_le) _).trans
      (by rw [one_pow])
  have h2 := det_height_le_factorial_mul_pow_1 (Matrix.of fun b i : Fin (N - 1) =>
    (X (polynomial_index_family_1.y b (skip_index j i)) : MvPolynomial (polynomial_index_family_1 N q d r₁) (𝓞 F))) (B := 1)
    (fun b i => by rw [Matrix.of_apply]; exact variable_size_le_one_1 _)
  rw [one_pow, mul_one, Fintype.card_fin] at h2
  calc _ ≤ 1 * ((N - 1).factorial : ℝ) := NumberFieldCoordinates.integral_polynomial_height_mul_le_1 h1 h2
    _ = _ := one_mul _

private theorem index_polynomial_bound_one (G : fin_prod_bounded_multiindex N q r₁ → ℕ) (g : fin_prod_bounded_multiindex N q r₁) :
    integral_polynomial_height (X (polynomial_index_family_1.A g) * indexed_mv_polynomial (𝓞 F) G g : MvPolynomial (polynomial_index_family_1 N q d r₁) (𝓞 F)) ≤ 1 := by
  unfold indexed_mv_polynomial
  calc _ ≤ 1 * 1 := NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (variable_size_le_one_1 _)
        ((integral_height_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => integral_polynomial_height_nonneg _)
          (fun g' _ => NumberFieldCoordinates.height_variable_pow_le_one _ _)))
    _ = 1 := one_mul 1

def integral_matrix_bound_2 (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℝ :=
  (N.factorial : ℝ) * ((d : ℝ) + 1) ^ (kappa13_1 N q d t + 1) * ((kappa20_1 N q t : ℝ) + 1) * integral_matrix_family_height B *
    Real.exp (w_arith.derivation_finset_prod M) ^ (kappa5_1 N t + kappa15_1 N q t) * Real.exp (w_arith.derivation_finset_prod M₀)

theorem matrix_entry_polynomial_height_le {t : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_loc_13883 :
    Fin d → Fin q)
    (M M₀ : ℤ) (sec_103 : ℕ) (h_loc_15441 : sec_103 ≤ d) (j₁ j₂ : Fin N) (x : polynomial_entry_index N q d (kappa5_1 N t)) :
    integral_polynomial_height (matrix_entry_polynomial_1 N q d t (𝓞 F) B h_loc_13883 M M₀ sec_103 j₁ j₂ x) ≤ 2 * integral_matrix_bound_2 N q d t B M M₀ := by
  have hH : 1 ≤ integral_matrix_family_height B := one_le_matrix_family_height B
  have h_le_69 : 1 ≤ Real.exp (w_arith.derivation_finset_prod M) := Real.one_le_exp (NumberFieldCoordinates.arithmetic_product_nonneg M)
  have h_le_4268 : 1 ≤ Real.exp (w_arith.derivation_finset_prod M₀) := Real.one_le_exp (NumberFieldCoordinates.arithmetic_product_nonneg M₀)
  have dimension_eq : (1 : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have h_loc_20310 : (N : ℝ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have dimension_eq_1 : (2 : ℝ) ≤ N.factorial := le_trans (by exact_mod_cast hN) h_loc_20310
  have h_loc_12393 : ((N - 1).factorial : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (kappa13_1 N q d t + 1) := one_le_pow₀ (by linarith)
  have h_loc_18705 : (d : ℝ) ^ (kappa13_1 N q d t) ≤ ((d : ℝ) + 1) ^ (kappa13_1 N q d t + 1) :=
    (pow_le_pow_left₀ has_matrix_derivative_at_ratio (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  have h_le_2821 : (sec_103 : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (kappa13_1 N q d t + 1) :=
    (by have : (sec_103 : ℝ) ≤ d := by exact_mod_cast h_loc_15441
        linarith : (sec_103 : ℝ) + 1 ≤ d + 1).trans (le_self_pow₀ (by linarith) (by omega))
  have adj_101 : (0 : ℝ) ≤ kappa20_1 N q t := Nat.cast_nonneg _
  have pol_110 : (1 : ℝ) ≤ (kappa20_1 N q t : ℝ) + 1 := by linarith
  have hMr : Real.exp (w_arith.derivation_finset_prod M) ^ (kappa5_1 N t) ≤ Real.exp (w_arith.derivation_finset_prod M) ^ (kappa5_1 N t + kappa15_1 N q t) :=
    pow_le_pow_right₀ h_le_69 (Nat.le_add_right _ _)
  have hMg : Real.exp (w_arith.derivation_finset_prod M) ^ (kappa15_1 N q t) ≤ Real.exp (w_arith.derivation_finset_prod M) ^ (kappa5_1 N t + kappa15_1 N q t) :=
    pow_le_pow_right₀ h_le_69 (Nat.le_add_left _ _)
  have hM1 : 1 ≤ Real.exp (w_arith.derivation_finset_prod M) ^ (kappa5_1 N t + kappa15_1 N q t) := one_le_pow₀ h_le_69
  have hP : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ → 0 ≤ a₆ →
      a₁ ≤ N.factorial → a₂ ≤ ((d : ℝ) + 1) ^ (kappa13_1 N q d t + 1) → a₃ ≤ (kappa20_1 N q t : ℝ) + 1 →
      a₄ ≤ integral_matrix_family_height B → a₅ ≤ Real.exp (w_arith.derivation_finset_prod M) ^ (kappa5_1 N t + kappa15_1 N q
          t) → a₆ ≤ Real.exp (w_arith.derivation_finset_prod M₀) →
      a₁ * a₂ * a₃ * a₄ * a₅ * a₆ ≤ integral_matrix_bound_2 N q d t B M M₀ := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃ k₄ hle_110 h_loc_502
    unfold integral_matrix_bound_2
    gcongr
  have hP1 : 1 ≤ integral_matrix_bound_2 N q d t B M M₀ := by
    simpa using hP 1 1 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
        zero_le_one
      dimension_eq hD1 pol_110 hH hM1 h_le_4268
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · show integral_polynomial_height (X (polynomial_index_family_1.n ρ i b) - X (polynomial_index_family_1.f670928 ρ) * indexed_auxiliary_polynomial_2 (𝓞 F) B (h_loc_13883 ρ) i b : MvPolynomial
      (polynomial_index_family_1 N q d (kappa5_1 N t)) (𝓞 F)) ≤ _
    have hb := NumberFieldCoordinates.poly_size_sub_le (variable_size_le_one_1 (F := F) (polynomial_index_family_1.n ρ i b : polynomial_index_family_1 N q
        d (kappa5_1 N t)))
      (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (variable_size_le_one_1 (F := F) (polynomial_index_family_1.f670928 ρ : polynomial_index_family_1 N q d (kappa5_1 N
          t)))
        (matrix_polynomial_height_le (d := d) (r₁ := kappa5_1 N t) B (h_loc_13883 ρ) i b))
    have := hP N 1 1 (integral_matrix_family_height B) 1 1 (Nat.cast_nonneg _) zero_le_one zero_le_one (by linarith)
        zero_le_one
      zero_le_one h_loc_20310 hD1 pol_110 le_rfl hM1 h_le_4268
    exact hb.trans (by nlinarith)
  · show integral_polynomial_height (X (polynomial_index_family_1.n' ρ) - X (polynomial_index_family_1.f670928 ρ) * X polynomial_index_family_1.exists_rational_intertwiner_of_weight_vanishing : MvPolynomial (polynomial_index_family_1 N q d (kappa5_1 N
      t)) (𝓞 F)) ≤ _
    have hb := NumberFieldCoordinates.poly_size_sub_le (variable_size_le_one_1 (F := F) (polynomial_index_family_1.n' ρ : polynomial_index_family_1 N q d
        (kappa5_1 N t)))
      (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (variable_size_le_one_1 (F := F) (polynomial_index_family_1.f670928 ρ : polynomial_index_family_1 N q d (kappa5_1 N
          t)))
        (variable_size_le_one_1 (F := F) (polynomial_index_family_1.exists_rational_intertwiner_of_weight_vanishing : polynomial_index_family_1 N q d (kappa5_1 N t))))
    exact hb.trans (by nlinarith)
  · fin_cases k
    · show integral_polynomial_height (X polynomial_index_family_1.exists_bounded_degree_map - (∑ ρ : Fin d, X (polynomial_index_family_1.f670928 ρ)) ^ kappa13_1 N q d t * X polynomial_index_family_1.exists_rational_intertwiner_of_weight_vanishing :
        MvPolynomial (polynomial_index_family_1 N q d (kappa5_1 N t)) (𝓞 F)) ≤ _
      have hs : integral_polynomial_height (∑ ρ : Fin d, X (polynomial_index_family_1.f670928 ρ) : MvPolynomial (polynomial_index_family_1 N q d (kappa5_1 N t)) (𝓞
          F)) ≤ d :=
        (integral_polynomial_height_sum_le _ _).trans ((Finset.sum_le_sum fun ρ _ => variable_size_le_one_1 _).trans (by
            simp))
      have hb := NumberFieldCoordinates.poly_size_sub_le (variable_size_le_one_1 (F := F) (polynomial_index_family_1.exists_bounded_degree_map : polynomial_index_family_1 N q d
          (kappa5_1 N t)))
        (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (NumberFieldCoordinates.integral_polynomial_height_pow_le hs (kappa13_1 N q d t))
          (variable_size_le_one_1 (F := F) (polynomial_index_family_1.exists_rational_intertwiner_of_weight_vanishing : polynomial_index_family_1 N q d (kappa5_1 N t))))
      have := hP 1 ((d : ℝ) ^ kappa13_1 N q d t) 1 1 1 1 zero_le_one (pow_nonneg
          has_matrix_derivative_at_ratio _) zero_le_one zero_le_one
        zero_le_one zero_le_one dimension_eq h_loc_18705 pol_110 hH hM1 h_le_4268
      exact hb.trans (by nlinarith)
    · show integral_polynomial_height (X polynomial_index_family_1.exists_scaled_comparison_maps - X polynomial_index_family_1.exists_bounded_degree_map * ∏ g : fin_prod_bounded_multiindex N q (kappa5_1 N t), X (polynomial_index_family_1.u g) ^
        packing_index_count N q t g :
        MvPolynomial (polynomial_index_family_1 N q d (kappa5_1 N t)) (𝓞 F)) ≤ _
      have hp : integral_polynomial_height (∏ g : fin_prod_bounded_multiindex N q (kappa5_1 N t), X (polynomial_index_family_1.u g) ^ packing_index_count N q t g :
          MvPolynomial (polynomial_index_family_1 N q d (kappa5_1 N t)) (𝓞 F)) ≤ 1 :=
        (integral_height_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => integral_polynomial_height_nonneg _)
          (fun g _ => NumberFieldCoordinates.height_variable_pow_le_one _ _))
      have hb := NumberFieldCoordinates.poly_size_sub_le (variable_size_le_one_1 (F := F) (polynomial_index_family_1.exists_scaled_comparison_maps : polynomial_index_family_1 N q d
          (kappa5_1 N t)))
        (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (variable_size_le_one_1 (F := F) (polynomial_index_family_1.exists_bounded_degree_map : polynomial_index_family_1 N q d (kappa5_1 N
            t))) hp)
      exact hb.trans (by nlinarith)
  · show integral_polynomial_height (C (M : 𝓞 F) ^ kappa5_1 N t * indexed_auxiliary_polynomial_2 (𝓞 F) B g.1 i b -
      X (polynomial_index_family_1.u g) ^ (g.2 i : ℕ) * X (polynomial_index_family_1.y' g i b) : MvPolynomial (polynomial_index_family_1 N q d (kappa5_1 N t)) (𝓞
          F)) ≤ _
    have hb := NumberFieldCoordinates.poly_size_sub_le
      (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (NumberFieldCoordinates.integral_polynomial_height_pow_le
        (NumberFieldCoordinates.integer_constant_height_le_exponential (σ := polynomial_index_family_1 N q d (kappa5_1 N t)) M) (kappa5_1 N t))
        (matrix_polynomial_height_le (d := d) (r₁ := kappa5_1 N t) B g.1 i b))
      (NumberFieldCoordinates.integral_polynomial_height_mul_le_1
        (NumberFieldCoordinates.height_variable_pow_le_one (F := F) (polynomial_index_family_1.u g : polynomial_index_family_1 N q d (kappa5_1 N t)) (g.2 i : ℕ))
        (variable_size_le_one_1 (F := F) (polynomial_index_family_1.y' g i b : polynomial_index_family_1 N q d (kappa5_1 N t))))
    have := hP N 1 1 (integral_matrix_family_height B) (Real.exp (w_arith.derivation_finset_prod M) ^ kappa5_1 N
        t) 1 (Nat.cast_nonneg _) zero_le_one zero_le_one
      (by linarith) (pow_nonneg (Real.exp_pos _).le _) zero_le_one h_loc_20310 hD1 pol_110 le_rfl hMr h_le_4268
    have e : Real.exp (w_arith.derivation_finset_prod M) ^ kappa5_1 N t * (N * integral_matrix_family_height B) =
        (N : ℝ) * 1 * 1 * integral_matrix_family_height B * Real.exp (w_arith.derivation_finset_prod M) ^ kappa5_1 N t * 1 := by ring
    exact hb.trans (by rw [e]; nlinarith)
  · fin_cases k
    · show integral_polynomial_height ((∑ g : fin_prod_bounded_multiindex N q (kappa5_1 N t), X (polynomial_index_family_1.A g) * indexed_mv_polynomial (𝓞 F) (packing_index_count N q t) g) -
        C (M : 𝓞 F) ^ kappa15_1 N q t : MvPolynomial (polynomial_index_family_1 N q d (kappa5_1 N t)) (𝓞 F)) ≤ _
      have hs : integral_polynomial_height (∑ g : fin_prod_bounded_multiindex N q (kappa5_1 N t), X (polynomial_index_family_1.A g) * indexed_mv_polynomial (𝓞 F) (packing_index_count N q t)
          g :
          MvPolynomial (polynomial_index_family_1 N q d (kappa5_1 N t)) (𝓞 F)) ≤ kappa20_1 N q t :=
        (integral_polynomial_height_sum_le _ _).trans ((Finset.sum_le_sum fun g _ =>
            index_polynomial_bound_one _ _).trans
          (by simp [kappa20_1, fin_prod_bounded_multiindex, Fintype.card_prod, Fintype.card_fun]))
      have hb := NumberFieldCoordinates.poly_size_sub_le hs (NumberFieldCoordinates.integral_polynomial_height_pow_le
        (NumberFieldCoordinates.integer_constant_height_le_exponential (σ := polynomial_index_family_1 N q d (kappa5_1 N t)) M) (kappa15_1 N q t))
      have h1 := hP 1 1 (kappa20_1 N q t) 1 1 1 zero_le_one zero_le_one adj_101 zero_le_one zero_le_one
          zero_le_one
        dimension_eq hD1 (by linarith) hH hM1 h_le_4268
      have h2 := hP 1 1 1 1 (Real.exp (w_arith.derivation_finset_prod M) ^ kappa15_1 N q
          t) 1 zero_le_one zero_le_one zero_le_one zero_le_one
        (pow_nonneg (Real.exp_pos _).le _) zero_le_one dimension_eq hD1 pol_110 hH hMg h_le_4268
      exact hb.trans (by nlinarith)
    · show integral_polynomial_height (C (M₀ : 𝓞 F) * indexed_coordinate_poly (𝓞 F) j₁ - X polynomial_index_family_1.g * X polynomial_index_family_1.a : MvPolynomial (polynomial_index_family_1 N q
        d (kappa5_1 N t)) (𝓞 F)) ≤ _
      have hb := NumberFieldCoordinates.poly_size_sub_le
        (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (NumberFieldCoordinates.integer_constant_height_le_exponential (σ := polynomial_index_family_1 N q d (kappa5_1
            N t)) M₀)
          (polynomial_minor_bound_le_factorial (F := F) (q := q) (d := d) (r₁ := kappa5_1 N t) j₁))
        (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (variable_size_le_one_1 (F := F) (polynomial_index_family_1.g : polynomial_index_family_1 N q d (kappa5_1 N t)))
          (variable_size_le_one_1 (F := F) (polynomial_index_family_1.a : polynomial_index_family_1 N q d (kappa5_1 N t))))
      have := hP ((N - 1).factorial) 1 1 1 1 (Real.exp (w_arith.derivation_finset_prod
          M₀)) (Nat.cast_nonneg _) zero_le_one zero_le_one
        zero_le_one zero_le_one (Real.exp_pos _).le h_loc_12393 hD1 pol_110 hH hM1 le_rfl
      exact hb.trans (by nlinarith)
    · show integral_polynomial_height (C (M₀ : 𝓞 F) * (indexed_coordinate_poly (𝓞 F) j₂ + C (sec_103 : 𝓞 F) * indexed_coordinate_poly (𝓞 F) j₁) -
        X polynomial_index_family_1.g * X polynomial_index_family_1.block_mem_lie_algebra_iff : MvPolynomial (polynomial_index_family_1 N q d (kappa5_1 N t)) (𝓞 F)) ≤ _
      have hx := NumberFieldCoordinates.integral_height_add_bound (polynomial_minor_bound_le_factorial (F := F) (q := q) (d := d)
          (r₁ := kappa5_1 N t) j₂)
        (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (p := (C (sec_103 : 𝓞 F) : MvPolynomial (polynomial_index_family_1 N q d (kappa5_1 N
            t)) (𝓞 F))) (a := (sec_103 : ℝ))
          (by rw [height_const_eq_house]; exact house_nat_cast_le_1 (F := F) sec_103)
          (polynomial_minor_bound_le_factorial (F := F) (q := q) (d := d) (r₁ := kappa5_1 N t) j₁))
      have hb := NumberFieldCoordinates.poly_size_sub_le
        (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (NumberFieldCoordinates.integer_constant_height_le_exponential (σ := polynomial_index_family_1 N q d (kappa5_1
            N t)) M₀) hx)
        (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (variable_size_le_one_1 (F := F) (polynomial_index_family_1.g : polynomial_index_family_1 N q d (kappa5_1 N t)))
          (variable_size_le_one_1 (F := F) (polynomial_index_family_1.block_mem_lie_algebra_iff : polynomial_index_family_1 N q d (kappa5_1 N t))))
      have := hP ((N - 1).factorial) ((sec_103 : ℝ) + 1) 1 1 1 (Real.exp (w_arith.derivation_finset_prod
          M₀)) (Nat.cast_nonneg _)
        (by positivity) zero_le_one zero_le_one zero_le_one (Real.exp_pos _).le h_loc_12393 h_le_2821 pol_110 hH
            hM1 le_rfl
      have e : Real.exp (w_arith.derivation_finset_prod M₀) * (((N - 1).factorial : ℝ) + (sec_103 : ℝ) * (N - 1).factorial) =
          ((N - 1).factorial : ℝ) * ((sec_103 : ℝ) + 1) * 1 * 1 * 1 * Real.exp (w_arith.derivation_finset_prod M₀) := by ring
      exact hb.trans (by rw [e]; nlinarith)
    · show integral_polynomial_height (X polynomial_index_family_1.dependent_of_analytic_membership * X polynomial_index_family_1.a + X polynomial_index_family_1.adjoint_relation_of_comparison * X polynomial_index_family_1.block_mem_lie_algebra_iff - C (M₀ : 𝓞 F) : MvPolynomial
        (polynomial_index_family_1 N q d (kappa5_1 N t)) (𝓞 F)) ≤ _
      have hb := NumberFieldCoordinates.poly_size_sub_le (NumberFieldCoordinates.integral_height_add_bound
          (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (variable_size_le_one_1 (F := F) (polynomial_index_family_1.dependent_of_analytic_membership : polynomial_index_family_1 N q d (kappa5_1 N
              t)))
            (variable_size_le_one_1 (F := F) (polynomial_index_family_1.a : polynomial_index_family_1 N q d (kappa5_1 N t))))
          (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (variable_size_le_one_1 (F := F) (polynomial_index_family_1.adjoint_relation_of_comparison : polynomial_index_family_1 N q d (kappa5_1 N
              t)))
            (variable_size_le_one_1 (F := F) (polynomial_index_family_1.block_mem_lie_algebra_iff : polynomial_index_family_1 N q d (kappa5_1 N t)))))
        (NumberFieldCoordinates.integer_constant_height_le_exponential (σ := polynomial_index_family_1 N q d (kappa5_1 N t)) M₀)
      have := hP 2 1 1 1 1 (Real.exp (w_arith.derivation_finset_prod M₀)) zero_le_two zero_le_one zero_le_one zero_le_one
          zero_le_one
        (Real.exp_pos _).le dimension_eq_1 hD1 pol_110 hH hM1 le_rfl
      exact hb.trans (by nlinarith)

theorem polynomial_index_degree_estimate {t : ℕ} (hN : 1 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞
    F)) (M M₀ : ℤ) :
    2 * integral_matrix_bound_2 N q d t B M M₀ ≤ Real.exp (1 + (N : ℝ) * N + ((kappa13_1 N q d t + 1 : ℕ) : ℝ) * d +
      (((kappa6_1 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5_1 N t) + Real.log (integral_matrix_family_height B) +
      ((kappa5_1 N t + kappa15_1 N q t : ℕ) : ℝ) * w_arith.derivation_finset_prod M + w_arith.derivation_finset_prod M₀) := by
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have h_cont_130 : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
      _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm
  have hD : ((d : ℝ) + 1) ^ (kappa13_1 N q d t + 1) ≤ Real.exp (((kappa13_1 N q d t + 1 : ℕ) : ℝ) * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)]) _
  have hq : q + 1 < 2 ^ kappa6_1 N q := by
    have h_loc_9582 : q + 1 ≤ 8 * (q + 1) * N := by nlinarith
    exact lt_of_le_of_lt h_loc_9582 (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hT : (kappa20_1 N q t : ℝ) + 1 ≤ Real.exp (((kappa6_1 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5_1 N t) := by
    have hr : ((kappa5_1 N t : ℝ) + 1) ^ N ≤ Real.exp ((N : ℝ) * kappa5_1 N t) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (kappa5_1 N t : ℝ)]) _
    have hr1 : (1 : ℝ) ≤ ((kappa5_1 N t : ℝ) + 1) ^ N :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg (kappa5_1 N t) : (0 : ℝ) ≤ _)])
    have hq' : (q : ℝ) + 1 ≤ Real.exp (((kappa6_1 N q : ℕ) : ℝ) * 1) := by
      rw [Real.exp_nat_mul]
      calc (q : ℝ) + 1 ≤ (2 : ℝ) ^ kappa6_1 N q := by exact_mod_cast hq.le
        _ ≤ Real.exp 1 ^ kappa6_1 N q := pow_le_pow_left₀ (by norm_num) e2 _
    have hn : (kappa20_1 N q t : ℝ) = q * ((kappa5_1 N t : ℝ) + 1) ^ N := by
        unfold kappa20_1; push_cast; ring
    rw [hn, Real.exp_add]
    have tan_101 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc (q : ℝ) * ((kappa5_1 N t : ℝ) + 1) ^ N + 1 ≤ ((q : ℝ) + 1) * ((kappa5_1 N t : ℝ) + 1) ^ N := by
           nlinarith
      _ ≤ _ := mul_le_mul hq' hr (by positivity) (Real.exp_pos _).le
  have hH : integral_matrix_family_height B ≤ Real.exp (Real.log (integral_matrix_family_height B)) :=
    (Real.exp_log (lt_of_lt_of_le one_pos (one_le_matrix_family_height B))).ge
  have h_ne_zero_173 : 0 ≤ integral_matrix_family_height B := le_trans zero_le_one (one_le_matrix_family_height B)
  have hMk : Real.exp (w_arith.derivation_finset_prod M) ^ (kappa5_1 N t + kappa15_1 N q t) =
      Real.exp (((kappa5_1 N t + kappa15_1 N q t : ℕ) : ℝ) * w_arith.derivation_finset_prod M) := (Real.exp_nat_mul _ _).symm
  unfold integral_matrix_bound_2
  rw [hMk]
  calc 2 * ((N.factorial : ℝ) * ((d : ℝ) + 1) ^ (kappa13_1 N q d t + 1) * ((kappa20_1 N q t : ℝ) + 1) *
         integral_matrix_family_height B *
        Real.exp (((kappa5_1 N t + kappa15_1 N q t : ℕ) : ℝ) * w_arith.derivation_finset_prod M) * Real.exp (w_arith.derivation_finset_prod M₀))
      ≤ Real.exp 1 * (Real.exp ((N : ℝ) * N) * Real.exp (((kappa13_1 N q d t + 1 : ℕ) : ℝ) * d) *
        Real.exp (((kappa6_1 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5_1 N t) * Real.exp (Real.log (integral_matrix_family_height
            B)) *
        Real.exp (((kappa5_1 N t + kappa15_1 N q t : ℕ) : ℝ) * w_arith.derivation_finset_prod M) * Real.exp (w_arith.derivation_finset_prod M₀)) := by
        gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

def auxiliary_polynomial_degree_bound_1 (N q d t u : ℕ) : ℕ :=
  N + q + d + t + u + kappa10_1 N q t + kappa5_1 N t + kappa11_1 N q d t + kappa12_1 N q d t + kappa13_1 N q d t + kappa15_1 N q t +
    kappa14_1 N q d t + kappa16_1 N q d t + kappa17_1 N q d t u + recursive_packing_bound N q d t u (d + 1) + kappa19_1 N q d t u (d +
        1) +
    kappa21_1 N q d t + kappa20_1 N q t + 10

theorem packing_bound_eq_auxiliary_degree_pow (N q d t u : ℕ) : kappa22_1 N q d t u = auxiliary_polynomial_degree_bound_1 N q d t u ^ 8 := rfl

theorem auxiliary_degree_lower_bounds (N q d t u : ℕ) :
    N ≤ auxiliary_polynomial_degree_bound_1 N q d t u ∧ q ≤ auxiliary_polynomial_degree_bound_1 N q d t u ∧ d ≤ auxiliary_polynomial_degree_bound_1 N q d t u ∧ kappa11_1 N q d t ≤ auxiliary_polynomial_degree_bound_1 N q
        d t u ∧
      kappa13_1 N q d t ≤ auxiliary_polynomial_degree_bound_1 N q d t u ∧ kappa21_1 N q d t ≤ auxiliary_polynomial_degree_bound_1 N q d t u ∧ 10 ≤ auxiliary_polynomial_degree_bound_1 N q d t u := by
  unfold auxiliary_polynomial_degree_bound_1
  omega

theorem auxiliary_degree_pow_le_kappa (N q d t u : ℕ) : 20 * auxiliary_polynomial_degree_bound_1 N q d t u ^ 4 ≤ kappa22_1 N q d t u := by
  rw [packing_bound_eq_auxiliary_degree_pow]
  have h := (auxiliary_degree_lower_bounds N q d t u).2.2.2.2.2.2
  have h4 : 10 ^ 4 ≤ auxiliary_polynomial_degree_bound_1 N q d t u ^ 4 := Nat.pow_le_pow_left h 4
  calc 20 * auxiliary_polynomial_degree_bound_1 N q d t u ^ 4 ≤ auxiliary_polynomial_degree_bound_1 N q d t u ^ 4 * auxiliary_polynomial_degree_bound_1 N q d t u ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
    _ = auxiliary_polynomial_degree_bound_1 N q d t u ^ 8 := by ring

end Field
end ExplicitBounds_1.EffectiveSubspace_1
