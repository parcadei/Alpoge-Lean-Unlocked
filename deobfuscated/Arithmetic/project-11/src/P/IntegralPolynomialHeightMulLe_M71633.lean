import P.Kappa26_M04381
import P.IntegerInvariantNonneg_M52899

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField w_arith MvPolynomial NumberFieldCoordinates

section Field
variable {F : Type} [Field F] [NumberField F]

namespace NumberFieldCoordinates
variable {σ : Type}

theorem integral_polynomial_height_mul_le_1 {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : integral_polynomial_height p ≤ a)
    (hq : integral_polynomial_height q ≤ b) : integral_polynomial_height (p * q) ≤ a * b :=
  (integral_height_mul_le p q).trans (mul_le_mul hp hq (integral_polynomial_height_nonneg q)
      ((integral_polynomial_height_nonneg p).trans hp))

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

theorem integer_constant_height_le_exponential (M : ℤ) : integral_polynomial_height (C (M : 𝓞 F) : MvPolynomial σ (𝓞 F)) ≤
    Real.exp (w_arith.derivation_finset_prod M) := by
  rw [height_const_eq_house]
  exact house_int_le_exp M

end NumberFieldCoordinates

theorem entry_house_le_matrix_height {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i j : Fin N) :
    house ((B f i j : 𝓞 F) : F) ≤ integral_matrix_family_height B := by
  unfold integral_matrix_family_height
  refine le_max_of_le_right ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove f
    (le_ciSup_of_le (Set.finite_range _).bddAbove i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Set.finite_range _).bddAbove j))

theorem one_le_matrix_family_height {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : 1 ≤ integral_matrix_family_height B :=
  le_max_left _ _

variable {N q d : ℕ}

private theorem auxiliary_height_le_mul_matrix_height (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i : Fin N) (b : Fin (N - 1)) :
    integral_polynomial_height (auxiliary_matrix_polynomial (𝓞 F) B f i b : MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F)) ≤ N * integral_matrix_family_height B := by
  unfold auxiliary_matrix_polynomial
  refine (integral_polynomial_height_sum_le _ _).trans ?_
  calc ∑ j : Fin N, integral_polynomial_height (C (B f i j) * X (auxiliary_variable_index_1.y b j) : MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F))
      ≤ ∑ _j : Fin N, integral_matrix_family_height B * 1 := Finset.sum_le_sum fun j _ =>
        NumberFieldCoordinates.integral_polynomial_height_mul_le_1
            (by rw [height_const_eq_house]; exact entry_house_le_matrix_height B f i j)
          (variable_size_le_one_1 _)
    _ = N * integral_matrix_family_height B := by simp

private theorem coordinate_polynomial_height_le (j : Fin N) :
    integral_polynomial_height (signed_maximal_minor_polynomial (𝓞 F) j : MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F)) ≤ (N - 1).factorial := by
  unfold signed_maximal_minor_polynomial
  have h1 : integral_polynomial_height ((-1 : MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F)) ^ (j : ℕ)) ≤ 1 :=
    (NumberFieldCoordinates.integral_polynomial_height_pow_le (a := 1)
        (by rw [integral_height_neg]; exact integral_height_one_le) _).trans
      (by rw [one_pow])
  have h2 := det_height_le_factorial_mul_pow_1 (Matrix.of fun b i : Fin (N - 1) =>
    (X (auxiliary_variable_index_1.y b (skip_index j i)) : MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F))) (B := 1)
    (fun b i => by rw [Matrix.of_apply]; exact variable_size_le_one_1 _)
  rw [one_pow, mul_one, Fintype.card_fin] at h2
  calc _ ≤ 1 * ((N - 1).factorial : ℝ) := NumberFieldCoordinates.integral_polynomial_height_mul_le_1 h1 h2
    _ = _ := one_mul _

private theorem auxiliary_degree_le_one (G : ℕ) (s : Finset (Fin q)) :
    integral_polynomial_height (∏ f ∈ s, auxiliary_variable_polynomial_1 (𝓞 F) G f : MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F)) ≤ 1 :=
  (integral_height_prod_le _ _).trans <| Finset.prod_le_one₀ (fun _ _ => integral_polynomial_height_nonneg _) fun _ _ =>
    (integral_height_prod_le _ _).trans <| Finset.prod_le_one₀ (fun _ _ => integral_polynomial_height_nonneg _) fun _ _ =>
      NumberFieldCoordinates.height_variable_pow_le_one _ _

private theorem auxiliary_polynomial_degree_le_one (G : ℕ) (g : Fin q) :
    integral_polynomial_height (X (auxiliary_variable_index_1.A g) * auxiliary_variable_polynomial (𝓞 F) G g : MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F)) ≤ 1 :=
  (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (variable_size_le_one_1 _) (auxiliary_degree_le_one G _)).trans_eq
      (one_mul 1)

def integral_matrix_family_height_bound (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℝ :=
  (N.factorial : ℝ) * ((d : ℝ) + 1) ^ (lie_derivation_defects N q d t + 1) * ((packing_scale N q t : ℝ) + 1) * integral_matrix_family_height B *
    Real.exp (w_arith.derivation_finset_prod M) ^ (lie_representation_prod N q t + pairing_count N q t) * Real.exp (w_arith.derivation_finset_prod M₀)

theorem auxiliary_entry_height_le {t : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (h_loc_13883 : Fin d → Fin q)
    (M M₀ : ℤ) (sec_103 : ℕ) (h_loc_15441 : sec_103 ≤ d) (j₁ j₂ : Fin N) (x : polynomial_block_index_type N q d) :
    integral_polynomial_height (auxiliary_matrix_entry_polynomial N q d t (𝓞 F) B h_loc_13883 M M₀ sec_103 j₁ j₂ x) ≤ 2 * integral_matrix_family_height_bound N q d t B M M₀ := by
  have hH : 1 ≤ integral_matrix_family_height B := one_le_matrix_family_height B
  have h_le_69 : 1 ≤ Real.exp (w_arith.derivation_finset_prod M) := Real.one_le_exp (EffectiveSubspace_1.NumberFieldCoordinates.arithmetic_product_nonneg M)
  have h_le_4268 : 1 ≤ Real.exp (w_arith.derivation_finset_prod M₀) := Real.one_le_exp (EffectiveSubspace_1.NumberFieldCoordinates.arithmetic_product_nonneg M₀)
  have dimension_eq : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have h_loc_20310 : (N : ℝ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have dimension_eq_1 : (2 : ℝ) ≤ N.factorial := le_trans (by exact_mod_cast hN) h_loc_20310
  have h_loc_12393 : ((N - 1).factorial : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (lie_derivation_defects N q d t + 1) := one_le_pow₀ (by linarith)
  have h_loc_18705 : (d : ℝ) ^ (lie_derivation_defects N q d t) ≤ ((d : ℝ) + 1) ^ (lie_derivation_defects N q d t + 1) :=
    (pow_le_pow_left₀ has_matrix_derivative_at_ratio (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  have h_le_2821 : (sec_103 : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (lie_derivation_defects N q d t + 1) :=
    (by have : (sec_103 : ℝ) ≤ d := by exact_mod_cast h_loc_15441
        linarith : (sec_103 : ℝ) + 1 ≤ d + 1).trans (le_self_pow₀ (by linarith) (by omega))
  have h_loc_17165 : q ≤ packing_scale N q t := Nat.le_mul_of_pos_right q (by omega)
  have adj_101 : (0 : ℝ) ≤ packing_scale N q t := Nat.cast_nonneg _
  have pol_110 : (1 : ℝ) ≤ (packing_scale N q t : ℝ) + 1 := by linarith
  have hMr : Real.exp (w_arith.derivation_finset_prod M) ^ (lie_representation_prod N q t) ≤ Real.exp (w_arith.derivation_finset_prod M) ^ (lie_representation_prod N q t + pairing_count N q t) :=
    pow_le_pow_right₀ h_le_69 (Nat.le_add_right _ _)
  have hMg : Real.exp (w_arith.derivation_finset_prod M) ^ (pairing_count N q t) ≤ Real.exp (w_arith.derivation_finset_prod M) ^ (lie_representation_prod N q t + pairing_count N q t) :=
    pow_le_pow_right₀ h_le_69 (Nat.le_add_left _ _)
  have hM1 : 1 ≤ Real.exp (w_arith.derivation_finset_prod M) ^ (lie_representation_prod N q t + pairing_count N q t) := one_le_pow₀ h_le_69
  have hP : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ → 0 ≤ a₆ →
      a₁ ≤ N.factorial → a₂ ≤ ((d : ℝ) + 1) ^ (lie_derivation_defects N q d t + 1) → a₃ ≤ (packing_scale N q t : ℝ) + 1 →
      a₄ ≤ integral_matrix_family_height B → a₅ ≤ Real.exp (w_arith.derivation_finset_prod M) ^ (lie_representation_prod N q t + pairing_count N q t) → a₆ ≤
          Real.exp (w_arith.derivation_finset_prod M₀) →
      a₁ * a₂ * a₃ * a₄ * a₅ * a₆ ≤ integral_matrix_family_height_bound N q d t B M M₀ := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃ k₄ hle_110 h_loc_502
    unfold integral_matrix_family_height_bound
    gcongr
  have hP1 : 1 ≤ integral_matrix_family_height_bound N q d t B M M₀ := by
    simpa using hP 1 1 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
        zero_le_one
      dimension_eq hD1 pol_110 hH hM1 h_le_4268
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · show integral_polynomial_height (X (auxiliary_variable_index_1.n ρ i b) - X (auxiliary_variable_index_1.f670928 ρ) * auxiliary_matrix_polynomial (𝓞 F) B (h_loc_13883 ρ) i b :
        MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F)) ≤ _
    have hb := NumberFieldCoordinates.poly_size_sub_le (variable_size_le_one_1 (F := F) (auxiliary_variable_index_1.n ρ i b : auxiliary_variable_index_1 N q d))
      (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (variable_size_le_one_1 (F := F) (auxiliary_variable_index_1.f670928 ρ : auxiliary_variable_index_1 N q d))
        (auxiliary_height_le_mul_matrix_height (d := d) B (h_loc_13883 ρ) i b))
    have := hP N 1 1 (integral_matrix_family_height B) 1 1 (Nat.cast_nonneg _) zero_le_one zero_le_one
        (by linarith) zero_le_one
      zero_le_one h_loc_20310 hD1 pol_110 le_rfl hM1 h_le_4268
    exact hb.trans (by nlinarith)
  · show integral_polynomial_height (X (auxiliary_variable_index_1.n' ρ) - X (auxiliary_variable_index_1.f670928 ρ) * X auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing : MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F)) ≤ _
    have hb := NumberFieldCoordinates.poly_size_sub_le (variable_size_le_one_1 (F := F) (auxiliary_variable_index_1.n' ρ : auxiliary_variable_index_1 N q d))
      (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (variable_size_le_one_1 (F := F) (auxiliary_variable_index_1.f670928 ρ : auxiliary_variable_index_1 N q d))
        (variable_size_le_one_1 (F := F) (auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing : auxiliary_variable_index_1 N q d)))
    exact hb.trans (by nlinarith)
  · fin_cases k
    · show integral_polynomial_height (X auxiliary_variable_index_1.exists_bounded_degree_map - (∑ ρ : Fin d, X (auxiliary_variable_index_1.f670928 ρ)) ^ lie_derivation_defects N q d t * X auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing :
          MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F)) ≤ _
      have hs : integral_polynomial_height (∑ ρ : Fin d, X (auxiliary_variable_index_1.f670928 ρ) : MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F)) ≤ d :=
        (integral_polynomial_height_sum_le _ _).trans ((Finset.sum_le_sum fun ρ _ => variable_size_le_one_1 _).trans
            (by simp))
      have hb := NumberFieldCoordinates.poly_size_sub_le (variable_size_le_one_1 (F := F) (auxiliary_variable_index_1.exists_bounded_degree_map : auxiliary_variable_index_1 N q d))
        (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (NumberFieldCoordinates.integral_polynomial_height_pow_le hs (lie_derivation_defects N q d t))
          (variable_size_le_one_1 (F := F) (auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing : auxiliary_variable_index_1 N q d)))
      have := hP 1 ((d : ℝ) ^ lie_derivation_defects N q d t) 1 1 1 1 zero_le_one
          (pow_nonneg has_matrix_derivative_at_ratio _) zero_le_one zero_le_one
        zero_le_one zero_le_one dimension_eq h_loc_18705 pol_110 hH hM1 h_le_4268
      exact hb.trans (by nlinarith)
    · show integral_polynomial_height (X auxiliary_variable_index_1.exists_scaled_comparison_maps - X auxiliary_variable_index_1.exists_bounded_degree_map * ∏ f : Fin q, auxiliary_variable_polynomial_1 (𝓞 F) (fueter_polya_count N q t) f :
        MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F)) ≤ _
      have hp := auxiliary_degree_le_one (F := F) (N := N) (q := q) (d := d) (fueter_polya_count N q t) Finset.univ
      have hb := NumberFieldCoordinates.poly_size_sub_le (variable_size_le_one_1 (F := F) (auxiliary_variable_index_1.exists_scaled_comparison_maps : auxiliary_variable_index_1 N q d))
        (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (variable_size_le_one_1 (F := F) (auxiliary_variable_index_1.exists_bounded_degree_map : auxiliary_variable_index_1 N q d)) hp)
      exact hb.trans (by nlinarith)
  · show integral_polynomial_height (C (M : 𝓞 F) ^ lie_representation_prod N q t * auxiliary_matrix_polynomial (𝓞 F) B g i b -
      X (auxiliary_variable_index_1.u g i) ^ lie_representation_prod N q t * X (auxiliary_variable_index_1.y' g i b) : MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F)) ≤ _
    have hb := NumberFieldCoordinates.poly_size_sub_le
      (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (NumberFieldCoordinates.integral_polynomial_height_pow_le
        (NumberFieldCoordinates.integer_constant_height_le_exponential (σ := auxiliary_variable_index_1 N q d) M) (lie_representation_prod N q t))
        (auxiliary_height_le_mul_matrix_height (d := d) B g i b))
      (NumberFieldCoordinates.integral_polynomial_height_mul_le_1
        (NumberFieldCoordinates.height_variable_pow_le_one (F := F) (auxiliary_variable_index_1.u g i : auxiliary_variable_index_1 N q d) (lie_representation_prod N q t))
        (variable_size_le_one_1 (F := F) (auxiliary_variable_index_1.y' g i b : auxiliary_variable_index_1 N q d)))
    have := hP N 1 1 (integral_matrix_family_height B) (Real.exp (w_arith.derivation_finset_prod M) ^ lie_representation_prod N q t) 1
        (Nat.cast_nonneg _) zero_le_one zero_le_one
      (by linarith) (pow_nonneg (Real.exp_pos _).le _) zero_le_one h_loc_20310 hD1 pol_110 le_rfl hMr h_le_4268
    have e : Real.exp (w_arith.derivation_finset_prod M) ^ lie_representation_prod N q t * (N * integral_matrix_family_height B) =
        (N : ℝ) * 1 * 1 * integral_matrix_family_height B * Real.exp (w_arith.derivation_finset_prod M) ^ lie_representation_prod N q t * 1 := by ring
    exact hb.trans (by rw [e]; nlinarith)
  · fin_cases k
    · show integral_polynomial_height ((∑ g : Fin q, X (auxiliary_variable_index_1.A g) * auxiliary_variable_polynomial (𝓞 F) (fueter_polya_count N q t) g) -
        C (M : 𝓞 F) ^ pairing_count N q t : MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F)) ≤ _
      have hs : integral_polynomial_height (∑ g : Fin q, X (auxiliary_variable_index_1.A g) * auxiliary_variable_polynomial (𝓞 F) (fueter_polya_count N q t) g :
          MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F)) ≤ packing_scale N q t :=
        (integral_polynomial_height_sum_le _ _).trans ((Finset.sum_le_sum fun g _ =>
            auxiliary_polynomial_degree_le_one _ _).trans
          (by simpa using h_loc_17165))
      have hb := NumberFieldCoordinates.poly_size_sub_le hs (NumberFieldCoordinates.integral_polynomial_height_pow_le
        (NumberFieldCoordinates.integer_constant_height_le_exponential (σ := auxiliary_variable_index_1 N q d) M) (pairing_count N q t))
      have h1 := hP 1 1 (packing_scale N q t) 1 1 1 zero_le_one zero_le_one adj_101 zero_le_one zero_le_one
          zero_le_one
        dimension_eq hD1 (by linarith) hH hM1 h_le_4268
      have h2 := hP 1 1 1 1 (Real.exp (w_arith.derivation_finset_prod M) ^ pairing_count N q t) 1 zero_le_one zero_le_one zero_le_one
          zero_le_one
        (pow_nonneg (Real.exp_pos _).le _) zero_le_one dimension_eq hD1 pol_110 hH hMg h_le_4268
      exact hb.trans (by nlinarith)
    · show integral_polynomial_height (C (M₀ : 𝓞 F) * signed_maximal_minor_polynomial (𝓞 F) j₁ - X auxiliary_variable_index_1.g * X auxiliary_variable_index_1.a :
          MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F)) ≤ _
      have hb := NumberFieldCoordinates.poly_size_sub_le
        (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (NumberFieldCoordinates.integer_constant_height_le_exponential (σ := auxiliary_variable_index_1 N q d) M₀)
          (coordinate_polynomial_height_le (F := F) (q := q) (d := d) j₁))
        (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (variable_size_le_one_1 (F := F) (auxiliary_variable_index_1.g : auxiliary_variable_index_1 N q d))
          (variable_size_le_one_1 (F := F) (auxiliary_variable_index_1.a : auxiliary_variable_index_1 N q d)))
      have := hP ((N - 1).factorial) 1 1 1 1 (Real.exp (w_arith.derivation_finset_prod M₀))
          (Nat.cast_nonneg _) zero_le_one zero_le_one
        zero_le_one zero_le_one (Real.exp_pos _).le h_loc_12393 hD1 pol_110 hH hM1 le_rfl
      exact hb.trans (by nlinarith)
    · show integral_polynomial_height (C (M₀ : 𝓞 F) * (signed_maximal_minor_polynomial (𝓞 F) j₂ + C (sec_103 : 𝓞 F) * signed_maximal_minor_polynomial (𝓞 F) j₁) -
        X auxiliary_variable_index_1.g * X auxiliary_variable_index_1.block_mem_lie_algebra_iff : MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F)) ≤ _
      have hx := NumberFieldCoordinates.integral_height_add_bound (coordinate_polynomial_height_le (F := F) (q := q) (d := d)
          j₂)
        (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (p := (C (sec_103 : 𝓞 F) : MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F)))
            (a := (sec_103 : ℝ))
          (by rw [height_const_eq_house]; exact house_nat_cast_le_1 (F := F) sec_103)
          (coordinate_polynomial_height_le (F := F) (q := q) (d := d) j₁))
      have hb := NumberFieldCoordinates.poly_size_sub_le
        (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (NumberFieldCoordinates.integer_constant_height_le_exponential (σ := auxiliary_variable_index_1 N q d) M₀) hx)
        (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (variable_size_le_one_1 (F := F) (auxiliary_variable_index_1.g : auxiliary_variable_index_1 N q d))
          (variable_size_le_one_1 (F := F) (auxiliary_variable_index_1.block_mem_lie_algebra_iff : auxiliary_variable_index_1 N q d)))
      have := hP ((N - 1).factorial) ((sec_103 : ℝ) + 1) 1 1 1 (Real.exp (w_arith.derivation_finset_prod M₀))
          (Nat.cast_nonneg _)
        (by positivity) zero_le_one zero_le_one zero_le_one
              (Real.exp_pos _).le h_loc_12393 h_le_2821 pol_110 hH hM1 le_rfl
      have e : Real.exp (w_arith.derivation_finset_prod M₀) * (((N - 1).factorial : ℝ) + (sec_103 : ℝ) * (N - 1).factorial) =
          ((N - 1).factorial : ℝ) * ((sec_103 : ℝ) + 1) * 1 * 1 * 1 * Real.exp (w_arith.derivation_finset_prod M₀) := by ring
      exact hb.trans (by rw [e]; nlinarith)
    · show integral_polynomial_height (X auxiliary_variable_index_1.dependent_of_analytic_membership * X auxiliary_variable_index_1.a + X auxiliary_variable_index_1.adjoint_relation_of_comparison * X auxiliary_variable_index_1.block_mem_lie_algebra_iff - C (M₀ : 𝓞 F) :
          MvPolynomial (auxiliary_variable_index_1 N q d) (𝓞 F)) ≤ _
      have hb := NumberFieldCoordinates.poly_size_sub_le (NumberFieldCoordinates.integral_height_add_bound
          (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (variable_size_le_one_1 (F := F) (auxiliary_variable_index_1.dependent_of_analytic_membership : auxiliary_variable_index_1 N q d))
            (variable_size_le_one_1 (F := F) (auxiliary_variable_index_1.a : auxiliary_variable_index_1 N q d)))
          (NumberFieldCoordinates.integral_polynomial_height_mul_le_1 (variable_size_le_one_1 (F := F) (auxiliary_variable_index_1.adjoint_relation_of_comparison : auxiliary_variable_index_1 N q d))
            (variable_size_le_one_1 (F := F) (auxiliary_variable_index_1.block_mem_lie_algebra_iff : auxiliary_variable_index_1 N q d))))
        (NumberFieldCoordinates.integer_constant_height_le_exponential (σ := auxiliary_variable_index_1 N q d) M₀)
      have := hP 2 1 1 1 1 (Real.exp (w_arith.derivation_finset_prod M₀)) zero_le_two zero_le_one zero_le_one zero_le_one
          zero_le_one
        (Real.exp_pos _).le dimension_eq_1 hD1 pol_110 hH hM1 le_rfl
      exact hb.trans (by nlinarith)

theorem representation_defect_bound {t : ℕ} (hN : 1 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) :
    2 * integral_matrix_family_height_bound N q d t B M M₀ ≤ Real.exp (1 + (N : ℝ) * N + ((lie_derivation_defects N q d t + 1 : ℕ) : ℝ) * d +
      (((kappa6_1 N q : ℕ) : ℝ) * 1 + (N : ℝ) * lie_representation_prod N q t) + Real.log (integral_matrix_family_height B) +
      ((lie_representation_prod N q t + pairing_count N q t : ℕ) : ℝ) * w_arith.derivation_finset_prod M + w_arith.derivation_finset_prod M₀) := by
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have h_cont_130 : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
      _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm
  have hD : ((d : ℝ) + 1) ^ (lie_derivation_defects N q d t + 1) ≤ Real.exp (((lie_derivation_defects N q d t + 1 : ℕ) : ℝ) * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)]) _
  have hT : (packing_scale N q t : ℝ) + 1 ≤ Real.exp (((kappa6_1 N q : ℕ) : ℝ) * 1 + (N : ℝ) * lie_representation_prod N q t) := by
    have hq : packing_scale N q t + 1 ≤ 2 ^ kappa6_1 N q :=
      lt_of_le_of_lt (Nat.mul_le_mul_right N (by omega)) (Nat.lt_pow_succ_log_self (by norm_num) _)
    refine le_trans ?_ (Real.exp_le_exp.2 (le_add_of_nonneg_right (by positivity)))
    rw [Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast hq) (pow_le_pow_left₀ (by norm_num) e2 _)
  have hH : integral_matrix_family_height B ≤ Real.exp (Real.log (integral_matrix_family_height B)) :=
    (Real.exp_log (lt_of_lt_of_le one_pos (one_le_matrix_family_height B))).ge
  have h_ne_zero_173 : 0 ≤ integral_matrix_family_height B := le_trans zero_le_one (one_le_matrix_family_height B)
  have hMk : Real.exp (w_arith.derivation_finset_prod M) ^ (lie_representation_prod N q t + pairing_count N q t) =
      Real.exp (((lie_representation_prod N q t + pairing_count N q t : ℕ) : ℝ) * w_arith.derivation_finset_prod M) := (Real.exp_nat_mul _ _).symm
  unfold integral_matrix_family_height_bound
  rw [hMk]
  calc 2 * ((N.factorial : ℝ) * ((d : ℝ) + 1) ^ (lie_derivation_defects N q d t + 1) * ((packing_scale N q t : ℝ) +
        1) * integral_matrix_family_height B *
        Real.exp (((lie_representation_prod N q t + pairing_count N q t : ℕ) : ℝ) * w_arith.derivation_finset_prod M) * Real.exp (w_arith.derivation_finset_prod M₀))
      ≤ Real.exp 1 * (Real.exp ((N : ℝ) * N) * Real.exp (((lie_derivation_defects N q d t + 1 : ℕ) : ℝ) * d) *
        Real.exp (((kappa6_1 N q : ℕ) : ℝ) * 1 + (N : ℝ) * lie_representation_prod N q t) * Real.exp
            (Real.log (integral_matrix_family_height B)) *
        Real.exp (((lie_representation_prod N q t + pairing_count N q t : ℕ) : ℝ) * w_arith.derivation_finset_prod M) * Real.exp (w_arith.derivation_finset_prod M₀)) := by
        gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

def auxiliary_polynomial_bound (N q d t u : ℕ) : ℕ :=
  N + q + d + t + u + packing_count N q t + lie_representation_prod N q t + kappa11_1 N q d t + packing_degree_bound_1 N q d t + lie_derivation_defects N q d t + pairing_count N q t +
    polynomial_family_index_bound N q d t + packing_polynomial_dimension_bound N q d t + model_complexity_bound N q d t u + recursive_packing_growth_bound N q d t u (d + 1) + pairing_polynomial_bound N q d t u (d + 1) +
    initial_kappa_bound N q d t + packing_scale N q t + 10

theorem auxiliary_bound_eq_pow_eight (N q d t u : ℕ) : self_pairing_eq_one_of_not_isomorphic N q d t u = auxiliary_polynomial_bound N q d t u ^ 8 := rfl

theorem auxiliary_polynomial_bound_lower_bounds (N q d t u : ℕ) :
    N ≤ auxiliary_polynomial_bound N q d t u ∧ q ≤ auxiliary_polynomial_bound N q d t u ∧ d ≤ auxiliary_polynomial_bound N q d t u ∧ kappa11_1 N q d t ≤
        auxiliary_polynomial_bound N q d t u ∧
      lie_derivation_defects N q d t ≤ auxiliary_polynomial_bound N q d t u ∧ initial_kappa_bound N q d t ≤ auxiliary_polynomial_bound N q d t u ∧ 10 ≤ auxiliary_polynomial_bound N q d t u := by
  unfold auxiliary_polynomial_bound
  omega

theorem auxiliary_bound_fourth_pow_le (N q d t u : ℕ) : 20 * auxiliary_polynomial_bound N q d t u ^ 4 ≤ self_pairing_eq_one_of_not_isomorphic N q d t u := by
  rw [auxiliary_bound_eq_pow_eight]
  have h := (auxiliary_polynomial_bound_lower_bounds N q d t u).2.2.2.2.2.2
  have h4 : 10 ^ 4 ≤ auxiliary_polynomial_bound N q d t u ^ 4 := Nat.pow_le_pow_left h 4
  calc 20 * auxiliary_polynomial_bound N q d t u ^ 4 ≤ auxiliary_polynomial_bound N q d t u ^ 4 * auxiliary_polynomial_bound N q d t u ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
    _ = auxiliary_polynomial_bound N q d t u ^ 8 := by ring

end Field
end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
