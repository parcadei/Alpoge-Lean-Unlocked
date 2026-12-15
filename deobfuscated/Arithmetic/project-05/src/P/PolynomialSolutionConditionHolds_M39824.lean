import P.FinsumOverFiberEqBaseAddIte_M06603

noncomputable section
namespace w_arith.witt_homogeneous_certificate
open NumberField Height MvPolynomial Module

namespace polynomial_solution_condition_1

theorem log_abs_number_field_discr_nonneg_1 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem affine_ratio_height_nonneg {F : Type} [Field F] [NumberField F] {ι B : Type} (β : ι → B) (Λ : Set ι) (x : ι → F) :
    0 ≤ affine_ratio_height β Λ x := by
  unfold affine_ratio_height
  apply finsum_nonneg
  intro w
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem degree_bound_mono {q m m' : ℕ} (h : m ≤ m') : polynomial_degree_bound_13 q m ≤ polynomial_degree_bound_13 q m' := by
  unfold polynomial_degree_bound_13 number_field_degree_bound
  gcongr

theorem local_height_le_fiber_bound (e : ℕ → ℕ) (n : ℕ) :
    (n + 1) * fiber_polynomial_size_bound (local_coordinate_height e (unary_polynomial_degree_bound_1 n) (unary_polynomial_degree_bound_1 n)) ≤ finsum_over_fiber_eq_base_add_ite e n := by
  unfold finsum_over_fiber_eq_base_add_ite
  omega

theorem cubic_degree_bound_le_fiber_bound (e : ℕ → ℕ) (n : ℕ) : unary_polynomial_degree_bound_1 n + 1 + 8 * (n + 1) ^ 3 ≤ finsum_over_fiber_eq_base_add_ite e n := by
  unfold finsum_over_fiber_eq_base_add_ite
  omega

theorem combined_degree_bound_le_fiber_bound (e : ℕ → ℕ) {n N : ℕ} (hN : N ≤ n) :
    unary_polynomial_degree_bound_1 n + 1 + polynomial_degree_bound_13 3 (N + 2) * (N + 1) ≤ finsum_over_fiber_eq_base_add_ite e n := by
  have h : polynomial_degree_bound_13 3 (N + 2) * (N + 1) ≤ polynomial_degree_bound_13 3 (n + 2) * (n + 1) :=
    Nat.mul_le_mul (degree_bound_mono (by omega)) (by omega)
  unfold finsum_over_fiber_eq_base_add_ite
  omega

theorem height_difference_le_of_scaled_bound {h r q t R c m : ℝ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hh : 0 ≤ h) (hR : 0 ≤ R) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (H : q * r * h ≤ t * h + R + q / m * c) : (r - t) * h ≤ R + c := by
  have h1 : q * ((r - t) * h) ≤ R + q / m * c := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hq) ht) hh]
  have h2 : q / m * c ≤ q * c := mul_le_mul_of_nonneg_right (div_le_self (by linarith) hm) hc
  have h3 : R ≤ q * R := by nlinarith [mul_nonneg (sub_nonneg.2 hq) hR]
  have h4 : q * ((r - t) * h) ≤ q * (R + c) := by nlinarith
  exact le_of_mul_le_mul_left h4 (by linarith)

theorem mul_le_of_scaled_bounds_1 {a h n I X Y S : ℝ} (ha : a ≤ n) (hn : 0 ≤ n) (hh : 0 ≤ h) (hI : h ≤ I * X) (hX : 0 ≤ X)
    (hXY : X ≤ Y) (hI0 : 0 ≤ I) (hS : (n + 1) * I ≤ S) : a * h ≤ S * Y := by
  have h1 : a * h ≤ n * h := mul_le_mul_of_nonneg_right ha hh
  have h2 : n * h ≤ n * (I * X) := mul_le_mul_of_nonneg_left hI hn
  have h3 : (n + 1) * I * X ≤ S * X := mul_le_mul_of_nonneg_right hS hX
  have h4 : S * X ≤ S * Y := mul_le_mul_of_nonneg_left hXY (by nlinarith)
  nlinarith [mul_nonneg hI0 hX]

theorem lifted_evaluation_bound (hS : polynomial_height_condition_1) (evaluation_at_injective_places : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ)
    (hL : injective_place_evaluation_bound evaluation_at_injective_places 𝒟 e B C) : evaluation_bound_condition evaluation_at_injective_places 𝒟 (finsum_over_fiber_eq_base_add_ite e) (lift e B) (lift e C) := by
  intro n ι τ F _ _ _ _ Λ ρ s z hd hp hι hτ hρ hm hW hk hΛ hz hA
  have h0 : 0 ≤ logHeight z := logHeight_nonneg z
  have h_lt_505 : 0 ≤ coeffHeight_1 ρ := logHeight_nonneg _
  have h_le_6533 : 0 ≤ coeffHeight_1 s.σ := logHeight_nonneg _
  have hP := affine_ratio_height_nonneg (fun _ : τ => ()) Λ z
  have hD := log_abs_number_field_discr_nonneg_1 F
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hBD : (0 : ℝ) ≤ lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| := mul_nonneg (Nat.cast_nonneg _) hD
  have analytic_geometry : (0 : ℝ) ≤ lift e C n (finrank ℚ F) := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ s.m := by exact_mod_cast s.pos
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have global_bound_of_local_estimates_1 : (s.k / s.m : ℝ) ≤ n := by
    rw [div_le_iff₀ (by linarith)]
    have : (s.k : ℝ) ≤ n := by exact_mod_cast hk
    nlinarith
  have exc_101 : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  have h_loc_10578 : (0 : ℝ) ≤ (unary_polynomial_degree_bound_1 n : ℝ) := Nat.cast_nonneg _
  have hn3 : (0 : ℝ) ≤ 8 * ((n : ℝ) + 1) ^ 3 := by positivity
  rcases hL n ι τ F Λ ρ z hd hp (by omega) (by omega)
      (fun i => let ⟨δ, hδ, h⟩ := hρ i; ⟨δ, by omega, h⟩) hΛ hz with hI | ⟨q, y, hq, hy, hli, commuting_matrix_polynomial_relation⟩
  · have hS1 : ((n : ℝ) + 1) * (fiber_polynomial_size_bound (local_coordinate_height e (unary_polynomial_degree_bound_1 n) (unary_polynomial_degree_bound_1 n)) : ℝ) ≤ finsum_over_fiber_eq_base_add_ite e n := by
      exact_mod_cast local_height_le_fiber_bound e n
    have := mul_le_of_scaled_bounds_1 (a := (s.k / s.m - 1 / (n + 1) : ℝ)) (by linarith) form_nonneg_of_mem h0 hI (add_nonneg h_lt_505 has_matrix_derivative_at_ratio)
      (Y := coeffHeight_1 ρ + coeffHeight_1 s.σ + finrank ℚ F) (by linarith) (Nat.cast_nonneg _) hS1
    linarith
  · have hH := hS n ι τ F Λ ρ s z q y hτ hm hW hΛ hA hy hli
    have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hS2 : ((unary_polynomial_degree_bound_1 n : ℝ) + 1 + 8 * ((n : ℝ) + 1) ^ 3) ≤ finsum_over_fiber_eq_base_add_ite e n := by
      exact_mod_cast cubic_degree_bound_le_fiber_bound e n
    have key := height_difference_le_of_scaled_bound (r := (s.k / s.m : ℝ)) (c := coeffHeight_1 s.σ) tangent_size_one_of_height_axioms hm1 h0
      (R := ((unary_polynomial_degree_bound_1 n : ℝ) + 1) * coeffHeight_1 ρ + affine_ratio_height (fun _ => ()) Λ z +
        lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + lift e C n (finrank ℚ F) +
        8 * ((n : ℝ) + 1) ^ 3 * finrank ℚ F)
      (by have := mul_nonneg (add_nonneg h_loc_10578 zero_le_one) h_lt_505; have := mul_nonneg hn3 has_matrix_derivative_at_ratio; linarith) h_le_6533 exc_101 (by
          rw [mul_div_assoc] at hH
          linarith)
    have a1 : ((unary_polynomial_degree_bound_1 n : ℝ) + 1) * coeffHeight_1 ρ ≤ finsum_over_fiber_eq_base_add_ite e n * coeffHeight_1 ρ :=
      mul_le_mul_of_nonneg_right (by linarith) h_lt_505
    have a2 : coeffHeight_1 s.σ ≤ finsum_over_fiber_eq_base_add_ite e n * coeffHeight_1 s.σ :=
      le_mul_of_one_le_left h_le_6533 (by linarith)
    have a3 : 8 * ((n : ℝ) + 1) ^ 3 * finrank ℚ F ≤ finsum_over_fiber_eq_base_add_ite e n * finrank ℚ F :=
      mul_le_mul_of_nonneg_right (by linarith) has_matrix_derivative_at_ratio
    linarith

theorem lifted_evaluation_criterion (h_loc_22129 : fiber_sum_number_field_polynomial_condition) (evaluation_at_injective_places : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ)
    (hL : injective_place_evaluation_bound evaluation_at_injective_places 𝒟 e B C) : effective_evaluation_condition evaluation_at_injective_places 𝒟 (finsum_over_fiber_eq_base_add_ite e) (lift e B) (lift e C) := by
  intro n N F _ _ Λ G z hd hp hN hG eval2_smul_of_is_homogeneous hΛ hz
  have h0 : 0 ≤ logHeight z := logHeight_nonneg z
  have hne_106 : 0 ≤ coeffHeight_1 (fun _ : Unit => G) := logHeight_nonneg _
  have hP := affine_ratio_height_nonneg (fun _ : Fin 3 => ()) (Λ : Set (Fin 3)) z
  have hD := log_abs_number_field_discr_nonneg_1 F
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hBD : (0 : ℝ) ≤ lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| := mul_nonneg (Nat.cast_nonneg _) hD
  have analytic_geometry : (0 : ℝ) ≤ lift e C n (finrank ℚ F) := Nat.cast_nonneg _
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h_le_7275 : (N : ℝ) ≤ n := by exact_mod_cast hN
  have h_loc_14277 : (Λ.card : ℝ) ≤ 3 := by
    have := Finset.card_le_univ Λ
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have exc_101 : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  rcases hL n Unit (Fin 3) F (Λ : Set (Fin 3)) (fun _ => G) z hd (hp.imp id fun h => by simp [h])
      (by simp) (by simp) (fun _ => ⟨N, by omega, hG⟩) (fun l hl => hΛ l hl) (fun _ => hz) with
    hI | ⟨q, y, hq, hy, hli, commuting_matrix_polynomial_relation⟩
  · have hS1 : ((n : ℝ) + 1) * (fiber_polynomial_size_bound (local_coordinate_height e (unary_polynomial_degree_bound_1 n) (unary_polynomial_degree_bound_1 n)) : ℝ) ≤ finsum_over_fiber_eq_base_add_ite e n := by
      exact_mod_cast local_height_le_fiber_bound e n
    have := mul_le_of_scaled_bounds_1 (a := (N - 3 + Λ.card - 1 / (n + 1) : ℝ)) (by linarith) form_nonneg_of_mem h0 hI (add_nonneg hne_106 has_matrix_derivative_at_ratio)
      (Y := coeffHeight_1 (fun _ : Unit => G) + finrank ℚ F) le_rfl (Nat.cast_nonneg _) hS1
    linarith
  · obtain ⟨tangent_size_one_of_height_axioms, hHL⟩ := h_loc_22129 N F Λ G z q y hG eval2_smul_of_is_homogeneous hΛ hz hq hy hli
    have h_monic_15 : (q : ℝ) = 1 := by exact_mod_cast tangent_size_one_of_height_axioms
    rw [h_monic_15] at commuting_matrix_polynomial_relation
    have hK : (((unary_polynomial_degree_bound_1 n + 1 + polynomial_degree_bound_13 3 (N + 2) * (N + 1) : ℕ)) : ℝ) ≤ finsum_over_fiber_eq_base_add_ite e n := by
      exact_mod_cast combined_degree_bound_le_fiber_bound e hN
    push_cast at hK hHL
    have a1 : ((unary_polynomial_degree_bound_1 n : ℝ) + 1 + (polynomial_degree_bound_13 3 (N + 2) : ℝ) * ((N : ℝ) + 1)) *
        (coeffHeight_1 (fun _ : Unit => G) + finrank ℚ F) ≤
        finsum_over_fiber_eq_base_add_ite e n * (coeffHeight_1 (fun _ : Unit => G) + finrank ℚ F) :=
      mul_le_mul_of_nonneg_right hK (add_nonneg hne_106 has_matrix_derivative_at_ratio)
    have a2 : (0 : ℝ) ≤ ((unary_polynomial_degree_bound_1 n : ℝ) + 1) * finrank ℚ F :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) has_matrix_derivative_at_ratio
    linarith

end polynomial_solution_condition_1

theorem polynomial_solution_condition_holds : polynomial_solution_condition_1 := fun hS h_loc_22129 evaluation_at_injective_places 𝒟 e B C hL =>
  ⟨polynomial_solution_condition_1.lifted_evaluation_bound hS evaluation_at_injective_places 𝒟 e B C hL, polynomial_solution_condition_1.lifted_evaluation_criterion h_loc_22129 evaluation_at_injective_places 𝒟 e B C hL⟩

end w_arith.witt_homogeneous_certificate
