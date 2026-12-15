module

public import P.CosetDeterminantAbsoluteValueBound_M08598

public section

namespace w_arith.AmpleCotangent_1.PolynomialHeights

open MvPolynomial

theorem selected_product_homogeneous {K : Type} [Field K] {n : ℕ} {α π : Type} {a N₀ m : ℕ}
    (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K) (hω : ∀ e, (ω e).IsHomogeneous m)
    (hl : ∀ p, (l p).IsHomogeneous 1) (A : Fin a → α) (B : Fin N₀ → π) :
    (selected_polynomial_product ω l A B).IsHomogeneous (N₀ + a * m) := by
  have h := (IsHomogeneous.prod Finset.univ (fun i => ω (A i)) (fun _ => m) fun i _ => hω (A i)).mul
    (IsHomogeneous.prod Finset.univ (fun j => l (B j)) (fun _ => 1) fun j _ => hl (B j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [add_comm]
  exact h

theorem subst_selected_product {K : Type} [Field K] {n : ℕ} {α π : Type} {a N₀ : ℕ} (G : Matrix (Fin n) (Fin n) K)
    (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K) (A : Fin a → α) (B : Fin N₀ → π) :
    selected_polynomial_product (fun e => subst G (ω e)) (fun p => subst G (l p)) A B = subst G (selected_polynomial_product ω l A B) := by
  simp only [selected_polynomial_product, subst, map_mul, map_prod]

theorem pow_mul_pow_le_of_power_relation {V Z Q Q' P R : ℝ} (n e f : ℕ) (hV : 0 ≤ V) (int_109 : 0 ≤ Z) (hQ' : 0 ≤ Q')
    (hP : 0 ≤ P) (h_arg_13260 : Z ≤ Q * P) (hQ : Q' ^ n = Q ^ e) (hB : Q' * V * Z ^ f ≤ R) :
    V ^ n * Z ^ (n * f + e) ≤ R ^ n * P ^ e := by
  have h_ne_zero_368 : 0 ≤ Q' * V * Z ^ f := by positivity
  calc V ^ n * Z ^ (n * f + e) = V ^ n * (Z ^ f) ^ n * Z ^ e := by rw [pow_add, mul_comm n f, pow_mul]; ring
    _ ≤ V ^ n * (Z ^ f) ^ n * (Q * P) ^ e :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ int_109 h_arg_13260 e) (by positivity)
    _ = (Q' * V * Z ^ f) ^ n * P ^ e := by rw [mul_pow Q P, ← hQ]; ring
    _ ≤ R ^ n * P ^ e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_ne_zero_368 hB n) (by positivity)

theorem odd_block_offset_eq (m N₀ : ℕ) : (m + 1) * (2 * N₀ + 1) - N₀ = N₀ + (2 * N₀ + 1) * m + 1 :=
  Nat.sub_eq_of_eq_add (by ring)

theorem polynomial_absolute_value_condition_8 : absolute_value_polynomial_estimate_3 := by
  intro h_arg_11273 h_arg_2082 h_loc_2306 h_loc_18302 h_loc_22129 h_loc_15349 h_loc_8905 h_loc_10724 F _ _ r ι ρ deg hρ s n N₀ D τ hτ
  have hN : N₀ ≤ (s.m + 1) * (2 * N₀ + 1) := by nlinarith
  obtain ⟨Λ, hΛ, hB⟩ := h_loc_10724 F r ι ρ s n N₀ (2 * N₀ + 1) D τ hN
  refine ⟨Λ, hΛ, ?_⟩
  intro v z y b b₀ complexity_select_option htan hzb hmax mat_106
  obtain ⟨G, c, h_loc_18716, dif_105⟩ := h_arg_11273 F v r n z y b mat_106 hzb
  obtain ⟨hrank, hconj⟩ := h_loc_15349 F n (N₀ + (2 * N₀ + 1) * s.m) D τ hτ
  have h_loc_21899 := h_arg_2082 F r ι ρ deg hρ n z y G c htan
  have h_le_3517 : ∀ j l, v ((fun j => ∑ k, G j k • y k + c j • z) j l) ≤ 1 := by
    intro j l
    simpa [Finset.sum_apply, smul_eq_mul] using h_loc_18716 j l
  obtain ⟨hB₁, hB₂⟩ := hB v z _ b b₀ complexity_select_option h_loc_21899 hzb hmax h_le_3517
  obtain ⟨hdir, coefficient_linear_map_3⟩ := h_loc_2306 F r ι ρ s n z y G c b₀ htan
  have height_bound_prod : ∀ k, (selected_polynomial_product (coset_coordinate_polynomial s z y b₀) (coordinate_minor_polynomial_1 z y) (complexity_select_option k).1 (complexity_select_option k).2).IsHomogeneous
      (N₀ + (2 * N₀ + 1) * s.m) := fun k =>
    selected_product_homogeneous _ _ (h_loc_18302 F r ι ρ s n z y b₀) (h_loc_22129 F r n z y).1 _ _
  have hΔ : (polynomial_evaluation_matrix_1 τ fun k => selected_polynomial_product (coset_coordinate_polynomial s z (fun j => ∑ k, G j k • y k + c j • z) b₀)
      (coordinate_minor_polynomial_1 z (fun j => ∑ k, G j k • y k + c j • z)) (complexity_select_option k).1 (complexity_select_option k).2).det =
      LinearMap.det (homogeneous_matrix_action G.transpose (N₀ + (2 * N₀ + 1) * s.m)) *
        (polynomial_evaluation_matrix_1 τ fun k => selected_polynomial_product (coset_coordinate_polynomial s z y b₀) (coordinate_minor_polynomial_1 z y) (complexity_select_option k).1 (complexity_select_option k).2).det := by
    rw [← hconj G.transpose _ height_bound_prod]
    congr 2
    funext k
    rw [← subst_selected_product]
    congr 1
    · funext e; exact hdir e
    · funext p; exact coefficient_linear_map_3 p
  have ten_101 : v (LinearMap.det (homogeneous_matrix_action G.transpose (N₀ + (2 * N₀ + 1) * s.m))) ^ n =
      v G.det ^ ((N₀ + (2 * N₀ + 1) * s.m) * D) := by
    rw [← map_pow, h_loc_8905 F n _ G.transpose, hrank, Matrix.det_transpose, map_pow]
  have hP : 0 ≤ ⨆ I, v (augmented_minor z y I) := Real.iSup_nonneg fun I => v.nonneg _
  rw [hΔ, map_mul, odd_block_offset_eq] at hB₁ hB₂
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ R : ℝ, (R * v (z b₀) ^ ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) ^ n =
      R ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) := fun R => by
    rw [mul_pow, ← pow_mul, mul_comm _ n]
  refine ⟨?_, fun hna => ?_⟩
  · rw [← parabolic_lie_automorphism_exp_of_nilpotent_ad]
    exact pow_mul_pow_le_of_power_relation n _ _ (v.nonneg _) (v.nonneg _) (v.nonneg _) hP dif_105 ten_101 hB₁
  · rw [← parabolic_lie_automorphism_exp_of_nilpotent_ad]
    exact pow_mul_pow_le_of_power_relation n _ _ (v.nonneg _) (v.nonneg _) (v.nonneg _) hP dif_105 ten_101 (hB₂ hna)

end w_arith.AmpleCotangent_1.PolynomialHeights
