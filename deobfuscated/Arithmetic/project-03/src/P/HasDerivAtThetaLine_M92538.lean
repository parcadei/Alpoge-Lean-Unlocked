module
public import P.HasSumFiniteProduct_M23763
public import P.ThetaValueEqZeroShift_M24649

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private theorem theta_expression_insert (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (k : Fin 4) (l : Fin g) :
    theta_multiset_expression (S + Pi.single k {l}) τ a z =
      theta_multiderivative_term (l ::ₘ S k) τ (a k) (z k) * ∏ i ∈ Finset.univ.erase k, theta_multiderivative_term (S i) τ (a i) (z i) := by
  rw [theta_multiset_expression, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  congr 1
  · rw [Pi.add_apply, Pi.single_eq_same, add_comm, Multiset.singleton_add]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]

theorem has_deriv_at_theta_expression (S : Fin 4 → Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (a : Fin 4 → Fin g → ℝ) (z V : Fin 4 → Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => theta_multiset_expression S τ a (z + t • V))
      (2 * Real.pi * I * ∑ k, ∑ l, V k l * theta_multiset_expression (S + Pi.single k {l}) τ a z) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => theta_multiderivative_term (S i) τ (a i) (z i + t • V i)) (x := 0)
    fun i _ => theta_multiderivative_directional_derivative (S i) hτ (a i) (z i) (V i) 0
  simp only [zero_smul, add_zero] at h
  refine HasDerivAt.congr_deriv (f := fun t : ℂ => theta_multiset_expression S τ a (z + t • V)) h ?_
  simp only [theta_expression_insert, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem has_deriv_at_theta_line_1 (S : Fin 4 → Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (c : Fin 4 → ℂ) (j : Fin g) :
    HasDerivAt (fun t : ℂ => theta_multiset_expression S τ a (z + t • fun k => c k • Pi.single j 1))
      (2 * Real.pi * I * ∑ k, c k * theta_multiset_expression (S + Pi.single k {j}) τ a z) 0 := by
  refine (has_deriv_at_theta_expression S hτ a z _).congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_eq_single j fun l hl => by simp [Pi.single_eq_of_ne hl]]
  simp

private theorem coordinate_transform_translate (z : Fin 4 → Fin g → ℂ) (β : Fin g → Fin 2) (c : Fin 4 → ℂ) (j : Fin g)
    (t : ℂ) :
    binary_coordinate_transform (z + t • fun k => c k • Pi.single j 1) β =
      binary_coordinate_transform z β + t • fun k => (∑ m, (real_four_matrix k m : ℂ) * c m) • Pi.single j 1 := by
  funext k l
  show ∑ m, (real_four_matrix k m : ℂ) * (z m l + t * (c m * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)) +
      ((β l : ℕ) : ℂ) / 2 = (∑ m, (real_four_matrix k m : ℂ) * z m l + ((β l : ℕ) : ℂ) / 2) +
      t * ((∑ m, (real_four_matrix k m : ℂ) * c m) * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)
  have hs : ∑ m, (real_four_matrix k m : ℂ) * (z m l + t * (c m * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)) =
      ∑ m, (real_four_matrix k m : ℂ) * z m l +
        t * ((∑ m, (real_four_matrix k m : ℂ) * c m) * (Pi.single j (1 : ℂ) : Fin g → ℂ) l) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hs]
  ring

private theorem real_four_matrix_symmetric (i k : Fin 4) : real_four_matrix k i = real_four_matrix i k := by
  fin_cases i <;> fin_cases k <;> simp [real_four_matrix]

private theorem sum_single_mul_eq_apply (i : Fin 4) (f : Fin 4 → ℂ) :
    ∑ k, (Pi.single i 1 : Fin 4 → ℂ) k * f k = f i := by
  rw [Fintype.sum_eq_single i fun k hk => by simp [Pi.single_eq_of_ne hk]]
  simp

private theorem real_four_matrix_single (i k : Fin 4) :
    ∑ m, (real_four_matrix k m : ℂ) * (Pi.single i 1 : Fin 4 → ℂ) m = real_four_matrix i k := by
  simp_rw [mul_comm (real_four_matrix k _ : ℂ)]
  rw [sum_single_mul_eq_apply, real_four_matrix_symmetric]

theorem theta_singleton_expansion {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) (i : Fin 4) (j : Fin g) :
    theta_multiset_expression (Pi.single i {j}) τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      theta_phase a β * ∑ k, (real_four_matrix i k : ℂ) *
        theta_multiset_expression (Pi.single k {j}) τ (transform_four_rows a α) (binary_coordinate_transform z β) := by
  have hL := has_deriv_at_theta_line_1 0 hτ a z (Pi.single i 1) j
  have hR : HasDerivAt (fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, theta_phase a β *
      theta_multiset_expression 0 τ (transform_four_rows a α) (binary_coordinate_transform (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k •
        Pi.single j 1) β))
      (∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, theta_phase a β * (2 * Real.pi * I *
        ∑ k, (∑ m, (real_four_matrix k m : ℂ) * (Pi.single i 1 : Fin 4 → ℂ) m) *
          theta_multiset_expression (0 + Pi.single k {j}) τ (transform_four_rows a α) (binary_coordinate_transform z β))) 0 := by
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => HasDerivAt.const_mul _ ?_
    simp only [coordinate_transform_translate]
    exact has_deriv_at_theta_line_1 0 hτ _ _ _ j
  have e : (fun t : ℂ => theta_multiset_expression 0 τ a (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k • Pi.single j 1)) =
      fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, theta_phase a β *
        theta_multiset_expression 0 τ (transform_four_rows a α) (binary_coordinate_transform (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k •
          Pi.single j 1) β) :=
    funext fun t => theta_four_row_transformation hτ a _
  rw [e] at hL
  have h := hL.unique hR
  simp only [sum_single_mul_eq_apply, real_four_matrix_single, zero_add] at h
  refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem theta_double_derivative_sum {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (i i' : Fin 4) (j j' : Fin g) :
    theta_multiset_expression (Pi.single i {j} + Pi.single i' {j'}) τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      theta_phase a β * ∑ k, ∑ k', (real_four_matrix i k : ℂ) * (real_four_matrix i' k' : ℂ) *
        theta_multiset_expression (Pi.single k {j} + Pi.single k' {j'}) τ (transform_four_rows a α) (binary_coordinate_transform z β) := by
  have hL := has_deriv_at_theta_line_1 (Pi.single i {j}) hτ a z (Pi.single i' 1) j'
  have hR : HasDerivAt (fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, theta_phase a β *
      ∑ k, (real_four_matrix i k : ℂ) * theta_multiset_expression (Pi.single k {j}) τ (transform_four_rows a α)
        (binary_coordinate_transform (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1) β))
      (∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, theta_phase a β * ∑ k, (real_four_matrix i k : ℂ) *
        (2 * Real.pi * I * ∑ k', (∑ m, (real_four_matrix k' m : ℂ) * (Pi.single i' 1 : Fin 4 → ℂ) m) *
          theta_multiset_expression (Pi.single k {j} + Pi.single k' {j'}) τ (transform_four_rows a α) (binary_coordinate_transform z β))) 0 := by
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => HasDerivAt.const_mul _ ?_
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _ ?_
    simp only [coordinate_transform_translate]
    exact has_deriv_at_theta_line_1 _ hτ _ _ _ j'
  have e : (fun t : ℂ => theta_multiset_expression (Pi.single i {j}) τ a
      (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1)) =
      fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, theta_phase a β *
        ∑ k, (real_four_matrix i k : ℂ) * theta_multiset_expression (Pi.single k {j}) τ (transform_four_rows a α)
          (binary_coordinate_transform (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1) β) :=
    funext fun t => theta_singleton_expansion hτ a _ i j
  rw [e] at hL
  have h := hL.unique hR
  simp only [sum_single_mul_eq_apply, real_four_matrix_single] at h
  refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end w_arith.AbelianHeights_1
