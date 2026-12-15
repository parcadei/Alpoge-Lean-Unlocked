module
public import P.TsumFourMatrixTransform_M13176
public import P.SummableNormThetaDerivative_M50379

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private theorem has_sum_finite_product {β : Type*} (n : ℕ) (f : Fin n → β → ℂ)
    (hf : ∀ i, Summable fun b => ‖f i b‖) :
    HasSum (fun x : Fin n → β => ∏ i, f i (x i)) (∏ i, ∑' b, f i b) ∧
      Summable fun x : Fin n → β => ‖∏ i, f i (x i)‖ := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, norm_one]
    exact ⟨hasSum_unique (fun _ : Fin 0 → β => (1 : ℂ)),
      (hasSum_unique (fun _ : Fin 0 → β => (1 : ℝ))).summable⟩
  | succ n hn =>
    obtain ⟨ih, h_arg_8346⟩ := hn (fun i => f i.succ) fun i => hf i.succ
    have h0 : Summable fun b => ‖f 0 b‖ := hf 0
    have hh : HasSum (fun p : β × (Fin n → β) => f 0 p.1 * ∏ i, f i.succ (p.2 i))
        (∏ i, ∑' b, f i b) := by
      rw [Fin.prod_univ_succ, ← ih.tsum_eq, tsum_mul_tsum_of_summable_norm h0 h_arg_8346]
      exact (summable_mul_of_summable_norm h0 h_arg_8346).hasSum
    have hs := Summable.mul_norm h0 h_arg_8346
    let e : β × (Fin n → β) ≃ (Fin (n + 1) → β) := Fin.consEquiv fun _ => β
    have height_bound_prod : ∀ p : β × (Fin n → β), ∏ i, f i (e p i) = f 0 p.1 * ∏ i, f i.succ (p.2 i) :=
      fun p => Fin.prod_univ_succ _
    have h_loc_24996 : (fun x : Fin (n + 1) → β => ∏ i, f i (x i)) ∘ e =
        fun p => f 0 p.1 * ∏ i, f i.succ (p.2 i) := funext height_bound_prod
    have hnorm : (fun x : Fin (n + 1) → β => ‖∏ i, f i (x i)‖) ∘ e =
        fun p => ‖f 0 p.1 * ∏ i, f i.succ (p.2 i)‖ := funext fun p => congrArg norm (height_bound_prod p)
    exact ⟨e.hasSum_iff.mp (h_loc_24996 ▸ hh), e.summable_iff.mp (hnorm ▸ hs)⟩

theorem has_sum_theta_product {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) :
    HasSum (fun n : Fin 4 → Fin g → ℤ => ∏ i, theta_series_lattice_term τ (z i) fun j => n i j + a i j)
      (theta_multiset_expression 0 τ a z) := by
  have h := (has_sum_finite_product 4 (fun i (n : Fin g → ℤ) => theta_series_lattice_term τ (z i) fun j => n j + a i j)
    fun i => (summable_norm_theta_derivative 0 hτ (a i) (z i)).congr fun n => by simp [weighted_degree_1]).1
  convert h using 1
  simp only [theta_multiset_expression, theta_multiderivative_term, weighted_degree_1, Pi.zero_apply, Multiset.map_zero, Multiset.prod_zero,
    one_mul]

private theorem four_row_transform_preserves_quadratic_sum (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin 4 → Fin g → ℝ) :
    ∑ i, (fun j => ((∑ k, real_four_matrix i k * v k j : ℝ) : ℂ)) ⬝ᵥ
        τ *ᵥ (fun j => ((∑ k, real_four_matrix i k * v k j : ℝ) : ℂ)) =
      ∑ i, (fun j => (v i j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v i j : ℂ) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  simp [Fin.sum_univ_four, real_four_matrix]
  ring

private theorem four_row_transform_preserves_dot_sum (v : Fin 4 → Fin g → ℝ) (w : Fin 4 → Fin g → ℂ) :
    ∑ i, (fun j => ((∑ k, real_four_matrix i k * v k j : ℝ) : ℂ)) ⬝ᵥ
        (fun j => ∑ k, (real_four_matrix i k : ℂ) * w k j) =
      ∑ i, (fun j => (v i j : ℂ)) ⬝ᵥ w i := by
  simp only [dotProduct]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  simp [Fin.sum_univ_four, real_four_matrix]
  ring

private theorem four_row_transform_preserves_theta_product (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin 4 → Fin g → ℝ)
    (w : Fin 4 → Fin g → ℂ) :
    ∏ i, theta_series_lattice_term τ (fun j => ∑ k, (real_four_matrix i k : ℂ) * w k j)
        (fun j => ∑ k, real_four_matrix i k * v k j) =
      ∏ i, theta_series_lattice_term τ (w i) (v i) := by
  simp only [theta_series_lattice_term, ← Complex.exp_sum]
  congr 1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, four_row_transform_preserves_quadratic_sum,
    four_row_transform_preserves_dot_sum]

private theorem theta_term_add_argument (τ : Matrix (Fin g) (Fin g) ℂ) (z c : Fin g → ℂ) (u : Fin g → ℝ) :
    theta_series_lattice_term τ (z + c) u =
      theta_series_lattice_term τ z u * exp (2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ c)) := by
  rw [theta_series_lattice_term, theta_series_lattice_term, ← Complex.exp_add, dotProduct_add]
  congr 1
  ring

private theorem transformed_theta_term_product_formula (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) (α β : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ) :
    theta_phase a β *
        ∏ i, theta_series_lattice_term τ (binary_coordinate_transform z β i) (fun j => (m i j : ℝ) + transform_four_rows a α i j) =
      ((2 : ℂ) ^ g)⁻¹ * ((-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) *
        ∏ i, theta_series_lattice_term τ (fun j => ∑ k, (real_four_matrix i k : ℂ) * z k j)
          (fun j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 + ∑ k, real_four_matrix i k * a k j)) := by
  have h_loc_9650 : ∀ i, binary_coordinate_transform z β i =
      (fun j => ∑ k, (real_four_matrix i k : ℂ) * z k j) + fun j => ((β j : ℕ) : ℂ) / 2 := fun i => rfl
  have hshift : ∀ i, (fun j => (m i j : ℝ) + transform_four_rows a α i j) =
      fun j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 + ∑ k, real_four_matrix i k * a k j :=
    fun i => funext fun j => by rw [transform_four_rows]; ring
  simp only [h_loc_9650, hshift, theta_term_add_argument, Finset.prod_mul_distrib, ← Complex.exp_sum,
    theta_phase]
  rw [show ∀ X P Y : ℂ, ((2 : ℂ) ^ g)⁻¹ * exp X * (P * exp Y) = ((2 : ℂ) ^ g)⁻¹ * (exp (X + Y) * P) from
    fun X P Y => by rw [Complex.exp_add]; ring]
  have h_loc_25190 : (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) =
      exp (((∑ j, ((β j : ℕ) : ℤ) * ((α j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) +
        ((∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j : ℤ) : ℂ) * (Real.pi * I)) := by
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_int_mul, Complex.exp_pi_mul_I,
      one_mul]
  rw [h_loc_25190]
  congr 3
  simp only [dotProduct, Fin.sum_univ_four]
  push_cast
  simp [real_four_matrix]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem theta_four_row_transformation {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) :
    theta_multiset_expression 0 τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      theta_phase a β * theta_multiset_expression 0 τ (transform_four_rows a α) (binary_coordinate_transform z β) := by
  have hF : ∀ α : Fin g → Fin 2, Summable fun m : Fin 4 → Fin g → ℤ =>
      ∏ i, theta_series_lattice_term τ (fun j => ∑ k, (real_four_matrix i k : ℂ) * z k j)
        (fun j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 + ∑ k, real_four_matrix i k * a k j) := fun α =>
    (has_sum_theta_product hτ (fun i j => ((α j : ℕ) : ℝ) / 2 + ∑ k, real_four_matrix i k * a k j)
      fun i j => ∑ k, (real_four_matrix i k : ℂ) * z k j).summable.congr fun m =>
        Finset.prod_congr rfl fun i _ => by
          congr 1
          funext j
          ring
  have key := tsum_four_matrix_transform (fun x => ∏ i, theta_series_lattice_term τ (fun j => ∑ k, (real_four_matrix i k : ℂ) * z k j)
    fun j => x i j + ∑ k, real_four_matrix i k * a k j) hF
  beta_reduce at key
  rw [← (has_sum_theta_product hτ a z).tsum_eq]
  calc ∑' n : Fin 4 → Fin g → ℤ, ∏ i, theta_series_lattice_term τ (z i) (fun j => (n i j : ℝ) + a i j)
      = ∑' n : Fin 4 → Fin g → ℤ, ∏ i, theta_series_lattice_term τ (fun j => ∑ k, (real_four_matrix i k : ℂ) * z k j)
          (fun j => ∑ k, real_four_matrix i k * (n k j : ℝ) + ∑ k, real_four_matrix i k * a k j) :=
        tsum_congr fun n =>
          (four_row_transform_preserves_theta_product τ (fun i j => (n i j : ℝ) + a i j) z).symm.trans
            (Finset.prod_congr rfl fun i _ => by
              congr 1
              funext j
              simp only [mul_add, Finset.sum_add_distrib])
    _ = _ := key
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← (has_sum_theta_product hτ _ _).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr fun m => (transformed_theta_term_product_formula τ a z α β m).symm

end w_arith.AbelianHeights_1
