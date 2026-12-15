module
public import P.SymmetricMatrixOfUpperEntries_M99317

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff

private theorem upper_entries_symmetric_matrix (t : upper_triangular_indices g → ℂ) : upper_triangular_entries (symmetric_matrix_of_upper t) = t := by
  funext p
  obtain ⟨⟨i, j⟩, hij⟩ := p
  rcases eq_or_ne i j with rfl | eva_108
  · simp only [upper_triangular_entries, symmetric_matrix_of_upper_apply, le_refl, dite_true, ite_true]
    ring
  · have hji : ¬ j ≤ i := fun h => eva_108 (le_antisymm hij h)
    simp [upper_triangular_entries, symmetric_matrix_of_upper_apply, hij, hji, eva_108]

private theorem matrix_of_coordinates_add (x y : polynomial_grid g → ℂ) : matrix_of_coordinates (x + y) = matrix_of_coordinates x + matrix_of_coordinates y := by
  simp only [matrix_of_coordinates, symmetric_matrix_of_upper, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem matrix_of_coordinates_smul (c : ℂ) (x : polynomial_grid g → ℂ) : matrix_of_coordinates (c • x) = c • matrix_of_coordinates x := by
  simp only [matrix_of_coordinates, symmetric_matrix_of_upper, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem upper_entries_add (A B : Matrix (Fin g) (Fin g) ℂ) :
    upper_triangular_entries (A + B) = upper_triangular_entries A + upper_triangular_entries B := by
  funext p
  simp only [upper_triangular_entries, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> ring

private theorem upper_entries_smul (c : ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    upper_triangular_entries (c • A) = c • upper_triangular_entries A := by
  funext p
  simp only [upper_triangular_entries, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem symmetric_congruence (V : Matrix (Fin g) (Fin g) ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    (Vᵀ * τ * V).IsSymm := by
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hτ.eq, Matrix.mul_assoc]

private def grid_linear_operator (V : Matrix (Fin g) (Fin g) ℂ) : (polynomial_grid g → ℂ) →ₗ[ℂ] polynomial_grid g → ℂ where
  toFun := weighted_matrix_action (fun τ => Vᵀ * τ * V) (fun _ => 1)
  map_add' x y := by
    funext o
    cases o with
    | none => simp [weighted_matrix_action]
    | some p =>
      simp only [weighted_matrix_action, Option.elim_some, Pi.add_apply, matrix_of_coordinates_add, Matrix.mul_add, Matrix.add_mul,
        upper_entries_add]
  map_smul' c x := by
    funext o
    cases o with
    | none => simp [weighted_matrix_action, mul_assoc]
    | some p =>
      simp only [weighted_matrix_action, Option.elim_some, Pi.smul_apply, matrix_of_coordinates_smul, Matrix.mul_smul, Matrix.smul_mul,
        upper_entries_smul, RingHom.id_apply]

private theorem congruence_comp_of_left_inverse {V W : Matrix (Fin g) (Fin g) ℂ} (h : W * V = 1) :
    (grid_linear_operator V).comp (grid_linear_operator W) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun o => ?_
  cases o with
  | none => simp [grid_linear_operator, weighted_matrix_action]
  | some p =>
    change upper_triangular_entries (Vᵀ * matrix_of_coordinates (weighted_matrix_action (fun τ => Wᵀ * τ * W) (fun _ => 1) x) * V) p = x (some p)
    rw [matrix_of_weighted_action (fun τ hτ => symmetric_congruence W hτ)]
    have hc : Vᵀ * (Wᵀ * matrix_of_coordinates x * W) * V = (W * V)ᵀ * matrix_of_coordinates x * (W * V) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hc, h, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, matrix_of_coordinates, upper_entries_symmetric_matrix]

private theorem congruence_basis_apply (V : Matrix (Fin g) (Fin g) ℂ) {a b : Fin g} (hab : a ≤ b) (i j : Fin g) :
    (Vᵀ * upper_triangular_basis_matrix ⟨(a, b), hab⟩ * V) i j = V a i * V b j + V b i * V a j := by
  simp only [upper_triangular_basis_matrix, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul]

private theorem congruence_matrix_integral (U : Matrix (Fin g) (Fin g) ℤ) (o q : polynomial_grid g) :
    ∃ n : ℤ, LinearMap.toMatrix' (grid_linear_operator (U.map ((↑) : ℤ → ℂ))) o q = n := by
  rw [LinearMap.toMatrix'_apply]
  cases q with
  | none =>
    have hB : matrix_of_coordinates (Pi.single (none : polynomial_grid g) (1 : ℂ)) = 0 := by
      simp [matrix_of_coordinates, symmetric_matrix_of_upper]
    cases o with
    | none => exact ⟨1, by simp [grid_linear_operator, weighted_matrix_action]⟩
    | some p => exact ⟨0, by simp [grid_linear_operator, weighted_matrix_action, hB, upper_triangular_entries]⟩
  | some q =>
    have hB : matrix_of_coordinates (Pi.single (some q) (1 : ℂ)) = upper_triangular_basis_matrix q := by
      simp [matrix_of_coordinates, symmetric_matrix_of_upper, Pi.single_apply]
    cases o with
    | none => exact ⟨0, by simp [grid_linear_operator, weighted_matrix_action]⟩
    | some p =>
      obtain ⟨⟨i, j⟩, hij⟩ := p
      obtain ⟨⟨a, b⟩, hab⟩ := q
      have wed_100 : grid_linear_operator (U.map ((↑) : ℤ → ℂ)) (Pi.single (some ⟨(a, b), hab⟩) 1) (some ⟨(i, j), hij⟩) =
          upper_triangular_entries ((U.map ((↑) : ℤ → ℂ))ᵀ * upper_triangular_basis_matrix ⟨(a, b), hab⟩ * U.map ((↑) : ℤ → ℂ))
            ⟨(i, j), hij⟩ := by
        change upper_triangular_entries (_ * matrix_of_coordinates (Pi.single (some ⟨(a, b), hab⟩) (1 : ℂ)) * _) ⟨(i, j), hij⟩ = _
        rw [hB]
      rw [wed_100]
      simp only [upper_triangular_entries]
      split_ifs with h
      · refine ⟨U a i * U b i, ?_⟩
        obtain rfl : i = j := h
        simp only [congruence_basis_apply _ hab, Matrix.map_apply]
        push_cast
        ring
      · refine ⟨U a i * U b j + U b i * U a j, ?_⟩
        simp only [congruence_basis_apply _ hab, Matrix.map_apply]
        push_cast
        ring

private theorem exists_int_det_congruence (U : Matrix (Fin g) (Fin g) ℤ) :
    ∃ n : ℤ, LinearMap.det (grid_linear_operator (U.map ((↑) : ℤ → ℂ))) = n := by
  choose M hM using congruence_matrix_integral U
  refine ⟨(Matrix.of M).det, ?_⟩
  have hA : LinearMap.toMatrix' (grid_linear_operator (U.map ((↑) : ℤ → ℂ))) = (Int.castRingHom ℂ).mapMatrix (Matrix.of M) :=
    Matrix.ext fun o q => by simp [hM]
  rw [← LinearMap.det_toMatrix', hA, ← RingHom.map_det]
  rfl

private theorem congruence_derivative_eq (V : Matrix (Fin g) (Fin g) ℂ) :
    weighted_matrix_action (fun τ => Vᵀ * τ * V) (fun _ => 1) = ⇑(LinearMap.toContinuousLinearMap (grid_linear_operator V)) :=
  rfl

theorem smooth_weighted_congruence (U : Matrix (Fin g) (Fin g) ℤ) :
    ContDiff ℂ ∞ (weighted_matrix_action (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) := by
  rw [congruence_derivative_eq]
  exact ContinuousLinearMap.contDiff _

theorem weighted_congruence_derivative {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (x : polynomial_grid g → ℂ) :
    LinearMap.det (fderiv ℂ (weighted_matrix_action (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) x :
        (polynomial_grid g → ℂ) →ₗ[ℂ] polynomial_grid g → ℂ) = 1 ∨
      LinearMap.det (fderiv ℂ (weighted_matrix_action (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) x :
        (polynomial_grid g → ℂ) →ₗ[ℂ] polynomial_grid g → ℂ) = -1 := by
  rw [congruence_derivative_eq, ContinuousLinearMap.fderiv, LinearMap.coe_toContinuousLinearMap]
  have hWV : (U⁻¹).map ((↑) : ℤ → ℂ) * U.map ((↑) : ℤ → ℂ) = 1 := by
    have h := congrArg (Int.castRingHom ℂ).mapMatrix (Matrix.nonsing_inv_mul U hU)
    rw [map_mul, map_one] at h
    exact h
  obtain ⟨n, hn⟩ := exists_int_det_congruence U
  obtain ⟨m, hm⟩ := exists_int_det_congruence U⁻¹
  have hnm : (n : ℂ) * m = 1 := by
    rw [← hn, ← hm, ← LinearMap.det_comp, congruence_comp_of_left_inverse hWV, LinearMap.det_id]
  have hnm' : n * m = 1 := by exact_mod_cast hnm
  rw [hn]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hnm' with h | h <;> simp [h]

end w_arith.AbelianHeights_1
