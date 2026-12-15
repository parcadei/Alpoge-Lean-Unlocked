import Mathlib
import P.DifferentialHeightData_M94773
import P.CoefficientNormEstimate_M19542
import P.ExistsCommonPolynomialDenominator_M63649
import P.DifferentialHeightDataMono_M70020
import P.BinaryPolynomialRelations_M87296
import P.ArithmeticPolynomialEstimate_M06889
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix

variable {g : ℕ}

private lemma real_matrix_of_int_mul_3 {κ : Type} [Fintype κ] (A B : Matrix κ κ ℤ) :
    real_matrix_of_int (A * B) = real_matrix_of_int A * real_matrix_of_int B := by
  unfold real_matrix_of_int
  exact Matrix.map_mul (f := Int.castRingHom ℝ) (L := A) (M := B)

private lemma real_matrix_of_int_one {κ : Type} [DecidableEq κ] : real_matrix_of_int (1 : Matrix κ κ ℤ) = 1 := by
  unfold real_matrix_of_int
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma complex_matrix_preserves_symplectic_form (γ : GermExpressionBound g) :
    (real_matrix_of_int γ.1)ᵀ * J (Fin g) ℝ * real_matrix_of_int γ.1 = J (Fin g) ℝ := by
  have h := congrArg (fun M : upper_half_plane_relation g ℤ => M.map (Int.castRingHom ℝ))
    (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, transpose_map, map_J] at h
  simpa [real_matrix_of_int] using h

private lemma to_real_int_matrix (A : upper_half_plane_relation g ℤ) : toR (exists_derivation_over_algebraic_extension A) = real_matrix_of_int A := by
  ext i j
  simp [toR, exists_derivation_over_algebraic_extension, real_matrix_of_int]

theorem dominates_ackermann_1 : DominatesAckermann := by
  intro g c hc
  obtain ⟨c', hc', integral_polynomial_data_1⟩ := binary_polynomial_relations g c hc
  obtain ⟨C, hC⟩ := arithmetic_polynomial_estimate (power_series_order_ideal g ⊕ power_series_order_ideal g) c' hc'
  have hν : (0 : ℝ) < 4 * g + 1 := by positivity
  have key : ∀ γ ∈ {γ : GermExpressionBound g | ∃ τ, Med_100 c τ ∧ Med_100 c (arithmeticAction_1 γ.1 τ)}, ∀ i j,
      |(γ.1 i j : ℝ)| ≤ C * (4 * g + 1) := by
    rintro γ ⟨τ, hτ, h_loc_7053⟩ i j
    obtain ⟨hW, -⟩ := integral_polynomial_data_1 τ hτ
    obtain ⟨hW', -⟩ := integral_polynomial_data_1 _ h_loc_7053
    have hP := ((type_a_root_relations_1 _ _ c' (finite_type_of_open_fiber_point τ) _ hc' hW).2 (finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ)) _ hW').2
    set G := real_matrix_of_int γ.1 with hG
    set H := real_matrix_of_int (γ⁻¹).1 with hH
    set K := complex_of_rooted_direction_system τ with hK
    have hGH : G * H = 1 := by
      rw [hG, hH, ← real_matrix_of_int_mul_3, ← real_matrix_of_int_one]
      exact congrArg (fun γ : GermExpressionBound g => real_matrix_of_int γ.1) (mul_inv_cancel γ)
    have hHG : H * G = 1 := by
      rw [hG, hH, ← real_matrix_of_int_mul_3, ← real_matrix_of_int_one]
      exact congrArg (fun γ : GermExpressionBound g => real_matrix_of_int γ.1) (inv_mul_cancel γ)
    obtain ⟨h_arg_12761, h_arg_10159, -, h_arg_396⟩ := nondegenerate_matrix_conditions_hold g
    have hcx : complex_of_rooted_direction_system (arithmeticAction_1 γ.1 τ) = G * K * H := by
      rw [h_arg_12761, (h_arg_396 _ (h_arg_10159 γ).1).2 τ hτ.1 |>.2.1, to_real_int_matrix, inv_eq_right_inv hGH]
    have hS := complex_matrix_preserves_symplectic_form γ
    rw [← hG] at hS
    have h_le_8722 : Hᵀ * J (Fin g) ℝ = J (Fin g) ℝ * G := by
      calc Hᵀ * J (Fin g) ℝ = Hᵀ * ((Gᵀ * J (Fin g) ℝ) * G) := by rw [hS]
        _ = (G * H)ᵀ * J (Fin g) ℝ * G := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = J (Fin g) ℝ * G := by rw [hGH, transpose_one, Matrix.one_mul]
    have h1 : Gᵀ * finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ) = finite_type_of_open_fiber_point τ * H := by
      simp only [finite_type_of_open_fiber_point, hcx, ← hK]
      calc Gᵀ * -(J (Fin g) ℝ * (G * K * H)) = -((Gᵀ * J (Fin g) ℝ * G) * K * H) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(J (Fin g) ℝ * K) * H := by rw [hS, Matrix.neg_mul]
    have h2 : Hᵀ * finite_type_of_open_fiber_point τ = finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ) * G := by
      simp only [finite_type_of_open_fiber_point, hcx, ← hK]
      calc Hᵀ * -(J (Fin g) ℝ * K) = -((Hᵀ * J (Fin g) ℝ) * K) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(J (Fin g) ℝ * (G * K * H)) * G := by
            rw [h_le_8722, Matrix.neg_mul]
            simp only [Matrix.mul_assoc, hHG, Matrix.mul_one]
    set A : Matrix (power_series_order_ideal g ⊕ power_series_order_ideal g) (power_series_order_ideal g ⊕ power_series_order_ideal g) ℤ := fromBlocks 0 (γ⁻¹).1 γ.1 0 with hA
    set P := fromBlocks (finite_type_of_open_fiber_point τ) 0 0 (finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ)) with h_loc_20177
    have hR : real_matrix_of_int A = fromBlocks 0 H G 0 := by
      simp only [hA, hG, hH, real_matrix_of_int, fromBlocks_map, Matrix.map_zero _ Int.cast_zero]
    have hcomm : (real_matrix_of_int A)ᵀ * P = P * real_matrix_of_int A := by
      rw [hR, h_loc_20177, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
      simp [h1, h2]
    have h_loc_4634 : real_matrix_of_int A * real_matrix_of_int A = 1 := by
      rw [hR, fromBlocks_multiply]
      simp [hGH, hHG]
    obtain ⟨coefficient_norm_4, -⟩ := coefficient_norm_estimate g
    have dif_105 : IsUnit P.det := by
      rw [h_loc_20177, det_fromBlocks_zero₂₁, (coefficient_norm_4 τ hτ.1).2.2.2.1, (coefficient_norm_4 _ h_loc_7053.1).2.2.2.1, mul_one]
      exact isUnit_one
    have trace_bound_of_entry_bounds : ((real_matrix_of_int A)ᵀ * P * real_matrix_of_int A * P⁻¹).trace ≤ 4 * g + 1 := by
      rw [hcomm, Matrix.mul_assoc P, h_loc_4634, Matrix.mul_one, mul_nonsing_inv P dif_105, trace_one]
      simp only [Fintype.card_sum, Fintype.card_fin]
      push_cast
      linarith
    have hlo_136 : P⁻¹ * (real_matrix_of_int A)ᵀ * P ∈ Submodule.span ℝ (real_matrix_of_int '' {A}) := by
      rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, nonsing_inv_mul P dif_105, Matrix.one_mul]
      exact Submodule.subset_span (Set.mem_image_of_mem _ rfl)
    have hb := hC P _ _ {A} hP hν (by rintro B rfl; exact trace_bound_of_entry_bounds) A rfl hlo_136 (Sum.inr i) (Sum.inl j)
    simpa [hA] using hb
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (4 * g + 1))
  have hfin : ((Set.univ : Set (power_series_order_ideal g)).pi fun _ =>
      (Set.univ : Set (power_series_order_ideal g)).pi fun _ => Set.Icc (-(N : ℤ)) N).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hfin.preimage (f := fun γ : GermExpressionBound g => (γ.1 : power_series_order_ideal g → power_series_order_ideal g → ℤ))
    Subtype.val_injective.injOn).subset ?_
  intro γ hγ i _ j _
  have h := (key γ hγ i j).trans hN
  rw [Set.mem_Icc, ← abs_le]
  exact_mod_cast h

end SiegelGeometry
