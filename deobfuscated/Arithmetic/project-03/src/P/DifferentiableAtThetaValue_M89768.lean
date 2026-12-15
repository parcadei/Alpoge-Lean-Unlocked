module

public import P.PeriodFrameValue_M35908

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private def augmented_derivative_matrix (f : Option (Fin g) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  Matrix.of fun s t => t.elim (f s z) fun j => fderiv ℂ (f s) z (Pi.single j 1)

private theorem linear_form_mul_vec_single (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (j : Fin g) : ℓ (A *ᵥ Pi.single j 1) = ∑ k, ℓ (Pi.single k 1) * A k j := by
  have wed_100 : A *ᵥ Pi.single j 1 = ∑ k, A k j • (Pi.single k 1 : Fin g → ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [wed_100, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private def upper_bordered_matrix_1 (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  (fromBlocks A 0 0 (1 : Matrix PUnit.{1} PUnit.{1} ℂ)).submatrix
    (Equiv.optionEquivSumPUnit.{0} (Fin g)) (Equiv.optionEquivSumPUnit.{0} (Fin g))

private theorem det_block_triangular_1 (A : Matrix (Fin g) (Fin g) ℂ) : (upper_bordered_matrix_1 A).det = A.det := by
  rw [upper_bordered_matrix_1, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one]

private theorem derivative_matrix_change_of_variables (f h : Option (Fin g) → (Fin g → ℂ) → ℂ)
    (e : (Fin g → ℂ) → ℂ) (ζ : Option (Fin g) → ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (hA : IsUnit A.det) (hf : ∀ s, DifferentiableAt ℂ (f s) z)
    (hh : ∀ s, DifferentiableAt ℂ (h s) (A *ᵥ z)) (he : DifferentiableAt ℂ e z)
    (heq : ∀ s w, h s (A *ᵥ w) = ζ s * (e w * f s w)) (h0 : (augmented_derivative_matrix f z).det = 0) :
    (augmented_derivative_matrix h (A *ᵥ z)).det = 0 := by
  let L : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hL : ∀ w, L w = A *ᵥ w := fun w => rfl
  have hderiv : ∀ s, (fderiv ℂ (h s) (A *ᵥ z)).comp L =
      ζ s • (e z • fderiv ℂ (f s) z + f s z • fderiv ℂ e z) := by
    intro s
    have h1 : HasFDerivAt (fun w => h s (L w)) ((fderiv ℂ (h s) (A *ᵥ z)).comp L) z :=
      (hh s).hasFDerivAt.comp z L.hasFDerivAt
    have h2 : HasFDerivAt (fun w => ζ s * (e w * f s w))
        (ζ s • (e z • fderiv ℂ (f s) z + f s z • fderiv ℂ e z)) z :=
      (he.hasFDerivAt.mul (hf s).hasFDerivAt).const_mul (ζ s)
    have h_loc_24996 : (fun w => h s (L w)) = fun w => ζ s * (e w * f s w) := by
      funext w
      rw [hL, heq]
    rw [h_loc_24996] at h1
    exact h1.unique h2
  let C : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun u t =>
    u.elim (t.elim (e z) fun j => fderiv ℂ e z (Pi.single j 1))
      fun k => t.elim 0 fun j => if k = j then e z else 0
  have h_loc_21243 : augmented_derivative_matrix h (A *ᵥ z) * upper_bordered_matrix_1 A =
      diagonal ζ * (augmented_derivative_matrix f z * C) := by
    ext s t
    rw [diagonal_mul]
    cases t with
    | none =>
      simp [augmented_derivative_matrix, upper_bordered_matrix_1, C, Matrix.mul_apply, Fintype.sum_option, heq, mul_comm]
    | some j =>
      have hj := congrArg (fun ℓ : (Fin g → ℂ) →L[ℂ] ℂ => ℓ (Pi.single j 1)) (hderiv s)
      simp only [ContinuousLinearMap.comp_apply, hL, linear_form_mul_vec_single] at hj
      simp [augmented_derivative_matrix, upper_bordered_matrix_1, C, Matrix.mul_apply, Fintype.sum_option, hj]
      ring
  have dif_105 := congrArg Matrix.det h_loc_21243
  rw [det_mul, det_mul, det_mul, h0, zero_mul, mul_zero, det_block_triangular_1] at dif_105
  exact (mul_eq_zero.mp dif_105).resolve_right hA.ne_zero

private theorem differentiable_at_theta_value (h_loc_22687 : mv_polynomial_elimination_hypothesis) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (c : Der_100 g M) (z : Fin g → ℂ) :
    DifferentiableAt ℂ (fun w => the_102 M τ w c) z := by
  obtain ⟨ε, hε, -, hc⟩ := h_loc_22687 g M τ hτ
  have hmem : Metric.ball (0 : upper_triangular_indices g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) ∈
      nhds ((0 : upper_triangular_indices g → ℂ), z) :=
    (Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self hε, Set.mem_univ z⟩
  have hd := ((hc c).contDiffAt hmem).differentiableAt (by norm_num)
  have hp : DifferentiableAt ℂ (fun w : Fin g → ℂ => ((0 : upper_triangular_indices g → ℂ), w)) z :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have := hd.comp z hp
  simpa [Function.comp_def, upper_triangular_deformation] using this

private theorem differentiable_quadratic_exponential (s : ℂ) (N : Matrix (Fin g) (Fin g) ℂ) :
    Differentiable ℂ fun w : Fin g → ℂ => s * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)) := by
  simp only [dotProduct, mulVec]
  fun_prop

theorem polynomial_transfer_estimate : period_frame_interpolation_condition := by
  intro hS hR hT h_loc_22687 int_109 g
  obtain ⟨c, hc, h_loc_10644⟩ := hR g
  obtain ⟨M₁, hM₁⟩ := int_109 g c hc
  refine ⟨2 * max M₁ 1, by positivity, fun M hM hdvd τ hτ z => ?_⟩
  have hM2 : 2 ∣ M := dvd_trans (dvd_mul_right 2 _) hdvd
  have hle : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  obtain ⟨γ, hγ, h_arg_13933⟩ := h_loc_10644 τ hτ
  have h_loc_7053 : Siegel_1 (siegel_transform γ τ) := (hS g γ hγ τ hτ).2.1
  obtain ⟨π, ζ, -, -, trace_bound_of_entry_bounds⟩ := hT g M hM2 γ hγ
  obtain ⟨s, A, N, -, hA, complex_function_pairing⟩ := trace_bound_of_entry_bounds τ hτ
  obtain ⟨J, blo_104⟩ := hM₁ M hle _ h_loc_7053 h_arg_13933 (A *ᵥ z)
  refine ⟨fun u => π.symm (J u), fun h0 => blo_104 ?_⟩
  exact derivative_matrix_change_of_variables (fun u w => the_102 M τ w (π.symm (J u)))
    (fun u w => the_102 M (siegel_transform γ τ) w (J u))
    (fun w => s * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w))) (fun u => ζ (π.symm (J u))) A z hA
    (fun u => differentiable_at_theta_value h_loc_22687 hτ _ z)
    (fun u => differentiable_at_theta_value h_loc_22687 h_loc_7053 _ _)
    ((differentiable_quadratic_exponential s N) z)
    (fun u w => by
      have hw := complex_function_pairing w (π.symm (J u))
      rw [Equiv.apply_symm_apply] at hw
      rw [hw]
      ring) h0

end w_arith.AbelianHeights_1
