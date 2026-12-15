import P.FactorialSmulAlternatingExpansion_M27288
import P.ExistsFinsetCoveringComplexRoots_M46058

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open MvPolynomial Matrix

variable {g k N q q' r : ℕ} {ι : Type} {X : ComplexTorusAction g k ⊤} {ψ : ι → period_coordinate_space (Fin g) →
    ℂ} {E : period_coordinate_space (Fin g) → ℂ}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem differentiable_at_line {t : ℝ} (h : period_transformation_law Ω t E)
    (a v : period_coordinate_space (Fin g)) :
    DifferentiableAt ℝ (fun s : ℝ => E (a + s • v)) 0 := by
  obtain ⟨f, hf, e⟩ := h
  have d : Differentiable ℂ fun s : ℂ =>
      complex_phase (t * ((complexify_vector_1 a.1 + s • complexify_vector_1 v.1) ⬝ᵥ
        (period_vector Ω a + s • period_vector Ω v))) * f (period_vector Ω a + s • period_vector Ω v) :=
    (differentiable_complex_phase.comp (by unfold dotProduct; fun_prop)).mul (hf.comp (by fun_prop))
  simpa only [e, period_vector_add, period_map_real_smul, Prod.fst_add, Prod.smul_fst, complexify_add_1,
    complexify_smul] using
    (d ((0 : ℝ) : ℂ)).hasDerivAt.comp_ofReal.differentiableAt

private theorem alternating_expansion_smul {T T' : Matrix ι (Option (Fin g)) ℂ} {α β : ℂ} {γ : Fin g → ℂ}
    (h₀ : ∀ l, T' l none = α * T l none) (h₁ : ∀ l i,
      T' l (some i) = β * T l (some i) + γ i * T l none) :
    factorial_smul_alternating_expansion T' = (α * β ^ g) • factorial_smul_alternating_expansion T := by
  funext I
  have e₁ : T'.submatrix I id = of fun r j => j.elim α (fun _ => 1) *
      (of fun r j => j.elim (T (I r) none) fun i => T' (I r) (some i)) r j := by
    ext r (_ | i) <;> simp [h₀]
  have e₂ : (of fun r (j : Option (Fin g)) => j.elim (T (I r) none) fun i =>
    T' (I r) (some i)).det =
      (of fun r (j : Option (Fin g)) => j.elim 1 (fun _ => β) * T.submatrix I id r j).det := by
    refine (det_transpose _).symm.trans
      ((det_eq_of_forall_row_eq_smul_add_const (fun j => j.elim 0 γ) none rfl ?_).trans
        (det_transpose _))
    rintro (_ | i) r <;> simp [h₁]
  rw [factorial_smul_alternating_expansion, e₁, det_mul_row, e₂, det_mul_row]
  simp [factorial_smul_alternating_expansion, mul_assoc]

theorem sum_pderiv_mul_augmented_eq_zero [Fintype ι] (h : ∀ l, period_transformation_law Ω q (ψ l))
    {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ a, eval (ψ · a) Q = 0) (a j) :
      ∑ l, eval (ψ · a) (pderiv l Q) * augmented_derivative_matrix_2 ψ a l j = 0 := by
  obtain _ | i := j
  · have e := congrArg (eval (ψ · a)) hQ.sum_X_mul_pderiv
    simpa [augmented_derivative_matrix_2, zero, mul_comm] using e
  · have e := aeval_along_affine_line (x := fun (s : ℝ) l => ψ l (a + s • (0, Pi.single i 1)))
      (fun l => (differentiable_at_line (h l) a _).hasDerivAt) Q
    simp only [zero, zero_smul, add_zero] at e
    exact e.unique (hasDerivAt_const _ _)

theorem augmented_derivative_weighted_sum {α : Type} [Fintype α] {φ : α → ι → period_coordinate_space (Fin g) → ℂ} (h : ∀ u l,
    period_transformation_law Ω q (φ u l)) (w : α → ι → ℂ)
    (a l j) : augmented_derivative_matrix_2 (fun l x => ∑ u, w u l * φ u l x) a l j = ∑ u,
      w u l * augmented_derivative_matrix_2 (φ u) a l j := by
  obtain _ | i := j
  · rfl
  · exact (HasDerivAt.fun_sum fun u _ => (differentiable_at_line (h u l) a _).hasDerivAt.const_mul
      (w u l)).deriv

theorem alternating_derivative_scaling (h : ∀ l, period_transformation_law Ω q (ψ l))
    (hE : period_transformation_law Ω q' E) (a) :
    factorial_smul_alternating_expansion (augmented_derivative_matrix_2 (fun l x => ψ l x * E x) a) = E a ^ (g + 1) • factorial_smul_alternating_expansion (augmented_derivative_matrix_2 ψ a) := by
  rw [pow_succ']
  refine alternating_expansion_smul (γ := fun i => deriv (fun s : ℝ => E (a + s • (0, Pi.single i 1))) 0)
    (fun l => mul_comm _ _) fun l i => ?_
  refine ((differentiable_at_line (h l) a _).hasDerivAt.fun_mul
    (differentiable_at_line hE a _).hasDerivAt).deriv.trans ?_
  simp only [augmented_derivative_matrix_2, of_apply, Option.elim, zero_smul, add_zero]
  ring

private theorem linear_form_phase_identity (h : is_period_matrix Ω) (a : period_coordinate_space (Fin g)) (i : Fin g)
    (b : paired_residue_indices (Fin g) N) :
    HasDerivAt (fun s : ℝ => exi_109 N Ω (a + (0, Pi.single i s)) b)
      (2 * Real.pi * Complex.I * valuation_comparison_of_linear_forms N Ω a b (some i) +
      -(Real.pi * Complex.I * a.1 i) * valuation_comparison_of_linear_forms N Ω a b none) 0 := by
  have d := (has_deriv_at_complex_phase (((hasDerivAt_id (0 : ℂ)).const_mul (-(a.1 i : ℂ))).const_add
    (real_pairing (residue_period_coordinates b) a : ℂ))).fun_mul
    (adjoint_orbit_dot_product_identity h (a + residue_period_coordinates b) i)
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal using 1
  · funext s
    have e : complexify_vector_1 (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [complexify_vector_1, Pi.single_apply]
      split_ifs <;> simp
    simp only [exi_109, valuation_comparison_of_linear_forms, of_apply, period_coordinate_2, Option.elim, one_mul, ← tsum_mul_left,
      ← complex_phase_add]
    refine tsum_congr fun l => congrArg complex_phase ?_
    simp only [real_pairing, Prod.fst_add, Prod.snd_add, add_zero, complexify_add_1, e,
      dotProduct_add, dotProduct_single,
      Pi.add_apply, id]
    push_cast
    ring
  · simp only [valuation_comparison_of_linear_forms, of_apply, id, Complex.ofReal_zero, mul_zero, add_zero]
    rw [period_coordinate_2, period_coordinate_2]
    simp only [Option.elim, one_mul]
    ring

theorem tangent_scaled_argument (h : is_period_matrix Ω) (N₀ : N ≠ 0) (a) : ∃ c : ℂ, c ≠ 0 ∧
    factorial_smul_alternating_expansion (augmented_derivative_matrix_2 (fun b x => exi_109 N Ω ((N : ℝ) • x) b) a) = c • tangent_1 N Ω
      ((N : ℝ) • a) := by
  refine ⟨1 * (N * (2 * Real.pi * Complex.I)) ^ g,
    mul_ne_zero one_ne_zero
      (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 N₀) Complex.two_pi_I_ne_zero)),
    alternating_expansion_smul (T := valuation_comparison_of_linear_forms N Ω ((N : ℝ) • a)) (γ := fun i =>
      N * -(Real.pi * Complex.I * ((N : ℝ) • a).1 i))
      (fun b => (one_mul _).symm) fun b i => ?_⟩
  have d := HasDerivAt.scomp (0 : ℝ) (h := fun s : ℝ => (N : ℝ) * s)
    (by simpa only [mul_zero] using linear_form_phase_identity h ((N : ℝ) • a) i b)
      ((hasDerivAt_id (0 : ℝ)).const_mul (N : ℝ))
  have e (s : ℝ) :
    (N : ℝ) • (a + s • (0, Pi.single i 1)) = (N : ℝ) • a + (0, Pi.single i (N * s)) := by
    ext u <;> simp [Pi.single_apply]
  simp only [augmented_derivative_matrix_2, of_apply, Option.elim, e]
  refine d.deriv.trans ?_
  rw [Complex.real_smul]
  push_cast
  ring

private theorem exists_period_preserving_embedding (N₀ : N ≠ 0) (hN : Even N) :
    ∃ e : paired_residue_indices (Fin g) 2 → paired_residue_indices (Fin g) N, ∀ b,
    residue_period_coordinates (e b) = residue_period_coordinates b := by
  obtain ⟨m, rfl⟩ := hN.two_dvd
  have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul N₀)
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀.ne'
  refine ⟨fun b => (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
    fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩), fun b => ?_⟩
  ext i <;> simp only [residue_period_coordinates, Nat.cast_mul, mul_div_mul_right _ _ m₁]

theorem matrix_condition_of_even (N₀ : N ≠ 0) (hN : Even N) : level_dimension_condition g N := by
  intro Ω h a zero
  obtain ⟨e, he⟩ := exists_period_preserving_embedding (g := g) N₀ hN
  refine matrix_condition_at_two g Ω h a (funext fun I => Eq.trans (congrArg det ?_) (congrFun zero (e ∘ I)))
  ext r j
  simp only [valuation_comparison_of_linear_forms, submatrix_apply, of_apply, Function.comp_apply, he]

theorem period_difference_of_projective_eq (h : is_period_matrix Ω) (N₀ : N ≠ 0) (hN : Even N)
    {a a' : period_coordinate_space (Fin g)} {c : ℂ}
    (e : exi_109 N Ω a = c • exi_109 N Ω a') : ∃ l, a = a' + period_lattice_vector l := by
  obtain ⟨f, hf⟩ := exists_period_preserving_embedding (g := g) N₀ hN
  have key (x : period_coordinate_space (Fin g)) (b) :
    theta_period_value 2 Ω ((2 : ℝ)⁻¹ • x) b = exi_109 N Ω x (f b) := by
    rw [period_coordinate_eval_eq h, hf, theta_period_value, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  obtain ⟨l, hl⟩ := h.exists_period_of_theta_proportional (a := (2 : ℝ)⁻¹ • a) (a' :=
    (2 : ℝ)⁻¹ • a') (c := c) (funext fun b => by
    rw [Pi.smul_apply, key, key, e, Pi.smul_apply])
  refine ⟨(2 : ℤ) • l, ?_⟩
  rw [period_lattice_vector_zsmul, Int.cast_ofNat, ← smul_inv_smul₀ (two_ne_zero (α := ℝ)) a, hl, smul_add,
    smul_inv_smul₀ two_ne_zero]

end NumberFieldEmbeddings_1
