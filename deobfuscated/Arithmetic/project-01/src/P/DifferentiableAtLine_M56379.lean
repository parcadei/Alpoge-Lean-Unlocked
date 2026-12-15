import P.FactorialSmulAlternatingExpansion_M34288
import P.MemPeriodLatticeIff_M06372

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K MvPolynomial Matrix

variable {g k N q q' r : ℕ} {ι : Type} {X : ComplexTorusAction g k ⊤} {ψ : ι → V (Fin g) → ℂ} {E : V (Fin g) → ℂ}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem differentiable_at_line {t : ℝ} (h : DifferentiablePointGerm Ω t E) (a v : V (Fin g)) :
    DifferentiableAt ℝ (fun s : ℝ => E (a + s • v)) 0 := by
  obtain ⟨f, hf, e⟩ := h
  have d : Differentiable ℂ fun s : ℂ =>
      ex (t * ((complex_of_rooted_direction_system a.1 + s • complex_of_rooted_direction_system v.1) ⬝ᵥ (eve_101 Ω a + s • eve_101 Ω v))) * f (eve_101 Ω a + s • eve_101 Ω v) :=
    (differentiable_ex_2.comp (by unfold dotProduct; fun_prop)).mul (hf.comp (by fun_prop))
  simpa only [e, scale_estimate_add, scale_estimate_real_smul, Prod.fst_add, Prod.smul_fst, transcendence_estimate_add, valuation_estimate_smul] using
    (d ((0 : ℝ) : ℂ)).hasDerivAt.comp_ofReal.differentiableAt

private theorem alternating_expansion_smul {T T' : Matrix ι (Option (Fin g)) ℂ} {α β : ℂ} {γ : Fin g → ℂ}
    (h₀ : ∀ l, T' l none = α * T l none) (h₁ : ∀ l i, T' l (some i) = β * T l (some i) + γ i * T l none) :
    factorial_smul_alternating_expansion T' = (α * β ^ g) • factorial_smul_alternating_expansion T := by
  funext I
  have e₁ : T'.submatrix I id = of fun r j => j.elim α (fun _ => 1) *
      (of fun r j => j.elim (T (I r) none) fun i => T' (I r) (some i)) r j := by
    ext r (_ | i) <;> simp [h₀]
  have e₂ : (of fun r (j : Option (Fin g)) => j.elim (T (I r) none) fun i => T' (I r) (some i)).det =
      (of fun r (j : Option (Fin g)) => j.elim 1 (fun _ => β) * T.submatrix I id r j).det := by
    refine (det_transpose _).symm.trans
      ((det_eq_of_forall_row_eq_smul_add_const (fun j => j.elim 0 γ) none rfl ?_).trans (det_transpose _))
    rintro (_ | i) r <;> simp [h₁]
  rw [factorial_smul_alternating_expansion, e₁, det_mul_row, e₂, det_mul_row]
  simp [factorial_smul_alternating_expansion, mul_assoc]

theorem sum_pderiv_mul_augmented_eq_zero [Fintype ι] (h : ∀ l, DifferentiablePointGerm Ω q (ψ l)) {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ a, eval (ψ · a) Q = 0) (a j) : ∑ l, eval (ψ · a) (pderiv l Q) * augmented_derivative_matrix_2 ψ a l j = 0 := by
  obtain _ | i := j
  · have e := congrArg (eval (ψ · a)) hQ.sum_X_mul_pderiv
    simpa [augmented_derivative_matrix_2, zero, mul_comm] using e
  · have e := aeval_along_affine_line (x := fun (s : ℝ) l => ψ l (a + s • (0, Pi.single i 1)))
      (fun l => (differentiable_at_line (h l) a _).hasDerivAt) Q
    simp only [zero, zero_smul, add_zero] at e
    exact e.unique (hasDerivAt_const _ _)

theorem augmented_derivative_weighted_sum {α : Type} [Fintype α] {φ : α → ι → V (Fin g) → ℂ} (h : ∀ u l, DifferentiablePointGerm Ω q (φ u l)) (w : α → ι → ℂ)
    (a l j) : augmented_derivative_matrix_2 (fun l x => ∑ u, w u l * φ u l x) a l j = ∑ u, w u l * augmented_derivative_matrix_2 (φ u) a l j := by
  obtain _ | i := j
  · rfl
  · exact (HasDerivAt.fun_sum fun u _ => (differentiable_at_line (h u l) a _).hasDerivAt.const_mul (w u l)).deriv

theorem alternating_derivative_scaling (h : ∀ l, DifferentiablePointGerm Ω q (ψ l)) (hE : DifferentiablePointGerm Ω q' E) (a) :
    factorial_smul_alternating_expansion (augmented_derivative_matrix_2 (fun l x => ψ l x * E x) a) = E a ^ (g + 1) • factorial_smul_alternating_expansion (augmented_derivative_matrix_2 ψ a) := by
  rw [pow_succ']
  refine alternating_expansion_smul (γ := fun i => deriv (fun s : ℝ => E (a + s • (0, Pi.single i 1))) 0)
    (fun l => mul_comm _ _) fun l i => ?_
  refine ((differentiable_at_line (h l) a _).hasDerivAt.fun_mul (differentiable_at_line hE a _).hasDerivAt).deriv.trans ?_
  simp only [augmented_derivative_matrix_2, of_apply, Option.elim, zero_smul, add_zero]
  ring

private theorem linear_form_phase_identity (h : Adj_101 Ω) (a : V (Fin g)) (i : Fin g) (b : FiniteRelationWitnesses (Fin g) N) :
    HasDerivAt (fun s : ℝ => exi_109 N Ω (a + (0, Pi.single i s)) b) (2 * Real.pi * Complex.I * valuation_comparison_of_linear_forms N Ω a b (some i) +
      -(Real.pi * Complex.I * a.1 i) * valuation_comparison_of_linear_forms N Ω a b none) 0 := by
  have d := (AnalyticDifferentials.has_deriv_at_phase_comp (((hasDerivAt_id (0 : ℂ)).const_mul (-(a.1 i : ℂ))).const_add (sym (field_range_le_of_ratios_generate b) a : ℂ))).fun_mul
    (adjoint_orbit_dot_product_identity h (a + field_range_le_of_ratios_generate b) i)
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal using 1
  · funext s
    have e : complex_of_rooted_direction_system (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [complex_of_rooted_direction_system, Pi.single_apply]
      split_ifs <;> simp
    simp only [exi_109, valuation_comparison_of_linear_forms, of_apply, exists_glued_residue_data, Option.elim, one_mul, ← tsum_mul_left, ← ex_add]
    refine tsum_congr fun l => congrArg ex ?_
    simp only [sym, Prod.fst_add, Prod.snd_add, add_zero, transcendence_estimate_add, e, dotProduct_add, dotProduct_single,
      Pi.add_apply, id]
    push_cast
    ring
  · simp only [valuation_comparison_of_linear_forms, of_apply, id, Complex.ofReal_zero, mul_zero, add_zero]
    rw [exists_glued_residue_data, exists_glued_residue_data]
    simp only [Option.elim, one_mul]
    ring

theorem tangent_scaled_argument (h : Adj_101 Ω) (N₀ : N ≠ 0) (a) : ∃ c : ℂ, c ≠ 0 ∧
    factorial_smul_alternating_expansion (augmented_derivative_matrix_2 (fun b x => exi_109 N Ω ((N : ℝ) • x) b) a) = c • tangent_1 N Ω ((N : ℝ) • a) := by
  refine ⟨1 * (N * (2 * Real.pi * Complex.I)) ^ g,
    mul_ne_zero one_ne_zero (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 N₀) Complex.two_pi_I_ne_zero)),
    alternating_expansion_smul (T := valuation_comparison_of_linear_forms N Ω ((N : ℝ) • a)) (γ := fun i => N * -(Real.pi * Complex.I * ((N : ℝ) • a).1 i))
      (fun b => (one_mul _).symm) fun b i => ?_⟩
  have d := HasDerivAt.scomp (0 : ℝ) (h := fun s : ℝ => (N : ℝ) * s)
    (by simpa only [mul_zero] using linear_form_phase_identity h ((N : ℝ) • a) i b) ((hasDerivAt_id (0 : ℝ)).const_mul (N : ℝ))
  have e (s : ℝ) : (N : ℝ) • (a + s • (0, Pi.single i 1)) = (N : ℝ) • a + (0, Pi.single i (N * s)) := by
    ext u <;> simp [Pi.single_apply]
  simp only [augmented_derivative_matrix_2, of_apply, Option.elim, e]
  refine d.deriv.trans ?_
  rw [Complex.real_smul]
  push_cast
  ring

private theorem exists_even_level_reindexing (N₀ : N ≠ 0) (hN : Even N) : ∃ e : FiniteRelationWitnesses (Fin g) 2 → FiniteRelationWitnesses (Fin g) N, ∀ b, field_range_le_of_ratios_generate (e b) = field_range_le_of_ratios_generate b := by
  obtain ⟨m, rfl⟩ := hN.two_dvd
  have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul N₀)
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀.ne'
  refine ⟨fun b => (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
    fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩), fun b => ?_⟩
  ext i <;> simp only [field_range_le_of_ratios_generate, Nat.cast_mul, mul_div_mul_right _ _ m₁]

theorem matrix_condition_of_even (N₀ : N ≠ 0) (hN : Even N) : level_dimension_condition g N := by
  intro Ω h a zero
  obtain ⟨e, he⟩ := exists_even_level_reindexing (g := g) N₀ hN
  refine matrix_condition_at_two g Ω h a (funext fun I => Eq.trans (congrArg det ?_) (congrFun zero (e ∘ I)))
  ext r j
  simp only [valuation_comparison_of_linear_forms, submatrix_apply, of_apply, Function.comp_apply, he]

theorem generic_points_differ_by_lattice_vector (h : Adj_101 Ω) (N₀ : N ≠ 0) (hN : Even N) {a a' : V (Fin g)} {c : ℂ}
    (e : exi_109 N Ω a = c • exi_109 N Ω a') : ∃ l, a = a' + exists_kernel_vector_or_bounded_multiplier l := by
  obtain ⟨f, hf⟩ := exists_even_level_reindexing (g := g) N₀ hN
  have key (x : V (Fin g)) (b) : ComplexArithmetic.K.exi_110 2 Ω ((2 : ℝ)⁻¹ • x) b = exi_109 N Ω x (f b) := by
    rw [generic_point_eq_orbit_eval h, hf, ComplexArithmetic.K.exi_110, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  obtain ⟨l, hl⟩ := h.has_lattice_difference_of_proportional (a := (2 : ℝ)⁻¹ • a) (a' := (2 : ℝ)⁻¹ • a') (c := c) (funext fun b => by
    rw [Pi.smul_apply, key, key, e, Pi.smul_apply])
  refine ⟨(2 : ℤ) • l, ?_⟩
  rw [AdjointGeneratingTriple.period_pair_smul_1, Int.cast_ofNat, ← smul_inv_smul₀ (two_ne_zero (α := ℝ)) a, hl, smul_add, smul_inv_smul₀ two_ne_zero]

end NumberFieldEmbeddings_1
