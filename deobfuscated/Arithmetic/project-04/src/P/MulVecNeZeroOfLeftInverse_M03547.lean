import P.OneMatrixAction_M98669

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1
namespace M
open Polynomial NumberFieldPolynomials_1.RationalBoxApproximation Filter Topology Height
open scoped Classical

variable {K : Type} [Field K] {de : ℕ}

theorem matrix_substitution_is_homogeneous (M : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    (matrix_substitution_1 M i).IsHomogeneous 1 := by
  unfold matrix_substitution_1
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X _ _

theorem homogeneous_matrix_substitution (M : Matrix (Fin 2) (Fin 2) K) {P : MvPolynomial (Fin 2) K}
    (hP : P.IsHomogeneous de) : (MvPolynomial.bind₁ (matrix_substitution_1 M) P).IsHomogeneous de := by
  have := hP.aeval (matrix_substitution_1 M) (matrix_substitution_is_homogeneous M)
  rwa [one_mul] at this

theorem homogeneous_transform_binary_pair (u : GL (Fin 2) K) (f : HomogeneousBinaryMap K de) (i : Fin 2) :
    (transform_binary_pair_1 u f.F f.G i).IsHomogeneous de :=
  ((homogeneous_matrix_substitution _ f.first_coordinate_spec).C_mul _).add ((homogeneous_matrix_substitution _ f.second_coordinate_spec).C_mul _)

theorem aeval_matrix_substitution_2 {Ω : Type*} [CommRing Ω] [Algebra K Ω] (M : Matrix (Fin 2) (Fin 2) K)
    (P : MvPolynomial (Fin 2) K) (v : Fin 2 → Ω) :
    MvPolynomial.aeval v (MvPolynomial.bind₁ (matrix_substitution_1 M) P) =
      MvPolynomial.aeval (((algebraMap K Ω).mapMatrix M).mulVec v) P := by
  have hw : (fun i => MvPolynomial.aeval v (matrix_substitution_1 M i)) =
      ((algebraMap K Ω).mapMatrix M).mulVec v := by
    funext i
    simp [matrix_substitution_1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [MvPolynomial.aeval_bind₁, hw]

theorem eval_bind_matrix_substitution (M : Matrix (Fin 2) (Fin 2) K) (P : MvPolynomial (Fin 2) K)
    (w : Fin 2 → K) :
    MvPolynomial.eval w (MvPolynomial.bind₁ (matrix_substitution_1 M) P) = MvPolynomial.eval (M.mulVec w) P := by
  have hw : (fun i => MvPolynomial.eval₂Hom (RingHom.id K) w (matrix_substitution_1 M i)) = M.mulVec w := by
    funext i
    simp [matrix_substitution_1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change MvPolynomial.eval₂Hom (RingHom.id K) w (MvPolynomial.bind₁ (matrix_substitution_1 M) P) =
    MvPolynomial.eval₂Hom (RingHom.id K) (M.mulVec w) P
  rw [MvPolynomial.eval₂Hom_bind₁, hw]

theorem conjugate_action_formula (u : GL (Fin 2) K) (f : HomogeneousBinaryMap K de) (w : Fin 2 → K) (i : Fin 2) :
    MvPolynomial.eval w (transform_binary_pair_1 u f.F f.G i) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec
        (f.arithmeticAction_1 (((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec w)) i := by
  simp [transform_binary_pair_1, eval_bind_matrix_substitution, HomogeneousBinaryMap.arithmeticAction_1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem eval_transform_binary_pair (u : GL (Fin 2) K) (f : HomogeneousBinaryMap K de) (v : Fin 2 → AlgebraicClosure K)
    (i : Fin 2) :
    MvPolynomial.aeval v (transform_binary_pair_1 u f.F f.G i) =
      ((algebraMap K (AlgebraicClosure K)).mapMatrix (u : Matrix (Fin 2) (Fin 2) K)).mulVec
        ![MvPolynomial.aeval (((algebraMap K (AlgebraicClosure K)).mapMatrix
            ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).mulVec v) f.F,
          MvPolynomial.aeval (((algebraMap K (AlgebraicClosure K)).mapMatrix
            ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).mulVec v) f.G] i := by
  rw [transform_binary_pair_1, map_add, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
    aeval_matrix_substitution_2, aeval_matrix_substitution_2]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem mul_vec_ne_zero_of_left_inverse {Ω : Type*} [Field Ω] (A B : Matrix (Fin 2) (Fin 2) Ω) (h : B * A = 1)
    (z : Fin 2 → Ω) (hz : z ≠ 0) : A.mulVec z ≠ 0 := by
  intro h0
  apply hz
  rw [← Matrix.one_mulVec z, ← h, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

theorem mul_vec_ne_zero_coordinate {Ω : Type*} [Field Ω] (A B : Matrix (Fin 2) (Fin 2) Ω) (h : B * A = 1)
    (z : Fin 2 → Ω) (hz : z ≠ 0) : A.mulVec z 0 ≠ 0 ∨ A.mulVec z 1 ≠ 0 := by
  by_contra hc
  simp only [not_or, ne_eq, not_not] at hc
  apply mul_vec_ne_zero_of_left_inverse A B h z hz
  funext i
  fin_cases i
  · simpa using hc.1
  · simpa using hc.2

theorem transformed_binary_pair_nonvanishing (u : GL (Fin 2) K) (f : HomogeneousBinaryMap K de) (v : Fin 2 → AlgebraicClosure K)
    (wed_100 : v ≠ 0) : MvPolynomial.aeval v (transform_binary_pair_1 u f.F f.G 0) ≠ 0 ∨
      MvPolynomial.aeval v (transform_binary_pair_1 u f.F f.G 1) ≠ 0 := by
  rw [eval_transform_binary_pair, eval_transform_binary_pair]
  apply mul_vec_ne_zero_coordinate _ ((algebraMap K (AlgebraicClosure K)).mapMatrix
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) (by rw [← map_mul, Units.inv_mul, map_one])
  intro h0
  have hw := mul_vec_ne_zero_of_left_inverse ((algebraMap K (AlgebraicClosure K)).mapMatrix
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K))
    ((algebraMap K (AlgebraicClosure K)).mapMatrix (u : Matrix (Fin 2) (Fin 2) K))
    (by rw [← map_mul, Units.mul_inv, map_one]) v wed_100
  rcases f.eq_zero_of_residue_pairings _ hw with h | h
  · exact h (by simpa using congrFun h0 0)
  · exact h (by simpa using congrFun h0 1)

def conj (f : HomogeneousBinaryMap K de) (u : GL (Fin 2) K) : HomogeneousBinaryMap K de where
  F := transform_binary_pair_1 u f.F f.G 0
  G := transform_binary_pair_1 u f.F f.G 1
  first_coordinate_spec := homogeneous_transform_binary_pair u f 0
  second_coordinate_spec := homogeneous_transform_binary_pair u f 1
  eq_zero_of_residue_pairings v wed_100 := transformed_binary_pair_nonvanishing u f v wed_100

theorem arithmetic_action_conjugation (f : HomogeneousBinaryMap K de) (u : GL (Fin 2) K) (w : Fin 2 → K) :
    (conj f u).arithmeticAction_1 w = (u : Matrix (Fin 2) (Fin 2) K).mulVec
      (f.arithmeticAction_1 (((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec w)) := by
  funext i
  fin_cases i
  · exact conjugate_action_formula u f w 0
  · exact conjugate_action_formula u f w 1

theorem arithmetic_action_equivariant (f : HomogeneousBinaryMap K de) (u : GL (Fin 2) K) (v : Fin 2 → K) :
    (conj f u).arithmeticAction_1 ((u : Matrix (Fin 2) (Fin 2) K).mulVec v) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec (f.arithmeticAction_1 v) := by
  rw [arithmetic_action_conjugation, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

theorem iterate_conj_mul_vec (f : HomogeneousBinaryMap K de) (u : GL (Fin 2) K) (v : Fin 2 → K) (n : ℕ) :
    (conj f u).arithmeticAction_1^[n] ((u : Matrix (Fin 2) (Fin 2) K).mulVec v) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec (f.arithmeticAction_1^[n] v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, arithmetic_action_equivariant, ← Function.iterate_succ_apply' f.arithmeticAction_1]

theorem transform_binary_pair_mul [Infinite K] (f : HomogeneousBinaryMap K de) (u u' : GL (Fin 2) K) :
    transform_binary_pair_1 u' (conj f u).F (conj f u).G = transform_binary_pair_1 (u' * u) f.F f.G := by
  funext i
  apply MvPolynomial.funext
  intro w
  rw [conjugate_action_formula u' (conj f u) w i, conjugate_action_formula (u' * u) f w i]
  simp only [arithmetic_action_conjugation, Matrix.mulVec_mulVec, mul_inv_rev, Units.val_mul]

section NF
variable [NumberField K]

theorem size_conj (f : HomogeneousBinaryMap K de) (u : GL (Fin 2) K) : size (conj f u) = size f := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hi : (⨅ w : GL (Fin 2) K, binary_pair_height de (transform_binary_pair_1 w (conj f u).F (conj f u).G)) =
      ⨅ w : GL (Fin 2) K, binary_pair_height de (transform_binary_pair_1 w f.F f.G) := by
    simp_rw [transform_binary_pair_mul]
    exact (Equiv.mulRight u).iInf_comp (g := fun w => binary_pair_height de (transform_binary_pair_1 w f.F f.G))
  unfold size
  rw [hi]

theorem vanishing_bound_conj (f : HomogeneousBinaryMap K de) (u : GL (Fin 2) K) :
    hom_100 (conj f u) = Module.finrank ℚ K + binary_pair_height de (transform_binary_pair_1 u f.F f.G) := by
  have : (![(conj f u).F, (conj f u).G] : Fin 2 → MvPolynomial (Fin 2) K) = transform_binary_pair_1 u f.F f.G := by
    funext i; fin_cases i <;> rfl
  unfold hom_100
  rw [this]

theorem log_height_mul_vec_le (A : Matrix (Fin 2) (Fin 2) K) (x : Fin 2 → K) :
    logHeight (A.mulVec x) ≤ (totalWeight K : ℝ) * Real.log (Nat.card (Fin 2)) +
      logHeight (fun p : Fin 2 × Fin 2 => A p.1 p.2) + logHeight x :=
  logHeight_linearMap_apply_le (fun p : Fin 2 × Fin 2 => A p.1 p.2) x

theorem log_height_mul_vec_sub_bounded (A B : Matrix (Fin 2) (Fin 2) K) (hBA : B * A = 1) :
    ∃ C : ℝ, ∀ x : Fin 2 → K, |logHeight (A.mulVec x) - logHeight x| ≤ C := by
  refine ⟨(totalWeight K : ℝ) * Real.log (Nat.card (Fin 2)) +
    logHeight (fun p : Fin 2 × Fin 2 => A p.1 p.2) +
    logHeight (fun p : Fin 2 × Fin 2 => B p.1 p.2), fun x => ?_⟩
  have h1 := log_height_mul_vec_le A x
  have h2 := log_height_mul_vec_le B (A.mulVec x)
  rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at h2
  have n1 := logHeight_nonneg (fun p : Fin 2 × Fin 2 => A p.1 p.2)
  have power_growth_estimate_of_le_pow := logHeight_nonneg (fun p : Fin 2 × Fin 2 => B p.1 p.2)
  rw [abs_sub_le_iff]
  constructor <;> linarith

end NF

theorem analytic_indices_of_box_approximation (hM3 : RationalBoxApproximation.lie_word_functional_list) : RationalBoxApproximation.analytic_index_list_1 := by
  intro de hde K _ _ f u
  refine ⟨conj f u, vanishing_bound_conj f u, size_conj f u, fun v => ⟨arithmetic_action_equivariant f u v, fun height_cons_one_le_sum => ?_⟩⟩
  obtain ⟨C, -, hC⟩ := hM3 de hde
  have ht := (hC K f v height_cons_one_le_sum).1
  obtain ⟨B, hB⟩ := log_height_mul_vec_sub_bounded (u : Matrix (Fin 2) (Fin 2) K)
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) (Units.inv_mul u)
  have h_loc_15823 : (1 : ℝ) < de := by
    have : 1 < de := by omega
    exact_mod_cast this
  have ten_101 : Tendsto (fun n : ℕ => (de : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt h_loc_15823
  have h0 : Tendsto (fun n : ℕ =>
      logHeight ((u : Matrix (Fin 2) (Fin 2) K).mulVec (f.arithmeticAction_1^[n] v)) / (de : ℝ) ^ n -
        logHeight (f.arithmeticAction_1^[n] v) / (de : ℝ) ^ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) ((tendsto_const_nhds : Tendsto (fun _ : ℕ => B) atTop (𝓝 B)).div_atTop ten_101)
    have hp : (0 : ℝ) < (de : ℝ) ^ n := pow_pos (by linarith) n
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hB _) hp.le
  have h2 := ht.add h0
  rw [add_zero] at h2
  have h3 : Tendsto (fun n : ℕ => logHeight ((conj f u).arithmeticAction_1^[n]
      ((u : Matrix (Fin 2) (Fin 2) K).mulVec v)) / (de : ℝ) ^ n) atTop (𝓝 (wed_100 f v)) := by
    refine h2.congr (fun n => ?_)
    rw [iterate_conj_mul_vec]
    ring
  exact h3.limUnder_eq

theorem rational_box_index_reduction : RationalBoxApproximation.integer_exponent_data → RationalBoxApproximation.lie_word_functional_list → RationalBoxApproximation.analytic_index_list_1 := fun _ h => analytic_indices_of_box_approximation h

end M
end NumberFieldPolynomials_1
