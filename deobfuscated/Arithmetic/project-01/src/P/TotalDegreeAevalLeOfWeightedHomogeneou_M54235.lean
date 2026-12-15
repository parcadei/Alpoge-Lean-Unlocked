import P.UniformArithmeticBounds_M71333
import P.EffectiveFormBoundMono_M06258

noncomputable section
namespace w_arith.FieldPointFunctor
open w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open MvPolynomial Height w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1
open Fintype (card)
open w_arith.RelativeForm_1 (EtaleSolution augmented_coordinate_pair_condition height_1)
variable {F : Type} [Field F]

private theorem pderiv_aeval_chain_rule {σ ι R : Type} [CommRing R] [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (φ : σ → MvPolynomial ι R) (p : MvPolynomial σ ℤ) (j : ι) :
    pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, h, smul_eq_mul, pderiv_X, Pi.single_apply]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (aeval φ), ite_mul]

private theorem aeval_aeval_1 {σ ι : Type} (φ : σ → MvPolynomial ι ℤ) (y : ι → F) (p : MvPolynomial σ ℤ) :
    aeval y (aeval φ p) = aeval (fun l => aeval y (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C b => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

variable {σ ν : Type} {n : ℕ} (e : ν ≃ Fin n)

private def split_coordinate_index : σ ⊕ ν → σ ⊕ Fin (n + 1) := Sum.map id fun j => (e j).castSucc

private theorem index_extension_injective : Function.Injective (split_coordinate_index (σ := σ) e) :=
  Sum.map_injective.2 ⟨Function.injective_id, Fin.castSucc_injective _ |>.comp e.injective⟩

private theorem embedded_index_ne_last (l : σ ⊕ ν) : split_coordinate_index e l ≠ .inr (Fin.last n) := by
  rcases l with s | j
  · simp [split_coordinate_index]
  · simp [split_coordinate_index, Fin.castSucc_ne_last]

private theorem sum_split_last [Fintype σ] [Fintype ν] {M : Type} [AddCommMonoid M] (F : σ ⊕ Fin (n + 1) → M) :
    ∑ l, F l = ∑ l, F (split_coordinate_index e l) + F (.inr (Fin.last n)) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_castSucc, split_coordinate_index, Sum.map_inl, Sum.map_inr, id]
  rw [← e.sum_comp (fun k => F (.inr k.castSucc)), add_assoc]

private def integer_coordinate_substitution (c : ν → ℤ) (l : σ ⊕ ν) : MvPolynomial (σ ⊕ Fin (n + 1)) ℤ :=
  X (split_coordinate_index e l) - C (Sum.elim (fun _ => 0) c l)

private def extended_polynomial_coordinates (c : ν → ℤ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : Fin (n + 1) → MvPolynomial (σ ⊕ Fin (n + 1)) ℤ :=
  Fin.lastCases (motive := fun _ => MvPolynomial (σ ⊕ Fin (n + 1)) ℤ) (X (.inr (Fin.last n)) - 1)
    fun k => aeval (integer_coordinate_substitution e c) (ρ (e.symm k))

private def complex_symmetric_matrix (c : ν → ℤ) (x : σ ⊕ ν → F) : σ ⊕ Fin (n + 1) → F :=
  Sum.elim (fun s => x (.inl s)) (Fin.lastCases (motive := fun _ => F) 1 fun k => x (.inr (e.symm k)) + c (e.symm k))

private def extend_sum_coordinates (v : σ → σ ⊕ ν → F) (s : σ) : σ ⊕ Fin (n + 1) → F :=
  Sum.elim (fun t => v s (.inl t)) (Fin.lastCases (motive := fun _ => F) 0 fun k => v s (.inr (e.symm k)))

private theorem extended_coordinates_apply (c : ν → ℤ) (x : σ ⊕ ν → F) (l : σ ⊕ ν) :
    complex_symmetric_matrix e c x (split_coordinate_index e l) = x l + (Sum.elim (fun _ => 0) c l : ℤ) := by
  rcases l with s | j <;> simp [complex_symmetric_matrix, split_coordinate_index]

private theorem extended_vector_embedded_index (v : σ → σ ⊕ ν → F) (s : σ) (l : σ ⊕ ν) :
    extend_sum_coordinates e v s (split_coordinate_index e l) = v s l := by
  rcases l with t | j <;> simp [extend_sum_coordinates, split_coordinate_index]

private theorem shifted_aeval_cancel (c : ν → ℤ) (x : σ ⊕ ν → F) (p : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (complex_symmetric_matrix e c x) (aeval (integer_coordinate_substitution e c) p) = aeval x p := by
  have h : (fun l => aeval (complex_symmetric_matrix e c x) (integer_coordinate_substitution e c l)) = x :=
    funext fun l => by simp [integer_coordinate_substitution, extended_coordinates_apply]
  rw [aeval_aeval_1, h]

private theorem pderiv_variable_substitution [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (c : ν → ℤ) (p : MvPolynomial (σ ⊕ ν) ℤ) (l : σ ⊕ ν) :
    pderiv (split_coordinate_index e l) (aeval (integer_coordinate_substitution e c) p) = aeval (integer_coordinate_substitution e c) (pderiv l p) := by
  rw [pderiv_aeval_chain_rule]
  simp [integer_coordinate_substitution, pderiv_X, Pi.single_apply, (index_extension_injective e).eq_iff]

private theorem last_partial_derivative_substitution [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (c : ν → ℤ) (p : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (Fin.last n)) (aeval (integer_coordinate_substitution (σ := σ) e c) p) = 0 := by
  rw [pderiv_aeval_chain_rule]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp [integer_coordinate_substitution, pderiv_X, (embedded_index_ne_last e l).symm]

private theorem bounded_variable_sub_constant {τ : Type} (i : τ) {m : ℤ} (hm : m.natAbs ≤ 1) :
    Bounded_1 1 (X i - C m : MvPolynomial τ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X i).le ((totalDegree_C m).le.trans zero_le_one)), ?_⟩
  have h := coefficient_height_add_le (X i : MvPolynomial τ ℤ) (-C m)
  rw [coefficient_height_neg, ← sub_eq_add_neg] at h
  have hX : coefficient_height (X i : MvPolynomial τ ℤ) = 1 := (coefficient_height_monomial_le (Finsupp.single i 1) 1).trans Int.natAbs_one
  have hC : coefficient_height (C m : MvPolynomial τ ℤ) = m.natAbs := by rw [C_apply, coefficient_height_monomial_le]
  change coefficient_height _ ≤ 2 ^ 1
  omega

private theorem total_degree_aeval_le_of_weighted_homogeneous {τ κ : Type} {g : ℕ} {p : MvPolynomial τ ℤ} (hp : p.totalDegree ≤ g)
    (Q : τ → MvPolynomial κ ℤ) (hQ : ∀ i, Bounded_1 1 (Q i)) : (aeval Q p).totalDegree ≤ g := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  simpa using (substituted_monomial_bounds p hp Q hQ hd).1

theorem number_field_coefficient_bound : number_field_polynomial_condition_140 := by
  classical
  intro F _ _ g σ ν _ _ _ _ ρ x v hg hρ hT hx
  obtain ⟨house_zero_2, dif_105, wed_100, exists_det_difference_representation⟩ := hT
  set e := Fintype.equivFin ν
  set c : ν → ℤ := fun j => if x (.inr j) = 0 then 1 else 0 with hc
  have hshift : ∀ l, Bounded_1 1 (integer_coordinate_substitution (σ := σ) e c l) := by
    intro l
    refine bounded_variable_sub_constant _ ?_
    rcases l with s | j
    · simp
    · simp only [Sum.elim_inr, hc]
      split_ifs <;> simp
  refine ⟨extended_polynomial_coordinates e c ρ, complex_symmetric_matrix e c x, extend_sum_coordinates e v, split_coordinate_index e, fun i => ?_,
    ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩, fun l => ?_, rfl, ?_, fun l hl => ?_⟩
  · cases i using Fin.lastCases with
    | last =>
      have h := bounded_variable_sub_constant (τ := σ ⊕ Fin (card ν + 1)) (.inr (Fin.last _)) (m := 1) (by simp)
      rw [C_1] at h
      simp only [extended_polynomial_coordinates, Fin.lastCases_last]
      exact ⟨h.1.trans hg, effective_form_bound_mono (by omega) h⟩
    | cast k =>
      simp only [extended_polynomial_coordinates, Fin.lastCases_castSucc]
      exact ⟨total_degree_aeval_le_of_weighted_homogeneous (hρ _).1 _ hshift, effective_form_bound_mono (by omega) (degree_height_aeval_le (hρ _) _ hshift)⟩
  · cases i using Fin.lastCases with
    | last => simp [extended_polynomial_coordinates, complex_symmetric_matrix]
    | cast k =>
      simp only [extended_polynomial_coordinates, Fin.lastCases_castSucc, shifted_aeval_cancel]
      exact house_zero_2 _
  · rw [Matrix.det_succ_row _ (Fin.last _), Fin.sum_univ_castSucc]
    have height_bihomogeneous_le : ∀ j, aeval (complex_symmetric_matrix e c x) (pderiv (.inr j) (extended_polynomial_coordinates e c ρ (Fin.last _))) =
        if j = Fin.last _ then 1 else 0 := by
      intro j
      simp [extended_polynomial_coordinates, pderiv_X, Pi.single_apply, eq_comm]
    have h_loc_3813 : (Matrix.of fun i j => aeval (complex_symmetric_matrix e c x) (pderiv (.inr j) (extended_polynomial_coordinates e c ρ i))).submatrix
        (Fin.last _).succAbove (Fin.last _).succAbove =
        (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).submatrix e.symm e.symm := by
      ext i j
      have hj : (Sum.inr j.castSucc : σ ⊕ Fin (card ν + 1)) = split_coordinate_index e (.inr (e.symm j)) := by simp [split_coordinate_index]
      simp only [Fin.succAbove_last, Matrix.submatrix_apply, Matrix.of_apply, extended_polynomial_coordinates, Fin.lastCases_castSucc]
      rw [hj, pderiv_variable_substitution, shifted_aeval_cancel]
    simp only [Matrix.of_apply] at h_loc_3813 ⊢
    simp only [height_bihomogeneous_le, Fin.castSucc_ne_last, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
      mul_one, h_loc_3813, Matrix.det_submatrix_equiv_self, Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    exact dif_105
  · simp [extend_sum_coordinates, wed_100]
  · cases i using Fin.lastCases with
    | last =>
      rw [sum_split_last e]
      simp [extended_polynomial_coordinates, extend_sum_coordinates, pderiv_X, fun l => (embedded_index_ne_last e l).symm]
    | cast k =>
      rw [sum_split_last e]
      simp only [extended_polynomial_coordinates, Fin.lastCases_castSucc, pderiv_variable_substitution, shifted_aeval_cancel, extended_vector_embedded_index,
        last_partial_derivative_substitution, map_zero, mul_zero, add_zero]
      exact exists_det_difference_representation s _
  · rcases l with s | k
    · simpa [complex_symmetric_matrix] using hx s
    · cases k using Fin.lastCases with
      | last => simp [complex_symmetric_matrix]
      | cast k => by_cases h : x (.inr (e.symm k)) = 0 <;> simp [complex_symmetric_matrix, hc, h]
  · rw [sum_split_last e]
    have hlast : complex_symmetric_matrix e c x (.inr (Fin.last _)) = 1 := by simp [complex_symmetric_matrix]
    rw [hlast, logHeight₁_one, add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [extended_coordinates_apply]
    rcases l with s | j
    · simp
    · by_cases h : x (.inr j) = 0 <;> simp [hc, h]
  · refine ⟨?_, fun s => extended_vector_embedded_index e v s l⟩
    rw [extended_coordinates_apply]
    rcases l with s | j
    · simp
    · simp [hc, hl]

end w_arith.FieldPointFunctor
