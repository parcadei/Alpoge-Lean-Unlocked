import P.EventuallyDistanceBoundOfRationality_M94563
import P.ExistsCombinedThetaData_M07912

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMatrix_4.AnalyticDegreeBounds
open Finset Matrix LinearApproximation LinearApproximation.A
open scoped ContDiff Real
variable {ι : Type} {L L' : List (Mie_100 ι)} {D D' : ℕ} {f f' : polynomial_index_type_3 ι}

theorem degree_bound_const (D : ℕ) (z : ℂ) : satisfies_lie_constraints L D fun _ => z := ⟨derivation_variable_mem_supported _, derivation_variable_mem_supported _⟩
theorem lie_constraints_of_mem_power {u : Mie_100 ι} (h : u ∈ W L ^ D) : satisfies_lie_constraints L D fun x => (u x : ℂ) := ⟨h, derivation_variable_mem_supported 0⟩
theorem divisor_bound_mono (h : satisfies_lie_constraints L D f) (hD : D ≤ D') : satisfies_lie_constraints L D' f := ⟨up hD h.1, up hD h.2⟩
theorem satisfies_lie_constraints_mono (hL : ∀ u ∈ L, u ∈ L') (h : satisfies_lie_constraints L D f) : satisfies_lie_constraints L' D f := ⟨fg_adjoin_and_is_transcendence_basis hL h.1, fg_adjoin_and_is_transcendence_basis hL h.2⟩
theorem lie_constraints_add (h : satisfies_lie_constraints L D f) (h' : satisfies_lie_constraints L D f') : satisfies_lie_constraints L D fun x => f x + f' x := ⟨add_mem h.1 h'.1, add_mem h.2 h'.2⟩
theorem lie_constraints_neg (h : satisfies_lie_constraints L D f) : satisfies_lie_constraints L D fun x => -f x := ⟨neg_mem h.1, neg_mem h.2⟩
theorem degree_bound_mul (h : satisfies_lie_constraints L D f) (h' : satisfies_lie_constraints L D' f') : satisfies_lie_constraints L (D + D') fun x => f x * f' x :=
  ⟨Set.mem_of_eq_of_mem (funext fun _ => Complex.mul_re _ _) (sub_mem (A.mul_mem_of_add_weights h.1 h'.1) (A.mul_mem_of_add_weights h.2 h'.2)),
    Set.mem_of_eq_of_mem (funext fun _ => Complex.mul_im _ _) (add_mem (A.mul_mem_of_add_weights h.1 h'.2) (A.mul_mem_of_add_weights h.2 h'.1))⟩
theorem closed_under_const_mul (z : ℂ) (h : satisfies_lie_constraints L D f) : satisfies_lie_constraints L D fun x => z * f x := divisor_bound_mono (degree_bound_mul (degree_bound_const 0 z) h) (zero_add D).le

theorem satisfies_lie_constraints_sum {κ : Type} (s : Finset κ) {F : κ → polynomial_index_type_3 ι} (h : ∀ i, satisfies_lie_constraints L D (F i)) : satisfies_lie_constraints L D fun x => ∑ i ∈ s, F i x := by
  induction s using cons_induction with
  | empty => exact degree_bound_const D 0
  | cons a s _ ih => simp only [sum_cons]; exact lie_constraints_add (h a) ih

theorem lie_constraints_finset_prod {κ : Type} (s : Finset κ) {F : κ → polynomial_index_type_3 ι} (h : ∀ i, satisfies_lie_constraints L D (F i)) :
    satisfies_lie_constraints L (s.card * D) fun x => ∏ i ∈ s, F i x := by
  induction s using cons_induction with
  | empty => exact degree_bound_const _ 1
  | cons a s _ ih => simp only [prod_cons, card_cons]; exact divisor_bound_mono (degree_bound_mul (h a) ih) (by rw [add_one_mul, add_comm])

theorem lie_constraints_mul {l m n : Type} [Fintype m] {P : (ι → ℝ) → Matrix l m ℂ} {Q : (ι → ℝ) → Matrix m n ℂ}
    (h : ∀ i j, satisfies_lie_constraints L D fun x => P x i j) (h' : ∀ i j, satisfies_lie_constraints L D' fun x => Q x i j) (i : l) (j : n) :
    satisfies_lie_constraints L (D + D') fun x => (P x * Q x) i j := by
  simp only [Matrix.mul_apply]
  exact satisfies_lie_constraints_sum _ fun k => degree_bound_mul (h i k) (h' k j)

section
variable {n : Type} [Fintype n] [DecidableEq n] {P : (ι → ℝ) → Matrix n n ℂ}

theorem lie_constraints_det (h : ∀ i j, satisfies_lie_constraints L D fun x => P x i j) : satisfies_lie_constraints L (Fintype.card n * D) fun x => (P x).det := by
  simp only [det_apply']
  exact satisfies_lie_constraints_sum _ fun σ => closed_under_const_mul _ (lie_constraints_finset_prod _ fun i => h _ i)

theorem lie_constraints_adjugate (h : ∀ i j, satisfies_lie_constraints L D fun x => P x i j) (i j : n) : satisfies_lie_constraints L (Fintype.card n * D) fun x => (P x).adjugate i j := by
  simp only [adjugate_apply]
  refine lie_constraints_det fun a b => ?_
  rcases eq_or_ne a j with rfl | e
  · simp only [updateRow_self]; exact degree_bound_const _ _
  · simp only [updateRow_ne e]; exact h a b
end

theorem theta_lie_constraints {g : ℕ} (p : IndicatorDecomposition g) : satisfies_lie_constraints (exponential_coordinate_list g) 3 fun t => exists_combined_theta_data t p :=
  lie_constraints_add (lie_constraints_of_mem_power (up (by norm_num) (weight_pow_le (automorphic_term_mem_directional_data (.inl p)))))
    (degree_bound_mul (lie_constraints_of_mem_power (fg_adjoin_and_is_transcendence_basis (List.subset_append_right _ (period_coordinate_list g)) (integral_remainder_mem p.1.1 p.1.2))) (degree_bound_const 0 _))

theorem indicator_theta_exponential {g : ℕ} (p : IndicatorDecomposition g) : satisfies_lie_constraints (exponential_coordinate_list g) 7 fun t => Complex.exp (2 * π * Complex.I * exists_combined_theta_data t p) := by
  simp only [exists_combined_theta_data, indexed_univariate_polynomial, complex_exponential_factorization]
  have a : satisfies_lie_constraints (exponential_coordinate_list g) 1 fun t => 1 + Complex.I * (t (.inl p) : ℝ) :=
    lie_constraints_add (degree_bound_const 1 1) (closed_under_const_mul _ (lie_constraints_of_mem_power ((pow_one (W _)).ge (rat_linear_map_mem_lie_subalgebra _))))
  have w : satisfies_lie_constraints (exponential_coordinate_list g) 1 fun t => (((1 + t (.inl p) * t (.inl p))⁻¹ : ℝ) : ℂ) :=
    lie_constraints_of_mem_power (weight_pow_le (tez_100 (List.mem_append_right _ (mem_mapped_list_append (fun l (t : BoundedCoefficientFamily g → ℝ) => (1 + t l * t l)⁻¹) (.inl p)))))
  have e : satisfies_lie_constraints (exponential_coordinate_list g) 1 fun t => ((Real.exp (-(2 * π) * derivation_expansion_with_integral_remainder p.1.1 p.1.2 t) : ℝ) : ℂ) :=
    lie_constraints_of_mem_power (tez_100 (mem_mapped_list_append (fun (p : IndicatorDecomposition g) t => Real.exp (-(2 * π) * derivation_expansion_with_integral_remainder p.1.1 p.1.2 t)) p))
  have q := degree_bound_mul (degree_bound_mul a a) w
  exact degree_bound_mul (degree_bound_mul q q) e

variable [Fintype ι]

theorem cont_diff_of_lie_constraints (hL : ∀ f ∈ L, ContDiff ℝ ω f) (h : satisfies_lie_constraints L D f) : ContDiff ℝ ω f := cont_diff_of_re_im (cont_diff_of_mem_word_power hL h.1) (cont_diff_of_mem_word_power hL h.2)

variable [DecidableEq ι]

theorem lie_word_list_mono (h : lie_word_list_condition D L) (hD : D ≤ D') : lie_word_list_condition D' L := fun f hf => ⟨(h f hf).1, fun j => up hD ((h f hf).2 j)⟩

theorem valuation_bound_coordinate_transform (h_loc_1412 : mv_polynomial_condition_4) (h : satisfies_lie_constraints L D f) (hL : lie_word_list_condition D' L) : admissible_polynomial_index f ∧ ∀ j, satisfies_lie_constraints L (D + D') (coordinate_polynomial_transform j f) :=
  ((h_loc_1412 ι L D 0 f 0).2.2.1 h).2.2.2.2.2 D' hL

theorem exists_extension_with_inverse_constraints (adj : residue_ring_matrix_condition) (h_loc_1412 : mv_polynomial_condition_4) {c B : ℕ} (hB : 16 ≤ B) (hD : D ≤ B) (h : satisfies_lie_constraints L D f) (h0 : ∀ x, f x ≠ 0)
    (hL : lie_word_list_condition D L) (hK : lie_word_bound_condition L c B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (satisfies_lie_constraints L' 1 fun x => (f x)⁻¹) ∧ lie_word_list_condition (2 + (D + D)) L' ∧ lie_word_bound_condition L' (c + 1) B := by
  obtain ⟨L', a1, a2, a3, le_one_sub_inv_mul⟩ := (h_loc_1412 ι L (2 + (D + D)) 0 0 0).2.2.2.2 Unit fun _ x => (f x)⁻¹
  have d := valuation_bound_coordinate_transform h_loc_1412 h hL
  have cont_diff_at_smul_fderiv_apply : admissible_polynomial_index fun x => (f x)⁻¹ := fun k => (d.1 k).inv h0
  obtain ⟨B, rfl⟩ : ∃ n, B = n + 1 := ⟨B - 1, by omega⟩
  refine ⟨L', a2, a3 (), le_one_sub_inv_mul (lie_word_list_mono hL (by omega)) fun _ => ⟨cont_diff_at_smul_fderiv_apply, fun j => ?_⟩,
    adj ι L L' c _ Unit _ (fun _ k => k.casesOn (fun _ => -1) fun k => k.casesOn f fun _ _ => 0) hB hK
      (fun u hu => (hL u hu).1) (by simp) (fun _ => cont_diff_at_smul_fderiv_apply) (fun _ k => ?_) (fun _ x => ?_) (fun _ => ?_) a1⟩
  · rw [show coordinate_polynomial_transform j (fun x => (f x)⁻¹) = _ from funext fun x => fderiv_inv_apply ((d.1 1).differentiable one_ne_zero x) (h0 x)]
    exact closed_under_const_mul _ (degree_bound_mul (degree_bound_mul (a3 ()) (a3 ())) (satisfies_lie_constraints_mono a2 (d.2 j)))
  · rcases k with _ | _ | k
    exacts [degree_bound_const _ _, divisor_bound_mono h hD, degree_bound_const _ _]
  · simp [sum_range_succ', h0 x]
  · exact dense_univ.mono fun x _ => by simp [sum_range_succ', h0 x]

end PolynomialMatrix_4.AnalyticDegreeBounds
