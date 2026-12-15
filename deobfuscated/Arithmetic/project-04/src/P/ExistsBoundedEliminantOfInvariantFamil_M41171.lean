import Mathlib
import P.LieRepresentationOfAdjointGeneration_M68118
import P.IntegralMulShiftBound_M05344
import P.PolynomialNormMulLe_M72770

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.ArithmeticPolynomials_3

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.A MvPolynomial

noncomputable section

abbrev HermitianLieRepresentation : Type := MvPolynomial (Fin 8 ⊕ Fin 9) ℤ

def hermitian_lie_family (i : Fin 4) : HermitianLieRepresentation := X (Sum.inl (Fin.castAdd 4 i))

def coordinate_hermitian_representation (i : Fin 4) : HermitianLieRepresentation := X (Sum.inl (Fin.natAdd 4 i))

def hermitian_lie_basis_element (j : Fin 9) : HermitianLieRepresentation := X (Sum.inr j)

def matrix_pair_compatibility_1 (i : Fin 4) : Fin 9 := if (i : ℕ) < 2 then 2 else 3

def four_to_nine_index (i : Fin 4) : Fin 9 := if (i : ℕ) < 2 then 1 else 4

def finite_of_separating_valuations (i : Fin 4) : HermitianLieRepresentation := C 3 * hermitian_lie_family i ^ 2 + C 2 * hermitian_lie_basis_element (matrix_pair_compatibility_1 i) * hermitian_lie_family i + hermitian_lie_basis_element (four_to_nine_index i)

def hermitian_coordinate_derivation (i : Fin 4) : Derivation ℤ HermitianLieRepresentation HermitianLieRepresentation :=
  (C 2 * coordinate_hermitian_representation i) • pderiv (Sum.inl (Fin.castAdd 4 i)) + finite_of_separating_valuations i • pderiv (Sum.inl (Fin.natAdd 4 i))

def integer_direction_derivation (v : Fin 4 → ℤ) : Derivation ℤ HermitianLieRepresentation HermitianLieRepresentation := ∑ i, v i • hermitian_coordinate_derivation i

def exists_bounded_eliminant_of_invariant_family {K1 : Type} [Field K1] (ι : K1 →+* ℂ) (l1 : K1) (r : Fin 3 → K1) : HermitianLieRepresentation →ₐ[ℤ] GeneratedDegreeBound :=
  aeval (Sum.elim (fun k => X k) (fun j => C (ι (weierstrass_root_parameters l1 r j))))

lemma cast_add_ne_nat_add_1 (i j : Fin 4) : Fin.castAdd 4 i ≠ Fin.natAdd 4 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

lemma nat_add_ne_cast_add (i j : Fin 4) : Fin.natAdd 4 i ≠ Fin.castAdd 4 j := fun h => cast_add_ne_nat_add_1 j i h.symm


section Gen

variable {l : ℂ} {Λ : PeriodPairCorrespondence l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma fourth_cubic_eq_third : Λ.trace_mul_nilpotent_eq_zero 3 = Λ.trace_mul_nilpotent_eq_zero 2 := by simp [PeriodPairCorrespondence.trace_mul_nilpotent_eq_zero, PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul]

lemma aeval_derivative_cubic (H : CubicSplittingHeightData Λ ℓ K1 ι l1 r) (i : Fin 4) :
    Polynomial.aeval (definable_exists_coordinates i) (Polynomial.derivative (Λ.trace_mul_nilpotent_eq_zero i)) =
      C 3 * definable_exists_coordinates i ^ 2 + C 2 * C (ι (weierstrass_root_parameters l1 r (matrix_pair_compatibility_1 i))) * definable_exists_coordinates i + C (ι (weierstrass_root_parameters l1 r (four_to_nine_index i))) := by
  have hei_103 : ∀ j : Fin 4, (j : ℕ) < 2 → Λ.trace_mul_nilpotent_eq_zero j = residue_matrix_condition_6.f l := by
    intro j hj
    have : Λ.eval_sum_elim_eq_algebra_map_mul j = Λ.L1 := by simp [PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul, hj]
    simp only [PeriodPairCorrespondence.trace_mul_nilpotent_eq_zero, this, Λ.weighted_density]
  have hf : ∀ j, Polynomial.aeval (definable_exists_coordinates j) (Polynomial.derivative (residue_matrix_condition_6.f l)) =
      C 3 * definable_exists_coordinates j ^ 2 + C 2 * C (-(1 + l)) * definable_exists_coordinates j + C l := by
    intro j
    simp only [residue_matrix_condition_6.f, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_one, Polynomial.derivative_C, map_add, map_mul, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_zero, MvPolynomial.algebraMap_eq, map_neg]
    simp only [C_mul, C_add, C_1, C_neg, map_ofNat]
    ring
  have hg : ∀ j, Polynomial.aeval (definable_exists_coordinates j) (Polynomial.derivative (Λ.trace_mul_nilpotent_eq_zero 2)) =
      C 3 * definable_exists_coordinates j ^ 2 + C 2 * C (ι (-(r 0 + r 1 + r 2))) * definable_exists_coordinates j +
        C (ι (r 0 * r 1 + r 0 * r 2 + r 1 * r 2)) := by
    intro j
    rw [H.hg, Fin.prod_univ_three]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      sub_zero, MvPolynomial.algebraMap_eq, map_neg, map_one]
    simp only [C_mul, C_add, C_neg, map_ofNat]
    ring
  fin_cases i
  · rw [show ((⟨0, by decide⟩ : Fin 4)) = 0 from rfl, hei_103 0 (by decide), hf]
    simp [matrix_pair_compatibility_1, four_to_nine_index, weierstrass_root_parameters, H.hl]
  · rw [show ((⟨1, by decide⟩ : Fin 4)) = 1 from rfl, hei_103 1 (by decide), hf]
    simp [matrix_pair_compatibility_1, four_to_nine_index, weierstrass_root_parameters, H.hl]
  · rw [show ((⟨2, by decide⟩ : Fin 4)) = 2 from rfl, hg]
    simp [matrix_pair_compatibility_1, four_to_nine_index, weierstrass_root_parameters]
  · rw [show ((⟨3, by decide⟩ : Fin 4)) = 3 from rfl, fourth_cubic_eq_third, hg]
    simp [matrix_pair_compatibility_1, four_to_nine_index, weierstrass_root_parameters]

end Gen

lemma finset_sum_derivation_apply {R A M : Type} [CommSemiring R] [CommSemiring A] [AddCommMonoid M] [Algebra R A]
    [Module A M] [Module R M] {κ : Type} (s : Finset κ) (D : κ → Derivation R A M) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

section h_arg_12790

variable {l : ℂ} {Λ : PeriodPairCorrespondence l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma integer_derivation_horizontal (v : Fin 4 → ℤ) (i : Fin 4) : integer_direction_derivation v (hermitian_lie_family i) = C (v i) * (C 2 * coordinate_hermitian_representation i) := by
  fin_cases i <;> simp [integer_direction_derivation, hermitian_coordinate_derivation, hermitian_lie_family, finset_sum_derivation_apply, Fin.sum_univ_four, pderiv_X, Pi.single_apply,
    smul_eq_C_mul, zsmul_eq_mul] <;> ring

lemma integer_derivation_vertical (v : Fin 4 → ℤ) (i : Fin 4) : integer_direction_derivation v (coordinate_hermitian_representation i) = C (v i) * finite_of_separating_valuations i := by
  fin_cases i <;> simp [integer_direction_derivation, hermitian_coordinate_derivation, coordinate_hermitian_representation, finset_sum_derivation_apply, Fin.sum_univ_four, pderiv_X, Pi.single_apply,
    smul_eq_C_mul, zsmul_eq_mul] <;> ring

lemma integer_derivation_parameter (v : Fin 4 → ℤ) (j : Fin 9) : integer_direction_derivation v (hermitian_lie_basis_element j) = 0 := by
  simp [integer_direction_derivation, hermitian_coordinate_derivation, hermitian_lie_basis_element, finset_sum_derivation_apply, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma complex_derivation_horizontal (w : Fin 4 → ℂ) (i : Fin 4) : Λ.exists_monic_division_degree_bound w (definable_exists_coordinates i) = w i • (2 * integer_constraint_entry i) := by
  fin_cases i <;> simp [PeriodPairCorrespondence.exists_monic_division_degree_bound, PeriodPairCorrespondence.generated_algebra_coordinate_derivation, definable_exists_coordinates, finset_sum_derivation_apply, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma complex_derivation_vertical (w : Fin 4 → ℂ) (i : Fin 4) :
    Λ.exists_monic_division_degree_bound w (integer_constraint_entry i) = w i • Polynomial.aeval (definable_exists_coordinates i) (Polynomial.derivative (Λ.trace_mul_nilpotent_eq_zero i)) := by
  fin_cases i <;> simp [PeriodPairCorrespondence.exists_monic_division_degree_bound, PeriodPairCorrespondence.generated_algebra_coordinate_derivation, integer_constraint_entry, finset_sum_derivation_apply, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma coefficient_derivative_c (w : Fin 4 → ℂ) (c : ℂ) : Λ.exists_monic_division_degree_bound w (C c) = 0 := by
  rw [← MvPolynomial.algebraMap_eq]
  exact Derivation.map_algebraMap _ _

end h_arg_12790

section padic_unit_stabilizer_condition

variable {l : ℂ} {Λ : PeriodPairCorrespondence l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma int_cast_eq_constant (a : ℤ) : ((a : GeneratedDegreeBound)) = C (a : ℂ) := (map_intCast (C : ℂ →+* GeneratedDegreeBound) a).symm

omit [NumberField K1] in
lemma eliminant_left_variable (k : Fin 8) : exists_bounded_eliminant_of_invariant_family ι l1 r (X (Sum.inl k)) = X k := by simp [exists_bounded_eliminant_of_invariant_family]

omit [NumberField K1] in
lemma specialize_parameter_variable (j : Fin 9) : exists_bounded_eliminant_of_invariant_family ι l1 r (X (Sum.inr j)) = C (ι (weierstrass_root_parameters l1 r j)) := by simp [exists_bounded_eliminant_of_invariant_family]

lemma fin_eight_cases (k : Fin 8) : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
  fin_cases k <;> decide

omit [NumberField K1] in
lemma eliminant_map_int_constant (a : ℤ) : exists_bounded_eliminant_of_invariant_family ι l1 r (C a) = C (a : ℂ) := by
  rw [exists_bounded_eliminant_of_invariant_family, aeval_C, eq_intCast, int_cast_eq_constant]

lemma specialize_derivation_variable (H : CubicSplittingHeightData Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (s : Fin 8 ⊕ Fin 9) :
    exists_bounded_eliminant_of_invariant_family ι l1 r (integer_direction_derivation v (X s)) = Λ.exists_monic_division_degree_bound (fun i => (v i : ℂ)) (exists_bounded_eliminant_of_invariant_family ι l1 r (X s)) := by
  rcases s with k | j
  · rcases fin_eight_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · change exists_bounded_eliminant_of_invariant_family ι l1 r (integer_direction_derivation v (hermitian_lie_family i)) = Λ.exists_monic_division_degree_bound _ (exists_bounded_eliminant_of_invariant_family ι l1 r (hermitian_lie_family i))
      have hx : exists_bounded_eliminant_of_invariant_family ι l1 r (hermitian_lie_family i) = definable_exists_coordinates i := by simp [exists_bounded_eliminant_of_invariant_family, hermitian_lie_family, definable_exists_coordinates]
      rw [integer_derivation_horizontal, hx, complex_derivation_horizontal]
      simp [exists_bounded_eliminant_of_invariant_family, coordinate_hermitian_representation, integer_constraint_entry, smul_eq_C_mul, eliminant_map_int_constant]
    · change exists_bounded_eliminant_of_invariant_family ι l1 r (integer_direction_derivation v (coordinate_hermitian_representation i)) = Λ.exists_monic_division_degree_bound _ (exists_bounded_eliminant_of_invariant_family ι l1 r (coordinate_hermitian_representation i))
      have hy : exists_bounded_eliminant_of_invariant_family ι l1 r (coordinate_hermitian_representation i) = integer_constraint_entry i := by simp [exists_bounded_eliminant_of_invariant_family, coordinate_hermitian_representation, integer_constraint_entry]
      rw [integer_derivation_vertical, hy, complex_derivation_vertical, aeval_derivative_cubic H]
      simp [exists_bounded_eliminant_of_invariant_family, finite_of_separating_valuations, hermitian_lie_family, hermitian_lie_basis_element, definable_exists_coordinates, smul_eq_C_mul, eliminant_map_int_constant, map_ofNat]
      ring
  · change exists_bounded_eliminant_of_invariant_family ι l1 r (integer_direction_derivation v (hermitian_lie_basis_element j)) = Λ.exists_monic_division_degree_bound _ (exists_bounded_eliminant_of_invariant_family ι l1 r (hermitian_lie_basis_element j))
    have hz : exists_bounded_eliminant_of_invariant_family ι l1 r (hermitian_lie_basis_element j) = C (ι (weierstrass_root_parameters l1 r j)) := by simp [exists_bounded_eliminant_of_invariant_family, hermitian_lie_basis_element]
    rw [integer_derivation_parameter, map_zero, hz, coefficient_derivative_c]

lemma specialize_derivation (H : CubicSplittingHeightData Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (P : HermitianLieRepresentation) :
    exists_bounded_eliminant_of_invariant_family ι l1 r (integer_direction_derivation v P) = Λ.exists_monic_division_degree_bound (fun i => (v i : ℂ)) (exists_bounded_eliminant_of_invariant_family ι l1 r P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : (C a : HermitianLieRepresentation) = algebraMap ℤ HermitianLieRepresentation a := rfl
    rw [e, Derivation.map_algebraMap, map_zero, ← e, eliminant_map_int_constant, coefficient_derivative_c]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, specialize_derivation_variable H v s]

lemma specialize_iterate_derivation (H : CubicSplittingHeightData Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (k : ℕ) (P : HermitianLieRepresentation) :
    exists_bounded_eliminant_of_invariant_family ι l1 r ((⇑(integer_direction_derivation v))^[k] P) = (⇑(Λ.exists_monic_division_degree_bound (fun i => (v i : ℂ))))^[k] (exists_bounded_eliminant_of_invariant_family ι l1 r P) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', specialize_derivation H, ih]

def lift_relation_term_to_tagged_sum : Fin 4 → Fin 8 ⊕ Fin 9 := fun i => Sum.inl (Fin.castAdd 4 i)

lemma specialize_rename_coordinates (F : MvPolynomial (Fin 4) ℤ) :
    exists_bounded_eliminant_of_invariant_family ι l1 r (rename lift_relation_term_to_tagged_sum F) = weierstrass_coordinate_hom (MvPolynomial.map (Int.castRingHom ℂ) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [eliminant_map_int_constant, weierstrass_coordinate_hom]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, rename_X, map_X, lift_relation_term_to_tagged_sum, eliminant_left_variable]
    simp [weierstrass_coordinate_hom]

lemma aeval_specialize_1 (P : HermitianLieRepresentation) :
    aeval Λ.ad_sq_sub_two_i_smul_ad_eq_zero (exists_bounded_eliminant_of_invariant_family ι l1 r P) = aeval (Sum.elim Λ.ad_sq_sub_two_i_smul_ad_eq_zero (fun j => ι (weierstrass_root_parameters l1 r j))) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [eliminant_map_int_constant]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, hp]
    rcases s with k | j
    · rw [eliminant_left_variable, aeval_X, aeval_X]; rfl
    · rw [specialize_parameter_variable, aeval_C, aeval_X]; rfl

end padic_unit_stabilizer_condition

section GradedOperatorExpansion

variable {l : ℂ} {Λ : PeriodPairCorrespondence l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma weierstrass_derivative_half_period (L : PeriodPair) (w : ℂ) (hw : w ∈ L.lattice) :
    L.derivWeierstrassP (w / 2) = 0 := by
  have h1 := L.derivWeierstrassP_sub_coe (w / 2) ⟨w, hw⟩
  have h2 := L.derivWeierstrassP_neg (w / 2)
  have e : w / 2 - w = -(w / 2) := by ring
  simp only at h1
  rw [e, h2] at h1
  linear_combination (-1 / 2 : ℂ) * h1

lemma weierstrass_shift_cubic_root (L : PeriodPair) (c w : ℂ) (hw : w ∈ L.lattice) (hn : w / 2 ∉ L.lattice) :
    (eventually_cubic_difference_relation L c).eval (L.weierstrassP (w / 2) - c / 3) = 0 := by
  have h := L.derivWeierstrassP_sq (w / 2) hn
  rw [weierstrass_derivative_half_period L w hw] at h
  simp only [eventually_cubic_difference_relation, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_mul]
  linear_combination (-1 / 4 : ℂ) * h

lemma period_mem_half_not_mem (i : Fin 4) : Λ.weierstrass_constants i ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice ∧ Λ.weierstrass_constants i / 2 ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice := by
  fin_cases i <;>
    simp [PeriodPairCorrespondence.weierstrass_constants, PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul, PeriodPair.ω₁_mem_lattice, PeriodPair.ω₂_mem_lattice,
      PeriodPair.ω₁_div_two_notMem_lattice, PeriodPair.ω₂_div_two_notMem_lattice]

lemma base_point_vertical_eq_zero (i : Fin 4) : Λ.ad_sq_sub_two_i_smul_ad_eq_zero (Fin.natAdd 4 i) = 0 := by
  simp only [PeriodPairCorrespondence.ad_sq_sub_two_i_smul_ad_eq_zero, PeriodPairCorrespondence.exists_bounded_degree_map, Fin.addCases_right, PeriodPairCorrespondence.weierstrass_function_component]
  rw [weierstrass_derivative_half_period _ _ (period_mem_half_not_mem i).1, zero_div]

lemma cubic_eval_base_point (i : Fin 4) : (Λ.trace_mul_nilpotent_eq_zero i).eval (Λ.ad_sq_sub_two_i_smul_ad_eq_zero (Fin.castAdd 4 i)) = 0 := by
  simp only [PeriodPairCorrespondence.ad_sq_sub_two_i_smul_ad_eq_zero, PeriodPairCorrespondence.exists_bounded_degree_map, Fin.addCases_left, PeriodPairCorrespondence.period_coordinate_eq_ratio, PeriodPairCorrespondence.trace_mul_nilpotent_eq_zero]
  exact weierstrass_shift_cubic_root _ _ _ (period_mem_half_not_mem i).1 (period_mem_half_not_mem i).2

def is_admissible_form (s : MvPolynomial (Fin 9) ℤ) : Prop := s = 0 ∨ ∃ j, s = X j

lemma exists_admissible_base_coordinate (H : CubicSplittingHeightData Λ ℓ K1 ι l1 r) (i : Fin 4) :
    ∃ s : MvPolynomial (Fin 9) ℤ, is_admissible_form s ∧ Λ.ad_sq_sub_two_i_smul_ad_eq_zero (Fin.castAdd 4 i) = ι (aeval (weierstrass_root_parameters l1 r) s) := by
  have hr := cubic_eval_base_point (Λ := Λ) i
  set x := Λ.ad_sq_sub_two_i_smul_ad_eq_zero (Fin.castAdd 4 i)
  by_cases hi : (i : ℕ) < 2
  · have hf : Λ.trace_mul_nilpotent_eq_zero i = residue_matrix_condition_6.f l := by
      have : Λ.eval_sum_elim_eq_algebra_map_mul i = Λ.L1 := by simp [PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul, hi]
      simp only [PeriodPairCorrespondence.trace_mul_nilpotent_eq_zero, this, Λ.weighted_density]
    rw [hf] at hr
    simp only [residue_matrix_condition_6.f, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hr
    rcases hr with (h | h) | h
    · exact ⟨0, Or.inl rfl, by simp [h]⟩
    · exact ⟨X 0, Or.inr ⟨0, rfl⟩, by simp [h, weierstrass_root_parameters]⟩
    · exact ⟨X 1, Or.inr ⟨1, rfl⟩, by simp [h, weierstrass_root_parameters, H.hl]⟩
  · have hf : Λ.trace_mul_nilpotent_eq_zero i = Λ.trace_mul_nilpotent_eq_zero 2 := by
      have h1 : Λ.eval_sum_elim_eq_algebra_map_mul i = Λ.L2 := by simp [PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul, hi]
      have h2 : Λ.eval_sum_elim_eq_algebra_map_mul 2 = Λ.L2 := by simp [PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul]
      simp only [PeriodPairCorrespondence.trace_mul_nilpotent_eq_zero, h1, h2]
    rw [hf, H.hg, Polynomial.eval_prod, Fin.prod_univ_three] at hr
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
      sub_eq_zero] at hr
    rcases hr with (h | h) | h
    · exact ⟨X 6, Or.inr ⟨6, rfl⟩, by simp [h, weierstrass_root_parameters]⟩
    · exact ⟨X 7, Or.inr ⟨7, rfl⟩, by simp [h, weierstrass_root_parameters]⟩
    · exact ⟨X 8, Or.inr ⟨8, rfl⟩, by simp [h, weierstrass_root_parameters]⟩

end GradedOperatorExpansion

section h_arg_1471

variable {l : ℂ} {Λ : PeriodPairCorrespondence l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

def mem_zero_locus_iff (Λ : PeriodPairCorrespondence l) (a : ℕ) : Fin 4 → ℤ :=
  ![Λ.M 0 0 + a * Λ.M 0 1, Λ.M 1 0 + a * Λ.M 1 1, 1, a]

lemma valuation_growth_matrix_bound (a : ℕ) : Λ.tez_100 + (a : ℂ) • Λ.twm_100 = fun i => ((mem_zero_locus_iff Λ a i : ℤ) : ℂ) := by
  funext i
  fin_cases i <;> simp [PeriodPairCorrespondence.tez_100, PeriodPairCorrespondence.twm_100, PeriodPairCorrespondence.coordinate_product_multilinear, mem_zero_locus_iff]

lemma map_aeval_int_mv_polynomial {σ : Type} (x : σ → K1) (Q : MvPolynomial σ ℤ) :
    ι (aeval x Q) = aeval (fun j => ι (x j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, aeval_X]

theorem weierstrass_derivation_substitution (H : CubicSplittingHeightData Λ ℓ K1 ι l1 r) (F : MvPolynomial (Fin 4) ℤ) (a k : ℕ) :
    ∃ lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ, (∀ s, is_admissible_form (lam s)) ∧
      recursive_weight_bound Λ F a k = ι (aeval (weierstrass_root_parameters l1 r) (bind₁ lam ((⇑(integer_direction_derivation (mem_zero_locus_iff Λ a)))^[k] (rename lift_relation_term_to_tagged_sum F)))) := by
  choose complexity_select_option aeval_factorization com_102 using exists_admissible_base_coordinate H
  let lx : Fin (4 + 4) → MvPolynomial (Fin 9) ℤ := Fin.addCases complexity_select_option (fun _ => 0)
  let lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ := Sum.elim lx X
  have hx : ∀ k : Fin 8, Sum.elim Λ.ad_sq_sub_two_i_smul_ad_eq_zero (fun j => ι (weierstrass_root_parameters l1 r j)) (Sum.inl k) =
      aeval (fun j => ι (weierstrass_root_parameters l1 r j)) (lam (Sum.inl k)) := by
    intro k
    rcases fin_eight_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [Sum.elim_inl, lam, lx, Fin.addCases_left]
      rw [com_102 i, map_aeval_int_mv_polynomial]
    · simp only [Sum.elim_inl, lam, lx, Fin.addCases_right, map_zero]
      exact base_point_vertical_eq_zero i
  refine ⟨lam, ?_, ?_⟩
  · rintro (k | j)
    · rcases fin_eight_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp only [Sum.elim_inl, lam, lx, Fin.addCases_left]
        exact aeval_factorization i
      · simp only [Sum.elim_inl, lam, lx, Fin.addCases_right]
        exact Or.inl rfl
    · exact Or.inr ⟨j, rfl⟩
  · unfold recursive_weight_bound
    rw [valuation_growth_matrix_bound, ← specialize_rename_coordinates (ι := ι) (l1 := l1) (r := r), ← specialize_iterate_derivation H, aeval_specialize_1, map_aeval_int_mv_polynomial,
      aeval_bind₁]
    have e : Sum.elim Λ.ad_sq_sub_two_i_smul_ad_eq_zero (fun j => ι (weierstrass_root_parameters l1 r j)) =
        fun s => aeval (fun j => ι (weierstrass_root_parameters l1 r j)) (lam s) := by
      funext s
      rcases s with k | j
      · exact hx k
      · simp [lam]
    rw [e]

end h_arg_1471

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.ArithmeticPolynomials_3
