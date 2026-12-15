module
public import P.PolynomialDegreeBound_M39842
public import P.CoefficientHeightMonomialLe_M28704

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2

namespace mv_polynomial_specialization_condition

variable {σ K : Type} [Field K] (y : σ → K)

def specialize_option_polynomial_2 (P : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ P).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

theorem eval_specialize_option (x : K) (P : MvPolynomial (Option σ) ℤ) :
    (specialize_option_polynomial_2 y P).eval x = aeval (fun o : Option σ ↦ o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize_option_polynomial_2]
  | add p q hp hq => simp_all [specialize_option_polynomial_2]
  | mul_X p n hp => cases n <;> simp_all [specialize_option_polynomial_2]

theorem specialize_pderiv_none (P : MvPolynomial (Option σ) ℤ) :
    specialize_option_polynomial_2 y (pderiv none P) = (specialize_option_polynomial_2 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize_option_polynomial_2]
  | add p q hp hq => simp_all [specialize_option_polynomial_2]
  | mul_X p n hp => cases n <;> simp_all [specialize_option_polynomial_2, Derivation.leibniz] <;> ring

theorem specialize_iterated_partial (P : MvPolynomial (Option σ) ℤ) (k : ℕ) :
    specialize_option_polynomial_2 y ((pderiv none)^[k] P) = Polynomial.derivative^[k] (specialize_option_polynomial_2 y P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', specialize_pderiv_none, ih]

theorem iterated_pderiv_degree_and_height_le {τ : Type} (i : τ) (P : MvPolynomial τ ℤ) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ P.totalDegree ∧
      coefficient_height ((pderiv i)^[k] P) ≤ P.totalDegree ^ k * coefficient_height P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(total_degree_pderiv_le_of_le_succ _ i).trans ih.1, (coefficient_height_pderiv_le _ i).trans ?_⟩
    calc _ ≤ P.totalDegree * (P.totalDegree ^ k * coefficient_height P) := Nat.mul_le_mul ih.1 ih.2
      _ = P.totalDegree ^ (k + 1) * coefficient_height P := by ring

theorem iterate_product_le_iterate {X c k : ℕ} (hX : 2 ≤ X) (hc : 1 ≤ c) (hk : k ≤ c) :
    c ^ k * X ^ c ≤ X ^ (c * c) := by
  have h1 : c ≤ X ^ (c - 1) :=
    calc c ≤ 2 ^ (c - 1) := by
          have := Nat.lt_two_pow_self (n := c - 1)
          omega
      _ ≤ X ^ (c - 1) := Nat.pow_le_pow_left hX _
  have h2 : c * c = (c - 1) * c + c := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  calc c ^ k * X ^ c ≤ (X ^ (c - 1)) ^ c * X ^ c := by
        refine Nat.mul_le_mul_right _ ?_
        calc c ^ k ≤ c ^ c := Nat.pow_le_pow_right hc hk
          _ ≤ (X ^ (c - 1)) ^ c := Nat.pow_le_pow_left h1 c
    _ = X ^ (c * c) := by rw [← pow_mul, ← pow_add, h2]

theorem size_succ (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]

end mv_polynomial_specialization_condition

open mv_polynomial_specialization_condition in
theorem polynomial_specialization_9 : mv_polynomial_specialization_condition := by
  intro X L s K _ _ T f hT hX ⟨P, hP0, ⟨exists_weighted_homogeneous_monic_relation, level_ne_one⟩, hPf⟩
  set c := size L with hc
  have hc1 : 1 ≤ c := Nat.one_le_two_pow
  set q := specialize_option_polynomial_2 T P with hq
  have hinj : Function.Injective (aeval T : MvPolynomial (Fin s) ℤ →ₐ[ℤ] K) :=
    algebraicIndependent_iff_injective_aeval.mp (hT.restrictScalars (K := ℚ) Int.cast_injective)
  have tan_101 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hP0)
  have scaled_root_bound : q.IsRoot f := by rw [Polynomial.IsRoot, hq, eval_specialize_option]; exact hPf
  set m := q.rootMultiplicity f with h_arg_5314
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos tan_101).mpr scaled_root_bound
  have eva_108 : (Polynomial.derivative^[m] q).eval f ≠ 0 := by
    rw [h_arg_5314, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _)
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero f tan_101)
  have parabolic_automorphism_and_mul_inv : m ≤ c := by
    have h_le_2818 : m ≤ q.natDegree := by
      by_contra h
      exact eva_108 (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine h_le_2818.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree P none).trans exists_weighted_homogeneous_monic_relation
  have log_height_le_of_size_bound : size (L + 1) = c * c := size_succ L
  have hcc : c ≤ c * c := Nat.le_mul_of_pos_left c hc1
  have hbound : ∀ k ≤ c, projective_point_field_condition X (size (L + 1)) ((pderiv none)^[k] P) := by
    intro k hk
    obtain ⟨h1, h2⟩ := iterated_pderiv_degree_and_height_le none P k
    refine ⟨by omega, h2.trans ?_⟩
    rw [log_height_le_of_size_bound]
    calc P.totalDegree ^ k * coefficient_height P ≤ c ^ k * X ^ c :=
          Nat.mul_le_mul (Nat.pow_le_pow_left exists_weighted_homogeneous_monic_relation k) level_ne_one
      _ ≤ X ^ (c * c) := iterate_product_le_iterate hX hc1 hk
  refine ⟨(pderiv none)^[m - 1] P, hbound (m - 1) (by omega), fun o ↦ ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := iterated_pderiv_degree_and_height_le none P (m - 1)
    refine ⟨(total_degree_pderiv_le_of_le_succ _ o).trans (by omega), (coefficient_height_pderiv_le _ o).trans ?_⟩
    rw [log_height_le_of_size_bound]
    calc _ ≤ c * (P.totalDegree ^ (m - 1) * coefficient_height P) := Nat.mul_le_mul (h1.trans exists_weighted_homogeneous_monic_relation) h2
      _ ≤ c * (c ^ (m - 1) * X ^ c) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left exists_weighted_homogeneous_monic_relation _) level_ne_one)
      _ = c ^ m * X ^ c := by
          obtain ⟨d, hd⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
          rw [hd, Nat.add_sub_cancel]
          ring
      _ ≤ X ^ (c * c) := iterate_product_le_iterate hX hc1 parabolic_automorphism_and_mul_inv
  · rw [← eval_specialize_option, specialize_iterated_partial]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by rw [← hq, ← h_arg_5314]; omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← eval_specialize_option,
      specialize_iterated_partial, Nat.succ_eq_add_one,   hsucc]
    exact eva_108

end w_arith.V.number_field_polynomial_2
