import Q.ArithmeticAction_M31110

section

noncomputable section

namespace ExplicitBounds_1.NumberFieldPolynomials_7.number_field_absolute_bound

namespace polynomial_degree_condition_3

open MvPolynomial MultivariatePolynomial_2

section h_arg_5897

def recursive_sequence {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then recursive_sequence step k else 0) j
termination_by j

theorem recursive_sequence_eq_step {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (exists_square_parameter_configuration : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    recursive_sequence step j = step (recursive_sequence step) j := by
  rw [recursive_sequence]
  exact exists_square_parameter_configuration _ _ _ fun k hk => by simp [hk]

end h_arg_5897

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem total_degree_pderiv_le_of_le_succ {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem truncated_witt_coeff {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

end polynomial_degree_condition_3

end ExplicitBounds_1.NumberFieldPolynomials_7.number_field_absolute_bound
