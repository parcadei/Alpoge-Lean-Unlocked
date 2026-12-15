module
public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

section Norm

variable {σ : Type}

private def iterated_polynomial_size (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem polynomial_size_eq_sum_of_support_subset_2 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : iterated_polynomial_size P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem nested_polynomial_size_add_le (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset_2 (support_add (p := P) (q := Q)),
    polynomial_size_eq_sum_of_support_subset_2 (Finset.subset_union_left (s₂ := Q.support)),
    polynomial_size_eq_sum_of_support_subset_2 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem polynomial_size_sum_le_1 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∑ j ∈ s, f j) ≤ ∑ j ∈ s, iterated_polynomial_size (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterated_polynomial_size]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (nested_polynomial_size_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem polynomial_size_monomial_le (m : σ →₀ ℕ) (c : ℤ) : iterated_polynomial_size (monomial m c) = c.natAbs := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset_2 support_monomial_subset, Finset.sum_singleton]
  simp

private theorem coeff_le_degree_of_nonneg (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  classical
  rw [Finsupp.sum]
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

private theorem sum_sub_single_add_one {m : σ →₀ ℕ} {i : σ} (hi : m i ≠ 0) :
    ((m - Finsupp.single i 1).sum fun _ e => e) + 1 = m.sum fun _ e => e := by
  have h : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  conv_rhs => rw [← h]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

private theorem pderiv_degree_and_size_bounds (i : σ) (P : MvPolynomial σ ℤ) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 ∧
      iterated_polynomial_size (pderiv i P) ≤ iterated_polynomial_size P * P.totalDegree := by
  classical
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    by_cases hi : m i = 0
    · simp [hi]
    · have h1 := sum_sub_single_add_one hi
      have h2 := le_totalDegree hm
      by_cases hc : P.coeff m * (m i : ℤ) = 0
      · simp [hc]
      · rw [totalDegree_monomial _ hc]
        omega
  · refine (polynomial_size_sum_le_1 _ _).trans ?_
    calc ∑ m ∈ P.support, iterated_polynomial_size (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * P.totalDegree := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [polynomial_size_monomial_le, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((coeff_le_degree_of_nonneg m i).trans (le_totalDegree hm))
      _ = iterated_polynomial_size P * P.totalDegree := by rw [iterated_polynomial_size, Finset.sum_mul]

private theorem iterated_pderiv_degree_and_height_le (i : σ) (P : MvPolynomial σ ℤ) (j : ℕ) :
    ((pderiv i)^[j] P).totalDegree ≤ P.totalDegree - j ∧
      iterated_polynomial_size ((pderiv i)^[j] P) ≤ iterated_polynomial_size P * P.totalDegree ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := pderiv_degree_and_size_bounds i ((pderiv i)^[j] P)
    refine ⟨by omega, h2.trans ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul ih.2 (ih.1.trans (Nat.sub_le _ _))

end Norm

section Root

variable {τ K : Type} [Field K]

private def specialize_except_none_1 (y : τ → K) : MvPolynomial (Option τ) ℤ →ₐ[ℤ] Polynomial K :=
  aeval fun o : Option τ => o.elim Polynomial.X fun i => Polynomial.C (y i)

private theorem derivative_specialize_except_none (y : τ → K) (P : MvPolynomial (Option τ) ℤ) :
    Polynomial.derivative (specialize_except_none_1 y P) = specialize_except_none_1 y (pderiv none P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize_except_none_1]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [specialize_except_none_1, Derivation.leibniz, hp] at * <;> ring

private theorem eval_specialize_except_none (y : τ → K) (x : K) (P : MvPolynomial (Option τ) ℤ) :
    (specialize_except_none_1 y P).eval x = aeval (fun o : Option τ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize_except_none_1]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p o hp => cases o <;> simp [specialize_except_none_1, hp] at *

private theorem specialize_injective_of_independent [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y) :
    Function.Injective (specialize_except_none_1 y) := by
  have h : specialize_except_none_1 y = (Polynomial.mapAlgHom (aeval y)).comp (optionEquivLeft ℤ τ).toAlgHom := by
    refine MvPolynomial.algHom_ext fun o => ?_
    cases o <;> simp [specialize_except_none_1, optionEquivLeft_X_none, optionEquivLeft_X_some]
  rw [h, AlgHom.coe_comp, Polynomial.coe_mapAlgHom]
  refine (Polynomial.map_injective _ fun p q hpq => ?_).comp (optionEquivLeft ℤ τ).injective
  refine map_injective _ (algebraMap ℤ ℚ).injective_int (hy ?_)
  rw [aeval_map_algebraMap, aeval_map_algebraMap]
  exact hpq

private theorem iterate_derivative_specialize_1 (y : τ → K) (P : MvPolynomial (Option τ) ℤ)
    (j : ℕ) : Polynomial.derivative^[j] (specialize_except_none_1 y P) = specialize_except_none_1 y ((pderiv none)^[j] P) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      derivative_specialize_except_none]

end Root

private theorem add_square_le_dimension {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : g + g * g ≤ G' g := by
  obtain ⟨⟨-, hG⟩, exists_strip_exp_power⟩ := hL
  have exists_square_parameter_configuration : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG b))
  have homogeneous_component_eq_self_1 : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => (ih b).trans (by rw [Function.iterate_succ_apply']; exact exists_square_parameter_configuration _)
  have h1 : G g ≤ G' g := by
    refine le_trans ?_ (exists_strip_exp_power g)
    rw [Function.iterate_succ_apply]
    exact homogeneous_component_eq_self_1 98 (G g)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG g]

theorem intermediate_field_integrality_holds_3 : nonsingular_coordinates_of_lift := by
  intro G G' hL E g x ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩
  set q := specialize_except_none_1 E.y H
  have hq : q ≠ 0 := fun h => h_ne_zero_173 (specialize_injective_of_independent E.indep (h.trans (map_zero _).symm))
  have h_loc_11490 : ∀ j, (Polynomial.derivative^[j] q).eval x =
      aeval (fun o : Option E.τ => o.elim x E.y) ((pderiv none)^[j] H) := fun j => by
    rw [iterate_derivative_specialize_1, eval_specialize_except_none]
  set m := q.rootMultiplicity x
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq).mpr (by
    rw [Polynomial.IsRoot, eval_specialize_except_none]; exact h_loc_17913)
  have h_loc_14836 : aeval (fun o : Option E.τ => o.elim x E.y) ((pderiv none)^[m] H) ≠ 0 := by
    rw [← h_loc_11490, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _)
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hq)
  have hsucc : (pderiv none)^[m] H = pderiv none ((pderiv none)^[m - 1] H) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [Function.iterate_succ_apply']
  obtain ⟨exists_weighted_homogeneous_monic_relation, hnorm⟩ := iterated_pderiv_degree_and_height_le none H (m - 1)
  have exists_homogeneous_specialization : m ≤ g := by
    by_contra hlt
    have h0 : ((pderiv none)^[m - 1] H).totalDegree = 0 := by have := h_loc_24104.1; omega
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [hsucc, h0, pderiv_C, map_zero] at h_loc_14836
    exact h_loc_14836 rfl
  have hsize := add_square_le_dimension hL g
  refine ⟨(pderiv none)^[m - 1] H, ⟨by have := h_loc_24104.1; omega, ?_⟩, ?_, by rwa [← hsucc]⟩
  · change iterated_polynomial_size _ ≤ _
    calc iterated_polynomial_size ((pderiv none)^[m - 1] H) ≤ 2 ^ g * g ^ g := by
          refine hnorm.trans (Nat.mul_le_mul h_loc_24104.2 ?_)
          exact (Nat.pow_le_pow_left h_loc_24104.1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ 2 ^ g * (2 ^ g) ^ g :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2 ^ (g + g * g) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by omega) hsize
  · rw [← h_loc_11490]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)

end w_arith.V.EffectiveForm_1.Pol_100
