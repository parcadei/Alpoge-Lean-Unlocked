module
public import P.InvariantSiegelFamily_M34407
public import P.CoefficientHeightMonomialLe_M28704

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1
open MvPolynomial

namespace Pol_100

namespace Isn_100

open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2

variable {τ K : Type} [Field K] (y : τ → K)

def exists_homogeneous_dot_product (P : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ τ P).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom

theorem eval_option_specialization (x : K) (P : MvPolynomial (Option τ) ℤ) :
    (exists_homogeneous_dot_product y P).eval x = aeval (fun o : Option τ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [exists_homogeneous_dot_product]
  | add p q hp hq => simp_all [exists_homogeneous_dot_product]
  | mul_X p n hp => cases n <;> simp_all [exists_homogeneous_dot_product]

theorem pderiv_homogeneous_representation (P : MvPolynomial (Option τ) ℤ) :
    exists_homogeneous_dot_product y (pderiv none P) = (exists_homogeneous_dot_product y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [exists_homogeneous_dot_product]
  | add p q hp hq => simp_all [exists_homogeneous_dot_product]
  | mul_X p n hp => cases n <;> simp_all [exists_homogeneous_dot_product, Derivation.leibniz] <;> ring

theorem iterate_pderiv_bound {σ : Type} (i : σ) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ g ∧ coefficient_height ((pderiv i)^[k] P) ≤ g ^ k * 2 ^ g := by
  induction k with
  | zero => exact ⟨hP.1, by simpa [coefficient_height] using hP.2⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(total_degree_pderiv_le_of_le_succ _ i).trans ih.1, (coefficient_height_pderiv_le _ i).trans ?_⟩
    calc _ ≤ g * (g ^ k * 2 ^ g) := Nat.mul_le_mul ih.1 ih.2
      _ = g ^ (k + 1) * 2 ^ g := by ring

theorem pow_mul_two_pow_le {g k : ℕ} (hk : k ≤ g) : g ^ k * 2 ^ g ≤ 2 ^ (g * g + g) := by
  rw [pow_add]
  refine Nat.mul_le_mul_right _ ?_
  calc g ^ k ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left g.lt_two_pow_self.le k
    _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (by positivity) hk
    _ = 2 ^ (g * g) := by rw [← pow_mul]

theorem le_lift_of_le_iterate {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : g * g + g ≤ G' g := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b =>
    ((Nat.le_self_pow (by omega) b).trans (Nat.pow_le_pow_left (by omega) _)).trans (hG.1.2 b)
  calc g * g + g ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

end Isn_100

theorem intermediate_field_integrality_holds_3 : nonsingular_coordinates_of_lift := by
  intro G G' hG E g x ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩
  set q := Isn_100.exists_homogeneous_dot_product E.y H with hq
  have hinj : Function.Injective (aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) :=
    algebraicIndependent_iff_injective_aeval.mp (E.indep.restrictScalars (K := ℚ) Int.cast_injective)
  have tan_101 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr h_ne_zero_173)
  have scaled_root_bound : q.IsRoot x := by rw [Polynomial.IsRoot, hq, Isn_100.eval_option_specialization]; exact h_loc_17913
  set m := q.rootMultiplicity x with h_arg_5314
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos tan_101).mpr scaled_root_bound
  have eva_108 : (Polynomial.derivative^[m] q).eval x ≠ 0 := by
    rw [h_arg_5314, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x tan_101)
  have exists_homogeneous_specialization : m ≤ g := by
    have exists_weighted_homogeneous_monic_relation : m ≤ q.natDegree := by
      by_contra h
      exact eva_108 (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine exists_weighted_homogeneous_monic_relation.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans h_loc_24104.1
  have h_loc_11490 : ∀ k, Isn_100.exists_homogeneous_dot_product E.y ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Isn_100.pderiv_homogeneous_representation, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Isn_100.iterate_pderiv_bound none h_loc_24104 (m - 1)
    have hG' := Isn_100.le_lift_of_le_iterate hG g
    exact ⟨h1.trans (by omega),
      h2.trans ((Isn_100.pow_mul_two_pow_le (by omega)).trans (Nat.pow_le_pow_right (by norm_num) hG'))⟩
  · rw [← Isn_100.eval_option_specialization, h_loc_11490]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← Isn_100.eval_option_specialization, h_loc_11490, Nat.succ_eq_add_one, hsucc]
    exact eva_108

end Pol_100
end w_arith.V.EffectiveForm_1
