import P.PeriodValueModel_M73029
import P.ExistsBoundedLocalIdealExpansion_M64586

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple MvPolynomial

variable {g N k n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F G : V (Fin g) → ℂ}

theorem Wei_100.weighted_frame_shifted_product (h : Adj_101 Ω) (hF : Wei_100 N Ω k F) (hG : Wei_100 N Ω k G) (a : V (Fin g)) :
    Wei_100 N Ω (k + k) fun x => F (x + a) * G (x - a) := by
  have e (x) : F (x + a) * G (x - a) = trdeg_of_independent_coordinate_polynomials k a F x * trdeg_of_independent_coordinate_polynomials k (-a) G x := by
    rw [trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, mul_mul_mul_comm, ← determinant_product_equations_add, ← neg_one_smul ℝ a, sym_smul_left, neg_one_smul, ← sub_eq_add_neg]
    simp [ex_zero_2]
  refine ⟨?_, fun l => _root_.funext fun x => ?_⟩
  · obtain ⟨p, hp, f670928⟩ := hF.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials h a
    obtain ⟨q, hq, eq⟩ := hG.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials h (-a)
    refine ⟨p * q, hp.mul hq, fun x => (e x).trans ?_⟩
    rw [f670928, eq, mul_mul_mul_comm, ← determinant_product_equations_add]
    push_cast
    rw [add_mul, Pi.mul_apply]
  · rw [← congrFun (hF.period l) (x + a), ← congrFun (hG.period l) (x - a), trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, mul_mul_mul_comm, ← determinant_product_equations_add,
      add_right_comm, add_sub_right_comm, sub_eq_add_neg x a, ← neg_one_smul ℝ a, sym_add_right_1, sym_add_right_1,
      sym_smul_right_2]
    congr 2
    push_cast
    ring

theorem Wei_100.vanish_nsmul_of_initial_vanishing (h : Adj_101 Ω) (hN : Even N) (N₀ : N ≠ 0) (hF : Wei_100 N Ω k F) (k₀ : k ≠ 0)
    {a : V (Fin g)} (z : ∀ j < ((k + k) * N ^ 2) ^ g, F (j • a) = 0) (j : ℕ) : F (j • a) = 0 := by
  induction j using Nat.strong_induction_on with
  | _ J ih =>
  by_contra ne
  choose b hb using fun s : Fin (J + 1) =>
    Function.ne_iff.1 (normalized_point_ne_zero h hN N₀ ((J - s.1) • a - s.1 • a))
  have := Wei_100.elliptic_relation_descent h hN N₀ (k := k + k) (by omega) (α := Fin (J + 1)) (fun s =>
    hF.weighted_frame_shifted_product h (mul_one k ▸ (weighted_frame_generic_point h hN (b s)).pow k) (s.1 • a))
    (Fintype.linearIndependent_iff.2 fun c hc s => by
      induction s using WellFoundedGT.induction with
      | ind s up =>
      have e := congrFun hc ((J - s.1) • a)
      rw [Finset.sum_apply, Finset.sum_eq_single s (fun u _ us => by
        rcases us.lt_or_gt with lt | gt
        · have : u.1 < s.1 := lt
          simp only [Pi.smul_apply, ← add_smul, ih (J - s + u) (by omega), zero_mul, smul_zero]
        · rw [up u gt, zero_smul, Pi.zero_apply]) (by simp)] at e
      simp only [Pi.smul_apply, ← add_smul, Nat.sub_add_cancel s.is_le] at e
      exact (mul_eq_zero.1 e).resolve_right (mul_ne_zero ne (pow_ne_zero k (hb s))))
  simp only [Fintype.card_fin] at this
  exact ne (z J this)

def polynomial_order_bound (g N k : ℕ) : ℕ := ((k + k) * N ^ 2) ^ g + 1

theorem PeriodValueModel.hom_103 {L : Type} [Field L] (o : PeriodValueModel g N L) (hN : Even N) (N₀ : N ≠ 0)
    {Q : MvPolynomial (FiniteRelationWitnesses (Fin g) N) ℂ} (hQ : Q.IsHomogeneous n) (hn : n ≤ k)
    (z : ∀ j < polynomial_order_bound g N k, eval (exi_109 N o.Ω (j • o.a)) Q = 0) (x) : eval (exi_109 N o.Ω x) Q = 0 := by
  rcases eq_or_ne n 0 with rfl | n₀
  · have := z 0 (Nat.succ_pos _)
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hQ.totalDegree_le), eval_C] at this ⊢
    exact this
  · exact o.dense Q n hQ ((weighted_frame_of_homogeneous o.exi_130 hN id hQ).vanish_nsmul_of_initial_vanishing o.exi_130 hN N₀ n₀ fun j hj =>
      z j (hj.trans_le (le_add_right (by gcongr)))) x

end NumberFieldEmbeddings_1
