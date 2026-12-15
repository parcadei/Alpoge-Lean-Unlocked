import P.Core_M92971
import P.WeightedDegreeSequenceCondition_M01073
import P.EventuallyReduceMulSpanPow_M70710
set_option autoImplicit false
open E291425 PolynomialExtensions_1 WeierstrassCoordinates_1 IntegralPolynomials.EffectiveForm_1
open MvPolynomial (aeval optionEquivLeft)
open ArithmeticPolynomials_5.B.Z (bounded_mv_polynomial_mono bounded_option_coeff aeval_rename_option_1)
noncomputable section

namespace FieldCoordinates_2.PolynomialSubmodules_1
variable {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] {O : ValuationSubring Ω} {u u' : Ω} {c c' : Alg_100} {p : Polynomial Ω} {p' : Polynomial Alg_100}
def rational_matrix_point_condition (O : ValuationSubring Ω) (u : Ω) (c : Alg_100) : Prop := O.valuation (u - algebraMap Alg_100 Ω c) < 1
omit [Algebra Alg_100 Ω] in
theorem cont_diff_at_smul_fderiv_apply (h : O.valuation u < 1) (h' : O.valuation u' ≤ 1) : O.valuation (u * u') < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' h').trans_lt h
omit [Algebra Alg_100 Ω] in
theorem exists_adjoin_coeffs_of_valuation_cover (p0 : p ≠ 0) (h : ∀ i ∈ p.support, O.valuation (p.coeff i) = 1) (e : p.eval u = 0) (u0 : u ≠ 0) :
    O.valuation u = 1 := by_contra fun n => by
  have v0 : 0 < O.valuation u := (Valuation.pos_iff _).2 u0
  obtain ⟨j, hj, m⟩ := p.support.exists_max_image (fun i => O.valuation u ^ i) (Polynomial.support_nonempty.2 p0)
  have t : ∀ i ∈ p.support, O.valuation (p.coeff i * u ^ i) = O.valuation u ^ i := fun i s => by rw [map_mul, map_pow, h i s, one_mul]
  have := O.valuation.map_sum_eq_of_lt (f := fun i => p.coeff i * u ^ i) hj fun i s => by
    obtain ⟨a, b⟩ := Finset.mem_sdiff.1 s
    rw [t i a, t j hj]
    exact (m i a).lt_of_ne fun q => b (Finset.mem_singleton.2 (pow_right_injective₀ v0 n q))
  rw [Polynomial.eval_eq_sum, Polynomial.sum] at e
  rw [e, t j hj, map_zero] at this
  exact (pow_pos v0 j).ne this
omit [Algebra Alg_100 Ω] in
theorem power_series_map_of_derivations (sp : p.Splits) (h : ∀ z ∈ p.roots, 1 ≤ O.valuation (u - z)) (l : O.valuation (u' - u) ≤ 1) :
    O.valuation (p.eval u') ≤ O.valuation (p.eval u) := by
  rw [sp.eval_eq_prod_roots, sp.eval_eq_prod_roots, map_mul, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  refine mul_le_mul' le_rfl (Multiset.prod_map_le_prod_map _ _ fun z m => ?_)
  have := O.valuation.map_add_le (l.trans (h z m)) le_rfl
  rwa [sub_add_sub_cancel] at this
theorem add (h : rational_matrix_point_condition O u c) (h' : rational_matrix_point_condition O u' c') : rational_matrix_point_condition O (u + u') (c + c') := by
  unfold rational_matrix_point_condition; rw [map_add, add_sub_add_comm]; exact O.valuation.map_add_lt h h'
theorem self (c : Alg_100) : rational_matrix_point_condition O (algebraMap Alg_100 Ω c) c := by simp [rational_matrix_point_condition]
theorem valuation_bound_polynomial_eval (h : ∀ i, rational_matrix_point_condition O (p.coeff i) (p'.coeff i)) (l : O.valuation u ≤ 1) :
    O.valuation (p.eval u - (p'.map (algebraMap Alg_100 Ω)).eval u) < 1 := by
  rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
  exact O.valuation.map_sum_lt one_ne_zero fun i _ => cont_diff_at_smul_fderiv_apply (by rw [Polynomial.coeff_sub, Polynomial.coeff_map]; exact h i)
    (by rw [map_pow]; exact pow_le_one' l i)
theorem aeval_tower_eq_eval_map (c : Alg_100) : (p'.map (algebraMap Alg_100 Ω)).eval (algebraMap Alg_100 Ω c) = algebraMap Alg_100 Ω (p'.eval c) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
section
variable (algebraic_relation_of_cofinite_specializations : ∀ c, algebraMap Alg_100 Ω c ∈ O)
include algebraic_relation_of_cofinite_specializations
theorem diagonal_exponent_le_add_one (c : Alg_100) : O.valuation (algebraMap Alg_100 Ω c) ≤ 1 := (O.valuation_le_one_iff _).2 (algebraic_relation_of_cofinite_specializations c)
theorem valuation_aeval_eq_one_map (h : c ≠ 0) : O.valuation (algebraMap Alg_100 Ω c) = 1 := (diagonal_exponent_le_add_one algebraic_relation_of_cofinite_specializations c).antisymm (not_lt.1 fun l => by
  have := cont_diff_at_smul_fderiv_apply l (diagonal_exponent_le_add_one algebraic_relation_of_cofinite_specializations c⁻¹)
  rw [← map_mul, mul_inv_cancel₀ h, map_one, map_one] at this
  exact this.false)
theorem le (h : rational_matrix_point_condition O u c) : O.valuation u ≤ 1 := by
  have := O.valuation.map_add_le (le_of_lt h) (diagonal_exponent_le_add_one algebraic_relation_of_cofinite_specializations c)
  rwa [sub_add_cancel] at this
theorem tendsto_of_flat_valuation_transfer (h : rational_matrix_point_condition O u c) (n : c ≠ 0) : O.valuation u = 1 :=
  (O.valuation.map_eq_of_sub_lt (lt_of_lt_of_eq h (valuation_aeval_eq_one_map algebraic_relation_of_cofinite_specializations n).symm)).trans (valuation_aeval_eq_one_map algebraic_relation_of_cofinite_specializations n)
theorem mul (h : rational_matrix_point_condition O u c) (h' : rational_matrix_point_condition O u' c') : rational_matrix_point_condition O (u * u') (c * c') := by
  unfold rational_matrix_point_condition
  rw [show u * u' - algebraMap Alg_100 Ω (c * c') = (u - algebraMap Alg_100 Ω c) * u' + (u' - algebraMap Alg_100 Ω c') * algebraMap Alg_100 Ω c by
    rw [map_mul]; ring]
  exact O.valuation.map_add_lt (cont_diff_at_smul_fderiv_apply h (le algebraic_relation_of_cofinite_specializations h')) (cont_diff_at_smul_fderiv_apply h' (diagonal_exponent_le_add_one algebraic_relation_of_cofinite_specializations c))
theorem exi_104 (h : rational_matrix_point_condition O u c) (n : c ≠ 0) : rational_matrix_point_condition O u⁻¹ c⁻¹ := by
  have e := tendsto_of_flat_valuation_transfer algebraic_relation_of_cofinite_specializations h n
  have u0 : u ≠ 0 := by rintro rfl; simp at e
  have c0 := (map_ne_zero (algebraMap Alg_100 Ω)).2 n
  unfold rational_matrix_point_condition
  rw [show u⁻¹ - algebraMap Alg_100 Ω c⁻¹ = (u - algebraMap Alg_100 Ω c) * -(u⁻¹ * algebraMap Alg_100 Ω c⁻¹) by rw [map_inv₀]; field_simp; ring]
  exact cont_diff_at_smul_fderiv_apply h (by rw [Valuation.map_neg, map_mul, map_inv₀, e, inv_one, one_mul]; exact diagonal_exponent_le_add_one algebraic_relation_of_cofinite_specializations _)
theorem aeval_preserves_congruence {R κ : Type} [CommRing R] {_ : Algebra R Alg_100} {_ : Algebra R Ω} (e : ∀ a, algebraMap R Ω a = algebraMap Alg_100 Ω (algebraMap R Alg_100 a))
    {w : κ → Ω} {ξ : κ → Alg_100} (h : ∀ l, rational_matrix_point_condition O (w l) (ξ l)) (P : MvPolynomial κ R) : rational_matrix_point_condition O (aeval w P) (aeval ξ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, e]; exact self _
  | add p q hp hq => rw [map_add, map_add]; exact add hp hq
  | mul_X p i hp => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; exact mul algebraic_relation_of_cofinite_specializations hp (h i)
theorem prime_ideal_matrix_lift {κ : Type} {_ : Algebra ℤ Alg_100} {_ : Algebra ℤ Ω} {w : κ → Ω} {ξ : κ → Alg_100} (h : ∀ l, rational_matrix_point_condition O (w l) (ξ l)) (P : MvPolynomial κ ℤ) :
    rational_matrix_point_condition O (aeval w P) (aeval ξ P) := aeval_preserves_congruence algebraic_relation_of_cofinite_specializations (fun a => by rw [eq_intCast, eq_intCast, map_intCast]) h P
theorem exists_denominator_dual_derivation_basis (h : ∀ i, rational_matrix_point_condition O (p.coeff i) (p'.coeff i)) (c : Alg_100) : rational_matrix_point_condition O (p.eval (algebraMap Alg_100 Ω c)) (p'.eval c) := by
  have := valuation_bound_polynomial_eval h (diagonal_exponent_le_add_one algebraic_relation_of_cofinite_specializations c)
  rwa [aeval_tower_eq_eval_map] at this
theorem coordinate_derivative_of_simple_root (h : ∀ i, rational_matrix_point_condition O (p.coeff i) (p'.coeff i)) (n : p' ≠ 0) (e : p.eval u = 0) (l : O.valuation u ≤ 1) : ∃ c, rational_matrix_point_condition O u c :=
  by_contra fun m => by
  obtain ⟨c, hc⟩ := not_forall.1 (mt (Polynomial.zero_of_eval_zero p') n)
  have a := valuation_bound_polynomial_eval h l
  have b := power_series_map_of_derivations (O := O) (u := u) ((IsAlgClosed.splits p').map (algebraMap Alg_100 Ω)) (fun z s => by
    rw [(IsAlgClosed.splits p').roots_map] at s
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 s
    exact not_lt.1 fun v => m ⟨c, v⟩) (O.valuation.map_sub_le (diagonal_exponent_le_add_one algebraic_relation_of_cofinite_specializations c) l)
  rw [e, zero_sub, Valuation.map_neg] at a
  rw [aeval_tower_eq_eval_map, valuation_aeval_eq_one_map algebraic_relation_of_cofinite_specializations hc] at b
  exact a.not_ge b
theorem lift [IsAlgClosed Ω] (h : ∀ i, rational_matrix_point_condition O (p.coeff i) (p'.coeff i)) (n : p' ≠ 0) (e : p'.eval c = 0) : ∃ z, p.eval z = 0 ∧ rational_matrix_point_condition O z c :=
  by_contra fun m => by
  obtain ⟨c', hc⟩ := not_forall.1 (mt (Polynomial.zero_of_eval_zero p') n)
  have a := exists_denominator_dual_derivation_basis algebraic_relation_of_cofinite_specializations h c
  have b := power_series_map_of_derivations (O := O) (IsAlgClosed.splits p) (fun z s => not_lt.1 fun v => m ⟨z, Polynomial.isRoot_of_mem_roots s,
    (O.valuation.map_sub_swap _ _).trans_lt v⟩) (O.valuation.map_sub_le (diagonal_exponent_le_add_one algebraic_relation_of_cofinite_specializations c') (diagonal_exponent_le_add_one algebraic_relation_of_cofinite_specializations c))
  rw [rational_matrix_point_condition, e, map_zero, sub_zero] at a
  rw [tendsto_of_flat_valuation_transfer algebraic_relation_of_cofinite_specializations (exists_denominator_dual_derivation_basis algebraic_relation_of_cofinite_specializations h c') hc] at b
  exact a.not_ge b
end

theorem val : prime_field_principle := fun Ω τ _ _ _ _ G M => by
  have k : ∀ {u c}, rational_matrix_point_condition M.O u c → M.BaseChangeCompatibility u ∧ M.val u = c := fun h => by
    obtain rfl := M.spec _ _ h
    exact ⟨h, rfl⟩
  refine ⟨fun g u l ⟨_, H, h0, hb, he⟩ => ?_, fun κ w h => ⟨fun P => k (aeval_preserves_congruence M.algebraic_relation_of_cofinite_specializations (fun _ => rfl) h P), fun P => k (prime_ideal_matrix_lift M.algebraic_relation_of_cofinite_specializations h P)⟩,
    fun u h n => k (exi_104 M.algebraic_relation_of_cofinite_specializations h n), fun p p' c h n e => (lift M.algebraic_relation_of_cofinite_specializations (fun i => (h i).2 ▸ (h i).1) n e).imp fun z v => ⟨v.1, k v.2⟩⟩
  obtain rfl | u0 := eq_or_ne u 0
  · exact ⟨(k (c := 0) (by simp [rational_matrix_point_condition])).1, fun _ => rfl⟩
  rw [← aeval_rename_option_1, Polynomial.eval₂_eq_eval_map] at he
  replace h0 := Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 h0)
  replace hb := fun j => bounded_mv_polynomial_mono (bounded_option_coeff hb j) l
  generalize optionEquivLeft ℤ τ H = q at he h0 hb
  have ne : ∀ j, q.coeff j ≠ 0 → aeval (fun t => M.val (M.y t)) (q.coeff j) ≠ 0 := fun j n e => M.gen ⟨_, n, hb j, e⟩
  have un : ∀ j, q.coeff j ≠ 0 → M.O.valuation (aeval M.y (q.coeff j)) = 1 := fun j n => tendsto_of_flat_valuation_transfer M.algebraic_relation_of_cofinite_specializations (prime_ideal_matrix_lift M.algebraic_relation_of_cofinite_specializations M.pt _) (ne j n)
  have v := exists_adjoin_coeffs_of_valuation_cover (O := M.O) (fun e => by
    have a := un _ h0
    have b : aeval M.y (q.coeff q.natDegree) = 0 := (Polynomial.coeff_map _ _).symm.trans (congrArg (Polynomial.coeff · _) e)
    rw [b, map_zero] at a
    exact zero_ne_one a) (fun i s => (congrArg _ (Polynomial.coeff_map _ _)).trans
      (un i (Polynomial.mem_support_iff.1 (Polynomial.support_map_subset _ _ s)))) he u0
  obtain ⟨c, hc⟩ := coordinate_derivative_of_simple_root (p' := q.map (aeval (fun t => M.val (M.y t)) : _ →ₐ[ℤ] Alg_100)) M.algebraic_relation_of_cofinite_specializations (fun i => by
    rw [Polynomial.coeff_map, Polynomial.coeff_map]; exact prime_ideal_matrix_lift M.algebraic_relation_of_cofinite_specializations M.pt _)
    (fun e => ne _ h0 ((Polynomial.coeff_map _ _).symm.trans (congrArg (Polynomial.coeff · _) e))) he v.le
  refine ⟨(k hc).1, fun e => ?_⟩
  rw [rational_matrix_point_condition, ← (k hc).2, e, map_zero, sub_zero, v] at hc
  exact hc.false.elim
end FieldCoordinates_2.PolynomialSubmodules_1
