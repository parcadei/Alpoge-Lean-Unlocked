import P.Core_M92971
import P.EventuallyReduceMulSpanPow_M70710
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArithmeticPolynomials_5.B
open MvPolynomial IntegralPolynomials.EffectiveForm_1 IntegralPolynomials.IntegralPolynomialCoordinates Z Set
open Fintype (card)
variable {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g k : ℕ} {y : τ → L} {w : κ → L}
theorem Z.scaled_span_pow_mul_mem (h : 3 * g + 5 ≤ k) : integrality_degree_bound_2 (3 * g) (k + 2) + k + 1 ≤ k ^ (8 * (3 * g + 2) ^ 3 + 1) := by
  have a : integrality_degree_bound_2 (3 * g) (k + 2) ≤ k ^ (8 * (3 * g + 2) ^ 3) :=
    (Nat.pow_le_pow_left (show _ ≤ k ^ 2 by nlinarith) _).trans_eq (by rw [← pow_mul]; congr 1; ring)
  have b := Nat.le_self_pow (show 8 * (3 * g + 2) ^ 3 ≠ 0 by positivity) k
  rw [pow_succ]
  nlinarith
theorem Inv_100.valuation_specialization (F : Inv_100 g y w) {σ : Type} [Fintype σ] (p : Option σ → MvPolynomial κ ℤ) (c : card (Option σ) ≤ g) (h : 3 * g + 5 ≤ k)
    (b : ∀ i, Bounded_1 k (p i) ∧ constantCoeff (p i) = 0) (f : uniform_number_field_property_2 fun i => aeval w (p i))
    (i : AlgebraicIndependent ℤ fun i => aeval w (p (some i))) :
    ∃ R : MvPolynomial κ ℤ, Bounded_1 (T 8 (k ^ (8 * (3 * g + 2) ^ 3 + 1))) R ∧ aeval w R = 0 ∧ constantCoeff R ≠ 0 := by
  obtain ⟨n, l⟩ := f.valuation_specialization i
  obtain ⟨P, o, s, e⟩ := F.exists_polynomial_relation_of_finrank_lt (u := fun i => aeval w (p i)) (fun i => ⟨p i, 1, (b i).1, evr_100, by simp, by simp⟩) (by omega) c n
  obtain ⟨W, d, z, a⟩ := l P o e
  have t := scaled_span_pow_mul_mem h
  generalize k ^ (8 * (3 * g + 2) ^ 3 + 1) = K at t ⊢
  replace s : Bounded_1 K P := bounded_mv_polynomial_mono s
  have auxiliary_coefficient_bound : Bounded_1 (3 * (K + 1) ^ Nat.card (Option σ) + K) W := ⟨((totalDegree_le_of_dvd_of_isDomain d o).trans s.1).trans (Nat.le_add_left _ _),
    (exists_pos_of_local_eval_bounds o d s.1).trans (by rw [pow_add 2]; exact Nat.mul_le_mul_left _ s.2)⟩
  refine ⟨aeval p W, bounded_mv_polynomial_mono ((block_diagonal_adjoint _ κ _ k W 0).2.2.2.2.2.2.2.2.2.2.2.1 auxiliary_coefficient_bound p fun i => (b i).1) ?_, (polynomial_intertwine_of_linear (aeval w : _ →ₐ[ℤ] L).toRingHom p W).trans z,
    a p fun i => (b i).2⟩
  have := le_iterate 0 K
  have : k ≤ T 0 K := exists_alg_hom_of_relations 0
  have : Nat.card (Option σ) ≤ T 0 K := exists_alg_hom_of_relations 0 (by rw [Nat.card_eq_fintype_card]; omega)
  refine flat_local_transfer_1 8 0 ?_
  repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (apply Le.bounded_projection_nat_cast; decide) | apply Le.add | apply Le.mul | apply Le.pow
theorem Inv_100.exists_quartic_duplication_matrix (F : Inv_100 g y w) (n : ℕ) : ∀ (k : ℕ) (σ : Type) [Fintype σ] (p : σ → MvPolynomial κ ℤ), card σ = n → n ≤ g → 3 * g + 5 ≤ k →
    (∀ i, Bounded_1 k (p i) ∧ constantCoeff (p i) = 0) → (uniform_number_field_property_2 fun i => aeval w (p i)) →
    ∃ R : MvPolynomial κ ℤ, Bounded_1 (T 8 (k ^ (8 * (3 * g + 2) ^ 3 + 1) ^ n)) R ∧ aeval w R = 0 ∧ constantCoeff R ≠ 0 := by
  classical
  induction n with
  | zero => exact fun k σ _ p c _ _ _ f => (Fintype.card_eq_zero_iff.1 c).elim (f ⊤ fun _ => ValuationSubring.mem_top _).choose
  | succ n ih =>
    intro k σ _ p c l h b f
    obtain ⟨j, -⟩ := f ⊤ fun _ => ValuationSubring.mem_top _
    have cd : ∀ j : σ, card {i // i ≠ j} = n := fun j => by
      have := Fintype.card_congr (Equiv.optionSubtypeNe j)
      rw [Fintype.card_option] at this
      omega
    have t := scaled_span_pow_mul_mem h
    by_cases i : AlgebraicIndependent ℤ fun i : {i // i ≠ j} => aeval w (p i) / aeval w (p j)
    · obtain ⟨j', i'⟩ := exists_independent_coordinate_ratios (u := fun i => aeval w (p i)) j i
      obtain ⟨R, r, s⟩ := F.valuation_specialization (p ∘ Equiv.optionSubtypeNe j') (by rw [Fintype.card_option, cd]; exact l) h (fun _ => b _)
        (fun O q => let ⟨l, m⟩ := f O q; ⟨(Equiv.optionSubtypeNe j').symm l, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using m⟩) i'
      exact ⟨R, bounded_mv_polynomial_mono r (transform_mono le_rfl (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow n.succ_ne_zero _))), s⟩
    · obtain ⟨μ, o, s, e⟩ := F.exists_polynomial_relation_of_finrank_lt (k := k) (u := fun i : {i // i ≠ j} => aeval w (p i) / aeval w (p j))
        (fun i => if z : aeval w (p j) = 0 then ⟨0, 1, exi_122, evr_100, by simp, by simp [z]⟩ else
        ⟨p i, p j, (b _).1, (b _).1, z, mul_div_cancel₀ _ z⟩) (by omega) (by rw [cd]; omega) i
      obtain ⟨v, m, z⟩ := field_range_le_of_ratios_generate o
      rw [pow_succ' _ n, pow_mul]
      refine ih _ _ (fun i : {i // i ≠ j} => p i - C (v i) * p j) (cd j) (by omega) (by omega) (fun i => ⟨bounded_mv_polynomial_mono (bounded_sub_of_same_bound (bounded_mv_polynomial_mono (b i).1)
        (matrix_bound_mul_1 (bounded_constant (((m i).trans s.1).trans Nat.lt_two_pow_self.le)) (b j).1)) t, by simp [(b _).2]⟩) ?_
      simpa using f.proj j e z

theorem homogeneous_pullback_vanishing : bounded_relation_of_valuation_cover := by
  intro L τ κ _ _ _ _ g y w F f
  have := F.2.1
  obtain ⟨R, b, r⟩ := F.exists_quartic_duplication_matrix _ (3 * g + 5) κ X rfl (by omega) le_rfl (fun i => ⟨bounded_mv_polynomial_mono (variable_degree_and_coeff_sum_le i), by simp⟩) (by simp only [aeval_X]; exact f)
  refine ⟨R, bounded_mv_polynomial_mono b (box_integer_coordinates (growth_comp_le (k := 10) (x := g) ?_)), r⟩
  have x : ∀ {j}, Le j (T 0 g) g := .measure_singleton_eq_zero (le_iterate 0 g)
  exact flat_local_transfer_1 10 0 (.pow (.add (.mul .exists_exponential_counting_parameters x) .exists_exponential_counting_parameters) (.pow (.add (.mul .exists_exponential_counting_parameters (.pow (.add (.mul .exists_exponential_counting_parameters x) .exists_exponential_counting_parameters) .exists_exponential_counting_parameters)) .exists_exponential_counting_parameters) (.measure_singleton_eq_zero (exists_alg_hom_of_relations 0))))

end ArithmeticPolynomials_5.B
