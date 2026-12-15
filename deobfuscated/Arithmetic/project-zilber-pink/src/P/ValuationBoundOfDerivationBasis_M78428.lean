import P.PowerSeriesEvaluationCondition_M24435
import P.ExistsRightInverseMinorBound_M77142

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ValuedPolynomial_2
open Polynomial PolynomialMethods.K
variable {V : ValuationSubring ℂ} {R p : ℕ} {z : ℂ}

theorem valuation_subring_ne_top (hp : p.Prime) (l : V.valuation p < 1) : V ≠ ⊤ := by
  rintro rfl
  have := (ValuationSubring.valuation_le_one_iff ⊤ (p : ℂ)⁻¹).2 trivial
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.ne_zero)))] at this
  exact l.not_ge this
open Classical in
theorem valuation_of_dependent (arithmetic_valuation_condition_holds : arithmetic_valuation_condition) (hp : p.Prime) (b : R < p) (l : V.valuation p < 1) (h : is_dependent_over_set R z) : V.valuation z = if z = 0 then 0 else 1 := by
  split_ifs with e
  · simp [e]
  have := (V.valuation_le_one_iff _).2 ((arithmetic_valuation_condition_holds R _ (arithmetic_valuation_condition_holds R z h).2.2.1).2.2.2.2.2.1 p hp b V l)
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 e))] at this
  exact le_antisymm ((V.valuation_le_one_iff _).2 ((arithmetic_valuation_condition_holds R z h).2.2.2.2.2.1 p hp b V l)) this
theorem valuation_bound_of_derivation_basis (arithmetic_valuation_condition_holds : arithmetic_valuation_condition) : half_support_integral := by
  intro R S _ d h p hp b V l
  obtain ⟨q, hq, c, W, m, s⟩ := h R
  have k : ∀ P : MvPolynomial (WeightedAutomorphyFactor.ι ℂ Unit) ℂ, ZeroFreePolydisc R P → is_dependent_over_set R (ev () P) := fun P h => by
    have : IsEmpty (WeightedAutomorphyFactor.ι ℂ Unit) := inferInstanceAs (IsEmpty Empty)
    rw [ev, MvPolynomial.eq_C_of_isEmpty P, MvPolynomial.eval_C]; exact h.2 0
  refine d ⟨W, valuation_subring_ne_top hq m⟩ () ⟨V, valuation_subring_ne_top hp l⟩ () (fun P Q u v => ?_) s
  show W.valuation _ ≤ W.valuation _ ↔ V.valuation _ ≤ V.valuation _
  rw [valuation_of_dependent arithmetic_valuation_condition_holds hq c m (k P u), valuation_of_dependent arithmetic_valuation_condition_holds hq c m (k Q v), valuation_of_dependent arithmetic_valuation_condition_holds hp b l (k P u), valuation_of_dependent arithmetic_valuation_condition_holds hp b l (k Q v)]
  split_ifs <;> simp
theorem finite_dependent_elements (R : ℕ) : {z : ℂ | is_dependent_over_set R z}.Finite := by
  classical
  refine (bUnion_roots_finite (Int.castRingHom ℂ) R (Set.finite_Icc (-R : ℤ) R)).subset fun z ⟨P, a, b, c, d⟩ =>
    Set.mem_iUnion₂.2 ⟨P, ⟨b, fun i => abs_le.1 (c i)⟩, Multiset.mem_toFinset.2 ((mem_roots
      ((Polynomial.map_ne_zero_iff Int.cast_injective).2 a)).2 ((eval_map _ _).trans d))⟩
theorem pow_lt_of_scaled_bound (arithmetic_valuation_condition_holds : arithmetic_valuation_condition) : paired_coordinate_map_2 := by
  intro R S V c r d un h x xV y s
  by_contra n
  obtain ⟨x0, y2, mixed_anticommutator_eq_scaled_delta⟩ := exi_138 (R := R) xV (le_trans (by norm_num) (show 65536 ≤ R from r)) (show R ≤ A 1 R from (lt_ack_right 6 R).le) n
  obtain ⟨u, u1, k⟩ := exists_quartic_duplication_matrix (finite_dependent_elements R) (fun z t => ⟨is_integral_div_pow_of_chart (arithmetic_valuation_condition_holds R z t).2.2.2.2.1, is_integral_div_pow_of_chart (arithmetic_valuation_condition_holds R _ (arithmetic_valuation_condition_holds R z t).2.2.1).2.2.2.2.1⟩) xV x0 y2.le mixed_anticommutator_eq_scaled_delta
  have h_loc_9419 : u * x ∈ V := mul_mem ((V.valuation_le_one_iff u).1 u1.le) xV
  have t0 : ((c.factorial : ℂ) * (u * x)) ^ c ≠ 0 := pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 c.factorial_ne_zero)
    (mul_ne_zero (by rintro rfl; simp at u1) x0))
  have vanish_of_mul_vec_eq_zero : V ≠ ⊤ := by rintro rfl; exact n trivial
  have s' : S V (u * x, y) := by simpa using un x y u 1 u1 (map_one _) s
  have := h _ h_loc_9419 _ (d ⟨V, vanish_of_mul_vec_eq_zero⟩ (u * x, y) ⟨V, vanish_of_mul_vec_eq_zero⟩ (u * x, ((c.factorial * (u * x)) ^ c)⁻¹ * y)
    (k _ (nonproportional_of_distinct_unit_residues (pow_mem (mul_mem (natCast_mem V _) h_loc_9419) c) t0)) s')
  rw [mul_inv_cancel_left₀ t0] at this
  exact y2.not_ge ((V.valuation_le_one_iff y).2 this)

end PolynomialMethods.ValuedPolynomial_2
