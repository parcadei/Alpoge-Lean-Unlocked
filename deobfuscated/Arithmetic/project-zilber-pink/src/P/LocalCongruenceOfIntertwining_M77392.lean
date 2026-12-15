import P.ExistsMonicDivisionDegreeBound_M25418
import P.ContDiffAndPolynomialOfLinearGenerator_M90223

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PolynomialMethods.K
open MvPolynomial AckermannBounds_1 P
variable {R d i j k l : ℕ} {s : Sc} {K α σ : Type} [Field K] [WeightedAutomorphyFactor K α]
theorem exists_bounded_configuration (x : ℕ) : 9 * x ≤ ack 5 x := by
  have := @Nat.lt_two_pow_self x
  refine le_trans ?_ ((ack_succ_right_le_ack_succ_left 3 _).trans (ack_succ_right_le_ack_succ_left 4 x))
  rw [ack_three, add_assoc, add_assoc, pow_add]; omega
def det_102 (b : ContainsSpecialLinear_1 R) : Sc := ⟨(ack 5)^[2], R, (ack_mono_right 5).iterate 2,
  fun x b => ((is_term_fintype_sum 1 b).le x b).trans (ack_mono_right 5 (lt_ack_right 5 x).le), b⟩
instance {b : ContainsSpecialLinear_1 R} : ScaleDominates (det_102 b) R 0 := ⟨le_rfl⟩
theorem special_linear_bound_aux (b : ContainsSpecialLinear_1 R) (j : ℕ) (h : j ≤ 9999 := by omega) : (det_102 b).arithmetic_function_family_of_intertwining j ≤ A 1 R := by
  have e : ∀ r c, ack 6 (r + c) = (ack 5)^[c] (ack 6 r) := fun r c => by
    induction c with
    | zero => rfl
    | succ c t => rw [Function.iterate_succ_apply', ← t, ← add_assoc, ack_succ_succ]
  have : 65536 ≤ R := b
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 * j := ⟨R - 2 * j, by omega⟩
  exact ((congrFun (Function.iterate_mul _ 2 j) _).ge.trans ((ack_mono_right 5).iterate _
    ((show r + 2 * j ≤ 9 * r by omega).trans ((exists_bounded_configuration r).trans (ack_le_ack (by omega) le_rfl))))).trans_eq (e r _).symm
theorem product_coordinate_model_of_bound [CharZero K] {T : EvenAutomorphicFunctionConditions K} (ρ : ∀ w, estimate_le_of_index_le.CanonicalAnticommutationRelations (T.r w)) (c : ∀ w w', estimate_le_of_index_le.Core (T.r w) (T.r w')) (b : ContainsSpecialLinear_1 R) : ProductCoordinateModel T (det_102 b) :=
  ⟨fun _ β _ _ R o p q _ _ _ _ h => have : 65536 ≤ R := o
    estimate_le_of_index_le.exists_equiv_extension ρ c (by omega) p q (eqv_mono h ((estimate_le_of_index_le.ack_succ_add 4 _ R).trans (ack_mono_right 5
      ((show R + (7 * smooth_transition_chain_rule K β + 14) ≤ 9 * R by omega).trans (exists_bounded_configuration R)))))⟩
instance {b : ContainsSpecialLinear_1 R} : ProductCoordinateModel period_point_functional (det_102 b) := product_coordinate_model_of_bound (T := period_point_functional) (fun _ => estimate_le_of_index_le.anticommutation_partner_unique) (fun _ _ => estimate_le_of_index_le.core_equality) b
instance {b : ContainsSpecialLinear_1 R} : ProductCoordinateModel complex_series_value (det_102 b) := product_coordinate_model_of_bound (T := complex_series_value) (fun _ => box_parametrization_principle.real_order_relations) (fun _ _ => admissible_parameter_pair.exists_quartic_duplication_matrix) b
instance {b : ContainsSpecialLinear_1 R} : ProductCoordinateModel complex_automorphic_norm (det_102 b) := product_coordinate_model_of_bound (T := complex_automorphic_norm) (fun w : {O : ValuationSubring ℂ // O ≠ ⊤} => NormalizedMultiplicativeWeight.partial_derivative_relations (v := w.1.valuation))
  (fun w w' : {O : ValuationSubring ℂ // O ≠ ⊤} => NormalizedMultiplicativeWeight.exists_quartic_duplication_matrix (NormalizedMultiplicativeWeight.mul_le_small_rpow w.2) (NormalizedMultiplicativeWeight.mul_le_small_rpow w'.2)) b
theorem bound_of_contains_special_linear (b : ContainsSpecialLinear_1 R) (n : ℕ) [h : ScaleDominates (det_102 b) n j] (l : j ≤ 9999 := by first | decide | omega) : n ≤ A 1 R := h.le.trans (special_linear_bound_aux b j l)
theorem bounded_relation_estimate (b : ContainsSpecialLinear_1 R) {T : EvenAutomorphicFunctionConditions K} {S : T.W → α → Prop} [h : HasBoundedRelationComplexity T (det_102 b) S j] (l : j ≤ 9999 := by first | decide | omega) :
    expression_bound_condition T (A 1 R) S := expression_bound_condition_mono h.h (special_linear_bound_aux b j l)
theorem projector_data_of_specialized_root {φ : α × K → K} (h : GeneratedDegreeBound K R φ) {a : α} {z : K} (e : φ (a, z) = 0) (n : ∃ t, φ (a, t) ≠ 0) : ArithmeticProjectorData K R a z := fun _ =>
  (h ()).imp fun _ p => ⟨p.1, (p.2 _).symm.trans e, n.imp fun _ u v => u ((p.2 _).trans v)⟩

variable [Fintype σ] [DecidableEq σ]
abbrev MonomialPhaseOperator (σ : Type) (d : ℕ) := σ → Fin (d + 1)
def local_congruence_of_intertwining (m : MonomialPhaseOperator σ d) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m i
theorem monomial_phase_operator_injective : Function.Injective (local_congruence_of_intertwining : MonomialPhaseOperator σ d → _) := fun _ _ h => funext fun i => Fin.ext (DFunLike.congr_fun h i)
def valuation_bound_polynomial_eval (c : MonomialPhaseOperator σ d → K) : MvPolynomial σ K := ∑ m, monomial (local_congruence_of_intertwining m) (c m)
theorem eval_bounded_polynomial_1 (x : σ → K) (c : MonomialPhaseOperator σ d → K) : eval x (valuation_bound_polynomial_eval c) = ∑ m, c m * ∏ i, x i ^ (m i).1 := by
  simp [valuation_bound_polynomial_eval, local_congruence_of_intertwining, eval_monomial, Finsupp.prod_fintype]
theorem coeff_bounded_polynomial_eval (c : MonomialPhaseOperator σ d → K) (m) : (valuation_bound_polynomial_eval c).coeff (local_congruence_of_intertwining m) = c m := by simp [valuation_bound_polynomial_eval, coeff_sum, coeff_monomial, monomial_phase_operator_injective.eq_iff]
theorem coeff_zero_of_not_mem_range (c : MonomialPhaseOperator σ d → K) {μ} (h : μ ∉ Set.range (local_congruence_of_intertwining : MonomialPhaseOperator σ d → _)) : (valuation_bound_polynomial_eval c).coeff μ = 0 :=
  (coeff_sum _ _ _).trans (Finset.sum_eq_zero fun m _ => (coeff_monomial _ _ _).trans (if_neg fun e => h ⟨m, e⟩))
theorem reconstruct_from_coefficients {P : MvPolynomial σ K} (h : P.totalDegree ≤ d) : valuation_bound_polynomial_eval (fun m : MonomialPhaseOperator σ d => P.coeff (local_congruence_of_intertwining m)) = P := MvPolynomial.ext _ _ fun μ => by
  by_cases q : μ ∈ Set.range (local_congruence_of_intertwining : MonomialPhaseOperator σ d → _)
  · obtain ⟨m, rfl⟩ := q; exact coeff_bounded_polynomial_eval _ m
  · exact (coeff_zero_of_not_mem_range _ q).trans (by_contra fun n => q ⟨fun i => ⟨μ i, Nat.lt_succ_of_le ((monomial_le_degreeOf i (mem_support_iff.2
      (Ne.symm n))).trans ((degreeOf_le_totalDegree P i).trans h))⟩, Finsupp.ext fun _ => rfl⟩)
theorem total_degree_bounded_eval_le (c : MonomialPhaseOperator σ d → K) : (valuation_bound_polynomial_eval c).totalDegree ≤ Fintype.card σ * d := totalDegree_finsetSum_le fun m _ =>
  (totalDegree_monomial_le _ _).trans ((Finsupp.sum_fintype _ _ fun _ => rfl).trans_le
    (Finset.sum_le_card_nsmul _ _ d fun i _ => Nat.le_of_lt_succ (m i).2))
theorem zero_free_polydisc_of_coeff_bounds {c : MonomialPhaseOperator σ d → K} (h : ∀ m, is_dependent_over_set R (c m)) (l : Fintype.card σ * d ≤ R) : ZeroFreePolydisc R (valuation_bound_polynomial_eval c) := ⟨(total_degree_bounded_eval_le c).trans l, fun μ => by
  by_cases q : μ ∈ Set.range (local_congruence_of_intertwining : MonomialPhaseOperator σ d → _)
  · obtain ⟨m, rfl⟩ := q; exact (coeff_bounded_polynomial_eval c m).symm ▸ h m
  · exact (coeff_zero_of_not_mem_range c q).symm ▸ zero_is_dependent (projective_scaling_pos (h 0))⟩
instance PadicComplexValuation.valuation_bound_polynomial_eval {f : α → σ → K} {g : α → MonomialPhaseOperator σ d → K} [h : MapComplexityBound K s f i] [h' : MapComplexityBound K s g j] [ScaleDominates s (Fintype.card σ) k] [ScaleDominates s d l] :
    PadicComplexValuation K s (fun a => eval (f a) (valuation_bound_polynomial_eval (g a))) (max (max i j) (max k l) + 9) := by
  have := h.p; have := h'.p
  have : ScaleDominates s (smooth_transition_chain_rule K α) i := ⟨h.p.c⟩
  exact PadicComplexValuation.symplectic_similitude_restriction ⟨o097893 s _ _, exi_101 s _⟩ fun a => eval_bounded_polynomial_1 _ _
theorem PadicComplexValuation.flat_step_of_bounded_projectors {P : MvPolynomial σ K} (p : ZeroFreePolydisc R P) [ScaleDominates s R j] [ScaleDominates s (Fintype.card σ) k] (α : Type) [WeightedAutomorphyFactor K α] (f : α → σ → K) (i : ℕ)
    [h : MapComplexityBound K s f i] : PadicComplexValuation K s (fun a => eval (f a) P) (max i (max j k) + 9) := by
  have : ScaleDominates s (smooth_transition_chain_rule K α) i := ⟨h.p.c⟩
  have : BoundedProjectionData K s (fun m : MonomialPhaseOperator σ R => P.coeff (local_congruence_of_intertwining m)) j := ⟨fun m => is_dependent_over_set_mono_1 (p.2 _) (o097893 s _ _)⟩
  have := PadicComplexValuation.valuation_bound_polynomial_eval (s := s) (f := f) (g := fun (_ : α) (m : MonomialPhaseOperator σ R) => P.coeff (local_congruence_of_intertwining m)) (j := max i j) (h' := ⟨PadicComplexValuation.const⟩)
  exact this.up.symplectic_similitude_restriction fun a => by rw [reconstruct_from_coefficients p.1]
theorem projector_data_of_eval_ratio (b : ContainsSpecialLinear_1 R) (n : Fintype.card σ ≤ R) {P Q : MvPolynomial σ K} (p : ZeroFreePolydisc R P) (q : ZeroFreePolydisc R Q) {x : σ → K} {z : K}
    (u : eval x Q ≠ 0) (e : z * eval x Q = eval x P) : ArithmeticProjectorData K (A 1 R) x z := by
  have : ScaleDominates (det_102 b) (Fintype.card σ) 0 := ⟨n⟩
  have := PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 b) p
  have := PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 b) q
  exact projector_data_of_specialized_root (φ := fun a : (σ → K) × K => a.2 * eval a.1 Q - eval a.1 P) (mono (exi_101 (det_102 b) 30) (special_linear_bound_aux b 30)) (sub_eq_zero.2 e)
    ⟨z + 1, by rwa [← e, add_mul, one_mul, add_sub_cancel_left]⟩
theorem zero_locus_bound (b : ContainsSpecialLinear_1 R) (n : Fintype.card σ ≤ R) {q : Ideal (MvPolynomial σ ℂ)} (h : q = Ideal.span {f ∈ q | ZeroFreePolydisc R f}) :
    bounded_automorphy_condition (A 1 R) fun x : σ → ℂ => x ∈ zeroLocus ℂ q := by
  have : ScaleDominates (det_102 b) (Fintype.card σ) 0 := ⟨n⟩
  intro _ x _ y e m
  rw [h, zeroLocus_span]
  intro f t
  obtain ⟨P, p, u⟩ := mono (PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 b) t.2 _ id _).h (special_linear_bound_aux b _ (by decide)) ()
  have := (e P 0 p (C_0 (σ := σ × Unit) (R := ℂ) ▸ zero_free_polydisc_const (zero_is_dependent (projective_scaling_pos (p.2 0))))).1 (((u x).symm.trans (m f t.1)).trans (map_zero _).symm)
  exact (u y).trans (this.trans (map_zero _))
end PolynomialMethods.K
