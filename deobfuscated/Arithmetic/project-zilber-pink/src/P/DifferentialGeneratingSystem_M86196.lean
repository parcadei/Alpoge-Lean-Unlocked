import P.ExistsUniformValuationBoundOfIsAlgebra_M73138
import P.TransferInvariantValuationPredicate_M21248
import P.IsIntegralOfPrimeLocalTests_M50720
import P.AlgebraicRelationOfCofiniteSpecializat_M87200
import P.ExistsUniversalSupportPolynomial_M39543

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.Z.PolynomialIndependence_4
open MvPolynomial finite_scale_index.Z PolynomialMethods.analytic_descent_1 SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1
open PolynomialMatrix_4 (E le_expansion exp_iterate_add)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding eval_int_mv_polynomial scaled_corrections_mem_valuation_subring BinaryPolynomial_1 finite_place_chordal_distance_properties Indep)
open SiegelGeometry.F (Alg_100)
variable {σ ι τ : Type} {T : σ → ℂ} {a z : ℂ} {R Y : ℕ}

def DifferentialGeneratingSystem (T : σ → ℂ) (a : ℂ) (Y : ℕ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ WeightedIrreducibilityBounds T c Y ∧ WeightedIrreducibilityBounds T (c * a) Y
theorem exists_fraction_of_adjoin_eq (hY : PolynomialMatrix_4.ContainsSpecialLinear_1 Y) {q : Polynomial (MvPolynomial σ ℤ)} (d : q.natDegree ≤ Y) (h : ∀ k, ClosedProjectiveEmbedding (q.coeff k) Y (2 ^ Y))
    (e : q.eval₂ (eval_int_mv_polynomial T) a = 0) (n : q.map (eval_int_mv_polynomial T) ≠ 0) : DifferentialGeneratingSystem T a (E 1 Y) := by
  induction c : q.support.card using Nat.strong_induction_on generalizing q with | _ m ih =>
  by_cases l : eval_int_mv_polynomial T q.leadingCoeff = 0
  · have u : q.eraseLead.map (eval_int_mv_polynomial T) = q.map (eval_int_mv_polynomial T) := Polynomial.ext fun k => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.eraseLead_coeff]
      split_ifs with o
      exacts [(map_zero _).trans (o ▸ l.symm), rfl]
    refine ih _ (c ▸ Polynomial.eraseLead_support_card_lt fun o => n (by simp [o]))
      (Polynomial.eraseLead_natDegree_le_aux.trans d) (fun k => ?_) (by rw [← Polynomial.eval_map, u, Polynomial.eval_map, e]) (u ▸ n) rfl
    rw [Polynomial.eraseLead_coeff]
    split_ifs
    exacts [zero_free_polydisc_zero, h k]
  · exact ⟨_, l, (mem_ideal_span_iff_polynomial_lift hY (h _)).up 1, lead hY d h e⟩
theorem DifferentialGeneratingSystem.mono {Y' : ℕ} (h : DifferentialGeneratingSystem T a Y) (l : Y ≤ Y') : DifferentialGeneratingSystem T a Y' := h.imp fun _ h => ⟨h.1, h.2.1.mono l, h.2.2.mono l⟩
theorem differential_generators_of_dependence (hY : PolynomialMatrix_4.ContainsSpecialLinear_1 Y) (h : is_dependent_over_set Y a) : DifferentialGeneratingSystem T a (E 1 Y) := by
  obtain ⟨P, P0, d, h, e⟩ := h
  have u : (eval_int_mv_polynomial T).comp C = algebraMap ℤ ℂ := RingHom.ext_int _ _
  refine exists_fraction_of_adjoin_eq hY (q := P.map C) (Polynomial.natDegree_map_le.trans d) (fun k => ?_) (by rw [Polynomial.eval₂_map, u]; exact e) ?_
  · rw [Polynomial.coeff_map]
    exact zero_free_of_affine_coefficients (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h k)))
  · rwa [Polynomial.map_map, u, Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int]
theorem frobenius_descent_of_stable (t : ℂ) (Q : MvPolynomial (Option σ) ℤ) :
    ((optionEquivLeft ℤ σ Q).map (eval_int_mv_polynomial T)).eval t = aeval (fun o : Option σ => o.elim t T) Q := by
  rw [Polynomial.eval_map, (ValuedSubfields_1.opt _ _ Q).1]
  simp [eval_int_mv_polynomial]
theorem exists_integral_polynomial_simple_root (projection_eq_of_bracket_eq_zero : finite_place_chordal_distance_properties) (n : ℕ) {Q : MvPolynomial (Option σ) ℤ} {B : ℝ} (h : ClosedProjectiveEmbedding Q Y B) (b : 0 ≤ B)
    (d : ((optionEquivLeft ℤ σ Q).map (eval_int_mv_polynomial T)).natDegree ≤ n) (u : (optionEquivLeft ℤ σ Q).map (eval_int_mv_polynomial T) ≠ 0)
    (e : aeval (fun o : Option σ => o.elim z T) Q = 0) : ∃ Q : MvPolynomial (Option σ) ℤ, ClosedProjectiveEmbedding Q Y (2 ^ (n * Y) * B) ∧
      aeval (fun o : Option σ => o.elim z T) Q = 0 ∧ aeval (fun o : Option σ => o.elim z T) (pderiv none Q) ≠ 0 := by
  induction n generalizing Q B with
  | zero => exact absurd d (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root u ((frobenius_descent_of_stable z Q).trans e))).not_ge
  | succ n ih =>
    have l := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root u ((frobenius_descent_of_stable z Q).trans e))
    by_cases o : aeval (fun o : Option σ => o.elim z T) (pderiv none Q) = 0
    · have v : (optionEquivLeft ℤ σ (pderiv none Q)).map (eval_int_mv_polynomial T) = ((optionEquivLeft ℤ σ Q).map (eval_int_mv_polynomial T)).derivative := by
        rw [Polynomial.derivative_map, (ValuedSubfields_1.opt (eval_int_mv_polynomial T) z Q).2]
      rw [add_one_mul, pow_add, mul_assoc]
      exact ih ((projection_eq_of_bracket_eq_zero _ Q Y B none).1 h) (by positivity) (v ▸ Nat.le_of_lt_succ ((Polynomial.natDegree_derivative_lt l.ne').trans_le d))
        (v ▸ mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero l.ne') o
    · exact ⟨Q, h.mono le_rfl (le_mul_of_one_le_left b (one_le_two_pow_1 _)), e, o⟩
variable [Fintype σ] [Fintype ι] [Fintype τ]
theorem den (hY : PolynomialMatrix_4.ContainsSpecialLinear_1 Y) (c : Fintype.card τ ≤ Y) {u : τ → ℂ} (h : ∀ i, DifferentialGeneratingSystem T (u i) Y) :
    ∃ Δ : ℂ, Δ ≠ 0 ∧ ∀ o : Option τ, WeightedIrreducibilityBounds T (o.elim Δ fun i => Δ * u i) (E 2 Y) := by
  classical
  choose f pair_eq_code_of_equality f1 f2 using h
  have p (s : Finset τ) : WeightedIrreducibilityBounds T (∏ i ∈ s, f i) (E 1 Y) := by
    simpa using (mem_ideal_span_iff_polynomial_lift (T := f) hY (closed_projective_embedding_mono (polynomial_bounds_prod s fun i _ => zero_free_polydisc_variable i) ((mul_one _).trans_le (s.card_le_univ.trans c)))).trdeg_of_independent_coordinate_polynomials hY c f1
  refine ⟨∏ i, f i, Finset.prod_ne_zero_iff.2 fun i _ => pair_eq_code_of_equality i, fun o => ?_⟩
  rcases o with _ | i
  · exact (p _).up 1
  · rw [Option.elim_some, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact (p _).mul (hY.E 1) ((f2 i).up 1)
theorem coordinate_derivative_of_simple_root (g : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (c : Fintype.card ι ≤ R) {x : ι → ℂ} (hx : ∀ i, DifferentialGeneratingSystem T (x i) (E 2 R)) {P : MvPolynomial (ι ⊕ Unit) ℂ}
    (p : PolynomialMethods.ZeroFreePolydisc R P) (e : eval (Sum.elim x fun _ => z) P = 0) {t : ℂ} (n : eval (Sum.elim x fun _ => t) P ≠ 0) : DifferentialGeneratingSystem T z (E 5 R) := by
  classical
  have s : P.support.card ≤ (R + 1) ^ (R + 1) := (K.IntermediateFieldArithmetic_1.ultrametric_theta_torsion_criterion p.1).trans (Nat.pow_le_pow_right (by omega) (by simpa))
  have c' : Fintype.card (Option (ι ⊕ P.support)) ≤ E 1 R :=
    le_trans (b := R + (R + 1) ^ (R + 1) + 1) (by simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]; omega) (map_bilinear_expression g)
  obtain ⟨Δ, h_ne_zero_33, h⟩ := den (T := T) (g.E 2) (((Fintype.card_option.ge.trans' (Nat.le_succ _)).trans c').trans (le_expansion 1 _))
    (u := Sum.elim x fun m : P.support => P.coeff m) (Sum.forall.2 ⟨hx, fun m => (differential_generators_of_dependence g (p.2 m)).mono (le_expansion 1 _)⟩)
  have d (m : P.support) : ∑ j, m.1 (.inl j) + m.1 (.inr ()) ≤ R := by
    have := (le_totalDegree m.2).trans p.1
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at this
  let q : Polynomial (MvPolynomial (Option (ι ⊕ P.support)) ℤ) := ∑ m : P.support, Polynomial.monomial (m.1 (.inr ()))
    (X (some (.inr m)) * X none ^ (R - ∑ j, m.1 (.inl j)) * ∏ j, X (some (.inl j)) ^ m.1 (.inl j))
  have v (t : ℂ) : q.eval₂ (eval_int_mv_polynomial fun o => o.elim Δ fun i => Δ * Sum.elim x (fun m : P.support => P.coeff m) i) t =
      Δ ^ (R + 1) * eval (Sum.elim x fun _ => t) P := by
    rw [Polynomial.eval₂_finsetSum, eval_eq', ← Finset.sum_coe_sort P.support, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans (d m))
    rw [Polynomial.eval₂_monomial, Nat.sub_eq_of_eq_add' hr, show Δ ^ (R + 1) = _ from congrArg (fun n => Δ ^ (n + 1)) hr]
    simp only [eval_int_mv_polynomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_prod, aeval_X, Option.elim_some, Option.elim_none,
      Sum.elim_inl, Sum.elim_inr, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Fintype.prod_sum_type,
      Fintype.sum_unique]
    ring
  obtain ⟨b, exi_122, evr_100, blm_100⟩ := exists_fraction_of_adjoin_eq (g.E 1) (q := q) (Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
    (Polynomial.natDegree_monomial_le _).trans (((Nat.le_add_left _ _).trans (d m)).trans (le_expansion 1 R))) (fun k => by
      rw [Polynomial.finsetSum_coeff]
      refine closed_projective_embedding_mono (monomial_sum_bound (X := (R + 1) ^ (R + 1)) (Y := 1 + R + R * R) (fun m _ => ?_)
        ((Fintype.card_coe _).trans_le (s.trans Nat.lt_two_pow_self.le))) (map_bilinear_expression g)
      rw [Polynomial.coeff_monomial]
      split_ifs
      · exact zero_free_polydisc_mul_1 (zero_free_polydisc_mul_1 (zero_free_polydisc_variable _) (closed_projective_embedding_mono (zero_free_polydisc_pow (zero_free_polydisc_variable _) _) (by omega))) (closed_projective_embedding_mono (polynomial_bounds_prod (Y := R) _ fun j _ =>
          closed_projective_embedding_mono (zero_free_polydisc_pow (zero_free_polydisc_variable _) _) ((mul_one _).trans_le ((Finset.single_le_sum (f := fun j => m.1 (.inl j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ((Nat.le_add_right _ _).trans (d m))))) (Nat.mul_le_mul_right _ c))
      · exact zero_free_polydisc_zero) ((v z).trans (by rw [e, mul_zero])) fun o => mul_ne_zero (pow_ne_zero _ h_ne_zero_33) n (by
        rw [← v, ← Polynomial.eval_map, o, Polynomial.eval_zero])
  exact ⟨b, exi_122, (evr_100.up 2).trdeg_of_independent_coordinate_polynomials (g.E 4) (c'.trans (le_expansion 3 _)) h, (blm_100.up 2).trdeg_of_independent_coordinate_polynomials (g.E 4) (c'.trans (le_expansion 3 _)) h⟩
theorem normalized_coordinates_mem_adjoin (p1 : scaled_corrections_mem_valuation_subring) (p2 : BinaryPolynomial_1) (g : PolynomialMatrix_4.ContainsSpecialLinear_1 R) {s : ℕ} (c : s ≤ R) {w : Fin s → ℂ} (h : MonicPlaneModel R w z) : DifferentialGeneratingSystem w z (E 2 R) := by
  obtain ⟨Q, a, b, d⟩ := h
  obtain ⟨a1, a2⟩ := p1 _ Q _ _ a
  refine exists_fraction_of_adjoin_eq (g.E 1) (q := optionEquivLeft ℤ _ Q) (((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree _ _)).trans
    (a1.trans (le_expansion 1 R))) (fun k => (p2 _ _ R (2 ^ R) ((totalDegree_coeff_optionEquivLeft_le _ _ Q _).trans a1) fun μ => by
      rw [optionEquivLeft_coeff_coeff]; exact a2 _).mono (le_expansion 1 R) ?_) (by rw [← Polynomial.eval_map, frobenius_descent_of_stable, b]) fun o => d ?_
  · rw [Fintype.card_fin]
    exact_mod_cast (map_bilinear_expression g (a := (R + 1) ^ s * 2 ^ R)).trans Nat.lt_two_pow_self.le
  · rw [← frobenius_descent_of_stable, ← (ValuedSubfields_1.opt (eval_int_mv_polynomial w) z Q).2, ← Polynomial.derivative_map, o, Polynomial.derivative_zero, Polynomial.eval_zero]
theorem monic_plane_model_of_generators (projection_eq_of_bracket_eq_zero : finite_place_chordal_distance_properties) (g : PolynomialMatrix_4.ContainsSpecialLinear_1 Y) {s : ℕ} {w : Fin s → ℂ} (i : AlgebraicIndependent ℚ w) (h : DifferentialGeneratingSystem w z Y) : MonicPlaneModel (E 4 Y) w z := by
  obtain ⟨b, exi_122, evr_100, blm_100⟩ := h
  obtain ⟨F, fixed_subfield, constraint_indicator_product, joint_observable_filtration⟩ := galois_prime_set_estimate g {b} (by have := assemble_block_matrix g; simp only [Finset.card_singleton]; omega) (by simpa)
  obtain ⟨p, ⟨m, d, k⟩, e⟩ : WeightedIrreducibilityBounds w _ (E 3 Y) := (joint_observable_filtration b (Finset.mem_singleton_self b)).mul (g.E 2) (blm_100.up 2)
  rw [← mul_assoc, div_mul_cancel₀ _ exi_122] at e
  replace constraint_indicator_product : ClosedProjectiveEmbedding F (E 3 Y) (2 ^ E 3 Y) := closed_projective_embedding_mono constraint_indicator_product (le_expansion 2 _)
  have g' := g.E 3
  change MonicPlaneModel (E 1 (E 3 Y)) w z
  generalize E 3 Y = Z at d k constraint_indicator_product g' ⊢
  have pair_eq_code_of_equality : eval_int_mv_polynomial w F ≠ 0 := fun o => fixed_subfield (algebraicIndependent_iff.1 (i.restrictScalars (algebraMap ℤ ℚ).injective_int) F o)
  let Q : MvPolynomial (Option (Fin s)) ℤ := ∑ j ∈ Finset.range (p.natDegree + 1), rename some (p.coeff j) * (rename some F * X none) ^ j
  have v : (optionEquivLeft ℤ _ Q).map (eval_int_mv_polynomial w) = (p.map (eval_int_mv_polynomial w)).comp (Polynomial.C (eval_int_mv_polynomial w F) * Polynomial.X) := Polynomial.funext fun t => by
    rw [frobenius_descent_of_stable, Polynomial.eval_comp, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    simp [Q, eval_int_mv_polynomial, aeval_rename, Function.comp_def]
  obtain ⟨Q', h⟩ := exists_integral_polynomial_simple_root (T := w) (z := z) projection_eq_of_bracket_eq_zero Z (Q := Q) (monomial_sum_bound (X := Z) (Y := Z + Z * (Z + 1)) (fun j hj => zero_free_polydisc_mul_1 (zero_free_polydisc_rename_2 _ (k j))
    (closed_projective_embedding_mono (zero_free_polydisc_pow (zero_free_polydisc_mul_1 (zero_free_polydisc_rename_2 _ constraint_indicator_product) (zero_free_polydisc_variable _)) j) (Nat.mul_le_mul_right _ ((Finset.mem_range_succ_iff.1 hj).trans d))))
    ((Finset.card_range _).trans_le (d.trans_lt Nat.lt_two_pow_self))) (by positivity)
    (by rw [v, Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ pair_eq_code_of_equality, mul_one]; exact Polynomial.natDegree_map_le.trans d)
    (by rw [v, Ne, Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero pair_eq_code_of_equality)]; exact (m.map _).ne_zero)
    (by rw [← frobenius_descent_of_stable, v, Polynomial.eval_comp, Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, e])
  exact ⟨Q', h.1.mono (map_bilinear_expression g') ((pow_add _ _ _).ge.trans (effective_bound_of_prime_power_window (map_bilinear_expression g'))), h.2⟩
theorem exists_monic_plane_model (p1 : scaled_corrections_mem_valuation_subring) (p2 : BinaryPolynomial_1) (projection_eq_of_bracket_eq_zero : finite_place_chordal_distance_properties) : derivation_bound_principle fun η I R => ∀ z : ℂ, ArithmeticProjectorData ℂ R η z → MonicPlaneModel (A 3 R) (η ∘ I) z := fun s κ _ η I R g n h z r => by
  obtain ⟨P, p, e, t, u⟩ := r ()
  have v (t : ℂ) : eval (Sum.elim (fun i : κ × Unit => η i.1) fun _ : Unit => t) P = ev (η, t) P :=
    congrArg (eval · P) (funext fun i => by cases i <;> rfl)
  have c : s ≤ R := (Fintype.card_fin s).ge.trans ((Fintype.card_le_of_injective _ h.1.injective.of_comp).trans n)
  exact (monic_plane_model_of_generators projection_eq_of_bracket_eq_zero (PolynomialMatrix_4.ContainsSpecialLinear_1.E g 5) h.1 (coordinate_derivative_of_simple_root g (by simpa) (fun i : κ × Unit => normalized_coordinates_mem_adjoin p1 p2 g c (h.2 i.1)) p ((v z).trans e)
    ((v t).trans_ne u))).mono ((exp_iterate_add 4 5 R).trans_le (complex_linear_part_basis 9 R g (map_bilinear_expression g)))
theorem absolute_value_condition_of_chordal (p1 : scaled_corrections_mem_valuation_subring) (p2 : BinaryPolynomial_1) (projection_eq_of_bracket_eq_zero : finite_place_chordal_distance_properties) : absolute_value_condition_2 := fun s κ _ η I R g n h z r =>
  (exists_monic_plane_model p1 p2 projection_eq_of_bracket_eq_zero s κ η I R g n h z r).mono (stage_bound_mono_1 (by omega) R)

omit [Fintype ι] in
theorem lift {P : MvPolynomial ι ℂ} (h : PolynomialMethods.ZeroFreePolydisc R P) : ∃ P' : MvPolynomial ι Alg_100, ∀ x, aeval x P' = eval x P := by
  obtain ⟨P, rfl⟩ : P ∈ (MvPolynomial.map (algebraMap Alg_100 ℂ)).range := mem_range_map_iff_coeffs_subset.2 fun c hc => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    obtain ⟨p, p0, -, -, e⟩ := h.2 m
    exact ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨p, p0, e⟩)⟩, rfl⟩
  exact ⟨P, fun x => (aeval_map_algebraMap ℂ x P).symm⟩
theorem generated_degree_bounds_succ {α : Type} [WeightedAutomorphyFactor ℂ α] (g : ContainsSpecialLinear_1 R) (n : smooth_transition_chain_rule ℂ α ≤ R) (k : ℕ) {f f' : α → ℂ} (h : GeneratedDegreeBound ℂ (A k R) f) (h' : GeneratedDegreeBound ℂ (A k R) f') :
    (GeneratedDegreeBound ℂ (A (k + 1) R) fun a => f a + f' a) ∧ GeneratedDegreeBound ℂ (A (k + 1) R) fun a => f a * f' a := by
  have l := Z.le_expanded_bound_of_level_le k R
  rw [iterate_bound_succ]
  simpa using (K.P.cont_diff_and_polynomial_of_linear_generators ℂ α α _ (scale_estimate_of_bounds g l) (n.trans l) (n.trans l)).2.2.2.2.2.1 Bool Finset.univ (cond · f f')
    (K.P.exists_rescaled_parameter_bounds (scale_estimate_of_bounds g l) (k := 2)) fun i _ => by cases i; exacts [h', h]
theorem prime_power_move_estimate (p1 : scaled_corrections_mem_valuation_subring) (p2 : BinaryPolynomial_1) (projection_eq_of_bracket_eq_zero : finite_place_chordal_distance_properties) (sp : boolean_condition) : polynomial_support_condition_2 := fun s κ _ η I R g n h x hx ind P Q p q => by
  obtain ⟨P', e⟩ := lift p
  obtain ⟨Q', e'⟩ := lift q
  have v (y : κ → ℂ) : aeval y (rename Prod.fst (P' - Q')) = ev y P - ev y Q := by rw [aeval_rename, map_sub, e, e']; rfl
  refine ⟨fun a => by_contra fun b => ?_, fun a => sub_eq_zero.1 ((v x).symm.trans (mem_algebraic_locus_iff_1.1 hx _ ((v η).trans (sub_eq_zero.2 a))))⟩
  have l : R < A 1 R := lt_ack_right 6 R
  have g' := scale_estimate_of_bounds g l.le
  have n0 : smooth_transition_chain_rule ℂ (κ → ℂ) ≤ R := (show Fintype.card (κ × Unit) = _ by simp).trans_le n
  have n1 : smooth_transition_chain_rule ℂ ((κ → ℂ) × ℂ) ≤ A 1 R := (Fintype.card_sum (α := κ × Unit) (β := Unit)).trans_le (n0.trans_lt l)
  obtain ⟨-, f1, f2, -⟩ := K.P.cont_diff_and_polynomial_of_linear_generators ℂ (κ → ℂ) ℂ _ g' (n0.trans l.le) (K.P.exists_rescaled_parameter_bounds g' (k := 1))
  have map_ring_bifiltration_exp_mul_exp (P) (p : PolynomialMethods.ZeroFreePolydisc R P) : GeneratedDegreeBound ℂ (A 1 (A 1 R)) fun a : (κ → ℂ) × ℂ => ev a.1 P :=
    (K.P.cont_diff_and_polynomial_of_linear_generators ℂ _ _ _ g' n1 (n0.trans l.le)).2.2.2.2.1 ℂ _ (ev · P) f1 fun _ => ⟨P, zero_free_polydisc_mono p l.le, fun _ => rfl⟩
  have lie_bracket_matrix_intertwine : GeneratedDegreeBound ℂ (A 1 R) fun _ : (κ → ℂ) × ℂ => (-1 : ℂ) := K.P.algebraic_relation_of_cofinite_specializations fun _ => K.P.dependent_of_quartic_eq_one (z := (-1 : ℂ)) g' 1 (by omega) (by norm_num)
  obtain ⟨G, extend_with_witnesses, G2⟩ := (generated_degree_bounds_succ g' n1 3 (generated_degree_bounds_succ g' n1 2 (generated_degree_bounds_succ g' n1 1 (K.P.mono f2 (Z.le_expanded_bound_of_level_le 1 _)) (map_ring_bifiltration_exp_mul_exp P p)).2 (K.P.mono lie_bracket_matrix_intertwine (Z.le_expanded_bound_of_level_le 2 _))).1
    (K.P.mono (generated_degree_bounds_succ g' n1 1 (generated_degree_bounds_succ g' n1 0 lie_bracket_matrix_intertwine f2).2 (map_ring_bifiltration_exp_mul_exp Q q)).2 (stage_bound_mono_1 (by omega) _))).1 ()
  have assemble_complex_blocks (t : ℂ) : ev (η, t) G = t * (ev η P - ev η Q) - 1 := (G2 _).symm.trans (by
    change t * ev η P + -1 + -1 * t * ev η Q = _
    ring)
  have i := inv_mul_cancel₀ (sub_ne_zero.2 b : ev η P - ev η Q ≠ 0)
  have count_le_succ_height_mul_pi := Z.le_expanded_bound_of_level_le 5 R
  have h_loc_10482 := l.trans_le (stage_bound_mono_1 (show 1 ≤ 8 by omega) R)
  obtain ⟨y, hy, rfl⟩ := sp s (Option κ) (·.elim (ev η P - ev η Q)⁻¹ η) (some ∘ I) (A 8 R) (scale_estimate_of_bounds g h_loc_10482.le)
    (Fintype.card_option.trans_le (n.trans_lt h_loc_10482)) ⟨h.1, Option.forall.2 ⟨scale_add 3 5 R ▸ exists_monic_plane_model p1 p2 projection_eq_of_bracket_eq_zero s κ η I _ (scale_estimate_of_bounds g count_le_succ_height_mul_pi) (n.trans count_le_succ_height_mul_pi)
      (h.mono count_le_succ_height_mul_pi) _ fun _ => ⟨G, scale_add 4 1 R ▸ extend_with_witnesses, (assemble_complex_blocks _).trans (sub_eq_zero.2 i), 0, (assemble_complex_blocks 0).trans_ne (by simp)⟩,
      fun j => (h.2 j).mono h_loc_10482.le⟩⟩ κ some I rfl x hx (iterate_bound_succ 8 R ▸ ind)
  have := mem_algebraic_locus_iff_1.1 hy (X none * rename some (rename Prod.fst (P' - Q')) - 1) (by
    rw [map_sub, map_mul, aeval_X, aeval_rename, v, map_one]; exact sub_eq_zero.2 i)
  rw [map_sub, map_mul, aeval_rename, v, sub_eq_zero.2 (show ev (y ∘ some) P = ev (y ∘ some) Q from a)] at this
  simp at this

end PolynomialMethods.Z.PolynomialIndependence_4
