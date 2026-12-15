import P.DistLeOfRareResidueError_M58883
import P.AevalPderivPolynomialAeval_M19077
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.PadicComplexValuation_M14512

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.PolynomialIndependence_2
open MvPolynomial Finset Filter Topology
variable {s a a' m r n d R : ℕ} {ζ : V s} {ρ : ℝ} {κ κ' : Type} {F : ℕ → ℕ} {S : Set (V a)}

def sup_minor_span_le (ζ : V s) (κ : Type) : Set (MvPolynomial κ ℂ) := Set.range (Sum.elim (fun i => C (ζ i)) X)
section
variable {Q : MvPolynomial κ ℂ}
theorem Gen_100.X (i : κ) : Gen_100 (sup_minor_span_le ζ κ) n (X i) := .gen ⟨.inr i, rfl⟩
theorem Gen_100.finrank_adjoin_le_card_of_galois_labels (h : Gen_100 (sup_minor_span_le ζ κ) n Q) : Q.totalDegree ≤ 2 ^ n := by
  induction h with
  | gen h => obtain ⟨i | i, rfl⟩ := h <;> simp [Nat.one_le_two_pow]
  | one => simp
  | zero => simp
  | neg _ h => simpa using h
  | add _ _ h k => exact (totalDegree_add _ _).trans (max_le (by omega) (by omega))
  | mul _ _ h k => exact (totalDegree_mul _ _).trans (by omega)
theorem Gen_100.bounded_of_pderiv_relations (h : Gen_100 (sup_minor_span_le ζ κ) n Q) (o : κ) : Gen_100 (sup_minor_span_le ζ κ) (2 * n) (pderiv o Q) := by
  classical
  induction h with
  | gen h =>
    obtain ⟨i | i, rfl⟩ := h
    · rw [Sum.elim_inl, pderiv_C]; exact .zero
    · rw [Sum.elim_inr, pderiv_X, Pi.single_apply]; split_ifs; exacts [.one, .zero]
  | one => rw [pderiv_one]; exact .zero
  | zero => rw [map_zero]; exact .zero
  | neg _ h => rw [map_neg]; exact h.neg
  | add _ _ h k => rw [map_add]; exact (h.add k).mono
  | mul p q h k => rw [pderiv_mul]; exact (h.mul q.mono).add (.mul p.mono k)
theorem hom_200 {j : ℕ} (h : n ≤ A j R) : 2 ^ 2 ^ (n + 5) ≤ A (j + 1) R := (N.exi_138 n).trans (NumberFieldPolynomials_5.iterate_bound_succ ▸ ack_mono_right 6 h)
theorem affine_height_le_of_pullback_vanishes {j k : ℕ} (h : n ≤ A j R) (l : k ≤ 32 * 2 ^ n) : k ≤ A (j + 1) R ∧ 2 ^ k ≤ A (j + 1) R :=
  have := (Nat.pow_le_pow_right two_pos (show k ≤ 2 ^ (n + 5) by rw [pow_add]; omega)).trans (hom_200 h)
  ⟨k.lt_two_pow_self.le.trans this, this⟩
variable (L : GradedGeneratorBounds ζ F)
include L
theorem le_growth_function (R : ℕ) : R ≤ F R := (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl).trans (L.transfer_invariant_valuation_predicate.le R)
theorem complex_polynomial_of_degree_bound (h : Gen_100 (sup_minor_span_le ζ κ) n Q) (l : n ≤ A 8 R) : complex_polynomial_condition_2 ζ (F R) Q := by
  obtain ⟨P, p, e⟩ := h.lift (U := Set.range X)
    (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ).toRingHom
    (by rintro _ ⟨i, rfl⟩; exact ⟨X i, ⟨i, rfl⟩, aeval_X _ i⟩)
  have := affine_height_le_of_pullback_vanishes l (k := 2 ^ n) (by omega)
  exact ⟨P, ⟨p.hom_100.1.trans (this.1.trans (L.transfer_invariant_valuation_predicate.le R)), fun m => (p.hom_100.2 m).trans (Nat.cast_le.2 (this.2.trans (L.transfer_invariant_valuation_predicate.le R)))⟩, e.symm⟩
theorem generated_in_degree_of_complex_polynomial (B : ContainsSpecialLinear_1 R) {Q : MvPolynomial (Option (Fin r)) ℂ} (h : complex_polynomial_condition_2 ζ R Q) (l : r ≤ R) : Gen_100 (sup_minor_span_le ζ _) (A 3 (F R)) Q := by
  obtain ⟨P, p, rfl⟩ := h
  have h0 := le_growth_function L R
  have h1 := L.up.1.trans (L.transfer_invariant_valuation_predicate.mono R.zero_le)
  have h2 : s + (R + 1) ≤ A 1 (F R) := (affine_height_le_of_pullback_vanishes (j := 0) le_rfl (by have := (F R).lt_two_pow_self; change _ ≤ 32 * 2 ^ F R; omega)).1
  have h3 := NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (B.trans h0) (le_add_self.trans h2) h2
  have h4 := NumberFieldPolynomials_5.up (k := 1 + 1) h2
  exact ((Gen_100.bounded_complexity_polynomial_locus p.1 p.2 (m := s + (R + 1)) (by simpa using l)).generated_in_degree_map
    (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ _) ℤ →ₐ[ℤ] MvPolynomial _ ℂ).toRingHom
    (by rintro _ ⟨i, rfl⟩; exact ⟨i, (aeval_X _ i).symm⟩)).mono
    (affine_height_le_of_pullback_vanishes (j := 1 + 1) le_rfl (by have := (A (1 + 1) (F R)).lt_two_pow_self; omega)).1
end

variable {Q : MvPolynomial (Option (Fin r)) ℂ}
theorem eval_option_specialization_2 (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) (y : ℂ) : (exi_113 Q p).eval y = eval (fun o => o.elim y p) Q := by
  unfold exi_113
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]
theorem derivative_specialization_eq_pderiv (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) : (exi_113 Q p).derivative = exi_113 (pderiv none Q) p := by
  unfold exi_113
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp] <;> ring
theorem exists_nonzero_bounded_evaluation (h : Q ≠ 0) {x : V r} (hx : x ∈ BoundedMatrixComparison ρ r) : ∃ x ∈ BoundedMatrixComparison ρ r, exi_113 Q x ≠ 0 := by_contra fun c => h (by
  refine eq_zero_of_inverse_eval (x := fun o => o.elim 0 x) ?_
  filter_upwards [(is_open_matrix_comparison.preimage (show Continuous fun (y : Option (Fin r) → ℂ) i => y (some i) by fun_prop)).mem_nhds hx] with y hy
  have := eval_option_specialization_2 Q (fun i => y (some i)) (y none)
  rw [show exi_113 Q (fun i => y (some i)) = 0 from by_contra fun e => c ⟨_, hy, e⟩, Polynomial.eval_zero] at this
  exact (congrArg (eval · Q) (funext fun o => by cases o <;> rfl)).trans this.symm)

def analytic_on_complex_ball (S : Set (V a)) : Subalgebra ℂ (S → ℂ) where
  carrier := {f | ∃ F, AnalyticOnNhd ℂ F S ∧ f = fun x => F x.1}
  mul_mem' := by rintro _ _ ⟨F, h, rfl⟩ ⟨G, k, rfl⟩; exact ⟨F * G, h.mul k, rfl⟩
  add_mem' := by rintro _ _ ⟨F, h, rfl⟩ ⟨G, k, rfl⟩; exact ⟨F + G, h.add k, rfl⟩
  algebraMap_mem' c := ⟨fun _ => c, analyticOnNhd_const, rfl⟩
theorem prime_quotient_substitution_relations {x : V a} (hx : x ∈ BoundedMatrixComparison ρ a) : IsDomain (analytic_on_complex_ball (BoundedMatrixComparison ρ a)) := by
  haveI : Nonempty (BoundedMatrixComparison ρ a) := ⟨⟨x, hx⟩⟩
  haveI : NoZeroDivisors (analytic_on_complex_ball (BoundedMatrixComparison ρ a)) := ⟨by
    rintro ⟨_, F, h, rfl⟩ ⟨_, G, k, rfl⟩ e
    refine or_iff_not_imp_left.2 fun c => Subtype.ext (funext fun y => ?_)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 fun e => c (Subtype.ext e)
    exact analytic_vanishing_of_mul_eq_zero is_open_matrix_comparison is_preconnected_matrix_comparison x.2 (h x x.2).continuousAt hx k (fun y hy => congrFun (congrArg Subtype.val e) ⟨y, hy⟩) y y.2⟩
  exact NoZeroDivisors.to_isDomain _
def ev (x : S) : analytic_on_complex_ball S →+* ℂ := (Pi.evalRingHom _ x).comp (analytic_on_complex_ball S).val.toRingHom
def projection_inverse_identities (γ : Fin r → analytic_on_complex_ball S) : MvPolynomial (Option (Fin r)) ℂ →ₐ[ℂ] Polynomial (analytic_on_complex_ball S) :=
  aeval fun o => o.elim Polynomial.X fun i => Polynomial.C (γ i)
theorem specialize_constant_2 (γ : Fin r → analytic_on_complex_ball S) (c : ℂ) : (projection_inverse_identities γ).toRingHom (C c) = .C (algebraMap ℂ _ c) := by simp [projection_inverse_identities, Polynomial.algebraMap_apply]
theorem specialize_none (γ : Fin r → analytic_on_complex_ball S) : (projection_inverse_identities γ).toRingHom (X none) = .X := by simp [projection_inverse_identities]
theorem specialize_some (γ : Fin r → analytic_on_complex_ball S) (i : Fin r) : (projection_inverse_identities γ).toRingHom (X (some i)) = .C (γ i) := by simp [projection_inverse_identities]
theorem map_eval_specialization (γ : Fin r → analytic_on_complex_ball S) (x : S) (Q : MvPolynomial (Option (Fin r)) ℂ) : (projection_inverse_identities γ Q).map (ev x) = exi_113 Q fun i => ev x (γ i) := by
  unfold exi_113 projection_inverse_identities
  induction Q using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, Polynomial.algebraMap_apply, Polynomial.map_C]; rfl
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]
theorem eval_specialize_2 (γ : Fin r → analytic_on_complex_ball S) (x : S) (b : analytic_on_complex_ball S) : ev x ((projection_inverse_identities γ Q).eval b) = (exi_113 Q fun i => ev x (γ i)).eval (ev x b) := by
  rw [← map_eval_specialization, Polynomial.eval_map, Polynomial.eval₂_at_apply]
theorem is_algebraic_of_mul_le_span_pow {γ : Fin r → analytic_on_complex_ball S} {b : analytic_on_complex_ball S} {U : Set (analytic_on_complex_ball S)} (h : Gen_100 (sup_minor_span_le ζ _) n Q) (u : ∀ i, algebraMap ℂ _ (ζ i) ∈ U) (v : ∀ i, γ i ∈ U)
    (z : ∀ x, (exi_113 Q fun i => ev x (γ i)).eval (ev x b) = 0) (x : S) (c : (exi_113 Q fun i => ev x (γ i)) ≠ 0) : NaturalScalarFamilyCondition U (8 * 2 ^ n) b := by
  have := (h.generated_in_degree_map (projection_inverse_identities γ).toRingHom (W := polynomials_over_set U) (by
    rintro _ ⟨i | _ | i, rfl⟩
    exacts [.inr ⟨_, u i, (specialize_constant_2 γ _).symm⟩, .inl (specialize_none γ), .inr ⟨_, v i, (specialize_some γ i).symm⟩])).eval_two_relation_of_algebraic_coefficients
  exact ⟨projection_inverse_identities γ Q, fun e => c (by rw [← map_eval_specialization, e, Polynomial.map_zero]), this.1.trans (by omega), this.2,
    Subtype.ext (funext fun x => (eval_specialize_2 γ x b).trans (z x))⟩

theorem scale_dominates_trace_sum_mul : complexity_derivative_condition := fun s ζ F R L B a m ρ g h Q la lm hg hh integral_projection_criterion pairing_condition_of_abs_det_le z ⟨x, hx, c⟩ => by
  classical
  haveI := prime_quotient_substitution_relations hx
  let ξ : Fin a → analytic_on_complex_ball (BoundedMatrixComparison ρ a) := fun i => ⟨_, (· i), analyticOnNhd_pi_iff.1 analyticOnNhd_id i, rfl⟩
  let γ : Fin m → analytic_on_complex_ball (BoundedMatrixComparison ρ a) := fun i => ⟨_, (g · i), analyticOnNhd_pi_iff.1 hg i, rfl⟩
  let U := Set.range (Sum.elim (fun i => algebraMap ℂ _ (ζ i)) ξ)
  obtain ⟨p, p0, p1, p2, projection_eq_of_bracket_eq_zero⟩ := NaturalScalarFamilyCondition.tower_1 (U := U) (c := ⟨_, h, hh, rfl⟩) (univ.image γ) _ (forall_mem_image.2 fun i _ => by
      obtain ⟨P, a1, a2, a3⟩ := integral_projection_criterion i
      obtain ⟨y, hy, c⟩ := exists_nonzero_bounded_evaluation a2 hx
      exact is_algebraic_of_mul_le_span_pow (γ := ξ) (generated_in_degree_of_complex_polynomial L B a1 la) (fun i => ⟨.inl i, rfl⟩) (fun i => ⟨.inr i, rfl⟩)
        (fun x => (eval_option_specialization_2 _ _ _).trans (a3 x x.2)) ⟨y, hy⟩ c)
    (is_algebraic_of_mul_le_span_pow (γ := γ) (generated_in_degree_of_complex_polynomial L B pairing_condition_of_abs_det_le lm) (fun i => .inl ⟨.inl i, rfl⟩) (fun i => .inr (mem_image_of_mem γ (mem_univ i)))
      (fun x => z x x.2) ⟨x, hx⟩ c)
  obtain ⟨P, a1, rfl⟩ := (Gen_100.trace_mul_nilpotent_eq_zero p1 p2).lift (U := sup_minor_span_le ζ _) (projection_inverse_identities ξ).toRingHom (by
    rintro _ (rfl | ⟨_, ⟨i | i, rfl⟩, rfl⟩)
    exacts [⟨_, ⟨.inr none, rfl⟩, specialize_none ξ⟩, ⟨_, ⟨.inl i, rfl⟩, specialize_constant_2 ξ _⟩, ⟨_, ⟨.inr (some i), rfl⟩, specialize_some ξ i⟩])
  have evr_100 : (univ.image γ).card ≤ A 3 (F R) := card_image_le.trans (NumberFieldPolynomials_5.polynomial_sum_range_bound (by simpa using lm.trans (le_growth_function L R)))
  have blm_100 := (iterate_le_succ_level _ _).trans ((ack_mono_right 6 (affine_height_le_of_pullback_vanishes (j := 3) (R := F R) le_rfl (k := 8 * 2 ^ A 3 (F R) + 2 * (univ.image γ).card)
    (by have := (A 3 (F R)).lt_two_pow_self; omega)).1).trans_eq NumberFieldPolynomials_5.iterate_bound_succ.symm)
  refine ⟨P, complex_polynomial_of_degree_bound (R := F R) L a1 (NumberFieldPolynomials_5.up (affine_height_le_of_pullback_vanishes blm_100 ?_).1), fun e => p0 (e ▸ map_zero _), fun x hx => ?_⟩
  · generalize (ack 5)^[_] _ = k
    have := k.lt_two_pow_self; omega
  · exact (eval_option_specialization_2 _ _ _).symm.trans ((eval_specialize_2 ξ ⟨x, hx⟩ ⟨_, h, hh, rfl⟩).symm.trans ((congrArg _ projection_eq_of_bracket_eq_zero).trans (map_zero _)))

theorem character_agreement_of_graded_generators (L : GradedGeneratorBounds ζ F) (B : ContainsSpecialLinear_1 R) {g : V a → V r} {h : V a → ℂ} (la : a ≤ R) (mul_mem_both : r ≤ R) (hg : AnalyticOnNhd ℂ g (BoundedMatrixComparison ρ a))
    (hh : AnalyticOnNhd ℂ h (BoundedMatrixComparison ρ a)) (integral_projection_criterion : ∀ i, characters_agree_on_domain ζ R (BoundedMatrixComparison ρ a) (g · i)) (z : (BoundedMatrixComparison ρ a).Nonempty → ∃ Q, complex_polynomial_condition_2 ζ R Q ∧
      (∀ x ∈ BoundedMatrixComparison ρ a, (exi_113 Q (g x)).eval (h x) = 0) ∧ ∃ x ∈ BoundedMatrixComparison ρ a, exi_113 Q (g x) ≠ 0) : characters_agree_on_domain ζ (F (F R)) (BoundedMatrixComparison ρ a) h := by
  rcases (BoundedMatrixComparison ρ a).eq_empty_or_nonempty with e | e
  · exact ⟨1, complex_polynomial_of_degree_bound L .one (Nat.zero_le _), one_ne_zero, by simp [e]⟩
  · obtain ⟨Q, a1, a2, a3⟩ := z e
    exact scale_dominates_trace_sum_mul s ζ F R L B a r ρ g h Q la mul_mem_both hg hh integral_projection_criterion a1 a2 a3

theorem shift {S Y : Set (V r)} (o : IsOpen S) (u : Y ⊆ S) (y : Y.Nonempty) {f : V r → ℂ} (hf : ∀ x ∈ S, ContinuousAt f x)
    (h : Gen_100 (sup_minor_span_le ζ _) n Q) (h0 : Q ≠ 0) (z : ∀ x ∈ S, eval (fun o => o.elim (f x) x) Q = 0) :
    ∃ P, Gen_100 (sup_minor_span_le ζ _) (8 * 2 ^ (2 ^ n + 3 + n)) P ∧ (∀ p ∈ Y, (exi_113 P p).eval (f p) = 0) ∧ ∃ p ∈ Y, exi_113 P p ≠ 0 := by
  classical
  obtain ⟨w, tez_100, twm_100⟩ : ∃ w : Option (Fin r) → ℕ, (∀ i, w i ≤ 2 ^ n) ∧ eval (fun i => (w i : ℂ)) Q ≠ 0 := by_contra fun c =>
    h0 (eq_zero_of_eval_zero_at_prod_finset Q (fun _ => (range (2 ^ n + 1)).image Nat.cast) (fun i => by
      rw [card_image_of_injective _ Nat.cast_injective, card_range]
      exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree Q i).trans h.finrank_adjoin_le_card_of_galois_labels)) fun v wed_100 => by
      choose w tez_100 twm_100 using fun i => mem_image.1 (wed_100 i)
      exact by_contra fun e => c ⟨w, fun i => Nat.lt_succ_iff.1 (mem_range.1 (tez_100 i)), by rwa [funext twm_100]⟩)
  let Φ : MvPolynomial (Option (Fin r)) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Option (Fin r)) ℂ) := aeval fun o =>
    o.elim (.C (X none)) fun i => .C (X (some i)) + .X * ((w (some i) : Polynomial _) - .C (X (some i)))
  have e : ∀ (y : ℂ) (p : V r) (t : ℂ) P, ((Φ P).map (eval fun o => o.elim y p)).eval t =
      eval (fun o => o.elim y fun i => p i + t * (w (some i) - p i)) P := fun y p t P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp [Φ, Polynomial.algebraMap_apply]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]; cases i <;> simp [Φ]
  have g : ∀ o, ∀ {k}, Gen_100 (polynomials_over_set (sup_minor_span_le ζ (Option (Fin r)))) k (.C (X o)) := fun o _ => .gen (.inr ⟨_, ⟨.inr o, rfl⟩, rfl⟩)
  have d := (h.map Φ.toRingHom (W := polynomials_over_set (sup_minor_span_le ζ _)) (m := 2 ^ n + 3) (by
    rintro _ ⟨i | _ | i, rfl⟩
    · exact .gen (.inr ⟨_, ⟨.inl i, rfl⟩, by simp [Φ, Polynomial.algebraMap_apply]⟩)
    · simpa [Φ] using g none
    · simpa [Φ] using (g (some i)).add (.mul (.gen (.inl rfl)) (((Gen_100.linear_differential_operator_identity _).mono (tez_100 (some i))).fg_adjoin_and_is_transcendence_basis (g (some i)))))).eval_two_relation_of_algebraic_coefficients
  have ex : ∃ k, ∃ p ∈ Y, exi_113 ((Φ Q).coeff k) p ≠ 0 := by_contra fun c => twm_100 (by
    obtain ⟨p, hp⟩ := y
    have := e (w none) p 1 Q
    rw [show (Φ Q).map _ = 0 from Polynomial.ext fun k => by
      rw [Polynomial.coeff_map, ← eval_option_specialization_2, show exi_113 _ p = 0 from by_contra fun e => c ⟨k, p, hp, e⟩]; simp, Polynomial.eval_zero] at this
    exact (congrArg (eval · Q) (funext fun o => by cases o <;> simp)).trans this.symm)
  refine ⟨_, d.2 _, fun p hp => ?_, Nat.find_spec ex⟩
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (Option (Fin r)) ℂ), ∀ j, W.coeff j = (Φ Q).coeff (j + Nat.find ex) := by
    induction Nat.find ex with
    | zero => exact ⟨_, fun _ => rfl⟩
    | succ k ih => exact ih.elim fun W h => ⟨W.divX, fun j => by rw [Polynomial.coeff_divX, h, add_right_comm, add_assoc]⟩
  let l : ℂ → V r := fun t i => p i + t * (w (some i) - p i)
  have analytic_at_of_local_condition : l 0 = p := funext fun i => by simp [l]
  have l1 : Continuous l := by fun_prop
  have c1 : ContinuousAt (fun t => (W.map (eval fun o => o.elim (f (l t)) p)).eval t) 0 := by
    simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, ← eval_option_specialization_2]
    exact tendsto_finset_sum _ fun j _ => ContinuousAt.mul
      ((Polynomial.continuous _).continuousAt.comp ((hf p (u hp)).comp_of_eq l1.continuousAt analytic_at_of_local_condition)) (by fun_prop)
  have c2 := tendsto_nhds_unique (c1.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) (tendsto_const_nhds (x := (0 : ℂ)).congr' (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((o.preimage l1).mem_nhds (show l 0 ∈ S from analytic_at_of_local_condition ▸ u hp))] with t t0 ht
    have := (e (f (l t)) p t Q).trans (z _ ht)
    rw [show (Φ Q).map _ = .X ^ Nat.find ex * W.map (eval fun o => o.elim (f (l t)) p) from Polynomial.ext fun k => by
      rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_map, Polynomial.coeff_map, hW]
      split_ifs with c
      · rw [Nat.sub_add_cancel c]
      · rw [← eval_option_specialization_2, show exi_113 _ p = 0 from by_contra fun e => Nat.find_min ex (not_le.1 c) ⟨p, hp, e⟩, Polynomial.eval_zero],
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at this
    exact ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ t0)).symm))
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hW, zero_add, analytic_at_of_local_condition, ← eval_option_specialization_2] at c2
  exact c2

theorem finite_character_agreement_criterion [Fintype κ] (u : κ → V a → ℂ) {φ : V a → V r} (lc : Fintype.card κ ≤ R) (la : a ≤ R) (mul_mem_both : r ≤ R)
    (ana_103 : ∀ i, AnalyticOnNhd ℂ (u i) (BoundedMatrixComparison ρ a) ∧ characters_agree_on_domain ζ R (BoundedMatrixComparison ρ a) (u i)) (pl : ∀ m (f : V a → V m), (∀ i, PadicComplexValuation 1 (BoundedMatrixComparison ρ a) f (u i)) →
      ∀ j i, PadicComplexValuation R (BoundedMatrixComparison ρ a) f fun x => fderiv ℂ (u i) x (Pi.single j 1)) (e : ∀ k, ∃ i, ∀ x ∈ BoundedMatrixComparison ρ a, φ x k = u i x) : MinimalPole ζ R ρ φ :=
  ⟨la, mul_mem_both, _, lc, fun x i => u ((Fintype.equivFin κ).symm i) x, .reindex_bounded_family fun i => ⟨(ana_103 _).1, fun j => pl _ _
    (fun i => .weight_parity_of_finite_steps ⟨Fintype.equivFin κ i, by simp⟩) j _⟩, fun _ => (ana_103 _).2, fun k => (e k).elim fun i e => ⟨Fintype.equivFin κ i, by simpa using e⟩⟩
theorem padic_complex_valuation_partial_deriv {f : V a → V m} {f' : V a → V r} {g : V a → ℂ} (n : GeometricallyPrimeLinearPresentation R (BoundedMatrixComparison ρ a) f) (h : ∀ i, PadicComplexValuation 1 (BoundedMatrixComparison ρ a) f' (f · i))
    (k : PadicComplexValuation 1 (BoundedMatrixComparison ρ a) f g) (j : Fin a) : PadicComplexValuation (1 + R) (BoundedMatrixComparison ρ a) f' fun x => fderiv ℂ g x (Pi.single j 1) :=
  ((k.aev_100 is_open_matrix_comparison n j).comp h).mono (mul_one _).le

theorem power_series_map_of_derivations : general_type_finite_sup_condition := fun s ζ F R L B a r ρ φ H => by
  have l1 := le_growth_function L R
  have exists_square_decomposition_of_quartic := l1.trans (le_growth_function L _)
  have exi_119 := (le_growth_function L (F (F R))).trans (le_growth_function L _)
  have exists_affine_fourth_power_repr : ∀ k ≤ 32 * 2 ^ A 3 (F R), k ≤ F^[4] R := fun k h => ((NumberFieldPolynomials_5.up (affine_height_le_of_pullback_vanishes le_rfl h).1).trans (L.transfer_invariant_valuation_predicate.le _)).trans exi_119
  have count_le_succ_height_mul_pi : R < 2 ^ A 3 (F R) := (NumberFieldPolynomials_5.polynomial_sum_range_bound l1).trans_lt Nat.lt_two_pow_self
  have height_succ_le_pow_two := (A 3 (F R)).lt_two_pow_self
  have ana_103 := H.ana_103
  have integral_projection_criterion := H.integral_projection_criterion
  refine ⟨ana_103, fun _ _ => H.mono, fun a' ρ' ψ K u => ?_, fun r' φ' K => ?_, fun r' mul_mem_both h Q padic_series_coeff q => ?_⟩ <;>
    obtain ⟨la, h_arg_4298, m, lm, f, n, g, e⟩ := H
  · have h_loc_20004 := K.ana_103
    have h_loc_18215 := K.integral_projection_criterion
    obtain ⟨la', -, m', h_loc_10776, f', n', g', e'⟩ := K
    have c := analyticOnNhd_pi_iff.1 (n.1.comp h_loc_20004 u)
    refine finite_character_agreement_criterion (Sum.elim (fun i w => f (ψ w) i) fun i w => f' w i) (exists_affine_fourth_power_repr _ (by simp; omega)) (exists_affine_fourth_power_repr _ (by omega)) (exists_affine_fourth_power_repr _ (by omega))
      ?_ (fun _ f₁ p j => ?_) fun k => (e k).elim fun i e => ⟨.inl i, fun x hx => e _ (u hx)⟩
    · rintro (i | i)
      · refine ⟨c i, character_agreement_of_graded_generators L (B.trans exists_square_decomposition_of_quartic) (la'.trans exists_square_decomposition_of_quartic) (la.trans exists_square_decomposition_of_quartic) h_loc_20004 (c i)
          (fun i => (h_loc_18215 i).mono exists_square_decomposition_of_quartic subset_rfl fun _ _ => rfl) fun y => ?_⟩
        obtain ⟨Q, a1, a2, a3⟩ := g i
        obtain ⟨P, evr_100, blm_100, _, ⟨x, hx, rfl⟩, def_100⟩ := shift is_open_matrix_comparison u.image_subset (y.image ψ)
          (fun x hx => (analyticOnNhd_pi_iff.1 n.1 i x hx).continuousAt) (generated_in_degree_of_complex_polynomial L B a1 la) a2 a3
        exact ⟨P, complex_polynomial_of_degree_bound L evr_100 (NumberFieldPolynomials_5.up (affine_height_le_of_pullback_vanishes (affine_height_le_of_pullback_vanishes (j := 3) le_rfl (by omega)).1 (Nat.mul_le_mul_right _ (by omega))).1), fun x hx => blm_100 _ ⟨x, hx, rfl⟩, x, hx, def_100⟩
      · exact ⟨analyticOnNhd_pi_iff.1 n'.1 i, (g' i).mono (exists_square_decomposition_of_quartic.trans exi_119) subset_rfl fun _ _ => rfl⟩
    · rintro (i | i)
      · refine ((PadicComplexValuation.pol_100 univ fun l _ => (padic_complex_valuation_partial_deriv n' (fun i => p (.inr i)) (.weight_parity_of_finite_steps (e' l)) j).mul
          (((n.2 i l).pull u).comp fun i => p (.inl i))).mono (exists_affine_fourth_power_repr _ (by omega))).congr fun x hx => ?_
        have d1 := (n.1 _ (u hx)).differentiableAt
        have d2 := (h_loc_20004 x hx).differentiableAt
        refine (fderiv_apply_coordinate_1 (d1.comp x d2) _ i).symm.trans ?_
        rw [fderiv_comp x d1 d2, ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ ψ x (Pi.single j 1)), map_sum,
          Finset.sum_apply]
        exact sum_congr rfl fun l _ => by rw [map_smul, fderiv_apply_coordinate_1 d2]; rfl
      · exact (padic_complex_valuation_partial_deriv n' (fun i => p (.inr i)) (.exists_complex_lattice_realization i) j).mono (exists_affine_fourth_power_repr _ (by omega))
  · obtain ⟨-, h_loc_15511, m', h_loc_10776, f', n', g', e'⟩ := K
    refine finite_character_agreement_criterion (Sum.elim (fun i w => f w i) fun i w => f' w i) (exists_affine_fourth_power_repr _ (by simp; omega)) (exists_affine_fourth_power_repr _ (by omega)) (exists_affine_fourth_power_repr _ (by omega))
      ?_ (fun _ f₁ p j => ?_) (Fin.addCases (fun k => (e k).elim fun i e => ⟨.inl i, by simpa using e⟩)
        fun k => (e' k).elim fun i e => ⟨.inr i, by simpa using e⟩)
    · rintro (i | i)
      exacts [⟨analyticOnNhd_pi_iff.1 n.1 i, (g i).mono (exists_square_decomposition_of_quartic.trans exi_119) subset_rfl fun _ _ => rfl⟩,
        ⟨analyticOnNhd_pi_iff.1 n'.1 i, (g' i).mono (exists_square_decomposition_of_quartic.trans exi_119) subset_rfl fun _ _ => rfl⟩]
    · rintro (i | i)
      exacts [(padic_complex_valuation_partial_deriv n (fun i => p (.inl i)) (.exists_complex_lattice_realization i) j).mono (exists_affine_fourth_power_repr _ (by omega)),
        (padic_complex_valuation_partial_deriv n' (fun i => p (.inr i)) (.exists_complex_lattice_realization i) j).mono (exists_affine_fourth_power_repr _ (by omega))]
  · let w : Fin r' → V a → Option (Fin r) → ℂ := fun i x o => o.elim (h x i) (φ x)
    have h_loc_9502 := analyticOnNhd_pi_iff.1 padic_series_coeff
    have localize_at_element : ∀ i, ∀ x ∈ BoundedMatrixComparison ρ a, ∀ o, AnalyticAt ℂ (w i · o) x := fun i x hx o => by
      cases o
      exacts [h_loc_9502 i x hx, analyticOnNhd_pi_iff.1 ana_103 _ x hx]
    have q0 := fun i => generated_in_degree_of_complex_polynomial L B (q i).1 h_arg_4298
    have definable_formula_exists_arrays : ∀ i, ∀ x ∈ BoundedMatrixComparison ρ a, eval (w i x) (pderiv none (Q i)) ≠ 0 := fun i x hx => by
      have := ((q i).2 x hx).2
      rwa [derivative_specialization_eq_pderiv, eval_option_specialization_2] at this
    have ack_lower_bounds : ∀ i, AnalyticOnNhd ℂ (fun x => (eval (w i x) (pderiv none (Q i)))⁻¹) (BoundedMatrixComparison ρ a) := fun i x hx =>
      (analytic_at_mv_polynomial_eval_of_coords (localize_at_element i x hx) _).inv (definable_formula_exists_arrays i x hx)
    have weierstrass_polynomial : ∀ i, characters_agree_on_domain ζ (F (F R)) (BoundedMatrixComparison ρ a) (h · i) := fun i => character_agreement_of_graded_generators L B la h_arg_4298 ana_103 (h_loc_9502 i) integral_projection_criterion fun ⟨x, hx⟩ =>
      ⟨Q i, (q i).1, fun x hx => ((q i).2 x hx).1, x, hx, fun e => ((q i).2 x hx).2 (by rw [e]; simp)⟩
    have fd := fun i x hx P => has_fderiv_at_polynomial_eval (fun o => (localize_at_element i x hx o).differentiableAt.hasFDerivAt) P
    refine finite_character_agreement_criterion (Sum.elim (fun i x => f x i) (Sum.elim (fun i x => h x i) fun i x => (eval (w i x) (pderiv none (Q i)))⁻¹))
      (exists_affine_fourth_power_repr _ (by simp; omega)) (exists_affine_fourth_power_repr _ (by omega)) (exists_affine_fourth_power_repr _ (by omega)) ?_ (fun _ f₁ p j => ?_) fun k => ⟨.inr (.inl k), fun _ _ => rfl⟩
    · rintro (i | i | i)
      · exact ⟨analyticOnNhd_pi_iff.1 n.1 i, (g i).mono (exists_square_decomposition_of_quartic.trans exi_119) subset_rfl fun _ _ => rfl⟩
      · exact ⟨h_loc_9502 i, (weierstrass_polynomial i).mono exi_119 subset_rfl fun _ _ => rfl⟩
      · have eval_product_coeff_relation : ∀ x y, (exi_113 (X none * rename (fun o => some ((_root_.finSuccEquiv r).symm o)) (pderiv none (Q i)) - 1)
            fun k => w i x (_root_.finSuccEquiv r k)).eval y = y * eval (w i x) (pderiv none (Q i)) - 1 := fun x y => by
          rw [eval_option_specialization_2, map_sub, map_mul, eval_X, eval_rename, map_one]
          exact congrArg (y * eval · _ - 1) (funext fun o => by simp)
        refine ⟨ack_lower_bounds i, character_agreement_of_graded_generators L (B.trans exists_square_decomposition_of_quartic) (g := fun x k => w i x (_root_.finSuccEquiv r k)) (la.trans exists_square_decomposition_of_quartic)
          ((NumberFieldPolynomials_5.up (affine_height_le_of_pullback_vanishes (j := 3) le_rfl (by omega)).1).trans (L.transfer_invariant_valuation_predicate.le _)) (analyticOnNhd_pi_iff.2 fun k x hx => localize_at_element i x hx _) (ack_lower_bounds i)
          (fun k => ?_) fun ⟨x, hx⟩ => ⟨X none * rename (fun o => some ((_root_.finSuccEquiv r).symm o)) (pderiv none (Q i)) - 1,
            complex_polynomial_of_degree_bound L (((Gen_100.X none).mul (((q0 i).bounded_of_pderiv_relations none).generated_in_degree_map
            (rename fun o => some ((_root_.finSuccEquiv r).symm o)).toRingHom ?_)).fg_adjoin_and_is_transcendence_basis .one)
            (NumberFieldPolynomials_5.up (affine_height_le_of_pullback_vanishes (j := 3) le_rfl (by omega)).1), fun x hx => (eval_product_coeff_relation x _).trans
              (sub_eq_zero.2 (inv_mul_cancel₀ (definable_formula_exists_arrays i x hx))), x, hx, fun c => by
                have := (eval_product_coeff_relation x 0).symm.trans (congrArg (Polynomial.eval 0) c)
                simp at this⟩⟩
        · cases _root_.finSuccEquiv r k
          exacts [weierstrass_polynomial i, (integral_projection_criterion _).mono exists_square_decomposition_of_quartic subset_rfl fun _ _ => rfl]
        · rintro _ ⟨i | i, rfl⟩
          exacts [⟨.inl i, by simp⟩, ⟨.inr (some ((_root_.finSuccEquiv r).symm i)), by simp⟩]
    · have exists_uniform_valuation_bound_of_is_algebraic : ∀ i o, PadicComplexValuation 1 (BoundedMatrixComparison ρ a) f₁ (w i · o) := fun i o => by
        cases o
        exacts [p (.inr (.inl i)), (PadicComplexValuation.weight_parity_of_finite_steps (e _)).comp fun i => p (.inl i)]
      have h_loc_15064 := fun l => padic_complex_valuation_partial_deriv n (fun i => p (.inl i)) (.weight_parity_of_finite_steps (e l)) j
      have normalized_coordinate_ratio : ∀ i, PadicComplexValuation (1 + (2 ^ A 3 (F R) * 1 + (1 + R))) (BoundedMatrixComparison ρ a) f₁ fun x => fderiv ℂ (h · i) x (Pi.single j 1) := fun i =>
        ((p (.inr (.inr i))).mul (PadicComplexValuation.pol_100 univ fun l _ => (PadicComplexValuation.flat_step_of_bounded_projectors ((partial_derivative_total_degree_lt _ (some l)).trans (q0 i).finrank_adjoin_le_card_of_galois_labels) (exists_uniform_valuation_bound_of_is_algebraic i)).mul (h_loc_15064 l))).exi_106.congr
          fun x hx => by
          have := congrArg (· (Pi.single j 1)) ((fd i x hx (Q i)).unique ((hasFDerivAt_const 0 x).congr_of_eventuallyEq
            (mem_of_superset (is_open_matrix_comparison.mem_nhds hx) fun y hy => (eval_option_specialization_2 _ _ _).symm.trans ((q i).2 y hy).1)))
          simp only [Fintype.sum_option, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.zero_apply] at this
          rw [← mul_neg]
          exact (eq_inv_mul_iff_mul_eq₀ (definable_formula_exists_arrays i x hx)).2 (eq_neg_of_add_eq_zero_left this)
      rintro (i | i | i)
      · exact (padic_complex_valuation_partial_deriv n (fun i => p (.inl i)) (.exists_complex_lattice_realization i) j).mono (exists_affine_fourth_power_repr _ (by omega))
      · exact (normalized_coordinate_ratio i).mono (exists_affine_fourth_power_repr _ (by omega))
      · refine ((((p (.inr (.inr i))).pow 2).exi_106.mul (PadicComplexValuation.pol_100 univ fun o _ =>
          (PadicComplexValuation.flat_step_of_bounded_projectors ((partial_derivative_total_degree_lt _ o).trans ((partial_derivative_total_degree_lt _ none).trans (q0 i).finrank_adjoin_le_card_of_galois_labels)) (exists_uniform_valuation_bound_of_is_algebraic i)).mul
            (g' := fun x => fderiv ℂ (w i · o) x (Pi.single j 1)) (d' := 1 + (2 ^ A 3 (F R) * 1 + (1 + R))) ?_)).mono
              (exists_affine_fourth_power_repr _ (by omega))).congr fun x hx => ?_
        · cases o
          exacts [normalized_coordinate_ratio i, (h_loc_15064 _).mono (by omega)]
        · refine (congrArg (· (Pi.single j 1)) ((hasDerivAt_inv (definable_formula_exists_arrays i x hx)).comp_hasFDerivAt x (fd i x hx _)).fderiv).trans ?_
          simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul, Sum.elim_inr, inv_pow]

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.PolynomialIndependence_2
