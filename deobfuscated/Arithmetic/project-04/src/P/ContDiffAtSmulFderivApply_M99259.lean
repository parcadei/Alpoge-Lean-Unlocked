import P.Core_M92971
import P.ValuationTupleEquivalent_M89610
import P.ExistsExponentialCountingParameters_M09050
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField ValuedFieldExtensions_6 E291425 FieldCoordinates_2 IntegralPolynomials.EffectiveForm_1
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace IntegralPolynomialRelations_3

variable {σ κ K K' K'' : Type} [Field K] [Algebra base_field K] [Field K'] [Algebra base_field K'] [Field K''] [Algebra base_field K''] {g g' : ℕ}
theorem ZeroFreePolydisc.mono {P : MvPolynomial σ base_field} (h : ZeroFreePolydisc g P) (e : g ≤ g') : ZeroFreePolydisc g' P := ⟨h.1.trans e, fun m => (h.2 m).mono e⟩
theorem ideal_degree_condition.reindex_bounded_family {I : Ideal (MvPolynomial σ base_field)} {s : Set _} (e : I = Ideal.span s) (h : ∀ P ∈ s, ZeroFreePolydisc g P) : ideal_degree_condition g I :=
  le_antisymm (e.le.trans (Ideal.span_mono fun P p => ⟨e.ge (Ideal.subset_span p), h P p⟩)) (Ideal.span_le.2 fun _ p => p.1)
theorem ideal_degree_condition.mono {I : Ideal (MvPolynomial σ base_field)} (h : ideal_degree_condition g I) (e : g ≤ g') : ideal_degree_condition g' I := .reindex_bounded_family h fun _ p => p.2.mono e
theorem ideal_degree_condition.le {I J : Ideal (MvPolynomial σ base_field)} (h : ideal_degree_condition g I) (e : ∀ P ∈ I, ZeroFreePolydisc g P → P ∈ J) : I ≤ J :=
  (le_of_eq h).trans (Ideal.span_le.2 fun P p => e P p.1 p.2)
theorem bounded_ideal_complexity.reindex_bounded_family {k : Type} [Field k] {I : Ideal (MvPolynomial σ k)} {s : Set _} (e : I = Ideal.span s) (h : ∀ P ∈ s, totalDegree P ≤ g) : bounded_ideal_complexity g I :=
  le_antisymm (e.le.trans (Ideal.span_mono fun P p => ⟨e.ge (Ideal.subset_span p), h P p⟩)) (Ideal.span_le.2 fun _ p => p.1)
theorem bounded_ideal_complexity.mono {k : Type} [Field k] {I : Ideal (MvPolynomial σ k)} (h : bounded_ideal_complexity g I) (e : g ≤ g') : bounded_ideal_complexity g' I := .reindex_bounded_family h fun _ p => p.2.trans e
theorem ideal_degree_condition.polynomial_bound_of_ideal_degree {I : Ideal (MvPolynomial σ base_field)} (h : ideal_degree_condition g I) : bounded_ideal_complexity g I := .reindex_bounded_family h fun _ p => p.2.1
theorem ideal_tuple_condition.mono {y : κ → K} {a : K} (h : ideal_tuple_condition y g a) (e : g ≤ g') : ideal_tuple_condition y g' a := h.imp fun _ p => ⟨p.1, p.2.1.trans e, p.2.2⟩
theorem RelativelyClosedPullbackField.mono [Fintype σ] {a : σ → K} (h : RelativelyClosedPullbackField g a) (e : g ≤ g') : RelativelyClosedPullbackField g' a := ⟨h.1.trans e, h.2.mono e⟩
theorem quadratic_form_smul_sub.mono {w : σ → K} {a : K} (h : quadratic_form_smul_sub g w a) (e : g ≤ g') : quadratic_form_smul_sub g' w a := let ⟨p, q, a, b, c⟩ := h; ⟨p, q, a.mono e, b.mono e, c⟩
theorem WeightedIrreducibilityBounds.dist_le_of_approximates_linear {z : σ → K} {z' : σ → K'} (h : WeightedIrreducibilityBounds g' z z') (e : g ≤ g') : WeightedIrreducibilityBounds g z z' := fun P p => h P (p.mono e)
theorem WeightedIrreducibilityBounds.symm {z : σ → K} {z' : σ → K'} (h : WeightedIrreducibilityBounds g z z') : WeightedIrreducibilityBounds g z' z := fun P p => (h P p).symm
theorem WeightedIrreducibilityBounds.trans {z : σ → K} {z' : σ → K'} {h_loc_21597 : σ → K''} (h : WeightedIrreducibilityBounds g z z') (h' : WeightedIrreducibilityBounds g z' h_loc_21597) : WeightedIrreducibilityBounds g z h_loc_21597 := fun P p => (h P p).trans (h' P p)
theorem WeightedIrreducibilityBounds.map (f : K →ₐ[base_field] K') (z : σ → K) : WeightedIrreducibilityBounds g z (f ∘ z) := fun P _ => by
  rw [show aeval (f ∘ z) P = f (aeval z P) from (comp_aeval_apply z f P).symm]
  exact (map_eq_zero_iff f f.injective).symm
theorem HasBoundedRelationComplexity.mono {S : Set (σ → K)} (h : HasBoundedRelationComplexity g S) (e : g ≤ g') : HasBoundedRelationComplexity g' S := fun z z' p => h z z' (p.dist_le_of_approximates_linear e)
theorem BoundedCentralizerWitness.dist_le_of_approximates_linear {p} {z : σ → K} (h : BoundedCentralizerWitness g' p z) (e : g ≤ g') : BoundedCentralizerWitness g p z := ⟨h.1, fun P q => h.2 P (q.mono e)⟩
theorem BoundedCentralizerWitness.cont_diff_at_smul_fderiv_apply {p} {z : σ → K} {z' : σ → K'} (h : BoundedCentralizerWitness g p z) (h' : BoundedCentralizerWitness g p z') : WeightedIrreducibilityBounds g z z' :=
  fun P q => ⟨fun e => h'.1 (h.2 P q e), fun e => h.1 (h'.2 P q e)⟩
theorem BoundedCentralizerWitness.self (z : σ → K) : BoundedCentralizerWitness g (eval_eq_zero_of_mapped_theta_vanishing base_field z) z := ⟨le_rfl, fun _ _ e => e⟩
theorem ideal_degree_condition.transfer_definable_iff_from_distinguished_model {I : Ideal (MvPolynomial σ base_field)} (h : ideal_degree_condition g I) : HasBoundedRelationComplexity g {z : σ → K | I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field z} :=
  fun _ _ s e => h.le fun P p q => (s P q).1 (e p)
theorem valuation_tuple_equivalent.dist_le_of_approximates_linear {O : ValuationSubring K} {O' : ValuationSubring K'} {z : σ → K} {z'} (h : valuation_tuple_equivalent g' O z O' z') (e : g ≤ g') : valuation_tuple_equivalent g O z O' z' :=
  fun P Q p q => h P Q (p.mono e) (q.mono e)
theorem rational_weight_normalization {q : ℤ} (h : q.natAbs < g) : NormalizedWeightCoordinates g (q : base_field) := ((FieldCoordinates_2.exists_exponential_counting_parameters _).2.2.2.2.1 q le_rfl).mono h
theorem normalized_weight_zero (h : 1 ≤ g) : NormalizedWeightCoordinates g (0 : base_field) := by simpa using rational_weight_normalization (q := 0) h
theorem normalized_weight_one (h : 2 ≤ g) : NormalizedWeightCoordinates g (1 : base_field) := by simpa using rational_weight_normalization (q := 1) h
theorem zero_free_polydisc_monomial_1 {c : base_field} {m : σ →₀ ℕ} (h : 1 ≤ g) (a : NormalizedWeightCoordinates g c) (b : m.degree ≤ g) : ZeroFreePolydisc g (monomial m c) :=
  ⟨(totalDegree_monomial_le _ _).trans b, fun n => by rw [coeff_monomial]; split_ifs; exacts [a, normalized_weight_zero h]⟩
theorem zero_free_polydisc_const {c : base_field} (h : 1 ≤ g) (a : NormalizedWeightCoordinates g c) : ZeroFreePolydisc g (C c : MvPolynomial σ base_field) := zero_free_polydisc_monomial_1 h a (by simp)
theorem lattice_sum_last_coordinate (h : 1 ≤ g) : ZeroFreePolydisc g (0 : MvPolynomial σ base_field) := by simpa using zero_free_polydisc_const (σ := σ) h (normalized_weight_zero h)
theorem eval_one_commutes_translation (h : 2 ≤ g) : ZeroFreePolydisc g (1 : MvPolynomial σ base_field) := zero_free_polydisc_const (by omega) (normalized_weight_one h)
theorem zero_free_polydisc_variable (h : 2 ≤ g) (i : σ) : ZeroFreePolydisc g (X i : MvPolynomial σ base_field) := zero_free_polydisc_monomial_1 (by omega) (normalized_weight_one h) (by simp; omega)
theorem ZeroFreePolydisc.exists_polynomial_lift_with_support {P : MvPolynomial σ base_field} (h : ZeroFreePolydisc g P) (o : 1 ≤ g) {f : σ → κ} (i : f.Injective) : ZeroFreePolydisc g (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun m => by
    by_cases e : ∃ u : σ →₀ ℕ, u.mapDomain f = m
    · obtain ⟨u, rfl⟩ := e; rw [coeff_rename_mapDomain _ i]; exact h.2 u
    · rw [coeff_rename_eq_zero _ _ _ fun u p => (e ⟨u, p⟩).elim]; exact normalized_weight_zero o⟩
theorem quadratic_form_bound_of_zero_free {w : σ → K} {P} (h : ZeroFreePolydisc g P) (o : 2 ≤ g) : quadratic_form_smul_sub g w (aeval w P) := ⟨P, 1, h, eval_one_commutes_translation o, by simp, by simp⟩
theorem quadratic_form_at_coordinate (w : σ → K) (o : 2 ≤ g) (i) : quadratic_form_smul_sub g w (w i) := by simpa using quadratic_form_bound_of_zero_free (w := w) (zero_free_polydisc_variable o i) o
end IntegralPolynomialRelations_3
