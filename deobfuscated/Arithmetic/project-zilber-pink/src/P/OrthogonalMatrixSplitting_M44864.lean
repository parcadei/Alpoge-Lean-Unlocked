import P.LocalCongruenceOfIntertwining_M77392
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PolynomialMethods.weight_submonoid.BoundedMatrixComparison
open MvPolynomial NumberFieldPolynomials_5 PolynomialMethods.K
variable {ι 𝓕 : Type} [Fintype ι] [DecidableEq ι] {R N j : ℕ}
theorem exists_bounded_degree_coefficients {β : Type} [WeightedAutomorphyFactor ℂ β] (B : ContainsSpecialLinear_1 R) (c : smooth_transition_chain_rule ℂ β ≤ R) {S : β → Prop} (h : bounded_automorphy_condition R fun x : Unit × β => S x.2) {x} (hx : S x) :
    ∃ x, S x ∧ dependent_automorphy_entries ℂ (A 1 (A 2 R)) x :=
  have c0 : ∀ x, smooth_transition_chain_rule ℂ Unit ≤ x := fun x => Fintype.card_empty.trans_le x.zero_le
  (box_parametrization_principle.polynomial_methods_valuation_extension_principle _ _ _ B (c0 _) c _ h () () x hx).1.imp fun _ k => ⟨k.1, box_parametrization_principle.weighted_vanishing_transfer.1 _ _ _ (exi_138 B) (c0 _) (polynomial_sum_range_bound c) _ _ nofun k.2⟩
def OrthogonalMatrixSplitting (Z : (ι → ℂ) → Prop) (p₀ : ι → ℂ) (φ : 𝓕 → ι → MvPolynomial ι ℂ) (b : Fin (N + 1) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (N + 1) → MvPolynomial ι ℂ) : Prop := eval p₀ P = 1 ∧ ∀ p, Z p → (∀ f r, ∑ t, eval p (φ f t) * eval p (Q t r) = 0) ∧
  ∀ s r, eval p (Q (b s) r) = if s = r then eval p P else 0
theorem auxiliary_polynomial_substitution_1 {Z : (ι → ℂ) → Prop} {p₀ : ι → ℂ} {φ : 𝓕 → ι → MvPolynomial ι ℂ} {b : Fin (N + 1) → ι} {P : MvPolynomial ι ℂ}
    {Q : ι → Fin (N + 1) → MvPolynomial ι ℂ} (B : ContainsSpecialLinear_1 R) (n : Fintype.card ι ≤ R) (n' : N ≤ R) (l : j ≤ R) (h : bounded_automorphy_condition R Z) (a : ∀ t, is_dependent_over_set R (p₀ t))
    (u : ∀ f t, ZeroFreePolydisc R (φ f t)) (d : P.totalDegree ≤ j ∧ ∀ t r, totalDegree (Q t r) ≤ j) (s : OrthogonalMatrixSplitting Z p₀ φ b P Q) :
    ∃ P Q, (ZeroFreePolydisc (A 4 R) P ∧ ∀ t r, ZeroFreePolydisc (A 4 R) (Q t r)) ∧ OrthogonalMatrixSplitting Z p₀ φ b P Q := by
  have : ScaleDominates (det_102 B) (Fintype.card ι) 0 := ⟨n⟩
  have : ScaleDominates (det_102 B) N 0 := ⟨n'⟩
  have : ScaleDominates (det_102 B) j 0 := ⟨l⟩
  obtain ⟨x, x1, deformed_anticommutator⟩ := exists_bounded_degree_coefficients (β := Option (ι × Fin (N + 1)) → MonomialPhaseOperator ι j → ℂ) (exi_138 B) (bound_of_contains_special_linear B _)
    (S := fun x => OrthogonalMatrixSplitting Z p₀ φ b (valuation_bound_polynomial_eval (x none)) fun t r => valuation_bound_polynomial_eval (x (some (t, r)))) (by
      have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 B) h).comp
      have : BoundedProjectionData ℂ (det_102 B) p₀ 0 := ⟨fun t => a t.1⟩
      have := fun f t => PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 B) (u f t)
      unfold OrthogonalMatrixSplitting
      exact bounded_relation_estimate B) (x := fun o m => (o.elim P fun q => Q q.1 q.2).coeff (local_congruence_of_intertwining m)) (by
        simpa only [Option.elim, reconstruct_from_coefficients d.1, fun t r => reconstruct_from_coefficients (d.2 t r)] using s)
  rw [iterate_bound_add, iterate_bound_add] at deformed_anticommutator
  have zero_free_polydisc_iff_ring_bifiltration : ∀ o, ZeroFreePolydisc (A 4 R) (valuation_bound_polynomial_eval (x o)) := fun o => zero_free_polydisc_of_coeff_bounds (fun m => deformed_anticommutator (o, m, ())) (exists_bounded_conjugate_cocharacter B (polynomial_sum_range_bound n) (polynomial_sum_range_bound l))
  exact ⟨_, _, ⟨zero_free_polydisc_iff_ring_bifiltration none, fun _ _ => zero_free_polydisc_iff_ring_bifiltration _⟩, x1⟩
end PolynomialMethods.weight_submonoid.BoundedMatrixComparison
