import P.AevalPreservesCongruence_M22433
import P.ExistsBoundedAnnihilatorOfAeval_M52583

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
open finite_scale_index PolynomialMethods.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : ContainsSpecialLinear_1 Z) {P : MvPolynomial σ ℂ}
theorem homogeneous_of_support_weight [DecidableEq σ] {c : MonomialPhaseOperator σ j → ℂ} (h : ∀ μ : {μ : MonomialPhaseOperator σ j // Finsupp.weight 1 (local_congruence_of_intertwining μ) ≠ j}, c μ.1 = 0) :
    (valuation_bound_polynomial_eval c).IsHomogeneous j := fun μ n => by
  obtain ⟨μ, rfl⟩ : μ ∈ Set.range local_congruence_of_intertwining := by_contra fun q => n (coeff_zero_of_not_mem_range _ q)
  exact by_contra fun q => n ((coeff_bounded_polynomial_eval _ _).trans (h ⟨μ, q⟩))
include z
theorem valuation_parameter_of_projector [WeightedAutomorphyFactor ℂ β] {S : Unit × β → Prop} (bounded_polynomial_projection : bounded_automorphy_condition (A 1 Z) S) (cc : smooth_transition_chain_rule ℂ β ≤ A 1 Z) {b} (h : S ((), b)) :
    ∃ b, S ((), b) ∧ dependent_automorphy_entries ℂ (A 4 Z) b := by
  obtain ⟨c, c1, integer_ring_criterion_of_saturation⟩ := (box_parametrization_principle.polynomial_methods_valuation_extension_principle Unit _ (A 1 Z) ((coordinate_row_pairing z).definable_vector_combination 1) (Nat.zero_le _) cc _ bounded_polynomial_projection () () b h).1
  rw [scale_add] at integer_ring_criterion_of_saturation
  have al : dependent_automorphy_entries ℂ (A 1 (A 3 Z)) c := box_parametrization_principle.weighted_vanishing_transfer.1 Unit _ _ ((coordinate_row_pairing z).definable_vector_combination 3) (Nat.zero_le _) (cc.trans (stage_bound_mono_1 (by omega) Z)) _ _ (·.elim) integer_ring_criterion_of_saturation
  rw [scale_add] at al
  exact ⟨c, c1, al⟩
theorem exists_compatible_ring_extension (l : Fintype.card σ ≤ Z) (l' : j ≤ Z) {x : ι → σ → ℂ} (s : ∀ y i, is_dependent_over_set Z (x y i)) (p : P.IsHomogeneous j) (n : P ≠ 0)
    (e : ∀ y, eval (x y) P = 0) : ∃ Q : MvPolynomial σ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous j ∧ ZeroFreePolydisc (A 4 Z) Q ∧ ∀ y, eval (x y) Q = 0 := by
  classical
  have : ScaleDominates (det_102 z) (Fintype.card σ) 0 := ⟨l⟩
  have : ScaleDominates (det_102 z) j 0 := ⟨l'⟩
  have : ∀ y, BoundedProjectionData ℂ (det_102 z) (x y) 0 := fun y => ⟨fun i => s y i.1⟩
  have chart_linear_comp_eq_transition := reconstruct_from_coefficients p.totalDegree_le
  obtain ⟨μ₀, n₀⟩ : ∃ μ : MonomialPhaseOperator σ j, P.coeff (local_congruence_of_intertwining μ) ≠ 0 := by_contra fun q => n (chart_linear_comp_eq_transition.symm.trans
    (Finset.sum_eq_zero fun μ _ => (congrArg (monomial (local_congruence_of_intertwining μ)) (not_not.1 fun t => q ⟨μ, t⟩)).trans (map_zero _)))
  have bounded_polynomial_projection : bounded_automorphy_condition (A 1 Z) fun c : Unit × (MonomialPhaseOperator σ j → ℂ) => (∀ μ : {μ : MonomialPhaseOperator σ j // Finsupp.weight 1 (local_congruence_of_intertwining μ) ≠ j}, c.2 μ.1 = 0) ∧
      (∀ y, eval (x y) (valuation_bound_polynomial_eval c.2) = 0) ∧ c.2 μ₀ ≠ 0 := bounded_relation_estimate z
  obtain ⟨c, ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩, al⟩ := valuation_parameter_of_projector z bounded_polynomial_projection (bound_of_contains_special_linear z _) (b := fun μ => P.coeff (local_congruence_of_intertwining μ))
    ⟨fun μ => by_contra fun n => μ.2 (p n), fun y => (congrArg _ chart_linear_comp_eq_transition).trans (e y), n₀⟩
  exact ⟨valuation_bound_polynomial_eval c, fun t => curve_point_vanishing_of_fiber_hypotheses ((coeff_bounded_polynomial_eval c μ₀).symm.trans (by rw [t]; rfl)), homogeneous_of_support_weight c1,
    zero_free_polydisc_of_coeff_bounds (fun μ => al (μ, ())) ((bound_of_contains_special_linear z _).trans (stage_bound_mono_1 (by omega) Z)), c2⟩
theorem dependence_of_coordinate_pairs (l : Fintype.card σ ≤ Z ∧ j ≤ Z ∧ Fintype.card κ ≤ Z) {x x' : ι → σ → ℂ} {a b : ι → Option κ → ℂ}
    (s : ∀ y, (∀ i, is_dependent_over_set Z (x y i) ∧ is_dependent_over_set Z (x' y i)) ∧ ∀ i, is_dependent_over_set Z (a y i) ∧ is_dependent_over_set Z (b y i)) (y₀ : ι) (o : κ)
    {S : (κ → MvPolynomial σ ℂ) → ℂ → Prop} (e : ∀ Q ρ, S Q ρ ↔ (∀ y i, eval (x y) (Q i) * b y (some i) = a y (some i) * eval (x y) (Q o)) ∧
      (∀ y, eval (x' y) (Q o) * b y none = ρ * (a y none * eval (x y) (Q o))) ∧ eval (x y₀) (Q o) ≠ 0)
    {Q ρ} (p : ∀ i, (Q i).IsHomogeneous j) (h : S Q ρ) : ∃ Q ρ, (∀ i, (Q i).IsHomogeneous j ∧ ZeroFreePolydisc (A 4 Z) (Q i)) ∧ S Q ρ := by
  classical
  have : ScaleDominates (det_102 z) (Fintype.card σ) 0 := ⟨l.1⟩
  have : ScaleDominates (det_102 z) j 0 := ⟨l.2.1⟩
  have : ScaleDominates (det_102 z) (Fintype.card κ) 0 := ⟨l.2.2⟩
  have : ∀ y, BoundedProjectionData ℂ (det_102 z) (x y) 0 := fun y => ⟨fun i => ((s y).1 i.1).1⟩
  have : ∀ y, BoundedProjectionData ℂ (det_102 z) (x' y) 0 := fun y => ⟨fun i => ((s y).1 i.1).2⟩
  have : ∀ y i, BoundedProjectionData ℂ (det_102 z) (a y i) 0 := fun y i => ⟨fun _ => ((s y).2 i).1⟩
  have : ∀ y i, BoundedProjectionData ℂ (det_102 z) (b y i) 0 := fun y i => ⟨fun _ => ((s y).2 i).2⟩
  have bounded_polynomial_projection : bounded_automorphy_condition (A 1 Z) fun c : Unit × (κ → MonomialPhaseOperator σ j → ℂ) × ℂ =>
      (∀ i (μ : {μ : MonomialPhaseOperator σ j // Finsupp.weight 1 (local_congruence_of_intertwining μ) ≠ j}), c.2.1 i μ.1 = 0) ∧
      (∀ y i, eval (x y) (valuation_bound_polynomial_eval (c.2.1 i)) * b y (some i) = a y (some i) * eval (x y) (valuation_bound_polynomial_eval (c.2.1 o))) ∧
      (∀ y, eval (x' y) (valuation_bound_polynomial_eval (c.2.1 o)) * b y none = c.2.2 * (a y none * eval (x y) (valuation_bound_polynomial_eval (c.2.1 o)))) ∧
        eval (x y₀) (valuation_bound_polynomial_eval (c.2.1 o)) ≠ 0 := bounded_relation_estimate z
  obtain ⟨c, ⟨c1, c2⟩, al⟩ := valuation_parameter_of_projector z bounded_polynomial_projection (bound_of_contains_special_linear z _) (b := (fun i μ => (Q i).coeff (local_congruence_of_intertwining μ), ρ)) ⟨fun i μ => by_contra fun n => μ.2 (p i n), by
    simp only [fun i => reconstruct_from_coefficients (p i).totalDegree_le]
    exact (e Q ρ).1 h⟩
  exact ⟨fun i => valuation_bound_polynomial_eval (c.1 i), c.2, fun i => ⟨homogeneous_of_support_weight (c1 i), zero_free_polydisc_of_coeff_bounds (fun μ => al (.inl (i, μ, ()))) ((bound_of_contains_special_linear z _).trans (stage_bound_mono_1 (by omega) Z))⟩,
    (e _ _).2 c2⟩
end PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
