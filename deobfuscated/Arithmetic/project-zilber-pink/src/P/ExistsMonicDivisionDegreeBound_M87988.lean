import P.NumberFieldRelationCondition_M35649
import P.LocalCongruenceOfIntertwining_M77392
import P.EvalEqZeroOfMappedThetaVanishing_M81562
import P.LeExpandedBoundOfLevelLe_M87340

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.IntegralExtensionTheory.DualDerivationBasis
open MvPolynomial PolynomialMethods.K PolynomialMethods.K.P Metric PolynomialMethods.AdjointGeneratingTriple
open SiegelGeometry (HomogeneousEliminationData)
variable {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] {k d R : ℕ} {Y : Set (κ → ℂ)} {Y' : Set (μ → ℂ)}

def exists_denominator_dual_derivation_basis (c : μ × MonomialPhaseOperator κ k → ℂ) (m : μ) : MvPolynomial κ ℂ := valuation_bound_polynomial_eval fun w => c (m, w)
def exists_monic_division_degree_bound (g : MonomialPhaseOperator κ d → ℂ) (q : (κ → ℂ) × (κ → ℂ)) : ℂ :=
  ∑ i, (∑ w, g w * ((w i).1 : ℂ) * ∏ l, q.1 l ^ ((w l).1 - (Finsupp.single i 1 : κ →₀ ℕ) l)) * q.2 i
theorem lifted_derivative_eq (g : MonomialPhaseOperator κ d → ℂ) (x v : κ → ℂ) : ∑ i, eval x (pderiv i (valuation_bound_polynomial_eval g)) * v i = exists_monic_division_degree_bound g (x, v) :=
  Finset.sum_congr rfl fun i _ => by simp [valuation_bound_polynomial_eval, local_congruence_of_intertwining, pderiv_monomial, eval_monomial, Finsupp.prod_fintype]
theorem homogeneous_eval_iff_sum_products_1 (g : MonomialPhaseOperator κ d → ℂ) : (valuation_bound_polynomial_eval g).IsHomogeneous k ↔ ∀ w, (local_congruence_of_intertwining w).degree ≠ k → g w = 0 := by
  refine ⟨fun h w n => (coeff_bounded_polynomial_eval g w).symm.trans (h.coeff_eq_zero n), fun h m n => ?_⟩
  by_cases q : m ∈ Set.range (local_congruence_of_intertwining : MonomialPhaseOperator κ d → _)
  · obtain ⟨w, rfl⟩ := q
    exact by_contra fun e => n ((coeff_bounded_polynomial_eval g w).trans (h w fun q => e (by rw [Finsupp.degree_eq_weight_one] at q; exact q)))
  · exact (n (coeff_zero_of_not_mem_range g q)).elim
theorem tangent_iff_bounded_degree_tests (h : vanishingIdeal ℂ Y = Ideal.span {f ∈ vanishingIdeal ℂ Y | f.totalDegree ≤ d}) {x} (m : x ∈ Y) (v : κ → ℂ) :
    (∀ G ∈ vanishingIdeal ℂ Y, ∑ i, eval x (pderiv i G) * v i = 0) ↔
      ∀ g : MonomialPhaseOperator κ d → ℂ, (∀ y, y ∈ Y → eval y (valuation_bound_polynomial_eval g) = 0) → exists_monic_division_degree_bound g (x, v) = 0 := by
  refine ⟨fun u g z => (lifted_derivative_eq g x v).symm.trans (u _ z), fun u G z => ?_⟩
  rw [h] at z
  suffices eval x G = 0 ∧ _ from this.2
  induction z using Submodule.span_induction with
  | mem f t => exact ⟨t.1 x m, reconstruct_from_coefficients t.2 ▸ (lifted_derivative_eq _ x v).trans (u _ ((reconstruct_from_coefficients t.2).symm ▸ t.1))⟩
  | zero => simp
  | add f g _ _ a b => simp only [map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero, and_self]
  | smul f g _ a => simp only [smul_eq_mul, Derivation.leibniz, map_add, map_mul, a.1, mul_zero, zero_mul, add_zero, mul_assoc,
      ← Finset.mul_sum, a.2, and_self]

theorem denominator_derivation_window (b : ContainsSpecialLinear_1 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R) (l : k ≤ R) (y : bounded_automorphy_condition R (· ∈ Y)) (y' : bounded_automorphy_condition R (· ∈ Y')) :
    bounded_automorphy_condition (A 6 R) fun c : μ × MonomialPhaseOperator κ k → ℂ => Num_100 Y Y' k (exists_denominator_dual_derivation_basis c) := by
  have evr_100 : ContainsSpecialLinear_1 (A 1 R) := b.trans (P.le_expanded_bound_of_level_le 1 R)
  have I := by
    have : ScaleDominates (det_102 b) (Fintype.card κ) 0 := ⟨n⟩
    have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 b) y).comp
    exact ((box_parametrization_principle.eval_eq_zero_of_mapped_theta_vanishing Unit κ (A 1 R) (fun p => p.2 ∈ Y) () evr_100 (Nat.zero_le _) (n.trans (P.le_expanded_bound_of_level_le 1 R)) (bounded_relation_estimate b)).2 _ (Set.mem_insert _ _)).1
  rw [scale_add] at I
  have auxiliary_height_bound : ContainsSpecialLinear_1 (A 5 R) := b.trans (P.le_expanded_bound_of_level_le 5 R)
  have : ScaleDominates (det_102 auxiliary_height_bound) R 0 := ⟨P.le_expanded_bound_of_level_le 5 R⟩
  have : ScaleDominates (det_102 auxiliary_height_bound) (Fintype.card κ) 0 := ⟨n.trans (P.le_expanded_bound_of_level_le 5 R)⟩
  have : ScaleDominates (det_102 auxiliary_height_bound) (Fintype.card μ) 0 := ⟨n'.trans (P.le_expanded_bound_of_level_le 5 R)⟩
  have : ScaleDominates (det_102 auxiliary_height_bound) k 0 := ⟨l.trans (P.le_expanded_bound_of_level_le 5 R)⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 auxiliary_height_bound) y).comp
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 auxiliary_height_bound) y').comp
  have h1 : PadicComplexValuation ℂ (det_102 auxiliary_height_bound) (fun p : (μ × MonomialPhaseOperator κ k → ℂ) × (κ → ℂ) => exists_ball_eventually_regular (exists_denominator_dual_derivation_basis p.1) p.2) 30 :=
    PadicComplexValuation.symplectic_similitude_restriction (f := fun p m => eval p.2 (valuation_bound_polynomial_eval fun w => p.1 (m, w))) ⟨o097893 _ _ _, exi_101 _ _⟩ fun _ => rfl
  have h2 : ∀ d [ScaleDominates (det_102 auxiliary_height_bound) d 0], PadicComplexValuation ℂ (det_102 auxiliary_height_bound) (fun p : (MonomialPhaseOperator κ d → ℂ) × (κ → ℂ) × (κ → ℂ) => exists_monic_division_degree_bound p.1 p.2) 30 := fun d _ =>
    ⟨o097893 _ _ _, by unfold exists_monic_division_degree_bound; exact exi_101 _ _⟩
  have := PadicComplexValuation.comp₂ (g := fun (c : μ × MonomialPhaseOperator κ k → ℂ) x => exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c) x) h1
  have := PadicComplexValuation.comp₂ (g := fun g (q : (κ → ℂ) × (κ → ℂ)) => exists_monic_division_degree_bound g q) (h2 k)
  have := PadicComplexValuation.comp₂ (g := fun g (q : (κ → ℂ) × (κ → ℂ)) => exists_monic_division_degree_bound g q) (h2 (A 5 R))
  have h3 : HasBoundedRelationComplexity period_point_functional (det_102 auxiliary_height_bound) (fun _ (q : (κ → ℂ) × (κ → ℂ)) => ∀ g : MonomialPhaseOperator κ (A 5 R) → ℂ, (∀ y, y ∈ Y → eval y (valuation_bound_polynomial_eval g) = 0) →
      exists_monic_division_degree_bound g q = 0) 60 := ⟨o097893 _ _ _, quotient_mem_of_not_exceptional _ _⟩
  obtain ⟨T, hT⟩ : ∃ T : (κ → ℂ) × (κ → ℂ) → Prop, ∀ q, T q ↔ ∀ g : MonomialPhaseOperator κ (A 5 R) → ℂ, (∀ y, y ∈ Y → eval y (valuation_bound_polynomial_eval g) = 0) →
      exists_monic_division_degree_bound g q = 0 := ⟨_, fun _ => .rfl⟩
  have := (h3.symplectic_similitude_restriction (S' := fun _ q => T q) fun _ => hT).comp
  have h4 : HasBoundedRelationComplexity period_point_functional (det_102 auxiliary_height_bound) (fun _ (c : μ × MonomialPhaseOperator κ k → ℂ) => (∀ m w, (local_congruence_of_intertwining w).degree ≠ k → c (m, w) = 0) ∧
      ((∀ x, x ∈ Y → exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c) x ∈ Y') ∧ ∀ q, q ∈ Y' → ∃ x, x ∈ Y ∧ exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c) x = q) ∧
      (∀ x, x ∈ Y → ∀ x', x' ∈ Y → (∃ s : ℂ, ¬s = 0 ∧ exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c) x' = s • exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c) x) → ∃ s : ℂ, ¬s = 0 ∧ x' = s • x) ∧
      ∀ q : (κ → ℂ) × (κ → ℂ), q.1 ∈ Y → T q → (∀ m, exists_monic_division_degree_bound (fun w => c (m, w)) q = 0) → q.2 = 0) 99 := ⟨o097893 _ _ _, unary_relation_complexity_bound _ _⟩
  refine expression_bound_condition_mono (h4.symplectic_similitude_restriction (S' := fun _ c => Num_100 Y Y' k (exists_denominator_dual_derivation_basis c)) fun _ c => ⟨fun g => ⟨fun m => (homogeneous_eval_iff_sum_products_1 _).1 (g.hom m), ⟨fun x m => g.im ▸ ⟨x, m, rfl⟩, fun q m => by rwa [← g.im] at m⟩,
    g.inj, fun q m t z => g.scalar_eq_zero_of_tangent_relation _ m _ ((tangent_iff_bounded_degree_tests I m _).2 ((hT q).1 t)) fun j => (lifted_derivative_eq _ _ _).trans (z j)⟩, fun ⟨g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ =>
    ⟨fun m => (homogeneous_eval_iff_sum_products_1 _).2 (g1 m), Set.Subset.antisymm (Set.image_subset_iff.2 g2.1) g2.2, lift_compatibility_of_intertwining, fun x m w t z =>
      level_subgroup_of_matrix_and_polynomial (x, w) m ((hT _).2 ((tangent_iff_bounded_degree_tests I m _).1 t)) fun j => (lifted_derivative_eq _ _ _).symm.trans (z j)⟩⟩).h ((special_linear_bound_aux auxiliary_height_bound 99).trans_eq (scale_add 1 5 R))

theorem polynomial_expression_bound_map_of_monomials (x : κ → ℂ) (m : μ) : ∃ P : MvPolynomial (μ × MonomialPhaseOperator κ k) ℂ, ∀ c, eval c P = exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c) x m :=
  ⟨∑ w, X (m, w) * C (∏ i, x i ^ (w i).1), fun c => by simp [exists_ball_eventually_regular, exists_denominator_dual_derivation_basis, eval_bounded_polynomial_1]⟩

theorem small (analytic_at_orbit_coordinates : number_field_relation_condition_1) (torsion_vanishing_of_degree_bound : analytic_differential_criterion) (b : ContainsSpecialLinear_1 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R) (l : k ≤ R) (y : bounded_automorphy_condition R (· ∈ Y))
    (y' : bounded_automorphy_condition R (· ∈ Y')) (z : 0 ∉ Y') {a₀} (g₀ : Num_100 Y Y' k a₀) (weierstrass_invariants_and_torsion_mem : ∀ c : ℂ → μ × MonomialPhaseOperator κ k → ℂ, DifferentiableOn ℂ c (ball 0 1) →
      (∀ t ∈ ball (0 : ℂ) 1, Num_100 Y Y' k (exists_denominator_dual_derivation_basis (c t))) → ∀ x ∈ Y, ∃ e : ℂ, HasDerivAt (fun t => exists_ball_eventually_regular (exists_denominator_dual_derivation_basis (c t)) x) (e • exists_ball_eventually_regular (exists_denominator_dual_derivation_basis (c 0)) x) 0) :
    ∃ a : μ → MvPolynomial κ ℂ, (∀ m, (a m).IsHomogeneous k ∧ ZeroFreePolydisc (A 90 R) (a m)) ∧ ∀ x ∈ Y, HomogeneousEliminationData (exists_ball_eventually_regular a₀ x) (exists_ball_eventually_regular a x) := by
  have G := denominator_derivation_window b n n' l y y'
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : μ × MonomialPhaseOperator κ k → ℂ, a₀ = exists_denominator_dual_derivation_basis c₀ :=
    ⟨fun p => (a₀ p.1).coeff (local_congruence_of_intertwining p.2), funext fun m => (reconstruct_from_coefficients (g₀.hom m).totalDegree_le).symm⟩
  have B : ∀ j, ContainsSpecialLinear_1 (A j R) := fun j => b.trans (P.le_expanded_bound_of_level_le j R)
  have exists_map_of_projective_relations : ∀ j, 6 ≤ j → HasBoundedRelationComplexity period_point_functional (det_102 (B j)) (fun _ (c : μ × MonomialPhaseOperator κ k → ℂ) => Num_100 Y Y' k (exists_denominator_dual_derivation_basis c)) 9 ∧ (∀ m, PadicComplexValuation ℂ (det_102 (B j))
      (fun p : (μ × MonomialPhaseOperator κ k → ℂ) × (κ → ℂ) => exists_ball_eventually_regular (exists_denominator_dual_derivation_basis p.1) p.2 m) 30) ∧ ScaleDominates (det_102 (B j)) (smooth_transition_chain_rule ℂ (μ × MonomialPhaseOperator κ k → ℂ)) 9 ∧
      ScaleDominates (det_102 (B j)) (Fintype.card κ) 0 ∧ ScaleDominates (det_102 (B j)) k 0 := fun j o => by
    have : ScaleDominates (det_102 (B j)) (Fintype.card κ) 0 := ⟨n.trans (P.le_expanded_bound_of_level_le j R)⟩
    have : ScaleDominates (det_102 (B j)) (Fintype.card μ) 0 := ⟨n'.trans (P.le_expanded_bound_of_level_le j R)⟩
    have : ScaleDominates (det_102 (B j)) k 0 := ⟨l.trans (P.le_expanded_bound_of_level_le j R)⟩
    exact ⟨⟨o097893 _ _ _, expression_bound_condition_mono G ((stage_bound_mono_1 o R).trans ((det_102 (B j)).up (Nat.zero_le 9)))⟩, fun m =>
      PadicComplexValuation.symplectic_similitude_restriction (f := fun p : (μ × MonomialPhaseOperator κ k → ℂ) × (κ → ℂ) => eval p.2 (valuation_bound_polynomial_eval fun w => p.1 (m, w))) ⟨o097893 _ _ _, exi_101 _ _⟩ fun _ => rfl, ⟨o097893 _ _ _⟩, inferInstance, inferInstance⟩
  have val : ∀ x ∈ Y, dependent_automorphy_entries ℂ (A 16 R) x → ∀ i j, exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c₀) x j ≠ 0 → is_dependent_over_set (A 20 R) (exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c₀) x i / exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c₀) x j) := fun x m s i j e => by
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, _, _, _⟩ := exists_map_of_projective_relations 16 (by omega)
    have := shifted_commutator_sandwich_eq_zero.comp
    have := PadicComplexValuation.comp₂ (g := fun (c : μ × MonomialPhaseOperator κ k → ℂ) x => exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c) x i) (mul_106 i)
    have := PadicComplexValuation.comp₂ (g := fun (c : μ × MonomialPhaseOperator κ k → ℂ) x => exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c) x j) (mul_106 j)
    have D : bounded_automorphy_condition (A 1 (A 16 R)) fun p : (κ → ℂ) × ℂ => ∃ c : μ × MonomialPhaseOperator κ k → ℂ, Num_100 Y Y' k (exists_denominator_dual_derivation_basis c) ∧ ¬exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c) p.1 j = 0 ∧
      p.2 * exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c) p.1 j = exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c) p.1 i := bounded_relation_estimate (B 16)
    have c1 : smooth_transition_chain_rule ℂ (κ → ℂ) ≤ A 1 (A 16 R) := bound_of_contains_special_linear (B 16) _
    have c2 : smooth_transition_chain_rule ℂ ℂ ≤ A 1 (A 16 R) := bound_of_contains_special_linear (B 16) _
    rw [scale_add] at D c1 c2
    have := ((box_parametrization_principle.polynomial_methods_valuation_extension_principle _ _ _ (B _) c1 c2 _ D () x (exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c₀) x i / exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c₀) x j) ⟨c₀, g₀, e, div_mul_cancel₀ _ e⟩).2 ?_).1
    · rw [scale_add] at this
      exact scale_add 1 19 R ▸ box_parametrization_principle.weighted_vanishing_transfer.1 _ _ _ (B _) (c1.trans (stage_bound_mono_1 (by omega) R)) (c2.trans (stage_bound_mono_1 (by omega) R)) _ _
        (valuation_parameter_mono s (stage_bound_mono_1 (by omega) R)) this ()
    by_contra t
    obtain ⟨P, p2⟩ := polynomial_expression_bound_map_of_monomials (k := k) x i
    obtain ⟨Q, definable_formula_exists_arrays⟩ := polynomial_expression_bound_map_of_monomials (k := k) x j
    obtain ⟨γ, r2, add_le_mul_add_div, e1, mul_pow_add_sq_le⟩ := analytic_at_orbit_coordinates _ _ _ P Q (B _) G (by simpa only [p2, definable_formula_exists_arrays] using t)
    obtain ⟨e, h⟩ := weierstrass_invariants_and_torsion_mem γ r2 add_le_mul_add_div x m
    simp only [p2, definable_formula_exists_arrays] at mul_pow_add_sq_le e1
    exact mul_pow_add_sq_le ((((hasDerivAt_pi.1 h i).div (hasDerivAt_pi.1 h j) e1).deriv).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring))
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, _, _, _⟩ := exists_map_of_projective_relations 20 (by omega)
  have := shifted_commutator_sandwich_eq_zero.comp
  have : ∀ p : {p : (κ → ℂ) × ℂ × μ × μ // dependent_automorphy_entries ℂ (A 20 R) p.1 ∧ is_dependent_over_set (A 20 R) p.2.1 ∧ p.2.1 * exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c₀) p.1 p.2.2.2 = exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c₀) p.1 p.2.2.1},
      HasBoundedRelationComplexity period_point_functional (det_102 (B 20)) (fun _ (c : Unit × (μ × MonomialPhaseOperator κ k → ℂ)) => p.1.2.1 * exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c.2) p.1.1 p.1.2.2.2 = exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c.2) p.1.1 p.1.2.2.1) 50 := by
    rintro ⟨⟨x, w, i, j⟩, s1, s2, -⟩
    have : BoundedProjectionData ℂ (det_102 (B 20)) x 0 := ⟨s1⟩
    have : BoundedProjectionData ℂ (det_102 (B 20)) w 0 := ⟨fun _ => s2⟩
    have := PadicComplexValuation.comp₂ (g := fun (c : μ × MonomialPhaseOperator κ k → ℂ) x => exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c) x i) (mul_106 i)
    have := PadicComplexValuation.comp₂ (g := fun (c : μ × MonomialPhaseOperator κ k → ℂ) x => exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c) x j) (mul_106 j)
    exact ⟨o097893 _ _ _, quotient_mem_of_not_exceptional _ _⟩
  have D := bounded_relation_estimate (B 20) (h := HasBoundedRelationComplexity.eve_100 (S := fun _ (c : Unit × (μ × MonomialPhaseOperator κ k → ℂ)) => Num_100 Y Y' k (exists_denominator_dual_derivation_basis c.2)) (h' := HasBoundedRelationComplexity.h_integrable_30 (h := this)))
  have c1 : smooth_transition_chain_rule ℂ (μ × MonomialPhaseOperator κ k → ℂ) ≤ A 1 (A 20 R) := bound_of_contains_special_linear (B 20) _
  have c2 : Fintype.card κ * k ≤ A 1 (A 20 R) := bound_of_contains_special_linear (B 20) _
  rw [scale_add] at D c1 c2
  obtain ⟨c, ⟨g, h⟩, r⟩ := (box_parametrization_principle.polynomial_methods_valuation_extension_principle Unit _ _ (B _) (Nat.zero_le _) c1 _ D () () c₀ ⟨g₀, fun p => p.2.2.2⟩).1
  rw [scale_add] at r
  have s := box_parametrization_principle.weighted_vanishing_transfer.1 _ _ _ (B _) (Nat.zero_le _) (c1.trans (stage_bound_mono_1 (by omega) R)) _ _ (fun j => Empty.elim j) r
  rw [scale_add] at s
  have nz : ∀ {a}, Num_100 Y Y' k a → ∀ x ∈ Y, ∃ j, exists_ball_eventually_regular a x j ≠ 0 := fun g x m => Function.ne_iff.1 fun e => z (g.im ▸ ⟨x, m, e⟩)
  refine ⟨exists_denominator_dual_derivation_basis c, fun m => ⟨g.hom m, zero_free_polydisc_of_coeff_bounds (fun w => is_dependent_over_set_mono (s ((m, w), ())) (stage_bound_mono_1 (by omega) R)) (c2.trans (stage_bound_mono_1 (by omega) R))⟩, fun x m => ?_⟩
  have exi_136 : ∀ i j, exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c₀) x i * exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c) x j = exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c₀) x j * exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c) x i := fun i j => by
    obtain ⟨_, _, _, _, _⟩ := exists_map_of_projective_relations 6 le_rfl
    have := torsion_vanishing_of_degree_bound κ (A 7 R) (· ∈ Y) (exists_denominator_dual_derivation_basis c₀ i * exists_denominator_dual_derivation_basis c j - exists_denominator_dual_derivation_basis c₀ j * exists_denominator_dual_derivation_basis c i) (B _) (n.trans (P.le_expanded_bound_of_level_le _ R)) (bounded_automorphy_mono_3 y (P.le_expanded_bound_of_level_le _ R))
      ((((g₀.hom i).mul (g.hom j)).sub ((g₀.hom j).mul (g.hom i))).totalDegree_le.trans ((bound_of_contains_special_linear (B 6) _).trans_eq (scale_add 1 6 R)))
      (fun x m s => ?_) x m
    · rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
      exact this
    rw [scale_add] at s
    obtain ⟨o, e⟩ := nz g₀ x m
    have u := fun i => h ⟨(x, _, i, o), valuation_parameter_mono s (stage_bound_mono_1 (by omega) R), val x m s i o e, div_mul_cancel₀ _ e⟩
    have u1 := u i
    have mem_subfield_of_algebraic_sequence := u j
    simp only [exists_ball_eventually_regular] at u1 mem_subfield_of_algebraic_sequence e
    rw [map_sub, map_mul, map_mul, ← u1, ← mem_subfield_of_algebraic_sequence]
    ring
  obtain ⟨o, e⟩ := nz g₀ x m
  obtain ⟨o', e'⟩ := nz g x m
  refine ⟨exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c) x o / exists_ball_eventually_regular (exists_denominator_dual_derivation_basis c₀) x o, div_ne_zero (fun q => mul_ne_zero e e' ((exi_136 o o').trans (by rw [q, mul_zero]))) e, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff e, mul_comm, exi_136, mul_comm]

end PolynomialMethods.IntegralExtensionTheory.DualDerivationBasis
