import P.InvariantSiegelFamily_M20259
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
abbrev ima_100 := unitInterval

def analytic_continuity_condition_5 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e))
  (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → ∀ (Y : Type) [TopologicalSpace Y] (D : Set Y) (f : Y → d → ℂ)
  (β β' : Y → EquivariantFiltrationFamily g e), IsPreconnected D → ContinuousOn f D → ContinuousOn β D → ContinuousOn β' D →
    (∀ u ∈ D, (f u, β u) ∈ S ∧ (f u, β' u) ∈ S) → ∀ u0 ∈ D, β u0 = β' u0 → Set.EqOn β β' D
def normalized_weight_valuation_condition : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e))
  (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → ∀ (c : ℂ) (R : ℝ) (f : ℂ → d → ℂ), 0 < R → AnalyticOnNhd ℂ f (ball c R) →
    (∀ u ∈ ball c R, eval (f u) h ≠ 0) → ∀ q, (f c, q) ∈ S →
      ∃ β : ℂ → EquivariantFiltrationFamily g e, AnalyticOnNhd ℂ β (ball c R) ∧ β c = q ∧ ∀ u ∈ ball c R, (f u, β u) ∈ S
def number_field_valuation_of_dehomogenization : Prop := holds_for_admissible_forms.analytic_extension_condition_41 → normalized_weight_valuation_condition
def residue_subgroup : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ)),
  IterateGrowthBounds h S → (∀ (f : C(ima_100, d → ℂ)) q, (∀ t, eval (f t) h ≠ 0) → (f 0, q) ∈ S →
      ∃ c : C(ima_100, Φ), c 0 = q ∧ ∀ t, (f t, c t) ∈ S) ∧
    ∀ (H : C(ima_100 × ima_100, d → ℂ)) (a c : C(ima_100, Φ)), (∀ x, eval (H x) h ≠ 0) → (∀ s, H (s, 1) = H (0, 1)) →
      a 0 = c 0 → (∀ s, (H (s, 0), a s) ∈ S) → (∀ t, (H (0, t), c t) ∈ S) →
      ∃ c' : C(ima_100, Φ), c' 0 = a 1 ∧ c' 1 = c 1 ∧ ∀ t, (H (1, t), c' t) ∈ S
def witt_lift_analytic_polynomial_condition : Prop := ∀ (P : Set ℂ) (ρ : ℝ), P.Finite → complex_set_radius_condition P ρ → ∃ r : ℂ → ℂ, ContinuousOn r Pᶜ ∧ r 0 = 0 ∧
  ∀ t, t ∉ P → r t ∈ wronskian_bounds_of_group_data P ρ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s : ℝ) * t + s * r t ∉ P
def valuation_subring_extension_condition : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b o o' : d → ℂ) (ρ : ℝ) (q q' : Φ), IterateGrowthBounds h S → (homogeneous_pullback_vanishing h b o).Finite → complex_set_radius_condition (homogeneous_pullback_vanishing h b o) ρ →
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ wronskian_bounds_of_group_data (homogeneous_pullback_vanishing h b o) ρ, t ∉ homogeneous_pullback_vanishing h b ((1 - s) • o + s • o')) →
  JoinedIn (exists_invariant_of_bounded_degree S b o Set.univ) (0, q) (0, q') → JoinedIn (exists_invariant_of_bounded_degree S b o' (wronskian_bounds_of_group_data (homogeneous_pullback_vanishing h b o) ρ)) (0, q) (0, q')
def valuation_extension_of_residue_and_polynomial : Prop := residue_subgroup → witt_lift_analytic_polynomial_condition → valuation_subring_extension_condition
def eliminant_differential_continuity_condition : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (b : d → ℂ), eval b h ≠ 0 →
  (∀ o, (homogeneous_pullback_vanishing h b o).Finite ∧ (homogeneous_pullback_vanishing h b o).ncard ≤ h.totalDegree) ∧ ∃ D : MvPolynomial d ℂ, D ≠ 0 ∧
    D.totalDegree ≤ 4 * (h.totalDegree + 1) ^ 2 ∧ ∀ o, eval o D ≠ 0 → hol_101 h b o
def continuous_differential_condition : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (b o₁ : d → ℂ), eval b h ≠ 0 →
  (∀ o, (homogeneous_pullback_vanishing h b o).Finite) → hol_101 h b o₁ → ∃ ρ : ℝ, ∃ ε > 0, ∀ o ∈ ball o₁ ε, complex_set_radius_condition (homogeneous_pullback_vanishing h b o) ρ ∧
    ∀ o' ∈ ball o₁ ε, ∀ t ∈ wronskian_bounds_of_group_data (homogeneous_pullback_vanishing h b o) ρ, t ∉ homogeneous_pullback_vanishing h b o'
def joined_in_transfer_between_directions : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h D : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b : d → ℂ) (q q' : Φ), IterateGrowthBounds h S → eval b h ≠ 0 → (∀ o, eval o D ≠ 0 → hol_101 h b o) →
  ∀ o o', eval o D ≠ 0 → eval o' D ≠ 0 →
    JoinedIn (exists_invariant_of_bounded_degree S b o Set.univ) (0, q) (0, q') → JoinedIn (exists_invariant_of_bounded_degree S b o' Set.univ) (0, q) (0, q')
def analytic_regularity_condition_4 : Prop := holds_for_admissible_forms.analytic_differential_hypothesis → eliminant_differential_continuity_condition → continuous_differential_condition → valuation_subring_extension_condition → joined_in_transfer_between_directions
def polynomial_nonvanishing_locus_properties : Prop := ∀ (d : Type) [Fintype d] (D : MvPolynomial d ℂ) (b w : d → ℂ) (r : ℝ), D ≠ 0 →
  IsPreconnected (ball w r ∩ {x | eval (x - b) D ≠ 0}) ∧ Dense {x : d → ℂ | eval (x - b) D ≠ 0}
def continuous_section_eventually_joined : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b w : d → ℂ) (r : ℝ) (σ : (d → ℂ) → Φ), IterateGrowthBounds h S → eval b h ≠ 0 → 0 < r → ContinuousOn σ (ball w r) →
  (∀ x ∈ ball w r, (x, σ x) ∈ S) → ∃ q, ∀ᶠ x in 𝓝 w, JoinedIn (exists_invariant_of_bounded_degree S b (x - b) Set.univ) (1, σ x) (0, q)
def continuous_family_hypothesis : Prop := residue_subgroup → eliminant_differential_continuity_condition → continuous_section_eventually_joined
def linear_map_analytic_condition : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h D : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e))
  (Γ : Subgroup (GermExpressionBound g)) (b o : d → ℂ), InvariantPrincipalOpenData h S Γ → conjugate_set_condition_1 S → IsPreconnected S → (∀ o, eval o D ≠ 0 → hol_101 h b o) →
  eval o D ≠ 0 → ∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (exists_invariant_of_bounded_degree S b o Set.univ) (0, q) (0, q')
def fiber_joined_in_line_criterion : Prop := holds_for_admissible_forms.continuous_derivative_bound_3 → holds_for_admissible_forms.analytic_continuity_condition_33 → joined_in_transfer_between_directions → polynomial_nonvanishing_locus_properties → continuous_section_eventually_joined → linear_map_analytic_condition

def com_125 : Prop := ∀ (X Y : Type) (r : X → X → Prop) (r' : Y → Y → Prop) (k m : ℕ) (a b c : X),
  (k ≤ m → r b b → ArithmeticHypotheses r k a b → ArithmeticHypotheses r m a b) ∧ (ArithmeticHypotheses r k a b → ArithmeticHypotheses r m b c → ArithmeticHypotheses r (k + m) a c) ∧
  ((∀ x y, r x y → r y x) → ArithmeticHypotheses r k a b → ArithmeticHypotheses r k b a) ∧ (r a b ↔ ArithmeticHypotheses r 1 a b) ∧
  (∀ f : X → Y, (∀ x y, r x y → r' (f x) (f y)) → ArithmeticHypotheses r k a b → ArithmeticHypotheses r' k (f a) (f b)) ∧
  (ArithmeticHypotheses (ArithmeticHypotheses r k) m a b → ArithmeticHypotheses r (m * k) a b)
def segment_estimate_of_transverse_separation : Prop := ∀ (P : Set ℂ) (a u : ℂ) (η L x : ℝ) (k : ℕ), P.Finite → P.Nonempty → ‖u‖ = 1 → 0 < η →
  (∀ p ∈ P, η ≤ |((p - a) * (starRingEnd ℂ) u).im| ∧ ‖p - a‖ ≤ L) → 0 ≤ x → x ≤ L →
  100 * P.ncard * Real.log (2 + L / η) ≤ k → ArithmeticHypotheses (complex_pair_condition P) k a (a + x * u)
def filtration_integrability_condition_1 : Prop := ∃ C : ℕ, ∀ (P : Set ℂ) (ρ Y : ℝ) (t : ℂ) (k : ℕ), P.Finite → P.Nonempty → complex_set_radius_condition P ρ → 1 ≤ Y →
  (P.ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → t ∈ wronskian_bounds_of_group_data P ρ → C * Y ^ 2 ≤ k → ArithmeticHypotheses (complex_pair_condition P) k t 0
def filtration_integrability_of_analytic_extension : Prop := com_125 → segment_estimate_of_transverse_separation → filtration_integrability_condition_1
def stabilizer_lift_compatibility : Prop := ∀ (G X : Type) [Group G] [MulAction G X] (r : X → X → Prop) (F EvenAutomorphicFunctionConditions : Set X) (T : Finset X) (k : ℕ)
  (f₀ : X), (∀ x, r x x) → (∀ x y, r x y → r y x) → (∀ (γ : G) x y, r x y → r (γ • x) (γ • y)) →
  (∀ γ : G, ∀ f ∈ F, γ • f ∈ F) → (∀ x ∈ EvenAutomorphicFunctionConditions, ∃ f ∈ F, ArithmeticHypotheses r k x f) →
  (∀ f ∈ F, ∀ f' ∈ F, Relation.ReflTransGen (fun x y => r x y ∧ x ∈ EvenAutomorphicFunctionConditions ∧ y ∈ EvenAutomorphicFunctionConditions) f f') →
  (∀ f ∈ F, ∃ γ : G, γ • f ∈ T) → f₀ ∈ F →
  Submonoid.closure {γ : G | ArithmeticHypotheses r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f₀)} = ⊤ ∧
    ∀ f ∈ F, ∃ γ : G, ArithmeticHypotheses r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f)
def stabilizer_lift_compatibility_of_local_data : Prop := com_125 → stabilizer_lift_compatibility
def joined_points_relation_chain : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e))
  (Γ : Subgroup (GermExpressionBound g)) (b o : d → ℂ), InvariantPrincipalOpenData h S Γ → conjugate_set_condition_1 S → (homogeneous_pullback_vanishing h b o).Finite → (homogeneous_pullback_vanishing h b o).Nonempty →
  ∃ σ : ℂ × EquivariantFiltrationFamily g e → ℂ → EquivariantFiltrationFamily g e, let P := homogeneous_pullback_vanishing h b o
    let el : ℂ × EquivariantFiltrationFamily g e → HasComplexityBound g := fun p => ⟨p.1, infDist p.1 P, fun t => (σ p t).1⟩
    let r : ℂ × EquivariantFiltrationFamily g e → ℂ × EquivariantFiltrationFamily g e → Prop := fun p q => complex_pair_condition P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ exists_invariant_of_bounded_degree S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ SplitLieQuotient (el p) (el q) ∧ ∀ γ ∈ Γ, r (p.1, exists_rational_matrix_polynomials γ p.2) (q.1, exists_rational_matrix_polynomials γ q.2)) ∧
      ∀ γ ∈ Γ, SplitLieQuotient (el (p.1, exists_rational_matrix_polynomials γ p.2)) ((el p).map (act_on_analytic_coordinates γ))) ∧
    ∀ A p q, JoinedIn (exists_invariant_of_bounded_degree S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ exists_invariant_of_bounded_degree S b o A ∧ y ∈ exists_invariant_of_bounded_degree S b o A) p q
def analytic_lift_family_criterion : Prop := holds_for_admissible_forms.mutual_dependence_and_separation_1 → holds_for_admissible_forms.continuous_derivative_bound_3 → analytic_continuity_condition_5 → normalized_weight_valuation_condition → joined_points_relation_chain
def uniform_orbit_representative_condition : Prop := ∃ C : ℕ, ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)) (b o : d → ℂ) (ρ Y : ℝ), InvariantPrincipalOpenData h S Γ → conjugate_set_condition_1 S → (homogeneous_pullback_vanishing h b o).Finite →
  (homogeneous_pullback_vanishing h b o).Nonempty → complex_set_radius_condition (homogeneous_pullback_vanishing h b o) ρ → 1 ≤ Y → ((homogeneous_pullback_vanishing h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  bounded_orbit_condition Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (exists_invariant_of_bounded_degree S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : HasComplexityBound g) (k : ℕ), a.projective_chart_valuation_estimate ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | ArithmeticHypotheses SplitLieQuotient k a (a.map (act_on_analytic_coordinates γ.1))} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', ArithmeticHypotheses SplitLieQuotient k a a' ∧ a'.β a'.c = act_on_analytic_coordinates γ q.1
def bounded_orbit_lifting_criterion : Prop := holds_for_admissible_forms.mutual_dependence_and_separation_1 → holds_for_admissible_forms.analytic_continuity_condition_33 → com_125 → valuation_subring_extension_condition → filtration_integrability_condition_1 → stabilizer_lift_compatibility → joined_points_relation_chain → uniform_orbit_representative_condition
end SiegelGeometry.weighted_degree_sequence_condition
