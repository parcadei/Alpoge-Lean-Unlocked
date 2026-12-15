import P.DisjointAverageNormDistBounds_M52385
import P.RootPairingTrichotomy_M88794
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def has_normalized_inverse_data {m n R : Type} [Norm R] (B : ℝ) (A : Matrix m n R) : Prop := ∀ i j, ‖A i j‖ ≤ B
def Eqv (κ : ℝ) (τ τ' : WittCoordinateLift g) : Prop := ∀ x : power_series_order_ideal g → ℝ,
  x ⬝ᵥ finite_type_of_open_fiber_point τ' *ᵥ x ≤ κ * (x ⬝ᵥ finite_type_of_open_fiber_point τ *ᵥ x) ∧ x ⬝ᵥ finite_type_of_open_fiber_point τ *ᵥ x ≤ κ * (x ⬝ᵥ finite_type_of_open_fiber_point τ' *ᵥ x)

structure HasComplexityBound (g : ℕ) where
  c : ℂ
  R : ℝ
  β : ℂ → invariant_forms_submodule g
def HasComplexityBound.projective_chart_valuation_estimate (a : HasComplexityBound g) : Prop :=
  0 < a.R ∧ AnalyticOnNhd ℂ a.β (ball a.c a.R) ∧ Set.MapsTo a.β (ball a.c a.R) (weight_submonoid g)
def HasComplexityBound.map {g' : ℕ} (f : invariant_forms_submodule g → invariant_forms_submodule g') (a : HasComplexityBound g) : HasComplexityBound g' := ⟨a.c, a.R, f ∘ a.β⟩
def SplitLieQuotient (a b : HasComplexityBound g) : Prop := a.projective_chart_valuation_estimate ∧ b.projective_chart_valuation_estimate ∧ ‖a.c - b.c‖ ≤ min a.R b.R / 10 ∧ |a.R - b.R| ≤ ‖a.c - b.c‖ ∧
  Set.EqOn a.β b.β (ball a.c a.R ∩ ball b.c b.R)
def ArithmeticHypotheses {X : Type} (r : X → X → Prop) (k : ℕ) (a b : X) : Prop :=
  ∃ x : ℕ → X, x 0 = a ∧ x k = b ∧ ∀ i < k, r (x i) (x (i + 1))
def complex_pair_condition (P : Set ℂ) (s t : ℂ) : Prop := s ∉ P ∧ t ∉ P ∧ ‖s - t‖ ≤ min (infDist s P) (infDist t P) / 10
def wronskian_bounds_of_group_data (P : Set ℂ) (ρ : ℝ) : Set ℂ := {t | ‖t‖ ≤ 2 / ρ ∧ ∀ p ∈ P, ρ / 4 ≤ ‖t - p‖}
def complex_set_radius_condition (P : Set ℂ) (ρ : ℝ) : Prop := 0 < ρ ∧ ρ ≤ 1 ∧ (∀ p ∈ P, ρ ≤ ‖p‖ ∧ ‖p‖ ≤ 1 / ρ) ∧
  ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → ρ ≤ ‖p - p'‖
section
variable {d Φ : Type}
def homogeneous_pullback_vanishing (h : MvPolynomial d ℂ) (b o : d → ℂ) : Set ℂ := {t | MvPolynomial.eval (b + t • o) h = 0}
def exists_invariant_of_bounded_degree (S : Set ((d → ℂ) × Φ)) (b o : d → ℂ) (A : Set ℂ) : Set (ℂ × Φ) :=
  {x | x.1 ∈ A ∧ (b + x.1 • o, x.2) ∈ S}
def hol_101 (h : MvPolynomial d ℂ) (b o : d → ℂ) : Prop := ∀ o', (homogeneous_pullback_vanishing h b o').ncard ≤ (homogeneous_pullback_vanishing h b o).ncard
def IterateGrowthBounds [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ)) : Prop :=
  (∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0) ∧
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def Pol_100 (X : ℝ) (h : MvPolynomial d ℤ) : Prop :=
  (h.totalDegree : ℝ) ≤ X ∧ ∑ m ∈ h.support, |(h.coeff m : ℝ)| ≤ Real.exp X
def complexify_polynomial_1 (h : MvPolynomial d ℤ) : MvPolynomial d ℂ := MvPolynomial.map (Int.castRingHom ℂ) h
def complex_coordinate_bound (Z : ℝ) (w : d → ℂ) : Prop := ∃ (q : ℕ) (a : d → ℤ), 0 < q ∧ (q : ℝ) ≤ Real.exp Z ∧
  ∀ i, |(a i : ℝ)| ≤ Real.exp Z ∧ w i = (a i : ℂ) / q
def difference_eq_sum_self_pairings (r : ℝ) (y : d → ℂ) (u : ℂ) : Option d → ℂ := fun i => i.elim (r * ex u) y
end
abbrev conjugate_set_condition_1 {d e : Type} (S : Set (conjugate_point_condition g d e)) : Prop := ∀ p ∈ S, p.2.1 ∈ weight_submonoid g
def bounded_orbit_condition {d e : Type} (X : ℝ) (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)) : Prop :=
  ∀ w, ∃ T : Finset (EquivariantFiltrationFamily g e), (T.card : ℝ) ≤ X ∧ (∀ q ∈ T, (w, q) ∈ S) ∧
    ∀ q, (w, q) ∈ S → ∃ γ ∈ Γ, exists_rational_matrix_polynomials γ q ∈ T
def PolynomialIdentityWitness {d e : Type} [Fintype e] (S : Set (conjugate_point_condition g (Option d) e)) (r : ℝ) (y : d → ℂ) (β : ℂ → EquivariantFiltrationFamily g e) : Prop :=
  AnalyticOnNhd ℂ β matrix_point_compatibility ∧ ∀ u ∈ matrix_point_compatibility, (difference_eq_sum_self_pairings r y u, β u) ∈ S
def TwoPointTestFunction (β : ℂ → invariant_forms_submodule g) (b : invariant_forms_submodule g) : Prop := b ∈ weight_submonoid g ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def plane_map_condition (β : ℂ → invariant_forms_submodule g) : Prop := ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ : GermExpressionBound g, has_normalized_inverse_data B (lift_paired_indices (act_on_analytic_coordinates γ (β (y * I))))

def e2 (g : ℕ) : coordinate_linear_map_2 (g + g) ≃ coordinate_linear_map_2 g ⊕ coordinate_linear_map_2 g :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
def combine_period_blocks {R : Type} [Zero R] (a : Bool → upper_half_plane_relation g R) : upper_half_plane_relation (g + g) R :=
  (fromBlocks (a false) 0 0 (a true)).submatrix (e2 g) (e2 g)
def pair_invariant_forms (v : Bool → invariant_forms_submodule g) : invariant_forms_submodule (g + g) :=
  scalar_tower_polynomial_comparison ((fromBlocks (sym (v false)) 0 0 (sym (v true))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
def exists_map_of_aeval_eq_zero_iff (j : Bool) (i : Fin g) : Fin (g + g) := finSumFinEquiv (cond j (Sum.inr i) (Sum.inl i))
def invariant_form_block (j : Bool) (v : invariant_forms_submodule (g + g)) : invariant_forms_submodule g := scalar_tower_polynomial_comparison ((sym v).submatrix (exists_map_of_aeval_eq_zero_iff j) (exists_map_of_aeval_eq_zero_iff j))
def FilteredNilpotentGenerators {d e : Type} (S : Set (conjugate_point_condition (g + g) d e)) (Γ : Subgroup (GermExpressionBound (g + g))) (ρ : Bool → Γ →* GermExpressionBound g) : Prop :=
  (∀ p ∈ S, ∃ v, p.2.1 = pair_invariant_forms v) ∧ ∀ γ : Γ, γ.1.1 = combine_period_blocks fun j => (ρ j γ).1

def germ_derivation_polynomial (γ : GermExpressionBound g) : HomogeneousDerivationPolynomial g ℤ := kroneckerMap (· * ·) γ.1 (γ⁻¹).1ᵀ
def is_term_add {R : Type} [CommRing R] (a : upper_half_plane_relation g R) : HomogeneousDerivationPolynomial g R :=
  kroneckerMap (· * ·) a 1 - kroneckerMap (· * ·) 1 aᵀ
def etale_solution_span_pow (y : HomogeneousDerivationPolynomial g ℤ) : HomogeneousDerivationPolynomial g ℝ := y.map (Int.cast : ℤ → ℝ)
def real_span_of_lattice (Λ : Set (HomogeneousDerivationPolynomial g ℤ)) : Submodule ℝ (HomogeneousDerivationPolynomial g ℝ) := Submodule.span ℝ (etale_solution_span_pow '' Λ)
def DomainScaleBound {R : Type} [CommRing R] (a b : upper_half_plane_relation g R) : Module.End R (HomogeneousDerivationPolynomial g R) :=
  LinearMap.mulLeft R (is_term_add a) - LinearMap.mulRight R (is_term_add b)
def Stab (D : Module.End ℝ (HomogeneousDerivationPolynomial g ℝ)) (Λ : Set (HomogeneousDerivationPolynomial g ℤ)) : Prop := ∀ y ∈ real_span_of_lattice Λ, D y ∈ real_span_of_lattice Λ
def Isr_100 {m n : Type} (l : ℕ) (y : Matrix m n ℤ) : Prop := ∀ a b, (l : ℤ) ∣ y a b

structure Inv_100 {G : Type} [Group G] (ρ : Bool → G →* GermExpressionBound g) (𝒯 : Set (Bool → WittCoordinateLift g)) : Prop where
  mem : ∀ τ ∈ 𝒯, ∀ j, τ j ∈ exi_130 g
  trace_span_of_paired_scalars : ∀ γ, ∀ τ ∈ 𝒯, (fun j => arithmeticAction_1 (ρ j γ).1 (τ j)) ∈ 𝒯
  conn : IsPreconnected 𝒯
  four : ∀ j γ, congruent_at_prime 4 (ρ j γ).1 1
  key : ∀ i j (Λ : Set (HomogeneousDerivationPolynomial g ℤ)), (∀ γ, ∀ y ∈ Λ, germ_derivation_polynomial (ρ j γ) * y * germ_derivation_polynomial (ρ i γ)⁻¹ ∈ Λ) →
    ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, Stab (DomainScaleBound (complex_of_rooted_direction_system (τ j) - complex_of_rooted_direction_system (τ' j)) (complex_of_rooted_direction_system (τ i) - complex_of_rooted_direction_system (τ' i))) Λ
  split : ∀ j, ∃ Z : upper_half_plane_relation g ℝ, (∀ γ, period_relation_action ℝ (ρ j γ) Z = Z) ∧ ∀ U : Submodule ℝ (upper_half_plane_relation g ℝ),
    (∀ γ, ∀ x ∈ U, period_relation_action ℝ (ρ j γ) x ∈ U) → ∀ τ ∈ 𝒯, RelatedMatrixImages (complex_of_rooted_direction_system (τ j) - Z) U
def conjugate_germ_representation {G : Type} [Group G] (α : GermExpressionBound g) (ρ : G →* GermExpressionBound g) : G →* GermExpressionBound g := (MulAut.conj α).toMonoidHom.comp ρ
def GeneratedSublattice {G : Type} [Group G] (A : Set G) (k : ℕ) (γ : G) : Prop :=
  ∃ L : List G, L.length ≤ k ∧ (∀ a ∈ L, a ∈ A) ∧ L.prod = γ
def IsFractionFieldImage {G : Type} [Group G] (K c : ℕ) (lam : G → Prop) : Prop :=
  ∃ w : Fin K → G, ∀ γ, {j | lam (γ * w j)}.ncard ≤ c
def root_coordinate_condition (𝔥 : Lie g) (τ : WittCoordinateLift g) : Prop := SmallRangeSequence 𝔥 τ ∧ ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ subobject_of_weighted_submodule τ
def projective_point_field_condition (τ : WittCoordinateLift g) (Y : ℝ) : Prop :=
  ∃ (𝔫 : Lie g) (N : ℕ), 𝔫 ≠ ⊥ ∧ ultrafilter_bounded 𝔫 τ ∧ 𝔫 ≤ subobject_of_weighted_submodule τ ∧ subalgebra_compatibility (𝔫 : Set (upper_half_plane_relation g ℚ)) N ∧ (N : ℝ) ≤ Y
def conjugate_point_bound {d e : Type} (c₀ : ℕ) (X : ℝ) (S : Set (conjugate_point_condition (g + g) d e)) : Prop := ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, complex_coordinate_bound Z p.1 →
  (∃ (𝔥 : Lie g) (N : ℕ), root_coordinate_condition 𝔥 (sym (invariant_form_block false p.2.1)) ∧ subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧
  ∃ α : GermExpressionBound g, has_normalized_inverse_data (Real.exp ((X + Z) ^ c₀)) (lift_paired_indices (act_on_analytic_coordinates α (invariant_form_block false p.2.1)))

structure PairedOrbitFiltration {d e : Type} [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (conjugate_point_condition (g + g) (Option d) e))
    (Γ : Subgroup (GermExpressionBound (g + g))) (ρ : Bool → Γ →* GermExpressionBound g) (X r : ℝ) (y : d → ℂ) (n : ℕ)
    (β : Fin n → ℂ → EquivariantFiltrationFamily (g + g) e) (eve_101 : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < r
  ne : ∀ u ∈ matrix_point_compatibility, MvPolynomial.eval (difference_eq_sum_self_pairings r y u) h ≠ 0
  card : (n : ℝ) ≤ X
  exists_integral_commutator_expansion : ∀ i, PolynomialIdentityWitness S r y (β i)
  all : ∀ β', PolynomialIdentityWitness S r y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ matrix_point_compatibility, β' u = exists_rational_matrix_polynomials γ (β i u)
  intertwining_operator_comparison : ∀ u ∈ matrix_point_compatibility, ∀ q, (difference_eq_sum_self_pairings r y u, q) ∈ S → ∃ β', PolynomialIdentityWitness S r y β' ∧ β' u = q
  eve_101 : ∀ i, 0 < eve_101 i ∧ (eve_101 i : ℝ) ≤ X ∧ ∀ u ∈ matrix_point_compatibility, β i (u + eve_101 i) = exists_rational_matrix_polynomials (T i).1 (β i u)
  exists_universal_support_polynomial : ∀ i j, ((ρ j (T i)).1 - 1) * ((ρ j (T i)).1 - 1) = 0 ∧ PlaceSpecialization ((ρ j (T i)).1 - 1)
  lim : ∀ i j, ρ j (T i) = 1 → ∃ b, TwoPointTestFunction (fun u => invariant_form_block j (β i u).1) b
  polynomial_filtration_condition_holds : ∀ i j, plane_map_condition (fun u => invariant_form_block j (β i u).1) → ρ j (T i) = 1

def intermediate_field_polynomial_condition_15 : Prop := ∀ (g c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (conjugate_point_condition (g + g) (Option d) e)) (Γ : Subgroup (GermExpressionBound (g + g)))
  (ρ : Bool → Γ →* GermExpressionBound g), 2 ≤ X → Pol_100 X h → MvPolynomial.X none ∣ h → InvariantPrincipalOpenData (complexify_polynomial_1 h) S Γ → conjugate_set_condition_1 S → IsConnected S →
  FilteredNilpotentGenerators S Γ ρ → (∀ γ ∈ Γ, congruent_at_prime 4 γ.1 1) → bounded_orbit_condition X S Γ → conjugate_point_bound c₀ X S →
  ∃ r y n β eve_101 T, PairedOrbitFiltration (complexify_polynomial_1 h) S Γ ρ X r y n β eve_101 T ∧
    ∀ s ∈ S, ∀ (𝔥 : Lie g) (N : ℕ) (v : HomogeneousDerivationPolynomial g ℤ) (K : ℕ) (κ : Fin n → GermExpressionBound g),
      root_coordinate_condition 𝔥 (sym (invariant_form_block false s.2.1)) → HomogeneousMetricData 𝔥 N v → (N : ℝ) ≤ Real.exp X →
      projective_point_field_condition (sym (invariant_form_block false s.2.1)) (X ^ c) ∨ ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → ∀ i,
          ((∃ b, TwoPointTestFunction (fun u => invariant_form_block false (β i u).1) b ∧ TwoPointTestFunction (fun u => invariant_form_block true (β i u).1) (act_on_analytic_coordinates (κ i) b)) →
            invariant_form_block true s.2.1 ≠ act_on_analytic_coordinates (κ i) (invariant_form_block false s.2.1) → ∀ v' : HomogeneousDerivationPolynomial g ℤ, IsFractionFieldImage K c fun γ : Γ =>
              Isr_100 l (germ_derivation_polynomial (ρ true γ * κ i * (ρ false γ)⁻¹) * v - v' * germ_derivation_polynomial (ρ true γ * κ i * (ρ false γ)⁻¹))) ∧
          (ρ false (T i) ≠ 1 → IsFractionFieldImage K c fun γ : Γ =>
            Isr_100 l (is_term_add ((ρ false (γ * T i * γ⁻¹)).1 - 1) * v - v * is_term_add ((ρ false (γ * T i * γ⁻¹)).1 - 1)))
end SiegelGeometry.weighted_degree_sequence_condition
