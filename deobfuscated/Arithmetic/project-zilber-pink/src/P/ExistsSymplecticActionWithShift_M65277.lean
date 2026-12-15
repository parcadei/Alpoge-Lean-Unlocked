import Mathlib
import P.RootPairingTrichotomy_M88794
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def analytic_coordinates_on {E d : Type} (D : Set E) (a : E → d → ℂ) : Prop :=
  ∀ P : MvPolynomial d ℂ, (∀ w ∈ D, MvPolynomial.eval (a w) P = 0) → P = 0
structure ConvexAnalyticDomain {d : Type} [Fintype d] (a : ℂ → d → ℂ) (Δ : Set ℂ) (D : Set (d → ℂ)) : Prop where
  is_open_1 : IsOpen D
  conv : Convex ℝ D
  isOpen : IsOpen Δ
  ne : Δ.Nonempty
  ana_103 : AnalyticOnNhd ℂ a Δ
  maps : Set.MapsTo a Δ D
  ind : ∀ u ∈ Δ, complex_family_condition_1 u a
def is_matrix_lie_algebra {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Prop := ∀ a ∈ 𝔥, ∀ b ∈ 𝔥, a * b - b * a ∈ 𝔥
section
variable {g : ℕ} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : siegel_uniformization_1 g m} {v1 : invariant_forms_submodule g}
def LocalSiegelChart.G (C : LocalSiegelChart U v1) (v : invariant_forms_submodule g) : upper_half_plane_relation g ℂ := (C.μ v)⁻¹ • C.extended_automorphy_subgroup v
structure FermionicVacuumRelations (C : LocalSiegelChart U v1) (α : ℂ → invariant_forms_submodule g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) : Prop where
  pos : 0 < ρ
  analytic_on_ball : AnalyticOnNhd ℂ α (ball 0 ρ)
  mem : Set.MapsTo α (ball 0 ρ) C.W
  analytic_comp_along_curve : AnalyticOnNhd ℂ a (ball 0 ρ)
  ind : analytic_coordinates_on (ball 0 ρ) a
  ne : Nonempty d1
  coordinate_relation_on_ball : ∀ p, has_polynomial_relation_on (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => α u p)
  exists_polynomial_relation_of_etale : ∀ j, has_polynomial_relation_on (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => U.x (α u) j)
  matrix_entry_relation_on_ball : ∀ i j, has_polynomial_relation_on (ball 0 ρ) a (fun u => C.G (α u) i j)
structure LocalPeriodChart (C : LocalSiegelChart U v1) (α : ℂ → invariant_forms_submodule g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) where
  Δ : Set ℂ
  D : Set (d1 ⊕ d2 → ℂ)
  Q : BlockNormalFormConditions (d1 ⊕ d2) (m ⊕ coordinate_linear_map_2 g × coordinate_linear_map_2 g)
  σ : (d1 ⊕ d2 → ℂ) → invariant_forms_submodule g
  ξ : (d1 ⊕ d2 → ℂ) → m → ℂ
  exists_congruent_lift_of_small_coordinates : (d1 ⊕ d2 → ℂ) → upper_half_plane_relation g ℂ
  analytic_at_orbit_coordinates : ConvexAnalyticDomain a Δ D
  sub : Δ ⊆ ball 0 ρ
  eventually_analytic_orbit_relation : ∀ u ∈ Δ, ∃ i, deriv (fun t => a t (.inl i)) u ≠ 0
  analytic_sigma : AnalyticOnNhd ℂ σ D
  analytic_xi : AnalyticOnNhd ℂ ξ D
  cyclic_subspace_estimate : matrix_analytic_on ℂ exists_congruent_lift_of_small_coordinates D
  analytic_polynomial_family_3 : ∀ p, analytic_on_domain D fun w => σ w p
  exists_polynomial_relations_of_integral : ∀ w ∈ D, MvPolynomial.eval w Q.h ≠ 0 ∧
    ∀ j, residue_weighted_subobject (Q.P j) w (Sum.elim (ξ w) (fun e : coordinate_linear_map_2 g × coordinate_linear_map_2 g => exists_congruent_lift_of_small_coordinates w e.1 e.2) j) = 0
  val : ∀ u ∈ Δ, σ (a u) = α u ∧ ξ (a u) = U.x (α u) ∧ exists_congruent_lift_of_small_coordinates (a u) = C.G (α u)
structure AnalyticLocalSection (C : LocalSiegelChart U v1) (α : ℂ → invariant_forms_submodule g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) extends LocalPeriodChart C α ρ a where
  s : (d1 ⊕ d2 → ℂ) → invariant_forms_submodule g
  effective_nullstellensatz_int : AnalyticOnNhd ℂ s D
  eventually_forall_mem_valuation_ring : ∀ w ∈ D, s w ∈ C.W ∧ (exists_congruent_lift_of_small_coordinates w).det ≠ 0 ∧ ∀ p, U.x (s w) (C.f p) = ξ w (C.f p)
  derivation_bound_of_polynomial_system : ∀ u ∈ Δ, s (a u) = α u
def AnalyticLocalSection.c {C : LocalSiegelChart U v1} {α : ℂ → invariant_forms_submodule g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ} (X : AnalyticLocalSection C α ρ a)
    (w : d1 ⊕ d2 → ℂ) : upper_half_plane_relation g ℂ := X.exists_congruent_lift_of_small_coordinates w * (C.G (X.s w))⁻¹
end

def is_compatible_lie_extension : Prop := ∀ (E d : Type) (D : Set E) (a : E → d → ℂ),
  (∀ (κ : Type) (φ : E → κ → ℂ) (R : MvPolynomial κ ℂ), (∀ k, has_polynomial_relation_on D a fun w => φ w k) →
    has_polynomial_relation_on D a fun w => MvPolynomial.eval (φ w) R) ∧
  (∀ R : MvPolynomial d ℂ, has_polynomial_relation_on D a fun w => MvPolynomial.eval (a w) R) ∧
  (∀ φ ψ, has_polynomial_relation_on D a φ → has_polynomial_relation_on D a ψ → has_polynomial_relation_on D a (fun w => φ w + ψ w) ∧ has_polynomial_relation_on D a (fun w => φ w * ψ w)) ∧
  (∀ φ, has_polynomial_relation_on D a φ → (∀ w ∈ D, φ w ≠ 0) → has_polynomial_relation_on D a fun w => (φ w)⁻¹) ∧
  (∀ φ (h : MvPolynomial d ℂ), h ≠ 0 → has_polynomial_relation_on D a (fun w => MvPolynomial.eval (a w) h * φ w) → has_polynomial_relation_on D a φ) ∧
  ∀ (κ : Type) (ξ : E → κ → ℂ) (φ : E → ℂ) (R : Polynomial (MvPolynomial κ ℂ)), (∀ k, has_polynomial_relation_on D a fun w => ξ w k) →
    has_polynomial_relation_on D a φ → has_polynomial_relation_on D a fun w => residue_weighted_subobject R (ξ w) (φ w)
def exists_symplectic_action_with_shift : Prop := ∀ (d : Type) [Fintype d],
  (∀ (D : Set (d → ℂ)) (δ : (d → ℂ) → ℂ) (a : ℂ → d → ℂ) (u0 : ℂ), IsOpen D → IsPreconnected D →
    AnalyticOnNhd ℂ δ D → analytic_on_domain D δ → complex_family_condition_1 u0 a → (∀ᶠ u in 𝓝 u0, a u ∈ D ∧ δ (a u) = 0) → ∀ w ∈ D, δ w = 0) ∧
  ∀ (Δ : Set ℂ) (a : ℂ → d → ℂ), IsPreconnected Δ → AnalyticOnNhd ℂ a Δ → analytic_coordinates_on Δ a → ∀ u ∈ Δ, complex_family_condition_1 u a
def polynomial_relation_on_analytic_image : Prop := ∀ (κ : Type) [Fintype κ] (W T : Set (κ → ℂ)) (x : (κ → ℂ) → κ → ℂ) (φ : (κ → ℂ) → ℂ),
  IsOpen W → AnalyticOnNhd ℂ x W → (∀ v ∈ W, Function.Injective (fderiv ℂ x v)) → ContinuousOn φ W →
    has_polynomial_relation_on W x φ → T ⊆ W → T.Nonempty → ∃ R : Polynomial (MvPolynomial κ ℂ),
      (∃ v ∈ T, R.map (MvPolynomial.eval (x v)) ≠ 0) ∧ ∀ v ∈ T, residue_weighted_subobject R (x v) (φ v) = 0
def analytic_chart_condition : Prop := analytic_local_inverse_criterion → polynomial_relation_on_analytic_image
def analytic_coordinates_of_polynomial_relation : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (d κ : Type) (D : Set E)
  (a : E → d → ℂ) (ξ : E → κ → ℂ) (φ : E → ℂ) (R : Polynomial (MvPolynomial κ ℂ)), IsOpen D → IsPreconnected D →
    (∀ i, AnalyticOnNhd ℂ (fun w => a w i) D) → (∀ k, AnalyticOnNhd ℂ (fun w => ξ w k) D ∧ has_polynomial_relation_on D a fun w => ξ w k) →
    (∃ w ∈ D, R.map (MvPolynomial.eval (ξ w)) ≠ 0) → (∀ w ∈ D, residue_weighted_subobject R (ξ w) (φ w) = 0) → has_polynomial_relation_on D a φ
def analytic_transition_condition_1 : Prop := is_compatible_lie_extension → analytic_coordinates_of_polynomial_relation
def analytic_comparison_property : Prop := ∀ (E ι : Type) [Fintype ι] (D : Set E) (f : E → ι → ℂ),
  (D.Nonempty → ∃ s : Finset ι, analytic_coordinates_on D (fun w (i : s) => f w i.1) ∧
    ∀ j, has_polynomial_relation_on D (fun w (i : s) => f w i.1) fun w => f w j) ∧
  ∀ (d : Type) (a : E → d → ℂ), analytic_coordinates_on D a → ∃ s : Finset ι,
    analytic_coordinates_on D (fun w => Sum.elim (a w) fun i : s => f w i.1) ∧
      ∀ j, has_polynomial_relation_on D (fun w => Sum.elim (a w) fun i : s => f w i.1) fun w => f w j
def symplectic_action_continuity_condition : Prop := ∀ (d ι : Type) [Fintype ι] (P : ι → Polynomial (MvPolynomial d ℂ)), (∀ j, P j ≠ 0) →
  ∃ Q : BlockNormalFormConditions d ι, ∀ j, ∃ n, 0 < n ∧ P j ∣ Q.P j ^ n
def dedekind_model_condition_3 : Prop := (∀ (d : Type) [Fintype d] (D : Set (d → ℂ)) (φ : (d → ℂ) → ℂ) (z : d → ℂ), IsOpen D →
    AnalyticOnNhd ℂ φ D → analytic_on_domain D φ → analytic_on_domain D fun w => fderiv ℂ φ w z) ∧
  ∀ (d1 d2 : Type) [Fintype d1] [Fintype d2] (D : Set (d1 ⊕ d2 → ℂ)) (φ : (d1 ⊕ d2 → ℂ) → ℂ), IsOpen D →
    AnalyticOnNhd ℂ φ D → has_polynomial_relation_on D (fun w i => w (.inl i)) φ →
      ∀ w ∈ D, ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ φ w z = 0
def analytic_continuity_bound_3 : Prop := is_compatible_lie_extension → symplectic_action_continuity_condition → dedekind_model_condition_3
def exists_local_siegel_curve_relations : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : siegel_uniformization_1 g m) (α : ℂ → invariant_forms_submodule g) (C : LocalSiegelChart U (α 0)),
  AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) →
    ∃ (s : Finset (right_index_finset g ⊕ right_index_finset g)) (t : Finset (coordinate_linear_map_2 g × coordinate_linear_map_2 g)) (ρ : ℝ) (a : ℂ → s ⊕ t → ℂ), FermionicVacuumRelations C α ρ a ∧
      complex_family_condition_1 0 fun u (i : s) => Sum.elim (α u) (fun p => U.x (α u) (C.f p)) i.1
def analytic_continuity_of_extension_comparison : Prop := exists_symplectic_action_with_shift → polynomial_relation_on_analytic_image → analytic_coordinates_of_polynomial_relation → analytic_comparison_property → exists_local_siegel_curve_relations
def local_period_chart_of_vacuum_relations : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : siegel_uniformization_1 g m) (v1 : invariant_forms_submodule g)
  (C : LocalSiegelChart U v1) (α : ℂ → invariant_forms_submodule g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), FermionicVacuumRelations C α ρ a → Nonempty (LocalPeriodChart C α ρ a)
def analytic_continuation_of_torsion_and_action : Prop := uniformized_torsion_subgroup → exists_symplectic_action_with_shift → symplectic_action_continuity_condition → local_period_chart_of_vacuum_relations
def analytic_section_of_local_period_chart : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : siegel_uniformization_1 g m) (v1 : invariant_forms_submodule g)
  (C : LocalSiegelChart U v1) (α : ℂ → invariant_forms_submodule g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), FermionicVacuumRelations C α ρ a → LocalPeriodChart C α ρ a → Nonempty (AnalyticLocalSection C α ρ a)
def analytic_continuity_of_valuation_and_differential : Prop := dedekind_valuation_condition_1 → analytic_local_inverse_criterion → analytic_section_of_local_period_chart
def analytic_growth_condition_3 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : siegel_uniformization_1 g m) (v1 : invariant_forms_submodule g)
  (C : LocalSiegelChart U v1) (α : ℂ → invariant_forms_submodule g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), FermionicVacuumRelations C α ρ a → ∀ X : AnalyticLocalSection C α ρ a, ∀ w ∈ X.D,
    U.x (X.s w) = X.ξ w ∧ (X.exists_congruent_lift_of_small_coordinates w).toBlocks₁₂ = sym (X.σ w) * (X.exists_congruent_lift_of_small_coordinates w).toBlocks₂₂ ∧
    ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ X.σ w z = 0 ∧ fderiv ℂ X.s w z = 0
def analytic_growth_of_lie_extension : Prop := is_compatible_lie_extension → exists_symplectic_action_with_shift → polynomial_relation_on_analytic_image → analytic_coordinates_of_polynomial_relation → dedekind_model_condition_3 → analytic_growth_condition_3
def local_section_continuity_condition : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : siegel_uniformization_1 g m) (v1 : invariant_forms_submodule g) (C : LocalSiegelChart U v1) (α : ℂ → invariant_forms_submodule g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) (X : AnalyticLocalSection C α ρ a),
    matrix_analytic_on ℂ X.c X.D ∧ (∀ w ∈ X.D, (X.c w).det ≠ 0) ∧ (∀ u ∈ X.Δ, X.c (a u) = 1) ∧
    (∀ i p q, analytic_on_domain X.D fun w => exists_integral_adjoint_separator X.c i w p q) ∧ ∀ w ∈ X.D, ∀ i, fderiv ℂ X.s w (Pi.single i 1) = 0 →
      exists_integral_adjoint_separator X.c i w = matrix_directional_derivative ℂ X.exists_congruent_lift_of_small_coordinates w (Pi.single i 1) * (X.exists_congruent_lift_of_small_coordinates w)⁻¹
def analytic_local_condition : Prop := dedekind_valuation_condition_1 → matrix_inv_and_det_derivative_formulas → is_compatible_lie_extension → polynomial_relation_on_analytic_image → analytic_coordinates_of_polynomial_relation → dedekind_model_condition_3 → local_section_continuity_condition
end SiegelGeometry.holds_for_admissible_forms
