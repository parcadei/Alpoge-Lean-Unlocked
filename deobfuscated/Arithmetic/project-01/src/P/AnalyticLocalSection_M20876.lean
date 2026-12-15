import P.AnalyticCriterionOfFieldTower_M84265
import P.RationalCoefficientBound_M17385
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.holds_after_finite_extension
open Matrix Complex Filter Topology Metric SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms

structure TranslatedThresholdFamily where
  κ : Type
  n : Type
  Γ : Type
  [h_arg_13017 : Fintype κ]
  [h_loc_9719 : DecidableEq κ]
  [fn : Fintype n]
  [exi_145 : DecidableEq n]
  [transfer_invariant_valuation_predicate : Group Γ]
  X : Set (κ → ℂ)
  a : Γ → (κ → ℂ) → κ → ℂ
  ρ : Γ →* Matrix n n ℤ
  LocalConjugateCompatibility : Matrix n n (MvPolynomial κ ℂ)
  IsTerm : Matrix n n (MvPolynomial κ ℂ)
  E : Matrix n n ℂ
  op : IsOpen X
  law : ∀ v ∈ X, a 1 v = v ∧ ∀ γ, a γ v ∈ X ∧ AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)
  inv : IsTerm * LocalConjugateCompatibility = 1 ∧ E * E = E
attribute [instance] TranslatedThresholdFamily.h_arg_13017 TranslatedThresholdFamily.h_loc_9719 TranslatedThresholdFamily.fn TranslatedThresholdFamily.exi_145 TranslatedThresholdFamily.transfer_invariant_valuation_predicate
abbrev right_index_finset (g : TranslatedThresholdFamily) := g.κ
abbrev coordinate_linear_map_2 (g : TranslatedThresholdFamily) := g.n
abbrev GermExpressionBound (g : TranslatedThresholdFamily) := g.Γ
abbrev invariant_forms_submodule (g : TranslatedThresholdFamily) := right_index_finset g → ℂ
abbrev upper_half_plane_relation (g : TranslatedThresholdFamily) (R : Type) := Matrix (coordinate_linear_map_2 g) (coordinate_linear_map_2 g) R
variable {g : TranslatedThresholdFamily}
open Classical in
def act_on_analytic_coordinates (γ : GermExpressionBound g) (v : invariant_forms_submodule g) : invariant_forms_submodule g := if v ∈ g.X then g.a γ v else v
theorem act_on_analytic_coordinates_eq (γ : GermExpressionBound g) {v : invariant_forms_submodule g} (h : v ∈ g.X) : act_on_analytic_coordinates γ v = g.a γ v := if_pos h
def projective_chart_valuation_estimate (_ : GermExpressionBound g) (v : invariant_forms_submodule g) : Prop := v ∈ g.X
def integral_matrix_over_ring (R : Type) [CommRing R] (γ : GermExpressionBound g) : upper_half_plane_relation g R := (g.ρ γ).map (Int.cast : ℤ → R)
def period_relation_action (R : Type) [CommRing R] (γ : GermExpressionBound g) (b : upper_half_plane_relation g R) : upper_half_plane_relation g R := integral_matrix_over_ring R γ * b * integral_matrix_over_ring R γ⁻¹
def complex_period_condition (v : invariant_forms_submodule g) (y : upper_half_plane_relation g ℂ) : Prop := (1 - g.E) * g.IsTerm.map (MvPolynomial.eval v) * y * g.E = 0
def ev (v : invariant_forms_submodule g) (a : upper_half_plane_relation g ℂ) : upper_half_plane_relation g ℂ :=
  (1 - g.E) * g.IsTerm.map (MvPolynomial.eval v) * a * g.LocalConjugateCompatibility.map (MvPolynomial.eval v) * g.E
def analytic_coordinate_action_laws : Prop := ∀ (g : TranslatedThresholdFamily) (v : invariant_forms_submodule g), act_on_analytic_coordinates 1 v = v ∧ ∀ γ : GermExpressionBound g, projective_chart_valuation_estimate γ v → AnalyticAt ℂ (act_on_analytic_coordinates γ) v ∧ True ∧ True ∧
  ∀ γ' : GermExpressionBound g, projective_chart_valuation_estimate γ' (act_on_analytic_coordinates γ v) ∧ act_on_analytic_coordinates (γ' * γ) v = act_on_analytic_coordinates γ' (act_on_analytic_coordinates γ v)
theorem analytic_criterion : analytic_coordinate_action_laws := fun g v => ⟨by
  by_cases h : v ∈ g.X
  exacts [(act_on_analytic_coordinates_eq 1 h).trans (g.law v h).1, if_neg h], fun γ h => by
  obtain ⟨h1, h2, h3⟩ := (g.law v h).2 γ
  exact ⟨h2.congr ((g.op.eventually_mem h).mono fun _ hy => (act_on_analytic_coordinates_eq γ hy).symm), trivial, trivial,
    fun δ => by rw [act_on_analytic_coordinates_eq γ h, act_on_analytic_coordinates_eq _ h, act_on_analytic_coordinates_eq δ h1]; exact ⟨h1, h3 δ⟩⟩⟩
structure siegel_uniformization_1 (g : TranslatedThresholdFamily) (m : Type) [Fintype m] where
  Γ : Subgroup (GermExpressionBound g)
  Ω : Set (invariant_forms_submodule g)
  x : invariant_forms_submodule g → m → ℂ
  isOpen : IsOpen Ω
  valuation_compatibility_holds_2 : ∀ γ ∈ Γ, ∀ v ∈ Ω, projective_chart_valuation_estimate γ v
  der_100 : ∀ γ ∈ Γ, ∀ v ∈ Ω, act_on_analytic_coordinates γ v ∈ Ω ∧ x (act_on_analytic_coordinates γ v) = x v
  ana_103 : AnalyticOnNhd ℂ x Ω
  scalar_eq_zero_of_tangent_relation : ∀ v ∈ Ω, ∃ f : right_index_finset g → m, Function.Injective (fderiv ℂ (fun y p => x y (f p)) v)
  proper : ∀ K : Set (m → ℂ), IsCompact K → ∃ K' ⊆ Ω, IsCompact K' ∧
    ∀ v ∈ Ω, x v ∈ K → ∃ γ ∈ Γ, act_on_analytic_coordinates γ v ∈ K'
structure LocalSiegelChart {m : Type} [Fintype m] (U : siegel_uniformization_1 g m) (v1 : invariant_forms_submodule g) where
  extended_automorphy_subgroup : invariant_forms_submodule g → upper_half_plane_relation g ℂ
  μ : invariant_forms_submodule g → ℂ
  f : right_index_finset g → m
  W : Set (invariant_forms_submodule g)
  B : right_index_finset g → invariant_forms_submodule g → upper_half_plane_relation g ℂ
  analytic_domain : matrix_analytic_on ℂ extended_automorphy_subgroup U.Ω
  modular_action_equivariance : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ κ : ℂ, κ ≠ 0 ∧ extended_automorphy_subgroup (act_on_analytic_coordinates γ v) = κ • (integral_matrix_over_ring ℂ γ * extended_automorphy_subgroup v)
  flag : ∀ v ∈ U.Ω, complex_period_condition v (extended_automorphy_subgroup v)
  isOpen : IsOpen W
  mem : v1 ∈ W
  sub : W ⊆ U.Ω
  exists_chart_for_parameter_fiber : ∀ v ∈ W, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)
  analytic_on_nhd : AnalyticOnNhd ℂ μ W
  ne : ∀ v ∈ W, μ v ≠ 0 ∧ (extended_automorphy_subgroup v).det ≠ 0
  analytic_matrix_family : ∀ k, matrix_analytic_on ℂ (B k) W
  conn : ∀ v ∈ W, ∀ w, matrix_directional_derivative ℂ (fun y => (μ y)⁻¹ • extended_automorphy_subgroup y) v w =
    ((μ v)⁻¹ • extended_automorphy_subgroup v) * ∑ k, fderiv ℂ (fun y => U.x y (f k)) v w • B k v
  exists_polynomial_relation_of_etale : ∀ j, has_polynomial_relation_on W (fun v p => U.x v (f p)) (fun v => U.x v j)
  entry_polynomial_condition : ∀ k i j, has_polynomial_relation_on W (fun v p => U.x v (f p)) (fun v => B k v i j)
abbrev EquivariantFiltrationFamily (g : TranslatedThresholdFamily) (e : Type) := invariant_forms_submodule g × (e → ℂ)
abbrev conjugate_point_condition (g : TranslatedThresholdFamily) (d e : Type) := (d → ℂ) × EquivariantFiltrationFamily g e
def exists_rational_matrix_polynomials {e : Type} (γ : GermExpressionBound g) (q : EquivariantFiltrationFamily g e) : EquivariantFiltrationFamily g e := (act_on_analytic_coordinates γ q.1, q.2)
section
variable {G : TranslatedThresholdFamily} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
def Com_101 (U : siegel_uniformization_1 g m) (Q : BlockNormalFormConditions d (m ⊕ e)) (w : d → ℂ) (q : EquivariantFiltrationFamily g e) : Prop :=
  MvPolynomial.eval w Q.h ≠ 0 ∧ q.1 ∈ U.Ω ∧ ∀ j, residue_weighted_subobject (Q.P j) w (Sum.elim (U.x q.1) q.2 j) = 0
def local_trivialization_of_constant_fibers (U : siegel_uniformization_1 g m) (Q : BlockNormalFormConditions d (m ⊕ e)) : Set (conjugate_point_condition g d e) :=
  {p | ∃ σ : (d → ℂ) → EquivariantFiltrationFamily g e, AnalyticAt ℂ σ p.1 ∧ σ p.1 = p.2 ∧ ∀ᶠ w in 𝓝 p.1, Com_101 U Q w (σ w)}
structure InvariantPrincipalOpenData (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)) : Prop where
  ne : h ≠ 0
  mem : ∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0 ∧ ∀ γ ∈ Γ, projective_chart_valuation_estimate γ p.2.1
  der_100 : ∀ γ ∈ Γ, ∀ p ∈ S, (p.1, exists_rational_matrix_polynomials γ p.2) ∈ S
  loc : ∀ wei_121, MvPolynomial.eval wei_121 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → EquivariantFiltrationFamily g e), 𝓑.Finite ∧
    (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (Metric.ball wei_121 r) ∧ ∀ w ∈ Metric.ball wei_121 r, (w, σ w) ∈ S) ∧
    ∀ p ∈ S, p.1 ∈ Metric.ball wei_121 r → ∃ γ ∈ Γ, ∃ σ ∈ 𝓑, p.2 = exists_rational_matrix_polynomials γ (σ p.1)
  inj : ∀ p ∈ S, ∃ W ∈ 𝓝 p, Set.InjOn Prod.fst (S ∩ W)
def differential_terms (U : siegel_uniformization_1 G m) (β : ℂ → invariant_forms_submodule G) : Prop := AnalyticOnNhd ℂ β matrix_point_compatibility ∧ Set.MapsTo β matrix_point_compatibility U.Ω ∧
  ∃ C : ℝ, ∀ u ∈ matrix_point_compatibility, ‖U.x (β u)‖ ≤ C * Real.exp (C * u.im)
def SublatticeShiftAndTailConditions (U : siegel_uniformization_1 G m) (φ : invariant_forms_submodule G → ℂ) : Prop := ∀ β, differential_terms U β → entire_function_condition fun u => φ (β u)
def uniformization_ideal_condition (U : siegel_uniformization_1 G m) (P : Ideal (MvPolynomial m ℂ)) : Prop := P.IsPrime ∧ MvPolynomial.zeroLocus ℂ P = U.x '' U.Ω
def FilteredValuationUnit (U : siegel_uniformization_1 G m) : Prop := ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = act_on_analytic_coordinates γ v
end
structure Lift {G : TranslatedThresholdFamily} {d e : Type} [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G d e))
    (β : ℂ → conjugate_point_condition G d e) : Prop where
  ana_103 : AnalyticOnNhd ℂ β matrix_point_compatibility
  mem : ∀ u ∈ matrix_point_compatibility, β u ∈ S
  inertia_action_of_finite_order : ∃ C : ℝ, ∀ u ∈ matrix_point_compatibility, ‖(β u).1‖ ≤ C * Real.exp (C * u.im) ∧
    ‖MvPolynomial.eval (β u).1 h‖⁻¹ ≤ C * Real.exp (C * u.im)
section
variable {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : siegel_uniformization_1 g m} {v1 : invariant_forms_submodule g}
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
def weierstrass_arithmetic_condition_12 : Prop := ∀ (g : TranslatedThresholdFamily) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : siegel_uniformization_1 g m)
  (Q : BlockNormalFormConditions d (m ⊕ e)) (wei_121 : d → ℂ) (q0 : EquivariantFiltrationFamily g e), Com_101 U Q wei_121 q0 → ∃ σ : (d → ℂ) → EquivariantFiltrationFamily g e,
    AnalyticAt ℂ σ wei_121 ∧ σ wei_121 = q0 ∧ ∀ᶠ p in 𝓝 (wei_121, q0), Com_101 U Q p.1 p.2 → p.2 = σ p.1
def weierstrass_of_torsion_and_differential : Prop := uniformized_torsion_subgroup → analytic_local_inverse_criterion → weierstrass_arithmetic_condition_12
def analytic_continuity_condition_7 : Prop := ∀ (g : TranslatedThresholdFamily) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : siegel_uniformization_1 g m)
  (Q : BlockNormalFormConditions d (m ⊕ e)) (wei_121 : d → ℂ), MvPolynomial.eval wei_121 Q.h ≠ 0 → ∃ K : Set (EquivariantFiltrationFamily g e), IsCompact K ∧
    (∀ q ∈ K, q.1 ∈ U.Ω) ∧ ∀ᶠ w in 𝓝 wei_121, ∀ q, Com_101 U Q w q → ∃ γ ∈ U.Γ, exists_rational_matrix_polynomials γ q ∈ K
def local_section_analytic_continuity_condition : Prop := ∀ (g : TranslatedThresholdFamily) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : siegel_uniformization_1 g m)
  (Q : BlockNormalFormConditions d (m ⊕ e)) (wei_121 : d → ℂ), MvPolynomial.eval wei_121 Q.h ≠ 0 → ∃ r > 0,
    ∃ 𝓑 : Set (((d → ℂ) → EquivariantFiltrationFamily g e) × Set (EquivariantFiltrationFamily g e)), 𝓑.Finite ∧
      (∀ w ∈ ball wei_121 r, MvPolynomial.eval w Q.h ≠ 0) ∧
      (∀ b ∈ 𝓑, AnalyticOnNhd ℂ b.1 (ball wei_121 r) ∧ IsOpen b.2 ∧
        ∀ w ∈ ball wei_121 r, (b.1 w).1 ∈ U.Ω ∧ ∀ q ∈ b.2, Com_101 U Q w q → q = b.1 w) ∧
      ∀ w ∈ ball wei_121 r, ∀ q, Com_101 U Q w q → ∃ γ ∈ U.Γ, ∃ b ∈ 𝓑, exists_rational_matrix_polynomials γ q ∈ b.2
def continuous_parameter_condition : Prop := weierstrass_arithmetic_condition_12 → analytic_continuity_condition_7 → local_section_analytic_continuity_condition
def exists_dvd_of_box_dimension : Prop := ∀ (g : TranslatedThresholdFamily) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : siegel_uniformization_1 g m)
  (Q : BlockNormalFormConditions d (m ⊕ e)), InvariantPrincipalOpenData Q.h (local_trivialization_of_constant_fibers U Q) U.Γ
def analytic_weight_condition : Prop := analytic_coordinate_action_laws → weierstrass_arithmetic_condition_12 → local_section_analytic_continuity_condition → exists_dvd_of_box_dimension
def automorphic_period_and_dual_lattice_laws : Prop := ∀ (g : TranslatedThresholdFamily) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → ∀ p ∈ S,
    ∃ h_loc_13824 ≤ Γ, InvariantPrincipalOpenData h (connectedComponentIn S p) h_loc_13824
def differential_extension_of_lie_comparison : Prop := analytic_coordinate_action_laws → automorphic_period_and_dual_lattice_laws
def differential_extension_condition_2 : Prop := ∀ (g : TranslatedThresholdFamily) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → S.Nonempty →
    ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S
def differential_extension_of_torsion : Prop := analytic_differential_hypothesis → differential_extension_condition_2
def differential_subfield_condition : Prop := ∀ (g : TranslatedThresholdFamily) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → IsPreconnected S → ∀ F : conjugate_point_condition g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℝ F p) →
    (∃ wei_121 σ, ContinuousAt σ wei_121 ∧ ∀ᶠ w in 𝓝 wei_121, (w, σ w) ∈ S ∧ F (w, σ w) = 0) → ∀ p ∈ S, F p = 0
def differential_subfield_of_analytic_continuity : Prop := analytic_coordinate_action_laws → differential_subfield_condition
def analytic_continuity_condition_33 : Prop := ∀ (g : TranslatedThresholdFamily) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ →
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def analytic_continuity_transfer : Prop := analytic_coordinate_action_laws → analytic_continuity_condition_33
def analytic_extension_condition_41 : Prop := ∀ (g : TranslatedThresholdFamily) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f matrix_point_compatibility →
    (∀ u ∈ matrix_point_compatibility, MvPolynomial.eval (f u) h ≠ 0) → ∀ u0 ∈ matrix_point_compatibility, ∀ q, (f u0, q) ∈ S →
      ∃ β : ℂ → EquivariantFiltrationFamily g e, AnalyticOnNhd ℂ β matrix_point_compatibility ∧ β u0 = q ∧ ∀ u ∈ matrix_point_compatibility, (f u, β u) ∈ S
def analytic_extension_of_continuity_conditions : Prop := analytic_coordinate_action_laws → analytic_continuity_condition_33 → analytic_extension_condition_41
def analytic_continuation_condition_13 : Prop := ∀ (g : TranslatedThresholdFamily) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → IsPreconnected S → ∀ F F' : conjugate_point_condition g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p ∧ F p * F' p = 0) → (∀ p ∈ S, F p = 0) ∨ ∀ p ∈ S, F' p = 0
def analytic_continuation_of_differential_subfield : Prop := differential_subfield_condition → analytic_continuation_condition_13
def binary_cubic_value_1 : Prop := ∀ (g : TranslatedThresholdFamily) (m d : Type) [Fintype m] [Fintype d] (U : siegel_uniformization_1 g m) (Q : BlockNormalFormConditions d (m ⊕ Empty))
  (Z : Set (m → ℂ)) (i : d → m), IsClosed Z → Z ⊆ U.x '' U.Ω →
    (∀ z ∈ Z, ∀ j, residue_weighted_subobject (Q.P (.inl j)) (z ∘ i) (z j) = 0) →
    (∀ w, MvPolynomial.eval w Q.h ≠ 0 → ∃ z ∈ Z, z ∘ i = w) →
    ∃ (wei_121 : d → ℂ) (σ : (d → ℂ) → EquivariantFiltrationFamily g Empty), AnalyticAt ℂ σ wei_121 ∧
      ∀ᶠ w in 𝓝 wei_121, Com_101 U Q w (σ w) ∧ U.x (σ w).1 ∈ Z ∧ U.x (σ w).1 ∘ i = w
def analytic_parameter_condition : Prop := analytic_differential_hypothesis → local_section_analytic_continuity_condition → binary_cubic_value_1
def dedekind_weierstrass_of_integrality : Prop := ∀ (g : TranslatedThresholdFamily) (m : Type) [Fintype m] (U : siegel_uniformization_1 g m) (n : ℕ) (P : Ideal (MvPolynomial m ℂ))
  (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ) (S : Set (conjugate_point_condition g (Fin n) Empty)) (Γ : Subgroup (GermExpressionBound g)), P.IsPrime →
    analytic_coordinates_on (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, has_polynomial_relation_on (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) → Γ ≤ U.Γ → InvariantPrincipalOpenData h S Γ → S.Nonempty →
    (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) →
    ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def analytic_family_continuity_condition : Prop := SiegelGeometry.zilber_pink_height_bound_1 → joint_observable_filtration → dedekind_weierstrass_of_integrality
def analytic_continuity_condition_12 : Prop := ∀ (G : TranslatedThresholdFamily) (m : Type) [Fintype m] (U : siegel_uniformization_1 G m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (Q : BlockNormalFormConditions (Fin n) (m ⊕ Empty))
    (S : Set (conjugate_point_condition G (Fin n) Empty)) (Γ : Subgroup (GermExpressionBound G)), Γ ≤ U.Γ ∧ InvariantPrincipalOpenData Q.h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, Com_101 U Q p.1 p.2 ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) Q.h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def differential_and_entire_terms_of_lift : Prop := analytic_comparison_property → symplectic_action_continuity_condition → exists_dvd_of_box_dimension → automorphic_period_and_dual_lattice_laws → differential_subfield_condition → constraint_indicator_product → binary_cubic_value_1 → dedekind_weierstrass_of_integrality → analytic_continuity_condition_12
def exists_local_siegel_curve_relations : Prop := ∀ (g : TranslatedThresholdFamily) (m : Type) [Fintype m] (U : siegel_uniformization_1 g m) (α : ℂ → invariant_forms_submodule g) (C : LocalSiegelChart U (α 0)),
  AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) →
    ∃ (s : Finset (right_index_finset g ⊕ right_index_finset g)) (t : Finset (coordinate_linear_map_2 g × coordinate_linear_map_2 g)) (ρ : ℝ) (a : ℂ → s ⊕ t → ℂ), FermionicVacuumRelations C α ρ a ∧
      complex_family_condition_1 0 fun u (i : s) => Sum.elim (α u) (fun p => U.x (α u) (C.f p)) i.1
def analytic_continuity_of_extension_comparison : Prop := exists_symplectic_action_with_shift → polynomial_relation_on_analytic_image → analytic_coordinates_of_polynomial_relation → analytic_comparison_property → exists_local_siegel_curve_relations
def local_period_chart_of_vacuum_relations : Prop := ∀ (g : TranslatedThresholdFamily) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : siegel_uniformization_1 g m) (v1 : invariant_forms_submodule g)
  (C : LocalSiegelChart U v1) (α : ℂ → invariant_forms_submodule g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), FermionicVacuumRelations C α ρ a → Nonempty (LocalPeriodChart C α ρ a)
def analytic_continuation_of_torsion_and_action : Prop := uniformized_torsion_subgroup → exists_symplectic_action_with_shift → symplectic_action_continuity_condition → local_period_chart_of_vacuum_relations
def analytic_section_of_local_period_chart : Prop := ∀ (g : TranslatedThresholdFamily) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : siegel_uniformization_1 g m) (v1 : invariant_forms_submodule g)
  (C : LocalSiegelChart U v1) (α : ℂ → invariant_forms_submodule g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), FermionicVacuumRelations C α ρ a → LocalPeriodChart C α ρ a → Nonempty (AnalyticLocalSection C α ρ a)
def analytic_continuity_of_valuation_and_differential : Prop := dedekind_valuation_condition_1 → analytic_local_inverse_criterion → analytic_section_of_local_period_chart
def analytic_growth_condition_3 : Prop := ∀ (g : TranslatedThresholdFamily) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : siegel_uniformization_1 g m) (v1 : invariant_forms_submodule g)
  (C : LocalSiegelChart U v1) (α : ℂ → invariant_forms_submodule g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), FermionicVacuumRelations C α ρ a → ∀ X : AnalyticLocalSection C α ρ a, ∀ w ∈ X.D,
    U.x (X.s w) = X.ξ w ∧ complex_period_condition (X.σ w) (X.exists_congruent_lift_of_small_coordinates w) ∧
    ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ X.σ w z = 0 ∧ fderiv ℂ X.s w z = 0
def analytic_growth_of_lie_extension : Prop := is_compatible_lie_extension → exists_symplectic_action_with_shift → polynomial_relation_on_analytic_image → analytic_coordinates_of_polynomial_relation → dedekind_model_condition_3 → analytic_growth_condition_3
def local_section_continuity_condition : Prop := ∀ (g : TranslatedThresholdFamily) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : siegel_uniformization_1 g m) (v1 : invariant_forms_submodule g) (C : LocalSiegelChart U v1) (α : ℂ → invariant_forms_submodule g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) (X : AnalyticLocalSection C α ρ a),
    matrix_analytic_on ℂ X.c X.D ∧ (∀ w ∈ X.D, (X.c w).det ≠ 0) ∧ (∀ u ∈ X.Δ, X.c (a u) = 1) ∧
    (∀ i p q, analytic_on_domain X.D fun w => exists_integral_adjoint_separator X.c i w p q) ∧ ∀ w ∈ X.D, ∀ i, fderiv ℂ X.s w (Pi.single i 1) = 0 →
      exists_integral_adjoint_separator X.c i w = matrix_directional_derivative ℂ X.exists_congruent_lift_of_small_coordinates w (Pi.single i 1) * (X.exists_congruent_lift_of_small_coordinates w)⁻¹
def analytic_local_condition : Prop := dedekind_valuation_condition_1 → matrix_inv_and_det_derivative_formulas → is_compatible_lie_extension → polynomial_relation_on_analytic_image → analytic_coordinates_of_polynomial_relation → dedekind_model_condition_3 → local_section_continuity_condition
def restricted_power_series_error_bound : Prop := ∀ (g : TranslatedThresholdFamily) (d : Type) [Fintype d] (exists_congruent_lift_of_small_coordinates : (d → ℂ) → upper_half_plane_relation g ℂ) (σ : (d → ℂ) → invariant_forms_submodule g) (w z : d → ℂ),
  matrix_analytic_on ℂ exists_congruent_lift_of_small_coordinates {w} → AnalyticAt ℂ σ w → (∀ᶠ y in 𝓝 w, complex_period_condition (σ y) (exists_congruent_lift_of_small_coordinates y)) →
    (exists_congruent_lift_of_small_coordinates w).det ≠ 0 → fderiv ℂ σ w z = 0 → ev (σ w) (matrix_directional_derivative ℂ exists_congruent_lift_of_small_coordinates w z * (exists_congruent_lift_of_small_coordinates w)⁻¹) = 0
def local_analyticity_condition : Prop := dedekind_valuation_condition_1 → restricted_power_series_error_bound
def analytic_polynomial_hypothesis_7 : Prop := ∀ (g : TranslatedThresholdFamily) (d1 d2 : Type) [Fintype d1] [Fintype d2] (τ : invariant_forms_submodule g) (ω : d1 ⊕ d2 → upper_half_plane_relation g ℂ)
  (t : d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → ∑ i, t i • ω i = 0 → (∃ i, t (.inl i) ≠ 0) →
    ∃ E : Submodule ℂ (upper_half_plane_relation g ℂ), Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E
def adjoint_mem_and_neg_eigenvalue : Prop := ∀ (g : TranslatedThresholdFamily) (m d : Type) [Fintype m] [Fintype d] (U : siegel_uniformization_1 g m) (v1 : invariant_forms_submodule g) (C : LocalSiegelChart U v1)
  (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d (coordinate_linear_map_2 g × coordinate_linear_map_2 g))) (Γ : Subgroup (GermExpressionBound g)) (𝔥 : Submodule ℂ (upper_half_plane_relation g ℂ))
  (s : (d → ℂ) → invariant_forms_submodule g) (exists_congruent_lift_of_small_coordinates : (d → ℂ) → upper_half_plane_relation g ℂ) (wei_121 : d → ℂ), InvariantPrincipalOpenData h S Γ → IsPreconnected S → Γ ≤ U.Γ →
    (∀ p ∈ S, p.2.1 ∈ U.Ω) → ContinuousAt s wei_121 → matrix_analytic_on ℂ exists_congruent_lift_of_small_coordinates {wei_121} → exists_congruent_lift_of_small_coordinates wei_121 = C.G (s wei_121) →
    (∀ᶠ w in 𝓝 wei_121, (w, s w, fun e : coordinate_linear_map_2 g × coordinate_linear_map_2 g => exists_congruent_lift_of_small_coordinates w e.1 e.2) ∈ S ∧ s w ∈ C.W ∧ exists_congruent_lift_of_small_coordinates w * (C.G (s w))⁻¹ ∈ HeightAxioms 𝔥) →
    ∀ γ ∈ Γ, matrix_subspace_map_condition 𝔥 (period_relation_action ℂ γ)
def adjoint_eigenvalue_of_geometry : Prop := dedekind_valuation_condition_1 → differential_subfield_condition → adjoint_mem_and_neg_eigenvalue
def bounded_hypersurface_condition_2 : Prop := ∀ (g : TranslatedThresholdFamily) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1]
  [DecidableEq d2] (U : siegel_uniformization_1 g m) (v1 : invariant_forms_submodule g) (C : LocalSiegelChart U v1) (α : ℂ → invariant_forms_submodule g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ),
    FermionicVacuumRelations C α ρ a → ∀ X : AnalyticLocalSection C α ρ a, ∃ mem_subfield_of_algebraic_sequence ∈ X.Δ, ∃ (S : Set (conjugate_point_condition g (d1 ⊕ d2) (coordinate_linear_map_2 g × coordinate_linear_map_2 g)))
      (Γ : Subgroup (GermExpressionBound g)) (𝔥 : Submodule ℂ (upper_half_plane_relation g ℂ)) (E : Submodule ℂ (upper_half_plane_relation g ℂ)),
      Γ ≤ U.Γ ∧ InvariantPrincipalOpenData X.Q.h S Γ ∧ IsConnected S ∧ (∀ p ∈ S, p.2.1 ∈ U.Ω) ∧
      (∀ w ∈ X.D, (w, X.s w, fun e : coordinate_linear_map_2 g × coordinate_linear_map_2 g => X.exists_congruent_lift_of_small_coordinates w e.1 e.2) ∈ S ∧ ∀ j, exists_integral_adjoint_separator X.c j w ∈ 𝔥) ∧
      𝔥 = Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator X.c i (a mem_subfield_of_algebraic_sequence)) ∧ is_matrix_lie_algebra 𝔥 ∧ (∀ γ ∈ Γ, matrix_subspace_map_condition 𝔥 (period_relation_action ℂ γ)) ∧
      Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧ ∀ b ∈ 𝔥, ev (α mem_subfield_of_algebraic_sequence) b ∈ E
def arithmetic_polynomial_hypothesis_2 : Prop := exists_dvd_of_box_dimension → automorphic_period_and_dual_lattice_laws → analytic_growth_condition_3 → local_section_continuity_condition → vector_submodule_of_matrix → differential_field_condition_11 → restricted_power_series_error_bound → analytic_polynomial_hypothesis_7 → adjoint_mem_and_neg_eigenvalue → bounded_hypersurface_condition_2
def rational_coefficient_differential_condition : Prop := ∀ (G : TranslatedThresholdFamily) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G d e))
  (Γ : Subgroup (GermExpressionBound G)), InvariantPrincipalOpenData h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f matrix_point_compatibility →
    (∀ u ∈ matrix_point_compatibility, MvPolynomial.eval (f u) h ≠ 0) → ∃ 𝓑 : Set (ℂ → EquivariantFiltrationFamily G e), 𝓑.Finite ∧
      (∀ β ∈ 𝓑, AnalyticOnNhd ℂ β matrix_point_compatibility ∧ ∀ u ∈ matrix_point_compatibility, (f u, β u) ∈ S) ∧
      ∀ u ∈ matrix_point_compatibility, ∀ q, (f u, q) ∈ S → ∃ γ ∈ Γ, ∃ β ∈ 𝓑, q = exists_rational_matrix_polynomials γ (β u)
def differential_of_continuity_and_extension : Prop := analytic_coordinate_action_laws → analytic_extension_condition_41 → rational_coefficient_differential_condition
def analytic_derivative_hypothesis_1 : Prop := ∀ (G : TranslatedThresholdFamily) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G d e))
  (Γ : Subgroup (GermExpressionBound G)), InvariantPrincipalOpenData h S Γ → IsPreconnected S → ∀ φ : conjugate_point_condition G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, φ (p.1, exists_rational_matrix_polynomials γ p.2) = φ p) →
    (∀ (β : ℂ → conjugate_point_condition G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → 0 ≤ etale_solution_det (fun t => φ (β t)) u) →
    (∀ β, Lift h S β → analytic_weight_condition_3 fun u => φ (β u)) → ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def derivative_hypothesis_of_differential_conditions : Prop := differential_extension_condition_2 → differential_subfield_condition → projective_image_homogenization_principle → rational_coefficient_differential_condition → analytic_derivative_hypothesis_1
def differential_and_entire_of_lift : Prop := ∀ (G : TranslatedThresholdFamily) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G d e))
  (Γ : Subgroup (GermExpressionBound G)), InvariantPrincipalOpenData h S Γ → IsPreconnected S → ∀ φ : conjugate_point_condition G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ β : ℂ → conjugate_point_condition G d e, AnalyticAt ℂ β 0 → (∀ᶠ t in 𝓝 0, β t ∈ S) → fderiv ℝ (fun t => φ (β t)) 0 1 = 0) →
    ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def analytic_continuity_of_differential_subfield : Prop := differential_subfield_condition → differential_and_entire_of_lift
def continuous_differential_condition : Prop := ∀ (G : TranslatedThresholdFamily) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : siegel_uniformization_1 G m) (Q : BlockNormalFormConditions d (m ⊕ e))
  (S : Set (conjugate_point_condition G d e)) β, (∀ p ∈ S, Com_101 U Q p.1 p.2) → Lift Q.h S β →
    differential_terms U (fun u => (β u).2.1) ∧ ∀ j, entire_function_condition fun u => (β u).2.2 j

end finite_scale_index.holds_after_finite_extension
