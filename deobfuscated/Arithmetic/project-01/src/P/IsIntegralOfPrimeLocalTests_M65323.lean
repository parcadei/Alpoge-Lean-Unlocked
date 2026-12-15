import Mathlib
import P.WittCoordinateLift_M04243

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev coordinate_linear_map_2 (g : ℕ) := Fin g ⊕ Fin g
abbrev right_index_finset (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}
abbrev invariant_forms_submodule (g : ℕ) := right_index_finset g → ℂ
def sym (v : invariant_forms_submodule g) : WittCoordinateLift g :=
  of fun i j => if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩
def scalar_tower_polynomial_comparison (τ : WittCoordinateLift g) : invariant_forms_submodule g := fun p => τ p.1.1 p.1.2
def weight_submonoid (g : ℕ) : Set (invariant_forms_submodule g) := {v | sym v ∈ exi_130 g}
def act_on_analytic_coordinates (γ : GermExpressionBound g) (v : invariant_forms_submodule g) : invariant_forms_submodule g := scalar_tower_polynomial_comparison (arithmeticAction_1 γ.1 (sym v))
def coordinate_relation_set (τ : WittCoordinateLift g) : upper_half_plane_relation g ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))
def lift_paired_indices (v : invariant_forms_submodule g) : upper_half_plane_relation g ℝ := coordinate_relation_set (sym v)
def upper_half_plane_condition_1 {R : Type} [CommRing R] (a : upper_half_plane_relation g R) : Prop :=
  aᵀ * Matrix.J (Fin g) R + Matrix.J (Fin g) R * a = 0
def integral_matrix_over_ring (R : Type) [CommRing R] (γ : GermExpressionBound g) : upper_half_plane_relation g R := γ.1.map (Int.cast : ℤ → R)
def period_relation_action (R : Type) [CommRing R] (γ : GermExpressionBound g) (b : upper_half_plane_relation g R) : upper_half_plane_relation g R := integral_matrix_over_ring R γ * b * integral_matrix_over_ring R γ⁻¹
def pp (J : upper_half_plane_relation g ℝ) : Submodule ℝ (upper_half_plane_relation g ℝ) :=
  LinearMap.ker (LinearMap.mulRight ℝ J + LinearMap.mulLeft ℝ J)
def ev (τ : WittCoordinateLift g) (a : upper_half_plane_relation g ℂ) : WittCoordinateLift g := fromCols (1 : WittCoordinateLift g) (-τ) * a * fromRows τ (1 : WittCoordinateLift g)
def upper_half_plane_condition (J : upper_half_plane_relation g ℝ) : Prop :=
  J * J = -1 ∧ upper_half_plane_condition_1 J ∧ (-(Matrix.J (Fin g) ℝ * J)).PosDef
def RelatedMatrixImages (J : upper_half_plane_relation g ℝ) (U : Submodule ℝ (upper_half_plane_relation g ℝ)) : Prop := ∀ a ∈ U, J * a - a * J ∈ U
def exists_uniform_witnesses {R n : Type} [CommRing R] [Fintype n] (U : Set (Matrix n n R)) : Submodule R (Matrix n n R) :=
  Submodule.span R {c | ∃ a ∈ U, ∃ b ∈ U, c = a * b - b * a}
def germ_subgroup_condition_1 (R : Type) [Field R] [CharZero R] (Γ : Subgroup (GermExpressionBound g)) (a : upper_half_plane_relation g ℚ) : Prop :=
  ∃ (s : Finset (GermExpressionBound g)) (c : GermExpressionBound g → ℚ), (∀ γ ∈ s, γ ∈ Γ) ∧ ∀ b : upper_half_plane_relation g R,
    a.map (Rat.cast : ℚ → R) * b - b * a.map (Rat.cast : ℚ → R) = ∑ γ ∈ s, (c γ : R) • (period_relation_action R γ b - b)

section
variable (𝕜 : Type) [RCLike 𝕜] {E m n : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
def matrix_analytic_on (f : E → Matrix m n 𝕜) (s : Set E) : Prop := ∀ i j, AnalyticOnNhd 𝕜 (fun x => f x i j) s
def matrix_directional_derivative (f : E → Matrix m n 𝕜) (x v : E) : Matrix m n 𝕜 := of fun i j => fderiv 𝕜 (fun y => f y i j) x v
end
def etale_solution_det (f : ℂ → ℝ) (u : ℂ) : ℝ :=
  fderiv ℝ (fun z => fderiv ℝ f z 1) u 1 + fderiv ℝ (fun z => fderiv ℝ f z I) u I
def matrix_point_compatibility : Set ℂ := {u | 0 < u.im}
def exists_integral_lift_of_integer (u : ℂ) : ℝ := ‖u + I‖ ^ 2 / u.im

def blo_100 {p : Type} (Hp : p → p → MvPolynomial (coordinate_linear_map_2 g × coordinate_linear_map_2 g) ℝ) (J : upper_half_plane_relation g ℝ) : Matrix p p ℝ :=
  of fun i j => MvPolynomial.eval (fun e => J e.1 e.2) (Hp i j)
structure PolynomialMatrixRepresentation (g : ℕ) (p : Type) [Fintype p] [DecidableEq p] where
  ρ : GermExpressionBound g →* Matrix p p ℤ
  mal_100 : upper_half_plane_relation g ℝ →ₗ[ℝ] Matrix p p ℝ
  Hp : p → p → MvPolynomial (coordinate_linear_map_2 g × coordinate_linear_map_2 g) ℝ
  pos : ∀ v ∈ weight_submonoid g, (blo_100 Hp (lift_paired_indices v)).PosDef
  inv : ∀ γ, ∀ v ∈ weight_submonoid g, ((ρ γ).map (Int.cast : ℤ → ℝ))ᵀ * blo_100 Hp (lift_paired_indices (act_on_analytic_coordinates γ v)) *
    (ρ γ).map (Int.cast : ℤ → ℝ) = blo_100 Hp (lift_paired_indices v)
  aev_100 : ∀ v ∈ weight_submonoid g, ∀ w : invariant_forms_submodule g, matrix_directional_derivative ℝ (fun y => blo_100 Hp (lift_paired_indices y)) v w = blo_100 Hp (lift_paired_indices v) * mal_100 (matrix_directional_derivative ℝ lift_paired_indices v (I • w))

structure siegel_uniformization_1 (g : ℕ) (m : Type) [Fintype m] where
  Γ : Subgroup (GermExpressionBound g)
  Ω : Set (invariant_forms_submodule g)
  x : invariant_forms_submodule g → m → ℂ
  isOpen : IsOpen Ω
  valuation_compatibility_holds_2 : ∀ γ ∈ Γ, ∀ v ∈ Ω, (den γ.1 (sym v)).det ≠ 0
  der_100 : ∀ γ ∈ Γ, ∀ v ∈ Ω, act_on_analytic_coordinates γ v ∈ Ω ∧ x (act_on_analytic_coordinates γ v) = x v
  ana_103 : AnalyticOnNhd ℂ x Ω
  scalar_eq_zero_of_tangent_relation : ∀ v ∈ Ω, ∃ f : right_index_finset g → m, Function.Injective (fderiv ℂ (fun y p => x y (f p)) v)
  proper : ∀ K : Set (m → ℂ), IsCompact K → ∃ K' ⊆ Ω, IsCompact K' ∧
    ∀ v ∈ Ω, x v ∈ K → ∃ γ ∈ Γ, act_on_analytic_coordinates γ v ∈ K'

def residue_weighted_subobject {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ) (y : ℂ) : ℂ :=
  (P.map (MvPolynomial.eval w)).eval y
def has_polynomial_relation_on {E d : Type} (D : Set E) (ξ : E → d → ℂ) (φ : E → ℂ) : Prop :=
  ∃ P : Polynomial (MvPolynomial d ℂ), P ≠ 0 ∧ ∀ w ∈ D, residue_weighted_subobject P (ξ w) (φ w) = 0
def analytic_on_domain {d : Type} (D : Set (d → ℂ)) (φ : (d → ℂ) → ℂ) : Prop := has_polynomial_relation_on D id φ
def complex_family_condition_1 {d : Type} (u0 : ℂ) (a : ℂ → d → ℂ) : Prop :=
  ∀ P : MvPolynomial d ℂ, (∀ᶠ u in 𝓝 u0, MvPolynomial.eval (a u) P = 0) → P = 0

structure LocalSiegelChart {m : Type} [Fintype m] (U : siegel_uniformization_1 g m) (v1 : invariant_forms_submodule g) where
  extended_automorphy_subgroup : invariant_forms_submodule g → upper_half_plane_relation g ℂ
  μ : invariant_forms_submodule g → ℂ
  f : right_index_finset g → m
  W : Set (invariant_forms_submodule g)
  B : right_index_finset g → invariant_forms_submodule g → upper_half_plane_relation g ℂ
  analytic_domain : matrix_analytic_on ℂ extended_automorphy_subgroup U.Ω
  modular_action_equivariance : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ κ : ℂ, κ ≠ 0 ∧ extended_automorphy_subgroup (act_on_analytic_coordinates γ v) = κ • (integral_matrix_over_ring ℂ γ * extended_automorphy_subgroup v)
  flag : ∀ v ∈ U.Ω, (extended_automorphy_subgroup v).toBlocks₁₂ = sym v * (extended_automorphy_subgroup v).toBlocks₂₂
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

structure BlockNormalFormConditions (d ι : Type) where
  P : ι → Polynomial (MvPolynomial d ℂ)
  h : MvPolynomial d ℂ
  ne : h ≠ 0
  lc : ∀ j, (P j).leadingCoeff ∣ h
  sep : ∀ j, ∃ u v, u * P j + v * Polynomial.derivative (P j) = Polynomial.C h

abbrev EquivariantFiltrationFamily (g : ℕ) (e : Type) := invariant_forms_submodule g × (e → ℂ)
abbrev conjugate_point_condition (g : ℕ) (d e : Type) := (d → ℂ) × EquivariantFiltrationFamily g e
def exists_rational_matrix_polynomials {e : Type} (γ : GermExpressionBound g) (q : EquivariantFiltrationFamily g e) : EquivariantFiltrationFamily g e := (act_on_analytic_coordinates γ q.1, q.2)
section
variable {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
def Com_101 (U : siegel_uniformization_1 g m) (Q : BlockNormalFormConditions d (m ⊕ e)) (w : d → ℂ) (q : EquivariantFiltrationFamily g e) : Prop :=
  MvPolynomial.eval w Q.h ≠ 0 ∧ q.1 ∈ U.Ω ∧ ∀ j, residue_weighted_subobject (Q.P j) w (Sum.elim (U.x q.1) q.2 j) = 0
def local_trivialization_of_constant_fibers (U : siegel_uniformization_1 g m) (Q : BlockNormalFormConditions d (m ⊕ e)) : Set (conjugate_point_condition g d e) :=
  {p | ∃ σ : (d → ℂ) → EquivariantFiltrationFamily g e, AnalyticAt ℂ σ p.1 ∧ σ p.1 = p.2 ∧ ∀ᶠ w in 𝓝 p.1, Com_101 U Q w (σ w)}
structure InvariantPrincipalOpenData (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)) : Prop where
  ne : h ≠ 0
  mem : ∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0 ∧ ∀ γ ∈ Γ, (den γ.1 (sym p.2.1)).det ≠ 0
  der_100 : ∀ γ ∈ Γ, ∀ p ∈ S, (p.1, exists_rational_matrix_polynomials γ p.2) ∈ S
  loc : ∀ wei_121, MvPolynomial.eval wei_121 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → EquivariantFiltrationFamily g e), 𝓑.Finite ∧
    (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (Metric.ball wei_121 r) ∧ ∀ w ∈ Metric.ball wei_121 r, (w, σ w) ∈ S) ∧
    ∀ p ∈ S, p.1 ∈ Metric.ball wei_121 r → ∃ γ ∈ Γ, ∃ σ ∈ 𝓑, p.2 = exists_rational_matrix_polynomials γ (σ p.1)
  inj : ∀ p ∈ S, ∃ W ∈ 𝓝 p, Set.InjOn Prod.fst (S ∩ W)
structure EquivariantAnalyticProjection (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)) (g' : ℕ) where
  pr : invariant_forms_submodule g → invariant_forms_submodule g'
  π : Γ →* GermExpressionBound g'
  ana_103 : ∀ p ∈ S, AnalyticAt ℂ pr p.2.1 ∧ pr p.2.1 ∈ weight_submonoid g'
  modular_action_equivariance : ∀ γ : Γ, ∀ p ∈ S, pr (act_on_analytic_coordinates γ.1 p.2.1) = act_on_analytic_coordinates (π γ) (pr p.2.1)
structure SymplecticLieConditions (S : Set (invariant_forms_submodule g)) (Γ : Subgroup (GermExpressionBound g)) (𝔫 : LieSubalgebra ℚ (upper_half_plane_relation g ℚ)) : Prop where
  sp : ∀ a ∈ 𝔫, upper_half_plane_condition_1 a
  diff : ∀ v ∈ S, ∀ v' ∈ S, lift_paired_indices v - lift_paired_indices v' ∈ real_span_of_rational_matrices (𝔫 : Set (upper_half_plane_relation g ℚ))
  least : ∀ 𝔪 : LieSubalgebra ℚ (upper_half_plane_relation g ℚ),
    (∀ v ∈ S, ∀ v' ∈ S, lift_paired_indices v - lift_paired_indices v' ∈ real_span_of_rational_matrices (𝔪 : Set (upper_half_plane_relation g ℚ))) → 𝔫 ≤ 𝔪
  normal : ∀ v ∈ S, RelatedMatrixImages (lift_paired_indices v) (real_span_of_rational_matrices (𝔫 : Set (upper_half_plane_relation g ℚ)))
  span : ∀ a ∈ 𝔫, germ_subgroup_condition_1 ℚ Γ a
def exists_integral_adjoint_separator {n : Type} [Fintype n] [DecidableEq n] [DecidableEq d] (c : (d → ℂ) → Matrix n n ℂ) (i : d)
    (w : d → ℂ) : Matrix n n ℂ := matrix_directional_derivative ℂ c w (Pi.single i 1) * (c w)⁻¹
end
def isi_100 {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {b | ∀ a ∈ 𝔥, b * a - a * b ∈ 𝔥}
def matrix_subspace_map_condition {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) (T : Matrix n n ℂ → Matrix n n ℂ) : Prop :=
  ∀ (V : Submodule ℂ (Matrix n n ℂ)) (b : Matrix n n ℂ), (∀ a ∈ 𝔥, ∀ z ∈ V, a * z - z * a ∈ V) →
    (∀ a ∈ 𝔥, a * b - b * a ∈ V) → T b - b ∈ V
def HeightAxioms {n : Type} [Fintype n] [DecidableEq n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {c | c.det ≠ 0 ∧ matrix_subspace_map_condition 𝔥 fun b => c * b * c⁻¹}

def analytic_invariant_coordinate_condition {ι : Type} (α : ℂ → invariant_forms_submodule g) (y : ℂ → ι → ℂ) : Prop :=
  ∃ 𝔫 : LieSubalgebra ℚ (upper_half_plane_relation g ℚ), (∀ a ∈ 𝔫, upper_half_plane_condition_1 a) ∧
    RelatedMatrixImages (lift_paired_indices (α 0)) (real_span_of_rational_matrices (𝔫 : Set (upper_half_plane_relation g ℚ))) ∧
    (∀ᶠ u in 𝓝 (0 : ℂ), lift_paired_indices (α u) - lift_paired_indices (α 0) ∈ real_span_of_rational_matrices (𝔫 : Set (upper_half_plane_relation g ℚ))) ∧
    ∃ s : Finset (right_index_finset g ⊕ ι), complex_family_condition_1 0 (fun u (i : s) => Sum.elim (α u) (y u) i.1) ∧
      Module.finrank ℝ ↥(real_span_of_rational_matrices (𝔫 : Set (upper_half_plane_relation g ℚ)) ⊓ pp (lift_paired_indices (α 0))) + 2 ≤ 2 * s.card

def analytic_invariant_coordinates_of_nonconstant : Prop :=
  ∀ (g : ℕ) (m : Type) [Fintype m] (U : siegel_uniformization_1 g m) (α : ℂ → invariant_forms_submodule g) (C : LocalSiegelChart U (α 0)), U.Ω ⊆ weight_submonoid g →
    AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) → analytic_invariant_coordinate_condition α (fun u p => U.x (α u) (C.f p))
def lattice_pair_integral_polynomial_condition : Prop :=
  ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e))
    (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → IsConnected S → ∀ (g' : ℕ) (X : EquivariantAnalyticProjection S Γ g'),
      ∃ 𝔫, SymplecticLieConditions ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫
end SiegelGeometry.holds_for_admissible_forms
