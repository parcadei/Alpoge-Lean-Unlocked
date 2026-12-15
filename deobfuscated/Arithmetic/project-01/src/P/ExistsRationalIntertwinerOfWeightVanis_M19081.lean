import P.IntegralProjectiveFamily_M33888
import P.ArithmeticAction_M05916

noncomputable section

open MvPolynomial Filter Topology SmoothHypersurfaces_1
open scoped InnerProductSpace

namespace ProjectiveVarieties_1

variable {N p : ℕ} {J : Type}

def row_100 {A : Type} [CommRing A] {c : ℕ} (G : J → MvPolynomial (Fin N) A) (ι : Fin c → J) (κ : Fin c → Fin N) :
    MvPolynomial (Fin N) A := (Matrix.of fun i j => pderiv (κ j) (G (ι i))).det

def con_100 (G : J → GeneratedDegreeBound N) : Set (Fin N → ℂ) := {x | x ≠ 0 ∧ ∀ j, eval x (G j) = 0}

def generated_degree_family_condition (U : Set (Fin p → ℂ)) (f : (Fin p → ℂ) → GeneratedDegreeBound N) : Prop := ∀ α, AnalyticOnNhd ℂ (fun y => (f y).coeff α) U

structure SmoothHomogeneousFamily (n d a b : ℕ) (U : Set (Fin p → ℂ)) (G : (Fin p → ℂ) → J → GeneratedDegreeBound N) : Prop where
  isOpen : IsOpen U
  holo : ∀ j, generated_degree_family_condition U fun y => G y j
  form : ∀ y ∈ U, ∀ j, (G y j).IsHomogeneous d
  smooth : ∀ y ∈ U, ∀ x ∈ con_100 (G y), ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N),
    eval x (row_100 (G y) ι κ) ≠ 0 ∧
      ∀ᶠ q in 𝓝 (y, x), (∀ i, eval q.2 (G q.1 (ι i)) = 0) → ∀ j, eval q.2 (G q.1 j) = 0
  canonical : ∃ (e : ℕ) (γ : (Fin p → ℂ) → Fin N → (Fin a → Fin (n + 1) → Fin N) → GeneratedDegreeBound N),
    (∀ l S, generated_degree_family_condition U fun y => γ y l S) ∧ ∀ y ∈ U, ExponentialIntegrabilityBounds n a b e (Ideal.span (Set.range (G y))) (γ y)

def has_deriv_at_matrix_subst (d : ℕ) (G : (Fin p → ℂ) → J → GeneratedDegreeBound N) (y v : Fin p → ℂ) : J → GeneratedDegreeBound N :=
  fun j => ∑ α ∈ bounded_family_indices N d, monomial α (fderiv ℂ (fun y' => (G y' j).coeff α) y v)

def regular_on_locus (Z : Set (Fin N → ℂ)) (f : (Fin N → ℂ) → ℂ) : Prop :=
  ∀ x ∈ Z, ∃ g : (Fin N → ℂ) → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ x' in 𝓝[Z] x, f x' = g x'

abbrev analytic_parameter_space_3 : Type := lp (fun _ : ℕ => ℂ) 2

abbrev reindexed_weighted_element (N : ℕ) (J : Type) : Type := (J → GeneratedDegreeBound N) → (J → GeneratedDegreeBound N) →ₗ[ℂ] analytic_parameter_space_3

def exists_rational_intertwiner_of_weight_vanishing (d : ℕ) (θ : reindexed_weighted_element N J) (G : (Fin p → ℂ) → J → GeneratedDegreeBound N) (y v : Fin p → ℂ) : analytic_parameter_space_3 := θ (G y) (has_deriv_at_matrix_subst d G y v)

def compact_chart_density_gluing (d : ℕ) (θ : reindexed_weighted_element N J) (G : (Fin p → ℂ) → J → GeneratedDegreeBound N) (y : Fin p → ℂ) : ℝ :=
  vector_family_size fun i => exists_rational_intertwiner_of_weight_vanishing d θ G y (Pi.single i 1)

structure IntertwinerKernelBounds (n d a b : ℕ) (c : ℝ) (θ : reindexed_weighted_element N J) : Prop where
  pos : 0 < c
  cont : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, SmoothHomogeneousFamily n d a b U G → ∀ v v',
    ContinuousOn (fun y => ⟪exists_rational_intertwiner_of_weight_vanishing d θ G y v, exists_rational_intertwiner_of_weight_vanishing d θ G y v'⟫_ℂ) U
  support : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, SmoothHomogeneousFamily n d a b U G → ∀ y ∈ U, 0 < compact_chart_density_gluing d θ G y → ∀ v,
    local_growth_condition (fun s => compact_chart_density_gluing d θ G (y + s • v)) 0 (c * ‖exists_rational_intertwiner_of_weight_vanishing d θ G y v‖ ^ 2)
  invariant : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G G' (g : (Fin p → ℂ) → Matrix (Fin N) (Fin N) ℂ),
    SmoothHomogeneousFamily n d a b U G → SmoothHomogeneousFamily n d a b U G' → (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ con_100 (G' y) ↔ (g y).mulVec x ∈ con_100 (G y)) →
      ∀ y ∈ U, ∀ v, ‖exists_rational_intertwiner_of_weight_vanishing d θ G' y v‖ = ‖exists_rational_intertwiner_of_weight_vanishing d θ G y v‖
  bound : ∃ (B : ℝ) (e e' : ℕ), ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, SmoothHomogeneousFamily n d a b U G → ∀ y ∈ U, ∀ (v) (R ρ : ℝ), 1 ≤ R →
    0 ≤ ρ → (∀ j α, ‖(G y j).coeff α‖ ≤ R ∧ ‖(has_deriv_at_matrix_subst d G y v j).coeff α‖ ≤ 1) →
    (∀ x ∈ con_100 (G y), ‖x‖ = 1 → ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N),
      ρ ≤ ‖eval x (row_100 (G y) ι κ)‖) → ‖exists_rational_intertwiner_of_weight_vanishing d θ G y v‖ * ρ ^ e' ≤ B * R ^ e

def weighted_element_condition (n d a b : ℕ) (θ : reindexed_weighted_element N J) : Prop := ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, SmoothHomogeneousFamily n d a b U G →
  ∀ y ∈ U, ∀ v, exists_rational_intertwiner_of_weight_vanishing d θ G y v = 0 → ∃ Y : Fin N → (Fin N → ℂ) → ℂ, (∀ i, regular_on_locus (con_100 (G y)) (Y i)) ∧
    ∀ x ∈ con_100 (G y), (∀ i (t : ℂ), t ≠ 0 → Y i (t • x) = t * Y i x) ∧
      ∀ j, ∑ i, eval x (pderiv i (G y j)) * Y i x = eval x (has_deriv_at_matrix_subst d G y v j)

def rational_matrix_bound (a b : ℕ) : Prop := ∀ (N n d : ℕ) (J : Type) [Fintype J], ∃ (c : ℝ) (θ : reindexed_weighted_element N J),
  IntertwinerKernelBounds n d a b c θ ∧ weighted_element_condition n d a b θ

end ProjectiveVarieties_1
