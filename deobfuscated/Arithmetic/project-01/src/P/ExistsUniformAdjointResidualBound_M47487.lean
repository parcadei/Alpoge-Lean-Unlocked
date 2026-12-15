import P.DisjointAverageNormDistBounds_M20993

noncomputable section

open Filter Topology Metric Complex MeasureTheory
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties_1.centralizes_rational_vector

abbrev E (n : ℕ) : Type := Fin n → ℂ
abbrev transform_compatible (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

def derivation_eq_on_transcendence_basis (j : Fin n) : E n →L[ℝ] ℂ := ContinuousLinearMap.proj j
def exists_alg_equiv_of_fixed_values (ξ : E n →L[ℝ] ℂ) : E n →L[ℝ] ℂ := (conjCLE : ℂ →L[ℝ] ℂ) ∘L ξ
def coordinate_relation_set (n : ℕ) : E n →L[ℝ] E n := I • ContinuousLinearMap.id ℝ (E n)

def is_admissible_operator (A : E n →L[ℝ] E n) : Prop := ∀ y, A (I • y) = I • A y
def exists_section_derivative_matrix (A : E n →L[ℝ] E n) : transform_compatible n := Matrix.of fun i j => A (Pi.single j 1) i
def dist_le_of_approximates_linear (X : E n →L[ℝ] E n) : E n →L[ℝ] E n := (1 / 2 : ℝ) • (X + coordinate_relation_set n ∘L X ∘L coordinate_relation_set n)

def pull (A : E n →L[ℝ] E n) (g : transform_compatible n) : transform_compatible n := (exists_section_derivative_matrix A)ᵀ * g * (exists_section_derivative_matrix A).map (starRingEnd ℂ)

def dependent_pair_germ_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (j : Fin n) (f : E n → F) (y : E n) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) - I • fderiv ℝ f y (Pi.single j I))
def exists_simple_lie_algebra_realization {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (j : Fin n) (f : E n → F) (y : E n) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) + I • fderiv ℝ f y (Pi.single j I))

structure ExteriorOperatorData (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  e : (E n →L[ℝ] ℂ) →L[ℂ] V →L[ℂ] V
  i : E n →L[ℝ] V →L[ℂ] V
  inner_monomial_action : V
  Γ : (E n →L[ℝ] E n) → V →L[ℂ] V
  q : V →L⋆[ℂ] V →L[ℂ] ℂ
  eval_product_coeff_relation : ∀ ξ ζ, e ξ * e ζ + e ζ * e ξ = 0
  ii : ∀ X Y, i X * i Y + i Y * i X = 0
  embed_doubled_index : ∀ ξ X, e ξ * i X + i X * e ξ = ξ X • 1
  vanish_at_distinguished_index : ∀ X, i X inner_monomial_action = 0
  cyc : ∀ W : Submodule ℂ V, inner_monomial_action ∈ W → (∀ ξ, ∀ u ∈ W, e ξ u ∈ W) → W = ⊤
  fixed_point_1 : ∀ A, Γ A inner_monomial_action = inner_monomial_action
  gamma_intertwines : ∀ A ξ, Γ A * e ξ = e (ξ ∘L A) * Γ A
  matrix_intertwines_complexification : ∀ ξ u v, q (e ξ u) v = q u (e (exists_alg_equiv_of_fixed_values ξ) v)
  real_coordinate : ∀ X u v, q (i X u) v = q u (i X v)
  conj_apply_2 : ∀ u v, starRingEnd ℂ (q u v) = q v u
  q_top_top : q ((List.ofFn fun j => e (derivation_eq_on_transcendence_basis j)).prod inner_monomial_action) ((List.ofFn fun j => e (derivation_eq_on_transcendence_basis j)).prod inner_monomial_action) = 1

namespace ExteriorOperatorData
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V)

def top : V := (List.ofFn fun j => G.e (derivation_eq_on_transcendence_basis j)).prod G.inner_monomial_action
def a (j : Fin n) : V →L[ℂ] V := G.e (derivation_eq_on_transcendence_basis j)
def b (j : Fin n) : V →L[ℂ] V := G.e (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis j))
def exists_uniform_adjoint_residual_bound (w : E n) : V →L[ℂ] V := (1 / 2 : ℂ) • (G.i w - I • G.i (I • w))
def translation_operator (w : E n) : V →L[ℂ] V := (1 / 2 : ℂ) • (G.i w + I • G.i (I • w))
def a' (j : Fin n) : V →L[ℂ] V := G.exists_uniform_adjoint_residual_bound (Pi.single j 1)
def b' (j : Fin n) : V →L[ℂ] V := G.translation_operator (Pi.single j 1)
def aev_100 (X : E n →L[ℝ] E n) : V →L[ℂ] V := ∑ j, (G.e (derivation_eq_on_transcendence_basis j ∘L X) * G.a' j + G.e (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis j) ∘L X) * G.b' j)
def translated_coordinate_estimate (X : E n →L[ℝ] E n) : V →L[ℂ] V := ∑ j, G.e (derivation_eq_on_transcendence_basis j ∘L dist_le_of_approximates_linear X) * G.a' j
def section_operator (X : E n →L[ℝ] E n) : V →L[ℂ] V := -∑ j, G.e (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis j) ∘L dist_le_of_approximates_linear X) * G.b' j
def N : V →L[ℂ] V := ∑ j, (G.a j * G.a' j - G.b j * G.b' j)
def h : V →L[ℂ] V := ∑ j, (G.a j * G.a' j + G.b j * G.b' j - 1)
def L (g : transform_compatible n) : V →L[ℂ] V := I • ∑ j, ∑ k, g j k • (G.a j * G.b k)
def Λ (g : transform_compatible n) : V →L[ℂ] V := -I • ∑ j, ∑ k, g⁻¹ k j • (G.b' k * G.a' j)
def T (g : transform_compatible n) : V →L[ℂ] V := G.N + I • (G.L g - G.Λ g)
def σ (g : transform_compatible n) : V →L[ℂ] V := exists_combined_theta_data n (G.T g)
def operator_pair_condition (X Y : V →L[ℂ] V) : Prop := ∀ u v, G.q (X u) v = G.q u (Y v)
def transform_function_at (f : E n → V) (y : E n) : V := ∑ j, G.a j (dependent_pair_germ_bound j f y)
def extend_finsupp_equiv (f : E n → V) (y : E n) : V := ∑ j, G.b j (exists_simple_lie_algebra_realization j f y)
def deriv_adjoint_exponential (f : E n → V) (y : E n) : V := G.transform_function_at f y + G.extend_finsupp_equiv f y

end ExteriorOperatorData

def exterior_operator_principle (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (_G : ExteriorOperatorData n V), Prop) : Prop :=
  ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (G : ExteriorOperatorData n V), p n V G

def exterior_operator_data_nonempty : Prop := ∀ n : ℕ, ∃ m : ℕ, Nonempty (ExteriorOperatorData n (Fin m → ℂ))

def smooth_antirepresentation_and_pullback_laws : Prop := exterior_operator_principle fun n _ _ _ _ G => G.Γ (ContinuousLinearMap.id ℝ (E n)) = 1 ∧
  (∀ A B, G.Γ (A ∘L B) = G.Γ B * G.Γ A) ∧ ContDiff ℝ ∞ G.Γ ∧ (∀ A X, G.Γ A * G.i (A X) = G.i X * G.Γ A) ∧
  (∀ A u v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v) ∧
  ∀ A, is_admissible_operator A → G.Γ A G.top = (exists_section_derivative_matrix A).det • G.top ∧ A.det = ‖(exists_section_derivative_matrix A).det‖ ^ 2 ∧
    (∀ w, G.Γ A * G.exists_uniform_adjoint_residual_bound (A w) = G.exists_uniform_adjoint_residual_bound w * G.Γ A) ∧ ∀ B g, is_admissible_operator B → pull (A ∘L B) g = pull B (pull A g)

def adjoint_commutator_identity : Prop := exterior_operator_principle fun n _ _ _ _ G =>
  (∀ ξ w, G.e ξ * G.exists_uniform_adjoint_residual_bound w + G.exists_uniform_adjoint_residual_bound w * G.e ξ = ((1 / 2 : ℂ) * (ξ w - I * ξ (I • w))) • 1 ∧
    G.e ξ * G.translation_operator w + G.translation_operator w * G.e ξ = ((1 / 2 : ℂ) * (ξ w + I * ξ (I • w))) • 1 ∧ G.operator_pair_condition (G.exists_uniform_adjoint_residual_bound w) (G.translation_operator w) ∧
    G.exists_uniform_adjoint_residual_bound w = ∑ j, w j • G.a' j) ∧
  (∀ X ξ, G.aev_100 X * G.e ξ - G.e ξ * G.aev_100 X = G.e (ξ ∘L X)) ∧ (∀ X, G.aev_100 X G.inner_monomial_action = 0) ∧
  (∀ A X X', X ∘L A = A ∘L X' → G.Γ A * G.aev_100 X = G.aev_100 X' * G.Γ A ∧
    (is_admissible_operator A → G.Γ A * G.translated_coordinate_estimate X = G.translated_coordinate_estimate X' * G.Γ A ∧ G.Γ A * G.section_operator X = G.section_operator X' * G.Γ A)) ∧
  G.N = -I • G.aev_100 (coordinate_relation_set n) ∧ G.h = G.aev_100 (ContinuousLinearMap.id ℝ (E n)) - (n : ℂ) • 1 ∧
  (∀ j, DifferentialHeightData G.N (G.a j) 1 ∧ DifferentialHeightData G.N (G.b j) (-1) ∧ DifferentialHeightData G.N (G.a' j) (-1) ∧ DifferentialHeightData G.N (G.b' j) 1 ∧
    DifferentialHeightData G.h (G.a j) 1 ∧ DifferentialHeightData G.h (G.b j) 1 ∧ DifferentialHeightData G.h (G.a' j) (-1) ∧ DifferentialHeightData G.h (G.b' j) (-1)) ∧
  G.operator_pair_condition G.N G.N ∧ G.N G.top = (n : ℂ) • G.top ∧ G.h G.top = 0 ∧ (∀ j, G.a j G.top = 0 ∧ G.b' j G.top = 0) ∧
  (∀ u, (∀ j, G.a j u = 0 ∧ G.b' j u = 0) → ∃ c : ℂ, u = c • G.top) ∧
  ∀ X, DifferentialHeightData G.N (G.translated_coordinate_estimate X) (-2) ∧ G.operator_pair_condition (G.translated_coordinate_estimate X) (G.section_operator X) ∧
    -I • G.aev_100 (coordinate_relation_set n ∘L X - X ∘L coordinate_relation_set n) = (2 : ℂ) • (G.translated_coordinate_estimate X + G.section_operator X)

def smoothness_condition_5 : Prop := exterior_operator_principle fun n _ _ _ _ G => ∀ g : transform_compatible n, g.PosDef → LefschetzTriple (G.L g) (G.Λ g) G.h ∧ Commute G.N (G.L g) ∧
  Commute G.N (G.Λ g) ∧ (∀ ξ, Commute (G.L g) (G.e ξ)) ∧ G.operator_pair_condition (G.L g) (-G.L g) ∧ G.operator_pair_condition (G.Λ g) (-G.Λ g) ∧
  G.T g G.top = (n : ℂ) • G.top ∧ ∀ A, is_admissible_operator A → A.det ≠ 0 → (pull A g).PosDef ∧ (pull A g).det = (A.det : ℝ) * g.det ∧
    G.Γ A * G.L g = G.L (pull A g) * G.Γ A ∧ G.Γ A * G.Λ g = G.Λ (pull A g) * G.Γ A ∧
      G.Γ A * G.σ g = G.σ (pull A g) * G.Γ A

def transformation_factor (g : transform_compatible n) (w : E n) : ℝ := (w ⬝ᵥ g *ᵥ star w).re

def smooth_map_condition : Prop := ∀ n : ℕ, (∀ A : E n →L[ℝ] E n, is_admissible_operator A → A.det = ‖(exists_section_derivative_matrix A).det‖ ^ 2 ∧ (∀ w, A w = exists_section_derivative_matrix A *ᵥ w) ∧
    (∀ B, exists_section_derivative_matrix (A ∘L B) = exists_section_derivative_matrix A * exists_section_derivative_matrix B) ∧ (∀ X, dist_le_of_approximates_linear (A ∘L X) = A ∘L dist_le_of_approximates_linear X ∧ dist_le_of_approximates_linear (X ∘L A) = dist_le_of_approximates_linear X ∘L A) ∧ dist_le_of_approximates_linear A = 0 ∧
    ∀ g : transform_compatible n, (∀ B, pull (A ∘L B) g = pull B (pull A g)) ∧ (∀ w, transformation_factor (pull A g) w = transformation_factor g (A w)) ∧
      (pull A g).det = (A.det : ℝ) * g.det ∧ (g.PosDef → A.det ≠ 0 → (pull A g).PosDef)) ∧
  (∀ g : transform_compatible n, g.PosDef → 0 < g.det.re ∧ g.det = (g.det.re : ℝ) ∧
    ∃ A A' : E n →L[ℝ] E n, is_admissible_operator A ∧ is_admissible_operator A' ∧ A ∘L A' = .id ℝ _ ∧ A' ∘L A = .id ℝ _ ∧ 0 < A.det ∧ g = pull A 1) ∧
  ∀ (a : ℂ) (X Y : E n →L[ℝ] E n), dist_le_of_approximates_linear (a • X + Y) = a • dist_le_of_approximates_linear X + dist_le_of_approximates_linear Y ∧ dist_le_of_approximates_linear (dist_le_of_approximates_linear X) = dist_le_of_approximates_linear X

def positive_definite_operator_compatibility : Prop := exterior_operator_principle fun n _ _ _ _ G => ∀ g : transform_compatible n, g.PosDef → analytic_order_condition n (G.T g) ∧ G.operator_pair_condition (G.σ g) (G.σ g) ∧
  (∀ u, u ≠ 0 → 0 < (G.q u (G.σ g u)).re) ∧ G.σ g * G.Λ g = -(G.L g * G.σ g) ∧ Commute G.N (G.σ g)

def translated_coordinate_quadratic_form_bound : Prop := exterior_operator_principle fun n _ _ _ _ G => ∀ (g : transform_compatible n) (X : E n →L[ℝ] E n) (c : ℝ), g.PosDef →
  (∀ w, transformation_factor g (dist_le_of_approximates_linear X w) ≤ c ^ 2 * transformation_factor g w) → ∀ u,
    (G.q (G.translated_coordinate_estimate X u) (G.σ g (G.translated_coordinate_estimate X u))).re ≤ (n * c) ^ 2 * (G.q u (G.σ g u)).re

def PowerClassTransfer : Prop := exterior_operator_principle fun n _ _ _ _ G => analytic_order_condition n (G.N - G.h) ∧ analytic_order_condition n (G.N + G.h) ∧
  (∀ u, thi_100 n 0 (G.N - G.h) u = u ↔ ∀ j, G.b' j u = 0) ∧ (∀ u, thi_100 n 0 (G.N + G.h) u = u ↔ ∀ j, G.a j u = 0) ∧
  (∀ u, (∀ j, G.b' j u = 0) → thi_100 n 1 (G.N + G.h) u = u → u = G.exists_uniform_adjoint_residual_bound (fun j => G.q G.top (G.a j u)) G.top) ∧
  (∀ w j, G.a j (G.exists_uniform_adjoint_residual_bound w G.top) = w j • G.top ∧ G.b' j (G.exists_uniform_adjoint_residual_bound w G.top) = 0) ∧
  (∀ X, thi_100 n 1 (G.N - G.h) (G.translated_coordinate_estimate X G.top) = G.translated_coordinate_estimate X G.top ∧ thi_100 n 1 (G.N + G.h) (G.translated_coordinate_estimate X G.top) = G.translated_coordinate_estimate X G.top ∧
    (G.translated_coordinate_estimate X G.top = 0 → dist_le_of_approximates_linear X = 0)) ∧
  ∀ (g : transform_compatible n) w, G.L g (G.exists_uniform_adjoint_residual_bound w G.top) = -I • ∑ k, (∑ j, w j * g j k) • G.b k G.top

def differential_continuity_condition_3 : Prop := exterior_operator_principle fun n V _ _ _ G => ∀ (f : E n → V) (y : E n), ContDiffAt ℝ ∞ f y →
  ContDiffAt ℝ ∞ (G.transform_function_at f) y ∧ ContDiffAt ℝ ∞ (G.extend_finsupp_equiv f) y ∧ G.deriv_adjoint_exponential (G.deriv_adjoint_exponential f) y = 0 ∧ G.extend_finsupp_equiv (G.extend_finsupp_equiv f) y = 0 ∧
  G.N (G.deriv_adjoint_exponential f y) - G.deriv_adjoint_exponential (fun z => G.N (f z)) y = G.transform_function_at f y - G.extend_finsupp_equiv f y ∧
  G.N (G.transform_function_at f y) - G.transform_function_at (fun z => G.N (f z)) y = G.transform_function_at f y ∧
  G.N (G.extend_finsupp_equiv f y) - G.extend_finsupp_equiv (fun z => G.N (f z)) y = -G.extend_finsupp_equiv f y ∧
  G.h (G.deriv_adjoint_exponential f y) - G.deriv_adjoint_exponential (fun z => G.h (f z)) y = G.deriv_adjoint_exponential f y ∧
  (∀ X, G.i X (G.deriv_adjoint_exponential f y) + G.deriv_adjoint_exponential (fun z => G.i X (f z)) y = fderiv ℝ f y X) ∧
  (∀ φ : E n → ℂ, ContDiffAt ℝ ∞ φ y → G.deriv_adjoint_exponential (fun z => φ z • f z) y = φ y • G.deriv_adjoint_exponential f y + G.e (fderiv ℝ φ y) (f y) ∧
    G.deriv_adjoint_exponential (fun z => G.e (fderiv ℝ φ z) (f z)) y = -G.e (fderiv ℝ φ y) (G.deriv_adjoint_exponential f y)) ∧
  (∀ φ : E n → ℂ, ContDiffAt ℝ ∞ φ y → G.extend_finsupp_equiv (fun z => φ z • f z) y = φ y • G.extend_finsupp_equiv f y + ∑ k, exists_simple_lie_algebra_realization k φ y • G.b k (f y)) ∧
  ∀ W : E n → E n, ContDiffAt ℝ ∞ W y →
    G.extend_finsupp_equiv (fun z => G.exists_uniform_adjoint_residual_bound (W z) (f z)) y + G.exists_uniform_adjoint_residual_bound (W y) (G.extend_finsupp_equiv f y) = G.translated_coordinate_estimate (fderiv ℝ W y) (f y) ∧
    G.extend_finsupp_equiv (fun z => G.translated_coordinate_estimate (fderiv ℝ W z) (f z)) y = G.translated_coordinate_estimate (fderiv ℝ W y) (G.extend_finsupp_equiv f y)

def differential_continuity_condition_5 : Prop := exterior_operator_principle fun n V _ _ _ G => ∀ (f : E n → V) (τ : E n → E n) (y : E n), ContDiffAt ℝ ∞ τ y →
  ContDiffAt ℝ ∞ f (τ y) → ContDiffAt ℝ ∞ (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y ∧
    G.deriv_adjoint_exponential (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y = G.Γ (fderiv ℝ τ y) (G.deriv_adjoint_exponential f (τ y))

def supported_on {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set (E n)) (f : E n → F) : Prop :=
  IsCompact K ∧ ContDiff ℝ ∞ f ∧ ∀ y ∉ K, f y = 0

def exists_square_decomposition_of_quartic {F : Type} [NormedAddCommGroup F] (f : E n → F) : ℝ := Real.sqrt (∫ y, ‖f y‖ ^ 2)

def integral_deriv_adjoint_exponential_skew : Prop := exterior_operator_principle fun n V _ _ _ G => ∀ (K K' : Set (E n)) (f f' : E n → V), supported_on K f → supported_on K' f' →
  ∫ y, G.q (G.deriv_adjoint_exponential f y) (f' y) = -∫ y, G.q (f y) (G.deriv_adjoint_exponential f' y)

def smooth_family_condition_1 : Prop := ∀ (n : ℕ) (F F' Z : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [MeasurableSpace Z] (ν : Measure Z) [SFinite ν]
  (φ : Z → E n) (K : Set (E n)) (f : E n → F), Measurable φ → supported_on K f →
  (∀ (m : Z → ℝ) (u : E n → F'), Integrable m ν → (∀ z, 0 ≤ m z) → Continuous u →
    (∀ y, ‖u y‖ ≤ ∫ z, m z * ‖f (y - φ z)‖ ∂ν) → exists_square_decomposition_of_quartic u ≤ (∫ z, m z ∂ν) * exists_square_decomposition_of_quartic f) ∧
  ∀ (c : Z → F →L[ℝ] F') (ε : ℝ), Integrable c ν → (∀ᵐ z ∂ν, c z ≠ 0 → ‖φ z‖ ≤ ε) →
    supported_on (cthickening ε K) (fun y => ∫ z, c z (f (y - φ z)) ∂ν) ∧
      ∀ y X, fderiv ℝ (fun y => ∫ z, c z (f (y - φ z)) ∂ν) y X = ∫ z, c z (fderiv ℝ f (y - φ z) X) ∂ν

structure LipschitzCutoff (κ : E n → ℝ) : Prop where
  test : supported_on (closedBall 0 1) κ
  nonneg : ∀ z, 0 ≤ κ z
  eventually_exists_algebraic_model : ∀ (u : ℂ) z, ‖u‖ = 1 → κ (u • z) = κ z
  mass : ∫ z, κ z = 1
def mollify_at {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (κ : E n → ℝ) (ε : ℝ) (f : E n → F) (y : E n) : F :=
  ∫ z, κ z • f (y - ε • z)
def ExteriorOperatorData.hom {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V) (κ : E n → ℝ) (ε : ℝ) (f : E n → V)
    (y : E n) : V := -∫ z, ∫ s in (0 : ℝ)..ε, κ z • G.i z (f (y - s • z))

def adjoint_bound_differential_continuity_condition : Prop := (∀ n, ∃ κ : E n → ℝ, LipschitzCutoff κ) ∧ exterior_operator_principle fun n V _ _ _ G => ∀ κ, LipschitzCutoff κ → ∃ C, ∀ ε > (0 : ℝ),
  ∀ (K : Set (E n)) (f : E n → V), supported_on K f → supported_on (cthickening ε K) (mollify_at κ ε f) ∧ supported_on (cthickening ε K) (G.hom κ ε f) ∧
    exists_square_decomposition_of_quartic (mollify_at κ ε f) ≤ exists_square_decomposition_of_quartic f ∧ exists_square_decomposition_of_quartic (G.hom κ ε f) ≤ C * ε * exists_square_decomposition_of_quartic f ∧ supported_on K (G.deriv_adjoint_exponential f) ∧ G.deriv_adjoint_exponential (mollify_at κ ε f) = mollify_at κ ε (G.deriv_adjoint_exponential f) ∧
    mollify_at κ ε f - f = G.deriv_adjoint_exponential (G.hom κ ε f) + G.hom κ ε (G.deriv_adjoint_exponential f) ∧
    ∀ (K' : Set (E n)) (f' : E n → V) (c : ℂ), supported_on K' f' → mollify_at κ ε (c • f + f') = c • mollify_at κ ε f + mollify_at κ ε f' ∧
      G.hom κ ε (c • f + f') = c • G.hom κ ε f + G.hom κ ε f' ∧
      ∫ y, G.q (mollify_at κ ε f y) (f' y) = ∫ y, G.q (f y) (mollify_at κ ε f' y)

def smooth_continuity_condition_1 : Prop := exterior_operator_principle fun n V _ _ _ G => ∀ κ : E n → ℝ, LipschitzCutoff κ →
  (∀ (K₀ : Set (E n)) (b : E n → V →L[ℂ] V), supported_on K₀ b → ∃ C, ∀ ε > (0 : ℝ), ∀ (K : Set (E n)) (f : E n → V), supported_on K f →
    exists_square_decomposition_of_quartic (G.deriv_adjoint_exponential fun y => b y (mollify_at κ ε f y) - mollify_at κ ε (fun z => b z (f z)) y) ≤ C * exists_square_decomposition_of_quartic f) ∧
  ∀ ε > (0 : ℝ), ∃ C, ∀ (K : Set (E n)) (f : E n → V), supported_on K f → exists_square_decomposition_of_quartic (G.deriv_adjoint_exponential (mollify_at κ ε f)) ≤ C * exists_square_decomposition_of_quartic f ∧
    ∀ y, ‖mollify_at κ ε f y‖ ≤ C * exists_square_decomposition_of_quartic f ∧ ‖fderiv ℝ (mollify_at κ ε f) y‖ ≤ C * exists_square_decomposition_of_quartic f

def exists_bounded_holomorphic_mean_square_limit : Prop := ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (y₀ : E n) (R : ℝ)
  (f : ℕ → E n → F), 0 < R → (∀ k, ContDiffOn ℝ ∞ (f k) (ball y₀ (3 * R))) →
  (∀ ε > (0 : ℝ), ∀ᶠ p : ℕ × ℕ in atTop, ∫ y in ball y₀ (2 * R), ‖f p.1 y - f p.2 y‖ ^ 2 ≤ ε) →
  (∀ j, Tendsto (fun k => ∫ y in ball y₀ (2 * R), ‖exists_simple_lie_algebra_realization j (f k) y‖ ^ 2) atTop (𝓝 0)) →
    ∃ u : E n → F, DifferentiableOn ℂ u (ball y₀ R) ∧ Tendsto (fun k => ∫ y in ball y₀ R, ‖f k y - u y‖ ^ 2) atTop (𝓝 0) ∧
      ∃ C, ∀ y ∈ ball y₀ R, ‖u y‖ ≤ C

end ProjectiveVarieties_1.centralizes_rational_vector
