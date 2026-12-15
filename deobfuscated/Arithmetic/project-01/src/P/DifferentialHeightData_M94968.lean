import P.ExistsBoundedReductionOfLocalBounds_M42699

noncomputable section

open Filter Topology Asymptotics Polynomial Metric
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector

section Grading
variable {A : Type} [Ring A] [Algebra ℂ A]

def prime_ideal_extension_step (n j : ℕ) : ℂ := (n : ℂ) - 2 * (j : ℂ)

def analytic_order_condition (n : ℕ) (T : A) : Prop := aeval T (Lagrange.nodal (Finset.range (n + 1)) (prime_ideal_extension_step n)) = 0

def thi_100 (n k : ℕ) (T : A) : A := aeval T (Lagrange.basis (Finset.range (n + 1)) (prime_ideal_extension_step n) k)

def adjoint_sub_eq_smul_imaginary_unit (n k : ℕ) (T : A) : A := ∑ j ∈ Finset.range k, thi_100 n j T

def exists_combined_theta_data (n : ℕ) (T : A) : A := ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k • thi_100 n k T

def DifferentialHeightData (T X : A) (c : ℂ) : Prop := T * X - X * T = c • X

structure LefschetzTriple (L Λ h : A) : Prop where
  lefschetz_commutator : L * Λ - Λ * L = h
  hL : DifferentialHeightData h L 2
  hΛ : DifferentialHeightData h Λ (-2)
  nil : IsNilpotent Λ

end Grading

def cont_diff_on_of_complex_differentiable_on : Prop := ∀ (B F : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (f : B → F) (O : Set B), IsOpen O →
    DifferentiableOn ℂ f O → ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) f O

def height_data_analytic_differential_condition : Prop := ∀ (A : Type) [Ring A] [Algebra ℂ A] (n : ℕ) (T : A),
  (∀ T' X : A, T' * X = X * T → (∀ k, thi_100 n k T' * X = X * thi_100 n k T) ∧ exists_combined_theta_data n T' * X = X * exists_combined_theta_data n T) ∧
  (∀ (R : A → A → Prop) (T' : A), R 1 1 → R T T' → (∀ x x' y y', R x x' → R y y' → R (x + y) (x' + y') ∧ R (x * y) (y' * x')) →
    (∀ (c : ℝ) x x', R x x' → R ((c : ℂ) • x) ((c : ℂ) • x')) → (∀ k, R (thi_100 n k T) (thi_100 n k T')) ∧ R (exists_combined_theta_data n T) (exists_combined_theta_data n T')) ∧
  (analytic_order_condition n T → (∀ j k, thi_100 n j T * thi_100 n k T = if j = k then thi_100 n k T else 0) ∧ (∀ k, n < k → thi_100 n k T = 0) ∧
    adjoint_sub_eq_smul_imaginary_unit n (n + 1) T = 1 ∧ (∀ k, T * thi_100 n k T = prime_ideal_extension_step n k • thi_100 n k T) ∧ exists_combined_theta_data n T * exists_combined_theta_data n T = 1 ∧
    (∀ k, exists_combined_theta_data n T * thi_100 n k T = (-1 : ℂ) ^ k • thi_100 n k T) ∧
    (∀ X, DifferentialHeightData T X (-2) → thi_100 n 0 T * X = 0 ∧ (∀ k, thi_100 n (k + 1) T * X = X * thi_100 n k T) ∧ exists_combined_theta_data n T * X = -(X * exists_combined_theta_data n T)) ∧
    (∀ X, DifferentialHeightData T X 2 → X * thi_100 n 0 T = 0 ∧ (∀ k, X * thi_100 n (k + 1) T = thi_100 n k T * X) ∧ exists_combined_theta_data n T * X = -(X * exists_combined_theta_data n T)) ∧
    (∀ l : List A, (∀ X ∈ l, DifferentialHeightData T X (-2)) → n < l.length → l.prod = 0)) ∧
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : A →ₐ[ℂ] Module.End ℂ V) (k : ℕ) (v : V), k ≤ n →
    ρ T v = prime_ideal_extension_step n k • v → (∀ j, j ≤ n → ρ (thi_100 n j T) v = if j = k then v else 0) ∧ ρ (exists_combined_theta_data n T) v = (-1 : ℂ) ^ k • v

def eq_zero_of_commute_lefschetz_negative_weight : Prop := ∀ (A : Type) [Ring A] [Algebra ℂ A] (L Λ h X : A) (m : ℕ), LefschetzTriple L Λ h → Commute L X →
  DifferentialHeightData h X (-((m : ℂ) + 1)) → X = 0

section Period
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

structure TranslatedFrame {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (n : ℕ) (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A)
    (θ' : B → B →ₗ⋆[ℂ] A) : Prop where
  isOpen : IsOpen O
  transfer_invariant_valuation_predicate : ∀ t ∈ O, analytic_order_condition n (N t)
  wt : ∀ t ∈ O, ∀ v, DifferentialHeightData (N t) (θ t v) (-2) ∧ DifferentialHeightData (N t) (θ' t v) 2
  deriv : ∀ s ∈ O, (fun t => N t - N s - (2 : ℂ) • (θ s (t - s) + θ' s (t - s))) =o[𝓝 s] fun t => t - s

structure FlatGradedFrame {A : Type} [Ring A] [Algebra ℂ A] [Star A] (small : (B → A) → B → Prop) (n : ℕ) (O : Set B) (N : B → A)
    (θ : B → B →ₗ[ℂ] A) (U U' : B → A) : Prop where
  isOpen : IsOpen O
  transfer_invariant_valuation_predicate : ∀ t ∈ O, analytic_order_condition n (N t) ∧ star (N t) = N t
  wt : ∀ t ∈ O, ∀ v, DifferentialHeightData (N t) (θ t v) (-2)
  inv : ∀ t ∈ O, U t * U' t = 1 ∧ U' t * U t = 1
  flat : ∀ s ∈ O, ∀ t ∈ O, star (U' t) * exists_combined_theta_data n (N t) * U' t = star (U' s) * exists_combined_theta_data n (N s) * U' s
  deriv : ∀ s ∈ O, small (fun t => U t * N t * U' t - U s * N s * U' s -
    (2 : ℂ) • (U s * (θ s (t - s) - star (θ s (t - s))) * U' s)) s

def norm_condition_at {A : Type} [Norm A] (f : B → A) (s : B) : Prop := f =o[𝓝 s] fun t => t - s
def entrywise_little_o_sub {r : ℕ} (f : B → Matrix (Fin r) (Fin r) ℂ) (s : B) : Prop := ∀ i j, (fun t => f t i j) =o[𝓝 s] fun t => t - s

def analytic_at_point {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : B → F) (s : B) : Prop := ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ f t

structure CommutingNilpotentFamily (n r : ℕ) (O : Set B) (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : B → Set (B → Fin r → ℂ)) : Prop where
  isOpen : IsOpen O
  comm : ∀ t ∈ O, ∀ v w, Commute (θ t v) (θ t w)
  nil : ∀ t ∈ O, ∀ l : List B, n < l.length → (l.map (θ t)).prod = 0
  transfer_invariant_valuation_predicate : ∀ t ∈ O, ∃ N, analytic_order_condition n N ∧ Nᴴ = N ∧ ∀ v, DifferentialHeightData N (θ t v) (-2)
  frame : ∀ s ∈ O, ∃ (C : ℝ) (A Y : B → Matrix (Fin r) (Fin r) ℂ), 0 ≤ C ∧ A s = 1 ∧ Y s = 1 ∧
    (∀ᶠ t in 𝓝 s, derivation_coordinate_condition (θ s (t - s)) (A t) (Y t) (C * ‖t - s‖ ^ 3)) ∧
    (∀ v i j, analytic_at_point (fun t => ((Y t)ᴴ * θ t v * A t) i j) s) ∧ ∀ Ω ∈ 𝓗 s, analytic_at_point (fun t => (Y t)ᴴ *ᵥ Ω t) s

inductive GeneralPosition_1 {r : ℕ} (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : B → Set (B → Fin r → ℂ)) (s : B) :
    (B → Fin r → ℂ) → Prop
  | base (Ω) : Ω ∈ 𝓗 s → GeneralPosition_1 θ 𝓗 s Ω
  | field (x) (v : B) : GeneralPosition_1 θ 𝓗 s x → GeneralPosition_1 θ 𝓗 s fun t => θ t v *ᵥ x t
  | add (x y) : GeneralPosition_1 θ 𝓗 s x → GeneralPosition_1 θ 𝓗 s y → GeneralPosition_1 θ 𝓗 s (x + y)
  | smul (x) (f : B → ℂ) : analytic_at_point f s → GeneralPosition_1 θ 𝓗 s x → GeneralPosition_1 θ 𝓗 s fun t => f t • x t

end Period

def finite_dimensional_space_principle (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B], Prop) : Prop :=
  ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B], p B

def analytic_differential_condition_65 : Prop := finite_dimensional_space_principle fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (n : ℕ)
  (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), TranslatedFrame n O N θ θ' → ∀ k, ∀ s ∈ O,
    norm_condition_at (fun t => adjoint_sub_eq_smul_imaginary_unit n k (N t) - adjoint_sub_eq_smul_imaginary_unit n k (N s) - ((1 - adjoint_sub_eq_smul_imaginary_unit n k (N s)) * θ s (t - s) * adjoint_sub_eq_smul_imaginary_unit n k (N s) +
      adjoint_sub_eq_smul_imaginary_unit n k (N s) * θ' s (t - s) * (1 - adjoint_sub_eq_smul_imaginary_unit n k (N s)))) s

def analytic_differential_condition_8 : Prop := finite_dimensional_space_principle fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  (O : Set B) (P : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), IsOpen O → (∀ t ∈ O, P t * P t = P t) →
  (∀ s ∈ O, norm_condition_at (fun t => P t - P s - ((1 - P s) * θ s (t - s) * P s + P s * θ' s (t - s) * (1 - P s))) s) →
    ∀ s ∈ O, ∃ G : B → A, G s = P s ∧ (∀ v, fderiv ℂ G s v = (1 - P s) * θ s v * P s) ∧
      ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ G t ∧ G t * P t = P t ∧ P t * G t = G t ∧ P s * G t = P s ∧ G t * P s = G t ∧
        ∀ v, (1 - P t) * fderiv ℂ G t v = (1 - P t) * θ t v * G t

def flat_graded_frame_cubic_remainder_bounds : Prop := finite_dimensional_space_principle fun B _ _ _ => ∀ (A : Type) [CStarAlgebra A] (n : ℕ) (O : Set B) (N : B → A)
  (θ : B → B →ₗ[ℂ] A) (U U' : B → A), FlatGradedFrame norm_condition_at n O N θ U U' → ∀ s ∈ O, ∃ (C : ℝ) (X Y : B → A),
    0 ≤ C ∧ X s = 1 ∧ Y s = 1 ∧ (∀ v, analytic_at_point (fun t => star (Y t) * θ t v * X t) s) ∧
    ∀ᶠ t in 𝓝 s, star (Y t) * X t = 1 ∧ star (Y t) * thi_100 n 0 (N t) = thi_100 n 0 (N s) * U' s * U t * thi_100 n 0 (N t) ∧
      ‖star (X t) * X t - (1 + θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s))‖ ≤ C * ‖t - s‖ ^ 3 ∧
      ‖star (Y t) * Y t - (1 - θ s (t - s) * star (θ s (t - s)) + star (θ s (t - s)) * θ s (t - s))‖ ≤ C * ‖t - s‖ ^ 3

def translated_frame_commutation : Prop := finite_dimensional_space_principle fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (n : ℕ)
  (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), TranslatedFrame n O N θ θ' → ∀ s ∈ O, ∀ v w,
    Commute (θ s v) (θ s w)

def analytic_differential_condition_13 : Prop := finite_dimensional_space_principle fun B _ _ _ => ∀ (n r : ℕ) (O : Set B) (N : B → Matrix (Fin r) (Fin r) ℂ)
  (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (U U' : B → Matrix (Fin r) (Fin r) ℂ), FlatGradedFrame entrywise_little_o_sub n O N θ U U' →
    CommutingNilpotentFamily n r O θ fun s => {Ω | (∀ᶠ t in 𝓝 s, N t *ᵥ Ω t = (n : ℂ) • Ω t) ∧ analytic_at_point (fun t => U t *ᵥ Ω t) s}

def finite_dimensional_matrix_predicate (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] (_n r : ℕ) (h_arg_10313 : Set B)
    (h_arg_3191 : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (h_arg_10689 : B → Set (B → Fin r → ℂ)), Prop) : Prop :=
  finite_dimensional_space_principle fun B _ _ _ => ∀ n r O θ 𝓗, CommutingNilpotentFamily n r O θ 𝓗 → p B n r O θ 𝓗

abbrev ev {r : ℕ} (x : Fin r → ℂ) : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 x

def nilpotent_family_inner_product_continuity : Prop := finite_dimensional_matrix_predicate fun _ _ _ _ n r O θ 𝓗 => CommutingNilpotentFamily n r O θ (fun s => {x | GeneralPosition_1 θ 𝓗 s x}) ∧ ∀ s ∈ O,
  (∀ v w, ContinuousAt (fun t => ⟪exi_110 (θ t v), exi_110 (θ t w)⟫_ℂ) s) ∧
    ∀ x ∈ 𝓗 s, ∀ y ∈ 𝓗 s, ContinuousAt (fun t => ⟪ev (x t), ev (y t)⟫_ℂ) s

def analytic_derivative_hypothesis : Prop := finite_dimensional_matrix_predicate fun B _ _ _ _ r O θ 𝓗 => ∀ (p : ℕ) (Φ : ℂ → B) (t₀ : ℂ) (x : Fin p → B → Fin r → ℂ),
  AnalyticAt ℂ Φ t₀ → Φ t₀ ∈ O → (∀ a, x a ∈ 𝓗 (Φ t₀) ∧ ∀ v, θ (Φ t₀) v *ᵥ x a (Φ t₀) = 0) →
  0 < vector_family_size (fun a => ev (x a (Φ t₀))) → local_growth_condition (fun t => vector_family_size fun a => ev (x a (Φ t))) t₀ 0

def analytic_differentiation_principle_1 : Prop := ∀ (n r p : ℕ) (N T : Matrix (Fin r) (Fin r) ℂ) (Y : Fin p → Matrix (Fin r) (Fin r) ℂ), analytic_order_condition n N →
  Nᴴ = N → DifferentialHeightData N T (-2) → Orthonormal ℂ (fun a => exi_110 (Y a)) → exi_110 T ∈ Submodule.span ℂ (Set.range fun a => exi_110 (Y a)) →
    4 / ((n : ℝ) + 1) ^ 2 * (‖exi_110 T‖ ^ 2 / r) ≤ ∑ a, ‖exi_110 (Tᴴ * Y a - Y a * Tᴴ)‖ ^ 2

def analytic_vector_family_local_growth : Prop := finite_dimensional_matrix_predicate fun B _ _ _ n r O θ _ =>
  ∀ (p : ℕ) (Φ : ℂ → B) (ξ : Fin p → ℂ → B) (t₀ : ℂ), AnalyticAt ℂ Φ t₀ → Φ t₀ ∈ O → (∀ a, AnalyticAt ℂ (ξ a) t₀) →
    0 < vector_family_size (fun a => exi_110 (θ (Φ t₀) (ξ a t₀))) →
      local_growth_condition (fun t => vector_family_size fun a => exi_110 (θ (Φ t) (ξ a t))) t₀ 0 ∧
      (θ (Φ t₀) (deriv Φ t₀) ∈ Submodule.span ℂ (Set.range fun a => θ (Φ t₀) (ξ a t₀)) →
        local_growth_condition (fun t => vector_family_size fun a => exi_110 (θ (Φ t) (ξ a t))) t₀
          (4 / ((n : ℝ) + 1) ^ 2 * (‖exi_110 (θ (Φ t₀) (deriv Φ t₀))‖ ^ 2 / r)))

def disc_derivative_norm_bound : Prop := finite_dimensional_matrix_predicate fun B _ _ _ n r O θ _ =>
  ∀ (Φ : ℂ → B) (t₀ t : ℂ) (R : ℝ), DifferentiableOn ℂ Φ (ball t₀ R) → Set.MapsTo Φ (ball t₀ R) O → t ∈ ball t₀ R →
    4 / ((n : ℝ) + 1) ^ 2 * (‖exi_110 (θ (Φ t) (deriv Φ t))‖ ^ 2 / r) ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

end ProjectiveVarieties_1.centralizes_rational_vector
