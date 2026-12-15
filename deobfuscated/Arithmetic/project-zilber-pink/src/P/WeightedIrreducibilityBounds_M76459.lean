import P.IsIntegralOfPrimeLocalTests_M50111

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.W
open Matrix Complex MvPolynomial MeasureTheory
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (Alg_100)

section
variable {A κ : Type} (X : Set A)
def Int (K : Set ℂ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop := ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧
  (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k) ∧ ∀ μ, (P.coeff m).coeff μ ∈ K) ∧
    ∀ y ∈ X, P.eval₂ (eval (b y)) (a y) = 0
structure WeightedIrreducibilityBounds (wt : κ → ℕ) (z : A → κ → ℂ) (e Δ Q : ℕ) (B : ℝ) : Prop where
  minimal_relation_of_independent_eval : ∀ j j' P P', IsWeightedHomogeneous wt P j → IsWeightedHomogeneous wt P' j' → (∀ y ∈ X, eval (z y) (P * P') = 0) →
    (∀ y ∈ X, eval (z y) P = 0) ∨ ∀ y ∈ X, eval (z y) P' = 0
  deg : ∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, IsWeightedHomogeneous wt (P i) j) →
    LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) → n ≤ Δ * (j + 1) ^ e
  homogeneous_system_of_integral_extension : ∃ S ⊆ X, (∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, BoundedAlgebraicInteger B (l ^ wt i * z y i)) ∧ ∀ j ≤ Q, ∀ P, IsWeightedHomogeneous wt P j →
    (∀ y ∈ S, eval (z y) P = 0) → ∀ y ∈ X, eval (z y) P = 0
def compatible_level_coordinates (b : A → κ → ℂ) : Prop := ∀ j P, IsHomogeneous P j → (∀ y ∈ X, eval (b y) P = 0) → P = 0
end
def galois_label_integrality_condition : Prop := ∀ (ι κ : Type) [Fintype κ] (a : ι → κ → ℂ) (B : ℝ) (ρ : ℕ), 0 ≤ B → (∀ i j, BoundedAlgebraicInteger B (a i j)) →
  (Set.range a).finrank ℂ ≤ ρ → ∀ x : κ → ℂ, (∀ i, a i ⬝ᵥ x = 0) → x ∈ Submodule.span ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, BoundedAlgebraicInteger (ρ * (B + ρ)) (v j)}
def differential_valuation_condition_3 : Prop := ∀ (A κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (B B' : ℝ) (k k' : ℕ) a (b : A → κ → ℂ)
  (c : A → κ' → ℂ), BoundedArithmeticTheta X B k a b → ((∀ i, BoundedArithmeticTheta X B' k' (b · i) c) → BoundedArithmeticTheta X (B + k * B') (k * k') a c) ∧
    BoundedArithmeticTheta X (k' * B) k (fun y => a y ^ k') (fun y i => b y i ^ k') ∧ BoundedArithmeticTheta X (k' * B) (k * k') (fun y => a y ^ k') b ∧
    (∀ d, BoundedAlgebraicInteger B' d → BoundedArithmeticTheta X (B + B') k (fun y => d * a y) b) ∧
    ∀ ρ : A → ℂ, BoundedArithmeticTheta X B k (fun y => ρ y ^ k * a y) fun y => ρ y • b y
def siegel_family_number_field_valuation_condition : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (a : A → ℂ) (b : A → κ → ℂ) (k Δ : ℕ) (B : ℝ),
  0 ≤ B → WeightedIrreducibilityBounds X (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ ((Δ + k + 2) ^ c) B →
  (∃ I : Fin (e + 1) → κ, compatible_level_coordinates X fun y => b y ∘ I) → Int X Set.univ k a b → ∃ d, d ≠ 0 ∧
    BoundedAlgebraicInteger ((Δ + k + Fintype.card κ + B + 2) ^ c) d ∧ BoundedArithmeticTheta X ((Δ + k + Fintype.card κ + B + 2) ^ c) k (fun y => d * a y) b

section
variable {e : ℕ} (t : Fin e → ℂ)
def valuation_comparison_at_level (O : ValuationSubring ℂ) : Prop := ∀ p : MvPolynomial (Fin e) ℂ, (∀ μ, p.coeff μ ∈ Alg_100) →
  (eval t p ∈ O ↔ ∀ μ, p.coeff μ ∈ O)
def hol_101 (L : ℕ) (C : ℝ) (a : ℂ) : Prop := ∀ σ : ℂ ≃+* ℂ, ∃ S : Set (Fin e → ℂ), L * volume S ≤ 1 ∧
  ∀ φ : ℂ ≃+* ℂ, (∀ x ∈ Alg_100, φ x = σ x) → ‖φ ∘ t‖ ≤ 1 → φ ∘ t ∉ S → ‖φ a‖ ≤ C
def Dual (δ : Fin e → Derivation ℚ ℂ ℂ) : Prop := ∀ i j, δ i (t j) = if i = j then 1 else 0
def exists_adic_lifting_threshold : Subfield ℂ := Alg_100 ⊔ Subfield.closure (Set.range t)
def derivation_field_condition (δ : Fin e → Derivation ℚ ℂ ℂ) (ν : ℕ) (E : Subfield ℂ) : Prop :=
  ∀ O, valuation_comparison_at_level t O → ∀ f ∈ E, ∀ j, ν * (δ j f / f) ∈ O
end
def ArithmeticProjectorData {κ : Type} (Q : ℕ) (x : κ → ℂ) (f : ℂ) : Prop := ∃ R : Polynomial (MvPolynomial κ ℂ), R.map (eval x) ≠ 0 ∧
  R.natDegree ≤ Q ∧ (∀ m, (R.coeff m).totalDegree ≤ Q ∧ ∀ μ, (R.coeff m).coeff μ ∈ Alg_100) ∧ R.eval₂ (eval x) f = 0
def Le {κ : Type} [Fintype κ] (B : ℝ) (w : ℕ) (a : ℂ) (b : κ → ℂ) : Prop :=
  (∀ (O : ValuationSubring ℂ) ρ, (∀ i, ρ * b i ∈ O) → ρ ^ w * a ∈ O) ∧ ∀ φ : ℂ ≃+* ℂ, ‖φ a‖ ≤ Real.exp B * ‖φ ∘ b‖ ^ w
def det_linear_evaluations_eq_det_mul_det {e : ℕ} (δ : Fin e → Derivation ℚ ℂ ℂ) (f : Fin e → ℂ) : ℂ := (Matrix.of fun i j => δ i (f j) / f j).det
def polynomial_bound_off_small_set_transfer : Prop := ∀ e, ∃ c : ℝ, ∀ (p : MvPolynomial (Fin e) ℂ) (S : Set (Fin e → ℂ)) (C : ℝ), 2 * volume S ≤ 1 →
  (∀ x, ‖x‖ ≤ 1 → x ∉ S → ‖eval x p‖ ≤ C) → ∀ x, ‖x‖ ≤ 1 → ‖eval x p‖ ≤ Real.exp (c * p.totalDegree) * C
def intermediate_field_valuation_condition_19 : Prop := ∀ e, ∃ c : ℝ, ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t →
  Int (Set.univ : Set Unit) Alg_100 k (fun _ => a) (fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)) → (∀ O, valuation_comparison_at_level t O → a ∈ O) →
  hol_101 t 2 (Real.exp B) a → BoundedArithmeticTheta (Set.univ : Set Unit) (B + c * k) k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def exists_common_zero_with_prescribed_values : Prop := ∀ e (t : Fin e → ℂ) δ, Dual t δ → derivation_field_condition t δ 1 (exists_adic_lifting_threshold t) ∧ ∀ (E : IntermediateField (exists_adic_lifting_threshold t) ℂ) (ν μ : ℕ)
  (E' : IntermediateField E ℂ), FiniteDimensional (exists_adic_lifting_threshold t) E → FiniteDimensional E E' → derivation_field_condition t δ ν E.toSubfield →
    (IsGalois E E' ∧ Module.finrank E E' ∣ μ ∨ (Module.finrank E E').factorial ∣ μ) → derivation_field_condition t δ (ν * μ) E'.toSubfield
def valuation_extension_condition_1 : Prop := ∃ c : ℝ, ∀ (g : ℂ → ℂ) (r : ℝ) (n : ℕ), 0 < r → DifferentiableOn ℂ g (Metric.ball 0 r) →
  (∀ s ∈ Metric.ball (0 : ℂ) r, g s ≠ 0) → (∀ v, {s ∈ Metric.ball (0 : ℂ) r | g s = v}.encard ≤ n) →
    r * ‖deriv g 0 / g 0‖ ≤ c * n
def valued_field_descent : Prop := ∀ e (p : MvPolynomial (Fin e) ℂ) (j : Fin e) (η : ℝ), p ≠ 0 → volume {x : Fin e → ℂ | ‖x‖ ≤ 1 ∧
  ∃ s : ℂ, ‖s‖ ≤ η ∧ eval (x + Pi.single j s) p = 0} ≤ ENNReal.ofReal (4 ^ e * p.totalDegree * η ^ 2)
def general_position_obstruction : Prop := ∀ e, ∃ c : ℕ, ∀ (t : Fin e → ℂ) δ Q L f j, Dual t δ → ArithmeticProjectorData Q t f → hol_101 t L ((Q + L + 2) ^ c) (δ j f / f)
def arithmetic_projector_data_comp_bound : Prop := ∀ e, ∃ c : ℕ, ∀ (κ : Type) (t : κ → ℂ) (x : Fin e → ℂ) Q f, (∀ i, ArithmeticProjectorData Q t (x i)) → ArithmeticProjectorData Q x f →
  ArithmeticProjectorData ((Q + 2) ^ c) t f

section
variable (D : IsHypersurfacePresentation)
abbrev differential_anticommutes_with_action : ℕ := mollify_support_and_fderiv D.L D.y₀
def AnalyticParametrization (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) : Prop := LinearIndependent ℂ β ∧ ∀ i, D.pm D.y₀ *ᵥ β i = β i
def deriv_eval_eq_sum_linear_coeff_mul_deriv (v : complex_coordinate_condition D.n ℂ) (f : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) : ℂ :=
  deriv (fun s : ℂ => f (Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • v))) 0
def exists_auxiliary_polynomial_degree_bound (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) (s : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D + 1) → ℂ) (y : complex_coordinate_condition D.n ℝ) : ℂ :=
  (Matrix.of fun j => (Fin.cons (s y j) fun i => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) (s · j) y : Fin (differential_anticommutes_with_action D + 1) → ℂ)).det
variable {r : ℕ} (M w : ℕ) (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ)
structure TaggedMatrixPreservation (Δ : ℕ) : Prop where
  pos : valuative_differential_condition D ∧ 0 < M ∧ 3 ∣ M ∧ 0 < w ∧ w + r ≤ Δ
  exists_valuation_comparison_family : ∀ i, D.OrthogonalTripotentDecomposition M w (z · i)
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, HomogeneousEliminationData (z y) (z y') → ∃ γ ∈ D.norm_kronecker_eq_mul M, y' = arithmeticAction_1 γ y
  scalar_eq_zero_of_tangent_relation : ∀ β, AnalyticParametrization D β → ∀ y ∈ D.X, ∃ J, exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ J) y ≠ 0
  int : ∀ M' k f, 0 < M' → D.OrthogonalTripotentDecomposition M' (w * k) f → Int D.X Set.univ k f z
  dim : ∀ M' k n (f : Fin n → complex_coordinate_condition D.n ℝ → ℂ), 0 < M' → (∀ i, D.OrthogonalTripotentDecomposition M' k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → n ≤ Δ * M' ^ D.n ^ 2 * (k + 1) ^ differential_anticommutes_with_action D
  homogeneous_dehomogenization_bound : ∀ β J, ∀ ε > 0, AnalyticParametrization D β → ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X \ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) K,
    ‖exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ J) y‖ ^ w ≤ ε * ‖z y‖ ^ (w * (differential_anticommutes_with_action D + 1) + 1)
  exists_nilpotent_stabilizer : ∀ y ∈ D.X, ∃ a, a ⬝ᵥ z y ≠ 0 ∧ ∀ ε > 0, ∃ K ⊆ D.X, IsCompact K ∧
    ∀ x ∈ D.X \ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) K, ‖a ⬝ᵥ z x‖ ≤ ε * ‖z x‖
  valuation_bound_of_matrix_estimates : ∀ k f g φ, D.OrthogonalTripotentDecomposition M k f → D.OrthogonalTripotentDecomposition M k g → D.DifferentiablePointGerm φ → (∀ y ∈ D.X, f y = φ y * g y) → (∀ y ∈ D.X, g y = 0) ∨
    ∀ y ∈ D.X, φ y = φ D.y₀
def coordinate_set_bound_1 (Q : ℕ) (S : Set (complex_coordinate_condition D.n ℝ)) : Prop := S ⊆ D.X ∧ ∀ k ≤ Q, ∀ f, D.OrthogonalTripotentDecomposition M k f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0
def CompatibleLieEmbedding (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) (lam : ℂ) (Q : ℕ) (B : ℝ) : Prop := AnalyticParametrization D β ∧ lam ≠ 0 ∧ ∃ S, coordinate_set_bound_1 D M Q S ∧ ∀ y ∈ S,
  ∃ l : ℂ, l ≠ 0 ∧ (∀ i, BoundedAlgebraicInteger B (l * z y i)) ∧ ∀ J, BoundedAlgebraicInteger B (l ^ (w * (differential_anticommutes_with_action D + 1) + 1) * (lam * exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ J) y ^ w))
def GeneralPosition_1 {κ : Type} (u : complex_coordinate_condition D.n ℝ → κ → ℂ) (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) (y : complex_coordinate_condition D.n ℝ)
    (δ : Fin (differential_anticommutes_with_action D) → Derivation ℚ ℂ ℂ) : Prop := y ∈ D.X ∧ SiegelGeometry.F.ideal_locus_condition u Alg_100 D.X ∧ D.X ⊆ SiegelGeometry.F.exists_column_choice_for_det_product D.X u Alg_100 y ∧
  ∀ i j k, u y k ≠ 0 → δ i (u y j / u y k) = deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) (fun x => u x j / u x k) y
def bounded_complex_frame (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) (lam : ℂ) (Δ : ℕ) (B : ℝ) : Prop := ∃ d, d ≠ 0 ∧ BoundedAlgebraicInteger B d ∧
  ∃ (J : Fin (differential_anticommutes_with_action D) → Fin r) (j₀ : Fin r), ∀ y δ, GeneralPosition_1 D z β y δ → ∃ n ≤ Δ, ∃ f : Fin n → Fin (differential_anticommutes_with_action D) → ℂ,
    (∀ a j, ArithmeticProjectorData Δ (fun i => z y (J i) / z y j₀) (f a j)) ∧ ∀ i, Le B w (d * z y i / lam) fun a => det_linear_evaluations_eq_det_mul_det δ (f a)
end
def affine_embedding_principle (P : ℕ → ∀ (D : IsHypersurfacePresentation) {r : ℕ}, ℕ → ℕ → (complex_coordinate_condition D.n ℝ → Fin r → ℂ) → ℕ → Prop) : Prop :=
  ∀ n, ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) r M w (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) Δ, D.n ≤ n → M ≤ Δ → TaggedMatrixPreservation D M w z Δ → P c D M w z Δ
def analytic_continuation_condition_1 : Prop := affine_embedding_principle fun c D _ M _ _ Δ => ∀ (k r' n : ℕ) (u : complex_coordinate_condition D.n ℝ → Fin r' → ℂ) (h g : complex_coordinate_condition D.n ℝ → Fin n → ℂ) (k' : ℕ)
  S (B : ℝ), 0 ≤ B → coordinate_set_bound_1 D M (k + k') S → (∀ i, D.OrthogonalTripotentDecomposition M k (u · i)) → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ j, D.OrthogonalTripotentDecomposition M k' (g · j) ∧ ∃ a, ∀ y ∈ D.X, h y j = a ⬝ᵥ u y) → (∀ y ∈ D.X, h y ≠ 0 ∧ ∃ s : ℂ, g y = s • h y) →
  (∃ y ∈ D.X, g y ≠ 0) → (∀ y ∈ S, bounded_complex_family B (u y) ∧ (g y ≠ 0 → bounded_complex_family B (g y))) → ∃ (lam : ℂ) (a : Fin n → Fin r' → ℂ), lam ≠ 0 ∧
    (∀ j i, BoundedAlgebraicInteger ((Δ + k + n + B + 2) ^ c) (a j i)) ∧ ∀ y ∈ D.X, ∀ j, lam * h y j = a j ⬝ᵥ u y
def analytic_continuation_hypothesis : Prop := affine_embedding_principle fun c D _ M w z Δ => ∀ r' (u : complex_coordinate_condition D.n ℝ → Fin r' → ℂ) β Q S (B : ℝ), 0 ≤ B → AnalyticParametrization D β →
  (Δ + 2) ^ c ≤ Q → coordinate_set_bound_1 D M Q S → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ f, D.OrthogonalTripotentDecomposition M (w * (w * (differential_anticommutes_with_action D + 1) + 1)) f ↔ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ u y) → (∀ y ∈ S, bounded_complex_family B (z y) ∧ bounded_complex_family B (u y)) →
    ∃ lam, CompatibleLieEmbedding D M w z β lam Q ((Δ + B + 2) ^ c)
def valuation_extension_condition_148 : Prop := affine_embedding_principle fun _ D r M _ z _ => ∀ β, AnalyticParametrization D β → ∀ y ∈ D.X, ∃ A : Matrix (Fin (differential_anticommutes_with_action D + 1)) (Fin r) ℂ,
  (∀ i, Int D.X Set.univ 1 (z · i) fun x => A *ᵥ z x) ∧ (∀ x ∈ D.X, HomogeneousEliminationData (A *ᵥ z x) (A *ᵥ z y) →
    exists_auxiliary_polynomial_degree_bound D β (fun x => A *ᵥ z x) x ≠ 0) ∧ ∃ K ⊆ D.X, IsCompact K ∧ ∀ᶠ p in nhds (A *ᵥ z y), ∀ x ∈ D.X,
      HomogeneousEliminationData (A *ᵥ z x) p → x ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) K
def valuation_subring_cover_condition : Prop := affine_embedding_principle fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → CompatibleLieEmbedding D M w z β lam ((Δ + 2) ^ c) B →
  ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, AnalyticLocalSection D z Ξ ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ ∃ d, d ≠ 0 ∧
    BoundedAlgebraicInteger ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) d ∧ BoundedArithmeticTheta D.X ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c)
      (w * (differential_anticommutes_with_action D + 1) + 1) (fun y => d * (lam * exists_auxiliary_polynomial_degree_bound D β s y ^ w)) s
def valuation_cover_condition_1 (exists_finite_valuation_cover_2 : Bool) : Prop := affine_embedding_principle fun c D _ M w z Δ => (exists_finite_valuation_cover_2 → ∃ K ⊆ D.X, IsCompact K ∧ D.X ⊆ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) K) →
  ∀ β lam (B : ℝ), 0 ≤ B → CompatibleLieEmbedding D M w z β lam ((Δ + 2) ^ c) B → bounded_complex_frame D w z β lam ((Δ + 2) ^ c) ((Δ + B + 2) ^ c)
def integral_lift_analytic_polynomial_hypothesis : Prop := ∀ e, ∃ c : ℕ, ∀ (p : MvPolynomial (Fin e) ℂ) (Q : ℕ) (B : ℝ), p ≠ 0 → p.totalDegree ≤ Q → 0 ≤ B →
  (∀ μ, BoundedAlgebraicInteger B (p.coeff μ)) → ∃ (U : Matrix (Fin e) (Fin e) ℤ) (q : Fin e → MvPolynomial (Fin e) ℂ), U.det = 1 ∧
    (∀ i j, |U i j| ≤ (Q + 2) ^ c) ∧ (∀ j, q j ≠ 0 ∧ (q j).totalDegree ≤ (Q + 2) ^ c ∧ (∀ i, j < i → (q j).degreeOf i = 0) ∧
      ∀ μ, BoundedAlgebraicInteger ((Q + B + 2) ^ c) ((q j).coeff μ)) ∧ ∀ x, (∀ j, eval x (q j) ≠ 0) → ∃ (ρ : Fin e → ℂ)
      (ψ : (Fin e → ℂ) → Fin e → ℂ), (∀ j, eval (Function.update x j (ρ j)) (q j) = 0) ∧ ψ 0 = x ∧
      DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧ (∀ v ∈ Metric.ball 0 1, eval (U.map (Int.cast : ℤ → ℂ) *ᵥ ψ v) p ≠ 0) ∧
      ∏ j, ‖x j - ρ j‖ ≤ (Q + 2) ^ c * ‖(fderiv ℂ ψ 0).det‖

def exists_fraction_of_adjoin_eq {κ : Type} (x : κ → ℂ) : Subfield ℂ := Alg_100 ⊔ Subfield.closure (Set.range fun p : κ × κ => x p.1 / x p.2)
def InvariantPolynomialCorrespondence {A κ κ' : Type} (X : Set A) (a : A → κ → ℂ) (b : A → κ' → ℂ) (ν : ℕ) : Prop :=
  SiegelGeometry.F.ideal_locus_condition (fun y (p : κ × κ') => a y p.1 * b y p.2) Alg_100 X ∧ ∀ y ∈ X,
    X ⊆ SiegelGeometry.F.exists_column_choice_for_det_product X (fun y (p : κ × κ') => a y p.1 * b y p.2) Alg_100 y → ∃ E : IntermediateField (exists_fraction_of_adjoin_eq (b y)) ℂ,
      FiniteDimensional (exists_fraction_of_adjoin_eq (b y)) E ∧ IsGalois (exists_fraction_of_adjoin_eq (b y)) E ∧ Module.finrank (exists_fraction_of_adjoin_eq (b y)) E ∣ ν ∧ exists_fraction_of_adjoin_eq (a y) ≤ E.toSubfield
def theta_valuation_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ (D D' : IsHypersurfacePresentation) r r' M M' w w' (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) Δ (N : ℕ), 0 < N →
  TaggedMatrixPreservation D M w z Δ → TaggedMatrixPreservation D' M' w' z' Δ → integral_matrix_candidates D M w ((S.C D).θ M) z → integral_matrix_candidates D' M' w' ((S.C D').θ M') z' →
  ∃ ν, 0 < ν ∧ ν ≤ (N ^ 2 * (scaled_mul_mem_filtration D.L ℤ).det.natAbs * (scaled_mul_mem_filtration D'.L ℤ).det.natAbs * M * M') ^ D.n ^ 2 ∧ ∀ α, D'.OrderedFamilyIso D α →
    (∀ i k, (α i k).den ∣ N) → InvariantPolynomialCorrespondence D'.X (fun y => z (aeval_eq_zero_iff_of_prime_relation α y)) z' ν ∧ InvariantPolynomialCorrespondence D'.X z' (fun y => z (aeval_eq_zero_iff_of_prime_relation α y)) ν
def intermediate_field_valuation_condition_73 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : IsHypersurfacePresentation) (r r' M M' w w' : ℕ) (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) (Δ : ℕ) β β' lam h_loc_24045
  (B : ℝ) (N ν : ℕ), D.n ≤ n → M ≤ Δ → M' ≤ Δ → |(scaled_mul_mem_filtration D.L ℤ).det| ≤ Δ → |(scaled_mul_mem_filtration D'.L ℤ).det| ≤ Δ → 0 ≤ B → 0 < N → 0 < ν →
  TaggedMatrixPreservation D M w z Δ → TaggedMatrixPreservation D' M' w' z' Δ → CompatibleLieEmbedding D M w z β lam ((Δ + 2) ^ c) B → CompatibleLieEmbedding D' M' w' z' β' h_loc_24045 ((Δ + 2) ^ c) B →
  ∃ d, d ≠ 0 ∧ BoundedAlgebraicInteger ((Δ + B + Real.log (N * ν) + 2) ^ c) d ∧ ∀ α, D'.OrderedFamilyIso D α → (∀ i k, (α i k).den ∣ N) →
    InvariantPolynomialCorrespondence D'.X (fun y => z (aeval_eq_zero_iff_of_prime_relation α y)) z' ν → InvariantPolynomialCorrespondence D'.X z' (fun y => z (aeval_eq_zero_iff_of_prime_relation α y)) ν →
      ∃ j, D'.DifferentiablePointGerm j ∧ LieFactorIsomorphism D'.X ((Δ + B + Real.log (N * ν) + 2) ^ c) d w' w (fun y => j y • z (aeval_eq_zero_iff_of_prime_relation α y)) z'
def analytic_map_differential_bound : Prop := affine_embedding_principle fun c D _ M _ _ Δ => ∀ (k k' n n' r' : ℕ) (a : complex_coordinate_condition D.n ℝ → Fin n → ℂ) (b : complex_coordinate_condition D.n ℝ → Fin n' → ℂ)
  (u : complex_coordinate_condition D.n ℝ → Fin r' → ℂ) S (B : ℝ), 0 ≤ B → 0 < k → 0 < k' → k + k' + n + n' ≤ Δ → coordinate_set_bound_1 D M ((Δ + 2) ^ c) S → (∀ i, D.OrthogonalTripotentDecomposition M k (a · i)) →
  (∀ i, D.OrthogonalTripotentDecomposition M k' (b · i)) → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ f, D.OrthogonalTripotentDecomposition M (k * k') f ↔ ∃ x, ∀ y ∈ D.X, f y = x ⬝ᵥ u y) → (∀ i, Int D.X Set.univ k' (u · i) a ∧ Int D.X Set.univ k (u · i) b) →
  (∃ I : Fin (differential_anticommutes_with_action D + 1) → _, compatible_level_coordinates D.X fun y => b y ∘ I) → (∀ y ∈ D.X, b y ≠ 0) →
  (∀ y ∈ S, bounded_complex_family B (a y) ∧ bounded_complex_family B (b y) ∧ bounded_complex_family B (u y)) → ∃ d ρ : ℂ, d ≠ 0 ∧ BoundedAlgebraicInteger ((Δ + B + 2) ^ c) d ∧
    LieFactorIsomorphism D.X ((Δ + B + 2) ^ c) d k' k (fun y => ρ • a y) b
def valuation_frame_condition_3 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : IsHypersurfacePresentation) (X : ℕ), D.n ≤ n → valuative_differential_condition D → valuative_differential_condition D' → |(scaled_mul_mem_filtration D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : IsHypersurfacePresentation, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, bounded_presentation_embedding D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.OrderedFamilyIso D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, valuative_differential_condition p.1 ∧ p.1.n = D.n ∧ bounded_presentation_embedding D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, determinant_product_equations p.1 p.2 t' t → AffineLieMorphism D' B (t' 0) l' →
      aeval_eq_zero_iff_of_prime_relation l' y = y → GermExpressionBound D' B y → ∃ l, AffineLieMorphism p.1 ((X + B + 2) ^ c) (t 0) l ∧ aeval_eq_zero_iff_of_prime_relation l (aeval_eq_zero_iff_of_prime_relation p.2 y) = aeval_eq_zero_iff_of_prime_relation p.2 y ∧
        GermExpressionBound p.1 ((X + B + 2) ^ c) (aeval_eq_zero_iff_of_prime_relation p.2 y)) ∧ ∃ j, D'.DifferentiablePointGerm j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, TaggedMatrixPreservation p.1 M w z Δ →
        (∀ i, D'.OrthogonalTripotentDecomposition M (e * w) fun y => j y ^ w * z (aeval_eq_zero_iff_of_prime_relation p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.OrthogonalTripotentDecomposition M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (aeval_eq_zero_iff_of_prime_relation p.2 y)
def valuation_extension_assumption : Prop := ∀ n w₀, 0 < w₀ → ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) (X M : ℕ), D.n ≤ n → 2 ≤ differential_anticommutes_with_action D → valuative_differential_condition D → |(scaled_mul_mem_filtration D.L ℤ).det| ≤ X → 0 < M →
  3 ∣ M → M ≤ X → ∃ w, w₀ ∣ w ∧ ∀ r (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ), LinearIndependent ℂ (fun i (y : D.X) => z y i) →
    (∀ f, D.OrthogonalTripotentDecomposition M w f ↔ D.DifferentiablePointGerm f ∧ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ z y) → (∀ i, D.OrthogonalTripotentDecomposition M w (z · i)) → TaggedMatrixPreservation D M w z ((X + 2) ^ c)
def even_theta_relations_compatible (S : DerivationEmbeddingInvariance) : Prop := (∀ D₀, hypersurface_valuation_condition D₀ → valuative_differential_condition D₀ → 2 ≤ differential_anticommutes_with_action D₀) → valuation_extension_assumption → even_theta_independence S → theta_valuation_condition S → differential_valuation_condition_3 → analytic_continuation_hypothesis → valuation_subring_cover_condition → intermediate_field_valuation_condition_73 → analytic_map_differential_bound →
  valuation_frame_condition_3 → even_theta_size_condition S

end finite_scale_index.W
