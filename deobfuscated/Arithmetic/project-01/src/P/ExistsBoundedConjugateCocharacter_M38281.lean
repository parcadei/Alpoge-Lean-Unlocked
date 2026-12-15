import P.IterateGrowthBounds_M32675
import P.NormKroneckerEqMul_M93258
import P.IndependentResidueFamily_M61831

set_option autoImplicit false
noncomputable section
namespace Ana_100.Z
open MeasureTheory Filter Topology Metric Set MvPolynomial Ana_100.K ValuedFieldExtensions_6
open scoped NNReal ENNReal
open Function (Injective update)
open AnalyticRegularity_2.has_normalized_inverse_data (period_solution_locus ControlledFiberMap analytic_on_complex_ball)
open AnalyticExtension.SubspaceDivisorData (E GradedFractionGenerators con_100)

section differential_membership_iff
variable {ι : Type} [Fintype ι] {k : ℕ}
def RelationTerm (k : ℕ) (Z : Set (ι → ℂ)) : Prop := ∃ (p : Ideal (MvPolynomial ι ℂ)) (σ : MvPolynomial ι ℂ), p.IsPrime ∧ σ ∉ p ∧
  Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ p) = k ∧ Z = {x ∈ period_solution_locus p | eval x σ ≠ 0}
def polynomial_family_relation (Z : Set (ι → ℂ)) (P : MvPolynomial ι ℂ) : Prop := ∃ x ∈ Z, eval x P ≠ 0
def exists_common_exceptional_integer (Z : Set (ι → ℂ)) (P : MvPolynomial ι ℂ) : Set (ι → ℂ) := {x ∈ Z | eval x P ≠ 0}
def ev {μ : Type} (q : μ → MvPolynomial ι ℂ) (x : ι → ℂ) : μ → ℂ := fun j => eval x (q j)
def ScaledLaurentMonomialData (Z : Set (ι → ℂ)) (D : Set (E k)) (γ : E k → ι → ℂ) : Prop := analytic_image_condition D γ Z ∧ IsPreconnected D ∧ InjOn γ D ∧
  (∀ z ∈ D, Injective (fderiv ℂ γ z)) ∧ ∀ P, polynomial_family_relation Z P → polynomial_family_relation (γ '' D) P
def RationalMatrixFamilyBounds (Z : Set (ι → ℂ)) (u : (ι → ℂ) → ℝ) : Prop := ContinuousOn u Z ∧ (∃ C : ℝ, ∀ x ∈ Z, u x ≤ C * exists_local_analytic_test x + C) ∧
  ∃ w : ℕ → (ι → ℂ) → ℝ, box_parametrization_principle fun κ _ _ => ∀ (D : Set (κ → ℂ)) γ, analytic_image_condition D γ Z → EventuallyRingHom D (u ∘ γ) (w · ∘ γ)
def measure_coordinate_condition (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) (m : Measure (ι → ℂ)) : Prop := m Zᶜ = 0 ∧ (∀ P, polynomial_family_relation Z P → m {x | eval x P = 0} = 0) ∧
  ∀ D γ, ScaledLaurentMonomialData Z D γ → ∀ A ⊆ D, MeasurableSet A → m (γ '' A) = map_tensor_action_1 D (u · ∘ γ) A
def tendsto_padic_of_pow_dvd_sub (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) : Measure (ι → ℂ) := Classical.epsilon (measure_coordinate_condition Z u)
def ThetaAdditionLaw {μ : Type} [Fintype μ] (Z : Set (ι → ℂ)) (π : (ι → ℂ) → μ → ℂ) (Z' : Set (μ → ℂ)) : Prop := MapsTo π Z Z' ∧ (∀ P, polynomial_family_relation Z' P → polynomial_family_relation (π '' Z) P) ∧
  ∃ (q : μ → MvPolynomial ι ℂ) (b : MvPolynomial ι ℂ), ∀ x ∈ Z, eval x b ≠ 0 ∧ π x = (eval x b)⁻¹ • ev q x
def galois_valuation_estimate (o : ι) (x : ι → ℂ) : ι → ℂ := (x o)⁻¹ • x
def height_estimate_of_quartic_duplication (p : Ideal (MvPolynomial ι ℂ)) (o : ι) : Set (ι → ℂ) := {x ∈ period_solution_locus p | x o = 1}
def analytic_ideal_condition_1 (r : ℕ) (p : Ideal (MvPolynomial ι ℂ)) (o : ι) : Prop := p.IsPrime ∧ Hom p ∧ X o ∉ p ∧ Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ p) = (r + 1 : ℕ)
end differential_membership_iff
def uniform_analytic_principle (P : ∀ {ι : Type} [Fintype ι] (k : ℕ), Set (ι → ℂ) → Prop) : Prop := ∀ (ι : Type) [Fintype ι] k (Z : Set (ι → ℂ)), RelationTerm k Z → P k Z

def cocharacter_continuity_condition : Prop := (uniform_analytic_principle fun {ι _} k Z => (∀ P, polynomial_family_relation Z P → RelationTerm k (exists_common_exceptional_integer Z P)) ∧ ∃ p y N w, ∃ C : ℝ, 0 < N ∧ Z ⊆ period_solution_locus p ∧ ControlledFiberMap p ⊥ (ev (μ := Fin k) y) N w ∧
    polynomial_family_relation Z (bind₁ y w) ∧ exists_common_exceptional_integer (period_solution_locus p) (bind₁ y w) ⊆ Z ∧ (∀ P, polynomial_family_relation Z P ↔ P ∉ p) ∧ ∀ x ∈ period_solution_locus p, exists_local_analytic_test x ≤ C * exists_local_analytic_test (ev y x) + C) ∧
  ∀ (ι : Type) [Fintype ι] r p (o : ι), analytic_ideal_condition_1 r p o → RelationTerm r (height_estimate_of_quartic_duplication p o) ∧ ∀ m P, P.IsHomogeneous m → (polynomial_family_relation (height_estimate_of_quartic_duplication p o) P ↔ P ∉ p)
def cocharacter_continuation_condition : Prop := uniform_analytic_principle fun _ Z => ∀ P, polynomial_family_relation Z P → Z ⊆ closure (exists_common_exceptional_integer Z P) ∧ ∃ w, polynomial_family_relation Z w ∧ P ∣ w ∧ IsPreconnected (exists_common_exceptional_integer Z w)
def continuous_analytic_condition : Prop := ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)), (∀ u v (c : ℝ≥0) (a : ℝ), RationalMatrixFamilyBounds Z u → RationalMatrixFamilyBounds Z v → RationalMatrixFamilyBounds Z (fun x => u x + c * v x + a) ∧ RationalMatrixFamilyBounds Z (u ⊔ v)) ∧
  (∀ (μ : Type) [Fintype μ] (q : μ → MvPolynomial ι ℂ), (∀ x ∈ Z, ev q x ≠ 0) → RationalMatrixFamilyBounds Z (homogeneous_gluing_base_change ∘ ev q)) ∧
  ∀ (u : ℕ → (ι → ℂ) → ℝ) v, (∀ l, RationalMatrixFamilyBounds Z (u l) ∧ box_parametrization_principle fun κ _ _ => ∀ (D : Set (κ → ℂ)) γ, analytic_image_condition D γ Z → coordinate_neighborhood D (u l ∘ γ)) → TendstoUniformlyOn u v atTop Z → RationalMatrixFamilyBounds Z v
def Loc {ι : Type} [Fintype ι] {k : ℕ} (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) : Prop := ∀ (D : Set (E k)) γ, analytic_image_condition D γ Z → AffineRelationSystem D (u · ∘ γ)
def cocharacter_analytic_continuation : Prop := uniform_analytic_principle fun {ι _} k Z => (∀ u : Fin k → _, Loc Z u → measure_coordinate_condition Z u (tendsto_padic_of_pow_dvd_sub Z u)) ∧ ∀ (m m' : Measure (ι → ℂ)) (O : Set (ι → ℂ)) Q, IsOpen O → polynomial_family_relation Z Q → m Zᶜ = 0 →
  (∀ P, polynomial_family_relation Z P → m {x | eval x P = 0} = 0) → (∀ (D : Set (E k)) γ, ScaledLaurentMonomialData Z D γ → MapsTo γ D (exists_common_exceptional_integer O Q) → ∀ A ⊆ D, MeasurableSet A → m (γ '' A) ≤ m' (γ '' A)) →
    m.restrict O ≤ m'
def analytic_continuity_condition_24 : Prop := uniform_analytic_principle fun {ι _} k Z => ∀ p y N w, p.IsPrime → ControlledFiberMap p ⊥ (ev (μ := Fin k) y) N w → Z = exists_common_exceptional_integer (period_solution_locus p) (bind₁ y w) → ∀ (K : Set (ι → ℂ)) (u u' : Fin k → _),
  IsCompact K → K ⊆ Z → (∀ i, RationalMatrixFamilyBounds Z (u i) ∧ RationalMatrixFamilyBounds Z (u' i) ∧ EqOn (u i) (u' i) (Z \ K)) → tendsto_padic_of_pow_dvd_sub Z u K = tendsto_padic_of_pow_dvd_sub Z u' K
def analytic_continuation_condition_12 : Prop := uniform_analytic_principle fun k Z => ∀ u u' : Fin k → _, (∀ i, RationalMatrixFamilyBounds Z (u i) ∧ RationalMatrixFamilyBounds Z (u' i) ∧ ∃ C : ℝ, ∀ x ∈ Z, u i x ≤ u' i x + C) →
  tendsto_padic_of_pow_dvd_sub Z u univ ≤ tendsto_padic_of_pow_dvd_sub Z u' univ ∧ tendsto_padic_of_pow_dvd_sub Z u' univ ≠ ⊤
def monomial_parameter_count_condition : Prop := uniform_analytic_principle fun k Z => ∀ u u' a b (g C : ℝ) (ε : ℝ≥0), RationalMatrixFamilyBounds Z u → RationalMatrixFamilyBounds Z u' → RationalMatrixFamilyBounds Z a → RationalMatrixFamilyBounds Z b →
  (∀ x ∈ Z, |u x - u' x| ≤ g ∧ a x ≤ ε * u' x + C ∧ b x ≤ ε * u' x + C) → (tendsto_padic_of_pow_dvd_sub Z fun _ : Fin k => u).real {x | g < a x - b x} ≤
    (tendsto_padic_of_pow_dvd_sub Z fun _ : Fin k => u').real {x | -g ≤ a x - b x} + ((1 + ε) ^ k - 1) * (tendsto_padic_of_pow_dvd_sub Z fun _ : Fin k => u').real univ
def polynomial_boundedness : Prop := uniform_analytic_principle fun k Z => uniform_analytic_principle fun j Z' => ∀ π, ThetaAdditionLaw Z π Z' → (∀ (D : Set (E k)) γ, ScaledLaurentMonomialData Z D γ → (∀ z ∈ D, exi_111 (π ∘ γ) z ≤ j) ∧ ∃ z ∈ D, exi_111 (π ∘ γ) z = j) ∧
  (j = k → (∀ P, polynomial_family_relation Z P → ∃ Q, polynomial_family_relation Z' Q ∧ ∀ x ∈ Z, eval x P = 0 → eval (π x) Q = 0) ∧
    ∃ (N : ℕ) (Q : _), 0 < N ∧ polynomial_family_relation Z' Q ∧ ∀ y ∈ exists_common_exceptional_integer Z' Q, {x ∈ Z | π x = y}.encard = N)
def local_continuity_condition_1 : Prop := uniform_analytic_principle fun k Z => ∀ (μ : Type) [Fintype μ] (Z' : Set (μ → ℂ)) π (u : Fin k → _), RelationTerm k Z' → ThetaAdditionLaw Z π Z' → Loc Z' u → ∀ g, Measurable g →
  ∫⁻ x, g x ∂tendsto_padic_of_pow_dvd_sub Z (u · ∘ π) = ∫⁻ y, ∑' x : {x ∈ Z | π x = y}, g x ∂tendsto_padic_of_pow_dvd_sub Z' u
def signed_level_modular_matrix_condition : Prop := uniform_analytic_principle fun k Z => uniform_analytic_principle fun j Z' => ∀ (μ : Type) [Fintype μ] (Z₀ : Set (μ → ℂ)) π π₀ (s : Finset (Fin k)), RelationTerm k Z₀ → ThetaAdditionLaw Z π Z' → ThetaAdditionLaw Z π₀ Z₀ →
  (tendsto_padic_of_pow_dvd_sub Z (fun i => if i ∈ s then exists_local_analytic_test ∘ π else exists_local_analytic_test ∘ π₀) = 0 ↔ j < s.card)
def cocharacter_analytic_extension_condition : Prop := ∀ (T : DerivationEmbeddingInvariance ℂ) G, GradedFractionGenerators T G → ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)) q, MapsTo (ev q) Z (con_100 T) → RationalMatrixFamilyBounds Z (G ∘ ev q)

variable (S : DerivationEmbeddingInvariance ℂ) (G : (S.ι → ℂ) → ℝ) (o : S.ι)
def exists_bounded_conjugate_cocharacter (r : ℕ) (p : Ideal S.R) : Measure (S.ι → ℂ) := (tendsto_padic_of_pow_dvd_sub (height_estimate_of_quartic_duplication p o) (fun _ : Fin r => G) univ)⁻¹ • tendsto_padic_of_pow_dvd_sub (height_estimate_of_quartic_duplication p o) fun _ : Fin r => G
def fif_100 (n : ℕ) (x : S.ι → ℂ) : S.ι → ℂ := galois_valuation_estimate o (S.cont_diff_at_complex_linear_apply^[n] x)
def ideal_rank_condition (r : ℕ) (p : Ideal S.R) : Prop := ∃ φ : ℕ → ℕ, StrictMono φ ∧
  measure_convergence_on univ atTop (fun M => (φ M : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.range (φ M), (exists_bounded_conjugate_cocharacter S G o r p).map (fif_100 S o n)) (exists_bounded_conjugate_cocharacter S G o (S.n - 1) S.I)
def FilteredRationalSection {r : ℕ} (p : Ideal S.R) (n : ℕ) (l : (S.ι → ℂ) →L[ℂ] E r) (c : E r) (e C : ℝ) (s : E r → S.ι → ℂ) : Prop := analytic_on_complex_ball s c e ∧
  ∀ w ∈ ball c e, s w ∈ height_estimate_of_quartic_duplication p o ∧ fif_100 S o n (s w) o = 1 ∧ l (fif_100 S o n (s w)) = w ∧ ‖fif_100 S o n (s w)‖ ≤ C
def rel_101 : Prop := ∀ (S : DerivationEmbeddingInvariance ℂ) G o r p, GradedFractionGenerators S G → S.I ≤ p → analytic_ideal_condition_1 r p o → ∃ L : Finset ((S.ι → ℂ) →L[ℂ] E r),
  (∃ C : ℕ, ∀ n, ∀ l ∈ L, ∀ᵐ w, {x ∈ height_estimate_of_quartic_duplication p o | fif_100 S o n x o = 1 ∧ l (fif_100 S o n x) = w}.encard ≤ (C * S.d ^ (n * r) : ℕ)) ∧
  ∀ R ε : ℝ, 0 < ε → ∃ e > (0 : ℝ), ∃ C : ℝ, ∀ n, (exists_bounded_conjugate_cocharacter S G o r p).real {x | fif_100 S o n x o = 1 ∧ ‖fif_100 S o n x‖ ≤ R ∧
    ¬ ∃ l ∈ L, ∃ s, FilteredRationalSection S o p n l (l (fif_100 S o n x)) e C s ∧ s (l (fif_100 S o n x)) = x} ≤ ε
def cocharacter_continuity_condition_1 : Prop := ∀ (S : DerivationEmbeddingInvariance ℂ) o r p, S.I ≤ p → analytic_ideal_condition_1 r p o → ∃ g : (S.ι → ℂ) ≃L[ℂ] S.ι → ℂ, ∀ n (φ : Fin r ↪ S.ι), X o ∉ S.push^[n] p →
  ∃ N w, 0 < N ∧ ControlledFiberMap p ⊥ (fun x => (Fin.cons (S.cont_diff_at_complex_linear_apply^[n] x o) (g (S.cont_diff_at_complex_linear_apply^[n] x) ∘ φ) : E (r + 1))) N w ∧
    ∀ x ∈ period_solution_locus p, S.cont_diff_at_complex_linear_apply^[n] x o = 0 → g (S.cont_diff_at_complex_linear_apply^[n] x) ∘ φ = 0 → x = 0
def coordinate_ratio_analyticity_and_matrix_ode : Prop := uniform_analytic_principle fun {ι _} k Z => ∃ c : ℕ, ∀ (m : ℕ) (q : Fin k → _) b, 1 ≤ m → (∀ i, (q i).totalDegree ≤ m) → b.totalDegree ≤ m → polynomial_family_relation Z b →
  ThetaAdditionLaw (exists_common_exceptional_integer Z b) (fun x => (eval x b)⁻¹ • ev q x) univ → ∃ δ, polynomial_family_relation Z δ ∧ b ∣ δ ∧ δ.totalDegree ≤ c * m ∧ ∃ Isr_100 : E k → MvPolynomial ι ℂ → MvPolynomial ι ℂ,
    (∀ v P, (Isr_100 v P).totalDegree ≤ P.totalDegree + c * m) ∧ ∀ x ∈ exists_common_exceptional_integer Z δ, ∃ s : E k → ι → ℂ, ∃ z, AnalyticAt ℂ s z ∧ s z = x ∧ map s (𝓝 z) = 𝓝[Z] x ∧
      (∀ᶠ w in 𝓝 z, (eval (s w) b)⁻¹ • ev q (s w) = w) ∧ ∀ v P, eval x δ * fderiv ℂ (fun w => eval (s w) P) z v = eval x (Isr_100 v P)
def continuous_analytic_family_condition : Prop := ∃ Γ : Finset ℂ, ∀ R : ℝ, ∃ A ≥ (1 : ℝ), ∀ (e : ℝ) (φ : ℂ → ℂ), AnalyticOnNhd ℂ φ (ball 0 e) → (∀ τ ∈ ball (0 : ℂ) e, φ τ ∉ Γ) → ‖φ 0‖ ≤ R →
  ∀ τ ∈ ball (0 : ℂ) (e / A), ‖φ τ‖ ≤ A
def exists_unique_power_series_lift {k : ℕ} (φ : E k → ℂ) (c v : E k) (j : ℕ) : ℂ := iteratedDeriv j (fun τ : ℂ => φ (c + τ • v)) 0 / j.factorial
def intermediate_field_matrix_condition_4 : Prop := ∀ k, ∃ A ≥ (1 : ℝ), ∀ (φ : E k → ℂ) c (t : ℝ), 0 < t → AnalyticAt ℂ φ c → (∀ j, Continuous (exists_unique_power_series_lift φ c · j)) ∧
  (volume (ball (0 : E k) 1) ≤ 2 * volume {v ∈ ball (0 : E k) 1 | ∀ j ≥ 1, ‖exists_unique_power_series_lift φ c v j‖ ≤ t ^ j} → ∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖exists_unique_power_series_lift φ c v j‖ ≤ (A * t) ^ j) ∧
  ((∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖exists_unique_power_series_lift φ c v j‖ ≤ t ^ j) → ∃ ψ, analytic_on_complex_ball ψ c (1 / (2 * t)) ∧ ψ =ᶠ[𝓝 c] φ ∧ ∀ w ∈ ball c (1 / (2 * t)), ‖ψ w - φ c‖ ≤ 1)
def PolynomialExpressionBound {ι μ : Type} [Fintype ι] {k : ℕ} (Z : Set (ι → ℂ)) (π : (ι → ℂ) → E k) (ψ : (ι → ℂ) → μ → ℂ) (t : ℝ) (x : ι → ℂ) : Prop := ∃ s, AnalyticAt ℂ s (π x) ∧ s (π x) = x ∧
  (∀ᶠ w in 𝓝 (π x), s w ∈ Z ∧ π (s w) = w) ∧ ∀ i, ∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖exists_unique_power_series_lift (fun w => ψ (s w) i) (π x) v j‖ ≤ t ^ j
def definable_chart_fiber_condition {ι μ : Type} [Fintype ι] (q : μ → MvPolynomial ι ℂ) (b : MvPolynomial ι ℂ) (x : ι → ℂ) : μ → ℂ := (eval x b)⁻¹ • ev q x
def intermediate_field_ideal_condition_2 : Prop := uniform_analytic_principle fun {ι _} k Z => ∃ c : ℕ, ∀ (m : ℕ) (μ : Type) [Fintype μ] (q : μ → _) b (φ : Fin k → μ), 1 ≤ m → (∀ i, (q i).totalDegree ≤ m) → b.totalDegree ≤ m →
  polynomial_family_relation Z b → ThetaAdditionLaw (exists_common_exceptional_integer Z b) (definable_chart_fiber_condition (q ∘ φ) b) univ → ∃ (δ : _) (A : ℕ → (ι → ℂ) → ℝ), polynomial_family_relation Z δ ∧ b ∣ δ ∧ δ.totalDegree ≤ c * m ∧ Monotone A ∧
    (∀ J, RationalMatrixFamilyBounds (exists_common_exceptional_integer Z δ) (A J) ∧ ∃ C : ℝ, ∀ x ∈ exists_common_exceptional_integer Z δ, A J x ≤ c * m * exists_local_analytic_test x + C) ∧ ∀ x ∈ exists_common_exceptional_integer Z δ, ∀ t ≥ (1 : ℝ),
      (PolynomialExpressionBound Z (definable_chart_fiber_condition (q ∘ φ) b) (fun x => Sum.elim x (definable_chart_fiber_condition q b x)) t x → ∀ J, A J x ≤ 2 * Real.log ‖eval x δ‖ + Real.log t + 1) ∧
      ((∀ J, A J x ≤ 2 * Real.log ‖eval x δ‖ + Real.log t) → PolynomialExpressionBound Z (definable_chart_fiber_condition (q ∘ φ) b) (fun x => Sum.elim x (definable_chart_fiber_condition q b x)) t x)
def uniform_realization_condition : Prop := uniform_analytic_principle fun k Z => ∀ (μ : Type) [Fintype μ] [DecidableEq μ] (q : μ → _) b, (∀ x ∈ Z, eval x b ≠ 0) →
  (tendsto_padic_of_pow_dvd_sub Z fun _ : Fin k => exists_local_analytic_test ∘ definable_chart_fiber_condition q b) ≤ ∑ φ : Fin k ↪ μ, tendsto_padic_of_pow_dvd_sub Z fun i x => ‖definable_chart_fiber_condition q b x (φ i)‖ ^ 2
def analytic_continuation_condition_1 : Prop := ∀ (ι μ : Type) [Fintype ι] [Fintype μ] r p (o : ι), analytic_ideal_condition_1 r p o → ∀ (R : ℝ) (ε : ℝ≥0), 0 < ε → ∃ t ≥ (1 : ℝ), ∀ (m : ℕ) (q : μ → _) b (φ : Fin r → μ) N w,
  1 ≤ m → (∀ i, (q i).IsHomogeneous m) → b.IsHomogeneous m → ControlledFiberMap p ⊥ (ev (Fin.cons b (q ∘ φ) : Fin (r + 1) → _)) N w → 0 < N →
  (∀ x ∈ period_solution_locus p, eval x b = 0 → ev (q ∘ φ) x = 0 → x = 0) → ThetaAdditionLaw (exists_common_exceptional_integer (height_estimate_of_quartic_duplication p o) b) (definable_chart_fiber_condition (q ∘ φ) b) univ ∧
    (∀ᵐ c, m * {x ∈ exists_common_exceptional_integer (height_estimate_of_quartic_duplication p o) b | definable_chart_fiber_condition (q ∘ φ) b x = c}.encard = N) ∧ m * ∫⁻ c, ({x ∈ exists_common_exceptional_integer (height_estimate_of_quartic_duplication p o) b | definable_chart_fiber_condition (q ∘ φ) b x = c ∧ ‖x‖ ≤ R ∧ ‖definable_chart_fiber_condition q b x‖ ≤ R ∧
      ¬ PolynomialExpressionBound (height_estimate_of_quartic_duplication p o) (definable_chart_fiber_condition (q ∘ φ) b) (fun x => Sum.elim x (definable_chart_fiber_condition q b x)) t x}.encard : ℝ≥0∞) ≤ ε * N
def relation_witness_locus_of_continuation : Prop := number_field_mv_polynomial_condition → tensor_action_measure_and_linearity → coordinate_neighborhood_closure → cocharacter_continuity_condition → continuous_analytic_condition → cocharacter_analytic_continuation → analytic_continuation_condition_12 → monomial_parameter_count_condition → local_continuity_condition_1 → signed_level_modular_matrix_condition → cocharacter_analytic_extension_condition → cocharacter_continuity_condition_1 → intermediate_field_matrix_condition_4 → intermediate_field_ideal_condition_2 → uniform_realization_condition → analytic_continuation_condition_1 → rel_101

def SiegelDomainConditions : Prop := ∀ (S : DerivationEmbeddingInvariance ℂ) G o, GradedFractionGenerators S G → X o ∉ S.I → MeasurePreserving (fif_100 S o 1) (exists_bounded_conjugate_cocharacter S G o (S.n - 1) S.I) (exists_bounded_conjugate_cocharacter S G o (S.n - 1) S.I) ∧
  IsProbabilityMeasure (exists_bounded_conjugate_cocharacter S G o (S.n - 1) S.I) ∧ ∀ N e, AnalyticRegularity_2.has_normalized_inverse_data.IterateGrowthBounds S N e → N = S.d ^ S.n
def analytic_extension_hypothesis_2 : Prop := AnalyticRegularity_2.has_normalized_inverse_data.local_section_map_property fun S N => ∀ P ∉ S.I, ∃ W ∉ S.I, ∀ a r s, AnalyticRegularity_2.has_normalized_inverse_data.ScaledLaurentMonomialData S a r s → (∀ z ∈ ball a r, eval (s z) W ≠ 0) → ∀ ε > (0 : ℝ), ∃ b, ∀ i,
  ∃ (m : ℕ) (σ : Fin m → E S.n → S.ι → ℂ), N ^ i ≤ 2 * m ∧ AnalyticRegularity_2.has_normalized_inverse_data.monodromy_comparison_condition S i a (r / 32) σ ∧ ∀ j, ∀ z ∈ ball a (r / 32), S.cont_diff_at_complex_linear_apply^[i] (σ j z) = s z ∧
    ∀ k ≤ i, eval (S.cont_diff_at_complex_linear_apply^[k] (σ j z)) P ≠ 0 ∧ (k + b ≤ i → ‖S.cont_diff_at_complex_linear_apply^[k] (σ j z) - S.cont_diff_at_complex_linear_apply^[k] (σ j a)‖ ≤ ε)

end Ana_100.Z
