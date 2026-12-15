import P.Cone_M63424
import P.BoundedCentralizerWitness_M46653

set_option autoImplicit false
noncomputable section
namespace AnalyticRegularity_2.has_normalized_inverse_data
open Filter Topology Metric MvPolynomial ValuedFieldExtensions_6
open Function (Injective Surjective Bijective)
open AnalyticExtension.SubspaceDivisorData (E exists_quadratic_coordinate_data compact_domain_coordinate_bound)

def period_solution_locus {ι : Type} (I : Ideal (MvPolynomial ι ℂ)) : Set (ι → ℂ) := {x | I ≤ eval_eq_zero_of_mapped_theta_vanishing ℂ x}
structure ControlledFiberMap {ι κ : Type} [Fintype ι] [Fintype κ] (I : Ideal (MvPolynomial ι ℂ)) (J : Ideal (MvPolynomial κ ℂ)) (f : (ι → ℂ) → κ → ℂ)
    (N : ℕ) (w : MvPolynomial κ ℂ) : Prop where
  ne : w ∉ J
  maps : Continuous f ∧ Set.MapsTo f (period_solution_locus I) (period_solution_locus J)
  card : ∀ x ∈ period_solution_locus J, eval x w ≠ 0 → {y ∈ period_solution_locus I | f y = x}.Finite ∧ {y ∈ period_solution_locus I | f y = x}.ncard = N
  lift : ∀ n a r (s : E n → κ → ℂ), analytic_on_complex_ball s a r → (∀ z ∈ ball a r, s z ∈ period_solution_locus J ∧ eval (s z) w ≠ 0) → ∃ σ : Fin N → E n → ι → ℂ,
    (∀ j, analytic_on_complex_ball (σ j) a r) ∧ ∀ z ∈ ball a r, Injective (σ · z) ∧ Set.range (σ · z) = {y ∈ period_solution_locus I | f y = s z}
  isi_100 : ∀ P, ∃ Q, (P ∉ I → Q ∉ J) ∧ (∀ y ∈ period_solution_locus I, eval y P = 0 → eval (f y) Q = 0) ∧
    ∀ x ∈ period_solution_locus J, eval x w ≠ 0 → eval x Q = ∏ᶠ y ∈ {y ∈ period_solution_locus I | f y = x}, eval y P
def analytic_continuation_hypothesis_1 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (I : Ideal (MvPolynomial ι ℂ)) (J : Ideal (MvPolynomial κ ℂ))
  (f : κ → MvPolynomial ι ℂ), I.IsPrime → IsIntegrallyClosed (MvPolynomial κ ℂ ⧸ J) → (∀ P, P ∈ J ↔ bind₁ f P ∈ I) →
  (∀ i, ∃ χ : Polynomial (MvPolynomial κ ℂ), χ.Monic ∧ χ.eval₂ (bind₁ f).toRingHom (X i) ∈ I) →
    ∃ N w, 0 < N ∧ ControlledFiberMap I J (fun y k => eval y (f k)) N w
def general_type_finite_sup_condition : Prop := (∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] I J (K : Ideal (MvPolynomial μ ℂ)) (f : (ι → ℂ) → κ → ℂ) g N N' w w',
    K.IsPrime → ControlledFiberMap I J f N w → ControlledFiberMap J K g N' w' → ∃ w'', ControlledFiberMap I K (g ∘ f) (N' * N) w'') ∧
  ∀ (ι : Type) [Fintype ι] n I (f : (ι → ℂ) → E n) N w (s : E n → ι → ℂ) z, ControlledFiberMap I ⊥ f N w → eval z w ≠ 0 → ContinuousAt s z →
    (∀ᶠ u in 𝓝 z, s u ∈ period_solution_locus I ∧ f (s u) = u) → map s (𝓝 z) = 𝓝[period_solution_locus I] s z
variable (S : DerivationEmbeddingInvariance ℂ)
abbrev t (x : S.ι → ℂ) : E S.n := x ∘ Sum.inl
structure IterateGrowthBounds (N e : ℕ) : Prop where
  le : S.d ≤ N ∧ 0 < e
  F : ∀ i, ∃ w, ControlledFiberMap S.I S.I S.cont_diff_at_complex_linear_apply^[i] (N ^ i) w
  T : ∀ i, ∃ w, ControlledFiberMap S.I ⊥ (t S ∘ S.cont_diff_at_complex_linear_apply^[i]) (e * N ^ i) w
  exists_uniform_section_bound : ∃ C ≥ (1 : ℝ), ∀ i, ∀ y ∈ period_solution_locus S.I, ‖y‖ ^ S.d ^ i ≤ C ^ S.d ^ i * ‖t S (S.cont_diff_at_complex_linear_apply^[i] y)‖
def matrix_growth_condition_1 : Prop := ∀ S : DerivationEmbeddingInvariance ℂ, ∃ N e, IterateGrowthBounds S N e
def local_section_map_property (P : DerivationEmbeddingInvariance ℂ → ℕ → Prop) : Prop := ∀ S N e, IterateGrowthBounds S N e → P S N
def monodromy_comparison_condition (i : ℕ) (a : E S.n) (r : ℝ) {J : Type} (σ : J → E S.n → S.ι → ℂ) : Prop := (∀ j, analytic_on_complex_ball (σ j) a r) ∧
  ∀ z ∈ ball a r, Injective (σ · z) ∧ ∀ j, σ j z ∈ period_solution_locus S.I ∧ t S (S.cont_diff_at_complex_linear_apply^[i] (σ j z)) = z
def ScaledLaurentMonomialData (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) : Prop := 0 < r ∧ analytic_on_complex_ball s a r ∧ ∀ z ∈ ball a r, s z ∈ period_solution_locus S.I ∧ t S (s z) = z
def analytic_function_continuity_condition : Prop := local_section_map_property fun S N => ∀ P ∉ S.I, ∃ C : ℝ, ∀ i a (r δ : ℝ) (J : Type) [Fintype J] σ, 0 < δ → δ ≤ r → monodromy_comparison_condition S i a r σ →
  (∀ j : J, ∃ z ∈ ball a (r - δ), eval (σ j z) P = 0) → (Fintype.card J : ℝ) ≤ C * (N / S.d) ^ i * (r / δ) ^ (2 * S.n)
def minor_function_space : Prop := local_section_map_property fun S N => ∀ P ∉ S.I, ∃ W ∉ S.I, ∀ a r s, ScaledLaurentMonomialData S a r s → (∀ z ∈ ball a r, eval (s z) W ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
  ∃ (m : ℕ) (σ : Fin m → E S.n → S.ι → ℂ), 3 * N ^ i ≤ 4 * m ∧ monodromy_comparison_condition S i a (r / 32) σ ∧ ∀ j, ∀ z ∈ ball a (r / 32),
    S.cont_diff_at_complex_linear_apply^[i] (σ j z) = s z ∧ ‖σ j z - σ j a‖ ≤ ε ∧ ∀ k ≤ i, eval (S.cont_diff_at_complex_linear_apply^[k] (σ j z)) P ≠ 0
def chart_arithmetic_condition (Q : S.R) (D : ℝ) : Prop := 1 ≤ D ∧ ∃ K : ℝ, ∃ w ∉ S.I, ∀ x ∈ period_solution_locus S.I, eval x w ≠ 0 → ‖eval x Q‖ ≤ K * (1 + ‖x‖) ^ D
def analytic_continuity_principle_1 : Prop := local_section_map_property fun S _ => ∀ (a : E S.n) (ρ R : ℝ), 0 < ρ → ∃ C > (0 : ℝ), ∀ Q D (M : ℝ), chart_arithmetic_condition S Q D →
  (∀ y ∈ period_solution_locus S.I, t S y ∈ ball a ρ → ‖eval y Q‖ ≤ M) → ∀ y₀ ∈ period_solution_locus S.I, ‖y₀‖ ≤ R → ‖eval y₀ Q‖ ≤ M * Real.exp (C * D)
def analytic_differential_criterion : Prop := local_section_map_property fun S _ => ∃ Δ ∉ S.I, ∀ x ∈ period_solution_locus S.I, eval x Δ ≠ 0 → ∀ V ∈ 𝓝[period_solution_locus S.I] x, ∀ R : ℝ, ∃ C > (0 : ℝ), ∀ Q D, chart_arithmetic_condition S Q D →
  ∀ y₀ ∈ period_solution_locus S.I, ‖y₀‖ ≤ R → ∃ y ∈ V, y ∈ period_solution_locus S.I ∧ ‖eval y₀ Q‖ ≤ ‖eval y Q‖ * Real.exp (C * D)
def saturated_subfield_valuation_obstruction : Prop := local_section_map_property fun S N => ∀ w, ControlledFiberMap S.I S.I S.cont_diff_at_complex_linear_apply N w → ∀ᶠ R : ℝ in atTop, ∃ C > (0 : ℝ), ∀ Q Q' D, chart_arithmetic_condition S Q D →
  (∀ x ∈ period_solution_locus S.I, eval x w ≠ 0 → eval x Q' = ∏ᶠ y ∈ {y ∈ period_solution_locus S.I | S.cont_diff_at_complex_linear_apply y = x}, eval y Q) → chart_arithmetic_condition S Q' (D * (N / S.d)) ∧
    ∀ y₀ ∈ period_solution_locus S.I, ‖y₀‖ ≤ R → ∃ y₁ ∈ period_solution_locus S.I, ‖y₁‖ ≤ R ∧ (‖eval y₀ Q‖ * Real.exp (-(C * D))) ^ N ≤ ‖eval y₁ Q'‖
def analytic_map_continuity_2 : Prop := local_section_map_property fun S N => ∀ᶠ R : ℝ in atTop, ∃ C : ℝ, ∀ P : S.R, ∀ y₀ ∈ period_solution_locus S.I, ‖y₀‖ ≤ R → ∀ a r s, ScaledLaurentMonomialData S a r s → ∀ᶠ i in atTop, ∃ z ∈ ball a r,
  {y ∈ period_solution_locus S.I | S.cont_diff_at_complex_linear_apply^[i] y = s z}.Finite ∧ (∀ y ∈ period_solution_locus S.I, S.cont_diff_at_complex_linear_apply^[i] y = s z → ‖y‖ ≤ R) ∧ ∀ T > (0 : ℝ),
    ({y ∈ period_solution_locus S.I | S.cont_diff_at_complex_linear_apply^[i] y = s z ∧ ‖eval y P‖ < ‖eval y₀ P‖ * Real.exp (-(T * (P.totalDegree + 1)))}.ncard : ℝ) * T ≤ C * N ^ i
def analytic_transition_condition (h : S.R) (i : ℕ) (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) (a' : E S.n) (r' : ℝ) (s' : E S.n → S.ι → ℂ) (g : E S.n → E S.n) : Prop :=
  analytic_on_complex_ball g a r ∧ ∀ z ∈ ball a r, g z ∈ ball a' (r' / 8) ∧ S.cont_diff_at_complex_linear_apply^[i] (s' (g z)) = s z ∧ ∀ k ≤ i, eval (S.cont_diff_at_complex_linear_apply^[k] (s' (g z))) h ≠ 0
def Bou_100 (N : ℕ) (h : S.R) (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) (a' : E S.n) (r' : ℝ) (s' : E S.n → S.ι → ℂ) : Prop :=
  ∀ π > 0, ∃ c : ℕ, ∃ᶠ i in atTop, π ∣ i ∧ ∃ (m : ℕ) (g : Fin m → E S.n → E S.n), N ^ i ≤ c * m ∧ (∀ j, analytic_transition_condition S h i a r s a' r' s' (g j)) ∧
    ∀ z ∈ ball a r, Injective (g · z)
def analytic_continuity_condition_32 : Prop := local_section_map_property fun S N => ∀ h ∉ S.I, ∃ a r s, ScaledLaurentMonomialData S a r s ∧ (∀ z ∈ ball a r, s z ≠ 0 ∧ map s (𝓝 z) = 𝓝[period_solution_locus S.I] s z) ∧ Bou_100 S N h a r s a r s
def iterate_continuity_condition : Prop := ∀ n (a : E n) (r : ℝ) (g : E n → E n), 0 < r → analytic_on_complex_ball g a r → Set.MapsTo g (ball a r) (ball a (r / 8)) →
  (∀ z ∈ ball a (r / 4), ‖fderiv ℂ g z‖ ≤ 1 / 2 ∧ ∀ z' ∈ ball a (r / 4), ‖g z - g z'‖ ≤ ‖z - z'‖ / 2) ∧ ∃ p ∈ ball a (r / 8), g p = p
def intermediate_field_polynomial_condition_5 : Prop := local_section_map_property fun S N => ∀ h a r s π g₀ p, ScaledLaurentMonomialData S a r s → Bou_100 S N h a r s a r s → 0 < π → analytic_transition_condition S h π a r s a r s g₀ → p ∈ ball a r → g₀ p = p →
  ∀ q : E S.n → ℂ, AnalyticAt ℂ q p → (∀ᶠ x in 𝓝 p, (∃ i g, analytic_transition_condition S h (π * i) a r s a r s g ∧ g p = x) → q x = 0) → q =ᶠ[𝓝 p] 0
def polynomial_filtration_condition_2 : Prop := matrix_growth_condition_1 → analytic_continuity_condition_32 → iterate_continuity_condition → sized_presentation_condition → intermediate_field_polynomial_condition_5 → compact_domain_coordinate_bound

end AnalyticRegularity_2.has_normalized_inverse_data
