import P.RationalBoxApproximation_M48317
import P.IsPeriodPairing_M71966
import P.SeparatedBasisData_M52151
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1
open int_106 ComplexArithmetic.K is_dependent_over_set Module NumberField NumberFieldEmbeddings_1 NumberFieldEmbeddings_1.RelativeForm_1
open w_arith.AbelianHeights_1 (AbelianVariety_1 AffineFunctionFieldModel)
open w_arith.AbelianHeights_1.RelativeForm_1 (SeparatingFormFamily preserves_edge_data paired_label_condition rational_functions_take_values exists_valuation_adapted_coordinates exists_addition_and_square_product_formulas lang_silverman_height_bound_1)
def arithmetic_function_family_of_intertwining (G : ℕ) : ℕ := 4 * (polynomial_level_bound G 4).factorial
def number_field_local_condition_5 : Prop := ∀ [Algebra Q ℂ] (K L : Ground_1) [NumberField K] [NumberField L] (A : AbelianVariety_1 K) (W ι : Type) [AddCommGroup W]
  [Fintype ι] (G δ n : ℕ), SeparatingFormFamily A L W ι G δ n → A.dim ≠ 0 → ∀ (m : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim) (H : ℝ), m.Regular_1 →
    w_arith.AbelianHeights_1.Neron_1.affine_model_height_bound m H → lang_silverman_height_bound_1 K A m (H + A.dim * (finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L -
      Real.log |(discr K : ℝ)| / finrank ℚ K) + (Fintype.card ι * δ + 6 : ℕ) * Real.log n))
def fixes_field_of_fixes_torsion_and_roots : Prop := RelationTerm fun {K _ A _} c => ∃ (s : AbelianUniformizationData_1 c) (z : AlgebraicPeriodData (8 * A.dim) (arithmetic_function_family_of_intertwining (8 * A.dim)) s.k), z.Ω = s.W ∧
  z.i = s.e.comp (algebraMap s.k Q) ∧ ∀ (γ : compatible_group_actions K) (p : ℕ), p.Prime → ¬ p ∣ arithmetic_function_family_of_intertwining (8 * A.dim) →
    (∀ (n : ℕ) (P : TranslatedThresholdFamily A), ¬ p ∣ n → n • P = 0 → γ • P = P) → (∀ (n : ℕ) (ζ : Q), ¬ p ∣ n → ζ ^ n = 1 → γ.1 ζ = ζ) → ∀ y ∈ s.k, γ.1 y = y
def canonical_height_local_condition : Prop := ∀ (K L : Ground_1) [NumberField K] [NumberField L] (N : ℕ), K ≤ L → 0 < N →
  (∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (γ : Q ≃ₐ[ℚ] Q), (N : 𝓞 K) ∉ w.asIdeal → (∀ x : K, γ x = x) →
    AbelianVariety_1.IsInertiaAt_1 w γ → ∀ y ∈ L, γ y = y) →
  finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L - Real.log |(discr K : ℝ)| / finrank ℚ K) ≤ 2 * finrank ℚ L ^ 2 * Real.log N
def intertwining_dedekind_field_condition : Prop := period_data_condition fun G _ L _ z => ∀ f, SeparatedBasisData z.Ω f → ∃ n : ℕ, n ≠ 0 ∧
  Real.log n ≤ exists_ring_maps_with_nilpotent_images 1 G * finrank ℚ L ^ 12 * (1 + Height.logHeight z.y) ∧ exists_addition_and_square_product_formulas (level_four_theta_coordinate z.Ω) n ∧
    ∃ u₀ l Φ, w_arith.AbelianHeights_1.RelativeForm_1.arithmetic_system_condition (level_four_theta_coordinate z.Ω) f L (polynomial_level_bound G 4) n u₀ l Φ
def lattice_pair_integral_polynomial_condition_1 : Prop := universal_height_condition fun {K _ A _ _} s => letI := s.e.toAlgebra
  ∃ (χ : V (Fin (8 * A.dim)) →ₗ[ℝ] V (Fin A.dim)) (up : A.poi_100 (exists_valuation_adapted_coordinates K) → V (Fin (8 * A.dim))), (∀ a, s.j (χ (up a)) = a) ∧
    Function.Surjective χ ∧ ∀ σ, preserves_edge_data σ s.k → (∀ b, ∃ b', paired_label_condition (level_four_theta_coordinate s.W) σ b b') ∧
      (∀ b b' c c', paired_label_condition (level_four_theta_coordinate s.W) σ b b' → paired_label_condition (level_four_theta_coordinate s.W) σ c c' → paired_label_condition (level_four_theta_coordinate s.W) σ (b - c) (b' - c')) ∧
      (∀ b b', paired_label_condition (level_four_theta_coordinate s.W) σ b b' → rational_functions_take_values (A := A) σ (s.j (χ b)) (s.j (χ b'))) ∧
      ∀ a a', rational_functions_take_values σ a a' → paired_label_condition (level_four_theta_coordinate s.W) σ (up a) (up a')
def matrix_growth_condition_1 : Prop := universal_height_condition fun {_ _ A _ _} s => letI := s.e.toAlgebra
  ∀ f n, n ≠ 0 → SeparatedBasisData s.W f → w_arith.AbelianHeights_1.RelativeForm_1.pol_104 (level_four_theta_coordinate s.W) (8 * A.dim) → exists_addition_and_square_product_formulas (level_four_theta_coordinate s.W) n →
    (∃ u₀ l Φ, w_arith.AbelianHeights_1.RelativeForm_1.arithmetic_system_condition (level_four_theta_coordinate s.W) f s.k (polynomial_level_bound (8 * A.dim) 4) n u₀ l Φ) →
      Nonempty (SeparatingFormFamily A s.k (V (Fin (8 * A.dim))) (FiniteRelationWitnesses (Fin (8 * A.dim)) 4) (8 * A.dim) (polynomial_level_bound (8 * A.dim) 4) n)
def siegel_family_number_field_valuation_condition : Prop := number_field_local_condition_5 → Poly.BoundedSpecialization → Poly.is_period_pairing

end CanonicalHeights_1
