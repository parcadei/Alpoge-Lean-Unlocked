import P.MultivariateEliminationCondition_M58381
import P.ExistsGeometricBoundOfGenerators_M09459
import P.EtaleSolution_M27190

noncomputable section
namespace w_arith.FieldPointFunctor
open MvPolynomial NumberField Module Height w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.RelativeForm_1 (EtaleSolution height_1 matrix_vector_height_condition matrix_coordinate_bound)
open AbcStatement_1 (ht tower_1)
open Fintype (card)

def uniform_arithmetic_bounds_1 (E : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) ≤ g → (∀ i, Bounded_1 (2 ^ 2 ^ g) (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Tangent_1 ρ x v →
      Exceptional_1 (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, coordinate_minor x v (a w) ≠ 0) → (∀ w, coordinate_minor x v (b w) ≠ 0) →
        adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * recursive_complexity_bound (E g) F

def dual_number_arithmetic_polynomial_condition : Prop := uniform_arithmetic_bounds_1 fun g => tower_1 3 (10 ^ 15 * (g + 1) ^ 5)

variable (a : ℕ) (G : ℕ → ℕ)

def is_arithmetic_degree_bound (Y : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : PointedFieldExtension σ r) (c₀ : 𝓛.γ → F) (g : ℕ) (x : σ ⊕ Fin r → F) V A, (card σ + r + 1) ^ (card σ + 1) ≤ a →
  (∀ i, ∃ f, 𝓛.ρ i = rename .inr f) → 𝓛.Pol_100 g → EtaleSolution 𝓛 c₀ x V A → Exceptional_1 (Y g) (x ∘ .inl) ∨
    (bounded_field_coordinates (G g) (Y g * (height_1 c₀ + logarithmic_field_height F)) fun i => x (.inl (𝓛.e i))) ∨
    matrix_vector_height_condition 𝓛 c₀ x A (G g) (Y g * (height_1 c₀ + logarithmic_field_height F))

def number_field_polynomial_condition_134 : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E]
  [NumberField E] [Algebra F E] (s r n N : ℕ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) ρ (c : γ → F) (h : ℝ) (y : Finset E)
  (z : Fin (card σ) → γ → E) q t₀ h_loc_18741, 𝒮.indexed_polynomial_family_parameter_condition ρ (algebraMap F E ∘ c) n z q t₀ h_loc_18741 → finrank F E ≤ N → y.card ≤ N →
  (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N → 1 ≤ h → (∀ x ∈ y, ht x ≤ h) → (∀ b k, z b k ∈ y) →
  (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) → ∃ z' : Fin (card σ) → γ → F,
    (∀ b k, ht (z' b k) ≤ (N + 2) ^ 6 * (h + logarithmic_field_height F)) ∧
    𝒮.IntegralSubsetMonomials (algebraMap F E ∘ c) t₀ h_loc_18741 (fun b k => algebraMap F E (z' b k)) ∧
    ∀ (t : Fin s → F) (ϑ : F), 𝒮.Regular_1 c t ϑ → ∀ b, 𝒮.integral_parameter_condition ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.row_100 c t ϑ I ≠ 0 →
      (∀ j, 𝒮.extended_substitution c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
        (∀ w : FinitePlace F, (∀ I', w (𝒮.row_100 c t ϑ I') ≤ w (𝒮.row_100 c t ϑ I)) →
          w (𝒮.extended_substitution c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
        ∀ w : InfinitePlace F, (∀ I', w (𝒮.row_100 c t ϑ I') ≤ w (𝒮.row_100 c t ϑ I)) →
          w (𝒮.extended_substitution c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp ((N + 2) ^ 6 * (h + logarithmic_field_height F))

def bounded_coordinates_or_integral_monomials_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : PointedFieldExtension σ r) (c₀ : 𝓛.γ → F) (g : ℕ) (x : σ ⊕ Fin r → F) V A (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), card σ + r ≤ a →
  (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → 𝓛.Pol_100 g → EtaleSolution 𝓛 c₀ x V A →
  let t := fun i => x (.inl (𝓛.e i))
  bounded_field_coordinates (G g) (G g * height_1 c₀) t ∨ ∃ (γ : Type) (_ : Fintype γ) (𝒮 : MonicPolynomialSystem γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (ϑ : F),
    𝒮.Pol_100 ρ (G g) ∧ (∀ k, ht (c k) ≤ G g * height_1 c₀) ∧ 𝒮.theta_value_entry_nonvanishing ρ c 𝓛.e ∧ 𝒮.Regular_1 c t ϑ ∧ 𝒮.exists_geometric_bound_of_generators c t ϑ = x ∧
    Quo_100 (G g) (Sum.elim c x) ϑ ∧ (∀ j l, 𝒮.extended_substitution c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (z : Fin (card σ) → γ → F) (t₀ : Fin 𝓛.s → E) (h_loc_18741 : E) (h : ℝ),
      (∀ b k, ht (z b k) ≤ h) → 𝒮.Regular_1 (algebraMap F E ∘ c) t₀ h_loc_18741 →
      𝒮.IntegralSubsetMonomials (algebraMap F E ∘ c) t₀ h_loc_18741 (fun b k => algebraMap F E (z b k)) →
        bounded_field_coordinates (G g) (G g * (height_1 c₀ + |h|)) t ∨ 𝒮.IntegralSubsetMonomials c t ϑ z

def arithmetic_polynomial_condition_35 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (𝓛 : PointedFieldExtension σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A (h : ℝ), card σ ≤ a → 𝓛.Pol_100 g → EtaleSolution 𝓛 c₀ x V A →
  (bounded_field_coordinates g h fun i => x (.inl (𝓛.e i))) → ∃ (h_loc_4366 : PointedFieldExtension σ r) (c' : h_loc_4366.γ → F) (A' : _), h_loc_4366.Pol_100 (G g) ∧
    EtaleSolution h_loc_4366 c' x V A' ∧ h_loc_4366.s < 𝓛.s ∧ height_1 c' ≤ height_1 c₀ + G g * h ∧ ∀ i f, 𝓛.ρ i = rename .inr f → h_loc_4366.ρ i = rename .inr f

def polynomial_height_condition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (𝓛 : PointedFieldExtension σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A, card σ + r ≤ a → 𝓛.Pol_100 g → EtaleSolution 𝓛 c₀ x V A → 𝓛.s = 0 →
  ∑ l, ht (x l) ≤ G g * height_1 c₀

def etale_solution_of_renamed_equations : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → F) (v : σ → σ ⊕ Fin r → F), (∀ i, Bounded_1 g (ρ i)) →
  (∀ l, x l ≠ 0) → Tangent_1 ρ x v → ∃ (𝓛 : PointedFieldExtension σ r) (c₀ : 𝓛.γ → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.Pol_100 g ∧
    EtaleSolution 𝓛 c₀ x (Matrix.of v) A ∧ 𝓛.s = card σ ∧ height_1 c₀ = 1 ∧ ∀ i, 𝓛.ρ i = rename .inr (ρ i)

def faltings_coset_bound_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ]
  (r K k δ l y g Q : ℕ) (𝓛 : PointedFieldExtension σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (H η : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, ∃ f : MvPolynomial (σ ⊕ Fin r) ℤ, 𝓛.ρ i = rename .inr f ∧ f.totalDegree ≤ 2 ^ δ) →
  (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a →
  𝓛.Pol_100 g → EtaleSolution 𝓛 c₀ x V A → ∑ i, ht (x i) = H → matrix_coordinate_bound x V (H / k) → number_field_bound (G (G g)) F ≤ η →
  ((Q : ℝ) + 2) ^ G (G g) * (1 + 2 ^ G g) * (height_1 c₀ + η) ≤ H →
    Exceptional_1 (2 ^ G g) (x ∘ .inl) ∨ ∃ (h_loc_4366 : PointedFieldExtension σ r) (c' : h_loc_4366.γ → F) (A' : Matrix (Fin h_loc_4366.s) (σ ⊕ Fin r) F),
      h_loc_4366.Pol_100 (G^[3] g) ∧ EtaleSolution h_loc_4366 c' x V A' ∧ h_loc_4366.s < 𝓛.s ∧ (∀ i f, 𝓛.ρ i = rename .inr f → h_loc_4366.ρ i = rename .inr f) ∧
      height_1 c' ≤ height_1 c₀ + G^[3] g * max (2 ^ G g * (height_1 c₀ + η)) (H / ((Q : ℝ) + 1))

def uniform_polynomial_degree_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → F) (v : σ → σ ⊕ Fin r → F), 0 < r → 0 < k → card σ + r ≤ K →
  (∀ i, (ρ i).totalDegree ≤ 2 ^ δ ∧ Bounded_1 g (ρ i)) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → (∀ l, x l ≠ 0) → Tangent_1 ρ x v →
  (2 ^ G^[3 * K + 3] g ^ (2 * K + 2) : ℕ) * (1 + number_field_bound (G^[3 * K + 3] g) F) ≤ ∑ l, ht (x l) →
  matrix_coordinate_bound x (Matrix.of v) ((∑ l, ht (x l)) / k) → Exceptional_1 (2 ^ G^[3 * K + 3] g) (x ∘ .inl)

def polynomial_height_condition_69 : Prop := ∀ (F σ ι ι' : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ι] (x : ι → F)
  (v : σ → ι → F) (x' : ι' → F) (v' : σ → ι' → F) (f : ι → ι') (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
  (∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) → (∀ w, coordinate_minor x v (a w) ≠ 0) →
  (∀ w, coordinate_minor x v (b w) ≠ 0) →
    matrix_coordinate_bound x' (Matrix.of v') (adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b / finrank ℚ F - card σ ^ 2)

def number_field_polynomial_condition_140 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), 0 < g → (∀ i, Bounded_1 g (ρ i)) →
  Tangent_1 ρ x v → (∀ s, x (.inl s) ≠ 0) → ∃ (ρ' : Fin (card ν + 1) → MvPolynomial (σ ⊕ Fin (card ν + 1)) ℤ) (x' : _ → F)
    (v' : σ → _ → F) (f : σ ⊕ ν → σ ⊕ Fin (card ν + 1)), (∀ i, (ρ' i).totalDegree ≤ g ∧ Bounded_1 (2 * g) (ρ' i)) ∧
      Tangent_1 ρ' x' v' ∧ (∀ l, x' l ≠ 0) ∧ x' ∘ .inl = x ∘ .inl ∧ ∑ l, logHeight₁ (x' l) = ∑ l, logHeight₁ (x l) ∧
      ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l

def arithmetic_degree_condition_6 : Prop := logarithmic_height_finite_place_condition → number_field_polynomial_condition_134
def exponential_arithmetic_degree_bound_1 : Prop := EffectiveHeightBounds.exponential_integrability_inequality.section_frame_intermediate_field_condition → ∀ a G G', SiegelGeneratorStep a G G' → quot_of_size_height_bound G →
  valuation_extension_polynomial_estimate a G → valuation_extension_bound a G → integral_mv_polynomial_bound G → valuation_extension_integrality_condition a G → bounded_coordinates_or_integral_monomials_1 a G'
def number_field_integrality_condition_34 : Prop := number_field_extension_condition_5 → IntegralPolynomialCoordinates.HeightTransfer_1 → IntegralPolynomialCoordinates.reduction_polynomial_relation_condition → number_field_polynomial_condition_134 →
  ∀ a G G', SiegelGeneratorStep a G G' → bounded_coordinates_or_integral_monomials_1 a G → number_field_integral_condition_3 a G → number_field_integral_bound_2 a G → monic_system_regular_locus_equations a G →
  is_arithmetic_degree_bound a G' fun g => 2 ^ G' g
def polynomial_condition_of_siegel_step : Prop := polynomial_relation_condition_1.CutOutInWeight_1 → ∀ a G G', SiegelGeneratorStep a G G' → arithmetic_polynomial_condition_35 a G'
def siegel_generator_lifting : Prop := ∀ a G G', SiegelGeneratorStep a G G' → Lang_1.specialized_root_height_bound G → valuation_extension_polynomial_estimate a G → polynomial_height_condition_3 a G'
def faltings_coset_bound_of_polynomial_bounds : Prop := number_field_extension_condition_5 → ∀ a G, is_monotone_majorant a G → (is_arithmetic_degree_bound a G fun g => 2 ^ G g) →
  RelativeForm_1.arithmetic_polynomial_bound_3 a G → arithmetic_polynomial_condition_35 a G → faltings_coset_bound_2 a G
def polynomial_evaluation_bound_3 : Prop := number_field_extension_condition_5 → etale_solution_of_renamed_equations → Variants_1.PrimeFamilyCompatibility.polynomial_relation_condition_1.exists_recursive_scale_inequalities → ∀ a G, is_monotone_majorant a G →
  faltings_coset_bound_2 a G → polynomial_height_condition_3 a G → uniform_polynomial_degree_condition a G
def field_point_polynomial_reduction : Prop := weighted_order_bound.Moc_101.det_rank_one_update_bound → polynomial_height_condition_69
def number_field_valuation_comparison_2 : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → has_negligible_height.height_approximation_condition_1 → IntegralMatrixWitness quot_of_size_height_bound → IntegralMatrixWitness effective_growth_condition_2 → polynomial_height_condition_69 →
  number_field_polynomial_condition_140 → scaled_polynomial_size_le_degree_growth → (∀ a, uniform_polynomial_degree_condition a (power_growth_bound a)^[9 ^ 9]) → dual_number_arithmetic_polynomial_condition

end w_arith.FieldPointFunctor
