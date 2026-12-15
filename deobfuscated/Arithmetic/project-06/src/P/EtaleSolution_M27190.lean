import P.AnalyticLocalSection_M43986
import P.BihomogeneousComplexityBounds_M40798

noncomputable section
namespace w_arith.RelativeForm_1
open MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.One translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.V.local_taylor_congruence (DifferentialGenericPoint)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open AbcStatement_1 (ht)
open Fintype (card)

section Defs
variable {F : Type} [Field F] [NumberField F]

def order (w : FinitePlace F) (x : F) : ℤ := -WithZero.log (w.maximalIdeal.valuation F x)

def finite_place_vector_condition {ι : Type} (w : FinitePlace F) (x v : ι → F) : Prop :=
  ∃ c : F, w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ ∀ l, w (v l / x l - c * order w (x l)) ≤ 1

def matrix_coordinate_bound {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → F) (V : Matrix σ ι F) (G : ℝ) : Prop :=
  ∃ (S : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ), (∀ w ∉ S, o w = 0) ∧
    finrank ℚ F * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w ∧ ∀ C : Matrix σ σ F, C.det ≠ 0 →
      (∀ w, (∀ a, finite_place_vector_condition w x ((C * V) a)) → o w ≤ -Real.log (w C.det)) ∧
      ∀ w : InfinitePlace F, (∀ a l, w ((C * V) a l / x l) ≤ 1) → o' w ≤ -Real.log (w C.det)

def height_1 {γ : Type} [Fintype γ] (c : γ → F) : ℝ := 1 + ∑ k, ht (c k)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : PointedFieldExtension σ r) (c : 𝓛.γ → F)

def augmented_coordinate_pair_condition (x v : σ ⊕ Fin r → F) : Prop := ∀ i, ∑ l, eval_nested_mv_polynomial c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure EtaleSolution (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) : Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, eval_nested_mv_polynomial c x (𝓛.ρ i) = 0
  jacobian_ne_zero : aeval x (complement_jacobian fun i => subst c (𝓛.ρ i)) ≠ 0
  etale : polynomial_coordinate_family_condition (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, augmented_coordinate_pair_condition 𝓛 c x (V i)
  exists_log_in_span : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  sequence_conditions : ∀ k, augmented_coordinate_pair_condition 𝓛 c x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, eval_nested_mv_polynomial c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def Med_100 {s r' : ℕ} {ι : Type} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r') ι F) (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def RelatedMatrixImages {r' : ℕ} (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
    (Λ : ℝ) : Prop :=
  (∀ b, augmented_coordinate_pair_condition 𝓛 c x (ν b)) ∧ (∀ z : σ → F, ∃ y y', ∀ i, z i = (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m : 𝓞 F, m ≠ 0 ∧ lie_hom_of_commutator m ≤ Λ ∧ (∀ w : FinitePlace F, Med_100 x A ν fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, Med_100 x A ν fun t => w t ≤ Real.exp Λ

def matrix_vector_height_condition (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (g : ℕ) (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) F), card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, Quo_100 g (Sum.elim c' x) (ν b l)) ∧ RelatedMatrixImages 𝓛 c x A ν Λ

def indexed_data_of_matrices {ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → F) (V : Matrix σ ι F) (A : Matrix (Fin s') ι F)
    (ν : Matrix (Fin r') ι F) : IndexedCoordinateData ι s s' r' F :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

def exists_factor_cyclic_quotient (u : Bool × Bool → Fˣ) (b : Bool) (y : F × F × ℤ × ℤ) : F :=
  y.1 / y.2.1 * (u (false, b) : F) ^ y.2.2.1 * (u (true, b) : F) ^ y.2.2.2
end Defs

def polynomial_height_condition_37 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ]
  (r r' s K k D W l' : ℕ) (𝓛 : PointedFieldExtension σ r) (c : 𝓛.γ → F) (ε : Fin s ≃ σ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (J Λ : ℝ), 0 < r → s + r ≤ K → 0 < k → l' ≤ D →
  D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → EtaleSolution 𝓛 c x V A → RelatedMatrixImages 𝓛 c x A ν Λ →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * (logarithmic_field_height F + Λ) ≤ J → ∑ l, ht (x l) ≤ K * J → matrix_coordinate_bound x V (J / k) →
  let z := indexed_data_of_matrices ε x V A ν
  ∃ (u : Bool × Bool → Fˣ) (infinite_place_bounds_1 : InfinitePlace F → AnalyticLocalSection σ s 𝓛.s r) (κ₁ : FinitePlace F → AnalyticLocalSection σ s 𝓛.s r),
    (∀ b, ht (u b : F) ≤ (6 * K + 1) * J) ∧ (∀ κ ∈ Set.range infinite_place_bounds_1 ∪ Set.range κ₁, κ.Regular_1 z W) ∧
    (∀ (w : InfinitePlace F) i, w (exists_factor_cyclic_quotient u (infinite_place_bounds_1 w).real ((infinite_place_bounds_1 w).eval2_pderiv_sum_smul_map z i)) ≤ 1) ∧
    (∀ (w : FinitePlace F) i, w (exists_factor_cyclic_quotient u (κ₁ w).real ((κ₁ w).eval2_pderiv_sum_smul_map z i)) ≤ 1) ∧
    finrank ℚ F * J ≤ place_selection_height (fun κ : AnalyticLocalSection σ s 𝓛.s r => exists_factor_cyclic_quotient u κ.real (κ.local_exponent_sum_sub_correction z D W l')) infinite_place_bounds_1 κ₁

variable (a : ℕ) (G : ℕ → ℕ)

def local_section_absolute_value_growth_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
  (s r r' δ g D W l' : ℕ) (𝓛 : PointedFieldExtension σ r) (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (Λ : ℝ), 0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤ a ^ 3 → 𝓛.Pol_100 g →
  card γ' ≤ g → (∀ k, ht (c' k) ≤ Λ) → (∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → EtaleSolution 𝓛 c₀ x V A →
  RelatedMatrixImages 𝓛 c₀ x A ν Λ → (∀ b l, Quo_100 g (Sum.elim c' x) (ν b l)) →
  (bounded_field_coordinates (G g) (G g * (height_1 c₀ + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : ProjectiveImageCriterion γ 𝓛.s Φ Unit) (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → F) (j : 𝓛.γ → γ) (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (ϑ : F) (v : Φ → F), theta_value_entry_nonvanishing (G g) 𝓜 I ∧ 𝒩.classes.Pol_100 (G g) ∧
    graded_configuration_bound I c ∧ (∀ k, ht (c k) ≤ G g * (height_1 c₀ + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), graded_configuration_bound I c'' → DifferentialGenericPoint 𝓜 c'' T Θ v' →
      𝒩.EncodingSizeBounds 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    DifferentialGenericPoint 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧ (∀ f, ht (v f) ≤ G g * (height_1 c₀ + Λ + ∑ l, ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = indexed_data_of_matrices ε x V A ν ∧
    ∀ κ : AnalyticLocalSection σ s 𝓛.s r, κ.Regular_1 (indexed_data_of_matrices ε x V A ν) W → κ ∈ Set.range 𝒩.exists_chart_for_parameter_fiber

def arithmetic_polynomial_bound_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : PointedFieldExtension σ r)
  (c : 𝓛.γ → F) (K k δ l y g Q : ℕ) (x : σ ⊕ Fin r → F) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.Pol_100 g → EtaleSolution 𝓛 c x V A → matrix_vector_height_condition 𝓛 c x A g Λ →
  (Q + 2) ^ G g * (height_1 c + Λ + number_field_bound (G g) F) ≤ J → ∑ l, ht (x l) ≤ K * J → matrix_coordinate_bound x V (J / k) →
    bounded_field_coordinates (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def arithmetic_polynomial_condition_107 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L Q s r : ℕ) (𝓛 : PointedFieldExtension (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.s = s → 𝓛.Pol_100 (2 ^ 2 ^ L) →
  EtaleSolution 𝓛 c x V A → ((Q + 2) ^ 2 ^ 2 ^ polynomial_degree_bound_3 K k L : ℕ) * (height_1 c + number_field_bound (2 ^ 2 ^ polynomial_degree_bound_3 K k L) F) ≤ J →
  ∑ l, ht (x l) ≤ K * J → matrix_coordinate_bound x V (J / k) → bounded_field_coordinates (2 ^ 2 ^ polynomial_degree_bound_3 K k L) (J / (Q + 1)) (x ∘ .inl)

def etale_solution_polynomial_height_condition : Prop := placewise_absolute_value_bound → intermediate_field_bound_8 → polynomial_height_condition_37
def siegel_generator_step_growth_transfer : Prop := bombieri_lang_height_conjecture_1 → siegel_generator_iteration_bounds → ∀ a G G', CoprimeSumHypotheses.SiegelGeneratorStep a G G' → arithmetic_polynomial_condition_14 a G → local_section_absolute_value_growth_condition a G'
def etale_solution_uniform_height_condition : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → polynomial_height_condition_37 → arithmetic_degree_of_encoding_bounds → ∀ a G G', CoprimeSumHypotheses.SiegelGeneratorStep a G G' →
  local_section_absolute_value_growth_condition a G → number_field_polynomial_size_condition_2 a G → arithmetic_polynomial_bound_3 a G'
def trace_bound_reduction : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → (∀ a, arithmetic_polynomial_bound_3 a (hom_congruence_of_trace_nondegenerate a 8)) → arithmetic_polynomial_condition_107

end w_arith.RelativeForm_1
