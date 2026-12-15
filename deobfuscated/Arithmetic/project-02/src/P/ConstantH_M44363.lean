import P.PolynomialAtlasHypotheses_M38138
import P.ConstantSizeC_M35199
import P.EtaleSolutionCombinedBound_M98778

namespace w_arith.E
open translated_modular_norm
def auxiliaryConstant_1 (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)
def constantM_1 (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))
def constantC_1 (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (ConstantTuple_1.constantSizeC_1 k) + 1) * ConstantTuple_1.constantSizeC_1 k
def constantH_1 (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
def derivativeConstant_1 (D P : ℕ → ℕ) : ℕ → ℕ := constantH_1 (constantC_1 (constantM_1 D P))
end w_arith.E

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E
open Ari_102 Ari_102.number_field_zeta_condition MvPolynomial translated_modular_norm
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)

structure AdmissibleExponentData (T : FiniteVariableData) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (derivation_finset_prod (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  height_data_reindex : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ ¬ (q : ℤ) ∣ y r.z f.ϖ ∧
          2 * derivation_finset_prod (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def weighted_congruence_relation {α : Type} (q : ℕ) (m : ℤ) (y : α → ℤ) (e : α → ℕ) (y' : α → ℤ) : Prop :=
  ∀ l, (q : ℤ) ^ e l * y' l ≡ y l [ZMOD m]

def finite_variable_packing_condition (T : FiniteVariableData) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → derivation_finset_prod M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmissibleExponentData T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y', (∀ v, weighted_congruence_relation q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → T.prime_coordinate_estimate_2 p N y' fun v l => derivation_finset_prod (y v l) / J
def sequence_growth_condition_2 (F : ℕ → ℕ) : Prop := ∀ T : FiniteVariableData, T.AdmissibleHeightParameters → (∀ l, T.τ l ≤ 1) → finite_variable_packing_condition T (F T.k) (F T.k)

def weighted_residue_sum_error_bound (F : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : RationalUltrascale, s.A ≤ F k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (ζ : IndependentSum W n) (σ : ℝ)
      (E : G.NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      Pri_101.BlockNormalForm ζ (σ ^ 2) → PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => E α ω) → F k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ F k * G.weighted_residue_sum s ζ E σ ∧ ∀ x x' : BoundedLatticePairs (SevenIndexConstraint ι V), x.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) → x'.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) →
        Pri_101.prime_power_bound_condition.matrix_list_prod_bound x + Pri_101.prime_power_bound_condition.matrix_list_prod_bound x' ≤ k →
        |Con_101.rel (G.residue_weighted_subobject s ζ E σ y x) (G.residue_weighted_subobject s ζ E σ y x') - G.weighted_residue_sum s ζ E σ * bounded_complexity_of_uniform_implication p dep (s.N * σ) y x x'| ≤
          1 / k * G.weighted_residue_sum s ζ E σ

def fueter_polya_condition_13 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ weighted_residue_sum_error_bound F

def lattice_length_condition (T : FiniteVariableData) (len : BoundedLatticePairs (SevenIndexConstraint T.ι T.V) → BoundedLatticePairs (SevenIndexConstraint T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e

def ultrascale_variable_condition (T : FiniteVariableData) (s : RationalUltrascale) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → derivation_finset_prod M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmissibleExponentData T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : PrimeLocalAnalysis.prime_measure_space_2 p) (ζ : IndependentSum W T.n) (σ : ℝ)
      (E : G.NormalizedWeightCoordinates T.dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ Pri_101.BlockNormalForm ζ (σ ^ 2) ∧
      PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => E α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, weighted_congruence_relation q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        lattice_length_condition T (fun x x' => Con_101.rel (G.residue_weighted_subobject s ζ E σ y' x) (G.residue_weighted_subobject s ζ E σ y' x')) (fun v l => derivation_finset_prod (y v l) / J) (1 / m)
def packing_function_condition_1 (F : ℕ → ℕ) : Prop := ∀ (T : FiniteVariableData) (s : RationalUltrascale) (m : ℕ), T.AdmissibleHeightParameters →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → ultrascale_variable_condition T s m (F m) J
def constant_m_growth_of_packing : Prop := ∀ D P : ℕ → ℕ, weighted_residue_sum_error_bound D → packing_function_condition_1 P → sequence_growth_condition_2 (constantM_1 D P)

def finite_atlas_condition (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ derivation_finset_prod (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f')) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (derivation_finset_prod (w j f) / J)) →
    M ≠ 0 → derivation_finset_prod M ≤ k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (derivation_finset_prod (y l) - e l * Real.log q) ≤ J) →
      (∀ i, has_negligible_height k Q J (ρ i) ∧ aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) →
      (∀ j < s, ∀ f, y (pl j f) = w j f) →
      ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ q * M ∧ k < p ∧
        ∀ z, weighted_congruence_relation q ((p : ℤ) ^ n) y e z → ConstantTuple_1.weighted_polynomial_family n s k p z ρ (fun j f => X (pl j f)) g τ γ
def packing_function_condition (F : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → finite_atlas_condition ι κ φ n s k (F k) (F k)
def fueter_polya_conjecture_9 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ polynomial_bound_condition F
def packing_polynomial_conjecture : Prop := ∀ F : ℕ → ℕ, sequence_growth_condition_2 F → packing_function_condition (constantC_1 F)
def finsupp_integer_weight_compatibility : Prop := ∀ F : ℕ → ℕ, packing_function_condition F → polynomial_bound_condition (constantH_1 F)
def natural_inequality_of_tower_bound : Prop := ∀ n A : ℕ, AbcStatement_1.EtaleSolution 1 (1 / (n + 1)) A → AbcStatement_1.NaturalInequalityAt_1 (1 / (n + 1)) (3 ^ A : ℕ)

theorem derivative_constant_polynomial_bound {D P : ℕ → ℕ} (hD : weighted_residue_sum_error_bound D) (hP : packing_function_condition_1 P) (h₁ : constant_m_growth_of_packing) (h₂ : packing_polynomial_conjecture) (h₃ : finsupp_integer_weight_compatibility) :
    polynomial_bound_condition (derivativeConstant_1 D P) := h₃ _ (h₂ _ (h₁ D P hD hP))

def fueter_polya_condition_3 : Prop := ∀ (blockSize_1 : ℕ → ℕ) (cF : ℕ → ℕ → ℕ), Computable blockSize_1 → Computable₂ cF → block_size_condition blockSize_1 → is_field_bound cF →
  number_field_polynomial_condition_17 → PoleBoundData → finite_arithmetic_family_condition_1 → fueter_polya_conjecture_9 → AbcStatement_1.rational_abc_inequality_4
def packing_polynomial_condition_1 : Prop := AbcStatement_1.rational_abc_inequality_4 → AbcStatement_1.computable_natural_inequality_threshold
def computable_auxiliary_and_derivative_constants : Prop := Computable auxiliaryConstant_1 ∧ ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (derivativeConstant_1 D P)
theorem computable_abc_implication (h : AbcStatement_1.rational_abc_inequality_4) : AbcStatement_1.exists_computable_etale_solution_bound :=
  let ⟨A, hA, h⟩ := h
  ⟨_, fun d => A d 0, hA.comp Computable.id (Computable.const 0), fun d => h d 0⟩

end w_arith.E
