module
public import P.ExistsChartForParameterFiber_M91011
public import P.SharpInequalityAt_M24050
public import P.AffineRelationSystem_M56484

@[expose] public section

noncomputable section
namespace w_arith.V
open NumberField Height Module AbcStatement_1

def der_108 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) :
    K := (Matrix.of fun a i => d a (u i) / u i).det

structure FieldValuedPoint (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def FieldValuedPoint.val {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (y : K) : F := if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

open Classical in
def adelic_height {F B ι : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)

structure FieldWithFinitelyGeneratedSubfield : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  κ : IntermediateField ℚ K
  local_field_condition_5 : κ.FG
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] FieldWithFinitelyGeneratedSubfield.field FieldWithFinitelyGeneratedSubfield.charZero

def field_valued_point_place_bound_condition : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ J₀ Q : ℕ, uniform_parameter_bounds d ι κ n s k J₀ Q

def number_field_arithmetic_condition_7 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
  IsTranscendenceBasis κ T →
    ∃ D : Fin s → Derivation ℚ K K, (∀ i, ∀ x ∈ κ, D i x = 0) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0

def InjectiveCommutingContraction : Prop := ∀ (X : FieldWithFinitelyGeneratedSubfield) (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (aev_100 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), (∀ a i, u a i ≠ 0) →
  (∀ a, der_108 aev_100 (u a) ≠ 0) →
    ∃ (ψ : X.K) (S G : Finset X.K) (N : ℕ), (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ ψ ∈ G ∧
      ∀ (F : Type) [Field F] (z : FieldValuedPoint X.K F), (∀ g ∈ G, g ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ S, w (z.val c) ≤ μ) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (der_108 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (der_108 aev_100 (u a)))) ≤ N * μ * w (z.val (der_108 X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (der_108 aev_100 (u a)))) ≤ μ * w (z.val (der_108 X.D (ι ∘ u a ∘ e))))

def FiniteIndexData (𝒟 : Set ℕ) : Prop := ∀ (X : FieldWithFinitelyGeneratedSubfield), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, der_108 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ,
      ∀ d ∈ 𝒟, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (z : FieldValuedPoint X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J ≤ adelic_height (fun β => z.val (der_108 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ c * J) ∧
            MvPolynomial.eval (fun i => z.val (X.T i)) H = 0

def admissible_error_bound (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.der_117 (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : FieldValuedPoint P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        adelic_height (fun β => z.val (P.der_117 (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|)

def admissible_degree_set_2 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.is_regular_differential m k (f i)) →
  ∀ ε > 0, ∃ U : P.CoordinateSubalgebra f, ∀ d ∈ 𝒟, ∃ C : ℝ, P.coordinate_approximation_condition_1 m k U d ε fun L => C * (1 + L)

def specialization_condition_2 : Prop := field_valued_point_place_bound_condition → ∀ d, FiniteIndexData {d}
def finite_index_univ : Prop := field_valued_point_place_bound_condition → FiniteIndexData Set.univ
def number_field_height_bound_condition : Prop := number_field_arithmetic_condition_7 → InjectiveCommutingContraction → ∀ 𝒟, FiniteIndexData 𝒟 → admissible_error_bound 𝒟 fun C L => C * (1 + L)
def affine_ratio_cover_of_prime_independence : Prop := ∀ 𝒟, (admissible_error_bound 𝒟 fun C L => C * (1 + L)) → admissible_degree_set_2 𝒟
def absolute_height_condition_4 : Prop := (∀ d, admissible_error_bound {d} fun C L => L + C) → chart_fiber_height_condition
def number_field_absolute_value_condition_22 : Prop := parameter_fiber_height_condition → witt_lift_valuation_condition
def absolute_value_height_hypothesis : Prop := parameter_fiber_height_condition → primitive_zero_sum_radical_bound
def number_field_polynomial_descent : Prop := witt_lift_valuation_condition → smooth_hypersurface_extra_equation
def archimedean_place_condition_1 : Prop := (parameter_fiber_height_condition → Uniform_1) ∧ (chart_fiber_height_condition → abc_field_inequality)

theorem bombieri_lang_height_of_derivation_bound (curve_equation_bounds : field_valued_point_place_bound_condition) (dual : number_field_arithmetic_condition_7) (contraction : InjectiveCommutingContraction) (gate : specialization_condition_2)
    (exists_supported_symplectic_reduction : number_field_height_bound_condition) (exists_curve_derivation_bound : affine_ratio_cover_of_prime_independence) : parameter_fiber_height_condition := fun P m k N f hf d ε hε =>
  let ⟨U, hU⟩ := exists_curve_derivation_bound _ (exists_supported_symplectic_reduction dual contraction _ (gate curve_equation_bounds d)) P m k N f hf ε hε
  let ⟨C, hC⟩ := hU d rfl
  ⟨U, C, hC⟩

theorem bombieri_lang_bound_of_curve_estimate (curve_equation_bounds : field_valued_point_place_bound_condition) (dual : number_field_arithmetic_condition_7) (contraction : InjectiveCommutingContraction) (gate : finite_index_univ)
    (exists_supported_symplectic_reduction : number_field_height_bound_condition) (exists_curve_derivation_bound : affine_ratio_cover_of_prime_independence) : parameter_fiber_height_bound_condition := fun P m k N f hf ε hε =>
  let ⟨U, hU⟩ := exists_curve_derivation_bound _ (exists_supported_symplectic_reduction dual contraction _ (gate curve_equation_bounds)) P m k N f hf ε hε
  ⟨U, fun d => hU d trivial⟩

end w_arith.V
