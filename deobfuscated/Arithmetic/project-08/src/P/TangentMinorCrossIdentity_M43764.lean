module
public import P.FgAdjoinAndIsTranscendenceBasis_M38282
public import P.EvalWeightedHomogeneousScale_M41776

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V AbcStatement_1 Finset

structure Base (σ : Type) : Type 1 where
  k : Type
  [field : Field k]
  [charZero : CharZero k]
  b : σ → k
  adjoin_eq : adjoin ℚ (Set.range b) = ⊤

attribute [instance] Base.field Base.charZero

section Defs
variable {k F : Type} [Field k] [Field F]

def point_preserves_bounded_nonvanishing (z : FieldValuedPoint k F) (Γ : Finset k) : Prop := (∀ g ∈ Γ, g ∈ z.A) ∧ ∀ q : ℚ, (q : k) ∈ z.A

def map_polynomial_at_point (z : FieldValuedPoint k F) (B : k[X]) : F[X] := ∑ j ∈ B.support, monomial j (z.val (B.coeff j))

def spec (z : FieldValuedPoint k F) (G : k[X][X]) : F[X][X] := ∑ i ∈ G.support, monomial i (map_polynomial_at_point z (G.coeff i))

def Over {L : Type} [Field L] [Algebra k L] (z : FieldValuedPoint L F) (z₀ : FieldValuedPoint k F) : Prop :=
  ∀ c ∈ z₀.A, algebraMap k L c ∈ z.A ∧ z.val (algebraMap k L c) = z₀.val c

def Birational_1 (G G' : k[X][X]) : Prop := ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y t' y' : K),
  IntegralProjectiveFamily G t y ∧ IntegralProjectiveFamily G' t' y'

def abs_value_bound (w : AbsoluteValue F ℝ) (N : ℕ) (x : F) (B : ℝ) : Prop := w x ≤ N * B ∧ (IsNonarchimedean w → w x ≤ B)

def adelic_height_sum [NumberField F] (a : InfinitePlace F → F) (b : FinitePlace F → F) : ℝ :=
  (∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ w : FinitePlace F, Real.log (w (b w))) / finrank ℚ F

def projective_point_field_condition {L M : Type} [Field L] [Algebra k L] [Fintype M] [NumberField F] (D : M → Derivation k L L) (z : FieldValuedPoint L F)
    (S : Finset L) (Ξ : M → Finset L) (E : ℝ) : Prop :=
  ∀ (a : M → InfinitePlace F → L) (b : M → FinitePlace F → L), (∀ i v, a i v ∈ Ξ i) → (∀ i w, b i w ∈ Ξ i) →
    (∀ w : FinitePlace F, (∀ c ∈ S, w (z.val c) = 1) → ∀ i, w (z.val (b i w)) = 1) →
      ∑ i, adelic_height_sum (fun v => z.val (D i (a i v) / a i v)) (fun w => z.val (D i (b i w) / b i w)) ≤ E

def derivation_finset_family_compatibility {L M : Type} [Field L] [Algebra k L] (D : M → Derivation k L L) (Ξ : M → Finset L) : Prop :=
  ∃ r : M → ℕ, Function.Injective r ∧ ∀ i, ∀ u ∈ Ξ i, D i u ≠ 0 ∧ ∀ j, r i < r j → D j u = 0

variable {K : Type} [Field K] [Algebra k K] {𝓑 : Med_100 k K} {M : Type} [DecidableEq M]
  (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M)

def complex_matrix_coefficient (a b : 𝓑.sta_100) : P.L := (Matrix.of fun b' c => exi_110 P (.inr (j c)) b')⁻¹ a b

def dual_number_eval_1 (a : 𝓑.sta_100) (i : M) : P.L := ∑ b, complex_matrix_coefficient P j a b * exi_110 P (.inr i) b

def tangent_minor_cross_identity (o : M) (a₀ a : 𝓑.sta_100) (i : M) : P.L :=
  dual_number_eval_1 P j a i / dual_number_eval_1 P j a o / (dual_number_eval_1 P j a₀ i / dual_number_eval_1 P j a₀ o)

def finsum_over_fiber_eq_base_add_ite (o : M) (a₀ a₁ : 𝓑.sta_100) (i : M) : P.L := P.pd (.inr i) (tangent_minor_cross_identity P j o a₀ a₁ i) / dual_number_eval_1 P j a₀ i
end Defs

def IntegralZeroSetBounds : Prop := ∀ (σ : Type) [Finite σ] (Γ : (X : Base σ) → Finset X.k), ∃ (n : ℕ) (X : Fin n → Base σ),
  ∀ (F : Type) [Field F] [CharZero F] (b : σ → F), ∃ (i : Fin n) (z : FieldValuedPoint (X i).k F), point_preserves_bounded_nonvanishing z (Γ (X i)) ∧
    ∀ s, (X i).b s ∈ z.A ∧ z.val ((X i).b s) = b s

def SiegelGeneratorStep : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K)
  (D : Derivation k K K), IntegralProjectiveFamily G t y → ∀ Γ : Finset K, ∃ (Γ₀ : Finset k) (B : k[X]), B.Monic ∧
    (∀ i, B.coeff i ∈ Γ₀) ∧ ∀ (F : Type) [Field F] (z₀ : FieldValuedPoint k F), point_preserves_bounded_nonvanishing z₀ Γ₀ → ∀ t' y' : F,
      (spec z₀ G).evalEval t' y' = 0 → (map_polynomial_at_point z₀ B).eval t' ≠ 0 → ∃ z : FieldValuedPoint K F, point_preserves_bounded_nonvanishing z Γ ∧ Over z z₀ ∧
        z.val t = t' ∧ z.val y = y' ∧ ∀ D' : Derivation ℤ F F, D t = 1 → (∀ c, D' (z₀.val c) = 0) →
          ∀ g ∈ Γ, D' (z.val g) = z.val (D g) * D' t'

def basis_coordinate_space : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K)
  (D : Derivation k K K), IntegralProjectiveFamily G t y → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P : DerivationEmbeddingFamily D ι)
    (Γ : Finset P.L), ∃ (Γ₀ : Finset k) (N : ℕ), ∀ (F : Type) [Field F] (z₀ : FieldValuedPoint k F), point_preserves_bounded_nonvanishing z₀ Γ₀ →
      ∀ T : Set (F × F), (∀ p ∈ T, (spec z₀ G).evalEval p.1 p.2 = 0) → N < (Prod.fst '' T).encard →
        ∃ z : FieldValuedPoint P.L F, point_preserves_bounded_nonvanishing z Γ ∧ Over z z₀ ∧ ∀ i, (z.val (P.x i t), z.val (P.x i y)) ∈ T

def projective_family_specialization_obstruction : Prop := ∀ (k : Type) [Field k] [CharZero k] (G : k[X][X]),
  (∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), IsCurveFunctionField k K ∧ IntegralProjectiveFamily G t y) ∨
    ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : FieldValuedPoint k F), point_preserves_bounded_nonvanishing z Γ →
      ∀ (K : Type) [Field K] [Algebra F K] (t y : K), IsCurveFunctionField F K → ¬ IntegralProjectiveFamily (spec z G) t y

def genus_preservation_under_specialization : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K),
  IsCurveFunctionField k K → IntegralProjectiveFamily G t y → ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : FieldValuedPoint k F), point_preserves_bounded_nonvanishing z Γ →
    ∀ (K' : Type) [Field K'] [Algebra F K'] (t' y' : K'), IntegralProjectiveFamily (spec z G) t' y' → prime_matrix_condition_of_siegel_geometry F K' = prime_matrix_condition_of_siegel_geometry k K

def specialized_function_field_model_transfer : Prop := ∀ (k : Type) [Field k] [CharZero k] (G G' : k[X][X]), Birational_1 G G' → ∃ Γ : Finset k,
  ∀ (F : Type) [Field F] (z : FieldValuedPoint k F), point_preserves_bounded_nonvanishing z Γ → ∀ (K : Type) [Field K] [Algebra F K] (t y : K),
    IntegralProjectiveFamily (spec z G) t y → ∃ t' y' : K, IntegralProjectiveFamily (spec z G') t' y'

def valuation_height_condition_1 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) [Fintype τ] (y : τ → K) (f : K),
  IsAlgebraic (adjoin ℚ (Set.range y)) f → ∃ (Γ : Finset K) (C : ℝ), 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint K F), point_preserves_bounded_nonvanishing z Γ → ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i)))

def dedekind_domain_extension_condition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K) (n : ℕ),
  IntegralProjectiveFamily G t y → G.IsPrimitive → DegreeLe_1 G n → ∀ (k₀ : Subfield k) (p : Fin (2 * n ^ 2 + 1) → k × k),
    Function.Injective (Prod.fst ∘ p) → (∀ i, (p i).1 ∈ k₀ ∧ (p i).2 ∈ k₀ ∧ G.evalEval (p i).1 (p i).2 = 0) →
      ∃ c : k, c ≠ 0 ∧ ∀ i j, c * (G.coeff i).coeff j ∈ k₀

def determinant_absolute_value_condition : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K), IsCurveFunctionField k K → IntegralProjectiveFamily G t y → DegreeLe_1 G n →
    (poi_100 k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (poi_100 k K).encard + c) ∧ prime_matrix_condition_of_siegel_geometry k K ≤ c

def exponent_growth_condition (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  2 ≤ prime_matrix_condition_of_siegel_geometry k K → ∃ (G : k[X][X]) (t y : K), IntegralProjectiveFamily G t y ∧ DegreeLe_1 G (n (prime_matrix_condition_of_siegel_geometry k K))

def Tow_100 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ (σ : Type) [Fintype σ] (X : Base σ), ∃ T : Finset X.k, 0 ∉ T ∧
  ∀ (K : Type) [Field K] [Algebra X.k K] (G : X.k[X][X]) (t y : K) (D : Derivation X.k K K), IntegralProjectiveFamily G t y → D t = 1 →
    ∀ (A M : Type) [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M] (P : DerivationEmbeddingFamily D (A ⊕ M)) (S : Finset P.L)
      (Ξ : M → Finset P.L), 0 ∉ S → (∀ c ∈ T, algebraMap X.k P.L c ∈ S) → (∀ a, P.x (.inl a) t ∈ S) →
      derivation_finset_family_compatibility (P.pd ∘ Sum.inr) Ξ → ∀ ε > (0 : ℝ), ∃ Γ : Finset P.L, ∀ d ∈ 𝒟, ∃ C : ℝ,
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z : FieldValuedPoint P.L F) (H : ℝ), point_preserves_bounded_nonvanishing z Γ → 0 ≤ H →
          (∀ s, ht (z.val (algebraMap X.k P.L (X.b s))) ≤ H) → (∀ i, ht (z.val (P.x i t)) + ht (z.val (P.x i y)) ≤ H) →
            projective_point_field_condition (P.pd ∘ Sum.inr) z S Ξ (2 * ∑ c ∈ S, ht (z.val c) + ε * H + err C (Real.log |(discr F : ℝ)|) / d)

def integer_parameter_condition : Prop := ∀ (σ : Type) [Fintype σ] (X : Base σ) (K : Type) [Field K] [Algebra X.k K]
  (𝓑 : Med_100 X.k K) (y : K), IsCurveFunctionField X.k K → 2 ≤ prime_matrix_condition_of_siegel_geometry X.k K →
    ∃ (Ξ Γ : Finset K) (S : Finset X.k) (C : ℝ), (∀ u ∈ Ξ, 𝓑.D u ≠ 0) ∧ 0 ∉ S ∧ 0 ≤ C ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint K F) (E : ℝ) (S' : Finset K), point_preserves_bounded_nonvanishing z Γ → 0 ≤ E →
        (∀ c ∈ S, algebraMap X.k K c ∈ S') → projective_point_field_condition (fun _ : Unit => 𝓑.D) z S' (fun _ => Ξ) E →
          ht (z.val 𝓑.t) + ht (z.val y) ≤ C * (1 + ∑ s, ht (z.val (algebraMap X.k K (X.b s))) + E)

def absolute_height_condition_2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (𝓑 : Med_100 k K) (M : Type) [DecidableEq M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M),
    (∀ a, ∀ i ∉ Set.range j, dual_number_eval_1 P j a i ≠ 0) ∧ ∀ o ∉ Set.range j, ∀ a₀ a₁, a₀ ≠ a₁ →
      ∀ i ∉ insert o (Set.range j), finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i ≠ 0 ∧
        ∀ i' ∉ insert o (Set.range j), i' ≠ i → P.pd (.inr i') (tangent_minor_cross_identity P j o a₀ a₁ i) = 0

def absolute_value_height_estimate : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ 𝓑 : Med_100 k K, 𝓑.Smooth_1 → Nonempty 𝓑.sta_100 → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M), ∃ Γ₁ : Finset P.L, ∀ η > (0 : ℝ),
      ∃ (S Γ : Finset P.L) (Ξ : M → Finset P.L) (c : 𝓑.sta_100 → P.L) (h : M → P.L) (m : 𝓑.sta_100 → ℕ)
        (e : 𝓑.sta_100 → 𝓑.sta_100 → ℕ) (n N : ℕ), (∀ g ∈ S, g ∈ P.fg_adjoin_and_is_transcendence_basis (Set.range Sum.inl)) ∧
        (∀ i, ∀ u ∈ Ξ i, u ∈ P.fg_adjoin_and_is_transcendence_basis (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) ∧
        (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.sta_100 * m a) ∧ (∀ i, h i ≠ 0) ∧ 0 < n ∧
        ∀ (F : Type) [Field F] (z : FieldValuedPoint P.L F), point_preserves_bounded_nonvanishing z Γ → ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ g ∈ Γ₁, w (z.val g) ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, abs_value_bound w N (z.val (h i)) (μ i ^ n * ν ^ (η * n))) ∧
            ((∀ i l, w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t)⁻¹) ≤ μ i) → ∀ a i,
              abs_value_bound w N (z.val (c a * dual_number_eval_1 P j a i ^ m a))
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ (η * m a)))) ∧
          (IsNonarchimedean w → (∀ g ∈ S, w (z.val g) ≤ 1) → (∀ i a, w (z.val (exi_110 P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ n) ∧
              ∀ a b, w (z.val (c a * complex_matrix_coefficient P j a b ^ m a)) ≤ ∏ b', μ (j b') ^ e a b')

def uniform_place_bound_4 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ 𝓑 : Med_100 k K, 𝓑.Smooth_1 → ∀ (M : Type) [Fintype M] [DecidableEq M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M))
    (j : 𝓑.sta_100 ↪ M) (o : M) (a₀ a₁ : 𝓑.sta_100), o ∉ Set.range j → a₀ ≠ a₁ → ∃ (Γ₁ : Finset P.L) (C₁ : ℝ), 0 ≤ C₁ ∧
      ∀ η > (0 : ℝ), ∀ h_loc_11587 : Finset K, (∀ u ∈ h_loc_11587, 𝓑.D u ≠ 0) → ∃ (S₀ Γ : Finset P.L) (Ξ h_arg_3910 : M → Finset P.L) (C : ℝ),
        0 ∉ S₀ ∧ (∀ g ∈ S₀, g ∈ P.fg_adjoin_and_is_transcendence_basis (Set.range Sum.inl)) ∧ derivation_finset_family_compatibility (P.pd ∘ Sum.inr) Ξ ∧
        derivation_finset_family_compatibility (P.pd ∘ Sum.inr) h_arg_3910 ∧ ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.L F) (S : Finset P.L)
          (E H : ℝ), point_preserves_bounded_nonvanishing z Γ → S₀ ⊆ S → 0 ≤ E → 0 ≤ H → (∀ g ∈ Γ₁, ht (z.val g) ≤ H) →
          projective_point_field_condition (P.pd ∘ Sum.inr) z S Ξ E → projective_point_field_condition (P.pd ∘ Sum.inr) z S h_arg_3910 E →
            (∀ i, projective_point_field_condition (fun _ : Unit => P.pd (.inr i)) z S (fun _ => h_loc_11587.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩)
              (C₁ * (E + η * H) + C)) ∧
            ∀ i i', i ∉ insert o (Set.range j) → i' ∉ insert o (Set.range j) →
              (∀ a, ht (z.val (tangent_minor_cross_identity P j o a₀ a i)) ≤ C₁ * (E + η * H) + C) ∧
                ht (z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i / finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i')) ≤ C₁ * (E + η * H) + C

def place_count_condition (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (𝓑 : Med_100 k K) (G : k[X][X]) (y : K), 𝓑.Smooth_1 → IntegralProjectiveFamily G 𝓑.t y → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M) (o : M) (a₀ a₁ : 𝓑.sta_100), o ∉ Set.range j → a₀ ≠ a₁ →
    prime_matrix_condition_of_siegel_geometry k K + 2 * n (prime_matrix_condition_of_siegel_geometry k K) ^ 2 + 2 ≤ Fintype.card M →
      ∃ G' : P.L[X][X], Birational_1 (G.map (mapRingHom (algebraMap k P.L))) G' ∧ DegreeLe_1 G' (n (prime_matrix_condition_of_siegel_geometry k K)) ∧
        ∀ l l', (G'.coeff l).coeff l' ∈ adjoin ℚ {g | ∃ i i' a, i ∉ insert o (Set.range j) ∧
          i' ∉ insert o (Set.range j) ∧ (g = tangent_minor_cross_identity P j o a₀ a i ∨ g = finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i / finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i')}

def CountingScaleBounds (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ n, ∃ (N : ℕ) (C₁ : ℝ), ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K] (G : F₀[X][X])
    (t y : K), finrank ℚ F₀ = d → IsCurveFunctionField F K → 2 ≤ prime_matrix_condition_of_siegel_geometry F K → IntegralProjectiveFamily (G.map (mapRingHom (algebraMap F₀ F))) t y →
    DegreeLe_1 G n → (Prod.fst '' {p : F₀ × F₀ | G.evalEval p.1 p.2 = 0 ∧
      C₁ * (1 + height_1 G + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) < ht p.1 + ht p.2}).encard ≤ N

def LocalGeneratingSystemBounds (n : ℕ → ℕ) (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ g, 2 ≤ g → ∀ η > (0 : ℝ), ∃ (C₁ : ℝ) (N : ℕ),
  ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K]
    (G : F₀[X][X]) (t y : K) (T : Set (F₀ × F₀)) (H : ℝ), finrank ℚ F₀ = d → IsCurveFunctionField F K → prime_matrix_condition_of_siegel_geometry F K = g →
    IntegralProjectiveFamily (G.map (mapRingHom (algebraMap F₀ F))) t y → DegreeLe_1 G (n g) → height_1 G ≤ H →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0 ∧ ht p.1 + ht p.2 ≤ H) → N < (Prod.fst '' T).encard →
      (∃ (G' : F₀[X][X]) (t' y' : K), IntegralProjectiveFamily (G'.map (mapRingHom (algebraMap F₀ F))) t' y' ∧ DegreeLe_1 G' (n g) ∧
        height_1 G' ≤ η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C) ∧
      ∃ p ∈ T, ht p.1 + ht p.2 ≤ C₁ * height_1 G + η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C

def LocalHeightEstimates : Prop :=
  (∀ d, ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ), finrank ℚ F ≤ d → adjoin ℚ T = ⊤ →
    0 ≤ H → (∀ x ∈ T, ht x ≤ H) → Real.log |(discr F : ℝ)| ≤ c * (1 + H)) ∧
  (∀ (d : ℕ) (H : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B) ∧
  ∀ (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀), ht (f x) = ht x

def subobject_modular_independence_condition : Prop := has_negligible_height.field_valued_point_of_relations → IntegralZeroSetBounds
def absolute_height_condition_35 : Prop := SiegelGeneratorStep → basis_coordinate_space
def number_field_absolute_value_estimate_1 : Prop := invariant_set_absolute_valuation_condition → projective_family_specialization_obstruction
def absolute_value_height_condition_4 : Prop := valuation_absolute_value_comparison_1 → reduced_period_basis_and_differential_laws → SeparatingFormFamily → SiegelGeneratorStep → genus_preservation_under_specialization
def absolute_value_height_condition_2 : Prop := SiegelGeneratorStep → specialized_function_field_model_transfer
def number_field_place_bound_4 : Prop := has_negligible_height.adjoin_specialization_height_bound → valuation_height_condition_1
def absolute_height_bound_7 : Prop := dedekind_extension_property → determinant_absolute_value_condition
def is_defined_over_subfield : Prop := valuation_absolute_value_comparison_1 → reduced_period_basis_and_differential_laws → ∀ n, BoundedCurveFrames n → exponent_growth_condition n
def tower_constants_of_height_interpolation : Prop := number_field_arithmetic_condition_7 → ∀ 𝒟 err, admissible_error_bound 𝒟 err → Tow_100 𝒟 err
def prime_sum_measure_criterion_1 : Prop := reduced_period_basis_and_differential_laws → SeparatingFormFamily → valuation_height_condition_1 → integer_parameter_condition
def exists_separating_partial : Prop := reduced_period_basis_and_differential_laws → absolute_value_valuation_compatibility_13 → absolute_height_condition_2
def local_absolute_value_condition_12 : Prop := reduced_period_basis_and_differential_laws → absolute_value_valuation_compatibility_13 → valuation_normalization_3 → absolute_value_compatibility_13 → valuation_comparison_8 → TaylorValuationEstimates →
  mv_polynomial_norm_condition → polynomial_abs_bound → meromorphic_valuation_condition → absolute_value_height_estimate
def absolute_height_bound_3 : Prop := absolute_height_condition_2 → SeparatingFormFamily → absolute_value_height_estimate → uniform_place_bound_4
def global_absolute_value_condition_12 : Prop := invariant_set_absolute_valuation_condition → reduced_period_basis_and_differential_laws → absolute_value_valuation_compatibility_13 → absolute_height_condition_2 → genus_preservation_under_specialization → dedekind_domain_extension_condition →
  ∀ n, BoundedCurveFrames n → place_count_condition n
def counting_scale_bounds_of_card_bounds : Prop := IntegralZeroSetBounds → projective_family_specialization_obstruction → genus_preservation_under_specialization → valuation_absolute_value_comparison_1 → SiegelGeneratorStep → integer_parameter_condition → has_negligible_height.adjoin_specialization_height_bound →
  ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → Tow_100 𝒟 err → CountingScaleBounds 𝒟 err
def valued_subfield_hypothesis_1 : Prop := IntegralZeroSetBounds → projective_family_specialization_obstruction → genus_preservation_under_specialization → valuation_absolute_value_comparison_1 → reduced_period_basis_and_differential_laws → valuation_comparison_condition_5 → partial_derivation_extension →
  basis_coordinate_space → specialized_function_field_model_transfer → integer_parameter_condition → uniform_place_bound_4 → has_negligible_height.adjoin_specialization_height_bound → ∀ n, place_count_condition n →
    ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → Tow_100 𝒟 err → LocalGeneratingSystemBounds n 𝒟 err
def sharp_uniform_mordell_of_local_height : Prop := determinant_absolute_value_condition → LocalHeightEstimates → ∀ n, exponent_growth_condition n →
  (∀ d, CountingScaleBounds {d} fun C L => C * (1 + L)) → (∀ d, LocalGeneratingSystemBounds n {d} fun C L => C * (1 + L)) → sharp_uniform_mordell_bound
def uniform_mordell_of_counting_scale : Prop := determinant_absolute_value_condition → ∀ n, exponent_growth_condition n →
  (CountingScaleBounds Set.univ fun C L => C * (1 + L)) → (LocalGeneratingSystemBounds n Set.univ fun C L => C * (1 + L)) → uniform_mordell_count_condition
def sharp_uniform_mordell_of_polynomial_conditions : Prop := LocalHeightEstimates → uniform_mordell_count_condition → sharp_uniform_mordell_count_1
def local_absolute_value_bound_5 : Prop := determinant_absolute_value_condition → LocalHeightEstimates → ∀ n, exponent_growth_condition n →
  (∀ d, CountingScaleBounds {d} fun C L => L + C) → (∀ d, LocalGeneratingSystemBounds n {d} fun C L => L + C) → sharp_mordell_count_condition_1
def polynomial_root_condition : Prop := determinant_absolute_value_condition → sharp_mordell_count_condition_1 → uniform_plane_curve_point_bound

theorem counting_bounds_of_tower_estimates {n : ℕ → ℕ} (compare : determinant_absolute_value_condition) (facts : LocalHeightEstimates) (model : exponent_growth_condition n)
    (tower_1 : ∀ 𝒟 err, admissible_error_bound 𝒟 err → Tow_100 𝒟 err)
    (fil_101 : ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → Tow_100 𝒟 err → CountingScaleBounds 𝒟 err)
    (key : ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → Tow_100 𝒟 err → LocalGeneratingSystemBounds n 𝒟 err)
    (field : sharp_uniform_mordell_of_local_height) (growth_sub_sq_le_sub_dist_sq : uniform_mordell_of_counting_scale) (exists_solution_of_finitely_satisfiable : sharp_uniform_mordell_of_polynomial_conditions) (degree : local_absolute_value_bound_5)
    (energy_gap_le_perturbed_norm_sq : polynomial_root_condition) : integer_ring_condition := by
  have weak : ∀ L : ℝ, 0 ≤ L → Monotone fun C : ℝ => C * (1 + L) := fun L hL _ _ h =>
    mul_le_mul_of_nonneg_right h (by linarith)
  have height_bound_of_log_estimate : ∀ L : ℝ, 0 ≤ L → Monotone fun C : ℝ => L + C := fun L _ _ _ h => by simpa using h
  refine ⟨fun h => field compare facts n model (fun d => fil_101 _ _ weak (tower_1 _ _ (h d)))
    fun d => key _ _ weak (tower_1 _ _ (h d)), fun h => ?_, fun h => ?_⟩
  · have hs := growth_sub_sq_le_sub_dist_sq compare n model (fil_101 _ _ weak (tower_1 _ _ h)) (key _ _ weak (tower_1 _ _ h))
    exact ⟨hs, exists_solution_of_finitely_satisfiable facts hs⟩
  · have hd := degree compare facts n model (fun d => fil_101 _ _ height_bound_of_log_estimate (tower_1 _ _ (h d)))
      fun d => key _ _ height_bound_of_log_estimate (tower_1 _ _ (h d))
    exact ⟨hd, energy_gap_le_perturbed_norm_sq compare hd⟩

end Corollaries_1.Curves_1
