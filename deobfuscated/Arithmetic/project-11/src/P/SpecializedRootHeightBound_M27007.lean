import P.StableLiftFamilySucc_M45421
import P.IndependentFieldPresentation_M16595
import P.ProjectiveImageCriterion_M76479
import P.CoordinateMinor_M82343

noncomputable section

namespace ExplicitBounds_1.ArithmeticPolynomials

open _root_.AbcStatement_1 NumberField Height MvPolynomial Module
open Fintype (card)

variable (G : ℕ → ℕ)

def _root_.w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.multi_index_number_field_polynomial_condition : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) + card κ ≤ g → (∀ i, w_arith.V.EffectiveForm_1.Bounded_1 g (ρ i)) →
    (∀ k, w_arith.V.EffectiveForm_1.Bounded_1 g (p k) ∧ w_arith.V.EffectiveForm_1.Bounded_1 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F)
      (v' : σ → κ → F), w_arith.V.EffectiveForm_1.Tangent_1 ρ x v →
      (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k =
        ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      w_arith.V.EffectiveForm_1.Exceptional_1 (G g) (x ∘ .inl) ∨
      ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, w_arith.V.EffectiveForm_1.coordinate_minor u v' (a w) ≠ 0) → (∀ w, w_arith.V.EffectiveForm_1.coordinate_minor u v' (b w) ≠ 0) →
        w_arith.V.adelic_height (w_arith.V.EffectiveForm_1.coordinate_minor u v') (fun I s => u (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
            G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.number_field_polynomial_condition_1 : Prop :=
  ∀ (S : ValuationIntegralityCriterion.System) (lead : S.B → S.σ), S.valid_leading_assignment lead →
    ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
      S.coordinate_frame_condition x v → S.leading_coordinate_condition lead x →
      ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.frame_evaluation_1 lead x v (a w) ≠ 0) ∧
        (∀ w, S.frame_evaluation_1 lead x v (b w) ≠ 0) ∧
        logHeight (S.min_115 v) ≤
          w_arith.V.adelic_height (S.frame_evaluation_1 lead x v) (S.augmented_coordinates_2 lead x) a b +
          ∑ s, NumberFieldPolynomials_2.fib_104 S.β x (S.β (.inl s)) + G (card (S.σ ⊕ S.ν)) * finrank ℚ F

def _root_.w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.number_field_polynomial_hypothesis_2 : Prop :=
  ∀ (S : ValuationIntegralityCriterion.System) (lead : S.B → S.σ) (g : ℕ), S.valid_leading_assignment lead → card S.σ ≤ g →
    ∀ (F : Type) [Field F] (x : S.σ ⊕ S.ν → F), S.leading_coordinate_condition lead x →
      (w_arith.V.EffectiveForm_1.Exceptional_1 g fun t : S.IndependentTriple lead => x (.inl t)) → S.Exceptional_1 (G g) x

def number_field_polynomial_bound_102 : Prop :=
  ∀ (S : ValuationIntegralityCriterion.System) (lead : S.B → S.σ) (n : ℕ), S.valid_leading_assignment lead → card (S.σ ⊕ S.ν) ≤ n →
    (∀ i, NumberFieldPolynomials_2.projective_point_field_condition S.β n (S.ρ i)) → S.leading_coordinate_height_bound lead (1 / (n + 1)) (G n) fun d => G (n + d)

def _root_.w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.multiindex_polynomial_bound : Prop :=
  ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
    card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ w_arith.V.EffectiveForm_1.Bounded_1 g (f k)) →
    (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
      ∃ (M R : ℕ) (a : ι → κ → MvPolynomial ι ℤ), 0 < R ∧ R ≤ G g ∧
        ∀ i, (∀ k, (a i k).IsHomogeneous M ∧ w_arith.V.EffectiveForm_1.Bounded_1 (G g) (a i k)) ∧
          ∑ k, a i k * f k = C (R : ℤ) * X i ^ (M + m)

def _root_.w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.polynomial_integrality_condition_3 : Prop :=
  ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
    card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ w_arith.V.EffectiveForm_1.Bounded_1 g (f k)) →
    (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
      ∀ (F : Type) [Field F] [NumberField F] (x : ι → F),
        m * logHeight x ≤ logHeight (fun k => aeval x (f k)) + G g * finrank ℚ F

def _root_.w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.admissible_multi_index (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  ∀ i j, P.aev_100 j (P.x (T i)) = if i = j then 1 else 0

def _root_.w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.arithmetic_mv_polynomial_condition_2 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
    (u : B → Fin P.n → P.K), w_arith.V.EffectiveForm_1.height_index_condition g P T → w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.admissible_multi_index P T →
    card B ≤ g → (∀ β i, w_arith.V.EffectiveForm_1.Quo_100 g P.x (u β i)) → (∀ β, P.der_117 (u β) ≠ 0) →
    ∃ 𝒢 : Finset P.K, w_arith.V.EffectiveForm_1.Field.subgroup_growth_condition (G g) (P.x ∘ T) 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : w_arith.V.FieldValuedPoint P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
        (w_arith.V.EffectiveForm_1.Exceptional_1 (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
          w_arith.V.adelic_height (fun β => z.val (P.der_117 (u β))) (fun β i => z.val (u β i)) a b ≤
            (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) +
              G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def polynomial_height_condition_58 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : w_arith.V.AffineRatioCover.SeparatingFormFamily P m k f), f ≠ 0 → w_arith.V.EffectiveForm_1.height_index_condition g P T →
    w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.admissible_multi_index P T → w_arith.V.EffectiveForm_1.invariant_family_height_bound g 𝒞 →
    ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧
      w_arith.V.EffectiveForm_1.Field.subgroup_growth_condition (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧ 0 < R ∧
      (∀ a i, w_arith.V.EffectiveForm_1.Quo_100 g P.x (u a i)) ∧
      (∀ a, P.der_117 (u a) ≠ 0) ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : w_arith.V.FieldValuedPoint P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
        (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.der_117 (u a)) ≠ 0) ∧
        (∀ a i, z.val (u a i) ≠ 0) ∧ (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
        ∃ (local_derivative : Fin m → InfinitePlace F → Fin n) (h_arg_5162 : Fin m → FinitePlace F → Fin n),
          w_arith.V.AffineRatioCover.PlacewiseCoordinateData k R (fun i => z.val (f i)) (fun b => z.val (P.x b))
            (fun a => z.val (P.der_117 (u a))) (fun a i => z.val (u a i))
            (w_arith.V.AffineRatioCover.finite_place_point_condition_1 P fun b => z.val (P.x b)) local_derivative h_arg_5162

def polynomial_specialization_condition_26 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : w_arith.V.AffineRatioCover.SeparatingFormFamily P m k f) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.admissible_multi_index P T → w_arith.V.EffectiveForm_1.height_index_condition g P T → w_arith.V.EffectiveForm_1.invariant_family_height_bound g 𝒞 →
    (∀ i, w_arith.V.EffectiveForm_1.Bounded_1 g (p i)) →
    (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w_arith.V.EffectiveForm_1.Specialises_1 P.x y →
      w_arith.V.EffectiveForm_1.Exceptional_1 (G g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.projective_height_1 y +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
            G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.w_arith.V.EffectiveForm_1.Lang_1.specialized_root_height_bound : Prop :=
  ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ] (w : τ → F) (x : F)
    (R : Polynomial (MvPolynomial τ ℤ)), w_arith.V.EffectiveForm_1.height_polynomial_bound g R →
    (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def _root_.w_arith.V.EffectiveForm_1.Lang_1.prime_power_specialization_condition : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K),
    w_arith.V.EffectiveForm_1.height_index_condition g P T → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, w_arith.V.EffectiveForm_1.Quo_100 g P.x (f i / f 0)) →
    ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
      (∀ i, w_arith.V.EffectiveForm_1.Bounded_1 (G g) (p i) ∧ q * f i = aeval P.x (p i)) ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w_arith.V.EffectiveForm_1.Specialises_1 P.x y →
        w_arith.V.EffectiveForm_1.Exceptional_1 (G g) (y ∘ T) ∨
          logHeight y ≤ G g * (finrank ℚ F + logHeight fun i => aeval y (p i))

def _root_.w_arith.V.EffectiveForm_1.Lang_1.uniform_exponent_degree_bounds (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K)
    (𝒞 : w_arith.V.AffineRatioCover.SeparatingFormFamily P m 0 f), w_arith.V.EffectiveForm_1.height_index_condition g P T → w_arith.V.EffectiveForm_1.invariant_family_height_bound g 𝒞 →
    (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, w_arith.V.EffectiveForm_1.Quo_100 g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w_arith.V.EffectiveForm_1.Specialises_1 P.x y →
      w_arith.V.EffectiveForm_1.Exceptional_1 (e g) (y ∘ T) ∨
        logHeight y / finrank ℚ F ≤
          e g * P.projective_height_1 y + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.w_arith.V.EffectiveForm_1.Lang_1.arithmetic_degree_bounds (A e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K)
    (𝒞 : w_arith.V.AffineRatioCover.SeparatingFormFamily P m 0 f), w_arith.V.EffectiveForm_1.height_index_condition g P T → w_arith.V.EffectiveForm_1.invariant_family_height_bound g 𝒞 →
    (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, w_arith.V.EffectiveForm_1.Quo_100 g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w_arith.V.EffectiveForm_1.Specialises_1 P.x y →
      w_arith.V.EffectiveForm_1.Exceptional_1 (e (g + finrank ℚ F)) (y ∘ T) ∨ logHeight y / finrank ℚ F ≤
        A g * (P.projective_height_1 y + Real.log |(discr F : ℝ)| / finrank ℚ F) + e (g + finrank ℚ F)

end ExplicitBounds_1.ArithmeticPolynomials
