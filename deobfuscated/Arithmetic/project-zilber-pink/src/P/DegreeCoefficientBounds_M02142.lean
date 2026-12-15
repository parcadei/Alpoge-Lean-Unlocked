import P.CoordinateMinor_M82343
import P.DedekindFactorialBound_M57941

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open NumberField Height MvPolynomial Module w_arith.V
open w_arith.V.EffectiveForm_1 (Bounded_1 Exceptional_1 Specialises_1 Tangent_1 coordinate_minor height_index_condition invariant_family_height_bound)

variable (G : ℕ → ℕ)

def uniform_arithmetic_bounds_1 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded_1 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Tangent_1 ρ x v →
      Exceptional_1 (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, coordinate_minor x v (a w) ≠ 0) → (∀ w, coordinate_minor x v (b w) ≠ 0) →
        adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * recursive_complexity_bound (G g) F

def degree_coefficient_bounds : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, NumberFieldPolynomials_2.projective_point_field_condition β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Tangent_1 ρ x v →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ NumberFieldPolynomials_2.projective_point_field_condition (β ∘ .inl) (G n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, NumberFieldPolynomials_2.fib_104 β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, NumberFieldPolynomials_2.fib_104 β x b +
            finrank ℚ F * recursive_complexity_bound (G n) F

def exponent_growth_condition_1 : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F), Exceptional_1 (G g) x ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), AffineRatioCover.log_residue_norm w) +
      finrank ℚ F * recursive_complexity_bound (G g) F

def bombieri_lang_height_bounds_1 : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → Bounded_1 g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded_1 (G g) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ finrank ℚ F * recursive_complexity_bound (G g) F

def bombieri_lang_height_bound_4 : Prop :=
  ∀ (g : ℕ) (P : AbcStatement_1.Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : AffineRatioCover.SeparatingFormFamily P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), height_index_condition g P T → invariant_family_height_bound g 𝒞 →
    (∀ i, Bounded_1 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises_1 P.x y → Exceptional_1 (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.projective_height_1 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + recursive_complexity_bound (G g) F

def coset_bound_condition : Prop := uniform_arithmetic_bounds_1 G ∧ degree_coefficient_bounds G ∧ exponent_growth_condition_1 G ∧ bombieri_lang_height_bounds_1 G ∧ bombieri_lang_height_bound_4 G

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
