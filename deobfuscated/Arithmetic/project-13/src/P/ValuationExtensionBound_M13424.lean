import P.PolynomialSizeBounds_M87570
import P.PolynomialSizeBounds_M94870
import P.SpecializedRootHeightBound_M07615

section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial NumberField AbcStatement_1 w_arith.V.EffectiveForm_1 w_arith.V.local_taylor_congruence w_arith.V.ParametricPolynomialPresentation
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst section_frame_intermediate_field_condition)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def bounded_kernel_vector : Prop := ∀ (g : ℕ) (κ π μ ι : Type) [Field κ] [Fintype ι] (p : π → κ)
    (A : μ → ι → MvPolynomial π ℤ),
  card ι ≤ g → (∀ m l, Bounded_1 g (A m l)) →
      (∃ y : ι → κ, y ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * y l = 0) →
    ∃ y : ι → MvPolynomial π ℤ, (∀ l, Bounded_1 (G g) (y l)) ∧ (∃ l, aeval p (y l) ≠ 0) ∧
      ∀ m, ∑ l, aeval p (A m l) * aeval p (y l) = 0

def valuation_extension_polynomial_estimate : Prop := ∀ (g : ℕ) (κ K π ι : Type) [Field κ] [Field K] [CharZero K]
    [Algebra κ K] [Fintype ι]
  (p : π → κ) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ)
  (x : ι → K),
  card ι ≤ 2 * a → (∀ i, Bounded_1 g (ρ i)) → Bounded_1 g h → polynomial_coordinate_family_condition T (fun i => subst p (ρ i)) x →
    ∃ P : MvPolynomial (π ⊕ Option T) ℤ, Bounded_1 (G g) P ∧ subst p P ≠ 0 ∧
      aeval (fun o : Option T => o.elim (aeval x (subst p h)) fun t => x t) (subst p P) = 0

def valuation_extension_integrality_condition : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
    (P W : MvPolynomial ι F) (h : ℝ),
  card ι ≤ 2 * a + 1 → P ≠ 0 → P.totalDegree ≤ g → (∀ α, ht (P.coeff α) ≤ h) → W ∣ P →
      (∃ α, W.coeff α = 1) →
    ∀ α, ht (W.coeff α) ≤ G g * (1 + h)

def coefficient_height_condition {γ γ' F : Type} [Fintype γ'] [Field F] [NumberField F] (c : γ → F) (c' : γ' → F)
    (j : γ → γ') (e : ℕ)
    (h : ℝ) : Prop := c' ∘ j = c ∧ card γ' ≤ e ∧ ∀ k, ht (c' k) ≤ h

def valuation_extension_bound : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [NumberField F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
      card γ ≤ g →
  (∀ i, Bounded_1 g (ρ i)) → polynomial_coordinate_family_condition (Finset.univ.map e) (fun i => subst c (ρ i)) x →
      AlgebraicIndependent F (x ∘ e) →
    ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (j : γ → γ') (θ : MvPolynomial (γ' ⊕ ι) ℤ)
      (W B : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
      (A : ι → Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)),
      coefficient_height_condition c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧ Bounded_1 (G g) θ ∧ height_polynomial_bound (G g) W ∧
          height_polynomial_bound (G g) B ∧
      (∀ l, height_polynomial_bound (G g) (A l)) ∧ W.Monic ∧
      let c'' := algebraMap F K ∘ c'
      let ϑ := eval_nested_mv_polynomial c'' x θ
      eval_polynomial_mv_polynomial c'' (x ∘ e) ϑ W = 0 ∧ nested_polynomial_relation c'' (x ∘ e) ϑ W ∧ eval_polynomial_mv_polynomial c'' (x ∘ e) ϑ B ≠ 0 ∧
        ∀ l, eval_polynomial_mv_polynomial c'' (x ∘ e) ϑ B * x l = eval_polynomial_mv_polynomial c'' (x ∘ e) ϑ (A l)

def integral_mv_polynomial_bound : Prop := ∀ (g : ℕ) (K γ ι : Type) [Field K] (c : γ → K) (t : ι → K) (ϑ : K)
  (W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic → height_polynomial_bound g W → height_polynomial_bound g b →
      eval_polynomial_mv_polynomial c t ϑ W = 0 →
  nested_polynomial_relation c t ϑ W → eval_polynomial_mv_polynomial c t ϑ b ≠ 0 →
      ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (b' : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
    Bounded_1 (G g) q ∧ height_polynomial_bound (G g) b' ∧ eval_nested_mv_polynomial c t q ≠ 0 ∧ eval_nested_mv_polynomial c t q =
        eval_polynomial_mv_polynomial c t ϑ b' * eval_polynomial_mv_polynomial c t ϑ b

def arithmetic_polynomial_condition_14 : Prop := ∀ (g s : ℕ) (F γ ι Ψ : Type) [Field F] [NumberField F] [Fintype γ]
    [Fintype ι] [Fintype Ψ]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ)
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  0 < s → card ι ≤ a → card γ + card Ψ ≤ g → (∀ i, Bounded_1 g (ρ i)) →
  polynomial_coordinate_family_condition (Finset.univ.map e) (fun i => subst c (ρ i)) x → (∀ l, x l ≠ 0) →
  (∀ f, Bounded_1 g (num f) ∧ Bounded_1 g (den f) ∧ eval_nested_mv_polynomial c x (num f) ≠ 0 ∧ eval_nested_mv_polynomial c x (den f) ≠ 0) →
    bounded_field_coordinates (G g) (G g * (1 + ∑ k, ht (c k))) (x ∘ e) ∨
    ∃ (γ' Φ : Type) (_ : Fintype γ') (_ : Fintype Φ) (𝓜 : ProjectiveImageCriterion γ' s Φ Unit) (c' : γ' → F)
        (j : γ → γ') (ϑ : F)
      (v : Φ → F) (co : ι → Φ) (sym : Ψ → Φ), coefficient_height_condition c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧
      theta_value_entry_nonvanishing (G g) 𝓜 (witt_constraint_polynomials c') ∧ DifferentialGenericPoint 𝓜 c' (x ∘ e) ϑ v ∧ v ∘ co = x ∧
      (∀ f, ht (v f) ≤ G g * (1 + ∑ k, ht (c k) + ∑ l, ht (x l))) ∧
      ∀ (S : Type) [CommRing S] (c'' : γ' → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
          graded_configuration_bound (witt_constraint_polynomials c') c'' →
        DifferentialGenericPoint 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (eval_nested_mv_polynomial (c'' ∘ j) (v' ∘ co) (den f)) ∧
            v' (sym f) * eval_nested_mv_polynomial (c'' ∘ j) (v' ∘ co) (den f) = eval_nested_mv_polynomial (c'' ∘ j) (v' ∘ co) (num f)) ∧
          ∀ h, Bounded_1 g h → eval_nested_mv_polynomial c x h = 0 → eval_nested_mv_polynomial (c'' ∘ j) (v' ∘ co) h = 0

def polynomial_estimate_of_step_and_bounded_kernel : Prop := ∀ a G G', SiegelGeneratorStep a G G' → bounded_kernel_vector G → valuation_extension_polynomial_estimate a G'
def arithmetic_polynomial_estimate_13 : Prop := ∀ a G G', SiegelGeneratorStep a G G' → Lang_1.specialized_root_height_bound G → quot_of_size_height_bound G →
    valuation_extension_integrality_condition a G'
def valuation_extension_polynomial_height_condition : Prop := ∀ a G G', SiegelGeneratorStep a G G' → quot_of_size_height_bound G → valuation_extension_polynomial_estimate a G →
    valuation_extension_integrality_condition a G → valuation_extension_bound a G'
def arithmetic_polynomial_of_siegel_step : Prop := section_frame_intermediate_field_condition → intermediate_field_polynomial_condition_57 → field_elimination_condition → ∀ a G G',
    SiegelGeneratorStep a G G' → quot_of_size_height_bound G →
  valuation_extension_polynomial_estimate a G → valuation_extension_bound a G → integral_mv_polynomial_bound G → arithmetic_polynomial_condition_14 a G'

end w_arith.V.CoprimeSumHypotheses
