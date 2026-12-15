import P.DedekindExtensionProperty_M99131

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.arithmetic_degree_condition_6
open MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1
open AbcStatement_1 (ht)
open Fintype (card)

def is_globally_integral : Prop := ∀ (F E γ σ : Type) [Field F] [Field E] [Algebra F E] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] (s r : ℕ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (π : E →ₗ[F] F)
  (c : γ → F) (t : Fin s → F) (ϑ : F),
  (∀ (w : γ ⊕ Fin s → E) l,
    π (𝒮.extended_substitution (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w l) = 𝒮.extended_substitution c t ϑ (π ∘ w) l) ∧
  ∀ w : γ → E, 𝒮.integral_parameter_condition ρ (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w →
    𝒮.integral_parameter_condition ρ c t ϑ (π ∘ w)

def scaled_substitution_monic_relation : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] [Field E] [NumberField E] [Algebra F E] (s r n N : ℕ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) ρ (c : γ → F)
  (B : ℝ) (y : Finset E) (z : Fin (card σ) → γ → E) q t₀ h_loc_18741 (D : 𝓞 F),
  𝒮.indexed_polynomial_family_parameter_condition ρ (algebraMap F E ∘ c) n z q t₀ h_loc_18741 → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N → (∀ b k, z b k ∈ y) →
  (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) → (∀ φ : F →+* ℂ, ‖φ (D : F)‖ ≤ Real.exp B) →
  (∀ x ∈ y, IsIntegral ℤ (algebraMap F E (D : F) * x) ∧
    ∀ τ : E →+* ℂ, ‖τ (algebraMap F E (D : F) * x)‖ ≤ 2 * Real.exp B) →
  ∀ (t : Fin s → F) (ϑ : F), 𝒮.Regular_1 c t ϑ → ∀ b I (u : Fin s → E), 𝒮.row_100 c t ϑ I ≠ 0 →
    (∀ j, 𝒮.extended_substitution (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) (I j) = 0) →
    ∀ l, ∃ (e : Fin n → Fin N → E) (f : Fin n → Fin N → F),
      (∀ k j, IsIntegral ℤ (e k j) ∧ ∀ τ : E →+* ℂ, ‖τ (e k j)‖ ≤ 2 * Real.exp ((n - k : ℕ) * B)) ∧
      (∀ k j (w : FinitePlace F), (∀ I', w (𝒮.row_100 c t ϑ I') ≤ w (𝒮.row_100 c t ϑ I)) → w (f k j) ≤ 1) ∧
      (∀ k j (w : InfinitePlace F), (∀ I', w (𝒮.row_100 c t ϑ I') ≤ w (𝒮.row_100 c t ϑ I)) → w (f k j) ≤ 1) ∧
      (algebraMap F E (D : F) *
          𝒮.extended_substitution (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l) ^ n +
        ∑ k, (∑ j, e k j * algebraMap F E (f k j)) * (algebraMap F E (D : F) *
          𝒮.extended_substitution (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l) ^ (k : ℕ) = 0

def tangent_coordinate_measure_condition : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] [Field E] [NumberField E] [Algebra F E] [FiniteDimensional F E] (s r n N : ℕ)
  (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) ρ (c : γ → F) (B R : ℝ) (y : Finset E) (z : Fin (card σ) → γ → E) q t₀ h_loc_18741 (D : 𝓞 F)
  (ω : E), 𝒮.indexed_polynomial_family_parameter_condition ρ (algebraMap F E ∘ c) n z q t₀ h_loc_18741 → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N →
  (∀ b k, z b k ∈ y) → (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) →
  (∀ φ : F →+* ℂ, ‖φ (D : F)‖ ≤ Real.exp B) →
  (∀ x ∈ y, IsIntegral ℤ (algebraMap F E (D : F) * x) ∧
    ∀ τ : E →+* ℂ, ‖τ (algebraMap F E (D : F) * x)‖ ≤ 2 * Real.exp B) →
  IsIntegral ℤ ω → (∀ τ : E →+* ℂ, ‖τ ω‖ ≤ R) →
  ∀ (t : Fin s → F) (ϑ : F), 𝒮.Regular_1 c t ϑ → ∀ b,
    𝒮.integral_parameter_condition ρ c t ϑ (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) ∧
    ∀ I v, 𝒮.row_100 c t ϑ I ≠ 0 →
      (∀ j, 𝒮.extended_substitution c t ϑ
        (Sum.elim (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.row_100 c t ϑ I') ≤ w (𝒮.row_100 c t ϑ I)) →
        w (𝒮.extended_substitution c t ϑ (Sum.elim (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) v) l) ≤
          1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.row_100 c t ϑ I') ≤ w (𝒮.row_100 c t ϑ I)) →
        w (𝒮.extended_substitution c t ϑ (Sum.elim (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) v) l) ≤
          finrank F E * (R * (2 * (2 * N * Real.exp B)))

def siegel_generator_of_lift : Prop := is_globally_integral → scaled_substitution_monic_relation → finite_place_trace_le_one_of_monic_relation → infinite_place_trace_mul_root_bound → tangent_coordinate_measure_condition

def integral_subset_monomials_of_trace_selection : Prop := ∀ (F γ σ E : Type) [Field F] [CharZero F] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] [Field E] [Algebra F E] [FiniteDimensional F E] (s r : ℕ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → F)
  (y : Finset E) (z : Fin (card σ) → γ → E) (t₀ : Fin s → E) (h_loc_18741 : E) (Ω : Finset E), (∀ b k, z b k ∈ y) →
  (∀ ω ∈ Ω, ω ∈ Algebra.adjoin F (y : Set E)) →
  Subalgebra.toSubmodule (Algebra.adjoin F (y : Set E)) ≤ Submodule.span F (Ω : Set E) →
  𝒮.IntegralSubsetMonomials (algebraMap F E ∘ c) t₀ h_loc_18741 z → ∃ complexity_select_option : Fin (card σ) → Option (E × Fin (card σ)),
    (∀ b p, complexity_select_option b = some p → p.1 ∈ Ω) ∧ 𝒮.IntegralSubsetMonomials (algebraMap F E ∘ c) t₀ h_loc_18741 fun b k =>
      algebraMap F E ((complexity_select_option b).elim 0 fun p => Algebra.trace F E (p.1 * z p.2 k))

def number_field_integrality_condition_12 : Prop := dedekind_extension_property → integral_subset_monomials_of_trace_selection

def number_field_poly_system_condition : Prop := number_field_extension_condition → lmul_charpoly_coeff_height_bound → adjoin_le_span_insert_one_pow → integral_subset_monomials_of_trace_selection → tangent_coordinate_measure_condition →
  w_arith.FieldPointFunctor.number_field_polynomial_condition_134

end w_arith.Variants_1.FieldPointFunctor.arithmetic_degree_condition_6
