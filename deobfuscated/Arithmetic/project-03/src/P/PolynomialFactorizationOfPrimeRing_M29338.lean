module
public import P.Value_M21121

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open MvPolynomial

def ProjectiveImageCriterion.frame_polynomial_frobenius_condition {k : Type} [Field k] {𝒮 : SmoothHomogeneousPresentation k} {R : Type} [CommRing R]
    [Algebra k R] (M : ProjectiveImageCriterion 𝒮 R) (p : ℕ) (P : 𝒮.DiscreteScaleBounds → 𝒮.Frame → MvPolynomial 𝒮.Coord R) :
    Prop :=
  ∃ (δ : M.polynomial_ring_eq → R) (h_arg_4253 : 𝒮.Frame → Fin 𝒮.dim → M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image)
    (ϖ : 𝒮.Frame → 𝒮.Coord → Fin 𝒮.dim → M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image), FrobeniusDerivation p M.approximate_translations_of_small_range.base 1 δ ∧
    (∀ f, M.approximate_translations_of_small_range.scaled_translation_derivation p (M.univariate_coordinate_grading f) δ (h_arg_4253 f) (ϖ f)) ∧
    ∀ l f, P l f = M.binary_polynomial_map_1.polynomial l.1 l.2 (h_arg_4253 f) (ϖ f)

def PolynomialReconstructionConditions.frame_reduction_condition {k : Type} [Field k] {𝒮 : SmoothHomogeneousPresentation k} (𝒜 : PolynomialReconstructionConditions 𝒮) (p : ℕ)
    (P : 𝒮.DiscreteScaleBounds → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red) : Prop :=
  𝒜.gen.frame_polynomial_frobenius_condition p (fun l f => map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen) (P l f)) ∧
    ∀ a, (𝒜.loc a).frame_polynomial_frobenius_condition p fun l f => map ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) (P l f)

def prime_ring_polynomial_factorization_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (ε : R)
    (δ : B → R), FrobeniusDerivation p 𝒟.base ε δ → ∃ ϖ, 𝒟.lift_compatibility p ε δ ϖ

theorem polynomial_factorization_of_prime_ring (h : exists_frobenius_derivation_reduction_lift) (h' : lift_compatibility_of_reduction_lift) : prime_ring_polynomial_factorization_condition := by
  intro p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ
  obtain ⟨δ', prime_measure_eq_3⟩ := h p g n n' ι B S R K 𝒟 ε δ hδ
  exact h' p g n n' ι B S R K 𝒟 ε δ δ' prime_measure_eq_3

def iterated_polynomial_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : SmoothHomogeneousPresentation k) (R : Type)
    [CommRing R] [Nontrivial R] [Algebra k R] (M : ProjectiveImageCriterion 𝒮 R), ∃ P, M.frame_polynomial_frobenius_condition p P

def polynomial_congruence_condition_1 : Prop := polynomial_filtration_hypothesis → scaled_derivation_expansion → prime_ring_polynomial_factorization_condition → iterated_polynomial_condition

def polynomial_reduction_hypothesis : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : SmoothHomogeneousPresentation k)
    (R : Type) [CommRing R] [Nontrivial R] [Algebra k R] (M : ProjectiveImageCriterion 𝒮 R)
    (P : 𝒮.DiscreteScaleBounds → 𝒮.Frame → MvPolynomial 𝒮.Coord R) (l : 𝒮.DiscreteScaleBounds) (f : 𝒮.Frame)
    (Q : MvPolynomial 𝒮.Coord R) (κ : R), M.frame_polynomial_frobenius_condition p P →
    IsUnit (M.coord (𝒮.red (𝒮.jacobian f))) →
    (∀ δ ϖ, FrobeniusDerivation p M.approximate_translations_of_small_range.base 1 δ → M.approximate_translations_of_small_range.lift_compatibility p 1 δ ϖ →
      eval (fun i => δ (algebraMap _ _ (𝒮.frame f i))) Q =
        κ * M.coord (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * M.binary_polynomial_map_1.principal_minor_matrix (RingHom.id R)
          l.1 l.2 fun a => M.binary_polynomial_map_1.specialization_at_marked_point (RingHom.id R) (ϖ a)) → Q = C κ * P l f

def graded_polynomial_condition_4 : Prop :=
  scaled_derivation_expansion → prime_ring_polynomial_factorization_condition → polynomial_bound_hypothesis → mv_polynomial_ext_of_eval_on_infinite_field → polynomial_reduction_hypothesis

def polynomial_relation_condition_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : SmoothHomogeneousPresentation k)
    (𝒜 : PolynomialReconstructionConditions 𝒮), ∃ P, 𝒜.frame_reduction_condition p P

def number_field_height_bound_condition : Prop := iterated_polynomial_condition → polynomial_reduction_hypothesis → polynomial_bound_hypothesis → polynomial_relation_condition_1

def polynomial_lifting_hypothesis : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : SmoothHomogeneousPresentation k)
    (𝒜 : PolynomialReconstructionConditions 𝒮) (P : 𝒮.DiscreteScaleBounds → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.frame_reduction_condition p P →
    ∀ (t : kˣ) (z : k) l f,
      eval₂ (C.comp ((𝒜.unit_action t).auxiliary_polynomial_8 : 𝒮.Red →+* 𝒮.Red))
        (fun i => (t : k) ^ p • X i + C (z • 𝒮.red (𝒮.frame f i) ^ p)) (P l f) =
          (t : k) ^ 𝒮.weighted_norm_mul_le p • P l f

def polynomial_relation_condition_37 : Prop := exists_adjusted_frobenius_lift → polynomial_bound_hypothesis → polynomial_reduction_hypothesis → polynomial_lifting_hypothesis

def nested_polynomial_condition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : SmoothHomogeneousPresentation k)
    (𝒜 : PolynomialReconstructionConditions 𝒮) (P : 𝒮.DiscreteScaleBounds → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.frame_reduction_condition p P →
    ∀ l f, (P l f).totalDegree ≤ 𝒮.dim ∧
      (∀ I : 𝒮.Coord →₀ ℕ, (P l f).coeff I = 0 ∨
        ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.weighted_norm_mul_le p ∧ (P l f).coeff I ∈ 𝒮.grade d) ∧
      ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (z : A),
        eval₂ x (fun i => t i + z * x (𝒮.red (𝒮.frame f i)) ^ p) (P l f) = eval₂ x t (P l f)

def multivariate_polynomial_hypothesis_1 : Prop :=
  polynomial_system_condition_34 → homogeneous_polynomial_condition_8 → mixed_polynomial_condition → polynomial_lifting_hypothesis → nested_polynomial_condition_2

def polynomial_denominator_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : SmoothHomogeneousPresentation k)
    (𝒜 : PolynomialReconstructionConditions 𝒮) (P : 𝒮.DiscreteScaleBounds → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.frame_reduction_condition p P →
    ∀ l (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.field_coordinate_relations x →
      FrobeniusDerivation p (x.comp 𝒮.red) 1 δ → ∀ f f',
        x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.value_1 x δ f (P l f) =
          x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.value_1 x δ f' (P l f')

def polynomial_system_condition_42 : Prop := polynomial_filtration_hypothesis → residue_power_condition → polynomial_denominator_condition

def frame_reduction_nonvanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : SmoothHomogeneousPresentation k)
    (𝒜 : PolynomialReconstructionConditions 𝒮) (P : 𝒮.DiscreteScaleBounds → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.frame_reduction_condition p P →
    ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (f : 𝒮.Frame), 𝒜.Regular_1 x →
      x (𝒮.red (𝒮.jacobian f)) ≠ 0 → ∃ l, eval₂ x t (P l f) ≠ 0

def polynomial_relation_hypothesis_10 : Prop := exists_nonvanishing_translation_polynomial → frame_reduction_nonvanishing

def multivariate_polynomial_condition_61 : Prop := valuation_extension_condition_26 → exists_nonvanishing_frame_polynomials → exists_nonvanishing_weighted_frame_polynomials

theorem polynomial_condition_of_relations (h₁ : polynomial_relation_condition_1) (h₂ : nested_polynomial_condition_2) (h₃ : polynomial_denominator_condition)
    (h₄ : frame_reduction_nonvanishing) : exists_nonvanishing_frame_polynomials := by
  intro p _ k _ _ _ 𝒮 𝒜
  obtain ⟨P, hP⟩ := h₁ p k 𝒮 𝒜
  exact ⟨P, fun l => ⟨fun f => (h₂ p k 𝒮 𝒜 P hP l f).1, fun f => (h₂ p k 𝒮 𝒜 P hP l f).2.1,
    fun f => (h₂ p k 𝒮 𝒜 P hP l f).2.2, h₃ p k 𝒮 𝒜 P hP l⟩, h₄ p k 𝒮 𝒜 P hP⟩

end w_arith.AbelianHeights_1.valuation_level_condition
