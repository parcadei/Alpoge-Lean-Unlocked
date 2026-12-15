module
public import P.IntegralFourierSeries_M74964

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 PowerSeries WeierstrassCurve

section finite_polynomial_family

variable {A : Type} [CommRing A]

def satisfies_weierstrass_equation (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) : Prop :=
  constantCoeff P.1 = 0 ∧ constantCoeff P.2 = 0 ∧
    P.2 = P.1 ^ 3 + C W.a₁ * P.1 * P.2 + C W.a₂ * P.1 ^ 2 * P.2 + C W.a₃ * P.2 ^ 2 +
      C W.a₄ * P.1 * P.2 ^ 2 + C W.a₆ * P.2 ^ 3

noncomputable def weierstrass_series_eval_1 (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) : A⟦X⟧ :=
  1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - 2 * C W.a₃ * P.2 - 2 * C W.a₄ * P.1 * P.2 - 3 * C W.a₆ * P.2 ^ 2

def formal_curve_condition (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) (φ : A⟦X⟧) : Prop :=
  constantCoeff φ = 0 ∧ PowerSeries.derivative φ * weierstrass_series_eval_1 W P = PowerSeries.derivative P.1

def formal_point_relation (W : WeierstrassCurve A) (P Q S : A⟦X⟧ × A⟦X⟧) : Prop :=
  ∃ l n : A⟦X⟧, constantCoeff l = 0 ∧ P.2 = l * P.1 + n ∧ Q.2 = l * Q.1 + n ∧ S.2 = l * S.1 + n ∧
    C W.a₁ * l + C W.a₂ * n + C W.a₃ * l ^ 2 + 2 * C W.a₄ * l * n + 3 * C W.a₆ * l ^ 2 * n =
      -(1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3) * (P.1 + Q.1 + S.1) ∧
    C W.a₁ * n + 2 * C W.a₃ * l * n + C W.a₄ * n ^ 2 + 3 * C W.a₆ * l * n ^ 2 - l =
      (1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3) * (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1) ∧
    C W.a₃ * n ^ 2 + C W.a₆ * n ^ 3 - n =
      -(1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3) * (P.1 * Q.1 * S.1)

end finite_polynomial_family

def weierstrass_series_unique_solution : Prop :=
  ∀ (A : Type) [CommRing A] (W : WeierstrassCurve A) (t : A⟦X⟧), constantCoeff t = 0 →
    ∃! w : A⟦X⟧, satisfies_weierstrass_equation W (t, w)

def exists_formal_weierstrass_point_relation : Prop :=
  ∀ (A : Type) [CommRing A] (W : WeierstrassCurve A) (P Q : A⟦X⟧ × A⟦X⟧), satisfies_weierstrass_equation W P →
    satisfies_weierstrass_equation W Q → ∃ S, satisfies_weierstrass_equation W S ∧ formal_point_relation W P Q S

def formal_curve_condition_neg_sub : Prop :=
  ∀ (A : Type) [CommRing A] (W : WeierstrassCurve A) (P Q S : A⟦X⟧ × A⟦X⟧) (φ ψ : A⟦X⟧),
    satisfies_weierstrass_equation W P → satisfies_weierstrass_equation W Q → satisfies_weierstrass_equation W S → formal_point_relation W P Q S →
    formal_curve_condition W P φ → formal_curve_condition W Q ψ → formal_curve_condition W S (-φ - ψ)

def division_polynomial_condition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K),
    (∀ P, satisfies_weierstrass_equation W P → ∃! φ, formal_curve_condition W P φ) ∧
    ∀ P Q φ ψ, satisfies_weierstrass_equation W P → satisfies_weierstrass_equation W Q → formal_curve_condition W P φ → formal_curve_condition W Q ψ →
      ∀ n : ℕ, ((∀ j < n, coeff j P.1 = coeff j Q.1) ↔ ∀ j < n, coeff j φ = coeff j ψ) ∧
        ((∀ j < n, coeff j P.1 = coeff j Q.1) → coeff n P.1 - coeff n Q.1 = coeff n φ - coeff n ψ)

def is_etale_polynomial_presentation {k K : Type} [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k)
    (ι : k⟦X⟧ →ₐ[k] K) (P : k⟦X⟧ × k⟦X⟧) (Q : (W.baseChange K).toAffine.Point) : Prop :=
  (P.1 = 0 ∧ Q = 0) ∨ ∃ x y h, Q = .some x y h ∧ x * ι P.2 = ι P.1 ∧ y * ι P.2 = -1

def unique_etale_presentation_and_transcendence : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K),
    Function.Injective ι → ∀ P, satisfies_weierstrass_equation W P → (∃! Q, is_etale_polynomial_presentation W ι P Q) ∧
      ∀ x y h, is_etale_polynomial_presentation W ι P (.some x y h) → Transcendental k x

open scoped Classical in
def weierstrass_polynomial_estimate_3 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K),
    Function.Injective ι → ∀ P Q S P' Q' S', satisfies_weierstrass_equation W P → satisfies_weierstrass_equation W Q →
      satisfies_weierstrass_equation W S → formal_point_relation W P Q S → is_etale_polynomial_presentation W ι P P' → is_etale_polynomial_presentation W ι Q Q' →
      is_etale_polynomial_presentation W ι S S' → P' + Q' + S' = 0

def point_specialization_condition_1 {k K : Type} [Field k] [Field K] [Algebra k K] {W : WeierstrassCurve k} (ξ : K)
    (Q : (W.baseChange K).toAffine.Point) (N D : Polynomial k) : Prop :=
  IsCoprime N D ∧ Q.xRep 0 * Polynomial.aeval ξ D = Q.xRep 1 * Polynomial.aeval ξ N

open scoped Classical in
def integral_curve_condition_1 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k), W.Δ ≠ 0 → ∀ ξ : K,
    Transcendental k ξ → ∀ (Q R : (W.baseChange K).toAffine.Point) (N D : Fin 4 → Polynomial k),
      point_specialization_condition_1 ξ Q (N 0) (D 0) → point_specialization_condition_1 ξ R (N 1) (D 1) → point_specialization_condition_1 ξ (Q + R) (N 2) (D 2) →
      point_specialization_condition_1 ξ (Q - R) (N 3) (D 3) →
        max (N 2).natDegree (D 2).natDegree + max (N 3).natDegree (D 3).natDegree =
          2 * max (N 0).natDegree (D 0).natDegree + 2 * max (N 1).natDegree (D 1).natDegree

def curve_polynomial_condition : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (ξ η u v : K) (N D N₁ D₁ N₂ D₂ : Polynomial k),
    Transcendental k ξ → IsCoprime N D → IsCoprime N₁ D₁ → IsCoprime N₂ D₂ → (u ≠ 0 ∨ v ≠ 0) →
    η * Polynomial.aeval ξ D = Polynomial.aeval ξ N →
    u * Polynomial.aeval η D₁ = v * Polynomial.aeval η N₁ →
    u * Polynomial.aeval ξ D₂ = v * Polynomial.aeval ξ N₂ →
      max N₂.natDegree D₂.natDegree = max N₁.natDegree D₁.natDegree * max N.natDegree D.natDegree

open scoped Classical in
noncomputable def endomorphism_combination {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    (W : WeierstrassCurve (ZMod p)) (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (P : (W.baseChange K).toAffine.Point) : (W.baseChange K).toAffine.Point :=
  i • P + j • Affine.Point.map (W' := W) φ P +
    l • Affine.Point.map (W' := W) φ (Affine.Point.map (W' := W) φ P)

def endomorphism_combination_polynomial_spec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve (ZMod p)), W.Δ ≠ 0 → ∀ i j l : ℤ,
    ∃ N D : Polynomial (ZMod p), ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K),
      (∀ z, φ z = z ^ p) → ∀ x y h, Transcendental (ZMod p) x →
        point_specialization_condition_1 x (endomorphism_combination W φ i j l (.some x y h)) N D

def curve_reduction_condition : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ W.Δ →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K),
      (∀ z, φ z = z ^ p) → ∀ s : ℤˣ,
        (Nat.card {T // endomorphism_combination (W.map (Int.castRingHom (ZMod p))) φ s 1 0 T = 0} : ℤ) =
          p + 1 + s * frobenius_trace W p

def elliptic_polynomial_bound_1 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ W.Δ → frobenius_trace W p ^ 2 ≤ 4 * p ∧
    ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K), (∀ z, φ z = z ^ p) →
      ∀ x y h, Transcendental (ZMod p) x → IsAlgebraic (ZMod p)
        ((endomorphism_combination (W.map (Int.castRingHom (ZMod p))) φ p (-frobenius_trace W p) 1
          (.some x y h)).xRep 0)

def elliptic_polynomial_relation : Prop :=
  integral_curve_condition_1 → curve_polynomial_condition → endomorphism_combination_polynomial_spec → curve_reduction_condition → elliptic_polynomial_bound_1

def bad_reduction_trace_square_condition : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ W.Δ →
    (frobenius_trace W p ^ 2 = if (p : ℤ) ∣ W.c₄ then 0 else 1) ∧
    ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K), (∀ z, φ z = z ^ p) → ∀ P,
      endomorphism_combination (W.map (Int.castRingHom (ZMod p))) φ p (-frobenius_trace W p) 0 P = 0

def weierstrass_polynomial_identity_1 : Prop := elliptic_polynomial_bound_1 → bad_reduction_trace_square_condition → weierstrass_analytic_condition_1

def curve_series_relation (W : WeierstrassCurve ℤ) (P : ℤ⟦X⟧ × ℤ⟦X⟧) (φ : ℚ⟦X⟧) : Prop :=
  satisfies_weierstrass_equation W P ∧ formal_curve_condition (W.map (Int.castRingHom ℚ))
    (P.1.map (Int.castRingHom ℚ), P.2.map (Int.castRingHom ℚ)) φ

def curve_series_condition_1 (W : WeierstrassCurve ℤ) (φ : ℚ⟦X⟧) : Prop :=
  ∀ p n : ℕ, p.Prime → ¬ p ∣ ((p * coeff n φ - (if p ∣ n then frobenius_trace W p * coeff (n / p) φ else 0) +
    (if p ^ 2 ∣ n then frobenius_trace_1 W p * coeff (n / p ^ 2) φ else 0)) / p : ℚ).den

def elliptic_polynomial_integrality : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (P : ℤ⟦X⟧ × ℤ⟦X⟧) (φ : ℚ⟦X⟧) (p : ℕ), p.Prime → curve_series_relation W P φ →
    (∀ n, (p : ℤ) ∣ coeff n P.1) → ∀ n, ¬ p ∣ (coeff n φ / p : ℚ).den

def elliptic_integrality_of_weierstrass_polynomial : Prop := weierstrass_series_unique_solution → elliptic_polynomial_integrality

def elliptic_polynomial_growth : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (P : ℤ⟦X⟧ × ℤ⟦X⟧) (φ : ℚ⟦X⟧), curve_series_relation W P φ → curve_series_condition_1 W φ

def curve_series_condition : Prop :=
  exists_formal_weierstrass_point_relation → formal_curve_condition_neg_sub → unique_etale_presentation_and_transcendence → weierstrass_polynomial_estimate_3 → elliptic_polynomial_bound_1 → bad_reduction_trace_square_condition →
    elliptic_polynomial_integrality → elliptic_polynomial_growth

def curve_polynomial_identity_condition : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (φ : ℚ⟦X⟧), constantCoeff φ = 0 → curve_series_condition_1 W φ →
    ∃ P, curve_series_relation W P φ

def weierstrass_polynomial_bound_4 : Prop := weierstrass_series_unique_solution → division_polynomial_condition → elliptic_polynomial_growth → curve_polynomial_identity_condition

def weierstrass_polynomial_compatibility : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ), weierstrass_coefficient_condition_1 W a →
    curve_series_condition_1 W (PowerSeries.mk fun n => (a n : ℚ) / n)

def weierstrass_polynomial_condition_2 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), is_period_pair W L → ∀ (φ : ℂ⟦X⟧) (g : ℂ → ℂ),
    constantCoeff φ = 0 → (∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ => coeff n φ * q ^ n) (g q)) →
      ∃ P, satisfies_weierstrass_equation W P ∧ formal_curve_condition W P φ ∧
        ∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ => coeff n P.2 * q ^ n) (weierstrass_uniformization W L (g q))

def singular_curve_condition : Prop :=
  curve_polynomial_identity_condition → weierstrass_polynomial_compatibility → weierstrass_polynomial_condition_2 → division_polynomial_condition → weierstrass_series_unique_solution →
    admissible_weierstrass_coefficients → weierstrass_integral_q_expansion

end Corollaries_1
