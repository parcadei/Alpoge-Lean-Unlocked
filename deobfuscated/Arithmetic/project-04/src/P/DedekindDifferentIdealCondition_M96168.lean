module
public import P.DifferentialPointConfiguration_M06667
public import Mathlib.RingTheory.DedekindDomain.Different

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Polynomial IntermediateField

def function_field_uniformizer_existence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ O : ValuationSubring K, valuation_subring_condition_1 k K O →
    (∃ x : K, x ∉ O) → ∃ π : K, is_uniformizer K O π

def uniformizer_derivative_integral : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ (O : ValuationSubring K) (π : K), valuation_subring_condition_1 k K O →
    is_uniformizer K O π → ∀ u ∈ O, polynomial_pair_eval k K π u ∈ O

def different_ideal_condition_4 : Prop := uniformizer_derivative_integral → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ (O : ValuationSubring K) (π : K), valuation_subring_condition_1 k K O →
    is_uniformizer K O π → ∀ s : K,
      differential_regular_at k K O (s • KaehlerDifferential.D k K t) ↔ s / polynomial_pair_eval k K t π ∈ O

def dedekind_different_ideal_condition : Prop := uniformizer_derivative_integral → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (t : K) (P : k[X]) (O : ValuationSubring K) (π : K), Transcendental k t → FiniteDimensional k⟮t⟯ K →
    Irreducible P → DifferentialPointConfiguration k K t P O → is_uniformizer K O π →
      polynomial_pair_eval k K t π * aeval t P / π ∈ O ∧ π / (polynomial_pair_eval k K t π * aeval t P) ∈ O

def different_ideal_condition_2 : Prop := ∀ (A B : Type) [CommRing A] [IsDomain A] [IsDedekindDomain A] [CommRing B] [IsDomain B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B] [Algebra ℚ A] (p : Ideal A)
  [p.IsMaximal] (P : Ideal B) [P.IsPrime] (e : ℕ), p ≠ ⊥ → 0 < e → P ^ e ∣ p.map (algebraMap A B) →
    ¬ P ^ (e + 1) ∣ p.map (algebraMap A B) → ¬ P ^ e ∣ differentIdeal A B

def different_ideal_condition_1 : Prop := different_ideal_condition_2 → function_field_uniformizer_existence → ∀ (k K : Type) [Field k] [CharZero k] [Field K]
  [Algebra k K] (t : K) (P : k[X]), Transcendental k t → FiniteDimensional k⟮t⟯ K → Irreducible P → ∀ s : K,
    (∀ x ∈ valuation_fiber k K t P, ∃ a b : k[X], ¬ P ∣ b ∧ (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b) ↔
      ∀ O : ValuationSubring K, DifferentialPointConfiguration k K t P O → ∀ π : K, is_uniformizer K O π → s * aeval t P / π ∈ O

def dedekind_different_condition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (P : k[X]),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → Irreducible P → ∀ s : K,
    (∀ O : ValuationSubring K, DifferentialPointConfiguration k K t P O → differential_regular_at k K O (s • KaehlerDifferential.D k K t)) ↔
      ∀ x ∈ valuation_fiber k K t P, ∃ a b : k[X], ¬ P ∣ b ∧ (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b

def dedekind_different_of_local_conditions : Prop := function_field_uniformizer_existence → uniformizer_derivative_integral → different_ideal_condition_4 → dedekind_different_ideal_condition →
  different_ideal_condition_2 → different_ideal_condition_1 → dedekind_different_condition

end w_arith.tower_pairing_criterion
