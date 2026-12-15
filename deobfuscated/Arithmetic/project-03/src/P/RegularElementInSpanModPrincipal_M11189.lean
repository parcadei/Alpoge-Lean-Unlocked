module
public import Mathlib

@[expose] public section

namespace w_arith.AbelianHeights_1.dedekind_fiber

def integral_ideal_condition : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (a : A), a ≠ 0 →
    IsLocalRing.maximalIdeal A ∈ associatedPrimes A (A ⧸ Ideal.span {a}) →
    (IsLocalRing.maximalIdeal A).IsPrincipal

def height_eq_one_of_associated_prime_principal : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (a : A) (P : Ideal A), a ≠ 0 → P ∈ associatedPrimes A (A ⧸ Ideal.span {a}) → P.height = 1

def associated_prime_principal_height_one_reduction : Prop :=
  integral_ideal_condition → height_eq_one_of_associated_prime_principal

def ideal_integrality_bound : Prop :=
  ∀ (k A M : Type) [Field k] [CommRing A] [Algebra k A] [IsNoetherianRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] (V : Submodule k A),
    (∀ P ∈ associatedPrimes A M, ¬ (V : Set A) ⊆ P) →
    ∃ F : Finset (Submodule k A), (∀ U ∈ F, ¬ V ≤ U) ∧
      ∀ c ∈ V, (∀ U ∈ F, c ∉ U) → IsSMulRegular M c

def integral_ideal_comparison : Prop :=
  ∀ (k E : Type) [Field k] [Infinite k] [AddCommGroup E] [Module k E] (V : Submodule k E)
    (F : Finset (Submodule k E)), V ≠ ⊥ → (∀ U ∈ F, ¬ V ≤ U) →
    ∃ c ∈ V, c ≠ 0 ∧ ∀ U ∈ F, c ∉ U

def regular_element_in_span_mod_principal : Prop :=
  ∀ (k A : Type) [Field k] [Infinite k] [CommRing A] [IsDomain A] [Algebra k A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] {σ : Type} (χ : σ → A),
    (∀ P : Ideal A, P.IsPrime → Ideal.span (Set.range χ) ≤ P → 2 ≤ P.height) →
    ∀ h_arg_1575 ∈ Submodule.span k (Set.range χ), h_arg_1575 ≠ 0 →
    ∃ F : Finset (Submodule k A), (∀ U ∈ F, ¬ Submodule.span k (Set.range χ) ≤ U) ∧
      (∀ h_arg_949 ∈ Submodule.span k (Set.range χ), (∀ U ∈ F, h_arg_949 ∉ U) →
        IsSMulRegular (A ⧸ Ideal.span {h_arg_1575}) h_arg_949) ∧
      ∃ h_arg_949 ∈ Submodule.span k (Set.range χ), h_arg_949 ≠ 0 ∧ IsSMulRegular (A ⧸ Ideal.span {h_arg_1575}) h_arg_949

def ideal_integral_relation : Prop :=
  ∀ (A : Type) [CommRing A] (a b : A), IsSMulRegular A a →
    IsSMulRegular (A ⧸ Ideal.span {a}) b →
    ∀ (m n : ℕ) (u v : A), b ^ n * u = a ^ m * v → ∃ t, u = a ^ m * t ∧ v = b ^ n * t

def integral_ideal_compatibility : Prop :=
  ∀ (A : Type) [CommRing A] (a b : A), IsSMulRegular A a → IsSMulRegular A b →
    (∀ (m n : ℕ) (u v : A), b ^ n * u = a ^ m * v → ∃ t, u = a ^ m * t ∧ v = b ^ n * t) →
    ∀ z : Localization.Away (a * b),
      (∃ (u : A) (m : ℕ), z * algebraMap A _ (a ^ m) = algebraMap A _ u) →
      (∃ (v : A) (n : ℕ), z * algebraMap A _ (b ^ n) = algebraMap A _ v) →
      ∃ t : A, z = algebraMap A _ t

def integral_ideal_extension_condition : Prop :=
  ∀ (A : Type) [CommRing A] (a b : A), IsSMulRegular A a → IsSMulRegular A b →
    IsSMulRegular (A ⧸ Ideal.span {a}) b →
    ∀ z : Localization.Away (a * b),
      (∃ (u : A) (m : ℕ), z * algebraMap A _ (a ^ m) = algebraMap A _ u) →
      (∃ (v : A) (n : ℕ), z * algebraMap A _ (b ^ n) = algebraMap A _ v) →
      ∃ t : A, z = algebraMap A _ t

end w_arith.AbelianHeights_1.dedekind_fiber
