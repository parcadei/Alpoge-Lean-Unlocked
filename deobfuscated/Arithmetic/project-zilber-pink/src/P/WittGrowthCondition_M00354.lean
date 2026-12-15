module
public import P.ChartPolynomialSubmodule_M70841
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

noncomputable section

universe u

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open MvPolynomial TensorProduct GradedFreeComplex

section scaled_section_pair_decomposition

variable {B C M : Type*} [CommRing B] [LinearOrder C] [AddCommGroup M] [Module B M]

def finset_operator_sum (y : C → Module.End B M) (N : ℕ) (c : Finset C → M) (J : Finset C) : M :=
  ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (y j ^ N) (c (J.erase j))

def finset_endomorphism (y : C → Module.End B M) (I : Finset C) : Module.End B M :=
  ((I.sort (· ≤ ·)).map y).prod

def witt_growth_condition (y : C → Module.End B M) (ℳ : ℕ → Submodule B M) (q m : ℕ) : Prop :=
  ∀ (N : ℕ) (c : Finset C → M), (∀ I, I.card = q → c I ∈ ℳ (m + q * N)) →
    (∀ J, J.card = q + 1 → ∃ N', (finset_endomorphism y J ^ N') (finset_operator_sum y N c J) = 0) →
    ∃ (N' : ℕ) (b : Finset C → M), (∀ I, I.card + 1 = q → b I ∈ ℳ (m + I.card * (N + N'))) ∧
      ∀ I, I.card = q → (finset_endomorphism y I ^ N') (c I) = finset_operator_sum y (N + N') b I

end scaled_section_pair_decomposition

def tensor_mul_var {C B : Type*} [CommRing B] (𝔞 : Ideal (MvPolynomial C B)) (P : Type*)
    [AddCommGroup P] [Module B P] (c : C) : Module.End B ((MvPolynomial C B ⧸ 𝔞) ⊗[B] P) :=
  (LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))).rTensor P

def tensor_degree_filtration {C B : Type*} [CommRing B] (𝔞 : Ideal (MvPolynomial C B)) (P : Type*)
    [AddCommGroup P] [Module B P] (m : ℕ) : Submodule B ((MvPolynomial C B ⧸ 𝔞) ⊗[B] P) :=
  LinearMap.range (((Ideal.Quotient.mkₐ B 𝔞).toLinearMap ∘ₗ
    (homogeneousSubmodule C B m).subtype).rTensor P)

def polynomial_tensor_condition_1 : Prop :=
  ∀ (B C : Type) [CommRing B] [IsNoetherianRing B] [Fintype C] [LinearOrder C]
    (𝔞 : Ideal (MvPolynomial C B)), (∀ G ∈ 𝔞, ∀ m, homogeneousComponent m G ∈ 𝔞) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∃ n₀ : ℕ, ∀ (B' ν : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ ≤ m →
      witt_growth_condition (tensor_mul_var 𝔞 (ν →₀ B')) (tensor_degree_filtration 𝔞 (ν →₀ B')) q m

def polynomial_tensor_condition : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (𝔞 : Ideal (MvPolynomial ι B)),
    (∀ G ∈ 𝔞, ∀ m, homogeneousComponent m G ∈ 𝔞) →
    ∃ C : GradedFreeComplex ι B, C.rank 0 = 1 ∧ (∀ k, C.twist 0 k = 0) ∧
      (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) ∧
      ∀ j d₀, C.signed_degree_admissible j d₀

def polynomial_tensor_product_condition : Prop := exists_twisted_complex_extension.{u} → polynomial_tensor_condition.{u}

def polynomial_tensor_map_condition : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] (φ : B →+* B') (C : GradedFreeComplex ι B)
    (𝔞 : Ideal (MvPolynomial ι B)),
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    ∀ v : Fin (C.rank 0) → MvPolynomial ι B',
      (∃ u, ((C.stable_under_base_changed_endomorphism φ).diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞.map (MvPolynomial.map φ)

def polynomial_tensor_extension_condition : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : GradedFreeComplex ι B)
    (𝔞 : Ideal (MvPolynomial ι B)), C.rank 0 = 1 → (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    ∀ q m : ℕ, C.integer_degree_condition 0 q m →
      witt_growth_condition (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c)))
        (fun m => LinearMap.range ((Ideal.Quotient.mkₐ B 𝔞).toLinearMap ∘ₗ
          (homogeneousSubmodule ι B m).subtype)) q m

def polynomial_tensor_relation_condition : Prop :=
  ∀ (ι B B' ν : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] [CommRing B'] [Algebra B B']
    (𝔞 : Ideal (MvPolynomial ι B)) (q m : ℕ),
    witt_growth_condition (fun c => LinearMap.mulLeft B'
        (Ideal.Quotient.mk (𝔞.map (MvPolynomial.map (algebraMap B B'))) (X c)))
      (fun m => LinearMap.range
        ((Ideal.Quotient.mkₐ B' (𝔞.map (MvPolynomial.map (algebraMap B B')))).toLinearMap ∘ₗ
          (homogeneousSubmodule ι B' m).subtype)) q m →
    witt_growth_condition (tensor_mul_var 𝔞 (ν →₀ B')) (tensor_degree_filtration 𝔞 (ν →₀ B')) q m

def polynomial_tensor_criterion : Prop :=
  ∀ (ι B B' ν : Type u) [LinearOrder ι] [IsEmpty ι] [CommRing B] [CommRing B'] [Algebra B B']
    (𝔞 : Ideal (MvPolynomial ι B)) (q m : ℕ), 1 ≤ m →
    witt_growth_condition (tensor_mul_var 𝔞 (ν →₀ B')) (tensor_degree_filtration 𝔞 (ν →₀ B')) q m

end w_arith.AbelianHeights_1.curve_open_pair_data
