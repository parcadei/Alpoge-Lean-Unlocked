import P.WeightedIrreducibilityBounds_M35656

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1
open Matrix
open Lie (exists_integral_commutator_expansion Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def derived_killing_and_compl_center : Prop := uniform_paired_coordinate_condition fun F _ 𝔤 _ _ => IsAlgClosed F → ∀ m (ρ : 𝔤 →ₗ⁅F⁆ transform_compatible m F),
  (∀ x ∈ Submodule.span F {z | ∃ a r : 𝔤, (∀ b, (ρ r * ρ b).trace = 0) ∧ z = ⁅a, r⁆}, IsNilpotent (ρ x)) ∧
  ((∀ r, (∀ b, (ρ r * ρ b).trace = 0) → r = 0) → LieAlgebra.IsKilling F (LieAlgebra.derivedSeries F 𝔤 1) ∧
    IsCompl (LieAlgebra.derivedSeries F 𝔤 1) (LieAlgebra.center F 𝔤))
structure Loc {n : ℕ} (L : IntegralLieBracket n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ) {K : Type} [Field K]
    (O : ValuationSubring K) (β : K) (U : WeightedIrreducibilityBounds n K) where
  Z : WeightedIrreducibilityBounds n K
  𝔢 : WeightedIrreducibilityBounds n K
  𝔰 : WeightedIrreducibilityBounds n K
  e : Fin n → transform_compatible n K
  ρ : complex_coordinate_condition n K →ₗ[K] Matrix ι ι K
  Γ : Subgroup (GL (Fin n) K × GL ι K)
  has_deriv_at_compressed_det : IntegralSubspaceConditions L c₀ Z 𝔢 U 𝔰
  tor : Gal_100 L O β Z 𝔰 e
  exists_universal_support_polynomial : β ∈ O ∧ EquivariantThetaMap L O β 𝔢
  rep : Set.InjOn ρ U ∧ ∀ x ∈ U, (∀ x' ∈ U, ρ (exists_integral_commutator_expansion L K x x') = ρ x * ρ x' - ρ x' * ρ x) ∧ (GeneratedFunctionAlgebra O x → complex_matrix_condition_9 O (β • ρ x)) ∧
    ((∀ a ∈ U, complex_matrix_condition_9 O (ρ a) → (ρ x * ρ a).trace ∈ O) → complex_matrix_condition_9 O (β • ρ x))
  grp : ∀ γ ∈ Γ, complex_matrix_condition_9 O γ.1.1 ∧ complex_matrix_condition_9 O γ.2.1 ∧ ∀ x ∈ U, γ.1.1 *ᵥ x ∈ U ∧ (x ∈ 𝔰 ⊔ 𝔢 → γ.1.1 *ᵥ x ∈ 𝔰 ⊔ 𝔢) ∧
    γ.2.1 * ρ x = ρ (γ.1.1 *ᵥ x) * γ.2.1
def Loc.finite_index_span_condition {n : ℕ} {L : IntegralLieBracket n} {ι : Type} [Fintype ι] [DecidableEq ι] {c₀ : ℕ} {K : Type} [Field K]
    {O : ValuationSubring K} {β : K} {U : WeightedIrreducibilityBounds n K} (d : Loc L ι c₀ O β U) : Prop :=
  ∀ Γ' ≤ d.Γ, Γ'.relIndex d.Γ ≠ 0 → Γ'.relIndex d.Γ ≤ Fintype.card ι →
    (∃ π : K, π ≠ 0 ∧ ∀ γ ∈ d.Γ, complex_matrix_condition_9 O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ') →
    ∀ x ∈ U, complex_matrix_condition_9 O (d.ρ x) → β • d.ρ x ∈ Submodule.span O ((·.2.1) '' (Γ' : Set (GL (Fin n) K × GL ι K)))
def tagged_matrix_uniform_bound : Prop := ∀ n (L : IntegralLieBracket n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ), (homogeneous_system_of_integral_extension L).Nonempty → ∃ c : ℕ,
  ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), d.finite_index_span_condition → EquivariantThetaMap L O ((c.factorial * β) ^ c) U

end finite_scale_index.BinaryPolynomial_1
