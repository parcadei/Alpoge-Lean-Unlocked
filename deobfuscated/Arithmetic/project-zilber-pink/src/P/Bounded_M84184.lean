module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M98485

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
open Polynomial NumberField IsDedekindDomain w_arith.exists_symplectic_action_with_shift.Core

structure EquivariantFiltrationFamily (L : Type) [Field L] [NumberField L] (ι : Type) where
  ρ : ι → L
  inj : Function.Injective ρ
  trace_span_of_paired_scalars : ∀ (γ : L ≃ₐ[ℚ] L) (i : ι), ∃ j, γ (ρ i) = ρ j
  i₀ : ι

section
variable {L : Type} [Field L] [NumberField L]

def domain_vector_condition (w : IntegralFieldRealization L) (q : ℕ) (N : ℤ) (y : L) : Prop := w.valuation L y ≤ w.valuation L ((q : L) ^ N)

def weighted_witt_matrix_condition (w : IntegralFieldRealization L) (γ : L ≃ₐ[ℚ] L) : Prop := ∀ y : L, w.valuation L (γ y) = w.valuation L y

def EquivariantFiltrationFamily.SquareCornerBounds {ι : Type} (Φ : EquivariantFiltrationFamily L ι) (w : IntegralFieldRealization L) (i : ι) : Prop :=
  ∃ γ : L ≃ₐ[ℚ] L, weighted_witt_matrix_condition w γ ∧ γ (Φ.ρ Φ.i₀) = Φ.ρ i

def Bounded_1 {ι : Type} (ρ : ι → L) (w : IntegralFieldRealization L) (q B : ℕ) : Prop :=
  (∀ i, domain_vector_condition w q (-B) (ρ i)) ∧ ∀ i j, i ≠ j → w.valuation L ((q : L) ^ B) ≤ w.valuation L (ρ i - ρ j)

def EquivariantFiltrationFamily.has_normalized_inverse_data {ι : Type} (Φ : EquivariantFiltrationFamily L ι) (w : IntegralFieldRealization L) (q B : ℕ) : Prop := Bounded_1 Φ.ρ w q B
end

def HeightAxioms (a : ℚ[X]) (h : ℝ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ Real.log M ≤ h ∧ ∀ k, ∃ z : ℤ, a.coeff k = z / M ∧ derivation_finset_prod z ≤ h

def domain_vector_iff_le_padic_val_rat : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : IntegralFieldRealization L) (q : ℕ) (N : ℤ) (r : ℚ), Over w q → r ≠ 0 →
    (domain_vector_condition w q N (r : L) ↔ N ≤ padicValRat q r)

def dedekind_domain_extension_condition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : EquivariantFiltrationFamily L ι) (y : ι → L),
    (∀ (γ : L ≃ₐ[ℚ] L) i j, γ (Φ.ρ i) = Φ.ρ j → γ (y i) = y j) →
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ ∀ i, aeval (Φ.ρ i) a = y i

def padic_coeff_lower_bound_of_domain_values : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : EquivariantFiltrationFamily L ι) (w : IntegralFieldRealization L) (q B : ℕ) (a : ℚ[X]),
    Over w q → Φ.has_normalized_inverse_data w q B → a.degree < Fintype.card ι → (∀ i, domain_vector_condition w q 0 (aeval (Φ.ρ i) a)) →
    ∀ k, a.coeff k ≠ 0 → -(2 * Fintype.card ι * B : ℤ) ≤ padicValRat q (a.coeff k)

def domain_values_of_padic_coeff_bounds : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : EquivariantFiltrationFamily L ι) (w : IntegralFieldRealization L) (q B : ℕ) (N : ℤ) (a : ℚ[X]),
    Over w q → Φ.has_normalized_inverse_data w q B → a.degree < Fintype.card ι →
    (∀ k, a.coeff k ≠ 0 → N + Fintype.card ι * B ≤ padicValRat q (a.coeff k)) →
    ∀ i, domain_vector_condition w q N (aeval (Φ.ρ i) a)

def root_relation_place_condition : Prop :=
  ∀ (G : Type) [AddCommGroup G] (q : ℕ) (H : Finset (AddSubgroup G)), q.Prime → H.card < q →
    (∀ h ∈ H, h ≠ ⊤ ∧ ∀ g : G, q • g ∈ h) → ∃ g : G, ∀ h ∈ H, g ∉ h

def integral_witness_of_nontrivial_galois_action : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : IntegralFieldRealization L) (q : ℕ) (γ : L ≃ₐ[ℚ] L), Over w q → γ ≠ 1 →
    ∃ y : L, IsIntegral ℤ y ∧ ¬ domain_vector_condition w q (padicValNat q (Nat.card (L ≃ₐ[ℚ] L)) + 1) (γ y - y)

def admissible_sequence_family : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (G : Type) [AddCommGroup G] (w : IntegralFieldRealization L) (q C r : ℕ) (f : Fin r → G →+ L)
    (g₀ : G) (C₀ : ℕ), Over w q → (∀ j g, domain_vector_condition w q 0 (f j g)) → (∀ j, ∃ g, ¬ domain_vector_condition w q C (f j g)) →
    ∃ g, ∀ j, ¬ domain_vector_condition w q (C₀ + r * C) (f j (g₀ + (q ^ C₀) • g))

open Classical in
def homogeneous_test_restricted_valuation_condition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : IntegralFieldRealization L) (q C : ℕ) (S H : Subgroup (L ≃ₐ[ℚ] L)) (θ : L),
    Over w q → S ≤ H → (∀ g : L ≃ₐ[ℚ] L, w.valuation L (g θ) ≤ 1) → (∀ g ∉ S, ¬ domain_vector_condition w q C (g θ - θ)) →
    ∀ γ ∉ H, ∃ k, ¬ domain_vector_condition w q (Nat.card H * C)
      (γ ((∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) -
        (∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k)

open Classical in
def exists_orbit_coeff_diff_valuation_one : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : IntegralFieldRealization L) (S H : Subgroup (L ≃ₐ[ℚ] L)) (θ : L),
    S ≤ H → (∀ g : L ≃ₐ[ℚ] L, w.valuation L (g θ) ≤ 1) → (∀ g ∉ S, w.valuation L (g θ - θ) = 1) →
    ∀ γ ∉ H, ∃ k, w.valuation L
      (γ ((∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) -
        (∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) = 1

def dedekind_norm_bound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : EquivariantFiltrationFamily L ι) (w : IntegralFieldRealization L) (q C : ℕ),
    Over w q → (C = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, preserves_valuation_subring w h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀) →
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, domain_vector_condition w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ C) ≤ w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a)

def dedekind_ideal_condition_15 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : EquivariantFiltrationFamily L ι) (w : IntegralFieldRealization L) (q N : ℕ),
    Over w q → ∃ a : ℚ[X], a.degree < Fintype.card ι ∧
      ∀ i, (Φ.SquareCornerBounds w i → domain_vector_condition w q N (aeval (Φ.ρ i) a - 1)) ∧ (¬ Φ.SquareCornerBounds w i → domain_vector_condition w q N (aeval (Φ.ρ i) a))

def dedekind_prime_condition_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : EquivariantFiltrationFamily L ι) (S : Finset ℕ) (w : ℕ → IntegralFieldRealization L)
    (B N : ℕ → ℕ) (a : ℕ → ℚ[X]),
    (∀ q ∈ S, Over (w q) q ∧ Φ.has_normalized_inverse_data (w q) q (B q) ∧ (a q).degree < Fintype.card ι ∧
      ∀ i, domain_vector_condition (w q) q 0 (aeval (Φ.ρ i) (a q))) →
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      HeightAxioms b (∑ q ∈ S, (N q + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ q ∈ S, ∀ i, domain_vector_condition (w q) q (N q) (aeval (Φ.ρ i) (b - a q))) ∧ (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧
      Function.Injective fun i => aeval (Φ.ρ i) b

def dedekind_ideal_condition_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : EquivariantFiltrationFamily L ι) (τ : L →+* ℂ) (B N : ℝ) (y : ι → ℂ),
    0 ≤ B → 0 ≤ N →
    (∀ i, ∃ j, τ (Φ.ρ j) = starRingEnd ℂ (τ (Φ.ρ i)) ∧ y j = starRingEnd ℂ (y i)) →
    (∀ i, ‖τ (Φ.ρ i)‖ ≤ Real.exp B ∧ ‖y i‖ ≤ 2 * Fintype.card ι) →
    (∀ i j, i ≠ j → Real.exp (-B) ≤ ‖τ (Φ.ρ i - Φ.ρ j)‖) →
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧ HeightAxioms b (N + 6 * Fintype.card ι * (B + 2)) ∧
      ∀ i, ‖τ (aeval (Φ.ρ i) b) - y i‖ ≤ Real.exp (-N)

end w_arith.exists_symplectic_action_with_shift.Loc
