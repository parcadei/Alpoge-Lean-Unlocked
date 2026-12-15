module
public import P.ExistsBoundedHomogeneousReduction_M48012

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Corollaries_1.Curves_1 Finset

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]
  (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι))

def indexed_basis_term (p : 𝓑.sta_100 ⊕ ι) (f : K) (a : ℕ) : P.L := ((a.factorial : ℚ)⁻¹) • P.x p ((⇑𝓑.D)^[a] f)

def auxiliary_power_term (δ : P.L) (N b : ℕ) : P.L := (-1) ^ b * ((N + b - 1).choose b : P.L) * δ⁻¹ ^ (N + b)

def standard_monomial_value (l : ι) (n : ℕ) (j : 𝓑.sta_100) : P.L :=
  ((n.factorial : ℚ)⁻¹) • (P.pd (.inr l))^[n] (derivation_embedding_entry P l j)

def standard_monomial_value_1 (i : ι) (j : 𝓑.sta_100) : P.L :=
  (∑ l, P.x (.inl j) (𝓑.dual l) * P.x (.inr i) (𝓑.ω l)) / (P.x (.inr i) 𝓑.t - P.x (.inl j) 𝓑.t)

def coordinate_jet_entry (l : ι) (n : ℕ) (i : ι) (j : ℕ) : P.L :=
  (if l = i then
    ∑ l', ∑ r ∈ range (n + 1), indexed_basis_term P (.inr l) (𝓑.dual l') r * indexed_basis_term P (.inr i) (𝓑.ω l') (j + n + 1 - r)
  else
    ∑ l', ∑ r ∈ range (n + 1), indexed_basis_term P (.inr l) (𝓑.dual l') r * ∑ a ∈ range (j + 1),
      indexed_basis_term P (.inr i) (𝓑.ω l') a *
        auxiliary_power_term P (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) (n - r + 1) (j - a)) -
  ∑ j', standard_monomial_value P l n j' * ((j.factorial : ℚ)⁻¹) • (P.pd (.inr i))^[j] (standard_monomial_value_1 P i j')

end Defs

def kernel_coeff_formula : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : Med_100 k K)
  (ι : Type) [DecidableEq ι] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) (Y : GermEmbedding P) (𝒪 : MarkedSubalgebraFamily Y) (l : ι) (n : ℕ) (i : ι)
    (j : ℕ), 𝒪.coeff (.inr i) j (Y.indexed_field_coefficient l n i) = coordinate_jet_entry P l n i j

def iterated_partial_kernel_identity : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : Med_100 k K)
  (ι : Type) [DecidableEq ι] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) (Y : GermEmbedding P) (e : ℕ) (Φ : DifferentialMatrixModel Y e) (l : ι) (n : ℕ),
    Φ.exists_local_integral_matrix (Y.coordinate_pow_mem_of_homogeneous_system l n) = ((n.factorial : ℚ)⁻¹) • ((Φ.exists_local_integral_matrix (Y.kernel (.inr l))).map (P.pd (.inr l))^[n] -
      ∑ j, (P.pd (.inr l))^[n] (derivation_embedding_entry P l j) • Φ.exists_local_integral_matrix (Y.kernel (.inl j)))

def finite_family_condition_27 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (𝓑 : Med_100 k K) (ι M : Type)
  [DecidableEq ι] [DecidableEq M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) (p : M → ι) (Γ : Finset P.L)
  (S : MultigradedRadiusFiltration P.L M), LogDerivativeFiltration P p Γ S → ∀ (i : M) (f : P.L),
    f ∈ P.fg_adjoin_and_is_transcendence_basis (insert (.inr (p i)) (Set.range Sum.inl)) → ∀ α ρ, f ∈ S.V α ρ → ∀ r : ℕ,
      (P.pd (.inr (p i)))^[r] f ∈ S.V (α + (r : ℤ) • Pi.single i 1) ρ

def finite_family_bound_5 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : Med_100 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) (p : M ↪ ι),
    ∃ Γ : Finset P.L, ∀ S, LogDerivativeFiltration P p Γ S → ∀ (l : M) (n : ℕ) (i : M) (j : ℕ),
      coordinate_jet_entry P (p l) n (p i) j ∈ S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 3

def finite_family_uniformity : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : Med_100 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) (Y : GermEmbedding P)
  (p : M ↪ ι) (e : ℕ) (Φ : DifferentialMatrixModel Y e), ∃ Γ : Finset P.L, ∀ S, LogDerivativeFiltration P p Γ S → ∀ (l : M) (n : ℕ) a b,
    Φ.exists_local_integral_matrix (Y.coordinate_pow_mem_of_homogeneous_system (p l) n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 3

def finite_set_condition_10 : Prop := finite_family_condition_27 → finite_family_bound_5
def finite_cardinality_bound_4 : Prop := iterated_partial_kernel_identity → finite_family_condition_27 → finite_family_uniformity
def finite_family_condition_5 : Prop := kernel_coeff_formula → finite_family_bound_5 → finite_family_uniformity → intermediate_field_polynomial_condition_98

end w_arith.tower_pairing_criterion
