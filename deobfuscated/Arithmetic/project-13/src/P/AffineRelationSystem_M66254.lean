import P.ResidueMetricCompatibility_M43251

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply incidence_update FilteredValuationUnit)

structure ArithmeticScaleData (A : MaskedCoefficientBounds) (n : ℕ) where
  S : SubobjectIntervalQuotient A n
  J : ℝ
  U : ℕ
  π : ℝ
  x : ℝ
  H : ℝ
  μ₁ : ℝ
  N : ℕ

namespace ArithmeticScaleData
variable {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n)
def ε : ℝ := L.S.lam / (L.U : ℝ) ^ 5
def ρ : ℕ := ⌈(L.U : ℝ) ^ 9 * L.S.lam⌉₊
def h : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / (L.U : ℝ) ^ 3
def κ₁ : ℝ := L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U
def top : ℝ := L.U * (L.S.lam : ℝ) ^ 2 * L.J

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def Lift (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.Pol_101) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop :=
  ∀ Z, CharZeroCoordinateData Z z 0 → ∃ y, A.ProbabilityAction L.ρ (D + c * L.h) y ∧
      L.S.PeriodicSubmodule Z w a y (c * L.ε) (100 * L.π) (c * L.μ₁)
structure AffineRelationSystem (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 ≤ L.N
  exi_138 : ∀ α, L.x ≤ z α
  sum : ∑ q, (a q : ℝ) ≤ L.U
  ht : 2 * D ≤ L.top
  lie_102 : c ≤ L.U
def Base (z : ℝ) : Prop := ∀ (j : Fin n) (Z : Unit → augmented_index_sum), CharZeroCoordinateData Z (fun _ => z) 0 →
    ∃ (y : A.M.F) (R : ℕ),
  A.ProbabilityAction R (L.h / 2) y ∧ L.S.PeriodicSubmodule Z (fun _ _ : Unit => 1) (Pi.single ((), j) 1) y (L.ε / 2)
      (100 * L.π) (L.μ₁ / 2)
def encard_ge_of_short_vector (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
def complex_matrix_reduction_consequences (x : ℝ) : ℕ → ℝ → Finset ℝ
  | 0, z => {z}
  | p + 1, z => open Classical in complex_matrix_reduction_consequences x p (z / 2 + 3 * x) ∪ complex_matrix_reduction_consequences x p (z - Real.log (encard_ge_of_short_vector z))
end ArithmeticScaleData

def block_sum_weights {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) : σ ⊕ σ' → 𝒜 ⊕ 𝒜' → R
  | .inl α, .inl l => w α l
  | .inr α, .inr l => w' α l
  | _, _ => 0
def sum_weights {σ σ' : Type} {n : ℕ} (a : σ × Fin n → ℝ≥0) (a' : σ' × Fin n → ℝ≥0) :
    (σ ⊕ σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (α, j)
  | (.inr α, j) => a' (α, j)
def subset_parameter {r : ℕ} (x : ℝ) (I : Finset (Fin r)) : ℝ := 2 * x * ((r : ℝ) - I.card)

def finite_set_arithmetic_condition_1 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) (P : A.IntegralFieldRealization) {𝒜 σ 𝒜' σ' : Type}
    [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ']
      (Z : 𝒜 → augmented_index_sum) (Z' : 𝒜' → augmented_index_sum)
  (w : σ → 𝒜 → A.Pol_101) (w' : σ' → 𝒜' → A.Pol_101) a a' (y y' : A.M.F) (e e' p t : ℝ), P ∈ S.W →
      (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) →
  S.weighted_realization_estimate P Z w a y e p → S.weighted_realization_estimate P Z' w' a' y' e' p →
      dist (A.map_105 P (y ⊞₂ y')) (A.map_105 P y ⊞₂ A.map_105 P y') ≤ t →
  S.weighted_realization_estimate P (Sum.elim Z Z') (block_sum_weights w w') (sum_weights a a') (y ⊞₂ y') (e + e' + t) p
def dist_half_smul_le_of_dist_le : Prop := ∀ {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (y z : X) (r e : ℝ),
    isi_100 z = r → dist y z ≤ e →
  0 < r → 2 * e ≤ r → dist ((2 : ℝ≥0)⁻¹ • y) z ≤ r - isi_100 y / 2 + e ^ 2 / r

def dyadic_reduction_card_and_interval_bounds : Prop := ∀ (x : ℝ) (p : ℕ) (z : ℝ), 1 ≤ x → 0 ≤ z →
    (ArithmeticScaleData.complex_matrix_reduction_consequences x p z).card ≤ 2 ^ p ∧
  ∀ z' ∈ ArithmeticScaleData.complex_matrix_reduction_consequences x p z, z / 2 ^ p ≤ z' ∧ z' ≤ z / 2 ^ p + 6 * x

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
