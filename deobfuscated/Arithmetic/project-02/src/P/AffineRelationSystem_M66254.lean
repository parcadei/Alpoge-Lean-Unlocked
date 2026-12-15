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
structure ScaleSeparationBounds_1 : Prop where
  hundred_le_u_of_scale_separation : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.ThetaAdditionLaw ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.auxiliary_matrix_minor ∧ L.S.trdeg_of_independent_coordinate_polynomials ≤ 1 ∧ 2 * L.U ^ 13 < L.S.pmin
  height_margin_inequality : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3) ≤ L.J
  prime_density_constant : (L.U : ℝ) ^ 15 * L.S.prime_density_constant ≤ L.μ₁ ∧ 40 * L.S.ThetaAdditionLaw * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  analytic_component_size : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.residue_polynomial_1 - L.x) ≤ L.π ∧ 0 ≤ L.S.residue_polynomial_1 ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.exists_uniform_approximation_exponent p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ number_field_prime_constant A.F ≤ L.H ∧ 1 ≤ L.H ∧ L.U ≤ L.x

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def Lift (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.Pol_101) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop :=
  ∀ Z, CharZeroCoordinateData Z z 0 → ∃ y, A.ProbabilityAction L.ρ (D + c * L.h) y ∧ L.S.PeriodicSubmodule Z w a y (c * L.ε) (100 * L.π) (c * L.μ₁)
structure AffineRelationSystem (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 ≤ L.N
  exi_138 : ∀ α, L.x ≤ z α
  sum : ∑ q, (a q : ℝ) ≤ L.U
  ht : 2 * D ≤ L.top
  lie_102 : c ≤ L.U
def Base (z : ℝ) : Prop := ∀ (j : Fin n) (Z : Unit → augmented_index_sum), CharZeroCoordinateData Z (fun _ => z) 0 → ∃ (y : A.M.F) (R : ℕ),
  A.ProbabilityAction R (L.h / 2) y ∧ L.S.PeriodicSubmodule Z (fun _ _ : Unit => 1) (Pi.single ((), j) 1) y (L.ε / 2) (100 * L.π) (L.μ₁ / 2)
def encard_ge_of_short_vector (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
def complex_matrix_reduction_consequences (x : ℝ) : ℕ → ℝ → Finset ℝ
  | 0, z => {z}
  | p + 1, z => open Classical in complex_matrix_reduction_consequences x p (z / 2 + 3 * x) ∪ complex_matrix_reduction_consequences x p (z - Real.log (encard_ge_of_short_vector z))
end ArithmeticScaleData

def block_sum_weights {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) : σ ⊕ σ' → 𝒜 ⊕ 𝒜' → R
  | .inl α, .inl l => w α l
  | .inr α, .inr l => w' α l
  | _, _ => 0
def sum_weights {σ σ' : Type} {n : ℕ} (a : σ × Fin n → ℝ≥0) (a' : σ' × Fin n → ℝ≥0) : (σ ⊕ σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (α, j)
  | (.inr α, j) => a' (α, j)
def subset_coordinate_weight {r n : ℕ} (T : Finset (Fin r)) (j : ℕ) (q : {I : Finset (Fin r) // I ⊆ T} × Fin n) : ℝ≥0 :=
  if q.1.1.card + (q.2 : ℕ) = j then 1 else 0
def subset_parameter {r : ℕ} (x : ℝ) (I : Finset (Fin r)) : ℝ := 2 * x * ((r : ℝ) - I.card)

def finite_set_arithmetic_condition_1 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) (P : A.IntegralFieldRealization) {𝒜 σ 𝒜' σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (Z : 𝒜 → augmented_index_sum) (Z' : 𝒜' → augmented_index_sum)
  (w : σ → 𝒜 → A.Pol_101) (w' : σ' → 𝒜' → A.Pol_101) a a' (y y' : A.M.F) (e e' p t : ℝ), P ∈ S.W → (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) →
  S.weighted_realization_estimate P Z w a y e p → S.weighted_realization_estimate P Z' w' a' y' e' p → dist (A.map_105 P (y ⊞₂ y')) (A.map_105 P y ⊞₂ A.map_105 P y') ≤ t →
  S.weighted_realization_estimate P (Sum.elim Z Z') (block_sum_weights w w') (sum_weights a a') (y ⊞₂ y') (e + e' + t) p
def prime_decomposition_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds_1 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → augmented_index_sum) (Z' : 𝒜' → augmented_index_sum) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.Pol_101) (w' : σ → 𝒜' → A.Pol_101)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : configuration_permutation_subgroup) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.type_a_weight_parity_condition y → A.D y ≤ k * D →
  L.S.PeriodicSubmodule Z w (k • a) y (k * e) (90 * L.π) m → L.S.Inv_100 Z L.π → (∀ α, Loc (Z α)) → uniform_polynomial_criterion (permute_configuration g (cont_diff_at_complex_linear_apply φ Z)) Z' L.π →
  weight_map_compatible φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U →
  ∃ y', A.ProbabilityAction L.ρ D y' ∧ L.S.PeriodicSubmodule Z' w' a y' (e + L.ε / 2) (100 * L.π) m
def prime_degree_condition_3 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds_1 → (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.Pol_101),
  ((∀ P, projective_direction_relation P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ), L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f → (∀ q, q.1 ∉ Set.range f → a q = 0) →
      L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.Pol_101), Function.Injective f →
      z' ∘ f = z → (∀ α v, gram_form_eq_quadratic_of_sum w' α v = gram_form_eq_quadratic_of_sum w α (v ∘ f)) → L.Lift z' w' a D c
def scale_lift_block_sum_laws : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds_1 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.Pol_101) (w' : σ' → 𝒜' → A.Pol_101) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' → L.AffineRelationSystem (Sum.elim z z') (sum_weights a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (block_sum_weights w w') (sum_weights a a') (D + D') (c + c' + 1)
def lift_of_rescaled_sum_lift : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds_1 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z z' : 𝒜 → ℝ) (w : σ → 𝒜 → A.Pol_101)
  (a : (σ ⊕ σ) × Fin n → ℝ≥0) (s : A.Pol_101) (D : ℝ) (c : ℕ), L.AffineRelationSystem (Sum.elim z z') a D c → (∀ α, z' α + 2 * L.x ≤ z α) →
  (∀ α, weight_vector_condition (fun j => a (.inl α, j)) fun j => a (.inr α, j)) → lie_hom_of_commutator s ≤ L.H → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) →
  L.Lift (Sum.elim z z') (block_sum_weights w w) a D c →
  L.Lift (Sum.elim z z') (weighted_incidence_operator Sum.inl Sum.inr (fun _ => s) (block_sum_weights w w)) a D (c + 1)
def dist_half_smul_le_of_dist_le : Prop := ∀ {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (y z : X) (r e : ℝ), isi_100 z = r → dist y z ≤ e →
  0 < r → 2 * e ≤ r → dist ((2 : ℝ≥0)⁻¹ • y) z ≤ r - isi_100 y / 2 + e ^ 2 / r
def local_factor_prime_norm_bound : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds_1 → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.Pol_101) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.AffineRelationSystem (Sum.elim z z') (signed_coordinate_weight_1 j) D c → (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (signed_coordinate_weight_1 j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l)) (signed_coordinate_weight_1 j)
    (D + L.κ₁ * Real.log u) (c + 1)
def prime_splitting_condition_3 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds_1 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.Pol_101) (w' : σ' → 𝒜 → A.Pol_101) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.AffineRelationSystem z a D c → Fintype.card σ' ≤ L.U → (∀ α β, gram_form_eq_quadratic_of_sum w α (k β) = 0) →
  (Matrix.of fun β β' => gram_form_eq_quadratic_of_sum w' β (k β')).det ≠ 0 → log_residue_norm (Matrix.of fun β β' => gram_form_eq_quadratic_of_sum w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c →
  L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
def lift_of_scaled_weights : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds_1 → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.Pol_101)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ), L.AffineRelationSystem (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) →
  L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)

section Generators
variable {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n) (G : SmallIntegerFamily A.F n (L.U ^ 13) L.H)
def ArithmeticScaleData.coordinate_approximation_condition (z : ℝ) (j : Fin n) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift (fun I => z + subset_parameter L.x I) (fun _ : Unit => phased_period_coordinate G.s ∅) (Pi.single ((), j) 1) D c
def ArithmeticScaleData.IntegralityAndDegreeGrowthBounds (p : ℕ) : Prop := 2 * 2 ^ G.r ≤ L.N ∧ 30 * (G.r + 1) ^ n * (p + 1) ^ n ≤ L.U
end Generators

def subset_coordinate_weight_lift : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds_1 → ∀ (G : SmallIntegerFamily A.F n (L.U ^ 13) L.H), L.IntegralityAndDegreeGrowthBounds G 0 →
  ∀ (T : Finset (Fin G.r)) (j : ℕ) (z : ℝ), j < n → L.x ≤ z → (∀ c : ℕ, c ≤ T.card → L.Base (z + 2 * L.x * c)) →
  L.Lift (fun I : {I // I ⊆ T} => z + 2 * L.x * ((T.card : ℝ) - I.1.card)) (fun I I' : {I // I ⊆ T} => phased_period_coordinate G.s I.1 I'.1)
    (subset_coordinate_weight T j) 0 (3 * (T.card + 1) ^ (j + 1) - 2)
def coordinate_approximation_of_scale_separation : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds_1 → ∀ (G : SmallIntegerFamily A.F n (L.U ^ 13) L.H), L.IntegralityAndDegreeGrowthBounds G 0 →
  ∀ (z : ℝ) (j : Fin n), L.H + 3 * L.x ≤ z → (∀ c : ℕ, c ≤ G.r → L.Base (z + 2 * L.x * c)) →
  L.coordinate_approximation_condition G z j 0 (3 * (G.r + 1) ^ n)
def arithmetic_finset_hypothesis : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds_1 → ∀ (G : SmallIntegerFamily A.F n (L.U ^ 13) L.H), L.IntegralityAndDegreeGrowthBounds G 0 →
  ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 10 * L.x ≤ z → z ≤ 2 * L.J → c + c' + 5 ≤ L.U →
  L.coordinate_approximation_condition G (z / 2 + 3 * L.x) j (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c →
  (∀ i : Fin n, (i : ℕ) + 1 = j → L.coordinate_approximation_condition G (z - Real.log (ArithmeticScaleData.encard_ge_of_short_vector z)) i
    (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (ArithmeticScaleData.encard_ge_of_short_vector z))) c') →
  L.coordinate_approximation_condition G z j (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
def number_field_finite_family_condition_2 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds_1 → ∀ (G : SmallIntegerFamily A.F n (L.U ^ 13) L.H) (p : ℕ), L.IntegralityAndDegreeGrowthBounds G p →
  ∀ (z : ℝ) (j : Fin n), 2 ^ p * (L.H + 10 * L.x) ≤ z → z ≤ 2 * L.J →
  (∀ z' ∈ ArithmeticScaleData.complex_matrix_reduction_consequences L.x p z, ∀ c : ℕ, c ≤ G.r → L.Base (z' + 2 * L.x * c)) → L.coordinate_approximation_condition G z j (((j : ℕ) + 1) * L.κ₁ * z) L.U
def dyadic_reduction_card_and_interval_bounds : Prop := ∀ (x : ℝ) (p : ℕ) (z : ℝ), 1 ≤ x → 0 ≤ z → (ArithmeticScaleData.complex_matrix_reduction_consequences x p z).card ≤ 2 ^ p ∧
  ∀ z' ∈ ArithmeticScaleData.complex_matrix_reduction_consequences x p z, z / 2 ^ p ≤ z' ∧ z' ≤ z / 2 ^ p + 6 * x

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
