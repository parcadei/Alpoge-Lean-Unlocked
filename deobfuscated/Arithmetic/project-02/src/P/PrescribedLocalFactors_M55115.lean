import P.AffineRelationSystem_M66254
import P.MaskedPairFiniteness_M47110
import P.Value_M43222

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm Bounded_1
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

def Bounded_1.relation_of_nonmembership {σ : Type} {n : ℕ} (o : σ → ℕ) (q : σ × Fin n) : ℝ≥0 := if (q.2 : ℕ) + 1 = o q.1 then 1 else 0

namespace ArithmeticScaleData
variable {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n)
structure ScaleSeparationBounds : Prop where
  hundred_le_u_of_scale_separation : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.ThetaAdditionLaw ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.auxiliary_matrix_minor ∧ L.S.trdeg_of_independent_coordinate_polynomials ≤ 1 ∧ 2 * L.U ^ 13 < L.S.pmin
  height_margin_inequality : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3) ≤ L.J
  prime_density_constant : (L.U : ℝ) ^ 15 * L.S.prime_density_constant ≤ L.μ₁ ∧ 40 * L.S.ThetaAdditionLaw * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  analytic_component_size : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.residue_polynomial_1 - L.x) ≤ L.π ∧ 0 ≤ L.S.residue_polynomial_1 ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.exists_uniform_approximation_exponent p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ number_field_prime_constant A.F ≤ L.J ∧ 1 ≤ L.H ∧ L.U ≤ L.x
  height_bound_of_log_estimate : MaskedPairFiniteness A L.S.c₀ ∧ prime_field_constant A.F ≤ L.H ∧ (L.U : ℝ) ^ 50 * L.top ≤ L.S.auxiliary_matrix_minor ∧ L.S.η ≤ 1
  aux : ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x) ∧ A.dim * L.μ₁ < 𝒬.card
def local_log_height : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / L.U
variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
def weighted_order_bound (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.Pol_101) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift z w (relation_of_nonmembership o) (L.S.κ * D + c * L.local_log_height) c
structure FiniteMeasureScaleBounds (z : 𝒜 → ℝ) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 + 1 ≤ L.N
  exi_138 : ∀ α, L.x ≤ z α
  order : ∀ α, o α ≤ n
  sum : ∑ α, o α + n ≤ L.U
  ht : 4 * |D| ≤ L.U * L.J
  lie_102 : c + 10 ≤ L.U
def PrescribedLocalFactors {B : Type} [Fintype B] (Z : 𝒜 → augmented_index_sum) (w : σ → 𝒜 → A.Pol_101) (top bot : B → σ) (Y : ℝ) (g : ℤ → configuration_permutation_subgroup) : Prop :=
  ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, uniform_polynomial_criterion (permute_configuration (g N) Z) (cont_diff_at_complex_linear_apply φ Z) L.π ∧ weight_map_compatible φ w (weighted_incidence_operator top bot (fun _ => N) w)
def TranslatedFrame {B : Type} [Fintype B] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.Pol_101) (top bot : B → σ) (Y : ℝ) : Prop :=
  ∀ Z, CharZeroCoordinateData Z z 0 → ∃ g, L.PrescribedLocalFactors Z w top bot Y g
def prime_parameter_condition_2 (z : ℝ) (c : ℕ) : Prop := ∀ j ≤ n, L.weighted_order_bound (fun _ : Unit => z) (fun _ _ : Unit => 1) (fun _ => j) (j * z) c
end ArithmeticScaleData

namespace Bounded_1
def endpoint_order_condition {σ B : Type} (top bot : B → σ) (o : σ → ℕ) : Prop :=
  Function.Injective (Sum.elim top bot) ∧ ∀ β, o (bot β) = o (top β) - 1
def total_order {σ B : Type} [Fintype B] (top : B → σ) (o : σ → ℕ) : ℕ := (Finset.univ.filter fun β => o (top β) ≠ 0).card
def scale_family {R 𝒜 σ : Type} [Mul R] (u : σ → R) (w : σ → 𝒜 → R) : σ → 𝒜 → R := fun α l => u α * w α l
def eventually_filtration_succ_eq {r : ℕ} (z ℓ : ℝ) (I : Finset (Fin r)) : ℝ := z - ℓ * I.card
structure IntegralSubsetMonomials (F : Type) [Field F] [NumberField F] (n : ℕ) where
  r : ℕ
  card : 2 ^ r ≤ 8 * Module.finrank ℚ F
  mon : Finset (Fin r) → 𝓞 F
  x : ℝ
  one : mon ∅ = 1
  flat : ∀ I, ring_element_condition_1 n (mon I)
  le : (∀ I, lie_hom_of_commutator (mon I) ≤ x) ∧ 3 * x ≤ number_field_bound_1 n F
  finite_exponent_condition_1 : ∀ (y : 𝓞 F) (z : ℝ), ring_element_condition_1 n y → lie_hom_of_commutator y ≤ z → 2 * x ≤ z → ∃ c : Finset (Fin r) → ℤ,
    y = ∑ I, (c I : 𝓞 F) * mon I ∧ (y = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ Real.exp (z + prime_field_constant F - x)
def local_factor_prime_data_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → Nonempty (IntegralSubsetMonomials F n)

def prime_decomposition_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → augmented_index_sum) (Z' : 𝒜' → augmented_index_sum) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.Pol_101) (w' : σ → 𝒜' → A.Pol_101)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : configuration_permutation_subgroup) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.type_a_weight_parity_condition y → A.D y ≤ k * D →
  L.S.PeriodicSubmodule Z w (k • a) y (k * e) (90 * L.π) m → L.S.Inv_100 Z L.π → (∀ α, Loc (Z α)) → uniform_polynomial_criterion (permute_configuration g (cont_diff_at_complex_linear_apply φ Z)) Z' L.π →
  weight_map_compatible φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U →
  ∃ y', A.ProbabilityAction L.ρ D y' ∧ L.S.PeriodicSubmodule Z' w' a y' (e + L.ε / 2) (100 * L.π) m
def prime_degree_condition_3 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.Pol_101),
  ((∀ P, projective_direction_relation P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ), L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f → (∀ q, q.1 ∉ Set.range f → a q = 0) →
      L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.Pol_101), Function.Injective f →
      z' ∘ f = z → (∀ α v, gram_form_eq_quadratic_of_sum w' α v = gram_form_eq_quadratic_of_sum w α (v ∘ f)) → L.Lift z' w' a D c
def scale_lift_block_sum_laws : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.Pol_101) (w' : σ' → 𝒜' → A.Pol_101) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' → L.AffineRelationSystem (Sum.elim z z') (sum_weights a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (block_sum_weights w w') (sum_weights a a') (D + D') (c + c' + 1)
def local_factor_prime_norm_bound : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.Pol_101) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.AffineRelationSystem (Sum.elim z z') (signed_coordinate_weight_1 j) D c → (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (signed_coordinate_weight_1 j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l)) (signed_coordinate_weight_1 j)
    (D + L.κ₁ * Real.log u) (c + 1)
def prime_splitting_condition_3 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.Pol_101) (w' : σ' → 𝒜 → A.Pol_101) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.AffineRelationSystem z a D c → Fintype.card σ' ≤ L.U → (∀ α β, gram_form_eq_quadratic_of_sum w α (k β) = 0) →
  (Matrix.of fun β β' => gram_form_eq_quadratic_of_sum w' β (k β')).det ≠ 0 → log_residue_norm (Matrix.of fun β β' => gram_form_eq_quadratic_of_sum w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c →
  L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
def lift_of_scaled_weights : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.Pol_101)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ), L.AffineRelationSystem (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) →
  L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)

structure IndexedResidueComparison {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) (P : A.IntegralFieldRealization) {𝒜 σ B : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.Pol_101) (E : prime_power_residue_family_condition A n P 𝒜) (top bot : B → σ) (o : σ → ℕ)
    (z : A.Pol_101 → (A.exists_residue_specialization P).M.F) : Prop where
  gram : ∀ s, IsUnit (P.2 s) → matrix_family_bilinear_form (z s) (z 0) = g_of_lefschetz_and_symmetric_operators S (relation_of_nonmembership o) 0 ^ 2 - total_order top o * S.κ
  has_100 : ∀ (k Q : ℕ) (N : Fin k → ℤ) (u : Fin k → (A.exists_residue_specialization P).M.F) (s : A.Pol_101) (t : witt_vector_ring P.1), IsUnit (Q : witt_vector_ring P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) → (∀ v, IsUnit (t - (N v : witt_vector_ring P.1))) →
    ∑ v, g_of_lefschetz_and_symmetric_operators S (relation_of_nonmembership o) 0 * (g_of_lefschetz_and_symmetric_operators S (relation_of_nonmembership o) 0 - dist (u v) (z (N v * Q))) - total_order top o * S.κ ≤
      matrix_family_bilinear_form (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) u (witt_to_projective_point t)) (z s)
  fibre : ∀ (k Q : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : A.Pol_101) (t : witt_vector_ring P.1), IsUnit (Q : witt_vector_ring P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) → (∀ v, IsUnit (t - (N v : witt_vector_ring P.1))) → c 0 = 1 →
    c 1 = 1 → (∀ v, c v ≤ 1) → dist (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) (fun v => c v • z (N v * Q)) (witt_to_projective_point t))
      ((∑ v, c v) • z s) ≤ √(2 * (total_order top o * S.κ))
def local_factor_prime_place_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) (P : A.IntegralFieldRealization) {𝒜 σ B : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.Pol_101) (E : prime_power_residue_family_condition A n P 𝒜) (top bot : B → σ) (o : σ → ℕ), P ∈ S.W →
  projective_direction_relation P w → siegel_uniformization_1 (fun ω α => E α ω) → endpoint_order_condition top bot o → (∀ α, o α ≤ n) →
  IndexedResidueComparison S P w E top bot o fun t => S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => t) w) (relation_of_nonmembership o) P E
def arithmetic_mv_polynomial_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) {σ : Type} [Fintype σ] [DecidableEq σ] (o : σ → ℕ),
  (∀ α, o α ≤ n) → g_of_lefschetz_and_symmetric_operators S (relation_of_nonmembership o) 0 ^ 2 = (∑ α, o α : ℕ) * S.κ ∧ ∑ q, (relation_of_nonmembership (n := n) o q : ℝ) ≤ (∑ α, o α : ℕ) ∧
  (∀ α l, norm_kronecker_eq_mul (fun j : Fin n => relation_of_nonmembership o (α, j)) l = if l < o α then 1 else 0) ∧
  (∀ o' : σ → ℕ, (∀ α, o' α ≤ n) → map_111 S (fun q => relation_of_nonmembership o q) (fun q => relation_of_nonmembership o' q) = (∑ α, min (o α) (o' α) : ℕ) * S.κ) ∧
  ∀ {B : Type} [Fintype B] (top bot : B → σ), endpoint_order_condition top bot o →
    (∀ β, weight_vector_condition (fun j : Fin n => relation_of_nonmembership o (top β, j)) fun j => relation_of_nonmembership o (bot β, j)) ∧
    ∑ β, (paired_integrals_eq_diagonal n S.κ (fun j => relation_of_nonmembership o (top β, j)) - paired_integrals_eq_diagonal n S.κ fun j => relation_of_nonmembership o (bot β, j)) = total_order top o * S.κ
def local_factor_prime_field_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) (P : A.IntegralFieldRealization) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (w : σ → 𝒜 → A.Pol_101) (E : prime_power_residue_family_condition A n P 𝒜) (o : σ → ℕ) (g : Matrix σ σ A.Pol_101), P ∈ S.W → projective_direction_relation P w →
  siegel_uniformization_1 (fun ω α => E α ω) → (∀ α, o α ≤ n) → IsUnit (P.2 g.det) → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
  projective_direction_relation P (g * Matrix.of w) ∧ S.field_range_le_of_ratios_generate (g * Matrix.of w) (relation_of_nonmembership o) P E = S.field_range_le_of_ratios_generate w (relation_of_nonmembership o) P E
def prime_support_bound_2 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) (P : A.IntegralFieldRealization) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (Z : 𝒜 → augmented_index_sum) (w : σ → 𝒜 → A.Pol_101) (o : σ → ℕ) (y : A.M.F) (e p : ℝ), P ∈ S.W → (∀ α, o α ≤ n) →
  (∀ u : σ → A.Pol_101, (∀ α, IsUnit (P.2 (u α))) →
    (S.weighted_realization_estimate P Z (scale_family u w) (relation_of_nonmembership o) y e p ↔ S.weighted_realization_estimate P Z w (relation_of_nonmembership o) y e p)) ∧
  ∀ (α γ : σ) (N v M : ℤ), α ≠ γ → o γ ≤ o α → N * v = M → IsUnit (M : witt_vector_ring P.1) →
    S.weighted_realization_estimate P Z (weighted_incidence_operator (fun _ : Unit => α) (fun _ => γ) (fun _ => N) w) (relation_of_nonmembership o) y e p →
    S.weighted_realization_estimate P Z (weighted_incidence_operator (fun _ : Unit => γ) (fun _ => α) (fun _ => v) (scale_family (Function.update 1 γ M) w))
      (relation_of_nonmembership (o ∘ Equiv.swap α γ)) y e p

def prime_decomposition_condition_1 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' B : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] [Fintype B] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.Pol_101) (w' : σ' → 𝒜' → A.Pol_101)
  (top : B → σ) (bot : B → σ') (Y : ℝ), Fintype.card 𝒜 + Fintype.card 𝒜' ≤ L.N →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∀ b, ∃ F : 𝒜 → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (z' b + 2 * L.x) ≤ Real.exp (z l)) ∧
    ∀ α, gram_form_eq_quadratic_of_sum w α F = ∑ β, if top β = α then N * w' (bot β) b else 0) →
  L.TranslatedFrame (Sum.elim z z') (block_sum_weights w w') (Sum.inl ∘ top) (Sum.inr ∘ bot) Y
def probability_action_and_periodic_submodule : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → augmented_index_sum) (w : σ → 𝒜 → A.Pol_101) (o : σ → ℕ) (top bot : B → σ) (y : A.M.F) (g : Fin (L.U ^ 13) → configuration_permutation_subgroup) (c : ℕ)
  (m : ℝ), (∀ α, o α ≤ n) → ∑ α, o α ≤ L.U → endpoint_order_condition top bot o → A.ProbabilityAction L.ρ L.top y → L.S.hol_101 m (fun P => projective_direction_relation P w ∧
    ∀ v : Fin (L.U ^ 13), L.S.weighted_realization_estimate P Z (weighted_incidence_operator top bot (fun _ => (-((v : ℕ) + 1) : ℤ)) w) (relation_of_nonmembership o) (g v • y) (c * L.ε)
      (95 * L.π)) →
  ∃ C : A.FixedPairDecomposition (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g v • y, ∀ s : A.Pol_101, lie_hom_of_commutator s ≤ 2 * L.J →
    (∀ v : ℕ, v < L.U ^ 13 → s ≠ (-(v + 1) : ℤ)) → A.ProbabilityAction (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.exi_113 s) ∧
      L.S.PeriodicSubmodule Z (weighted_incidence_operator top bot (fun _ => s) w) (((L.U ^ 13 : ℕ) : ℝ≥0) • relation_of_nonmembership o) (C.exi_113 s)
        ((L.U : ℝ) ^ 13 * (c * L.ε + L.ε / 2)) (95 * L.π) (m + L.μ₁ / 2)
def weighted_order_swap : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B ι : Type} [Fintype B]
  [Fintype ι] (Z : 𝒜 → augmented_index_sum) (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.Pol_101) (o : σ → ℕ) (top bot : B → σ) (y y' : A.M.F) (g : ℤ → configuration_permutation_subgroup)
  (t : ι → ℤ) (s : A.Pol_101) (Y : ℝ) (c : ℕ), CharZeroCoordinateData Z z 0 → L.FiniteMeasureScaleBounds z o 0 0 → c ≤ L.U → endpoint_order_condition top bot o →
  A.ProbabilityAction L.ρ L.top y →
  L.S.PeriodicSubmodule Z w (relation_of_nonmembership o) y (c * L.ε) (100 * L.π) (c * L.μ₁) → L.PrescribedLocalFactors Z w top bot Y g → Y ≤ 2 * L.J →
  Fintype.card ι ≤ L.U ^ 13 → (∀ i, t i ∣ ((L.U ^ 13).factorial : ℤ) ∧ |(t i : ℝ)| * (L.U : ℝ) ^ 13 ≤ Real.exp Y) →
  A.ProbabilityAction L.ρ ((L.U : ℝ) ^ 32 * L.top) y' → isi_100 y'.exists_maximal_ideal_of_valuation ≤ L.U * L.S.lam → s ≠ 0 → lie_hom_of_commutator s ≤ 2 * L.J →
  ∃ q : Nat.Primes, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x ∧ IsCoprime s ((q : ℕ) : A.Pol_101) ∧ ∀ m : ℕ, 0 < m →
    (A.exi_101 q).b y' ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ≤ m * (matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3) ∧
    ∀ i, |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y →
      dist ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤ m * (5 * (L.U * L.ε))
def prime_local_condition : Prop := ∀ {A : MaskedCoefficientBounds} (q : Nat.Primes) {ι : Type} [Fintype ι] (y y' h : A.M.F) (u : ι → A.M.F) (g : ι → configuration_permutation_subgroup)
  (c : ι → ℝ≥0) (m : ℕ) (G r δ a b : ℝ), A.prime_local_weight_1 q ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) h ≤
    ∑ i, A.prime_local_weight_1 q ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) (u i) + G → isi_100 y.exists_maximal_ideal_of_valuation = r → (∀ i, dist (u i) (c i • g i • y) ≤ a) →
  (∀ i, dist ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • g i • y)) ≤ m * δ) →
  dist h ((∑ i, c i) • y') ≤ (∑ i, c i : ℝ≥0) * δ → (A.exi_101 q).b y' ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ≤ m * b →
  A.D h ≤ ∑ i, A.D (u i) + G + m * Real.log (q : ℕ) * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r)
def local_factor_prime_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.Pol_101) (o : σ → ℕ) (top bot : B → σ) (s : A.Pol_101) (Y D : ℝ) (c : ℕ), L.FiniteMeasureScaleBounds z o D c → endpoint_order_condition top bot o →
  L.TranslatedFrame z w top bot Y → lie_hom_of_commutator s + 2 * L.x ≤ Y → Y ≤ 2 * L.J → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) → L.weighted_order_bound z w o D c →
  L.weighted_order_bound z (weighted_incidence_operator top bot (fun _ => s) w) o D (c + 1)
def prime_distribution_condition_7 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.Pol_101) (o : σ → ℕ) (α γ : σ) (Y D : ℝ) (c : ℕ), L.FiniteMeasureScaleBounds z o D (c - 5) → o γ + 1 = o α →
  L.TranslatedFrame z w (fun _ : Unit => α) (fun _ => γ) Y → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J → L.weighted_order_bound z w o D c →
  L.weighted_order_bound z w (o ∘ Equiv.swap α γ) (D - Y) (c + 1)

def prime_number_field_hypothesis : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.Pol_101) (o : σ → ℕ) (D : ℝ) (c : ℕ), ((∀ P, projective_direction_relation P w) → L.weighted_order_bound z w 0 0 0) ∧ (L.weighted_order_bound z w o D c →
    (∀ D' c', D ≤ D' → c ≤ c' → L.weighted_order_bound z w o D' c') ∧ L.weighted_order_bound z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) ∧
    (∀ g : Matrix σ σ A.Pol_101, (∀ α, o α ≤ n) → g.det ≠ 0 → log_residue_norm g.det ≤ L.J → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
      (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → L.weighted_order_bound z (g * Matrix.of w) o D (c + 1)) ∧
    (∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ), Function.Injective f → (∀ α, α ∉ Set.range f → o α = 0) →
      L.weighted_order_bound z (w ∘ f) (o ∘ f) D c) ∧
    (∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜) (w' : σ → 𝒜' → A.Pol_101), Function.Injective f →
      (∀ α v, gram_form_eq_quadratic_of_sum w α v = gram_form_eq_quadratic_of_sum w' α (v ∘ f)) → (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → (∀ α, o α ≤ n) →
      ∑ α, o α ≤ L.U → L.weighted_order_bound (z ∘ f) w' o D (c + 1)) ∧
    ∀ {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z' : 𝒜' → ℝ) (w' : σ' → 𝒜' → A.Pol_101) o' D' c',
      L.AffineRelationSystem (Sum.elim z z') (relation_of_nonmembership (Sum.elim o o')) (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.local_log_height) (c + c') →
      L.weighted_order_bound z' w' o' D' c' → L.weighted_order_bound (Sum.elim z z') (block_sum_weights w w') (Sum.elim o o') (D + D') (c + c' + 2))
def prime_place_comparison : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → L.Base (3 * L.x) → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.Pol_101) (o : σ → ℕ) (α : σ) (δ : A.Pol_101) (Y D : ℝ) (c : ℕ), L.FiniteMeasureScaleBounds z o D c → Fintype.card 𝒜 + 2 ≤ L.N →
  ∑ β, o β + 2 * n ≤ L.U → o α ≠ 0 → δ ≠ 0 → lie_hom_of_commutator δ ≤ L.J → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ F : 𝒜 → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (z l)) ∧
    ∀ β, gram_form_eq_quadratic_of_sum w β F = if α = β then N * δ else 0) →
  L.weighted_order_bound z w o D c → L.weighted_order_bound z w (Function.update o α (o α - 1)) (D - Y) (c + 7)
def prime_arithmetic_hypothesis : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 2 ≤ L.N → 10 * L.x ≤ z → z ≤ 2 * L.J →
  c + c' + 5 ≤ L.U → L.Lift (fun _ : Unit => z / 2 + 3 * L.x) (fun _ _ : Unit => 1) (Pi.single ((), j) 1)
    (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c →
  (∀ i : Fin n, (i : ℕ) + 1 = j → L.Lift (fun _ : Unit => z - Real.log (ArithmeticScaleData.encard_ge_of_short_vector z)) (fun _ _ : Unit => 1)
    (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (ArithmeticScaleData.encard_ge_of_short_vector z))) c') →
  L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
def local_factor_prime_norm_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → ∀ (p : ℕ) (z : ℝ), 2 ≤ L.N → 6 * n * (p + 1) ^ n ≤ L.U → 2 ^ p * (10 * L.x) ≤ z →
  z ≤ 2 * L.J → (∀ z' ∈ ArithmeticScaleData.complex_matrix_reduction_consequences L.x p z, L.Base z') → L.prime_parameter_condition_2 z (6 * n * (p + 1) ^ n)

structure AuxiliarySizeBounds {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n) {H T : ℝ} (G : BoundedIntegerFamily A.F n (L.U ^ 13) H T) (c₀ : ℕ) : Prop where
  size : 4 * H ≤ L.J ∧ 0 ≤ T ∧ 8 * T ≤ L.J
  count : 2 * 2 ^ G.r + 2 ≤ L.N ∧ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U
  base : L.Base (3 * L.x) ∧ ∀ i ≤ G.r, L.prime_parameter_condition_2 (L.J - (G.ℓ + 4 * L.x) * i) c₀
def prime_degree_condition_2 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → ∀ {H T : ℝ} (G : BoundedIntegerFamily A.F n (L.U ^ 13) H T) (c₀ : ℕ), AuxiliarySizeBounds L G c₀ →
  ∀ (S : Finset (Fin G.r)) (i j : ℕ), i + S.card ≤ G.r → j ≤ n →
  L.weighted_order_bound (fun I : {I // I ⊆ S} => eventually_filtration_succ_eq (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    (fun I I' : {I // I ⊆ S} => phased_period_coordinate G.s I.1 I'.1) (fun I => j - I.1.card)
    (∑ I : {I // I ⊆ S}, (j - I.1.card : ℕ) * eventually_filtration_succ_eq (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    ((c₀ + 3) * (S.card + 1) ^ j - 3)
section Flag
variable {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H T : ℝ} (Φ : AdaptedUnimodularMatrix s m ℓ H T)
abbrev arithmetic_growth_condition : Type := {I : linear_independence_data m r // Φ.cut ≤ Φ.rank I}
def square_matrix_of_coefficients (I : arithmetic_growth_condition Φ) (J : Finset (Fin r)) : 𝓞 F := ∑ I', Φ.g I.1 I' * phased_period_coordinate s I'.1 J
def prime_index_1 (I : arithmetic_growth_condition Φ) : ℕ := m - I.1.1.card
def subset_weight (z : Finset (Fin r) → ℝ) : ℝ := ∑ I : arithmetic_growth_condition Φ, (prime_index_1 Φ I : ℝ) * z I.1.1
end Flag
def local_factor_prime_extension_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → ∀ {H T : ℝ} (G : BoundedIntegerFamily A.F n (L.U ^ 13) H T) (c₀ : ℕ), AuxiliarySizeBounds L G c₀ →
  ∀ (j : ℕ) (hj : j < n), L.weighted_order_bound (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x))
    (Sum.elim (fun _ : Unit => phased_period_coordinate G.s ∅) (square_matrix_of_coefficients (G.flag j hj))) (Sum.elim (fun _ => j + 1) (prime_index_1 (G.flag j hj)))
    ((j + 1) * L.J + subset_weight (G.flag j hj) (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x))) (12 * n * (c₀ + 1) * (G.r + 1) ^ n)
def prime_place_condition_6 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → ∀ {H T : ℝ} (G : BoundedIntegerFamily A.F n (L.U ^ 13) H T) (c₀ : ℕ), AuxiliarySizeBounds L G c₀ →
  ∀ (j : ℕ) (hj : j < n) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.Pol_101) (z : C → ℝ) (o c : ℕ) (D : ℝ),
  2 ^ G.r + Fintype.card C + 2 ≤ L.N → (∀ b, L.x ≤ z b) → o ≤ n → |D| ≤ n * L.J → c ≤ 40 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n →
  L.weighted_order_bound (Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) z) (block_sum_weights (square_matrix_of_coefficients (G.flag j hj)) fun _ : Unit => ω)
    (Sum.elim (prime_index_1 (G.flag j hj)) fun _ => o) (D + subset_weight (G.flag j hj) (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x))) c →
  L.weighted_order_bound z (fun _ : Unit => ω) (fun _ => o) D (c + 10 * n * (G.r + 1) ^ n)
def local_factor_prime_distribution_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n), L.ScaleSeparationBounds → ∀ {H T : ℝ} (G : BoundedIntegerFamily A.F n (L.U ^ 13) H T) (c₀ : ℕ), AuxiliarySizeBounds L G c₀ →
  ∀ {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.Pol_101) (z : C → ℝ) (z₀ : ℝ), (∃ b, ω b = 1) → (∀ b, ring_element_condition_1 n (ω b)) →
  (∀ b, L.x ≤ z b ∧ z b + lie_hom_of_commutator (ω b) ≤ z₀) → 2 ^ G.r + Fintype.card C + 2 ≤ L.N → 4 * z₀ ≤ L.J → ∀ j ≤ n,
  L.weighted_order_bound z (fun _ : Unit => ω) (fun _ => j) (j * (z₀ + T)) (j * (35 * n * (c₀ + 1) * (G.r + 1) ^ n))

end Bounded_1
end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
