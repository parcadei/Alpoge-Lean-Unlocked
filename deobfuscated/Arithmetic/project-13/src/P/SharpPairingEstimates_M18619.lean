import P.ValuationPatchCover_M24180
import P.MaskedPairFiniteness_M47110

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm

def SharpPairingEstimates (A : MaskedCoefficientBounds) : Prop := LocalMatrixContraction A.B ∧ local_model_degree_condition A.dg

def masked_submodule_weight (A : MaskedCoefficientBounds) (q : Nat.Primes) (n : A.X q) {ι : Type} [Fintype ι]
    (S : A.M.Sub ι) : ℝ :=
  A.dg.deg S + Real.log q * A.B.local_subspace_mass q S n

def indexed_number_field_real_constant (F : Type) [Field F] [NumberField F] (m r : ℕ) : ℝ :=
  r * number_field_height_constant F + 2 * (scaled_observable_preserves_invariant_tensors m + m * (1 + Real.log (Module.finrank ℚ F)))

def congruent_mod_nat {R : Type} [CommRing R] (ℓ : ℕ) (a b : R) : Prop :=
  ∃ (x y : R) (m : ℕ), ¬ ℓ ∣ m ∧ x * a + y * b = m

def power_congruence {R : Type} [CommRing R] (ℓ : ℕ) (a u : R) : Prop := ∃ m : ℕ, ¬ ℓ ∣ m ∧ a ∣ m * u

def coprime_linear_form_matrix_transform : Prop := ∀ (R : Type) [CommRing R] (s Q : R), IsCoprime s Q →
  ∃ t t' : ∀ e : ℕ, Matrix (Fin e) (Fin e) R, ∀ e, t' e * t e = 1 ∧ weighted_atlas_transform.binary_monomial_row (s, Q) e =
      weighted_atlas_transform.binary_monomial_row ((0 : R), (1 : R)) e * t e ∧
    t (e + 1) * weighted_atlas_transform.linear_form_mul_matrix Q (-s) e = weighted_atlas_transform.linear_form_mul_matrix (1 : R) 0 e * t e

def exists_scaled_matrix_inverse : Prop := ∀ (R : Type) [CommRing R] (s Q : R) (e : ℕ), ∃ r :
    Matrix (Fin e) (Fin (e + 1)) R,
  r * weighted_atlas_transform.linear_form_mul_matrix Q (-s) e = Q ^ e • (1 : Matrix (Fin e) (Fin e) R) ∧ ∀ i j, r i j = 0 ∨ ∃ a < e,
      r i j = s ^ a * Q ^ (e - 1 - a)

def sharp_pairing_number_field_ideal_condition : Prop := ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R : ℕ),
    (A.exi_101 q).compact_chart_density_gluing n = 0 → A.type_a_weight_parity_condition y →
  weighted_atlas_transform.is_bounded_integral_filtration y R → A.prime_local_weight_1 q n y = -∑ j ∈ Finset.range (2 * R),
      masked_submodule_weight A q n (y.step ((R : ℝ) - j))

def sharp_pairing_ideal_divisibility_condition : Prop := ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (q : Nat.Primes) (n : A.X q),
    (A.exi_101 q).compact_chart_density_gluing n = 0 →
  ∑ v, -A.prime_local_weight_1 q n (E.z v) - 720 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤
      masked_submodule_weight A q n (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons))

def ideal_norm_condition_29 : Prop := ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (n : A.X q) (s : A.Pol_101) (Q e : ℕ)
    (S : A.M.Sub (Fin e)), SharpPairingEstimates A →
  A.B.ValuationPatchCover q n → 0 < Q → IsCoprime s Q → house (s : A.F) ≤ Q → A.B.toNormalizedMeasureAction.GeneratedSublattice S →
  masked_submodule_weight A q n (S.map (integer_matrix_to_field (weighted_atlas_transform.linear_form_mul_matrix (Q : A.Pol_101) (-s) e)) : A.M.Sub (Fin (e + 1))) ≤
    masked_submodule_weight A q n S - Fin_101.eta_100 S * Real.log Q + indexed_number_field_real_constant A.F (2 * e + 1) e

def ideal_factor_condition : Prop := ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (n : A.X q) (s : A.Pol_101) (Q j : ℕ)
    (S : A.M.Sub (Fin (j + 1)))
  (𝔓 : Finset Nat.Primes), SharpPairingEstimates A → A.B.ValuationPatchCover q n → 0 < Q → IsCoprime s Q →
      house (s : A.F) ≤ Q →
  A.B.toNormalizedMeasureAction.GeneratedSublattice S → q ∉ 𝔓 → let t := weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1)
  masked_submodule_weight A q n S - masked_submodule_weight A q n (S ⊓ int_102.Sub.exi_108 (integer_matrix_to_field t) (⊥ : A.M.Sub Unit)) -
      masked_submodule_weight A q n (S.map (integer_matrix_to_field t) : A.M.Sub Unit) + ∑ ℓ ∈ 𝔓,
          Real.log ℓ * (A.B.local_matrix_mass ℓ t S).toReal ≤
    j * Real.log Q * Fin_101.eta_100 (S.map (integer_matrix_to_field t) : A.M.Sub Unit) + indexed_number_field_real_constant A.F (j + 2) 1

def masked_prime_submodule (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (a : A.Pol_101) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    (A.exi_101 ℓ).T.toint_102.Sub Unit :=
  ((Finset.range r).sup fun i => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.B.disjoint_average_norm_dist_bounds ℓ (Z i))) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.exi_101 ℓ).T.o

def masked_prime_rel_lower_bound : Prop := ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (a : A.Pol_101) (Z : ℕ → A.M.Sub Unit) (r : ℕ)
    (U : A.M.Sub Unit), a ≠ 0 →
  Monotone Z → ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim *
    ∑ i ∈ Finset.range r, max (Fin_101.eta_100 U - Fin_101.eta_100 (Z i)) 0) ≤
        (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) (masked_prime_submodule A ℓ a Z r)

def sum_rel_le_rel_of_pairwise_congruent : Prop := ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (k : ℕ) (a : Fin k → A.Pol_101)
    (Y : Fin k → (A.exi_101 ℓ).T.toint_102.Sub Unit)
  (X : (A.exi_101 ℓ).T.toint_102.Sub Unit) (U : A.M.Sub Unit), (Pairwise fun v w => congruent_mod_nat ℓ (a v) (a w)) →
  (∀ v, A.B.op ℓ (Matrix.of fun _ _ : Unit => a v) (A.exi_101 ℓ).T.o ≤ Y v ∧ X ≤ Y v) →
  ∑ v, (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) (Y v) ≤ (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) X

def ideal_residue_condition : Prop := ∀ (A : MaskedCoefficientBounds) {k R H N z} (C : A.FixedPairDecomposition k R H N z) (ℓ : Nat.Primes)
    (s a : A.Pol_101) (Q e : ℕ) (v : Fin k),
  power_congruence ℓ a (s - N v * Q) → A.B.op ℓ (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) e) (A.B.disjoint_average_norm_dist_bounds ℓ (C.E.map_111 e)) ≤
    masked_prime_submodule A ℓ a (fun i => (z v).step ((R : ℝ) - i)) (2 * R)

def ideal_class_condition_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (u : Fin k → 𝓞 F) (X : ℝ),
    (∀ v, u v ≠ 0) → 0 ≤ X →
  (Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ X ∧
      (D : 𝓞 F) ∈ Ideal.span {u v, u w}) →
  ∃ (𝔓 : Finset Nat.Primes) (a : Nat.Primes → Fin k → 𝓞 F),
      (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (u v)) ∧
    (∀ ℓ v, a ℓ v ≠ 0 ∧ power_congruence ℓ (a ℓ v) (u v)) ∧
        (∀ ℓ : Nat.Primes, Pairwise fun v w => congruent_mod_nat ℓ (a ℓ v) (a ℓ w)) ∧
    ∀ v, let x := ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ
               (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ F)
      log_residue_norm (u v) - k * X ≤ x ∧ x ≤ log_residue_norm (u v)

def positive_step_sum_bound : Prop := ∀ (A : MaskedCoefficientBounds) (y z : A.M.F) (R' R : ℕ), weighted_atlas_transform.is_bounded_integral_filtration y R' →
    weighted_atlas_transform.is_bounded_integral_filtration z R →
  (R' + y.mul_volume_ball_le_lintegral_of_circle_average) * (R - z.mul_volume_ball_le_lintegral_of_circle_average) - isi_100 y.exists_maximal_ideal_of_valuation * isi_100 z.exists_maximal_ideal_of_valuation ≤ ∑ j ∈ Finset.range (2 * R'),
      ∑ i ∈ Finset.range (2 * R),
    max (Fin_101.eta_100 (y.step ((R' : ℝ) - j)) - Fin_101.eta_100 (z.step ((R : ℝ) - i))) 0

def pairing_ideal_condition : Prop := ∀ (A : MaskedCoefficientBounds) {k R H N z} (C : A.FixedPairDecomposition k R H N z) (s : A.Pol_101) (Q : ℕ),
    (∀ v, s ≠ N v * Q) → 0 < Q →
  A.type_a_weight_parity_condition (projective_interpolant C s Q) ∧ weighted_atlas_transform.is_bounded_integral_filtration (projective_interpolant C s Q) (k * R) ∧ (projective_interpolant C s Q).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (z v).mul_volume_ball_le_lintegral_of_circle_average ∧
  (∀ j : ℕ, C.E.map_111 (j + 1) ⊓ int_102.Sub.exi_108 (integer_matrix_to_field (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1)))
      (⊥ : A.M.Sub Unit) =
      (C.E.map_111 j).map (integer_matrix_to_field (weighted_atlas_transform.linear_form_mul_matrix (Q : A.Pol_101) (-s) j)) ∧
    (C.E.map_111 (j + 1)).map (integer_matrix_to_field (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1))) =
        (projective_interpolant C s Q).step ((k * R : ℕ) - (j : ℝ))) ∧
  ∑ j ∈ Finset.range (2 * (k * R)), (Fin_101.eta_100 (C.E.map_111 j) - j * Fin_101.eta_100
      ((projective_interpolant C s Q).step ((k * R : ℕ) - (j : ℝ)))) =
    isi_100 (projective_interpolant C s Q) ^ 2 - (k * R : ℝ) ^ 2

def ideal_index_condition_1 : Prop := ∀ (A : MaskedCoefficientBounds) {k R H N z} (C : A.FixedPairDecomposition k R H N z) (s : A.Pol_101) (Q : ℕ),
    SharpPairingEstimates A → (∀ v, s ≠ N v * Q) →
  0 < Q → IsCoprime s Q → ∃ (𝔓 : Finset Nat.Primes) (x : Fin k → ℝ),
    (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (s - N v * Q)) ∧
    (∀ v, log_residue_norm (s - (N v : A.Pol_101) * (Q : A.Pol_101)) - k * Real.log (2 * H) ≤ x v ∧ x v ≤
        log_residue_norm (s - (N v : A.Pol_101) * (Q : A.Pol_101))) ∧
    ∑ v, x v * ((k * R + (projective_interpolant C s Q).mul_volume_ball_le_lintegral_of_circle_average) * (R - (z v).mul_volume_ball_le_lintegral_of_circle_average) - isi_100 (projective_interpolant C s Q).exists_maximal_ideal_of_valuation * isi_100
        (z v).exists_maximal_ideal_of_valuation) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.local_matrix_mass ℓ (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1)) (C.E.map_111 (j + 1))).toReal

def exists_local_square_majorant : Prop := ∀ (A : MaskedCoefficientBounds) {k R H N z} (C : A.FixedPairDecomposition k R H N z),
    ∃ (f : A.IntegralFieldRealization → ℝ) (g : Nat.Primes → ℝ),
  A.rooted_direction_relation f g ∧ prime_weight_threshold_condition g (2 * (k * R) * (∑ v, A.D (z v) + prime_counting_scale 2000 k R H)) ∧
  ∀ (P : A.IntegralFieldRealization) (s : A.Pol_101) (Q : ℕ) (σ : witt_vector_ring P.1), 2 * H < (P.1 : ℕ) → IsUnit (Q : witt_vector_ring P.1) →
      Q * σ = P.2 s →
    (∀ v, IsUnit (σ - (N v : witt_vector_ring P.1))) → dist (A.map_105 P (projective_interpolant C s Q))
      (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) (fun v => A.map_105 P (z v)) (witt_to_projective_point σ)) ^ 2 ≤
               4 * (k * R) * f P

def prime_log_bound_of_matrix_bound : Prop := coprime_linear_form_matrix_transform → exists_scaled_matrix_inverse → ideal_norm_condition_29
def prime_family_of_matrix_bound : Prop := coprime_linear_form_matrix_transform → ideal_factor_condition
def ideal_index_of_arithmetic_hypotheses : Prop := masked_prime_rel_lower_bound → sum_rel_le_rel_of_pairwise_congruent → ideal_residue_condition → ideal_class_condition_1 →
    positive_step_sum_bound → pairing_ideal_condition →
  ideal_index_condition_1
def prime_sum_reduction : Prop := sharp_pairing_number_field_ideal_condition → sharp_pairing_ideal_divisibility_condition → ideal_norm_condition_29 → ideal_factor_condition →
    pairing_ideal_condition →
  ideal_index_condition_1 → exists_local_square_majorant → ∀ A : MaskedCoefficientBounds, SharpPairingEstimates A → MaskedPairFiniteness A 2000

theorem prime_condition_of_masked_finiteness (h : contracting_local_model_degree_condition) (exists_bihomogeneous_coordinates : ∀ A : MaskedCoefficientBounds, SharpPairingEstimates A → MaskedPairFiniteness A 2000) :
    exists_local_models_with_masked_pair_finiteness :=
  fun A₀ d₀ F _ _ frob =>
    let ⟨B, dg, h₁, h₂⟩ := h A₀ d₀ F frob
    ⟨B, dg, exists_bihomogeneous_coordinates _ ⟨h₁, h₂⟩⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
