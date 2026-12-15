import P.Value_M02877
import P.PolynomialSizeBounds_M48038

noncomputable section

open Set
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility
open Cone Genus_1 Genus_1.PowerSeriesIntegralModel

def integral_projective_family_specialization : Prop := ∀ (G : PuncturedGermField) (g n N : ℕ) (e : ℤ) (R : Type) [CommRing R] [Algebra ℚ R]
  [Algebra.FiniteType ℚ R] (M : CyclicInvariantDivisor R g n) (ρ : ℂ → R →+* ℂ) ρ' (D : CyclicInvariantDivisor G.O g n) Φ, 0 < g → 0 < N → M.theta_value_entry_nonvanishing →
  G.ThetaRelationEmbedding ρ N ρ' → D.theta_value_entry_nonvanishing → D.RelatedMatrixImages → (M.map ρ').OrderedFamilyIso (D.map G.O.subtype) (G.s ^ e) Φ →
    ∃ M', IntegralProjectiveFamily (fun s => M.map (ρ s)) N e M' ∧ M' 0 = D.map G.ev

def normalized_gap_data_map : Prop := ∀ (g n : ℕ) (R R' ι : Type) [CommRing R] [CommRing R'] (ρ : R →+* R') (M : CyclicInvariantDivisor R g n),
  0 < g → IsUnit (small g : R) → M.theta_value_entry_nonvanishing → (M.map ρ).theta_value_entry_nonvanishing ∧ (∀ S b D, M.pair_decomposition_compatible_1 S b D → (M.map ρ).pair_decomposition_compatible_1 S (ρ ∘ b) (D.map ρ)) ∧
    ∀ M' : ι → CyclicInvariantDivisor R g n, M.pair_decomposition_compatibility M' → (M.map ρ).pair_decomposition_compatibility fun a => (M' a).map ρ

def cyclic_divisor_reduction (P : ∀ {g n r : ℕ} {K : Type} [Field K] (Q : System), (Fin Q.N → sta_100 n) → CyclicInvariantDivisor K g n →
    (Fin r → CyclicInvariantDivisor K g n) → Prop) : Prop := ∀ g n S₀ Q co cell, 0 < g → Isw_100 g n S₀ Q co cell → ∀ (K : Type)
  [Field K] [CharZero K] (r : ℕ) (M : CyclicInvariantDivisor K g n) (M' : Fin r → CyclicInvariantDivisor K g n), M.IsForm_1 S₀ →
    Q.DifferentialGenericPoint (M.eval2_pderiv_sum_smul_map ∘ co) → M.pair_decomposition_compatibility M' → P Q co M M'

def valued_field_property_6 : Prop := cyclic_divisor_reduction fun {g n r _} _ Q co M M' => Q.finite_lattice_configuration (M.eval2_pderiv_sum_smul_map ∘ co) ∧ 0 < r ∧
  Prod.snd '' Q.filtered_piece_le_homogeneous_image (M.eval2_pderiv_sum_smul_map ∘ co) = range (fun a => (M' a).eval2_pderiv_sum_smul_map ∘ co) ∧ ∀ a, ∃ p ∈ standard_monomials g n, (M' a).eval2_pderiv_sum_smul_map p ≠ 0

def valued_field_bound : Prop := cyclic_divisor_reduction fun {g n _ K} _ Q co M M' => ∀ (O : ValuationSubring K) (s : Kˣ), O.valuation s < 1 →
  (∀ a p, (M' a).eval2_pderiv_sum_smul_map p ≠ 0 → ∃ l : ℤ, O.valuation ((M' a).eval2_pderiv_sum_smul_map p) = O.valuation (s ^ l : Kˣ) ^ small g) → ∃ e : ℤ,
    (∀ j : ℤ, Q.rooted_direction_relation (M.eval2_pderiv_sum_smul_map ∘ co) O (s ^ j : Kˣ) ↔ -e ≤ j) ∧
    (∃ a, ∀ p ∈ standard_monomials g n, ((s ^ e : Kˣ) : K) ^ p.weighted_norm_mul_le * (M' a).eval2_pderiv_sum_smul_map p ∈ O) ∧
    ∀ a, ∃ p ∈ standard_monomials g n, 1 ≤ O.valuation (((s ^ e : Kˣ) : K) ^ p.weighted_norm_mul_le * (M' a).eval2_pderiv_sum_smul_map p)

def cyclic_reduction_with_non_coprime_image : Prop := cyclic_divisor_reduction fun {g n _ K} _ Q co M M' => ∀ (O : ValuationSubring K) (ev : O →+* ℂ) (μ : Kˣ),
  LocallyScaledValuation O ev → (∃ a, ∀ p ∈ standard_monomials g n, (μ : K) ^ p.weighted_norm_mul_le * (M' a).eval2_pderiv_sum_smul_map p ∈ O) →
  (∀ a, ∃ p ∈ standard_monomials g n, 1 ≤ O.valuation ((μ : K) ^ p.weighted_norm_mul_le * (M' a).eval2_pderiv_sum_smul_map p)) → ∃ (D : CyclicInvariantDivisor O g n) (Φ : _),
    D.theta_value_entry_nonvanishing ∧ D.RelatedMatrixImages ∧ M.OrderedFamilyIso (D.map O.subtype) μ Φ ∧ ¬(D.map ev).CoprimeTripleSequence ∧
    (μ = 1 → (D.map ev).quadruple_pair_condition → Q.Num_100 (M.eval2_pderiv_sum_smul_map ∘ co) O)

def cyclic_reduction_with_quadruple_pair : Prop := cyclic_divisor_reduction fun {g n _ K} _ Q co M _ => ∀ (O : ValuationSubring K) (ev : O →+* ℂ), LocallyScaledValuation O ev →
  Q.Num_100 (M.eval2_pderiv_sum_smul_map ∘ co) O → ∃ (D : CyclicInvariantDivisor O g n) (Φ : _), D.theta_value_entry_nonvanishing ∧ D.RelatedMatrixImages ∧ M.OrderedFamilyIso (D.map O.subtype) 1 Φ ∧
    (D.map ev).quadruple_pair_condition

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility
