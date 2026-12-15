import P.ExistsIndependentSubfamilySpanEq_M74609
import P.ValuationBoundOfTranscendentalRatio_M05994
import P.ValuationExponentEqOne_M81433

noncomputable section
namespace w_arith.UniformTestBounds.ValuationSubmodules
open has_bounded_polynomial_representation.V

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [Mie_100 k F]

def local_derivation_condition (E : Isr_100 k F) (S : Finset (PadicComplexValuation k F)) (τ : PadicComplexValuation k F → F) (α β : k) (z₀ z₁ : F) : Prop :=
  z₀ ∈ galois_double_theta_translate E ∧ z₁ ∈ galois_double_theta_translate E ∧ z₀ ≠ 0 ∧ (∀ P, P.1 z₀ = WithZero.exp (E P) ∨ P.1 z₁ = WithZero.exp (E P)) ∧
  (∀ P ∈ S, P.ev (z₀ / τ P) = 1 - α ∧ P.ev (z₁ / τ P) = 1 - β ∧
    P.valuation_pow_degree_le_of_total_degree_le (z₁ / z₀ - algebraMap k F ((1 - β) / (1 - α))) = 1) ∧
  (∀ P : PadicComplexValuation k F, |P.valuation_pow_degree_le_of_total_degree_le (z₁ / z₀)| ≤ 1) ∧ (exists_monic_division_degree_bound k (z₁ / z₀))⁻.degree = E.degree ∧ Transcendental k (z₁ / z₀)

theorem exists_specialization_algebra (blo_104 : UniformTestBounds.NormalizedMomentBounds) (hH : UniformTestBounds.analytic_regularity_condition_8) {E : Isr_100 k F} {S : Finset (PadicComplexValuation k F)} {τ : PadicComplexValuation k F → F}
    (hτ : ∀ P ∈ S, P.1 (τ P) = WithZero.exp (E P)) (hE : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) + 2 * S.card + 1 ≤ E.degree) :
    ∃ T : Finset k, ∀ α β, α ∉ T → β ∉ T → α ≠ β → α ≠ 1 → β ≠ 1 → ∃ z₀ z₁, local_derivation_condition E S τ α β z₀ z₁ := by
  obtain ⟨y₀, hy₀, y₁, hy₁, frame_residual, polynomial_differentiation_bound, exists_nonsingular_derivative_matrix⟩ := exists_independent_subfamily_span_eq blo_104 hτ hE
  have hpos : 0 < E.degree := by omega
  have hg := transcendental_ratio_of_positive_degree frame_residual polynomial_differentiation_bound hpos
  obtain ⟨T, hT⟩ := valuation_exponent_eq_one_2 hH hg
  refine ⟨T, fun α β hα hβ hαβ hα1 h_le_1699 => ⟨y₁ - α • y₀, y₁ - β • y₀, ?_⟩⟩
  have mem : ∀ a : k, y₁ - a • y₀ ∈ galois_double_theta_translate E := fun a => sub_mem hy₁ (Submodule.smul_mem _ _ hy₀)
  have ne : ∀ a : k, y₁ - a • y₀ ≠ 0 := fun a => by
    rw [sub_smul_eq_mul_div_sub frame_residual]
    exact mul_ne_zero frame_residual fun h => hg (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  have exists_common_pullback_ring := valuation_sub_smul_of_distinct_scalars hy₀ hy₁ frame_residual polynomial_differentiation_bound hαβ
  have tendsto_padic_of_pow_dvd_sub := transcendental_ratio_of_positive_degree (ne α) exists_common_pullback_ring hpos
  have map_zeta_ratio_inv_action : y₁ - β • y₀ ≠ 0 := fun h => tendsto_padic_of_pow_dvd_sub (by rw [h, zero_div]; exact isAlgebraic_zero)
  refine ⟨mem α, mem β, ne α, exists_common_pullback_ring, fun P hP => ⟨residue_sub_smul_div (hτ P hP) (exists_nonsingular_derivative_matrix P hP).1 (exists_nonsingular_derivative_matrix P hP).2 α,
    residue_sub_smul_div (hτ P hP) (exists_nonsingular_derivative_matrix P hP).1 (exists_nonsingular_derivative_matrix P hP).2 β, valuation_ratio_sub_residue_eq_one (hτ P hP) (exists_nonsingular_derivative_matrix P hP).1 (exists_nonsingular_derivative_matrix P hP).2 hα1 hαβ⟩,
    fun P => ?_, ?_, tendsto_padic_of_pow_dvd_sub⟩
  · have analytic_at_of_local_condition := valuation_bound_of_transcendental_ratio hy₀ frame_residual polynomial_differentiation_bound hg (hT α hα) P
    have l1 := valuation_bound_of_transcendental_ratio hy₀ frame_residual polynomial_differentiation_bound hg (hT β hβ) P
    have m0 := (mem_divisor_space_iff_2 (ne α)).1 (mem α) P
    have m1 := (mem_divisor_space_iff_2 map_zeta_ratio_inv_action).1 (mem β) P
    rw [ord_div (ne α) map_zeta_ratio_inv_action, abs_le]
    constructor <;> omega
  · rw [pole_divisor_quotient_eq (mem α) (mem β) (ne α) map_zeta_ratio_inv_action exists_common_pullback_ring, map_add, total_degree_pderiv_le_4, zero_add]

end w_arith.UniformTestBounds.ValuationSubmodules
