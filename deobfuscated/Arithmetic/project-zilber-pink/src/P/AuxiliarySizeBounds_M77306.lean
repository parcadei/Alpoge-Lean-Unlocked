module
public import P.MulVolumeBallLeLintegralOfCircleAverag_M76719
public import P.GeneratedAlgebraOfIdealBounds_M44901
public import P.ProjectiveKobayashiChain_M22455
public import P.ExistsRightInverseMinorBound_M08549

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.IntegralBasisPrimeParameters
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) {sc : RationalUltrascale} (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) {G₀ e₀ ε₀ : ℝ}
  (a : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)

def point_x_coord (J : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc.ω τ' (G.MonotoneOrbitBounds k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.range G.n ×ˢ Finset.univ) fun h_arg_3102 => (J (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).Y (G.X h_arg_3102.1)

def galois_approximation_vector (J : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.range G.n ×ˢ Finset.univ) fun h_arg_3102 =>
    (J (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M h_arg_3102.1) (G.exi_138 h_arg_3102.1 o)

structure AuxiliarySizeBounds (c : ℕ) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (p₀ : PadicComplexValuation L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G₀ e₀ ε₀ : ℝ) : Prop where
  log_terms_le_fractional_powers : w.ball_scale_condition c sc g
  base_prime_eq : p₀.1.P = G.q₀
  galois_compatibility_2 : ∀ k < G.n, p₀.1.ι (galois_word G.n τ₀ τ₁ (G.n - 1 - k) • G.π k) = 0
  modulus_le_two_mul_pow : ((G.q₀ : ℕ) : ℝ) ≤ sc.T
  scale_error_le_fourth_pow : G.n ≤ sc.n + 1
  card_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T
  prime_power_scale_le : sc.T ^ c ≤ (G.u : ℝ)
  residue_condition : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / G.u ≤ sc.τ
  exists_uniform_witt_lifts : ∀ P ∈ sc.ω.S,
    4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.is_conjugate_at_level : ℝ) ≤ sc.τ / 8
  scaled_product_le_1 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (G.is_conjugate_at_level : ℝ)
  size_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ) ≤ sc.T
  parameter_pos_2 : 0 < e₀
  share : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10
  residue_condition_2 : 60 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e
  one_le_power : 1 ≤ G₀
  prime_residue_compatibility_2 : Real.log (G₀ / e₀) ≤ sc.T
  prime_power_condition : 50 * w.extension_set_of_finset * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ)) ^ 2 * sc.T * G₀ ≤ sc.G
  galois_scale_eq : 3600 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e
  galois_scale_le_max : (50 * w.extension_set_of_finset * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G

end com_125.Field.IntegralBasisPrimeParameters
