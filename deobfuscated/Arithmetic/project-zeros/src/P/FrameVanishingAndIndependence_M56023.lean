module
public import P.SmallRangeSequence_M22798
public import P.DistLeOfRareResidueError_M97387
public import P.ProjectiveKobayashiChain_M22455
public import P.ExistsRightInverseMinorBound_M08549

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure GaloisBallFamily (g : FiniteSetWithZeroAndFinset) (n R : ℕ) (scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L)) (ϑ : ℝ) where
  S : ℕ → (L ≃ₐ[ℚ] L) → ValuativeRankOneBounds g
  l : ℕ → ℕ
  Lw : ℕ → ℕ
  residue_field_map_factorization_1 : ∀ r τ' i, (S r τ').φ i = 1
  valuation_eval_le_one : ∀ r τ' i, (S r τ').f i ≤ n
  eq_zero_of_ne_nonzero : ∀ τ' i, (S 0 τ').f i = 0
  weight_sequence_bounds : ∀ r < R, Real.exp ((Lw r : ℝ) * g.η) ≤ ϑ
  siegel_generator_step_pow : ∀ r < R, ∀ i, (S (r + 1) (scaled_pair_sum r)).f i =
    (S r (scaled_pair_sum r)).f i + if l r ≤ i ∧ i < l r + Lw r then 1 else 0
  integer_data_eq_1 : ∀ r < R, ∀ τ', τ' ≠ scaled_pair_sum r → (S (r + 1) τ').f = (S r τ').f

def GaloisBallFamily.frame_vanishing_and_independence {g : FiniteSetWithZeroAndFinset} {n R : ℕ} {scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ} (C : GaloisBallFamily g n R scaled_pair_sum ϑ) (r : ℕ) : galois_weight_type L :=
  fun τ' => (C.S r τ').concatenate_intervals

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {nat_matrix_to_real : ℕ} {B : ℝ}

def galois_weight_series (ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (a : ℕ → galois_weight_type L) : w.W.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.range G.n) fun k => ℛ.pow_100 (a (G.n - k)) (G.MonotoneOrbitBounds k) (G.X k)

def galois_weight_sum_1 (ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (a : ℕ → galois_weight_type L) : w.W.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.range G.n) fun k => ℛ.pow_100 (a (G.n - k)) (G.M k) fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M k) (G.exi_138 k o)

structure GaloisPrimeCompatibility (w : FlatUltrafilterModel L) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (c : ℕ) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (p₀ : PadicComplexValuation L)
    (scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L)) : Prop where
  log_terms_le_fractional_powers : w.ball_scale_condition c sc g
  base_prime_eq : p₀.1.P = G.q₀
  galois_compatibility_2 : ∀ k < G.n, p₀.1.ι (scaled_pair_sum (G.n - 1 - k) • G.π k) = 0
  modulus_le_two_mul_pow : ((G.q₀ : ℕ) : ℝ) ≤ sc.T
  card_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T
  prime_power_scale_le : sc.T ^ c ≤ (G.u : ℝ)
  residue_condition : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / G.u ≤ sc.τ
  exists_uniform_witt_lifts : ∀ P ∈ sc.ω.S,
    4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.is_conjugate_at_level : ℝ) ≤ sc.τ / 8
  scaled_product_le_1 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (G.is_conjugate_at_level : ℝ)
  size_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ) ≤ sc.T

end ExtendedRiemannHypothesis_1.GaloisAction
