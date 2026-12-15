module
public import P.AuxiliarySizeBounds_M77306
public import P.FiniteUnionLeSum_M19182
public import P.GaloisFieldMeasureCondition_M09036
public import P.GaloisPrimeWeight_M29208
import P.ExistsConstantOfGaloisMeasure_M24888
import P.InvariantPairApproximation_M30483
import P.BilinearFormLowerBound_M98193
import P.ExistsUniformWeightPowerBound_M89921
import P.NonnegOfInvariantApproximation_M68529
import P.ExistsIndependentSubsetRankBound_M97575
import P.BoundOfGaloisAction_M48304
import P.ExistsBoundedIntegers_M92078
import P.PrimeSizeEstimate_M68026
import P.DegreeParameterBound_M81132
import P.LogarithmicExtensionBound_M56569
import P.ScalePowerAndInverseBounds_M57453
import P.OrbitLogBound_M31900
import P.ConcatenateIntervalsBound_M60849
import P.ScaleIndexLe_M03445
import P.EventFunctionalMono_M01722

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem tower_exponential_bound (hH : galois_field_measure_condition L) (c₁ : ℕ) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.ball_scale_condition c sc g →
    ∀ (p₀ : PadicComplexValuation L), ((p₀.1.P : ℕ) ∈ com_125.exceptional_primes L) → ((p₀.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L), R ≤ sc.n + 1 → 0 < R →
    ∀ (C : ProjectiveKobayashiChain g sc.n R τ₀ τ₁ (((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T))),
    ∀ (N₀ u : ℕ), 1 ≤ N₀ → Nat.Coprime N₀ (p₀.1.P : ℕ) →
      sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((N₀ * u : ℕ) : ℝ) ≤ sc.T →
    ∃ (sc' : RationalUltrascale) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (hR : G.n = R) (G₀ e₀ ε₀ κ : ℝ)
      (ExtendedLieSubalgebraData : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc'.ω τ' (G.MonotoneOrbitBounds k) sc'.n (C.S r τ').concatenate_intervals G₀ G₀ e₀ sc'.τ ε₀)
      (coordinate_relation_set : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc'.ω τ' (G.M k) sc'.n (C.S r τ').concatenate_intervals G₀ G₀ e₀ sc'.τ ε₀),
      G.AuxiliarySizeBounds w c₁ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ ∧ G.q₀ = p₀.1.P ∧
      G.M 0 ≤ N₀ * u ∧
      (Fintype.card w.D : ℝ) * (((N₀ * u : ℕ) : ℝ) - G.M 0) ≤ sc'.τ / 4 * ((N₀ * u : ℕ) : ℝ) ∧
      (∃ A : ℝ, 0 ≤ A ∧ (Ideal.absNorm (Ideal.span {G.loc_100, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card w.D ∧
        (G.N : ℝ) * w.extension_set_of_finset ^ 2 * A * N₀ * sc.T ^ 40 ≤ G.M 0) ∧
      sc'.T = sc.T ^ 20 ∧ sc.T ^ 8 ≤ (G.N : ℝ) ∧ (G.N : ℝ) ≤ 2 * sc.T ^ 8 ∧ sc.T ^ 20 ≤ g.β ∧
      sc'.e ≤ (sc'.T ^ 2)⁻¹ ∧ 0 ≤ κ ∧ 16 * (G.n : ℝ) * (Fintype.card w.D : ℝ) * κ * sc.T ≤ 1 ∧
      100 * (Fintype.card w.D : ℝ) ^ 2 * sc'.e * √sc'.T ≤ 1 / (4 * sc.T) ∧ sc'.τ ≤ (sc.T ^ 40)⁻¹ ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc.T ≤ sc'.T ∧ sc.e ≤ sc'.e ∧ sc.G ≤ sc'.G ∧
      sc'.τ ≤ sc.τ ∧ 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * (G.M 0 : ℝ) ∧
      (∀ r k τ' (X : characteristic_locus → mem_of_coordinate_extension w.D (G.MonotoneOrbitBounds k)), siegel_uniformization_1 X → isi_100 ((ExtendedLieSubalgebraData r k τ').Y X) ≤ 2 * √sc.T) ∧
      (∀ (Γ : Type) (Z : characteristic_locus → Γ), Loc Z → H Z ≤ sc.T → ∀ r k τ' (X : characteristic_locus → mem_of_coordinate_extension w.D (G.M k)), siegel_uniformization_1 X →
        -κ ≤ matrix_family_bilinear_form (witt_lift_matrix_condition w.W Z) ((coordinate_relation_set r k τ').Y X)) ∧
      ∃ J' : w.scaled_measure_family sc' (G.M 0) (fun τ' => (C.S R τ').concatenate_intervals), ∀ τ', (J' τ').Y = (coordinate_relation_set G.n 0 τ').Y := by
  obtain ⟨cH, hF⟩ := exists_constant_of_galois_measure L hH
  obtain ⟨has_scaled_derivative_denominators, h_loc_4856⟩ : ∃ has_scaled_derivative_denominators, has_scaled_derivative_denominators = c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 20 * has_scaled_derivative_denominators + 5 := ⟨_, rfl⟩
  obtain ⟨aH, h_mem_2390⟩ : ∃ aH, aH = a * cH := ⟨_, rfl⟩
  obtain ⟨exists_continuous_polynomial_divided_difference, h_diff_20⟩ : ∃ exists_continuous_polynomial_divided_difference, exists_continuous_polynomial_divided_difference = aH + a + 200 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1000 * (exists_continuous_polynomial_divided_difference + aH + 2 * a + has_scaled_derivative_denominators + 10) + 120 * (c₁ + aH) + 80 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc g hR p₀ hsplit hq₀ R τ₀ τ₁ h_loc_5131 hlo_118 ScaledLaurentMonomialData N₀ u hN₀ hcop hu height_bound_scaled_monomial exh_100
  obtain ⟨⟨⟨he, h_mem_1684⟩, hK, h_loc_12435, h_loc_22088, hlo, hΛ, h_arg_13355, h_loc_5707, h_le_5311⟩, -, h_loc_15047, h_le_7833⟩ := hR
  have h_loc_22210 : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ sc.T := by linarith
  have adj_101 : 0 < sc.T := by linarith
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_ne_zero_1056 : 0 < g.β := by linarith
  have h_mem_2083 : 1 ≤ g.β * sc.T := by nlinarith
  have h_loc_7910 : ∀ m, m ≤ c → sc.T ^ m ≤ g.β := fun m hm => (pow_le_pow_right₀ pol_110 hm).trans h_loc_22088
  have h_le_4866 : ∀ m, m ≤ c → (g.β * sc.T) ^ m ≤ (g.β * sc.T) ^ c := fun m hm => pow_le_pow_right₀ h_mem_2083 hm
  have h_loc_24559 := GaloisFamily.ultrascale_lower_bounds sc
  have h_le_6454 : 1 ≤ sc.Y := by linarith [h_loc_24559.2]
  have h_le_4595 : (sc.n : ℝ) ≤ sc.T := GaloisFamily.scale_index_le sc
  have h_le_4924 : sc.T ≤ sc.T ^ a := le_self_pow₀ pol_110 (by omega)
  have h_loc_19907 : sc.T ≤ sc.T ^ 20 := le_self_pow₀ pol_110 (by norm_num)
  have h_le_4116 : 1 ≤ sc.T ^ 20 := pol_110.trans h_loc_19907
  have h_loc_11455 := w.radial_contraction.bound_of_galois_action 1
  have h_ne_85 : 1 ≤ w.extension_set_of_finset := h_loc_11455.one_le
  have h_lt_1085 : w.extension_set_of_finset ≤ sc.T := (le_self_pow₀ h_ne_85 (by norm_num : (10 : ℕ) ≠ 0)).trans h_le_7833
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
    have : 0 < Fintype.card w.D := Fintype.card_pos_iff.2 (w.is_transcendence_basis_sum_elim 1).index_nonempty
    exact_mod_cast this
  have h_loc_24193 : (Fintype.card w.D : ℝ) ≤ sc.T := h_loc_11455.card_le.trans h_lt_1085
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) := by exact_mod_cast (p₀.1.P).2.one_lt.le
  have hRT : (R : ℝ) ≤ sc.T + 1 := by
    have : (R : ℝ) ≤ (sc.n : ℝ) + 1 := by exact_mod_cast h_loc_5131
    linarith
  obtain ⟨π, h_arg_4451, h_ne_zero_475, h_arg_1922⟩ := GaloisFamily.exists_bounded_integers w p₀ hsplit R hlo_118 τ₀ τ₁
  have h_le_2111 : 1 ≤ w.extension_set_of_finset ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_ne_85) (one_le_pow₀ tangent_size_one_of_height_axioms)
  have hV1 : 1 ≤ w.extension_set_of_finset ^ 4 * (w.extension_set_of_finset ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_ne_85) h_le_2111
  have h_loc_9582 : 1 ≤ 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β := by
    have : (1 : ℝ) ≤ 8 * ((R : ℝ) + 1) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this exists_normalized_moment_derivative) h_le_1699
  have h_le_6305 : 1 ≤ (sc.T ^ 20) ^ (c₁ + aH) := one_le_pow₀ h_le_4116
  have hX1 : 1 ≤ (sc.T ^ 20) ^ (c₁ + aH) * (w.extension_set_of_finset ^ 4 * (w.extension_set_of_finset ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)) *
      (8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_le_6305 hV1) h_loc_9582
  have h_loc_16936 := GaloisFamily.degree_parameter_bound_2 (T := sc.T) (β := g.β) (Y := sc.Y) (extension_set_of_finset := w.extension_set_of_finset)
    (q := ((p₀.1.P : ℕ) : ℝ)) (d := (Fintype.card w.D : ℝ)) (M := ((N₀ * u : ℕ) : ℝ)) (n := sc.n) (R := R)
    (c₁ := c₁ + aH) (c := c) h_loc_22210 h_le_1699 h_le_6454 h_ne_85 h_lt_1085 tangent_size_one_of_height_axioms hq₀ exists_normalized_moment_derivative h_loc_24193 h_loc_5131 h_le_4595 (by omega) height_bound_scaled_monomial
  obtain ⟨e, R', B₀, he1, h_ne_zero_650, h_loc_13044, hdvd, h_loc_20584, huX, h_le_3994, h_loc_5647, hSB, weight_difference_bound⟩ :=
    GaloisFamily.prime_size_estimate_1 p₀.1.P (R := R) (T := sc.T) (d := (Fintype.card w.D : ℝ)) (β := g.β)
      (M := N₀ * u) hlo_118 pol_110 hq₀ hX1 (by positivity) hV1 exists_normalized_moment_derivative h_le_1699 h_loc_16936
  have : NeZero B₀ := ⟨h_loc_13044.ne'⟩
  have : NeZero R' := ⟨h_ne_zero_650.ne'⟩
  have h_loc_10340 : w.extension_set_of_finset ^ 4 * (w.extension_set_of_finset ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) ≤ (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    refine le_trans ?_ h_loc_20584
    calc w.extension_set_of_finset ^ 4 * (w.extension_set_of_finset ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)
        = 1 * (w.extension_set_of_finset ^ 4 * (w.extension_set_of_finset ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)) * 1 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨G, h_lt_377, h_loc_10555, h_le_7775, h_le_4422, h_le_2615, h_loc_24413, h_arg_3996, hGH, -⟩ :=
    com_125.Field.IntegralBasisPrimeParameters.exists_independent_subset_rank_bound (b := w.is_transcendence_basis_sum_elim 1) (c := w.extension_set_of_finset) p₀.1.P e R ⌈sc.T ^ 8⌉₊ B₀ R' π
      (w.extension_set_of_finset ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) h_loc_11455 he1 h_le_2111 h_arg_4451 h_loc_10340 h_loc_5647 hdvd (fun _ : characteristic_locus => ()) (ResidueSums.loc_const ())
  have h_le_6188 : 1 ≤ G.n := h_le_7775 ▸ hlo_118
  have h_loc_21000 : G.M 0 = (p₀.1.P : ℕ) ^ (2 * e * R) * B₀ := by
    simp only [IntegralBasisPrimeParameters.M, h_lt_377, h_loc_10555, h_le_7775, h_le_2615, Nat.sub_zero]
  have h_loc_22816 : G.is_conjugate_at_level = (p₀.1.P : ℕ) ^ (2 * e * R) * R' := by
    simp only [IntegralBasisPrimeParameters.is_conjugate_at_level, h_lt_377, h_loc_10555, h_le_7775, h_loc_24413]
  have h_loc_5700 : ((G.u : ℕ) : ℝ) = (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    simp only [IntegralBasisPrimeParameters.u, h_lt_377, h_loc_10555]
  have h_le_2605 : G.M 0 ≤ N₀ * u := h_loc_21000 ▸ hSB
  have h_le_6723 : ∀ k, G.MonotoneOrbitBounds k ≤ G.M 0 := GaloisFamily.orbit_bound_le_initial G h_le_6188
  have h_le_7104 : ∀ k, G.M k ≤ G.M 0 := GaloisFamily.modulus_le_initial G
  have h_le_2109 : ∀ k, G.B₀ ≤ G.MonotoneOrbitBounds k := fun k => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
  have h_le_4070 : ∀ k, G.B₀ ≤ G.M k := fun k => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
  have h_loc_16407 : ((G.M 0 : ℕ) : ℝ) = (((p₀.1.P : ℕ) ^ (2 * e * R) * B₀ : ℕ) : ℝ) := by rw [h_loc_21000]
  have h_loc_10854 : 4 * (Fintype.card w.D : ℝ) * g.β * (((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ)) ≤
      ((N₀ * u : ℕ) : ℝ) := by rw [h_loc_16407]; exact weight_difference_bound
  have h_loc_12813 : ((G.M 0 : ℕ) : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by exact_mod_cast h_le_2605
  have h_loc_9886 : ((N₀ * u : ℕ) : ℝ) ≤ 2 * ((G.M 0 : ℕ) : ℝ) := by
    have h4 : (4 : ℝ) ≤ 4 * (Fintype.card w.D : ℝ) * g.β := by
      have := one_le_mul_of_one_le_of_one_le exists_normalized_moment_derivative h_le_1699
      linarith only [this]
    have h5 : 0 ≤ ((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ) := by linarith only [h_loc_12813]
    have abv_100 := mul_le_mul_of_nonneg_right h4 h5
    have h7 : (0 : ℝ) ≤ ((G.M 0 : ℕ) : ℝ) := by positivity
    linarith only [abv_100, h_loc_10854, h7]
  have hQR : (((p₀.1.P : ℕ) ^ (2 * e * R) * R' : ℕ) : ℝ) = ((G.is_conjugate_at_level : ℕ) : ℝ) := by rw [h_loc_22816]
  have h_loc_12156 : ((G.is_conjugate_at_level : ℕ) : ℝ) ≤ ((G.B₀ : ℕ) : ℝ) := by
    rw [← hQR, h_le_2615]
    have h0 : (0 : ℝ) ≤ (((p₀.1.P : ℕ) ^ (2 * e * R) * R' : ℕ) : ℝ) := by positivity
    exact le_trans (le_mul_of_one_le_left h0 hV1) h_loc_5647
  have h_loc_813 : 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n *
      (g.β * sc.T ^ 20) ^ (c₁ + aH) ≤ ((G.is_conjugate_at_level : ℕ) : ℝ) := hQR ▸ h_le_3994
  have h_le_4310 : 1 ≤ g.β * sc.T ^ 20 := one_le_mul_of_one_le_of_one_le h_le_1699 h_le_4116
  have h32 : 1 ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β := by
    have : (1 : ℝ) ≤ 32 * ((R : ℝ) + 1) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this exists_normalized_moment_derivative) h_le_1699
  have h_lt_528 : 0 ≤ sc.Y ^ sc.n := by positivity
  have h_le_6115 : sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.B₀ : ℕ) : ℝ) := by
    have h1 : g.β * sc.T ^ a ≤ (g.β * sc.T ^ 20) ^ a := by
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul (le_self_pow₀ h_le_1699 (by omega)) (pow_le_pow_right₀ pol_110 (by omega)) (by positivity)
        (by positivity)
    have h2 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T ^ 20) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T ^ 20) ^ aH := by rw [← pow_mul, h_mem_2390]
        _ ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := pow_le_pow_right₀ h_le_4310 (by omega)
    calc sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) := by gcongr
      _ = 1 * (sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH)) := by ring
      _ ≤ (32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) * (sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH)) := by
          gcongr
      _ = _ := by ring
      _ ≤ _ := h_loc_813.trans h_loc_12156
  have h_le_8100 : ∀ q : ℕ, G.B₀ ≤ q → q ≤ G.M 0 →
      sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) ∧ (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T := by
    intro q h1 h2
    have tan_101 : (0 : ℝ) < q := by
      have : 0 < q := lt_of_lt_of_le G.base_bound_pos h1
      exact_mod_cast this
    refine ⟨h_le_6115.trans (by exact_mod_cast h1), ?_⟩
    have h3 : (q : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by
      have : q ≤ N₀ * u := h2.trans h_le_2605
      exact_mod_cast this
    have h4 := Real.log_le_log tan_101 h3
    have h5 : 0 ≤ (Fintype.card w.D : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left h4 h5).trans exh_100
  have h_le_131 : g.β * sc.T ^ a ≤ (g.β * sc.T) ^ a := GaloisFamily.mul_pow_le_pow_of_lt h_le_1699 adj_101.le (by omega)
  have h_le_829 : 1 ≤ g.β * sc.T ^ a := one_le_mul_of_one_le_of_one_le h_le_1699 (pol_110.trans h_le_4924)
  obtain ⟨h_le_4053, h_le_5956, h_le_3645, h_le_6569, h_loc_137⟩ := GaloisFamily.scale_power_and_inverse_bounds (a := a) (cH := cH) (aH := aH) (c := c)
    h_loc_22210 h_loc_22088 hΛ h_mem_2390 (by omega) (by omega) (by omega)
  let rational_scale_1 : RationalUltrascale := ⟨sc.ω, sc.n, sc.T, (sc.T ^ a)⁻¹, g.β⁻¹, (g.β * sc.T ^ a) ^ (cH + 1), sc.lo, sc.Y,
    sc.exists_computable_growth_exponent, sc.one_le_parameter, sc.log_bound_eq, sc.hundred_le_thirtieth_power, h_le_4053, by positivity, h_le_5956, by positivity, h_le_3645, h_le_6569⟩
  have hee : sc.e ≤ (sc.T ^ (20 * has_scaled_derivative_denominators))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)))
  obtain ⟨h_le_198, h_le_4467, h_le_6635, h_le_4118⟩ := GaloisFamily.small_error_power_estimate (G := sc.G) (e := sc.e) (has_scaled_derivative_denominators := has_scaled_derivative_denominators) (exists_continuous_polynomial_divided_difference := exists_continuous_polynomial_divided_difference)
    (c := c) h_loc_22210 h_loc_22088 hΛ sc.cubic_splitting_bound sc.ramification_index_pos sc.bound_trans_eq hee (by omega) (by omega) (by omega) (by omega)
  let sc' : RationalUltrascale := ⟨sc.ω, sc.n, sc.T ^ 20, (sc.T ^ (20 * has_scaled_derivative_denominators))⁻¹, g.β⁻¹, max sc.G ((g.β * sc.T) ^ exists_continuous_polynomial_divided_difference), sc.lo,
    sc.Y, sc.exists_computable_growth_exponent, sc.one_le_parameter, sc.log_bound_eq.trans h_loc_19907, sc.hundred_le_thirtieth_power.trans h_loc_19907, h_le_198, by positivity, h_le_4467, by positivity,
    h_le_6635, h_le_4118⟩
  have h_le_1882 : (sc.T ^ a) ^ cH ≤ sc.T ^ c := by
    rw [← pow_mul, ← h_mem_2390]; exact pow_le_pow_right₀ pol_110 (by omega)
  have h_loc_16275 : w.finite_ball_scale_bound cH rational_scale_1 g (sc.T ^ a) := by
    have h_le_8 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T) ^ aH := by rw [← pow_mul, h_mem_2390]
        _ ≤ (g.β * sc.T) ^ c := h_le_4866 _ (by omega)
    exact ⟨⟨hK.trans h_le_4924, h_loc_12435.trans h_le_4924, h_le_1882.trans h_loc_22088, h_le_8.trans hlo, h_le_8.trans hΛ, h_arg_13355,
      GaloisFamily.complex_realization h_loc_5707 (inv_anti₀ (by positivity) h_le_1882), h_le_5311⟩,
      FlatUltrafilterModel.parameter_size_condition.mono w (inv_anti₀ (by positivity) h_le_1882) h_loc_15047, h_le_7833.trans h_le_4924⟩
  have blo_104 : ∀ (q : ℕ) [NeZero q] (τ' : L ≃ₐ[ℚ] L) (r : ℕ), sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T → Nonempty (w.InvariantPairApproximation rational_scale_1 τ' q (ScaledLaurentMonomialData.S r τ').concatenate_intervals) := by
    intro q _ τ' r h1 h2
    exact hF w τ' rational_scale_1 g (sc.T ^ a) h_le_4924 le_rfl h_loc_16275 (pow_le_pow_right₀ h_le_829 (by omega))
      (inv_anti₀ (by positivity) (h_le_1882.trans h_loc_22088)) le_rfl _ q (ValuativeRankOneBounds.concatenate_intervals_bound_1 _ (ScaledLaurentMonomialData.valuation_eval_le_one r τ'))
      (ValuativeRankOneBounds.interval_condition_of_affine_relation _) (ValuativeRankOneBounds.concatenate_intervals_le_one _) h1 h2
  have h_loc_15795 : ∀ k, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.MonotoneOrbitBounds k : ℕ) : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (G.MonotoneOrbitBounds k : ℕ) ≤ sc.T := fun k => h_le_8100 _ (h_le_2109 k) (h_le_6723 k)
  have hMk : ∀ k, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.M k : ℕ) : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (G.M k : ℕ) ≤ sc.T := fun k => h_le_8100 _ (h_le_4070 k) (h_le_7104 k)
  let ExtendedLieSubalgebraData : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc'.ω τ' (G.MonotoneOrbitBounds k) sc'.n (ScaledLaurentMonomialData.S r τ').concatenate_intervals
      ((g.β * sc.T ^ a) ^ (cH + 1)) ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r k τ' => (Classical.choice (blo_104 (G.MonotoneOrbitBounds k) τ' r (h_loc_15795 k).1 (h_loc_15795 k).2)).toEquivariantApproximation
  let coordinate_relation_set : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc'.ω τ' (G.M k) sc'.n (ScaledLaurentMonomialData.S r τ').concatenate_intervals
      ((g.β * sc.T ^ a) ^ (cH + 1)) ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r k τ' => (Classical.choice (blo_104 (G.M k) τ' r (hMk k).1 (hMk k).2)).toEquivariantApproximation
  have h_ne_zero_507 : g.β ≠ 0 := h_ne_zero_1056.ne'
  obtain ⟨exists_orthogonal_parity_idempotent, symplectic_block_intertwining, h_arg_10239, h_arg_506, h_arg_13951, h_arg_7944, h_arg_13661, h_arg_101, h_arg_11076, h_arg_7451⟩ :=
    GaloisFamily.logarithmic_extension_bound_1 (T := sc.T) (β := g.β) (Y := sc.Y) (d := (Fintype.card w.D : ℝ)) (extension_set_of_finset := w.extension_set_of_finset)
      (n := sc.n) (R := R) (a := a) (cH := cH) (aH := aH) (exists_continuous_polynomial_divided_difference := exists_continuous_polynomial_divided_difference) (has_scaled_derivative_denominators := has_scaled_derivative_denominators) (c := c) h_loc_22210 h_le_1699 exists_normalized_moment_derivative h_loc_24193 h_ne_85
      h_lt_1085 hlo_118 hRT h_le_6454 (hlo.trans h_loc_24559.1) sc.one_le_parameter sc.log_bound_eq ha h_mem_2390 h_diff_20 (by omega) (by omega)
  have h_le_2383 : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ c := by rw [← pow_mul]; exact pow_le_pow_right₀ pol_110 (by omega)
  have h_le_803 : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ c := by
    calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by
          gcongr; exact GaloisFamily.mul_pow_le_pow_of_lt h_le_1699 adj_101.le (by norm_num)
      _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := h_le_4866 _ (by omega)
  have h_loc_16279 : ((G.n : ℕ) : ℝ) = (R : ℝ) := by rw [h_le_7775]
  have h_le_8613 : 1 ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := one_le_pow₀ h_le_4310
  have h_le_8244 : 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β ≤ (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    refine le_trans ?_ h_loc_20584
    calc 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β
        = 1 * 1 * (8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) := by ring
      _ ≤ _ := by gcongr
  have h_loc_16494 : AdmissibleScale c₁ sc' g (sc.T ^ 20) := ⟨hK.trans h_loc_19907, h_loc_12435.trans h_loc_19907, h_le_2383.trans h_loc_22088, h_le_803.trans hlo,
    h_le_803.trans hΛ, h_arg_13355, GaloisFamily.complex_realization h_loc_5707 (inv_anti₀ (by positivity) h_le_2383), h_le_5311⟩
  have h_loc_5702 : G.AuxiliarySizeBounds w c₁ sc' g p₀ τ₀ τ₁ ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ (sc.T ^ a)⁻¹ :=
    { log_terms_le_fractional_powers := ⟨⟨⟨by
          show (sc.T ^ (20 * has_scaled_derivative_denominators))⁻¹ ≤ ((sc.T ^ 20) ^ c₁)⁻¹
          rw [← pow_mul]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)), le_rfl⟩, h_loc_16494⟩,
        h_loc_16494, FlatUltrafilterModel.parameter_size_condition.mono w (inv_anti₀ (by positivity) h_le_2383) h_loc_15047, h_le_7833.trans h_loc_19907⟩
      base_prime_eq := h_lt_377.symm
      galois_compatibility_2 := by
        intro k hk
        rw [h_le_7775, h_arg_3996]
        exact h_ne_zero_475 k (h_le_7775 ▸ hk)
      modulus_le_two_mul_pow := by rw [h_lt_377]; exact hq₀.trans h_loc_19907
      scale_error_le_fourth_pow := h_le_7775 ▸ h_loc_5131
      card_le := by rw [h_loc_16279]; exact exists_orthogonal_parity_idempotent
      prime_power_scale_le := by
        show (sc.T ^ 20) ^ c₁ ≤ ((G.u : ℕ) : ℝ)
        rw [h_loc_5700]
        refine le_trans ?_ h_loc_20584
        calc (sc.T ^ 20) ^ c₁ ≤ (sc.T ^ 20) ^ (c₁ + aH) := pow_le_pow_right₀ h_le_4116 (by omega)
          _ = (sc.T ^ 20) ^ (c₁ + aH) * 1 * 1 := by ring
          _ ≤ _ := by gcongr
      residue_condition := by
        show 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / ((G.u : ℕ) : ℝ) ≤ g.β⁻¹
        have hu0 : (0 : ℝ) < ((G.u : ℕ) : ℝ) := by exact_mod_cast pow_pos G.q₀.2.pos _
        rw [h_loc_16279, div_le_iff₀ hu0, ← div_eq_inv_mul, le_div_iff₀ h_ne_zero_1056, h_loc_5700]
        exact h_le_8244
      exists_uniform_witt_lifts := by
        intro P hP
        show 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / ((G.is_conjugate_at_level : ℕ) : ℝ) ≤ g.β⁻¹ / 8
        have h_loc_19448 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) (sc.exists_computable_growth_exponent P hP).2 _
        have h1 : 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n ≤
            ((G.is_conjugate_at_level : ℕ) : ℝ) := by
          refine le_trans ?_ h_loc_813
          calc 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n
              = 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n * 1 := by ring
            _ ≤ _ := by gcongr
        have h_ne_zero_368 : (0 : ℝ) < ((G.is_conjugate_at_level : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.is_conjugate_at_level)
        rw [h_loc_16279, div_le_iff₀ h_ne_zero_368]
        have h2 : 4 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n =
            g.β⁻¹ / 8 * (32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n) := by
          field_simp
          ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      scaled_product_le_1 := by
        show sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ ≤ ((G.is_conjugate_at_level : ℕ) : ℝ)
        refine le_trans ?_ h_loc_813
        calc sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ = 1 * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ := by ring
          _ ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h32 h_lt_528) (pow_le_pow_right₀ h_le_4310 (by omega))
              (by positivity) (by positivity)
      size_le := by
        show ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ) ≤
          sc.T ^ 20
        exact GaloisFamily.orbit_log_bound G h_loc_22210 (by rw [h_loc_16279]; exact hRT) (by positivity) h_le_2605
          (by exact_mod_cast h_loc_12156) exh_100
      parameter_pos_2 := by positivity
      share := by rw [h_loc_16279]; exact symplectic_block_intertwining
      residue_condition_2 := by rw [h_loc_16279]; exact h_arg_10239
      one_le_power := one_le_pow₀ h_le_829
      prime_residue_compatibility_2 := h_arg_13951
      prime_power_condition := by rw [h_loc_16279]; exact le_max_of_le_right h_arg_7944
      galois_scale_eq := by rw [h_loc_16279]; exact h_arg_506
      galois_scale_le_max := by rw [h_loc_16279]; exact le_max_of_le_right h_arg_13661 }
  have h_le_5387 : (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * has_scaled_derivative_denominators))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega))
  have h_loc_19712 : (g.β * sc.T ^ a) ^ (cH + 1) ≤ max sc.G ((g.β * sc.T) ^ exists_continuous_polynomial_divided_difference) :=
    le_max_of_le_right (h_loc_137.trans (pow_le_pow_right₀ h_mem_2083 (by omega)))
  have h_loc_11213 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ g.β⁻¹ * ((G.M 0 : ℕ) : ℝ) := by
    have h1 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * g.β ≤ ((G.M 0 : ℕ) : ℝ) := by
      have hB : ((G.B₀ : ℕ) : ℝ) ≤ ((G.M 0 : ℕ) : ℝ) := by exact_mod_cast h_le_4070 0
      refine le_trans ?_ (h_loc_813.trans (h_loc_12156.trans hB))
      have hR' : (10 : ℝ) ≤ 32 * ((R : ℝ) + 1) := by linarith
      calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * g.β
          = 10 * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * 1 := by ring
        _ ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) := by
          gcongr
    rw [← div_eq_inv_mul, le_div_iff₀ h_ne_zero_1056]
    exact h1
  have hJ' : ∀ τ' : L ≃ₐ[ℚ] L, ∃ J' : w.InvariantPairApproximation sc' τ' (G.M 0) (ScaledLaurentMonomialData.S R τ').concatenate_intervals, J'.Y = (coordinate_relation_set G.n 0 τ').Y := by
    intro τ'
    obtain ⟨J₁, hJ₁⟩ := FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w (sc' := sc')
      (Classical.choice (blo_104 (G.M 0) τ' G.n (hMk 0).1 (hMk 0).2)) rfl rfl rfl rfl h_loc_19907 h_le_5387 h_loc_19712 le_rfl h_loc_11213
    obtain ⟨J₂, h_le_2898⟩ := FlatUltrafilterModel.InvariantPairApproximation.exists_approximation_congr w J₁ (by rw [h_le_7775])
    exact ⟨J₂, h_le_2898.trans hJ₁⟩
  choose J' h_loc_18146 using hJ'
  have hN2 : (G.N : ℝ) ≤ 2 * sc.T ^ 8 := by
    rw [h_le_4422]
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)
    have h_loc_9582 : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ pol_110
    linarith
  refine ⟨sc', G, h_le_7775, (g.β * sc.T ^ a) ^ (cH + 1), (sc.T ^ a)⁻¹, (sc.T ^ a)⁻¹, 100 * (sc.T ^ a)⁻¹ * sc.T, ExtendedLieSubalgebraData, coordinate_relation_set,
    h_loc_5702, h_lt_377, h_le_2605, ?_, ?_, rfl, by rw [h_le_4422]; exact Nat.le_ceil _, hN2, h_loc_7910 20 (by omega), h_arg_7451,
    by positivity, by rw [h_loc_16279]; exact h_arg_101, h_arg_11076, inv_anti₀ (by positivity) (h_loc_7910 40 (by omega)),
    rfl, rfl, rfl, rfl, h_loc_19907, hee, le_max_left _ _, h_mem_1684, h_loc_11213, ?_, ?_, ⟨J', h_loc_18146⟩⟩
  · show (Fintype.card w.D : ℝ) * (((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ)) ≤ g.β⁻¹ / 4 * ((N₀ * u : ℕ) : ℝ)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), ← div_eq_inv_mul, le_div_iff₀ h_ne_zero_1056]
    linarith only [h_loc_10854]
  · refine ⟨((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)), by positivity, ?_, ?_⟩
    · have hlo_136 : Ideal.span {G.loc_100, (G.S : 𝓞 L)} = Ideal.span {∑ k ∈ Finset.range R,
            (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k R, π j,
          (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ R} := by
        simp only [IntegralBasisPrimeParameters.loc_100, IntegralBasisPrimeParameters.scaled_coordinate_measure, IntegralBasisPrimeParameters.s, IntegralBasisPrimeParameters.S, h_lt_377, h_loc_10555, h_le_7775, h_arg_3996, Nat.cast_pow, ← pow_mul]
      have hA : (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ))) ^ Fintype.card w.D =
          ((p₀.1.P : ℕ) : ℝ) ^ R := by
        rw [← Real.rpow_natCast _ (Fintype.card w.D), ← Real.rpow_mul (by positivity),
          div_mul_cancel₀ _ (lt_of_lt_of_le one_pos exists_normalized_moment_derivative).ne', Real.rpow_natCast]
      rw [hlo_136, hA]
      exact_mod_cast h_arg_1922 e he1
    · have h_loc_3732 : w.extension_set_of_finset ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ (by linarith) h_lt_1085 2
      have h_loc_11653 : 4 * sc.T ^ 50 ≤ sc.T ^ c := by
        calc 4 * sc.T ^ 50 ≤ sc.T * sc.T ^ 50 := by gcongr; linarith
          _ = sc.T ^ 51 := by ring
          _ ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
      have lie_103 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
      calc (G.N : ℝ) * w.extension_set_of_finset ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ * sc.T ^ 40
          ≤ (2 * sc.T ^ 8) * sc.T ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ *
            sc.T ^ 40 := by gcongr
        _ = (4 * sc.T ^ 50) * (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀) / 2 := by ring
        _ ≤ sc.T ^ c * (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀) / 2 := by gcongr
        _ = sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ / 2 := by ring
        _ ≤ (u : ℝ) * N₀ / 2 := by gcongr
        _ = ((N₀ * u : ℕ) : ℝ) / 2 := by push_cast; ring
        _ ≤ ((G.M 0 : ℕ) : ℝ) := by linarith only [h_loc_9886]
  · intro r k τ' X hX
    exact FlatUltrafilterModel.InvariantPairApproximation.exists_uniform_weight_power_bound w (Classical.choice (blo_104 (G.MonotoneOrbitBounds k) τ' r (h_loc_15795 k).1 (h_loc_15795 k).2)) hX
  · intro Γ Z int_109 hH r k τ' X hX
    rw [matrix_family_pairing_comm]
    exact FlatUltrafilterModel.InvariantPairApproximation.bilinear_form_lower_bound_1 w (Classical.choice (blo_104 (G.M k) τ' r (hMk k).1 (hMk k).2)) h_lt_1085 hX int_109 hH

end com_125.Field.Quantitative_1
