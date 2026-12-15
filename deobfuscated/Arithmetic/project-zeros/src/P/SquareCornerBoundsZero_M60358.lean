module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.SiegelUniformizationFstOfProd_M67785
public import P.ExistsFiniteFiberOffExceptionalSet_M74690
public import P.FiberTransformLiftNone_M19716
public import P.FiniteActionReindex_M30961
public import P.TwistBijective_M17463
public import P.SumScaledLexErrorBound_M17991

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResidueSums_1.ResidueClassMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6

theorem square_corner_bounds_zero {w : com_125.FlatUltrafilterModel} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ h_loc_21387 : Inv_100 w Γ} {y derivation_expansion_with_integral_remainder : Inv_100 w Δ} {δ : ℝ} (h : Le act h_loc_21387 derivation_expansion_with_integral_remainder δ) (h₁ : SquareCornerBounds ξ h_loc_21387 0) (h₂ : SquareCornerBounds y derivation_expansion_with_integral_remainder 0) :
    Le act ξ y δ := by
  have h₁' : SquareCornerBounds h_loc_21387 ξ 0 := fun X hX => by rw [dist_comm]; exact h₁ X hX
  have h₂' : SquareCornerBounds derivation_expansion_with_integral_remainder y 0 := fun X hX => by rw [dist_comm]; exact h₂ X hX
  have := le_of_square_corner_bounds (action_bound_of_square_error h h₁') h₂'
  simpa using this

theorem exists_common_modulus_threshold : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ) (C : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ∀ v : marked_geometric_fiber,
      Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)) (Inv_100.differential_height_data_of_coordinates_2 (m : ℝ≥0)) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  refine ⟨3000, fun c hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter C hS 𝓔 _ valuation_range _ _ N₁ _ hN₁ v => ?_⟩
  have hT := hE.exists_small_power_specialization
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have lie_103 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.hundred_le_theta
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have h_le_3811 : (κ : ℝ) * (m + 1) ≤ Θ ^ 3 := by
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.index_le_radius) hS.r_le
    have hm1 : (m : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith [hS.hundred_le_theta]
    calc (κ : ℝ) * (m + 1) ≤ Θ * Θ ^ 2 := mul_le_mul hS.kappa_le_theta hm1 (by positivity) h_le_3767
      _ = Θ ^ 3 := by ring
  have theta_pow_le_scale_1 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 hc) hS.theta_pow_le_scale
    have h2 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) = Θ ^ 3 := by
      rw [← Real.rpow_natCast Θ 3000, ← Real.rpow_mul h_le_3767, ← Real.rpow_natCast Θ 3]
      norm_num
    rw [h3] at h2
    exact h2
  have hκ := h_le_3811.trans theta_pow_le_scale_1
  have h_loc_6781 : (N₁ : ℝ) * sc.T ^ 4 ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (Nat.cast_nonneg _)) hN₁
  have h_loc_11732 : N₁ ≤ N := by
    have : (N₁ : ℝ) ≤ N :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ pol_110)) h_loc_6781
    exact_mod_cast this
  have hsum := LogarithmicSetBounds.sum_scaled_lex_error_bound hT lie_103 (Nat.cast_nonneg N₁) h_loc_6781 hκ
  have hact : ∀ D : NormalizedWeightCoordinates κ m → ZMod N₁, Function.Bijective fun x : EquivariantDomainMap 𝓔 N => twist_equivariant_map x D :=
    fun D => ModularMeasure_10.twist_bijective 𝓔 D
  have h_loc_6163 : 0 ≤ (κ : ℝ) * (m + 1) * N₁ / N := by positivity
  have hτ := ModularMeasure_10.card_exceptional_coordinates_le (𝓔 := 𝓔) (N := N) (N₁ := N₁)
  have hh : Real.log (Fintype.piFinset fun _ : NormalizedWeightCoordinates κ m => ({-1, 0, 1} : Finset ℤ)).card ≤
      (κ : ℝ) * (m + 1) * Real.log 3 := by
    have h3 : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, h3, Nat.cast_pow, Real.log_pow]
    push_cast
    exact le_of_eq (by ring)
  have h_loc_5629 : ∀ i : ℕ, Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁))
      (weighted_observable_family (w := w) 1 fun a => restrict_initial_coordinates v i (domain_weight_vector 𝓔 N a))
      (weighted_observable_family 1 (id : (NormalizedWeightCoordinates κ m → ZMod N₁) → NormalizedWeightCoordinates κ m → ZMod N₁))
      (2 * int_to_lex_product ((κ : ℝ) * (m + 1) * N₁ / N) ((κ : ℝ) * (m + 1) * Real.log 3)) := by
    intro i
    refine ⟨hact, fun A X h_le_5470 => ?_⟩
    simp only [weighted_observable_identity, one_smul]
    refine ExtendedRiemannHypothesis_1.SignedPairingIdentities.PairingPermutations.finite_action_reindex hact (fun a => restrict_initial_coordinates v i (domain_weight_vector 𝓔 N a)) id
      (ModularMeasure_10.integral_weight_coordinates 𝓔 N)
      (fun e u x => x + restrict_initial_coordinates v i (fun α => ((e α).val : ℤ)) - restrict_initial_coordinates v i ((N : ℤ) • u))
      (fun e u x y hxy => by simpa using hxy) (fun a d => ?_) 0 _
      (fun a d => ModularMeasure_10.carry_mem_signed_digits h_loc_11732 a d) h_loc_6163 hτ hh A X h_le_5470
    simp only [ModularMeasure_10.translated_coordinates_eq_sub_carry, ExtendedRiemannHypothesis_1.SignedPairingIdentities.MatrixMeasure_11.restrict_initial_sub, ExtendedRiemannHypothesis_1.SignedPairingIdentities.MatrixMeasure_11.restrict_initial_add, id]
  have hright : SquareCornerBounds (Inv_100.differential_height_data_of_coordinates_2 (w := w) (m : ℝ≥0) : Inv_100 w (NormalizedWeightCoordinates κ m → ZMod N₁))
      (value_direct_sum_ge_log_card (fun _ => weighted_observable_family (w := w) 1 (id : (NormalizedWeightCoordinates κ m → ZMod N₁) → NormalizedWeightCoordinates κ m → ZMod N₁)) m) 0 := by
    intro X hX
    have h := square_corner_family_bounds (w := w) (Nat.zero_le m) (0 : ℤ)
      (fun (_ : NormalizedWeightCoordinates κ m → ZMod N₁) (_ : Unit × Fin (0 + 1)) => (0 : ℤ)) X hX
    simp only [Nat.not_lt_zero, ↓reduceIte] at h
    convert h using 2
    simp [Inv_100.differential_height_data_of_coordinates_2, square_corner_bounds_map, invariant_family_of_fiber, weighted_character]
  refine family_le_mono (square_corner_bounds_zero (shift_box_relation_comp hact m
    (t := fun i => weighted_observable_family (w := w) 1 fun a => restrict_initial_coordinates v i (domain_weight_vector 𝓔 N a))
    (y := fun _ => weighted_observable_family (w := w) 1 (id : (NormalizedWeightCoordinates κ m → ZMod N₁) → NormalizedWeightCoordinates κ m → ZMod N₁))
    (δ := fun _ => 2 * int_to_lex_product ((κ : ℝ) * (m + 1) * N₁ / N) ((κ : ℝ) * (m + 1) * Real.log 3))
    (fun i _ => h_loc_5629 i)) (square_corner_bounds_of_fiber m v _) hright) hsum

end ExtendedRiemannHypothesis_1.Filter.ResidueSums_1.ResidueClassMeasure_1

end
