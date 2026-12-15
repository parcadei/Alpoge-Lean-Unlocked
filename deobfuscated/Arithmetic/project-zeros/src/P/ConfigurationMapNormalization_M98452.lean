module

public import P.SmallRangeSequence_M22798
public import P.FiniteUnionLeSum_M19182
public import P.ExistsUniformWeightPowerBound_M89921

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticVolume_6
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}

theorem sum_character_unit {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (u : Unit → X) :
    prime_power_fiber_scaling_finset_sum Finset.univ u = u () := by
  simp only [prime_power_fiber_scaling_finset_sum, Finset.univ_unique, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, box_zero_eq_top]

theorem configuration_map_normalization {m : ℕ} {a : galois_weight_type L} (ha : SublatticeShiftAndTailConditions w sc c B m a) :
    w.extension_set_of_finset ≤ sc.T ∧ w.GeneratedFunctionAlgebra sc.ω ∧ (RationalUltrascale.depth sc m).n = m := by
  obtain ⟨h1, h2, g, hR, -, -⟩ := ha
  obtain ⟨-, -, h_loc_22099, extension_size_le⟩ := hR
  refine ⟨?_, h_loc_22099.generated_algebra_of_ideal_bounds, RationalUltrascale.depth_index h1 h2⟩
  rcases le_or_gt w.extension_set_of_finset 1 with h | h
  · linarith [sc.hundred_le_thirtieth_power]
  · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans extension_size_le

theorem depth_approximation_condition (R : EquivariantArithmeticFamily w sc c B) {m q : ℕ} [NeZero q] {a : galois_weight_type L} (ha : SublatticeShiftAndTailConditions w sc c B m a)
    (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    w.galois_approximation_condition (RationalUltrascale.depth sc m) (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) (fun _ => w.conjugate_integer_family 1 X) (R.pow_100 a q X) := by
  have h := R.parameter_estimate (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1)
    (by simp only [Fintype.card_unit, Nat.cast_one]; linarith [sc.hundred_le_thirtieth_power]) (fun _ => ha) (fun _ => hq)
    (fun _ => hX) (fun _ => le_rfl)
  rw [sum_character_unit] at h
  simpa only [one_smul] using h

theorem residue_value_ne_base {m q : ℕ} [NeZero q] {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q)
    {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ m), w.prime_power_approximation_1 P m (sc.τ / 4) E (fun _ => w.conjugate_integer_family 1 X) := by
  obtain ⟨h_loc_6340, hIn, -⟩ := configuration_map_normalization ha
  obtain ⟨-, -, g, ⟨⟨⟨-, h_mem_1684⟩, ⟨-, -, h_loc_22088, hlo, -⟩⟩, -, -, extension_size_le⟩, -, -⟩ := ha
  have hPs : P ∈ w.GermExpressionBound := hIn hP
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hT := sc.hundred_le_thirtieth_power
  have hτ := sc.tau_pos
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_le_5813 : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_mem_2083 (by omega)).trans hlo
  have hle_130 : 0 < sc.lo := by linarith
  have h_mem_1528 : 0 ≤ sc.Y := hP0.trans h_loc_19448
  have h_loc_542 : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 h_loc_19448 m
  have h_loc_3991 : ((P : ℕ) ^ m : ℕ) ≤ q := by
    have h1 : (P : ℝ) ^ m ≤ q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := by
        have h_le_1780 : 1 ≤ sc.lo := by linarith
        nlinarith [pow_nonneg h_mem_1528 m]
      linarith [hq.1]
    exact_mod_cast h1
  have hUX : siegel_uniformization_1 fun o (_ : Unit) => X o := by
    let e : mem_of_coordinate_extension w.D q ≃ (Unit → mem_of_coordinate_extension w.D q) :=
      { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl }
    exact Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hX e
  obtain ⟨E, h_loc_22855, h_loc_16582⟩ := w.large_modulus_coordinate_estimate (ν := Unit) hPs m (q := fun _ => q) q h_loc_3991 (fun _ => le_rfl)
    (fun _ => X) hUX
  refine ⟨E, h_loc_22855, fun α τ' => (h_loc_16582 α τ').trans ?_⟩
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have h_loc_2831 : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.extension_set_of_finset 25 with h | h
    · linarith
    · have h2 : w.extension_set_of_finset ^ 2 ≤ w.extension_set_of_finset ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_le_892 : sc.Y ^ m * sc.lo ≤ q := hq.1
  push_cast
  rw [div_le_iff₀ tan_101]
  have h_le_42 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right h_mem_1684 (by linarith : (0 : ℝ) ≤ g.β)
    rwa [inv_mul_cancel₀ (by linarith)] at this
  have hlo_102 : 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo := by
    have : sc.T ≤ sc.τ * (g.β * sc.T) := by nlinarith
    nlinarith
  have h_le_7649 : 0 ≤ sc.Y ^ m := pow_nonneg h_mem_1528 m
  calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
        mul_le_mul_of_nonneg_left h_loc_542 (by linarith)
    _ ≤ sc.τ / 4 * (sc.Y ^ m * sc.lo) := by nlinarith
    _ ≤ sc.τ / 4 * q := mul_le_mul_of_nonneg_left h_le_892 (by linarith)

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticVolume_6
