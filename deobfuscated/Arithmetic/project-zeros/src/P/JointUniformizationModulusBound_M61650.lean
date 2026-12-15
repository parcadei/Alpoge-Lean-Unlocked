module

public import P.SmallRangeSequence_M22798
public import P.GeneratedAlgebraFamilyComparison_M71056
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.GaloisWeightPairComparison_M77683
public import P.UniformResiduePair_M44242
public import P.ExistsUniformDifferentialPointBound_M81086

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}
  (R : EquivariantArithmeticFamily w sc c B)

theorem joint_uniformization_modulus_bound {m q q' q'' : ℕ} [NeZero q] [NeZero q'] [NeZero q''] {a a' : galois_weight_type L}
    (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (ha' : SublatticeShiftAndTailConditions w sc c B m a') (hle : ∀ τ k μ, a τ k μ ≤ a' τ k μ)
    (hq : SmallRangeSequence w sc m q) (hq' : SmallRangeSequence w sc m q') (hq'' : SmallRangeSequence w sc m q'') {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    {Y : characteristic_locus → mem_of_coordinate_extension w.D q'} {X' : characteristic_locus → mem_of_coordinate_extension w.D q''} (hXY : siegel_uniformization_1 (exi_114 X Y)) (hX' : siegel_uniformization_1 X') (s : 𝓞 L)
    (hs : s = 1 ∨ s = -1) (h : thi_100 (fun o => w.conjugate_integer_family 1 X' o ≠ w.conjugate_integer_family 1 X o + s * w.conjugate_integer_family 1 Y o) ≤ sc.τ / 8) :
    dist (R.pow_100 a q'' X' ⊞₂ R.pow_100 a' q' Y) (R.pow_100 a q X ⊞₂ R.pow_100 a' q' Y) ≤ sc.e * sc.T ^ 2 := by
  classical
  obtain ⟨hm1, hmn, g, h_loc_2028, h_le_7586, hon⟩ := ha
  have ha₀ : SublatticeShiftAndTailConditions w sc c B m a := ⟨hm1, hmn, g, h_loc_2028, h_le_7586, hon⟩
  obtain ⟨-, -, g', -, -, h_loc_11025⟩ := id ha'
  obtain ⟨hX, hY, -⟩ := uniform_pair_iff.1 hXY
  have h_loc_184 : (RationalUltrascale.depth sc m).n = m := RationalUltrascale.depth_index hm1 hmn
  have hx := FiniteFieldMeasures.galois_weight_pair_comparison R ha₀ ha' hq'' hq' hX' hY
  have hx' := FiniteFieldMeasures.galois_weight_pair_comparison R ha₀ ha' hq hq' hX hY
  obtain ⟨⟨⟨-, h_mem_1684⟩, -, -, h_loc_22088, h_le_6179, -⟩, -, h_loc_5707, extension_size_le⟩ := h_loc_2028
  have combine_arithmetic_bounds : w.GeneratedFunctionAlgebra sc.ω := com_125.Field.Quantitative_1.FlatUltrafilterModel.parameter_size_condition.generated_algebra_of_ideal_bounds w h_loc_5707
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have h_le_6417 : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have h_ne_85 : 1 ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans h_le_6417
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_lt_1085 : w.extension_set_of_finset ≤ sc.T := (le_self_pow₀ h_ne_85 (by norm_num : (10 : ℕ) ≠ 0)).trans extension_size_le
  have h32 : 32 * w.extension_set_of_finset ≤ sc.T := by
    rcases le_or_gt w.extension_set_of_finset 2 with h2 | h2
    · linarith
    · have h_loc_102 : (2 : ℝ) ^ 9 ≤ w.extension_set_of_finset ^ 9 := pow_le_pow_left₀ (by norm_num) h2.le 9
      have hlo_156 : w.extension_set_of_finset ^ 10 = w.extension_set_of_finset * w.extension_set_of_finset ^ 9 := by ring
      nlinarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : sc.T ≤ g.β := (le_self_pow₀ pol_110 hc0).trans h_loc_22088
  have h_ne_zero_1056 : 0 < g.β := by linarith
  have h_loc_8098 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_loc_8098 hc0).trans h_le_6179
  have h_le_1780 : 1 ≤ sc.lo := h_loc_8098.trans hlo
  have hτ : 0 < sc.τ := sc.tau_pos
  have h_loc_15369 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right h_mem_1684 h_ne_zero_1056.le
    rwa [inv_mul_cancel₀ h_ne_zero_1056.ne'] at this
  have h_loc_14929 : (Fintype.card w.D : ℝ) ≤ sc.τ / 32 * sc.lo := by
    have e1 : sc.τ * (g.β * sc.T) ≤ sc.τ * sc.lo := mul_le_mul_of_nonneg_left hlo hτ.le
    have e2 : sc.τ * g.β * (32 * w.extension_set_of_finset) ≤ sc.τ * g.β * sc.T :=
      mul_le_mul_of_nonneg_left h32 (by positivity)
    have spe_100 : w.extension_set_of_finset ≤ sc.τ * g.β * w.extension_set_of_finset := le_mul_of_one_le_left (by linarith) h_loc_15369
    linarith
  have h_loc_20694 : Loc (fun _ : characteristic_locus => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have h_ne_zero_173 : H (fun _ : characteristic_locus => ()) ≤ (RationalUltrascale.depth sc m).T ^ 2 := by
    have : H (fun _ : characteristic_locus => ()) = 0 := by simp [H, thi_100]
    rw [this]
    positivity
  have key := generated_algebra_family_comparison (sd := RationalUltrascale.depth sc m) h_lt_1085 combine_arithmetic_bounds hx hx' h_loc_20694 h_loc_20694 h_ne_zero_173 h_ne_zero_173
    (s := 0) (s' := 0) zero_le_one zero_le_one (η := 0) ?_
  · simp only [MetricCone.nnreal_zero_smul, MetricCone.box_zero_eq_top] at key
    calc _ ≤ 0 + (RationalUltrascale.depth sc m).e * (RationalUltrascale.depth sc m).T ^ 2 := key
      _ = sc.e * sc.T ^ 2 := by rw [zero_add]; rfl
  intro P hP
  have hSp : P ∈ w.GermExpressionBound := combine_arithmetic_bounds hP
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have h_mem_1528 : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans h_loc_19448
  have h_loc_542 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_19448 m
  have h_le_7649 : 0 ≤ sc.Y ^ m := pow_nonneg h_mem_1528 m
  have hQ : sc.Y ^ m * sc.lo ≤ min (q : ℝ) (q' : ℝ) := le_min hq.1 hq'.1
  have h_lt_421 : (0 : ℝ) < ((min q q' : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_min (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.pos_of_ne_zero (NeZero.ne q')))
  have hPQ : (P : ℕ) ^ (RationalUltrascale.depth sc m).n ≤ min q q' := by
    rw [h_loc_184]
    have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ ((min q q' : ℕ) : ℝ) := by
      push_cast
      calc ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := h_loc_542
        _ ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right h_le_7649 h_le_1780
        _ ≤ _ := hQ
    exact_mod_cast this
  have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (RationalUltrascale.depth sc m).n : ℕ) : ℝ) / ((min q q' : ℕ) : ℝ) ≤
      sc.τ / 32 := by
    rw [div_le_iff₀ h_lt_421, h_loc_184]
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
          mul_le_mul_of_nonneg_left h_loc_542 (by positivity)
      _ ≤ sc.τ / 32 * sc.lo * sc.Y ^ m := mul_le_mul_of_nonneg_right h_loc_14929 h_le_7649
      _ = sc.τ / 32 * (sc.Y ^ m * sc.lo) := by ring
      _ ≤ sc.τ / 32 * min (q : ℝ) (q' : ℝ) := mul_le_mul_of_nonneg_left hQ (by positivity)
  obtain ⟨E', hle_121⟩ := ArithmeticOrbitMeasure.uniform_residue_pair w hSp (RationalUltrascale.depth sc m).n (min q q') hPQ
    (min_le_left _ _) (min_le_right _ _) hXY
  have hE := ArithmeticOrbitMeasure.signed_witt_relation w hSp hle_121 s hs h
  have hA : ∀ i : Fin 2 × (L ≃ₐ[ℚ] L), nonnegative_function_family_bound (RationalUltrascale.depth sc m).n (![a, a'] i.1 i.2) := by
    rintro ⟨i, τ⟩
    rw [h_loc_184]
    fin_cases i
    · simpa using (hon τ).1
    · simpa using (h_loc_11025 τ).1
  have hle' : ∀ τ k μ, ![a, a'] (0 : Fin 2) τ k μ ≤ ![a, a'] (1 : Fin 2) τ k μ := by
    intro τ k μ
    simpa using hle τ k μ
  refine ⟨EquivariantReduction.galois_binary_residue_family (w.pow_100 P (RationalUltrascale.depth sc m).n s) E', E',
    ⟨hE.1, fun α τ => (hE.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩,
    ⟨hle_121.1, fun α τ => (hle_121.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩, ?_⟩
  have hcone := EquivariantReduction.monotone_coordinate_error_bound w hSp hA hle' hle_121 (w.pow_100 P (RationalUltrascale.depth sc m).n s)
  simp only [hcone, dist_self, le_refl]

theorem galois_weight_modulus_comparison {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' q'' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)] {a a' : ν → galois_weight_type L}
    (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, SublatticeShiftAndTailConditions w sc c B m (a i)) (ha' : ∀ i, SublatticeShiftAndTailConditions w sc c B m (a' i))
    (hle : ∀ i τ k μ, a i τ k μ ≤ a' i τ k μ) (hq : ∀ i, SmallRangeSequence w sc m (q i)) (hq' : ∀ i, SmallRangeSequence w sc m (q' i))
    (hq'' : ∀ i, SmallRangeSequence w sc m (q'' i)) {X : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q i)} {Y : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q' i)}
    {X' : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q'' i)} (hXY : siegel_uniformization_1 (exi_114 (fun o i => X i o) (fun o i => Y i o)))
    (h_arg_8330 : siegel_uniformization_1 (exi_114 (fun o i => X' i o) (fun o i => Y i o))) (s : ν → 𝓞 L) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : ∀ i, thi_100 (fun o => w.conjugate_integer_family 1 (X' i) o ≠ w.conjugate_integer_family 1 (X i) o + s i * w.conjugate_integer_family 1 (Y i) o) ≤ sc.τ / 8) :
    dist ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a i) (q'' i) (X' i)) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a' i) (q' i) (Y i))
      ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a i) (q i) (X i)) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a' i) (q' i) (Y i)) ≤
      sc.e * sc.T ^ 2 := by
  exact FieldVolumeForm.galois_weight_modulus_comparison R hν hc ha ha' hle hq hq' hq'' hXY h_arg_8330 s hs h

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
