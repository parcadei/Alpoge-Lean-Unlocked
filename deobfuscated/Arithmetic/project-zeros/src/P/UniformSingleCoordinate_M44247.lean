module

public import P.SmallRangeSequence_M22798
public import P.DistLeOfApproxMinimizers_M43750
public import P.FiniteUnionLeSum_M19182
public import P.FinsetSumMemCone_M52545

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}
  (R : EquivariantArithmeticFamily w sc c B)

namespace LocalResidueMeasures

theorem distance_sum_bound {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type} (u v : ι → X) :
    ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, List.map_cons, List.sum_cons]
    exact (Ari_102.MetricCone.dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

theorem bounded_family_comparison {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  exact distance_sum_bound u v _

theorem uniform_single_coordinate {Γ : Type} [Fintype Γ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) : siegel_uniformization_1 fun o (_ : Unit) => E o := by
  have h' := FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

theorem sum_unit_one_smul {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (x : X) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun _ : Unit => (1 : ℝ≥0) • x) = x := by
  rw [finset_sum_character_eq_single Finset.univ _ (Finset.mem_univ ()) fun i _ hi => absurd (Subsingleton.elim i ()) hi]
  exact one_smul _ _

theorem scale_parameter_lower_bounds (hc : 1 ≤ c) {m : ℕ} {a : galois_weight_type L} (ha : SublatticeShiftAndTailConditions w sc c B m a) :
    w.GeneratedFunctionAlgebra sc.ω ∧ w.extension_set_of_finset ≤ sc.T ∧ 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo ∧ 1 ≤ sc.lo := by
  obtain ⟨-, -, g, ⟨⟨⟨-, h_mem_1684⟩, -⟩, ⟨⟨-, -, h_loc_22088, hlo, -, -, -, -⟩, h_loc_22099, extension_size_le⟩⟩, -, -⟩ := ha
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have hc1 : (1 : ℝ) ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans hdc
  have h_le_4032 : w.extension_set_of_finset ≤ w.extension_set_of_finset ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have h_loc_6340 : w.extension_set_of_finset ≤ sc.T := h_le_4032.trans extension_size_le
  have h4 : 4 * w.extension_set_of_finset ≤ sc.T := by
    rcases le_or_gt w.extension_set_of_finset 25 with h | h
    · linarith
    · have h2 : w.extension_set_of_finset ^ 2 ≤ w.extension_set_of_finset ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
      nlinarith
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_loc_22088
  have h_loc_8098 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 (by linarith)
  have h_le_5813 : g.β * sc.T ≤ sc.lo :=
    (le_of_eq (pow_one _).symm).trans ((pow_le_pow_right₀ h_loc_8098 hc).trans hlo)
  have h_ne_zero_1056 : 0 < g.β := by linarith
  have h_le_2758 : sc.T ≤ sc.τ * sc.lo := by
    calc sc.T = g.β⁻¹ * (g.β * sc.T) := by field_simp
      _ ≤ sc.τ * sc.lo := mul_le_mul h_mem_1684 h_le_5813 (by linarith) sc.tau_pos.le
  exact ⟨h_loc_22099.2.1, h_loc_6340, by linarith, by linarith⟩

end LocalResidueMeasures

theorem uniform_coordinate_extension (hc : 1 ≤ c) {m q q' : ℕ} [NeZero q] [NeZero q'] {a : galois_weight_type L}
    (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q) (hq' : SmallRangeSequence w sc m q') {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    {X' : characteristic_locus → mem_of_coordinate_extension w.D q'} (hX : siegel_uniformization_1 X) (hX' : siegel_uniformization_1 X')
    (h : thi_100 (fun o => w.conjugate_integer_family 1 X o ≠ w.conjugate_integer_family 1 X' o) ≤ sc.τ / 2) :
    dist (R.pow_100 a q X) (R.pow_100 a q' X') ≤ 20 * sc.e := by
  classical
  obtain ⟨hIn, h_loc_6340, h_le_2358, h_le_1780⟩ := LocalResidueMeasures.scale_parameter_lower_bounds hc ha
  have hn : (RationalUltrascale.depth sc m).n = m := RationalUltrascale.depth_index ha.1 ha.2.1
  have hTν : (Fintype.card Unit : ℝ) ≤ sc.T := by
    simp only [Fintype.card_unit, Nat.cast_one]
    linarith [sc.hundred_le_thirtieth_power]
  have t1 := R.parameter_estimate m (fun _ : Unit => a) (fun _ => q) (fun _ => X) (fun _ => 1) hTν (fun _ => ha)
    (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)
  have t2 := R.parameter_estimate m (fun _ : Unit => a) (fun _ => q') (fun _ => X') (fun _ => 1) hTν (fun _ => ha)
    (fun _ => hq') (fun _ => hX') (fun _ => le_rfl)
  rw [LocalResidueMeasures.sum_unit_one_smul] at t1 t2
  have hτ := sc.tau_pos
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have exists_uniform_witt_lifts : ∀ P ∈ (RationalUltrascale.depth sc m).ω.S, ∃ E : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus →
      ZMod ((P : ℕ) ^ (RationalUltrascale.depth sc m).n),
      w.prime_power_approximation_1 P (RationalUltrascale.depth sc m).n ((RationalUltrascale.depth sc m).τ / 4) E (fun _ => w.conjugate_integer_family 1 X) := by
    intro P hP
    have hPs : P ∈ w.GermExpressionBound := hIn hP
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have h_mem_1528 : (0 : ℝ) ≤ sc.Y := (Nat.cast_nonneg _).trans h_loc_19448
    have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have ten_101 : (P : ℝ) ^ (RationalUltrascale.depth sc m).n ≤ sc.Y ^ m := by
      rw [hn]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_19448 m
    have h_le_4947 : (0 : ℝ) ≤ sc.Y ^ m := pow_nonneg h_mem_1528 m
    have h_loc_4191 : sc.Y ^ m * sc.lo ≤ q := hq.1
    have h_loc_3991 : (P : ℝ) ^ (RationalUltrascale.depth sc m).n ≤ q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right h_le_4947 h_le_1780
      linarith
    have hPQ : (P : ℕ) ^ (RationalUltrascale.depth sc m).n ≤ q := by exact_mod_cast h_loc_3991
    obtain ⟨E, h_loc_22855, h_le_6567⟩ := w.large_modulus_coordinate_estimate hPs (RationalUltrascale.depth sc m).n q hPQ (fun _ => le_rfl)
      (fun _ : Unit => X) (LocalResidueMeasures.uniform_single_coordinate hX)
    refine ⟨E, h_loc_22855, fun α τ' => (h_le_6567 α τ').trans ?_⟩
    show (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (RationalUltrascale.depth sc m).n : ℕ) : ℝ) / q ≤ sc.τ / 4
    push_cast
    rw [div_le_iff₀ tan_101]
    have e1 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ (RationalUltrascale.depth sc m).n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
      mul_le_mul_of_nonneg_left ten_101 has_matrix_derivative_at_ratio
    have e2 : (Fintype.card w.D : ℝ) * sc.Y ^ m ≤ sc.Y ^ m * (sc.τ * sc.lo) / 4 := by
      nlinarith [mul_le_mul_of_nonneg_left h_le_2358 h_le_4947]
    have spe_100 : sc.Y ^ m * (sc.τ * sc.lo) / 4 ≤ sc.τ / 4 * q := by
      have := mul_le_mul_of_nonneg_left h_loc_4191 (by linarith : (0 : ℝ) ≤ sc.τ / 4)
      nlinarith
    linarith
  have h_le_4700 : ∀ α : Unit, thi_100 (fun o => w.conjugate_integer_family 1 X o ≠ w.conjugate_integer_family 1 X' o) ≤ (RationalUltrascale.depth sc m).τ / 2 := by
    intro _
    show _ ≤ sc.τ / 2
    linarith
  exact com_125.Field.Quantitative_1.FlatUltrafilterModel.galois_approximation_condition.dist_le_of_approx_minimizers (w := w) (sc := RationalUltrascale.depth sc m) t1 t2 hIn h_loc_6340 h_le_4700 exists_uniform_witt_lifts

theorem twenty_mul_le_scaled_square (sc : RationalUltrascale) : 20 * sc.e ≤ sc.e * sc.T ^ 2 := by
  have hT := sc.hundred_le_thirtieth_power
  have he := sc.ramification_index_pos
  have h2 : (20 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 he.le]

theorem uniform_coordinate_extension_estimate {m q q' : ℕ} [NeZero q] [NeZero q'] {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a)
    (hq : SmallRangeSequence w sc m q) (hq' : SmallRangeSequence w sc m q') {X : characteristic_locus → mem_of_coordinate_extension w.D q} {X' : characteristic_locus → mem_of_coordinate_extension w.D q'} (hX : siegel_uniformization_1 X)
    (hX' : siegel_uniformization_1 X') (h : thi_100 (fun o => w.conjugate_integer_family 1 X o ≠ w.conjugate_integer_family 1 X' o) ≤ sc.τ / 2) :
    dist (R.pow_100 a q X) (R.pow_100 a q' X') ≤ sc.e * sc.T ^ 2 :=
  (R.uniform_coordinate_extension hc ha hq hq' hX hX' h).trans (twenty_mul_le_scaled_square sc)

theorem bounded_sum_family_estimate {ν : Type} [Fintype ν] {m : ℕ} {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a : ν → galois_weight_type L} (hc : 1 ≤ c) (hν : (Fintype.card ν : ℝ) ≤ sc.T) (ha : ∀ i, SublatticeShiftAndTailConditions w sc c B m (a i))
    (hq : ∀ i, SmallRangeSequence w sc m (q i)) (hq' : ∀ i, SmallRangeSequence w sc m (q' i)) {X : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q i)}
    {X' : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q' i)} (hX : ∀ i, siegel_uniformization_1 (X i)) (hX' : ∀ i, siegel_uniformization_1 (X' i))
    (h : ∀ i, thi_100 (fun o => w.conjugate_integer_family 1 (X i) o ≠ w.conjugate_integer_family 1 (X' i) o) ≤ sc.τ / 2) :
    dist (prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a i) (q i) (X i))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a i) (q' i) (X' i)) ≤ sc.e * sc.T ^ 2 := by
  have he := sc.ramification_index_pos
  have hT := sc.hundred_le_thirtieth_power
  calc _ ≤ ∑ i, dist (R.pow_100 (a i) (q i) (X i)) (R.pow_100 (a i) (q' i) (X' i)) := LocalResidueMeasures.bounded_family_comparison _ _ _
    _ ≤ ∑ _i : ν, 20 * sc.e :=
        Finset.sum_le_sum fun i _ => R.uniform_coordinate_extension hc (ha i) (hq i) (hq' i) (hX i) (hX' i) (h i)
    _ = (Fintype.card ν : ℝ) * (20 * sc.e) := by simp
    _ ≤ sc.T * (20 * sc.e) := mul_le_mul_of_nonneg_right hν (by linarith)
    _ ≤ sc.e * sc.T ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg he.le (by linarith : (0 : ℝ) ≤ sc.T)) (by linarith : (0 : ℝ) ≤ sc.T - 20)]

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
