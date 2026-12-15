module

public import P.AlgebraicIndependentOfAdjoinEqTop_M41141
public import P.DistLeOfObservableFamilyClose_M80661
import P.BoundedThetaMeasureWitness_M80052
import P.UniformizationRowSum_M01645
import P.ConeOfNonnegativeFamily_M90789
public import P.ExistsQuarticDuplicationMatrix_M98154
public import P.FamilyBoundSmulOfLe_M42432
public import P.IntegrableBoundedNnreal_M43049
public import P.HomCongruenceOfTraceNondegenerate_M21123

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.IsSaturated_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

theorem nonnegative_family_bound_sup {n : ℕ} (s : Finset ℕ) (g : ℕ → ℕ → ℝ → ℝ≥0) (hg : ∀ k ∈ s, com_125.nonnegative_function_family_bound n (g k)) :
    com_125.nonnegative_function_family_bound n (fun j μ => s.sup fun k => g k j μ) := by
  classical
  refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
  · have e : (fun μ => s.sup fun k => g k j μ) = s.sup (fun k => g k j) := by
      funext μ
      exact (Finset.sup_apply s (fun k => g k j) μ).symm
    show Measurable (fun μ => s.sup fun k => g k j μ)
    rw [e]
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      simp only [Finset.sup_empty]
      exact measurable_const
    · rw [← Finset.sup'_eq_sup hs]
      exact Finset.measurable_sup' hs fun k hk => (hg k hk).1 j
  · let B : ℕ → ℝ≥0 := fun k => if h : k ∈ s then (hg k h).2.1.choose else 0
    refine ⟨s.sup B, fun j μ => Finset.sup_le fun k hk => ?_⟩
    have hB : g k j μ ≤ B k := by
      simp only [B, dif_pos hk]
      exact (hg k hk).2.1.choose_spec j μ
    exact hB.trans (Finset.le_sup hk)
  · exact Finset.sup_mono_fun fun k hk => (hg k hk).2.2.1 j μ
  · show (fun μ => s.sup fun k => g k j μ) = 0
    funext μ
    refine le_antisymm (Finset.sup_le fun k hk => ?_) zero_le
    rw [(hg k hk).2.2.2 j hj]

theorem sign_order_of_measurable_depth (hf : SupportedCountingFunction p n ϖ f) : sign_order_condition_1 n (CoordinateComplexityBounds r m k f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if (i : ℕ) + j < t then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · unfold CoordinateComplexityBounds
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold CoordinateComplexityBounds
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold CoordinateComplexityBounds
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem coordinate_complexity_prime_sign : prime_sign_condition p (CoordinateComplexityBounds r m k f) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · unfold CoordinateComplexityBounds
    simp only [Fin.val_succ, Fin.coe_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · unfold CoordinateComplexityBounds
    simp only [Fin.val_succ, Fin.coe_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact le_rfl

theorem sign_order_condition_restrict {a : SignOrderData m} (ha : sign_order_condition_1 n a) : sign_order_condition_1 n (finite_relation_data_of_height_bound r k a) := by
  intro i
  by_cases h : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m
  · have e : finite_relation_data_of_height_bound r k a i = a ⟨(i : ℕ) - k, by omega⟩ := by
      funext j μ
      simp only [finite_relation_data_of_height_bound, dif_pos h]
    rw [e]
    exact ha _
  · have e : finite_relation_data_of_height_bound r k a i = fun _ _ => 0 := by
      funext j μ
      simp only [finite_relation_data_of_height_bound, dif_neg h]
    rw [e]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem sign_order_partial_columns (hf : SupportedCountingFunction p n ϖ f) : sign_order_condition_1 n (sign_order_data_sup_range r k f) := by
  intro i
  exact nonnegative_family_bound_sup (Finset.range (k + 1)) (fun k' => finite_relation_data_of_height_bound r k' (CoordinateComplexityBounds r (r - k') k' f) i)
    fun k' _ => sign_order_condition_restrict (sign_order_of_measurable_depth hf) i

theorem weighted_column_sign_order (hf : SupportedCountingFunction p n ϖ f) : sign_order_condition_1 n (WeightedColumnData r f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((6 * r : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if j < t then ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - t) : ℕ) : ℝ≥0) else 0)).comp
        hf.measurable
  · unfold WeightedColumnData
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold WeightedColumnData
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold WeightedColumnData
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem coordinate_order_distance_bound (hW : com_125.pri_102) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : SupportedCountingFunction p n ϖ f)
    (uniform_intermediate_valuation_condition_1 : m + k = r) {Z : characteristic_locus → Fin (m + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) :
    sign_order_distance p n (CoordinateComplexityBounds r m k f) (CoordinateComplexityBounds r m k f) ≤ matrix_family_bilinear_form (exists_congruent_factor S n ϖ m k f Z) (theta_signed_value S n (CoordinateComplexityBounds r m k f) Z 0) :=
  PrimeDensity_8.coordinate_order_distance_bound S hW hp hn hϖ hf uniform_intermediate_valuation_condition_1 int_109

theorem congruent_factor_pairing (hW : com_125.pri_102) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : SupportedCountingFunction p n ϖ f)
    {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) :
    matrix_family_bilinear_form (exists_congruent_factor S n ϖ r 0 f Z) (witt_lift_matrix_condition W Z) = 5 * r * (r + 1) * com_125.Cone.paired_integrals_eq_diagonal p n (algebraic_independent_of_adjoin_eq_top f) :=
  MeasurablePrimeCones.congruent_factor_pairing S hW hp hn hϖ hf int_109

theorem congruent_factor_equiv (hW : com_125.pri_102) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : SupportedCountingFunction p n ϖ f) :
    Eqv (exists_congruent_factor S n ϖ m k f) :=
  MeasurablePrimeCones.congruent_factor_equiv S hW hp hn hϖ hf

theorem congruent_factor_bound (hW : com_125.pri_102) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : SupportedCountingFunction p n ϖ f) :
    observable_family_close 0 (exists_congruent_factor S n ϖ r 0 f) fun Z => ((10 * r : ℕ) : ℝ≥0) • witt_lift_matrix_condition W Z :=
  MeasurablePrimeCones.congruent_factor_bound S hW hp hn hϖ hf

theorem singleton_filtration_diagonal_pairing (hf : SupportedCountingFunction p n ϖ f) : sign_weight p n (WeightedColumnData r f) = 5 * r * (r + 1) * com_125.Cone.paired_integrals_eq_diagonal p n (algebraic_independent_of_adjoin_eq_top f) :=
  IntegrableIndex.singleton_filtration_diagonal_pairing hf

theorem partial_columns_eq_weighted_columns (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) : sign_order_data_sup_range r r f i j μ = WeightedColumnData r f i j μ := by
  have hi := i.isLt
  have key : ∀ k' ∈ Finset.range (r + 1), finite_relation_data_of_height_bound r k' (CoordinateComplexityBounds r (r - k') k' f) i j μ =
      if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then ((5 * r - k' + (r - (i : ℕ) - j) : ℕ) : ℝ≥0) else 0 := by
    intro k' hk'
    rw [Finset.mem_range] at hk'
    unfold finite_relation_data_of_height_bound CoordinateComplexityBounds
    by_cases h1 : k' ≤ (i : ℕ)
    · rw [dif_pos ⟨h1, by omega⟩]
      simp only [h1, true_and, Fin.val_mk]
      split_ifs with h2
      · norm_cast
        omega
      · rfl
    · rw [dif_neg (by omega)]
      simp [h1]
  unfold sign_order_data_sup_range
  rw [Finset.sup_congr rfl key]
  by_cases hj : j < f μ
  · apply le_antisymm
    · apply Finset.sup_le
      intro k' _
      split_ifs with h
      · unfold WeightedColumnData
        rw [if_pos hj]
        exact_mod_cast (by omega)
      · exact zero_le
    · have hmem : (i : ℕ) + j + 1 - f μ ∈ Finset.range (r + 1) := by
        rw [Finset.mem_range]; omega
      refine le_trans ?_ (Finset.le_sup (f := fun k' => if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then
        ((5 * r - k' + (r - (i : ℕ) - j) : ℕ) : ℝ≥0) else 0) hmem)
      rw [if_pos ⟨by omega, by omega⟩]
      unfold WeightedColumnData
      rw [if_pos hj]
      exact_mod_cast (by omega)
  · unfold WeightedColumnData
    rw [if_neg hj]
    exact le_antisymm (Finset.sup_le fun k' _ => by rw [if_neg (by omega)]) zero_le

theorem exists_measurable_coefficients (hf : SupportedCountingFunction p n ϖ f) {k : ℕ} (hk : k < r) :
    ∃ c : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, Measurable (c i)) ∧
      (∀ i j, ∀ μ ∈ ima_100 p, finite_relation_data_of_height_bound r (k + 1) (CoordinateComplexityBounds r (r - (k + 1)) (k + 1) f) i j μ - c i μ ≤
        sign_order_data_sup_range r k f i j μ - c i μ) ∧
      ∀ i j, ∀ μ ∈ ima_100 p, min (sign_order_data_sup_range r k f i j μ) (c i μ) ≤
        min (finite_relation_data_of_height_bound r (k + 1) (CoordinateComplexityBounds r (r - (k + 1)) (k + 1) f) i j μ) (c i μ) :=
  LocalIndexEstimate.exists_measurable_coefficients hf hk

end ExtendedRiemannHypothesis_1.IsSaturated_1
