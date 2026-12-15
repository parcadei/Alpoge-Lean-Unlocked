import P.ExistsAdjoinCoeffsOfValuationCover_M09223
import P.CardCommonZerosLeOfNotDvd_M61888
import P.ExistsUniformRelationBounds_M72764
import P.ConstantH_M44363
import P.EncodingSizeBounds_M89925
import P.HermitianPairingEqTwiceNormSq_M04901
import P.UniversalPolynomialCoeffZero_M79082
import P.DefinableExistsOfReindexing_M11191
import P.ExistsAdjoinGeneratorSmulSq_M19009
import P.MemIffSupportWeightLe_M28137
import P.ExistsUniformTraceBound_M44118
import P.AevalMapSubring_M19582
import P.TruncateEqIffCoeffEq_M14500
import P.PairedRepresentationBounds_M04787
import P.LocalSqErrorCutoffEstimate_M31250
import P.FintypeProperty_M34217
import P.ConstantSizeC_M35199
import P.InitialTermMemWeightFiltration_M31552
import P.PolynomialSizeBounds_M20063
import P.Tower_M26075
import P.VanishingOfOppositeLinearForms_M23309
import P.ExponentGrowth_M14770
import P.PrimeIndexCountEqCard_M04007
import P.FilteredSpanBound_M60705
import P.PolynomialAtlasHypotheses_M38138
import P.AdBracketEigenvalueAdd_M17587
import P.IsTermGroupedCoefficients_M56307
import P.PolynomialDegreeHypothesisHolds_M34170
import P.TensorMapOfPureTensorFormula_M05968
import P.PrimitiveElementConstant_M44652
import P.PolynomialCoordinateEndomorphism_M93498
import P.TensorPowerHeightLe_M37527
import P.NumberFieldCoordinateConditions_M43051
import P.Bounded_M85888
import P.FgAdjoinAndIsTranscendenceBasis_M11848
import P.PadicInvNormLeOfDvd_M01568
import P.IdealNormConditionHolds_M91635
import P.DivisionParametersOfSqLt_M82907
import P.ExistsSmallPrincipalMultiple_M79669
import P.BlockIndex_M33352
import P.PrimeSubmoduleBound_M80970
import P.WeightSingle_M81211
import P.FgAdjoinAndIsTranscendenceBasis_M81492
import P.ExistsValuationAdaptedCoordinates_M05060
import P.MemBinaryPadicWeightFiltrationOfLe_M40448
import P.ExistsHomogeneousPair_M42316
import P.SubmoduleMulMono_M14841
import P.CubicSplittingSizeBounds_M19687
import P.ModularPrimeConditionHolds_M78325
import P.SixteenMulPowLe_M15264
import P.PrimeModularRelation_M28769
import P.FiniteResidueCriterion_M33051
import P.PrimeResidueClassTheorem_M68042
import P.PrimeModularRelation_M29501
import P.PrimeResidueConditionHolds_M00409
import P.LogarithmicBoundData_M65696
import P.TotalDegreeConstAndCoeffLe_M28530
import P.EtaleSolutionCombinedBound_M98778
import P.LiftMonoBounds_M40786
import P.MemSupMultiplesIff_M70776
import P.IntegralPolynomialTests_M18430
import P.PolynomialGrowthLePower_M06750

namespace w_arith.weighted_order_bound
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 ConstantTuple_1 ConstantTuple_1.PolynomialCoordinates_4
open ConstantTuple_1.Sized_1 (nonarchimedean_quartic_le polynomial_growth_le_power diagonal_degree_weight_le_pow)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}

theorem card_compatible_level_operators_le (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 1 ≤ a) :
    Fintype.card (CompatibleLevelOperators ι κ φ s) ≤ (2 * s + 3) * a := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.mul_le_mul_left s hφ, Nat.mul_le_mul_left s hι]

theorem card_relation_term_le (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 1 ≤ a)
    (hn : 0 < n) : Fintype.card (RelationTerm (summand_degree ι κ φ n s)) ≤ (2 * s + 3) * a * n := by
  have dep : ∀ l, summand_degree ι κ φ n s l ≤ n := fun l => by unfold summand_degree; split <;> omega
  have h := Fintype.card_le_of_injective
    (fun v : RelationTerm (summand_degree ι κ φ n s) => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (dep _)⟩ : Fin n))) (by
      rintro ⟨⟨l, i⟩, hi⟩ ⟨⟨l', j⟩, hj⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right n (card_compatible_level_operators_le hι hκ hφ ha))
end

theorem polynomial_complexity_le_pow {k s d n : ℕ} (hk : 1 ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound d n (polynomial_size_bound_5 k s) ≤ (2 * k + 2) ^ (n + (4 * s + 15) * n) := by
  have h₁ : (n - 1).factorial ≤ (2 * k + 2) ^ n :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
  have h₂ : n * d * polynomial_size_bound_5 k s ≤ (2 * k + 2) ^ (4 * s + 14) := by
    rw [polynomial_size_bound_eq k s hk]
    calc _ ≤ (2 * k + 2) * (2 * k + 2) * ((2 * k + 2) * (2 * k + 2) ^ (4 * s + 11)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
              (Nat.mul_le_mul (by omega) (polynomial_growth_le_power hk le_rfl))
      _ = _ := by rw [← pow_succ', mul_assoc, ← pow_succ', ← pow_succ']
  have h₃ : 2 * n * d * polynomial_size_bound_5 k s + 1 ≤ (2 * k + 2) ^ (4 * s + 15) := by
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 14) := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_right ((2 * k + 2) ^ (4 * s + 14)) (show 4 ≤ 2 * k + 2 by omega)
    rw [mul_assoc 2 n, mul_assoc 2, show 4 * s + 15 = 4 * s + 14 + 1 from rfl, pow_succ']
    omega
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₃ _)

theorem chart_bound_le_pow {k s d n a : ℕ} (hk : 1 ≤ k) (hd : d ≤ a) :
    chart_repr_eventually_eq_comp d n k s ≤ (2 * k + 2) ^ ((4 * s + 14) * 3 ^ (n * a)) := by
  have h₁ : chart_repr_eventually_eq_comp d n k s ≤ quadratic_update_recursive_bound (n * a) (polynomial_size_bound_5 k s) :=
      differential_extension_condition_holds.1 (n * d) (n * a) _ _ (Nat.mul_le_mul_left n hd) le_rfl
  have h₂ : 8 * polynomial_size_bound_5 k s + 8 ≤ (2 * k + 2) ^ (4 * s + 14) := by
    have hX := Nat.mul_le_mul_left k (polynomial_growth_le_power (s := s) hk le_rfl)
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 11) := Nat.one_le_pow _ _ (by omega)
    have h3 : 8 * k + 8 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 8 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2 + 16 * k) := by ring
      omega
    rw [polynomial_size_bound_eq k s hk, show 4 * s + 14 = 3 + (4 * s + 11) by ring, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h3)
    rw [add_mul, mul_assoc 8 k]
    omega
  rw [pow_mul]
  exact (h₁.trans (differential_extension_condition_holds.2 _ _)).trans (Nat.pow_le_pow_left h₂ _)

theorem log_chart_bound_le_pow {a k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ a) :
    Real.log ((chart_repr_eventually_eq_comp d n k s + 2) * (k + 1)) ≤ (((2 * k + 2) ^ (n * a + 4) : ℕ) : ℝ) := by
  have hg := chart_bound_le_pow (s := s) (n := n) hk hd
  have hG : (4 * s + 14) * 3 ^ (n * a) + 2 ≤ (2 * k + 2) ^ (n * a + 3) := by
    have h1 : 1 ≤ 3 ^ (n * a) := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 4 * s + 16 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 24 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2) := by ring
      omega
    calc _ ≤ 3 ^ (n * a) * (4 * s + 16) := by nlinarith
      _ ≤ (2 * k + 2) ^ (n * a) * (2 * k + 2) ^ 3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) h3
      _ = _ := (pow_add _ _ _).symm
  generalize (4 * s + 14) * 3 ^ (n * a) = G at hg hG
  have h₁ : (chart_repr_eventually_eq_comp d n k s + 2) * (k + 1) ≤ (2 * k + 2) ^ (G + 2) := by
    have h1 : 1 ≤ (2 * k + 2) ^ G := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_left ((2 * k + 2) ^ G) (show 4 ≤ 2 * k + 2 by omega)
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₂ : ((chart_repr_eventually_eq_comp d n k s : ℝ) + 2) * (k + 1) ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (G + 2) := by
    exact_mod_cast h₁
  have h₃ : Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
  refine (Real.log_le_log (by positivity) h₂).trans ?_
  rw [Real.log_pow, show n * a + 4 = n * a + 3 + 1 from rfl, pow_succ, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 hG) h₃ (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem level_operator_size_bound [Pol_100] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k E : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 1 ≤ a)
    (hak : a ≤ k)
    (form_nonneg_of_mem : 0 < n) (hn : n ≤ k) (hs : s ≤ k) (hR : Pol_100.sz k = (2 * k + 2) ^ E)
    (hE : (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2) ≤ E)
    (h_le_8100 : max_101 ι n s k ≤ MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound (Fintype.card ι) n (polynomial_size_bound_5 k s)) :
        CountingScaleBounds ι κ φ n s k := by
  have hk : 1 ≤ k := ha.trans hak
  have q := nonarchimedean_quartic_le k
  have hX := polynomial_growth_le_power (s := s) hk le_rfl
  have hg := h_le_8100.trans (polynomial_complexity_le_pow hk (hι.trans hak) hn)
  have hw : s + ((n + (4 * s + 15) * n + 1) * a + 2) + n * a + 18 + 4 * s ≤ E := by
    have h₁ : a ≤ n * a := Nat.le_mul_of_pos_left a form_nonneg_of_mem
    have h₂ : (4 * s + 14) * ((2 * s + 3) * a * n) = (n + (4 * s + 15) * n) * a + 2 * (n * a) +
      (8 * s ^ 2 + 36 * s + 24) * (n * a) := by ring
    rw [add_mul _ 1]
    omega
  have he : 4 * (s + 1) + (4 * s + 11) + (4 * s + 11 + 1) * ((2 * s + 3) * a * n) < E := by
    have := Nat.mul_le_mul_right ((2 * s + 3) * a * n) (show 4 * s + 11 + 1 ≤ 4 * s + 14 by omega)
    omega
  clear hE h_le_8100
  generalize n + (4 * s + 15) * n = G at hg hw
  have h_le_2568 : G + 1 ≤ (G + 1) * a := Nat.le_mul_of_pos_right _ ha
  have up : ∀ {e : ℕ}, e ≤ E → (2 * k + 2) ^ e ≤ Pol_100.sz k := fun h =>
    hR ▸ Nat.pow_le_pow_right (by omega) h
  have one : ∀ e : ℕ, 1 ≤ (2 * k + 2) ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have four : ∀ e : ℕ, 4 * (2 * k + 2) ^ e ≤ (2 * k + 2) ^ (e + 1) := fun e => by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hg1 : max_101 ι n s k + 1 ≤ (2 * k + 2) ^ (G + 1) := by
    have := four G
    have := one G
    omega
  have h_lt_565 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le two_pos (two_le_growth_factor k s hk))
  have h_loc_7209 := (Nat.mul_le_mul_left 4 hX).trans (four _)
  refine ⟨hs, transform_pos k s hk, ?_, ?_, ?_, ?_, ?_⟩
  · have hB : (1 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 * k + 2 by omega)
    have hB0 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := one_pos.trans hB
    have hθ : 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) ≤ period_point_functional k s / 2 := by
      rw [complexity_factor_eq_reciprocal k s hk, div_div]
      refine one_div_le_one_div_of_le (mul_pos h_lt_565 two_pos) ?_
      have h4 : (4 : ℝ) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤
          ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) := by exact_mod_cast h_loc_7209
      linarith
    have hc := Nat.mul_le_mul_left (4 * s + 11 + 1) (card_relation_term_le (s := s) hι hκ hφ ha form_nonneg_of_mem)
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hθ _)
    rw [hR, Nat.cast_pow, div_pow, one_pow, ← pow_mul,
        div_lt_div_iff₀ (pow_pos hB0 _) (pow_pos hB0 _), one_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (diagonal_degree_weight_le_pow hk le_rfl) (pow_pos hB0 _).le) ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hB (by omega)
  · rw [complexity_factor_eq_reciprocal k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ h_lt_565]
    have h3 : 3 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ Pol_100.sz k :=
      (Nat.mul_le_mul_right _ (by norm_num)).trans (h_loc_7209.trans (up (by omega)))
    exact_mod_cast h3
  · exact lt_of_lt_of_le (by omega) (hg1.trans (up (by omega)))
  · have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have exh_100 := log_chart_bound_le_pow           (n := n) hk hs hι
    have heq : assemble_modular_levels k / k * (Pol_100.sz k : ℝ) = (Pol_100.sz k : ℝ) / (12 * (k : ℝ) ^ 3) := by
      unfold assemble_modular_levels; field_simp
    have h₁ : (k + 1) * (2 * k + 2)   ^ (n * a + 4) ≤ (2 * k + 2) ^ (n * a + 4 + 1) := by
      rw [pow_succ' _ (n * a + 4)]
      exact Nat.mul_le_mul_right _    (by omega)
    have h₂ : ((k + 1) * (2 * k +     2) ^ (n * a + 4) + 2) * (12 * k ^ 3) ≤ Pol_100.sz k := by
      have h4 := four (n * a + 4 +    1)
      have h1 := one (n * a + 4 +     1)
      refine le_trans ?_ (up (e :=    n * a + 4 + 1 + 1 + 4) (by omega))
      rw [pow_add _ (n * a + 4 + 1    + 1)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h₃ : (((k : ℝ) + 1) * (((2   * k + 2) ^ (n * a + 4) : ℕ) : ℝ) + 2) * (12 * (k : ℝ) ^ 3) ≤
        Pol_100.sz k := by
      exact_mod_cast h₂
    rw [heq, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₃
    gcongr
  · have h₁ : (k + 2) ^ s ≤ (2 * k + 2) ^ s := Nat.pow_le_pow_left (by omega) _
    have h₂ : (max_101 ι n s k + 1) ^ Fintype.card ι ≤ (2 * k + 2) ^ ((G + 1) * a) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hg1 _).trans (Nat.pow_le_pow_right (one _) hι)
    have h₃ := four ((G + 1) * a)
    have h₄ := four ((G + 1) * a + 1)
    have h₅ := one ((G + 1) * a)
    refine le_trans ?_ (up (e := s + ((G + 1) * a + 2)) (by omega))
    rw [pow_add _ s]
    exact Nat.mul_le_mul h₁ (le_trans (by omega) h₄)

@[reducible] def specialization_degree_bound (a s n : ℕ) : Pol_100 where
  sz := log_card_bound a s n
  exi_138 k := by
    have h : (2 * k + 2) ^ 8 ≤ log_card_bound a s n k := Nat.pow_le_pow_right (by omega) (by omega)
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 :=
        (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  eq_zero_of_grid_vanishing d n M := min (MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound d n M) (fueter_polya_parameter_bound d n M)
  uniform_power_bound _ _ _ := min_le_right _ _

end w_arith.weighted_order_bound
