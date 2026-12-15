import P.ExistsAdjoinCoeffsOfValuationCover_M09223
import P.ExistsPeriodEndomorphism_M51728

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.weighted_order_bound
open Ari_102 Ari_102.number_field_zeta_condition MvPolynomial E E.RationalUltrascale
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

open ConstantFamily_1 in
theorem exists_bounded_rational_ultrascale {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n b k : ℕ) (eva_108 : Nonempty ι)
    (h_linIndep_45 : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι * n ≤ b) (hk : 1 ≤ k) :
    ∃ s : Pri_101.RationalUltrascale, s.A ≤ comparisonConstant_1 b n k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ comparisonConstant_1 b n k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (ζ : IndependentSum W n) (σ : ℝ)
      (E : G.NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      Pri_101.BlockNormalForm ζ (σ ^ 2) → PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => E α ω) → comparisonConstant_1 b n k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ comparisonConstant_1 b n k * G.weighted_residue_sum s ζ E σ ∧ ∀ x x' : Pri_101.BoundedLatticePairs (SevenIndexConstraint ι V), x.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) →
        x'.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) → matrix_list_prod_bound x + matrix_list_prod_bound x' ≤ k →
        |Con_101.rel (G.residue_weighted_subobject s ζ E σ y x) (G.residue_weighted_subobject s ζ E σ y x') - G.weighted_residue_sum s ζ E σ * bounded_complexity_of_uniform_implication p dep (s.N * σ) y x x'| ≤
          1 / k * G.weighted_residue_sum s ζ E σ := by
  have h_loc_10521 : finite_measure_condition_29 := finite_criterion_of_measure_conditions finite_measure_condition_holds_2 finsupp_integral_comparison finite_set_integral_bound finite_set_probability_estimate finite_set_measure_bound_3 finite_set_measure_comparison finsupp_measure_estimate finsupp_measure_bound finsupp_measure_identity finite_measure_submodule_bound finite_measure_submodule_estimate_1 finite_measure_submodule_estimate
  have hnum : pairing_and_fueter_polya_error_bounds := local_measure_bound_holds extension_size_bound
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := eva_108
    exact le_trans (h_linIndep_45 l).1 (h_linIndep_45 l).2
  haveI : Nonempty (Pri_101.PolynomialElimination_2.RelationTerm dep) := by
    obtain ⟨l⟩ := eva_108
    exact ⟨⟨(l, 0), (h_linIndep_45 l).1⟩⟩
  have hb1 : 1 ≤ o097893 dep := Fintype.card_pos
  have h_loc_1268 : o097893 dep ≤ b := by
    have h := Fintype.card_le_of_injective
      (fun β : Pri_101.PolynomialElimination_2.RelationTerm dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h_linIndep_45 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    exact h.trans hι
  have h_loc_11950 : ∀ β : Pri_101.PolynomialElimination_2.RelationTerm dep, Pri_101.prime_power_bound_condition.transform_germ_unique dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (h_linIndep_45 β.1.1).2
  obtain ⟨hε0, congruent_one_pow, h_arg_6581, h_le_8309⟩ := extension_size_bound.2 (o097893 dep) k hk
  obtain ⟨analytic_geometry, -⟩ := extension_size_bound.1 (o097893 dep) hb1
  obtain ⟨-, hN, hAF, h_loc_12629, h_loc_48⟩ := hnum (o097893 dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ pairing_error_bound (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k) := (hnum (o097893 dep) n k hb1 hn1 hk).1
  obtain ⟨hA, wed_100, par⟩ := finite_measure_condition_holds_4 (Pri_101.PolynomialElimination_2.RelationTerm dep) (Pri_101.prime_power_bound_condition.transform_germ_unique dep) n
    (packing_coefficient_bound_1 (o097893 dep) k) hε0 h_arg_6581 hn1 h_loc_11950
  have core := finite_prime_measure_bound G.prime_residue_principles dep n k eva_108 h_linIndep_45 hk (pairing_bound_1 (o097893 dep)) (packing_coefficient_bound_1 (o097893 dep) k) hε0 analytic_geometry (h_loc_10521 dep) congruent_one_pow h_arg_6581 h_le_8309
    (pairing_error_bound (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k)) (error_scale (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k))
    (fueter_polya_error_1 (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k)) (fueter_polya_error_2 (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k)) hA wed_100 par
  have hmono : (comparisonConstant_1 (o097893 dep) n k : ℝ) ≤ comparisonConstant_1 b n k := by
    exact_mod_cast prime_measure_criterion _ _ _ _ _ _ h_loc_1268 le_rfl le_rfl
  refine ⟨⟨pairing_error_bound (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k), packing_coefficient_bound_1 (o097893 dep) k, hA, hε0⟩, hAF.trans hmono, congruent_one_pow, ?_, ?_, ?_⟩
  · show packing_coefficient_bound_1 (o097893 dep) k / pairing_error_bound (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (comparisonConstant_1 b n k : ℝ) * (packing_coefficient_bound_1 (o097893 dep) k / pairing_error_bound (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (h_loc_48.trans hmono).trans hσ
    obtain ⟨hl, h_le_1890⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, h_le_1890⟩
    calc (1 : ℝ) ≤ comparisonConstant_1 (o097893 dep) n k * (fueter_polya_error_1 (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k) / 2) := h_loc_12629
      _ ≤ comparisonConstant_1 b n k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

open PrimeListAlgorithms in
theorem finite_log_bound_holds_2 : finite_log_bound_2 := by
  intro hL T b hT hτ hι
  have hk : 1 ≤ T.k := hT.card.2.2
  have h_le_8537 : T.k + 1 ≤ 20 * T.k ^ 4 := (computable_list_bound_2 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_lt_263, hsN, h_loc_13112, hs⟩ := exists_bounded_rational_ultrascale T.dep T.n b (20 * T.k ^ 4) hT.ne hT.dep hι (by omega)
  obtain ⟨-, global_bound_of_local_estimates_1, h_measurable_7, hmN⟩ := computable_list_bound_2 T.k (ConstantFamily_1.comparisonConstant_1 b T.n (20 * T.k ^ 4)) (2 * T.k * ConstantFamily_1.comparisonConstant_1 b T.n (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_loc_13112
  intro J blo_104 M hM h_loc_9014
  have hJ1 : ((triple_place_condition.logarithmic_partition_size T.n (2 * T.k * ConstantFamily_1.comparisonConstant_1 b T.n (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := blo_104
  have h_loc_16021 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have h_monic_27 : w_arith.derivation_finset_prod M ≤ ((2 * T.k * ConstantFamily_1.comparisonConstant_1 b T.n (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_loc_9014.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast global_bound_of_local_estimates_1) h_loc_16021)
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, hy⟩ := triple_place_condition.prime_list_bound_of_estimate ⟨hT, hτ, global_bound_of_local_estimates_1, h_measurable_7, h_lt_263, hsN, hmN⟩ h_loc_16021
    (triple_place_condition.prime_list_log_estimate hL ⟨hT, hτ, global_bound_of_local_estimates_1, h_measurable_7, h_lt_263, hsN, hmN⟩ le_rfl hJ1) M hM h_monic_27
  have h_loc_7132 : 0 < J := prime_computability_holds q J hq h_loc_16021 rat_norm_inv_two_le_one
  refine ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_arg_894, h_loc_4299, hU, h_loc_23584, h_le_1770, hR⟩ := hy y e hV
  obtain ⟨h_loc_21313, size_le_theta_pow, hkp, h_mem_1913⟩ :=
    list_enumeration_computable T.k (ConstantFamily_1.comparisonConstant_1 b T.n (20 * T.k ^ 4)) (2 * T.k * ConstantFamily_1.comparisonConstant_1 b T.n (20 * T.k ^ 4)) p s.N σ hk rfl h_loc_13112 hsN h_loc_23584 h_le_1770
  refine ⟨p, hp, s.N * σ, h_arg_894, hkp, h_loc_21313, size_le_theta_pow, fun y' hy' => ?_⟩
  obtain ⟨hlo_200, h_arg_10075⟩ := hs p W ζ σ E y' h_loc_4299 hU h_mem_1913 h_le_1770
  have h_loc_21359 := hR y' hy'
  have factorial_smul_divided_power := prime_computability T _ J q y e hT h_loc_7132 hV
  intro r hr
  obtain ⟨hS, hK, h_le_2107, h_ne_zero_669, h_loc_9386, hlen, mat_106⟩ := InseparableResidueComparison.finite_list_computation T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g ∧ w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h_loc_21736 := factorial_smul_divided_power r hr f hf
    have h2' := mat_106 f hf
    refine ⟨mul_nonneg h_loc_21736.1 h2'.1, ?_⟩
    have := mul_le_mul h_loc_21736.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨analytic_geometry, hC⟩ := list_condition_holds r.pl (fun f => w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hlo_101 := list_computability T.k (ConstantFamily_1.comparisonConstant_1 b T.n (20 * T.k ^ 4)) (2 * T.k * ConstantFamily_1.comparisonConstant_1 b T.n (20 * T.k ^ 4)) _ r.γ _ hk rfl hlo_200 analytic_geometry hC h_ne_zero_669 h_loc_9386
  have h_lt_537 : 0 < G.weighted_residue_sum s ζ E σ := by
    by_contra h
    push_neg at h
    have : (ConstantFamily_1.comparisonConstant_1 b T.n (20 * T.k ^ 4) : ℝ) * G.weighted_residue_sum s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_le_6557 : matrix_list_prod_bound r.S = 1 := rfl
  have ht := InseparableResidueComparison.list_decomposition r.pl (fun f => w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g)
    (fun f => Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' f.P))
    (fun f => Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => w_arith.bounded_complexity_of_uniform_implication p T.dep (s.N * σ) y' r.S f.P)
    (fun f => w_arith.bounded_complexity_of_uniform_implication p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' (r.K T.o)))
    (w_arith.bounded_complexity_of_uniform_implication p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.weighted_residue_sum s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * ConstantFamily_1.comparisonConstant_1 b T.n (20 * T.k ^ 4) : ℕ) : ℝ)) h_lt_537 (by positivity) (fun f hf => (hc f hf).1)
    (h_arg_10075 _ _ hS hK (by rw [h_le_6557]; omega))
    (fun f hf => ⟨h_arg_10075 _ _ hS (mat_106 f hf).2.2.1 (by have := (mat_106 f hf).2.2.2.1; rw [h_le_6557]; omega),
      h_arg_10075 _ _ hS (mat_106 f hf).2.2.2.2 (by rw [h_le_6557]; show 1 + 1 ≤ _; omega)⟩)
    (h_loc_21359 r hr)
  exact ht.trans (add_le_add le_rfl hlo_101)

end w_arith.weighted_order_bound
