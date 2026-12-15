import P.ExistsUniformEventualBound_M69823
import P.DiagonalComparisonConstantSpec_M99170
import P.FintypeProperty_M30708
import P.MulLeOfLargerFactor_M55848
import P.PowMulProdRescale_M90600
import P.PowLeExpOfFourMulSqLe_M73564
import P.LogarithmicBoundData_M65696
import P.ExponentGrowth_M14770

namespace w_arith.E.RationalUltrascale
def exponential_growth_index_of_comparison (a k : ℕ) : ℕ := exponential_growth_index_2 a (2 * k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * k ^ 4))
def ultrascale_polynomial_growth_factor (k : ℕ) : ℕ := (exponential_growth_index_of_comparison (5 * k ^ 2) (ConstantTuple_1.constantSizeC_1 k) + 1) * ConstantTuple_1.constantSizeC_1 k
end w_arith.E.RationalUltrascale

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MvPolynomial
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

open ConstantFamily_1 in
theorem exists_bounded_ultrascale {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (eva_108 : Nonempty ι)
    (h_linIndep_45 : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : Pri_101.RationalUltrascale, s.A ≤ comparisonConstant_1 (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ comparisonConstant_1 (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (ζ : IndependentSum W n) (σ : ℝ)
      (E : G.NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      Pri_101.BlockNormalForm ζ (σ ^ 2) → PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => E α ω) → comparisonConstant_1 (a ^ 2) a k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ comparisonConstant_1 (a ^ 2) a k * G.weighted_residue_sum s ζ E σ ∧ ∀ x x' : Pri_101.BoundedLatticePairs (SevenIndexConstraint ι V), x.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) →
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
  have h_loc_1268 : o097893 dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : Pri_101.PolynomialElimination_2.RelationTerm dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h_linIndep_45 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc o097893 dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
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
  have hmono : (comparisonConstant_1 (o097893 dep) n k : ℝ) ≤ comparisonConstant_1 (a ^ 2) a k := by
    exact_mod_cast prime_measure_criterion _ _ _ _ _ _ h_loc_1268 hn le_rfl
  refine ⟨⟨pairing_error_bound (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k), packing_coefficient_bound_1 (o097893 dep) k, hA, hε0⟩, hAF.trans hmono, congruent_one_pow, ?_, ?_, ?_⟩
  · show packing_coefficient_bound_1 (o097893 dep) k / pairing_error_bound (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (comparisonConstant_1 (a ^ 2) a k : ℝ) * (packing_coefficient_bound_1 (o097893 dep) k / pairing_error_bound (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (h_loc_48.trans hmono).trans hσ
    obtain ⟨hl, h_le_1890⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, h_le_1890⟩
    calc (1 : ℝ) ≤ comparisonConstant_1 (o097893 dep) n k * (fueter_polya_error_1 (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k) / 2) := h_loc_12629
      _ ≤ comparisonConstant_1 (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

theorem modular_index_bound_mono (M : ℕ) {n n' : ℕ} (h : n ≤ n') : modular_index_bound M n ≤ modular_index_bound M n' := by
  unfold modular_index_bound prime_level_bound auxiliary_coefficient_bound bounded_projection_weight mem_sup_multiples_iff
  gcongr <;> norm_num

open PrimeListAlgorithms in
theorem prime_modular_bound_of_log_le (st : ModelLiftingPrinciples) {T : FiniteVariableData} {s : Pri_101.RationalUltrascale} {m a : ℕ} {J : ℝ} (hH : CubicSplittingHeightData T s m)
    (hn : T.n ≤ a) (blo_104 : (exponential_growth_index_2 a m : ℝ) ≤ J) : ultrascale_variable_condition T s m (exponential_growth_index_2 a m) J := by
  have hQ : 0 < 100 * m ^ 3 := lt_of_lt_of_le (by norm_num) (cubic_splitting_size_bounds hH).2.2.1
  have shifted_commutator_sandwich_eq_zero : 1 ≤ modular_index_bound 2000 a ^ 2 := Nat.one_le_pow _ _ (by unfold modular_index_bound; omega)
  have mono : exponential_growth_index_2 T.n m ≤ exponential_growth_index_2 a m :=
    Nat.pow_le_pow_right hQ (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (modular_index_bound_mono 2000 hn) 2))
  have hF : ultrascale_prime_bound T s m (exponential_growth_index_2 a m) J := cubic_splitting_threshold_bound G.exponent_growth logarithmic_bound_data st hH
    (Nat.pow_le_pow_right hQ (by omega)) (le_trans (Nat.cast_le.2 mono) blo_104)
  have h_loc_4259 := InseparableResidueComparison.finite_list_cover_condition_holds InseparableResidueComparison.list_cover_condition_holds
  have h_loc_10714 := prime_modular_nat h_loc_4259 prime_modular_finset finite_configuration_criterion prime_residue_principle finite_residue_principle_1 modular_counting_principle InseparableResidueComparison.finite_list_computation
  have hPl := finite_list_condition_of_enumeration h_loc_4259 h_loc_10714 prime_residue_principle finite_configuration_criterion finite_residue_principle_1 modular_counting_principle InseparableResidueComparison.finite_list_computation InseparableResidueComparison.prime_residue_list_theorem
  have hR : list_support_condition := prime_list_residue_theorem hPl InseparableResidueComparison.list_cover_condition_holds prime_residue_principle finite_configuration_criterion finite_residue_principle_1 InseparableResidueComparison.finite_list_residue_theorem InseparableResidueComparison.prime_modular_list modular_counting_principle
    InseparableResidueComparison.finite_list_computation InseparableResidueComparison.prime_residue_list_theorem
  have h_loc_4634 : list_enumeration_condition := InseparableResidueComparison.list_enumeration_of_selection_and_bound list_membership_condition_holds logarithmic_bound_data.differential_membership_iff prime_cyclic_bound_holds
  have h_loc_16021 : 0 ≤ J := le_trans (Nat.cast_nonneg _) blo_104
  have hT := hH.wf
  intro M hM h_loc_9014
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, h_loc_14388⟩ := hF M hM h_loc_9014
  have h_loc_7132 : 0 < J := prime_computability_holds q J hq h_loc_16021 rat_norm_inv_two_le_one
  refine ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := h_loc_14388 y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_arg_894, h_loc_4299, hU, h_loc_23584, h_le_1770, h_loc_10644⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, h_arg_894, h_loc_4299, hU, h_loc_23584, h_le_1770, fun y' hy' => ?_⟩
  have h0 := weighted_congruence_component_compatibility T _ J q y e p y' hT hV hy'
  have hrd := h_loc_4634 T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (h_loc_10644 y' hy')
  have factorial_smul_divided_power := prime_computability T _ J q y e hT h_loc_7132 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have h_loc_17530 := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, h_ne_zero_669, h_loc_9386, hlen, mat_106⟩ := InseparableResidueComparison.finite_list_computation T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g ∧ w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h_loc_21736 := factorial_smul_divided_power r hr f hf
    have h2' := mat_106 f hf
    refine ⟨mul_nonneg h_loc_21736.1 h2'.1, ?_⟩
    have := mul_le_mul h_loc_21736.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨analytic_geometry, hC⟩ := list_condition_holds r.pl (fun f => w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, rea_104⟩ := hrd r hr
  have ht := list_criterion r.pl (fun f => w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g)
    (fun f => Con_101.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => Con_101.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' f.P))
    (fun f => Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (Con_101.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 rea_104 h_loc_17530
  have he := prime_measure_bound_2 T.k m _ r.γ s.N hk hH.k hH.index_mem analytic_geometry hC h_ne_zero_669 h_loc_9386
  exact ht.trans (add_le_add le_rfl he)

open PrimeListAlgorithms in
theorem prime_condition_of_complexity_bound (st : ModelLiftingPrinciples) {T : FiniteVariableData} {a : ℕ} (hT : T.AdmissibleHeightParameters) (hτ : ∀ l, T.τ l ≤ 1)
    (hι : Fintype.card T.ι ≤ a) (hn : T.n ≤ a) : finite_variable_packing_condition T (exponential_growth_index_of_comparison a T.k) (exponential_growth_index_of_comparison a T.k) := by
  have hk : 1 ≤ T.k := hT.card.2.2
  have h_le_8537 : T.k + 1 ≤ 20 * T.k ^ 4 := (computable_list_bound_2 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_lt_263, hsN, h_loc_13112, hs⟩ := exists_bounded_ultrascale T.dep T.n a (20 * T.k ^ 4) hT.ne hT.dep hι hn (by omega)
  obtain ⟨-, global_bound_of_local_estimates_1, h_measurable_7, hmN⟩ := computable_list_bound_2 T.k (ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_loc_13112
  intro J blo_104 M hM h_loc_9014
  have hJ1 : ((exponential_growth_index_2 a (2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := blo_104
  have h_loc_16021 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have h_monic_27 : w_arith.derivation_finset_prod M ≤ ((2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_loc_9014.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast global_bound_of_local_estimates_1) h_loc_16021)
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, hy⟩ := prime_modular_bound_of_log_le st ⟨hT, hτ, global_bound_of_local_estimates_1, h_measurable_7, h_lt_263, hsN, hmN⟩ hn hJ1 M hM h_monic_27
  have h_loc_7132 : 0 < J := prime_computability_holds q J hq h_loc_16021 rat_norm_inv_two_le_one
  refine ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_arg_894, h_loc_4299, hU, h_loc_23584, h_le_1770, hR⟩ := hy y e hV
  obtain ⟨h_loc_21313, size_le_theta_pow, hkp, h_mem_1913⟩ :=
    list_enumeration_computable T.k (ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl h_loc_13112 hsN h_loc_23584 h_le_1770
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
  have hlo_101 := list_computability T.k (ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl hlo_200 analytic_geometry hC h_ne_zero_669 h_loc_9386
  have h_lt_537 : 0 < G.weighted_residue_sum s ζ E σ := by
    by_contra h
    push_neg at h
    have : (ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4) : ℝ) * G.weighted_residue_sum s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_le_6557 : matrix_list_prod_bound r.S = 1 := rfl
  have ht := InseparableResidueComparison.list_decomposition r.pl (fun f => w_arith.derivation_finset_prod (y r.z f.ϖ) / J * f.g)
    (fun f => Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' f.P))
    (fun f => Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => w_arith.bounded_complexity_of_uniform_implication p T.dep (s.N * σ) y' r.S f.P)
    (fun f => w_arith.bounded_complexity_of_uniform_implication p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' (r.K T.o)))
    (w_arith.bounded_complexity_of_uniform_implication p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.weighted_residue_sum s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) h_lt_537 (by positivity) (fun f hf => (hc f hf).1)
    (h_arg_10075 _ _ hS hK (by rw [h_le_6557]; omega))
    (fun f hf => ⟨h_arg_10075 _ _ hS (mat_106 f hf).2.2.1 (by have := (mat_106 f hf).2.2.2.1; rw [h_le_6557]; omega),
      h_arg_10075 _ _ hS (mat_106 f hf).2.2.2.2 (by rw [h_le_6557]; show 1 + 1 ≤ _; omega)⟩)
    (h_loc_21359 r hr)
  exact ht.trans (add_le_add le_rfl hlo_101)

open ConstantTuple_1 finsupp_integer_weight_compatibility in
theorem finite_polynomial_property_of_model_lifting (st : ModelLiftingPrinciples) : packing_function_condition ultrascale_polynomial_growth_factor := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J pl w g τ γ M blo_104 hτ mat_106 hM h_loc_9014
  have val_151 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := finite_type_condition_of_log_bound polynomial_degree_hypothesis_holds ι κ φ n s k hι hκ hφ hn hnk hs
  have h_le_7021 : 1 ≤ constantSizeC_1 k := le_trans val_151 hk.le
  have h_loc_7132 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_le_7021) blo_104
  obtain ⟨x, hA, hG, -⟩ := finite_index_condition_holds_1 ι φ s k hι hφ val_151 hs g τ γ (fun j f => derivation_finset_prod (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((mat_106 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_loc_7132.le, by
      rw [div_le_iff₀ h_loc_7132]; linarith [((mat_106 j hj).1 f).2.2.2]⟩, (mat_106 j hj).2.2.1, (mat_106 j hj).2.2.2⟩)
  have hM' : derivation_finset_prod M ≤ ((paired_variable_data ι κ φ n s k x).k : ℝ) * J :=
    h_loc_9014.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_loc_7132.le)
  have h_loc_16021 : ((exponential_growth_index_of_comparison (5 * k ^ 2) (paired_variable_data ι κ φ n s k x).k : ℕ) : ℝ) ≤ J := by
    refine le_trans ?_ blo_104
    exact_mod_cast (show exponential_growth_index_of_comparison (5 * k ^ 2) (constantSizeC_1 k) ≤ ultrascale_polynomial_growth_factor k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_le_7021))
  have card : Fintype.card (CompatibleLevelOperators ι κ φ s) ≤ 5 * k ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, szp_100⟩ := prime_condition_of_complexity_bound st (hwf x) (fintype_property ι κ φ n s k x val_151) card
    (show n ≤ 5 * k ^ 2 by nlinarith) J h_loc_16021 M hM hM'
  refine ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, ?_⟩
  intro y e ρ h_loc_11337 hρ h_arg_4358
  obtain ⟨p, hp, N, h_arg_894, hkp, h_loc_21313, size_le_theta_pow, h_arg_13839⟩ := szp_100 _ _
    (polynomial_evaluation_condition_holds_7 polynomial_elimination_principle_1 polynomial_degree_hypothesis_holds ι κ φ n s k hι hκ hφ hn hnk hs (exponential_growth_index_of_comparison (5 * k ^ 2) (constantSizeC_1 k)) J pl w g τ γ M q y e ρ x blo_104 hτ
      (fun j hj => ⟨(mat_106 j hj).1, (mat_106 j hj).2.1⟩) h_loc_19743 h_loc_11337 (fun i => (hρ i).1) h_arg_4358 hA)
  refine ⟨p, hp, h_arg_894, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => h_arg_894 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, height_ratio_le⟩ := polynomial_degree_condition_holds_7 ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) h_arg_4358 hz
  exact polynomial_elimination_uniformity_holds box_divisibility_of_separation prime_index_condition_holds polynomial_elimination_condition_holds_1 is_term_grouped_coefficients (mv_polynomial_condition_holds_4 polynomial_elimination_condition_holds_1 polynomial_degree_hypothesis_holds arithmetic_growth_condition_holds_1 mixed_polynomial_estimate polynomial_system_criterion_holds polynomial_elimination_bound_holds polynomial_size_condition_holds) rational_representation_exists polynomial_degree_hypothesis_holds ι κ φ n s k hι hκ hφ hn hnk hs z ρ (fun j f => X (pl j f)) g τ γ x p N
    (integer_constraint_entry (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => derivation_finset_prod (level_operator_entry (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => derivation_finset_prod (w i f) / J)
    (fun c => ⟨(hρ c).1.1, height_ratio_le c⟩) (fun j _ f => by rw [totalDegree_X]; exact val_151) hkp h_loc_21313 size_le_theta_pow
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (h_arg_13839 _ hrep) hA

end w_arith.E.RationalUltrascale
