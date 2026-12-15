module
public import P.MapSumMulInt_M38509
public import P.IntermediateFieldOfIndependence_M88576
public import P.IntermediateFieldBoundOfFieldBound_M38398
public import P.ExtensionBoundOfFinsetEstimate_M21029
public import P.UniformGrowthOfIndependenceBound_M22364
public import P.FiniteExtensionSetBound_M18667
public import P.NumberFieldDegreeCondition_M22588
public import P.UniformIndependenceBoundOfFueterPolya_M72944
public import P.HeightIndependenceConditionHolds_M55831
public import P.FinitePlaceVectorValueNonneg_M79316
public import P.AbsoluteValueIntCastLe_M47880
public import P.OneLeVectorValueConsOne_M26198
public import P.FormHeightNonneg_M52458
public import P.FiniteMulSupportVectorNorm_M62835
public import P.ExpFinrankMulFormHeight_M23802
public import P.MulSubNeZeroOfIndependent_M66946
public import P.FormHeightConsOneLe_M11102
public import P.SupEqOfAttained_M38684
public import P.PolynomialFieldCriterion_M68786
public import P.NumberFieldExponentialBound_M45926
public import P.FinitePlaceVectorValueNonneg_M50041
public import P.LogRatioSumBound_M23597
public import P.FinitePlaceSumLe_M45540
public import P.FueterPolyaConditionHolds_M02406
public import P.FormHeightLeNormalizedHeightAdd_M99562
public import P.LogarithmicExtensionBound_M11434
public import P.AbsCoeffLeMahlerMeasure_M29651
public import P.NormEvalLeMahlerMeasure_M86584
public import P.NormMultisetProdSub_M14934
public import P.EffectiveComputabilityCondition_M74560
public import P.NumberFieldEmbeddingConditionHolds_M46085
public import P.SupRangeEqRec_M29144
public import P.FiniteFieldDataCondition_M55587
public import P.RealCastFinrankRatPos_M08399
public import P.DegreeComplexityBoundSpec_M09757
public import P.NumberFieldPolynomialEstimate_M97467
public import P.PolynomialHeightConditionHolds_M98213
public import P.FiniteLogSumBound_M31919
public import P.AffineHeightEqLogHeightDivRank_M75957
public import P.NumberFieldFinsetEstimate_M83627

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

theorem recursive_bound_of_independence {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : effective_subspace_bound A) : abc_bound_condition_1 (recursive_independence_bound A) :=
  recursive_independence_estimate hQ height_independence_condition_holds linear_independence_condition_holds_1 number_field_log_estimate_13
    linear_forms_independence_bound linear_independence_condition_holds_2

theorem extension_bound_of_independence {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : effective_subspace_bound A) : rational_abc_condition_9 :=
  fun n d t => ⟨_, recursive_bound_of_independence hQ n d t⟩

theorem computable_extension_bound_2 (h : exists_computable_subspace_bound) : rational_abc_height_condition := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, effective_computability_condition A hA, recursive_bound_of_independence hW⟩

theorem extension_bound_of_independence_1 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : effective_subspace_bound A) :
    abc_height_bound_condition (augmented_matrix_bound_of_shifted_parameters A) :=
  intermediate_field_of_independence hQ number_field_independence_1 number_field_exp_estimate number_field_independence_bound_3
    number_field_linear_independence_bound linear_independence_condition_holds_2

theorem extension_estimate_of_independence {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : effective_subspace_bound A) : rational_abc_radical_condition :=
  fun n d t => ⟨_, extension_bound_of_independence_1 hQ n d t⟩

theorem computable_extension_estimate (h : exists_computable_subspace_bound) : rational_abc_uniform_condition := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, computability_criterion_4 A hA, extension_bound_of_independence_1 hW⟩

theorem recursive_extension_bound {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : effective_subspace_bound A) :
    abc_radical_bound_condition (successor_index_growth_bound (recursive_independence_bound A)) :=
  intermediate_field_bound_of_field_bound (recursive_bound_of_independence hQ) number_field_height_criterion_1 polynomial_field_criterion_3
    integer_polynomial_mahler_bound integer_polynomial_criterion_2 number_field_exponential_bound
    polynomial_exponential_estimate linear_independence_condition_holds_2

theorem extension_criterion_of_independence {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : effective_subspace_bound A) : rational_abc_effective_condition :=
  fun k d t => ⟨_, recursive_extension_bound hQ k d t⟩

theorem computable_extension_criterion (h : exists_computable_subspace_bound) : rational_abc_exponent_condition := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, computability_bound _ (effective_computability_condition A hA), recursive_extension_bound hW⟩

theorem independence_bound_implies_kappa_estimate {A : ℕ → ℕ → ℕ → ℕ} (hS : linear_independence_bound_spec A) :
    uniform_independence_bound (kappa40_1 A) :=
  uniform_independence_bound_of_fueter_polya hS packing_polynomial_condition_holds fueter_polya_conjecture_holds fueter_polya_condition_holds_1
    fueter_polya_conjecture_holds_3

theorem uniform_extension_bound {A : ℕ → ℕ → ℕ → ℕ} (hS : linear_independence_bound_spec A)
    (hU : finite_set_height_condition) (h1 : finite_set_log_condition) : abc_inequality_bound (finite_family_degree_bound (kappa40_1 A)) :=
  extension_bound_of_finset_estimate_1 (independence_bound_implies_kappa_estimate hS) hU h1 linear_independence_condition_holds_2
    fueter_polya_conjecture_holds_3

theorem abc_extension_estimate {A : ℕ → ℕ → ℕ → ℕ} (hS : linear_independence_bound_spec A)
    (hU : finite_set_height_condition) (h1 : finite_set_log_condition) : rational_abc_inequality_1 :=
  fun n d => ⟨_, uniform_extension_bound hS hU h1 n d⟩

theorem abc_rat_of_field_estimates (h : exists_computable_independence_bound_1) (hU : finite_set_height_condition) (h1 : finite_set_log_condition) :
    abc_inequality_rat := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, (computability_condition_20 _ (number_field_embedding_condition_holds_1 A hA)).1, uniform_extension_bound hW hU h1⟩

theorem intermediate_bound_of_interpolation {A : ℕ → ℕ → ℕ → ℕ} (hS : linear_independence_bound_spec A)
    (int_109 : finite_field_family_hypothesis) (h2 : finite_field_family_conclusion) : abc_length_bound_spec (augmented_coordinate_pair_bound (kappa40_1 A)) :=
  extension_bound_of_log_estimates (independence_bound_implies_kappa_estimate hS) int_109 h2

theorem abc_extension_log_estimate {A : ℕ → ℕ → ℕ → ℕ} (hS : linear_independence_bound_spec A)
    (int_109 : finite_field_family_hypothesis) (h2 : finite_field_family_conclusion) : exists_abc_length_bound :=
  fun n => ⟨_, intermediate_bound_of_interpolation hS int_109 h2 n⟩

theorem abc_rationals_of_log_estimates (h : exists_computable_independence_bound_1) (int_109 : finite_field_family_hypothesis) (h2 : finite_field_family_conclusion) :
    abc_inequality_rationals_1 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, (computability_condition_20 _ (number_field_embedding_condition_holds_1 A hA)).2, intermediate_bound_of_interpolation hW int_109 h2⟩

theorem exponential_binomial_bound {A : ℕ → ℕ → ℕ → ℕ} (hS : linear_independence_bound_spec A)
    (int_109 : finite_field_family_hypothesis) (h2 : finite_field_family_conclusion) (n t : ℕ) (hn : 2 ≤ n) :
    Corollaries_1.primitive_zero_sum_radical_bound_1 (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (kappa40_1 A n 1 t)) :=
  uniform_growth_of_independence_bound (independence_bound_implies_kappa_estimate hS) int_109 h2 n t hn

theorem exponential_set_estimate : finite_family_height_condition := number_field_finset_estimate

theorem abc_bound_of_linear_independence_bound {A : ℕ → ℕ → ℕ → ℕ} (hS : linear_independence_bound_spec A) :
    abc_bound_condition_2 (extension_degree_budget (kappa40_1 A) degree_complexity_bound) :=
  finite_extension_set_bound (log_bound_of_finset_condition (independence_bound_implies_kappa_estimate hS)
      finite_field_data_condition_1 log_height_estimate) degree_complexity_bound_spec
    number_field_polynomial_estimate_47 polynomial_height_condition_holds_9 finite_log_sum_bound_2 linear_independence_condition_holds_2

theorem tower_bound_of_linear_independence {A : ℕ → ℕ → ℕ → ℕ} (hS : linear_independence_bound_spec A) : rational_abc_coprime_condition :=
  fun n e d => ⟨_, abc_bound_of_linear_independence_bound hS n e d⟩

private theorem nat_pow_eq_rec (x m : ℕ) :
    x ^ m = Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => acc * x) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih]

private theorem computable_polynomial_part_pow {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a ^ g a := by
  have exists_square_parameter_configuration : Computable fun x : α × ℕ × ℕ => x.2.2 * f x.1 :=
    Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd) (hf.comp Computable.fst)
  exact (Computable.nat_rec hg (Computable.const 1) exists_square_parameter_configuration.to₂).of_eq fun a => (nat_pow_eq_rec (f a) (g a)).symm

theorem computable_degree_complexity_bound : Computable degree_complexity_bound := by
  have abv_100 : Computable fun d : ℕ => 6 ^ d := computable_polynomial_part_pow (Computable.const 6) Computable.id
  have hb : Computable fun d : ℕ => 2 * 6 ^ d + 1 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) abv_100) (Computable.const 1)
  have hp : Computable fun d : ℕ => (2 * 6 ^ d + 1) ^ (d + 1) := computable_polynomial_part_pow hb Primrec.succ.to_comp
  have hc : Computable degree_bound :=
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.id hp) (Computable.const 1)).of_eq
      fun d => rfl
  exact (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id) hc).of_eq
    fun d => rfl

theorem computable_tower_bound (h : exists_computable_independence_bound_1) : effective_abc_condition := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, number_field_uniformity_condition_holds _ degree_complexity_bound (number_field_embedding_condition_holds_1 A hA) computable_degree_complexity_bound,
    abc_bound_of_linear_independence_bound hW⟩

theorem log_bound_of_linear_independence_bound {A : ℕ → ℕ → ℕ → ℕ} (hS : linear_independence_bound_spec A) :
    abc_bound_condition_3 (height_bound_from_ternary_function (kappa40_1 A)) :=
  logarithmic_extension_bound (independence_bound_implies_kappa_estimate hS) field_finite_set_property linear_independence_condition_holds_2

theorem tower_estimate_of_linear_independence {A : ℕ → ℕ → ℕ → ℕ} (hS : linear_independence_bound_spec A) : rational_abc_bound_condition :=
  fun n d t hn => ⟨_, log_bound_of_linear_independence_bound hS n d t hn⟩

theorem computable_tower_estimate (h : exists_computable_independence_bound_1) : exists_computable_abc_bound := by
  obtain ⟨A, hA, hW⟩ := h
  exact computable_bound_of_field_estimates ⟨_, number_field_embedding_condition_holds_1 A hA, independence_bound_implies_kappa_estimate hW⟩
    field_finite_set_property linear_independence_condition_holds_2

end w_arith.Roth_1.Subspace_1
