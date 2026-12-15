module

public import P.PairedIntegralsEqDiagonal_M44762
public import P.DistLeOfObservableFamilyClose_M80661
import P.UniformizationRowSum_M01645
import P.ConeOfNonnegativeFamily_M90789
import P.PowMulMemOfSpanMulLe_M99325
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.UniformCriterionIffCongruent_M26108
import P.BoundedParameterSetOfLoc_M68071
import P.BinarySumComm_M19347
import P.SiegelUniformizationFstOfProd_M73211
import P.ValuationMatrixConeTranslate_M42698

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.IsSaturated_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem bounded_parameter_set_of_relation {Γ Δ : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {y : W.M.F} (hy : bou_100 Z y)
    (h : observable_relation Z Z') : bou_100 Z' y :=
  fun g hg => hy g (FiniteSetMeasure.reindex_fixed_of_fixed h hg)

private theorem bounded_parameter_add {Γ : Type} {Z : characteristic_locus → Γ} {x y : W.M.F} (hx : bou_100 Z x) (hy : bou_100 Z y) :
    bou_100 Z (x ⊞₂ y) :=
  fun g hg => by rw [smul_box_add, hx g hg, hy g hg]

private theorem bounded_parameter_set_smul_1 {Γ : Type} {Z : characteristic_locus → Γ} {x : W.M.F} (hx : bou_100 Z x) (t : ℝ≥0) : bou_100 Z (t • x) :=
  fun g hg => by rw [smul_comm g t x, hx g hg]

private theorem observable_binary_comp {Γ₁ Γ₂ h_arg_11239 : Type} {Z₁ : characteristic_locus → Γ₁} {Z₂ : characteristic_locus → Γ₂} (f : Γ₁ → Γ₂ → h_arg_11239) :
    observable_relation (fun ω => f (Z₁ ω) (Z₂ ω)) (exi_114 Z₁ Z₂) := by
  intro ω ω' h
  simp only [exi_114, Prod.mk.injEq] at h
  simp only [h.1, h.2]

private theorem uniformization_of_factor {Γ₀ Γ₁ : Type} [Fintype Γ₀] [Fintype Γ₁] [AddCommGroup Γ₀] [AddCommGroup Γ₁]
    {X : characteristic_locus → Γ₀} (hX : siegel_uniformization_1 X) (f : Γ₀ →+ Γ₁) (hf : Function.Surjective f) {Y : characteristic_locus → Γ₁}
    (hY : ∀ ω, Y ω = f (X ω)) : siegel_uniformization_1 Y := by
  have h_finite_23 : Y = f ∘ X := funext hY
  rw [h_finite_23]
  exact hX.comp (prime_condition_of_surjective f hf)

private theorem nonnegative_family_bound_max {a b : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (hb : com_125.nonnegative_function_family_bound n b) :
    com_125.nonnegative_function_family_bound n fun i μ => max (a i μ) (b i μ) := by
  obtain ⟨m₁, ⟨B₁, hB₁⟩, d₁, z₁⟩ := ha
  obtain ⟨m₂, ⟨B₂, hB₂⟩, d₂, z₂⟩ := hb
  refine ⟨fun m => (m₁ m).max (m₂ m), ⟨max B₁ B₂, fun m μ => max_le_max (hB₁ m μ) (hB₂ m μ)⟩,
    fun m μ => max_le_max (d₁ m μ) (d₂ m μ), fun m hm => ?_⟩
  funext μ
  simp [z₁ m hm, z₂ m hm]

private theorem nonnegative_family_bound_min {a b : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (hb : com_125.nonnegative_function_family_bound n b) :
    com_125.nonnegative_function_family_bound n fun i μ => min (a i μ) (b i μ) := by
  obtain ⟨m₁, ⟨B₁, hB₁⟩, d₁, z₁⟩ := ha
  obtain ⟨m₂, -, d₂, z₂⟩ := hb
  refine ⟨fun m => (m₁ m).min (m₂ m), ⟨B₁, fun m μ => (min_le_left _ _).trans (hB₁ m μ)⟩,
    fun m μ => min_le_min (d₁ m μ) (d₂ m μ), fun m hm => ?_⟩
  funext μ
  simp [z₁ m hm, z₂ m hm]

theorem bounded_family_pair_estimate (hW : com_125.pri_102) {ξ₁ ξ₂ : σ → ℕ → ℝ → ℝ≥0} (h₁ : ∀ α, com_125.nonnegative_function_family_bound n (ξ₁ α))
    (h₂ : ∀ α, com_125.nonnegative_function_family_bound n (ξ₂ α)) {K : ℝ≥0} (hK₁ : ∀ α i, ∀ μ ∈ ima_100 p, ξ₁ α i μ ≤ K)
    (hK₂ : ∀ α i, ∀ μ ∈ ima_100 p, ξ₂ α i μ ≤ K) {c : σ → ℝ → ℝ≥0} (hc : ∀ α, Measurable (c α))
    (height_linear_forms_le : ∀ α i, ∀ μ ∈ ima_100 p, ξ₂ α i μ - c α μ ≤ ξ₁ α i μ - c α μ)
    (h_loc_3218 : ∀ α i, ∀ μ ∈ ima_100 p, min (ξ₁ α i μ) (c α μ) ≤ min (ξ₂ α i μ) (c α μ))
    {h : (characteristic_locus → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h) {δ₁ δ₂ : ℝ}
    (hl₁ : observable_family_close δ₁ (com_125.Cone.homogeneous_mem_span_of_degree_gt S n ξ₁) h) (hl₂ : observable_family_close δ₂ (com_125.Cone.homogeneous_mem_span_of_degree_gt S n ξ₂) h) :
    observable_family_close (δ₁ + δ₂) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) h := by
  classical
  intro E T h_le_4120
  have hmax : ∀ α, com_125.nonnegative_function_family_bound n fun i μ => max (ξ₁ α i μ) (ξ₂ α i μ) :=
    fun α => nonnegative_family_bound_max (h₁ α) (h₂ α)
  have stable_subspace_of_commuting_span : ∀ α, com_125.nonnegative_function_family_bound n fun i μ => min (ξ₁ α i μ) (ξ₂ α i μ) :=
    fun α => nonnegative_family_bound_min (h₁ α) (h₂ α)
  obtain ⟨Δ, hΔ, h_loc_19691⟩ := exists_independent_subset_rank_bound (σ → ZMod (p ^ n)) h_le_4120.1
  have hX : siegel_uniformization_1 (exi_114 Δ (exi_114 E T)) := uniform_pair_iff.2 ⟨hΔ, h_le_4120, h_loc_19691⟩
  let exists_continuous_polynomial_divided_difference := AddMonoidHom.fst (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)))
  let directional_valuation_bounds := (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))).comp
    (AddMonoidHom.snd (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))))
  let tt := (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))).comp
    (AddMonoidHom.snd (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))))
  have u1 : siegel_uniformization_1 (exi_114 E Δ) := uniformization_of_factor hX (directional_valuation_bounds.prod exists_continuous_polynomial_divided_difference)
    (by rintro ⟨u, v⟩; exact ⟨(v, (u, 0)), by simp [directional_valuation_bounds, exists_continuous_polynomial_divided_difference]⟩) (fun ω => by simp [directional_valuation_bounds, exists_continuous_polynomial_divided_difference])
  have mem_subfield_of_algebraic_sequence : siegel_uniformization_1 (exi_114 (fun ω => E ω + T ω) Δ) := uniformization_of_factor hX ((directional_valuation_bounds + tt).prod exists_continuous_polynomial_divided_difference)
    (by rintro ⟨u, v⟩; exact ⟨(v, (u, 0)), by simp [directional_valuation_bounds, exists_continuous_polynomial_divided_difference, tt]⟩) (fun ω => by simp [directional_valuation_bounds, exists_continuous_polynomial_divided_difference, tt])
  have triple_sub_one_mul_eq_zero : siegel_uniformization_1 (exi_114 (fun ω => E ω - Δ ω) T) := uniformization_of_factor hX ((directional_valuation_bounds - exists_continuous_polynomial_divided_difference).prod tt)
    (by rintro ⟨u, v⟩; exact ⟨(0, (u, v)), by simp [directional_valuation_bounds, exists_continuous_polynomial_divided_difference, tt]⟩) (fun ω => by simp [directional_valuation_bounds, exists_continuous_polynomial_divided_difference, tt])
  have u4 : siegel_uniformization_1 (exi_114 (fun ω => E ω + T ω - Δ ω) (exi_114 E T)) := uniformization_of_factor hX ((directional_valuation_bounds + tt - exists_continuous_polynomial_divided_difference).prod (directional_valuation_bounds.prod tt))
    (by rintro ⟨w, u, v⟩; exact ⟨(u + v - w, (u, v)), by simp [directional_valuation_bounds, exists_continuous_polynomial_divided_difference, tt]⟩) (fun ω => by simp [directional_valuation_bounds, exists_continuous_polynomial_divided_difference, tt])
  have h_loc_20248 : siegel_uniformization_1 (exi_114 E (exi_114 (fun ω => E ω - Δ ω) T)) := uniformization_of_factor hX (directional_valuation_bounds.prod ((directional_valuation_bounds - exists_continuous_polynomial_divided_difference).prod tt))
    (by rintro ⟨u, w, v⟩; exact ⟨(u - w, (u, v)), by simp [directional_valuation_bounds, exists_continuous_polynomial_divided_difference, tt]⟩) (fun ω => by simp [directional_valuation_bounds, exists_continuous_polynomial_divided_difference, tt])
  have h_loc_7277 : siegel_uniformization_1 (exi_114 (exi_114 E Δ) T) := uniformization_of_factor hX ((directional_valuation_bounds.prod exists_continuous_polynomial_divided_difference).prod tt)
    (by rintro ⟨⟨u, v⟩, w⟩; exact ⟨(v, (u, w)), by simp [directional_valuation_bounds, exists_continuous_polynomial_divided_difference, tt]⟩) (fun ω => by simp [directional_valuation_bounds, exists_continuous_polynomial_divided_difference, tt])
  have h_le_7867 : siegel_uniformization_1 (exi_114 (exi_114 (fun ω => E ω + T ω) Δ) T) := uniformization_of_factor hX (((directional_valuation_bounds + tt).prod exists_continuous_polynomial_divided_difference).prod tt)
    (by rintro ⟨⟨u, v⟩, w⟩; exact ⟨(v, (u - w, w)), by simp [directional_valuation_bounds, exists_continuous_polynomial_divided_difference, tt]⟩) (fun ω => by simp [directional_valuation_bounds, exists_continuous_polynomial_divided_difference, tt])
  have h_loc_9025 : siegel_uniformization_1 (exi_114 E (fun ω => E ω - Δ ω)) := uniformization_of_factor hX (directional_valuation_bounds.prod (directional_valuation_bounds - exists_continuous_polynomial_divided_difference))
    (by rintro ⟨u, w⟩; exact ⟨(u - w, (u, 0)), by simp [directional_valuation_bounds, exists_continuous_polynomial_divided_difference]⟩) (fun ω => by simp [directional_valuation_bounds, exists_continuous_polynomial_divided_difference])
  have h_le_8648 : siegel_uniformization_1 (exi_114 (fun ω => E ω + T ω) (fun ω => E ω + T ω - Δ ω)) := uniformization_of_factor hX ((directional_valuation_bounds + tt).prod (directional_valuation_bounds + tt - exists_continuous_polynomial_divided_difference))
    (by rintro ⟨u, w⟩; exact ⟨(u - w, (u, 0)), by simp [directional_valuation_bounds, exists_continuous_polynomial_divided_difference, tt]⟩) (fun ω => by simp [directional_valuation_bounds, exists_continuous_polynomial_divided_difference, tt])
  have successor_subspace : siegel_uniformization_1 E := (uniform_pair_iff.1 h_le_4120).1
  have polynomial_of_parameters : siegel_uniformization_1 T := (uniform_pair_iff.1 h_le_4120).2.1
  have weight_sequence_element_2 : siegel_uniformization_1 fun ω => E ω + T ω := (uniform_pair_iff.1 mem_subfield_of_algebraic_sequence).1
  have h_loc_9419 : siegel_uniformization_1 fun ω => E ω + T ω - Δ ω := (uniform_pair_iff.1 u4).1
  have h_loc_3626 : siegel_uniformization_1 fun ω => E ω - Δ ω := (uniform_pair_iff.1 triple_sub_one_mul_eq_zero).1
  have automorphism_fixes_generators : ∀ {a : σ → ℕ → ℝ → ℝ≥0}, (∀ α, com_125.nonnegative_function_family_bound n (a α)) → ∀ {F : characteristic_locus → σ → ZMod (p ^ n)}, siegel_uniformization_1 F →
      bou_100 F (com_125.Cone.homogeneous_mem_span_of_degree_gt S n a F) := fun ha _ hF => com_125.Cone.bounded_parameter_of_uniform S ha hF
  have admissible_on_group : ∀ {a : σ → ℕ → ℝ → ℝ≥0}, (∀ α, com_125.nonnegative_function_family_bound n (a α)) → ∀ {F : characteristic_locus → σ → ZMod (p ^ n)}, siegel_uniformization_1 F →
      mem_polar_cone_1 (com_125.Cone.homogeneous_mem_span_of_degree_gt S n a F) := fun ha F hF => (com_125.Cone.equivariant_of_nonnegative_bounds S ha).preserved_under_nonneg_shift F hF
  have h_loc_20760 : bou_100 T (h T) := fun g hg => by rw [hh g T polynomial_of_parameters, hg]
  have h_loc_24125 : bou_100 T (0 : W.M.F) := fun g _ => pri_109 g
  have h_loc_21787 : bou_100 Δ (K • witt_lift_matrix_condition W Δ) := bounded_parameter_set_smul_1 (bounded_parameter_set_of_loc hΔ.1) K
  have h_loc_24723 : mem_polar_cone_1 (K • witt_lift_matrix_condition W Δ) := (mem_polar_cone_of_local hΔ.1).smul K
  have lift_intertwining_and_commutation : bou_100 Δ (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ K • witt_lift_matrix_condition W Δ) :=
    bounded_parameter_add (automorphism_fixes_generators stable_subspace_of_commuting_span hΔ) h_loc_21787
  have h_loc_14444 := LocalResidueLowerBound.valuation_matrix_cone_translate S hW stable_subspace_of_commuting_span K hΔ
  have block_matrix_complexity_bound := SaturatedPrimeMeasure.paired_weight_uniform_bound S hW h₁ h₂ hK₁ hK₂ hc height_linear_forms_le h_loc_3218 u1
  have h_loc_11205 := SaturatedPrimeMeasure.paired_weight_uniform_bound S hW h₁ h₂ hK₁ hK₂ hc height_linear_forms_le h_loc_3218 mem_subfield_of_algebraic_sequence
  beta_reduce at h_loc_11205
  set cyclotomic_lifting_and_integral_generator := K • witt_lift_matrix_condition W Δ with h_loc_8778
  set z := com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ cyclotomic_lifting_and_integral_generator with hz
  set P₁ := com_125.Cone.homogeneous_mem_span_of_degree_gt S n ξ₁ with hP₁
  set P₂ := com_125.Cone.homogeneous_mem_span_of_degree_gt S n ξ₂ with hP₂
  set Pm := com_125.Cone.homogeneous_mem_span_of_degree_gt S n fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ) with h_loc_542
  set U : characteristic_locus → σ → ZMod (p ^ n) := fun ω => E ω + T ω with hU
  set V : characteristic_locus → σ → ZMod (p ^ n) := fun ω => E ω + T ω - Δ ω with hV
  set E' : characteristic_locus → σ → ZMod (p ^ n) := fun ω => E ω - Δ ω with hle_121
  have h_loc_18355 : bou_100 (exi_114 E T) (Pm U) := bounded_parameter_set_of_relation (automorphism_fixes_generators hmax weight_sequence_element_2) (observable_binary_comp fun a b => a + b)
  have h_loc_7665 : bou_100 (exi_114 E T) (Pm E) := bounded_parameter_set_of_relation (automorphism_fixes_generators hmax successor_subspace) (FiniteMeasureModels.observable_relation_prime_power_zero_one E T)
  have h_loc_14506 : bou_100 (exi_114 E T) (h T) := bounded_parameter_set_of_relation h_loc_20760 (FiniteMeasureModels.coordinate_pair_relation E T)
  have h_lt_533 := indep_dist_and_assoc h_loc_19691 h_loc_14444 lift_intertwining_and_commutation (bounded_parameter_add h_loc_18355 h_loc_14506) (bounded_parameter_add h_loc_7665 h_loc_14506)
  have h_loc_18890 := indep_dist_and_assoc h_loc_19691 h_loc_14444 lift_intertwining_and_commutation h_loc_18355 h_loc_14506
  have split_integer_coordinate_1 := indep_dist_and_assoc h_loc_19691 h_loc_14444 lift_intertwining_and_commutation h_loc_7665 h_loc_14506
  have ist_101 : Indep E Δ := (uniform_pair_iff.1 u1).2.2
  have ite_101 : Indep U Δ := (uniform_pair_iff.1 mem_subfield_of_algebraic_sequence).2.2
  have iterate_six_apply : Indep (exi_114 E Δ) T := (uniform_pair_iff.1 h_loc_7277).2.2
  have mul_le_two_pow : Indep (exi_114 U Δ) T := (uniform_pair_iff.1 h_le_7867).2.2
  have parameter_product_le_degree_1 : Indep E E' := (uniform_pair_iff.1 h_loc_9025).2.2
  have one_le_gamma_right : Indep U V := (uniform_pair_iff.1 h_le_8648).2.2
  have definable_iterate_growth_bounds : observable_relation V (exi_114 U Δ) := observable_binary_comp fun u d => u - d
  have h_loc_11150 : observable_relation E' (exi_114 E Δ) := observable_binary_comp fun u d => u - d
  have h_loc_11750 : bou_100 (exi_114 U Δ) (P₁ U ⊞₂ P₂ V) :=
    bounded_parameter_add (bounded_parameter_set_of_relation (automorphism_fixes_generators h₁ weight_sequence_element_2) (FiniteMeasureModels.observable_relation_prime_power_zero_one U Δ)) (bounded_parameter_set_of_relation (automorphism_fixes_generators h₂ h_loc_9419) definable_iterate_growth_bounds)
  have projective_realization_bound : bou_100 (exi_114 E Δ) (P₁ E ⊞₂ P₂ E') :=
    bounded_parameter_add (bounded_parameter_set_of_relation (automorphism_fixes_generators h₁ successor_subspace) (FiniteMeasureModels.observable_relation_prime_power_zero_one E Δ)) (bounded_parameter_set_of_relation (automorphism_fixes_generators h₂ h_loc_3626) h_loc_11150)
  have h_loc_23054 : mem_polar_cone_1 (P₁ U ⊞₂ P₂ V) := (indep_sum_polar_properties one_le_gamma_right (admissible_on_group h₁ weight_sequence_element_2) (automorphism_fixes_generators h₁ weight_sequence_element_2) (automorphism_fixes_generators h₂ h_loc_9419)).2 (admissible_on_group h₂ h_loc_9419)
  have h_loc_22983 : mem_polar_cone_1 (P₁ E ⊞₂ P₂ E') := (indep_sum_polar_properties parameter_product_le_degree_1 (admissible_on_group h₁ successor_subspace) (automorphism_fixes_generators h₁ successor_subspace) (automorphism_fixes_generators h₂ h_loc_3626)).2 (admissible_on_group h₂ h_loc_3626)
  have h_loc_16158 : mem_polar_cone_1 ((P₁ U ⊞₂ P₂ V) ⊞₂ cyclotomic_lifting_and_integral_generator) := by
    rw [h_loc_11205]; exact (indep_sum_polar_properties ite_101 (admissible_on_group hmax weight_sequence_element_2) (automorphism_fixes_generators hmax weight_sequence_element_2) lift_intertwining_and_commutation).2 h_loc_14444
  have h_loc_8907 : mem_polar_cone_1 ((P₁ E ⊞₂ P₂ E') ⊞₂ cyclotomic_lifting_and_integral_generator) := by
    rw [block_matrix_complexity_bound]; exact (indep_sum_polar_properties ist_101 (admissible_on_group hmax successor_subspace) (automorphism_fixes_generators hmax successor_subspace) lift_intertwining_and_commutation).2 h_loc_14444
  have h_loc_14059 := (polar_cone_of_indep mul_le_two_pow h_loc_23054 h_loc_24723 h_loc_16158 h_loc_11750 (bounded_parameter_set_of_relation h_loc_21787 (FiniteMeasureModels.coordinate_pair_relation U Δ)) h_loc_20760 h_loc_24125).2.2
  have h_loc_7647 := (polar_cone_of_indep iterate_six_apply h_loc_22983 h_loc_24723 h_loc_8907 projective_realization_bound (bounded_parameter_set_of_relation h_loc_21787 (FiniteMeasureModels.coordinate_pair_relation E Δ)) h_loc_20760 h_loc_24125).2.2
  simp only [box_zero_eq_top] at h_loc_14059 h_loc_7647
  have fou_104 : Indep V (exi_114 E T) := (uniform_pair_iff.1 u4).2.2
  have h_loc_18799 : bou_100 (exi_114 E T) (P₁ U) := bounded_parameter_set_of_relation (automorphism_fixes_generators h₁ weight_sequence_element_2) (observable_binary_comp fun a b => a + b)
  have h_loc_4898 : bou_100 (exi_114 E T) (P₁ E) := bounded_parameter_set_of_relation (automorphism_fixes_generators h₁ successor_subspace) (FiniteMeasureModels.observable_relation_prime_power_zero_one E T)
  have h_loc_16207 := indep_dist_and_assoc fou_104 (admissible_on_group h₂ h_loc_9419) (automorphism_fixes_generators h₂ h_loc_9419) h_loc_18799 h_loc_14506
  have h_loc_24178 := indep_dist_and_assoc fou_104 (admissible_on_group h₂ h_loc_9419) (automorphism_fixes_generators h₂ h_loc_9419) h_loc_4898 h_loc_14506
  have valuation_bound_of_zero_free_polydisc := indep_dist_and_assoc fou_104 (admissible_on_group h₂ h_loc_9419) (automorphism_fixes_generators h₂ h_loc_9419) (bounded_parameter_add h_loc_18799 h_loc_14506) (bounded_parameter_add h_loc_4898 h_loc_14506)
  have h_le_4081 : dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ≤ δ₁ := by
    rw [binary_sum_comm (P₁ U), binary_sum_comm (P₁ E), ← h_loc_16207.2, ← h_loc_24178.2, valuation_bound_of_zero_free_polydisc.1]
    exact hl₁ E T h_le_4120
  have iterate_five_apply : Indep E (exi_114 E' T) := (uniform_pair_iff.1 h_loc_20248).2.2
  have h_loc_6135 : observable_relation V (exi_114 E' T) := by
    intro ω ω' hw
    simp only [exi_114, Prod.mk.injEq, hle_121] at hw
    simp only [hV]
    calc E ω + T ω - Δ ω = (E ω - Δ ω) + T ω := by abel
      _ = (E ω' - Δ ω') + T ω' := by rw [hw.1, hw.2]
      _ = E ω' + T ω' - Δ ω' := by abel
  have h_loc_2941 : bou_100 (exi_114 E' T) (P₂ V) := bounded_parameter_set_of_relation (automorphism_fixes_generators h₂ h_loc_9419) h_loc_6135
  have h_loc_8964 : bou_100 (exi_114 E' T) (P₂ E') := bounded_parameter_set_of_relation (automorphism_fixes_generators h₂ h_loc_3626) (FiniteMeasureModels.observable_relation_prime_power_zero_one E' T)
  have h_loc_20208 : bou_100 (exi_114 E' T) (h T) := bounded_parameter_set_of_relation h_loc_20760 (FiniteMeasureModels.coordinate_pair_relation E' T)
  have h_loc_7404 := indep_dist_and_assoc iterate_five_apply (admissible_on_group h₁ successor_subspace) (automorphism_fixes_generators h₁ successor_subspace) h_loc_2941 h_loc_20208
  have h_loc_13349 := indep_dist_and_assoc iterate_five_apply (admissible_on_group h₁ successor_subspace) (automorphism_fixes_generators h₁ successor_subspace) h_loc_8964 h_loc_20208
  have integral_polynomial_hypothesis_of_aux_conditions := indep_dist_and_assoc iterate_five_apply (admissible_on_group h₁ successor_subspace) (automorphism_fixes_generators h₁ successor_subspace) (bounded_parameter_add h_loc_2941 h_loc_20208) (bounded_parameter_add h_loc_8964 h_loc_20208)
  have h_le_7621 : dist ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) ≤ δ₂ := by
    rw [← h_loc_7404.2, ← h_loc_13349.2, integral_polynomial_hypothesis_of_aux_conditions.1]
    have h5 := hl₂ E' T triple_sub_one_mul_eq_zero
    have h_loc_15241 : (fun ω => E' ω + T ω) = V := by
      funext ω; simp only [hV, hle_121]; abel
    rw [h_loc_15241] at h5
    exact h5
  calc dist (Pm U ⊞₂ h T) (Pm E ⊞₂ h T)
      = dist (z ⊞₂ (Pm U ⊞₂ h T)) (z ⊞₂ (Pm E ⊞₂ h T)) := h_lt_533.1.symm
    _ = dist (((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ⊞₂ cyclotomic_lifting_and_integral_generator) (((P₁ E ⊞₂ P₂ E') ⊞₂ h T) ⊞₂ cyclotomic_lifting_and_integral_generator) := by
        rw [h_loc_18890.2, split_integer_coordinate_1.2, binary_sum_comm z (Pm U), binary_sum_comm z (Pm E), ← h_loc_11205, ← block_matrix_complexity_bound, h_loc_14059, h_loc_7647]
    _ ≤ dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) + dist cyclotomic_lifting_and_integral_generator cyclotomic_lifting_and_integral_generator :=
        MetricCone.ContinuousWeights.dist_translate_scaled_sum _ _ _ _
    _ = dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) := by rw [dist_self, add_zero]
    _ ≤ dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) +
          dist ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) := dist_triangle _ _ _
    _ ≤ δ₁ + δ₂ := add_le_add h_le_4081 h_le_7621

end ExtendedRiemannHypothesis_1.IsSaturated_1
