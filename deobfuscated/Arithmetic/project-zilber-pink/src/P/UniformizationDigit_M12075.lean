module
public import P.ModularEstimateOfDomination_M58996
public import P.LocalMeanSquareBound_M94726
public import P.PairedIntegralsEqDiagonal_M43883
public import P.PolynomialExpressionBoundMapOfMonomial_M47207
public import P.PairTransformApply_M66120
public import P.ReducePrimePowerLift_M09597
public import P.SumMemPowBound_M17572
public import P.ExistsChartForParameterFiber_M92508
public import P.FinsetSumCharacterCongr_M50030
public import P.ExistsBranchedFibersAndPullback_M63367
public import P.TendstoOfFlatValuationTransfer_M08107
public import P.FinitePolynomialSystemEstimate_M68863
public import P.DistLeOfRareResidueError_M22460
public import P.FinsetSumCharacterCongr_M81169
public import P.InvariantFormMemBoundedCone_M35367

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeMeasure_3
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 com_125.Cone


variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem profile_measurable_bounded_on_interval {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (i : ℕ) : measurable_bounded_on_fundamental_interval p (com_125.mat_100 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem uniformization_digit {m : ℕ} {E V : characteristic_locus → ZMod (p ^ m)} (hE : siegel_uniformization_1 (exi_114 E V)) {i : ℕ} (hi : i < m) :
    siegel_uniformization_1 (exi_114 (admissible_ray_of_local_bounds p i ∘ E) (admissible_ray_of_local_bounds p i ∘ V)) := by
  have h := siegel_uniformization_1.exists_integral_reindexing (siegel_uniformization_1.paired_local_ray_condition hE) (i := fun α : Fin 2 => (α, (⟨i, hi⟩ : Fin m)))
    (fun α β h => (Prod.ext_iff.1 h).1)
  refine uniformization_pair_of_ne.1 ?_
  convert h using 1
  funext ω α
  fin_cases α <;> rfl

theorem uniform_linear_combination {e f : characteristic_locus → ZMod p} (hE : siegel_uniformization_1 (exi_114 e f)) {b : ZMod p} (hb : b ≠ 0) (k : ZMod p) :
    siegel_uniformization_1 fun ω => b * e ω + k * f ω := by
  have h := number_field_zeta_condition.ResidueIntegration_1.siegel_uniformization_unit_shear (E := ![e, f]) (α := 0) (γ := 1) (siegel_uniformization_1.uniform_pair_to_vector hE) (by decide)
    (Ne.isUnit hb) k
  simpa using siegel_uniformization_1.tendsto_of_flat_valuation_transfer h 0

variable {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {a c : ℕ → ℝ → ℝ≥0} {E₁ E₂ : characteristic_locus → ZMod (p ^ (n + 1))}

theorem profile_successor_error (ha : nonnegative_function_family_bound (n + 1) a) (hc : nonnegative_function_family_bound n c) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    2 * ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a (m + 1) - c m)) (com_125.mat_100 p (a (m + 1) - c m)) ≤
      dist (sum_filtration_increments S (n + 1) a E₁ ⊞₂ sum_filtration_increments S (n + 1) c E₂)
        (sum_filtration_increments S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ sum_filtration_increments S (n + 1) c E₂) ^ 2 := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.meromorphic_data
  obtain ⟨A, hA⟩ := ha.2.1
  set ϱ : ℝ≥0 := A + 1 with h_arg_6095
  have h_loc_1054 : ∀ μ ∈ ima_100 p, a 0 μ ≤ ϱ := fun μ _ => (hA 0 μ).trans (le_add_of_nonneg_right zero_le_one)
  have hc1 : nonnegative_function_family_bound (n + 1) c := ⟨hc.1, hc.2.1, hc.2.2.1, fun m hm => hc.2.2.2 m (by omega)⟩
  set T : characteristic_locus → ZMod p := admissible_ray_of_local_bounds p n ∘ E₂ with hT
  set R : characteristic_locus → ZMod (p ^ n) := dist_le_of_rare_residue_error p n ∘ E₂ with hR
  set V : characteristic_locus → ZMod (p ^ (n + 1)) := fun ω => lift_residue_digit n (T ω) (R ω) with hV
  set L : characteristic_locus → ZMod (p ^ (n + 1)) := fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω with hL
  set L' : characteristic_locus → ZMod (p ^ (n + 1)) := fun ω => (β : ZMod (p ^ (n + 1))) * E₁ ω + κ * V ω with hL'
  set F : W.M.F := ϱ • witt_lift_matrix_condition W T with hF
  set has_bounded_polynomial_representation := sum_filtration_increments S (n + 1) a E₁ with hPa
  set projections_preserve_neg_eigenspace := sum_filtration_increments S (n + 1) c E₂ with hPc
  set h_loc_374 := sum_filtration_increments S (n + 1) a L with h_analytic_34
  set h_loc_24053 := sum_filtration_increments S (n + 1) a L' with h_arg_8697
  have number_field_polynomial_4 : siegel_uniformization_1 E₁ := hE.exists_level_three_translate
  have double_block_equiv_1 : siegel_uniformization_1 E₂ := hE.snd
  have padic_subfield_top := rare_residue_ray_composition (n := n) hE
  have h_loc_7157 := uniform_unit_residue_pair (n := n) hE β κ
  have h_loc_19736 := siegel_uniformization_rotate (n := n) hE
  have h_loc_23 : siegel_uniformization_1 T := padic_subfield_top.snd
  have h_loc_7275 : siegel_uniformization_1 R := padic_subfield_top.exists_level_three_translate.snd
  have h_loc_10340 : siegel_uniformization_1 V := h_loc_19736.snd
  have h_loc_4062 : siegel_uniformization_1 L := (PrimeResidueMeasures.siegel_uniformization_unit_shear hE β _).exists_level_three_translate
  have h_loc_7194 : siegel_uniformization_1 L' := h_loc_7157.exists_level_three_translate.exists_level_three_translate
  have exists_uniform_witt_bound_1 : ∀ {Γ : Type} {Z : characteristic_locus → Γ} {x y : W.M.F}, bou_100 Z x → bou_100 Z y → bou_100 Z (x ⊞₂ y) :=
    fun hx hy g hg => by rw [smul_box_add, hx g hg, hy g hg]
  have h_loc_15373 : bou_100 E₁ has_bounded_polynomial_representation := (equivariant_sum_filtration_increments S ha).eqv.exists_base_coordinates_of_galois_stable_line number_field_polynomial_4
  have h_loc_25041 : bou_100 R projections_preserve_neg_eigenspace := (filtration_sum_descends S hc (Nat.le_succ n) double_block_equiv_1).1
  have h_loc_227 : bou_100 L h_loc_374 := (equivariant_sum_filtration_increments S ha).eqv.exists_base_coordinates_of_galois_stable_line h_loc_4062
  have h_loc_18243 : bou_100 L' h_loc_24053 := (equivariant_sum_filtration_increments S ha).eqv.exists_base_coordinates_of_galois_stable_line h_loc_7194
  have arithmetic_parameter_bound_3 : bou_100 T F := ((equivariant_valuation_assignment (W := W)).eqv.smul ϱ).exists_base_coordinates_of_galois_stable_line h_loc_23
  have h_loc_20774 : mem_polar_cone_1 F := ((equivariant_valuation_assignment (W := W)).eqv.smul ϱ |>.exists_base_coordinates_of_galois_stable_line h_loc_23) |> fun _ => (equivariant_valuation_assignment.preserved_under_nonneg_shift T h_loc_23).smul ϱ
  have h_loc_2187 : mem_polar_cone_1 has_bounded_polynomial_representation := (equivariant_sum_filtration_increments S ha).preserved_under_nonneg_shift E₁ number_field_polynomial_4
  have h_loc_17481 : mem_polar_cone_1 projections_preserve_neg_eigenspace := (equivariant_sum_filtration_increments S hc1).preserved_under_nonneg_shift E₂ double_block_equiv_1
  have h_loc_11605 : observable_relation E₁ (exi_114 E₁ R) := fun _ _ h => congrArg Prod.fst h
  have h_loc_20010 : observable_relation R (exi_114 E₁ R) := fun _ _ h => congrArg Prod.snd h
  have h_loc_8796 : observable_relation L (exi_114 E₁ R) := observable_linear_combination _ _
  have h_loc_24926 : observable_relation T E₂ := fun _ _ h => by simp only [hT, Function.comp_apply, h]
  have h_loc_15896 : observable_relation R E₂ := fun _ _ h => by simp only [hR, Function.comp_apply, h]
  have h_loc_5314 : observable_relation L' (exi_114 L' T) := fun _ _ h => congrArg Prod.fst h
  have h_loc_7849 : observable_relation T (exi_114 L' T) := fun _ _ h => congrArg Prod.snd h
  have h_loc_9407 : Indep T (exi_114 E₁ R) := padic_subfield_top.alg_100.symm
  have h_loc_8413 : Indep R (exi_114 L' T) := h_loc_7157.alg_100.symm
  have h_loc_8757 : Indep L T := padic_subfield_top.alg_100.mono h_loc_8796 fun _ _ h => h
  have d0 : dist (F ⊞₂ (has_bounded_polynomial_representation ⊞₂ projections_preserve_neg_eigenspace)) (F ⊞₂ (h_loc_374 ⊞₂ projections_preserve_neg_eigenspace)) = dist (has_bounded_polynomial_representation ⊞₂ projections_preserve_neg_eigenspace) (h_loc_374 ⊞₂ projections_preserve_neg_eigenspace) :=
    (indep_dist_and_assoc h_loc_9407 h_loc_20774 arithmetic_parameter_bound_3 (exists_uniform_witt_bound_1 (h_loc_15373.mono h_loc_11605) (h_loc_25041.mono h_loc_20010)) (exists_uniform_witt_bound_1 (h_loc_227.mono h_loc_8796) (h_loc_25041.mono h_loc_20010))).1
  have exists_uniform_factorial_threshold : F ⊞₂ (has_bounded_polynomial_representation ⊞₂ projections_preserve_neg_eigenspace) = has_bounded_polynomial_representation ⊞₂ (F ⊞₂ projections_preserve_neg_eigenspace) := by
    rw [(indep_dist_and_assoc h_loc_9407 h_loc_20774 arithmetic_parameter_bound_3 (h_loc_15373.mono h_loc_11605) (h_loc_25041.mono h_loc_20010)).2, binary_sum_comm F has_bounded_polynomial_representation,
      ← (indep_dist_and_assoc hE.alg_100 h_loc_2187 h_loc_15373 (arithmetic_parameter_bound_3.mono h_loc_24926) (h_loc_25041.mono h_loc_15896)).2]
  have h_le_2234 : (fun ω => L ω + (κ : ZMod (p ^ (n + 1))) * ((T ω).val : ZMod (p ^ (n + 1)))) = L' := by
    funext ω
    simp only [hL, hL', hV, lift_residue_digit]
    rw [show (p : ZMod (p ^ (n + 1))) * κ * E₂ ω = κ * ((p : ZMod (p ^ (n + 1))) * E₂ ω) by ring, prime_mul_eq_up_reduction]
    simp only [hR, Function.comp_apply]
    ring
  have shift : h_loc_374 ⊞₂ F = h_loc_24053 ⊞₂ F := by
    have h := filtration_shift_eq S (fun t : ZMod p => (κ : ZMod (p ^ (n + 1))) * (t.val : ZMod (p ^ (n + 1)))) ha h_loc_1054 h_loc_4062 h_loc_8757
    rw [h_le_2234] at h
    exact h.symm
  have configuration_subgroup : F ⊞₂ (h_loc_374 ⊞₂ projections_preserve_neg_eigenspace) = h_loc_24053 ⊞₂ (F ⊞₂ projections_preserve_neg_eigenspace) := by
    rw [(indep_dist_and_assoc h_loc_9407 h_loc_20774 arithmetic_parameter_bound_3 (h_loc_227.mono h_loc_8796) (h_loc_25041.mono h_loc_20010)).2, binary_sum_comm F h_loc_374, shift]
    have h1 := (indep_dist_and_assoc h_loc_8413 h_loc_17481 h_loc_25041 (arithmetic_parameter_bound_3.mono h_loc_7849) (h_loc_18243.mono h_loc_5314)).2
    calc (h_loc_24053 ⊞₂ F) ⊞₂ projections_preserve_neg_eigenspace = projections_preserve_neg_eigenspace ⊞₂ (F ⊞₂ h_loc_24053) := by rw [binary_sum_comm, binary_sum_comm h_loc_24053 F]
      _ = (projections_preserve_neg_eigenspace ⊞₂ F) ⊞₂ h_loc_24053 := h1
      _ = h_loc_24053 ⊞₂ (F ⊞₂ projections_preserve_neg_eigenspace) := by rw [binary_sum_comm, binary_sum_comm        projections_preserve_neg_eigenspace F]
  set h_mem_1711 : ℕ → ℝ → ℝ≥0 := fun i => if i = 0 then (fun _ => ϱ) else com_125.mat_100 p (c (i - 1)) with h_arg_13929
  have h_loc_14981 : ∀ i, measurable_bounded_on_fundamental_interval p (h_mem_1711 i) := by
    intro i
    rcases i with _ | i
    · simp only [h_arg_13929, ite_true]
      exact ⟨measurable_const, ⟨ϱ, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩
    · simp only [h_arg_13929, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      exact profile_measurable_bounded_on_interval hc i
  have h_loc_11615 : admissible_ray_of_local_bounds p 0 ∘ V = T := funext fun ω => first_digit_lift _ _
  have h_loc_2673 : reduce_prime_power p n ∘ V = R := funext fun ω => reduce_prime_power_lift _ _
  have h_loc_8754 : ∀ i, admissible_ray_of_local_bounds p (i + 1) ∘ V = admissible_ray_of_local_bounds p i ∘ R := fun i => funext fun ω => by
    simp only [Function.comp_apply, hV]
    rw [← residue_digit_reduce_prime_power, reduce_prime_power_lift]
  have h_loc_22855 : siegel_uniformization_1 fun ω α => ![E₁, V] α ω := siegel_uniformization_1.uniform_pair_to_vector h_loc_19736
  obtain ⟨𝒦, h_loc_5357⟩ := exists_common_uniform_family D h_loc_22855
  have combine_residue_maps : F ⊞₂ residue_profile_mem D n (fun i => com_125.mat_100 p (c i)) R = residue_profile_mem D (n + 1) h_mem_1711 V := by
    have hb : ∀ i < n + 1, D.indicator_transform_at_six (h_mem_1711 i) (admissible_ray_of_local_bounds p i ∘ V) ∈ 𝒦 := fun i hi => by
      simpa using h_loc_5357.indicator_transform_at_six (h_loc_14981 i) 1 i hi
    unfold residue_profile_mem
    rw [PrimeAverages.sum_character_range_succ h_loc_5357.flat hb, h_loc_11615]
    congr 1
    · simp only [hF, h_arg_13929, ite_true]
      rw [show (fun _ : ℝ => ϱ) = ϱ • (fun _ : ℝ => (1 : ℝ≥0)) by funext; simp,
        CommonMeasureFamily.smul D (γ := fun _ => 1) ⟨measurable_const, ⟨1, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩ h_loc_23]
      rw [show (fun _ : ℝ => (1 : ℝ≥0)) = 1 from rfl, D.one T h_loc_23]
    · refine finset_sum_character_congr_1 fun i _ => ?_
      rw [h_loc_8754 i]
      simp [h_arg_13929]
  have h_cont_77 : projections_preserve_neg_eigenspace = sum_filtration_increments S n c R := (filtration_sum_descends S hc (Nat.le_succ n) double_block_equiv_1).2
  have h_loc_6173 : Indep T R := (Indep.mono padic_subfield_top.alg_100 h_loc_20010 fun _ _ h => h).symm
  have h_loc_8373 : bou_100 R (sum_filtration_increments S n c R) := by rw [← h_cont_77]; exact h_loc_25041
  have nb := PrimeAverages.square_bounds_translate h_loc_6173 h_loc_20774 arithmetic_parameter_bound_3 (invariant_form_mem_bounded_cone h_loc_7275).2 h_loc_8373
    ((residue_profile_equivariant (D := D) (profile_measurable_bounded_on_interval hc)).eqv.exists_base_coordinates_of_galois_stable_line h_loc_7275) ((n : ℝ≥0) / ϱ) (local_mean_square_bound S hc h_loc_7275)
  have e1 : invariant_form_matrix W (n + 1) V = ((n : ℝ≥0) / ϱ) • F ⊞₂ invariant_form_matrix W n R := by
    rw [(invariant_form_succ h_loc_10340).1, h_loc_11615, h_loc_2673, hF, smul_smul, div_mul_cancel₀ _ (by positivity : ϱ ≠ 0)]
  have n1 : PrimeLocalAnalysis.SquareCornerBounds (invariant_form_matrix W (n + 1) V) (F ⊞₂ projections_preserve_neg_eigenspace) (residue_profile_mem D (n + 1) h_mem_1711 V) := by
    rw [e1, h_cont_77, ← combine_residue_maps]
    exact nb
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt⟩
  set g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![(β : ZMod (p ^ (n + 1))), (κ : ZMod (p ^ (n + 1))); 0, 1]
    with hg
  set g₁ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![1, 0; 0, 1] with hg₁
  have invariant_form_functional : IsUnit g := (Matrix.isUnit_iff_isUnit_det _).2 (by simp [hg, Matrix.det_fin_two_of])
  have h_loc_22600 : IsUnit g₁ := (Matrix.isUnit_iff_isUnit_det _).2 (by simp [hg₁, Matrix.det_fin_two_of])
  have finite_dimensional_algebra_continuity : polynomial_expression_bound_map_of_monomials (g 0) ![E₁, V] = L' := by funext ω; simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, hg, hL']
  have weighted_unitary_estimate : polynomial_expression_bound_map_of_monomials (g 1) ![E₁, V] = V := by funext ω; simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, hg]
  have h_loc_18220 : polynomial_expression_bound_map_of_monomials (g₁ 0) ![E₁, V] = E₁ := by funext ω; simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, hg₁]
  have height_one_pair_eq_normalized_log_height : polynomial_expression_bound_map_of_monomials (g₁ 1) ![E₁, V] = V := by funext ω; simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, hg₁]
  have reduce_prime_power_mod_prime : admissible_ray_of_local_bounds p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [admissible_ray_of_local_bounds]
  have h_loc_1862 : admissible_ray_of_local_bounds p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by simp [admissible_ray_of_local_bounds, ZMod.val_one]
  have h_ne_zero_985 : ∀ i, linear_combination_digit i (g 0) ![E₁, V] = fun ω => admissible_ray_of_local_bounds p 0 (β : ZMod (p ^ (n + 1))) * admissible_ray_of_local_bounds p i (E₁ ω) +
      admissible_ray_of_local_bounds p 0 (κ : ZMod (p ^ (n + 1))) * admissible_ray_of_local_bounds p i (V ω) := by
    intro i; funext ω; simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, hg]
  have h_loc_21237 : ∀ i, linear_combination_digit i (g 1) ![E₁, V] = admissible_ray_of_local_bounds p i ∘ V := by
    intro i; funext ω; simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, hg, reduce_prime_power_mod_prime, h_loc_1862]
  have h_loc_7285 : ∀ i, linear_combination_digit i (g₁ 0) ![E₁, V] = admissible_ray_of_local_bounds p i ∘ E₁ := by
    intro i; funext ω; simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, hg₁, reduce_prime_power_mod_prime, h_loc_1862]
  have h_loc_21737 : ∀ i, linear_combination_digit i (g₁ 1) ![E₁, V] = admissible_ray_of_local_bounds p i ∘ V := by
    intro i; funext ω; simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, hg₁, reduce_prime_power_mod_prime, h_loc_1862]
  have h_loc_9469 : observable_relation T V := fun ω ω' h => by
    have := congrArg (admissible_ray_of_local_bounds p 0) h
    simpa [hV, first_digit_lift] using this
  have h_loc_22312 : observable_relation R V := fun ω ω' h => by
    have := congrArg (reduce_prime_power p n) h
    simpa [hV, reduce_prime_power_lift] using this
  have definable_iterate_growth_bounds : bou_100 V (F ⊞₂ projections_preserve_neg_eigenspace) := exists_uniform_witt_bound_1 (arithmetic_parameter_bound_3.mono h_loc_9469) (h_loc_25041.mono h_loc_22312)
  set γ : Fin 2 → ℕ → ℝ → ℝ≥0 := ![fun i => com_125.mat_100 p (a i), h_mem_1711] with h_arg_3359
  have hγ : ∀ α i, measurable_bounded_on_fundamental_interval p (γ α i) := by
    intro α i
    fin_cases α
    · exact profile_measurable_bounded_on_interval ha i
    · exact h_loc_14981 i
  have h_loc_3463 := exists_chart_for_parameter_fiber h_loc_22855 g invariant_form_functional γ hγ ![h_loc_24053, F ⊞₂ projections_preserve_neg_eigenspace]
    (by intro α; fin_cases α
        · simpa [finite_dimensional_algebra_continuity] using h_loc_18243
        · simpa [weighted_unitary_estimate] using definable_iterate_growth_bounds)
    (by intro α; fin_cases α
        · simpa [finite_dimensional_algebra_continuity, h_arg_3359] using local_mean_square_bound S ha h_loc_7194
        · simpa [weighted_unitary_estimate, h_arg_3359] using n1) hp
  have complex_of_rooted_direction_system := exists_chart_for_parameter_fiber h_loc_22855 g₁ h_loc_22600 γ hγ ![has_bounded_polynomial_representation, F ⊞₂ projections_preserve_neg_eigenspace]
    (by intro α; fin_cases α
        · simpa [h_loc_18220] using h_loc_15373
        · simpa [height_one_pair_eq_normalized_log_height] using definable_iterate_growth_bounds)
    (by intro α; fin_cases α
        · simpa [h_loc_18220, h_arg_3359] using local_mean_square_bound S ha number_field_polynomial_4
        · simpa [height_one_pair_eq_normalized_log_height, h_arg_3359] using n1) hp
  rw [PrimeIndexedMeasures.sum_eq_pair_add_sum_erase, PrimeIndexedMeasures.sum_eq_pair_add_sum_erase] at complex_of_rooted_direction_system h_loc_3463
  simp only [h_ne_zero_985, h_loc_21237, h_loc_7285, h_loc_21737, h_arg_3359, Matrix.cons_val_zero, Matrix.cons_val_one] at complex_of_rooted_direction_system h_loc_3463
  set Y := prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) (fun i => D.indicator_transform_at_six (com_125.mat_100 p (a i)) (admissible_ray_of_local_bounds p i ∘ E₁)) ⊞₂
    prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) (fun i => D.indicator_transform_at_six (h_mem_1711 i) (admissible_ray_of_local_bounds p i ∘ V)) with hY
  set Y' := prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) (fun i => D.indicator_transform_at_six (com_125.mat_100 p (a i)) fun ω =>
      admissible_ray_of_local_bounds p 0 (β : ZMod (p ^ (n + 1))) * admissible_ray_of_local_bounds p i (E₁ ω) + admissible_ray_of_local_bounds p 0 (κ : ZMod (p ^ (n + 1))) * admissible_ray_of_local_bounds p i (V ω)) ⊞₂
    prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) (fun i => D.indicator_transform_at_six (h_mem_1711 i) (admissible_ray_of_local_bounds p i ∘ V)) with hY'
  obtain ⟨B, hB⟩ := siegel_uniformization_1.exists_filtered_generators h_loc_22855
  obtain ⟨h_arg_3910, adj_100, -, -, -, mul_ad_eq_zero_of_weights⟩ := observable_family_satisfies_evaluation (W := W) h_loc_22855 hB
  have finite_intersection_property : ∀ (s : Finset ℕ) (u : ℕ → W.M.F), (∀ i ∈ s, Mri_100.weighted_witt_matrix_condition (observable_family_value W (n + 1) ![E₁, V]) h_arg_3910 (u i)) →
      Mri_100.weighted_witt_matrix_condition (observable_family_value W (n + 1) ![E₁, V]) h_arg_3910 (prime_power_fiber_scaling_finset_sum s u) := by
    intro s u hu
    unfold prime_power_fiber_scaling_finset_sum
    have key : ∀ l : List ℕ, (∀ i ∈ l, Mri_100.weighted_witt_matrix_condition (observable_family_value W (n + 1) ![E₁, V]) h_arg_3910 (u i)) →
        Mri_100.weighted_witt_matrix_condition (observable_family_value W (n + 1) ![E₁, V]) h_arg_3910 ((l.map u).foldr (· ⊞₂ ·) 0) := by
      intro l
      induction l with
      | nil => intro _; simpa using adj_100.weighted_matrix_condition_smul_2 adj_100.weighted_matrix_condition_self 0
      | cons x l ih =>
        intro h
        simp only [List.map_cons, List.foldr_cons]
        exact adj_100.weighted_matrix_condition_add_2 (h x (by simp)) (ih fun i hi => h i (by simp [hi]))
    exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)
  have h_lt_1272 : ∀ i < n + 1, ∀ (δ : ℝ → ℝ≥0), measurable_bounded_on_fundamental_interval p δ → ∀ f : characteristic_locus → ZMod p, siegel_uniformization_1 f →
      observable_relation f (fun ω α => admissible_ray_of_local_bounds p i (![E₁, V] α ω)) →
      Mri_100.weighted_witt_matrix_condition (observable_family_value W (n + 1) ![E₁, V]) h_arg_3910 (D.indicator_transform_at_six δ f) :=
    fun i hi δ hδ f hf hfo => mul_ad_eq_zero_of_weights i hi _ (((D.equivariant_filtration_assignment_of_approx hδ).eqv.exists_base_coordinates_of_galois_stable_line hf).mono hfo)
  have h_lt_56 : ∀ i < n + 1, siegel_uniformization_1 (exi_114 (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ V)) := fun i hi => uniformization_digit h_loc_19736 hi
  have h_loc_17179 : ∀ i, observable_relation (admissible_ray_of_local_bounds p i ∘ E₁) (fun ω α => admissible_ray_of_local_bounds p i (![E₁, V] α ω)) := fun i ω ω' h => by
    simpa using congrFun h 0
  have h_loc_22303 : ∀ i, observable_relation (admissible_ray_of_local_bounds p i ∘ V) (fun ω α => admissible_ray_of_local_bounds p i (![E₁, V] α ω)) := fun i ω ω' h => by
    simpa using congrFun h 1
  have h_loc_6726 : ∀ i (b k : ZMod p), observable_relation (fun ω => b * admissible_ray_of_local_bounds p i (E₁ ω) + k * admissible_ray_of_local_bounds p i (V ω))
      (fun ω α => admissible_ray_of_local_bounds p i (![E₁, V] α ω)) := fun i b k ω ω' h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    simp only [h0, h1]
  have weighted_coefficient_identity_1 : Mri_100.weighted_witt_matrix_condition (observable_family_value W (n + 1) ![E₁, V]) h_arg_3910
      (prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun i => D.indicator_transform_at_six (h_mem_1711 i) (admissible_ray_of_local_bounds p i ∘ V)) :=
    finite_intersection_property _ _ fun i hi => h_lt_1272 i (Finset.mem_range.1 hi) _ (h_loc_14981 i) _ (h_lt_56 i (Finset.mem_range.1 hi)).snd (h_loc_22303 i)
  have kY : Mri_100.weighted_witt_matrix_condition (observable_family_value W (n + 1) ![E₁, V]) h_arg_3910 Y :=
    adj_100.weighted_matrix_condition_add_2 (finite_intersection_property _ _ fun i hi => h_lt_1272 i (Finset.mem_range.1 hi) _ (profile_measurable_bounded_on_interval ha i) _
      (h_lt_56 i (Finset.mem_range.1 hi)).exists_level_three_translate (h_loc_17179 i)) weighted_coefficient_identity_1
  have h_loc_18899 : Mri_100.weighted_witt_matrix_condition (observable_family_value W (n + 1) ![E₁, V]) h_arg_3910 Y' :=
    adj_100.weighted_matrix_condition_add_2 (finite_intersection_property _ _ fun i hi => h_lt_1272 i (Finset.mem_range.1 hi) _ (profile_measurable_bounded_on_interval ha i) _
      (uniform_linear_combination (h_lt_56 i (Finset.mem_range.1 hi)) (first_digit_unit_ne_zero β) _) (h_loc_6726 i _ _)) weighted_coefficient_identity_1
  have lift_radius : weighted_pairing (observable_family_value W (n + 1) ![E₁, V]) (has_bounded_polynomial_representation ⊞₂ (F ⊞₂ projections_preserve_neg_eigenspace)) (h_loc_24053 ⊞₂ (F ⊞₂ projections_preserve_neg_eigenspace)) = dist Y Y' := by
    rw [complex_of_rooted_direction_system.weighted_dist_eq_dist_map, weighted_pairing_comm, h_loc_3463.weighted_dist_eq_dist_map, weighted_pairing_comm, weighted_pairing_eq_dist_1 adj_100 kY h_loc_18899]
  have key : dist Y Y' ^ 2 =
      ∑ i ∈ Finset.range (n + 1), 2 * ∫ μ, ((com_125.mat_100 p (a i) μ - h_mem_1711 i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m :=
    dist_sum_projective_le D h_loc_19736 (first_digit_unit_ne_zero β) (first_digit_unit_ne_zero κ) (profile_measurable_bounded_on_interval ha) h_loc_14981
  have arith : ∑ i ∈ Finset.range (n + 1), 2 * ∫ μ, ((com_125.mat_100 p (a i) μ - h_mem_1711 i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m =
      2 * ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a (m + 1) - c m)) (com_125.mat_100 p (a (m + 1) - c m)) := by
    rw [CommonMeasureFamily.measure_eq_real_line D hp, Finset.sum_range_succ', Finset.mul_sum]
    have h0 : ∫ μ, ((com_125.mat_100 p (a 0) μ - h_mem_1711 0 μ : ℝ≥0) : ℝ) ^ 2 ∂rea_101 p = 0 := by
      have : ∀ μ, com_125.mat_100 p (a 0) μ - h_mem_1711 0 μ = 0 := fun μ => by
        simp only [h_arg_13929, ite_true]
        exact tsub_eq_zero_of_le ((Set.indicator_le_self _ _ μ).trans
          ((hA 0 μ).trans (le_add_of_nonneg_right zero_le_one)))
      simp [this]
    rw [h0, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    unfold pri_101
    congr 1
    funext μ
    simp only [h_arg_13929, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    by_cases h : μ ∈ ima_100 p
    · simp [com_125.mat_100, Set.indicator_of_mem h, sq]
    · simp [com_125.mat_100, Set.indicator_of_notMem h]
  have hd : dist Y Y' ≤ dist (has_bounded_polynomial_representation ⊞₂ (F ⊞₂ projections_preserve_neg_eigenspace)) (h_loc_24053 ⊞₂ (F ⊞₂ projections_preserve_neg_eigenspace)) := lift_radius ▸ projected_distance_le_dist _ _ _
  calc 2 * ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a (m + 1) - c m)) (com_125.mat_100 p (a (m + 1) - c m))
      = dist Y Y' ^ 2 := by rw [key, arith]
    _ ≤ dist (has_bounded_polynomial_representation ⊞₂ (F ⊞₂ projections_preserve_neg_eigenspace)) (h_loc_24053 ⊞₂ (F ⊞₂ projections_preserve_neg_eigenspace)) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
    _ = dist (has_bounded_polynomial_representation ⊞₂ projections_preserve_neg_eigenspace) (h_loc_374 ⊞₂ projections_preserve_neg_eigenspace) ^ 2 := by rw [← exists_uniform_factorial_threshold, ← configuration_subgroup, d0]

end com_125.PrimeMeasure_3
