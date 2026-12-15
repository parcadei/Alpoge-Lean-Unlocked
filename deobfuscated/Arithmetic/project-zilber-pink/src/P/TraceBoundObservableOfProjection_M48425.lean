module
public import P.ArithmeticFunctionFamily_M65123
import P.ExistsBoundedIndexSpanningFamily_M74352
import P.IndependentObservableTransfer_M03597
import P.ResidualAddSingle_M95206
import P.EventuallyNormSubFderivLeSecondVariabl_M70818
import P.ExistsDerivationOverAlgebraicExtension_M42796
import P.UniformizationPairIff_M90663
import P.MeasureLiftAddErrorLe_M30674
import P.ExistsUniformAdjointResidualBound_M84161
import P.DependsOnSinglePrimeIndex_M11481
import P.EntropyLeOfObservable_M67268
import P.ExistsUniformTraceBound_M17797
import P.SiegelUniformizationCompEquiv_M36267
import P.BoundedParameterSetOfLoc_M68071

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125.Field



open LocalVolume_4

namespace FlatUltrafilterModel.PrimeIndexedIdealData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ}
  (T : w.PrimeIndexedIdealData ω Y ζ)

theorem siegel_uniformization_galois_lift (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    siegel_uniformization_1 (T.galois_coordinate_lift β N') := by
  have hM := two_le_integral_size_bound w hY hN
  haveI : NeZero (w.integral_size_bound Y N') := ⟨by omega⟩
  have h : siegel_uniformization_1 (exi_114 (exists_geometric_bound_of_generators Y 0) (exists_geometric_bound_of_generators (w.integral_size_bound Y N') 1)) :=
    uniform_pair_iff.2 ⟨ResidueSums.uniformization_of_modulus_ge_two hY 0, ResidueSums.uniformization_of_modulus_ge_two hM 1, ResidueSums.indep_coordinate_rest (factorial_exp_bound_ne (by norm_num))⟩
  exact siegel_uniformization_comp_equiv h (T.exists_bounded_degree_map β N')

theorem uniform_galois_residue_coordinates (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    siegel_uniformization_1 (T.galois_residue_coordinates β N') := by
  have hM := two_le_integral_size_bound w hY hN
  haveI : NeZero (w.integral_size_bound Y N') := ⟨by omega⟩
  have h : siegel_uniformization_1 (exi_114 (exists_geometric_bound_of_generators Y 0) (exists_geometric_bound_of_generators (w.integral_size_bound Y N') 2)) :=
    uniform_pair_iff.2 ⟨ResidueSums.uniformization_of_modulus_ge_two hY 0, ResidueSums.uniformization_of_modulus_ge_two hM 2, ResidueSums.indep_coordinate_rest (factorial_exp_bound_ne (by norm_num))⟩
  exact siegel_uniformization_comp_equiv h (T.exists_bounded_degree_map β N')

theorem trace_bound_observable_of_projection (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    observable_relation (fin_110 (w.prime_index_window_1 Y N')) (exi_114 (T.galois_coordinate_lift β N') (T.galois_residue_coordinates β N')) := by
  have hM := two_le_integral_size_bound w hY hN
  haveI : NeZero (w.integral_size_bound Y N') := ⟨by omega⟩
  intro o o' h
  have h1 : T.galois_coordinate_lift β N' o = T.galois_coordinate_lift β N' o' := congrArg Prod.fst h
  have h2 : T.galois_residue_coordinates β N' o = T.galois_residue_coordinates β N' o' := congrArg Prod.snd h
  have e1 : (exists_geometric_bound_of_generators Y 0 o, exists_geometric_bound_of_generators (w.integral_size_bound Y N') 1 o) = (exists_geometric_bound_of_generators Y 0 o', exists_geometric_bound_of_generators (w.integral_size_bound Y N') 1 o') :=
    (T.exists_bounded_degree_map β N').injective h1
  have e2 : (exists_geometric_bound_of_generators Y 0 o, exists_geometric_bound_of_generators (w.integral_size_bound Y N') 2 o) = (exists_geometric_bound_of_generators Y 0 o', exists_geometric_bound_of_generators (w.integral_size_bound Y N') 2 o') :=
    (T.exists_bounded_degree_map β N').injective h2
  simp only [Prod.mk.injEq] at e1 e2
  funext ⟨m, hm⟩
  simp only [FlatUltrafilterModel.prime_index_window_1, com_125.prime_index_window, Finset.mem_insert, Finset.mem_singleton] at hm
  show o m = o' m
  rcases hm with rfl | rfl | rfl
  · have e := e1.1
    rw [ResidueSums.bounded_residue_coordinates_unique hY, ResidueSums.bounded_residue_coordinates_unique hY] at e
    exact (ResidueSums.thr_101 _ _).injective e
  · have e := e1.2
    rw [ResidueSums.bounded_residue_coordinates_unique hM, ResidueSums.bounded_residue_coordinates_unique hM] at e
    exact (ResidueSums.thr_101 _ _).injective e
  · have e := e2.2
    rw [ResidueSums.bounded_residue_coordinates_unique hM, ResidueSums.bounded_residue_coordinates_unique hM] at e
    exact (ResidueSums.thr_101 _ _).injective e

theorem loc_auxiliary_coordinate (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (i : Fin 2) : Loc (T.V β N' i) := by
  have hU := auxiliary_observable_relation T β N'
  have hU' := auxiliary_observable_of_spanning_family T β N'
  fin_cases i
  · exact (loc_bounded_spanning_family Y (w.integral_size_bound Y N')).smooth_curve_pair_function hU
  · refine (loc_bounded_spanning_family Y (w.integral_size_bound Y N')).smooth_curve_pair_function fun o o' h => ?_
    simp only [FlatUltrafilterModel.PrimeIndexedIdealData.V, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hU o o' h, hU' o o' h]

theorem projection_family_factors (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) : observable_relation (T.Ari_100 β N' l) (fin_110 (w.prime_index_window_1 Y N')) := by
  have hf := arithmetic_family_observable T β N' l
  intro o o' h
  refine hf o o' ?_
  have g : ∀ (q k : ℕ), sum_sq_norm_inner_matrix_mul_vec_eq q k ∈ w.prime_index_window_1 Y N' → exists_geometric_bound_of_generators q k o = exists_geometric_bound_of_generators q k o' := by
    intro q k hk
    have := congrFun h ⟨sum_sq_norm_inner_matrix_mul_vec_eq q k, hk⟩
    simp only [exists_geometric_bound_of_generators]
    exact congrArg (fun x : Fin _ => ((x : ℕ) : ZMod q)) this
  have m0 : sum_sq_norm_inner_matrix_mul_vec_eq Y 0 ∈ w.prime_index_window_1 Y N' := by simp [FlatUltrafilterModel.prime_index_window_1, com_125.prime_index_window]
  have m1 : sum_sq_norm_inner_matrix_mul_vec_eq (w.integral_size_bound Y N') 1 ∈ w.prime_index_window_1 Y N' := by simp [FlatUltrafilterModel.prime_index_window_1, com_125.prime_index_window]
  have dot_product_singleton_words : sum_sq_norm_inner_matrix_mul_vec_eq (w.integral_size_bound Y N') 2 ∈ w.prime_index_window_1 Y N' := by simp [FlatUltrafilterModel.prime_index_window_1, com_125.prime_index_window]
  simp only [exi_200, exi_114, g _ _ m0, g _ _ m1, g _ _ dot_product_singleton_words]

open number_field_zeta_condition.ResidueDistributions in
theorem arithmetic_family_norm_le {K : Type} [Field K] (W : NormalizedMeasureAction K) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N']
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (l : Bool × 𝓞 L) :
    isi_100 (witt_lift_matrix_condition W (T.Ari_100 β N' l)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * w.integral_size_bound Y N')) := by
  have hM := two_le_integral_size_bound w hY hN
  haveI : NeZero (w.integral_size_bound Y N') := ⟨by omega⟩
  set M := w.integral_size_bound Y N' with h_arg_5284
  have hloc := loc_bounded_spanning_family Y M
  have hf := arithmetic_family_observable T β N' l
  have h_le_6454 : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hH : Ari_102.PrimeLocalAnalysis.H (exi_200 Y M) ≤ 2 * Real.log ((Y : ℝ) * M) := by
    have h := entropy_le_log_card hloc
    have hc : (Fintype.card (ZMod Y × ZMod M × ZMod M) : ℝ) = (Y : ℝ) * M * M := by
      simp [ZMod.card, mul_assoc]
    rw [hc] at h
    have e1 : Real.log ((Y : ℝ) * M * M) = Real.log Y + Real.log M + Real.log M := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have e2 : Real.log ((Y : ℝ) * M) = Real.log Y + Real.log M :=
      Real.log_mul (by positivity) (by positivity)
    rw [e1] at h
    rw [e2]
    nlinarith [Real.log_nonneg h_le_6454, Real.log_nonneg hM1]
  have e := local_value_sq_eq (W := W) (hloc.smooth_curve_pair_function hf)
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact (entropy_le_of_observable hloc hf).trans hH))

theorem exists_negating_reindexing (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g (T.V β N' 0) = (fun o => T.V β N' 0 o + T.V β N' 1 o) ∧
      prime_power_lift_condition_reindex g (T.V β N' 1) = fun o => -T.V β N' 1 o := by
  classical
  set M := w.integral_size_bound Y N' with h_arg_5284
  let τ : ℕ → Equiv.Perm ℕ := fun k => if k = M - 2 then Equiv.swap 1 2 else 1
  have inv : ∀ n, permute_prime_index τ (permute_prime_index τ n) = n := by
    rintro ⟨a, b⟩
    by_cases h : a = M - 2
    · (simp only [permute_prime_index, τ, h, ↓reduceIte, Equiv.swap_apply_self]; try rfl)
    · (simp only [permute_prime_index, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have fix : ∀ n ∉ ({sum_sq_norm_inner_matrix_mul_vec_eq M 1, sum_sq_norm_inner_matrix_mul_vec_eq M 2} : Finset prime_measure_index), permute_prime_index τ n = n := by
    rintro ⟨a, b⟩ hn
    by_cases h : a = M - 2
    · subst h
      have h1 : b ≠ 1 := by rintro rfl; exact hn (Finset.mem_insert_self _ _)
      have h2 : b ≠ 2 := by
        rintro rfl; exact hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (simp only [permute_prime_index, τ, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h1 h2]; try rfl)
    · (simp only [permute_prime_index, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  let g : residue_coordinate_space := ⟨coordinatewise_perm τ, ⟨_, FiniteMeasureModels.renaming_of_fixed_complement inv fix⟩⟩
  have hc : ∀ (q l : ℕ) (o : characteristic_locus), prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators q l) o = ((o (permute_prime_index τ (sum_sq_norm_inner_matrix_mul_vec_eq q l)) : ℕ) : ZMod q) := by
    intro q l o
    simp only [prime_power_lift_condition_reindex, Function.comp, exists_geometric_bound_of_generators, g]
    rw [FiniteMeasureModels.coordinate_perm_symm_apply]
  have e1 : permute_prime_index τ (sum_sq_norm_inner_matrix_mul_vec_eq M 1) = sum_sq_norm_inner_matrix_mul_vec_eq M 2 := by
    (simp only [permute_prime_index, sum_sq_norm_inner_matrix_mul_vec_eq, τ, ↓reduceIte, Equiv.swap_apply_left]; try rfl)
  have e2 : permute_prime_index τ (sum_sq_norm_inner_matrix_mul_vec_eq M 2) = sum_sq_norm_inner_matrix_mul_vec_eq M 1 := by
    (simp only [permute_prime_index, sum_sq_norm_inner_matrix_mul_vec_eq, τ, ↓reduceIte, Equiv.swap_apply_right]; try rfl)
  have e0 : permute_prime_index τ (sum_sq_norm_inner_matrix_mul_vec_eq Y 0) = sum_sq_norm_inner_matrix_mul_vec_eq Y 0 := by
    by_cases h : Y - 2 = M - 2
    · (simp only [permute_prime_index, sum_sq_norm_inner_matrix_mul_vec_eq, τ, h, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne (by norm_num : (0 : ℕ) ≠ 1) (by norm_num : (0 : ℕ) ≠ 2)]; try rfl)
    · (simp only [permute_prime_index, sum_sq_norm_inner_matrix_mul_vec_eq, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have h1 : ∀ o, exists_geometric_bound_of_generators M 1 (g.1.symm o) = exists_geometric_bound_of_generators M 2 o := by
    intro o
    have := hc M 1 o
    rw [e1] at this
    rw [show exists_geometric_bound_of_generators M 1 (g.1.symm o) = prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators M 1) o from rfl, this]
    rfl
  have h2 : ∀ o, exists_geometric_bound_of_generators M 2 (g.1.symm o) = exists_geometric_bound_of_generators M 1 o := by
    intro o
    have := hc M 2 o
    rw [e2] at this
    rw [show exists_geometric_bound_of_generators M 2 (g.1.symm o) = prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators M 2) o from rfl, this]
    rfl
  have h0 : ∀ o, exists_geometric_bound_of_generators Y 0 (g.1.symm o) = exists_geometric_bound_of_generators Y 0 o := by
    intro o
    have := hc Y 0 o
    rw [e0] at this
    rw [show exists_geometric_bound_of_generators Y 0 (g.1.symm o) = prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators Y 0) o from rfl, this]
    rfl
  have hU : ∀ o, T.U β N' (g.1.symm o) = T.U' β N' o := by
    intro o
    show exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (T.exists_bounded_degree_map β N' (exists_geometric_bound_of_generators Y 0 (g.1.symm o), exists_geometric_bound_of_generators M 1 (g.1.symm o))) =
      exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (T.exists_bounded_degree_map β N' (exists_geometric_bound_of_generators Y 0 o, exists_geometric_bound_of_generators M 2 o))
    rw [h0 o, h1 o]
  have hU' : ∀ o, T.U' β N' (g.1.symm o) = T.U β N' o := by
    intro o
    show exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (T.exists_bounded_degree_map β N' (exists_geometric_bound_of_generators Y 0 (g.1.symm o), exists_geometric_bound_of_generators M 2 (g.1.symm o))) =
      exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (T.exists_bounded_degree_map β N' (exists_geometric_bound_of_generators Y 0 o, exists_geometric_bound_of_generators M 1 o))
    rw [h0 o, h2 o]
  refine ⟨g, ?_, ?_⟩
  · funext o
    show T.V β N' 0 (g.1.symm o) = T.V β N' 0 o + T.V β N' 1 o
    simp only [FlatUltrafilterModel.PrimeIndexedIdealData.V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hU]
    ring
  · funext o
    show T.V β N' 1 (g.1.symm o) = -T.V β N' 1 o
    simp only [FlatUltrafilterModel.PrimeIndexedIdealData.V, Matrix.cons_val_one, Matrix.cons_val_fin_one, hU, hU']
    ring

theorem exists_prime_power_coordinate_pair (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') {P : Nat.Primes}
    (hP : P ∈ w.GermExpressionBound) (h_loc_12612 : Y < (P : ℕ)) {n : ℕ} (hmN : (P : ℕ) ^ n ≤ N') :
    ∃ E : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n), siegel_uniformization_1 (exi_114 (E 0) (E 1)) ∧
      Indep (E 1) (exi_114 (T.V β N' 0) (E 0)) ∧
      ∀ i, thi_100 (fun o => E i o ≠ w.pow_100 P n (T.V β N' i o)) ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
  classical
  have hM := two_le_integral_size_bound w hY hN
  haveI : NeZero (w.integral_size_bound Y N') := ⟨by omega⟩
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  set M := w.integral_size_bound Y N' with h_arg_5284
  obtain ⟨h_loc_2542, h_loc_11073⟩ := (FlatUltrafilterModel.exists_prime_power_coordinate_pair w hP (n := n) (β := β) (T.siegel_uniformization_galois_lift β hY hN)).choose_spec
  set E₀ := (FlatUltrafilterModel.exists_prime_power_coordinate_pair w hP (n := n) (β := β) (T.siegel_uniformization_galois_lift β hY hN)).choose
  set R₀ : characteristic_locus → ZMod ((P : ℕ) ^ n) := fun o => w.pow_100 P n (T.U β N' o) with hR₀
  have h_loc_18758 : observable_relation R₀ (exi_200 Y M) := fun o o' h => by
    simp only [hR₀]
    rw [auxiliary_observable_relation T β N' o o' h]
  have h_loc_2642 : Loc R₀ := (loc_bounded_spanning_family Y M).smooth_curve_pair_function h_loc_18758
  obtain ⟨inverse_matrix_relations, U₁, hdis, h_arg_27, -, h_arg_3641, h_finite_36⟩ :=
    ResidueSums.exists_disjoint_independent_frame (Z := fun _ : characteristic_locus => ()) h_loc_2642 h_loc_2542 (ResidueSums.indep_const_of_loc h_loc_2542.1) (w.prime_index_window_1 Y N')
  set W := exi_114 (exi_114 (exists_geometric_bound_of_generators Y 0) (exists_geometric_bound_of_generators M 1)) (fin_110 U₁) with h_loc_14994
  have h_loc_10786 : DependsOn W ((({sum_sq_norm_inner_matrix_mul_vec_eq Y 0} ∪ {sum_sq_norm_inner_matrix_mul_vec_eq M 1}) ∪ U₁ : Finset prime_measure_index) : Set prime_measure_index) :=
    FiniteMeasureModels.depends_on_pair_union
      (FiniteMeasureModels.depends_on_pair_union (ResidueSums.depends_on_single_prime_index Y 0) (ResidueSums.depends_on_single_prime_index M 1))
      (FiniteMeasureModels.finite_coordinate_projection_depends_on U₁)
  have h_loc_20003 : Loc W := ⟨_, h_loc_10786⟩
  have h_ne_zero_373 : sum_sq_norm_inner_matrix_mul_vec_eq M 2 ∈ w.prime_index_window_1 Y N' := by simp [FlatUltrafilterModel.prime_index_window_1, com_125.prime_index_window, h_arg_5284]
  have h2U : sum_sq_norm_inner_matrix_mul_vec_eq M 2 ∉ U₁ := Finset.disjoint_left.1 hdis h_ne_zero_373
  have h_le_2645 : Indep (exists_geometric_bound_of_generators M 2) W := by
    refine indep_of_disjoint_supports (ResidueSums.depends_on_single_prime_index M 2) h_loc_10786 ?_
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨⟨factorial_exp_bound_ne (by norm_num), factorial_exp_bound_ne (by norm_num)⟩, h2U⟩
  have h_loc_12687 : observable_relation R₀ W := fun o o' h => by
    have h0 : exists_geometric_bound_of_generators Y 0 o = exists_geometric_bound_of_generators Y 0 o' := congrArg (fun x => x.1.1) h
    have h1 : exists_geometric_bound_of_generators M 1 o = exists_geometric_bound_of_generators M 1 o' := congrArg (fun x => x.1.2) h
    show w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (T.exists_bounded_degree_map β N' (exists_geometric_bound_of_generators Y 0 o, exists_geometric_bound_of_generators M 1 o))) =
      w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (T.exists_bounded_degree_map β N' (exists_geometric_bound_of_generators Y 0 o', exists_geometric_bound_of_generators M 1 o')))
    rw [h0, h1]
  have hZW : observable_relation (exi_114 (T.V β N' 0) inverse_matrix_relations) W := fun o o' h => by
    have h0 : exists_geometric_bound_of_generators Y 0 o = exists_geometric_bound_of_generators Y 0 o' := congrArg (fun x => x.1.1) h
    have h1 : exists_geometric_bound_of_generators M 1 o = exists_geometric_bound_of_generators M 1 o' := congrArg (fun x => x.1.2) h
    have ht : fin_110 U₁ o = fin_110 U₁ o' := congrArg Prod.snd h
    have hV : T.V β N' 0 o = T.V β N' 0 o' := by
      show exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (T.exists_bounded_degree_map β N' (exists_geometric_bound_of_generators Y 0 o, exists_geometric_bound_of_generators M 1 o)) =
        exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (T.exists_bounded_degree_map β N' (exists_geometric_bound_of_generators Y 0 o', exists_geometric_bound_of_generators M 1 o'))
      rw [h0, h1]
    have hE : inverse_matrix_relations o = inverse_matrix_relations o' := h_finite_36 o o' (by
      show (((), R₀ o), fin_110 U₁ o) = (((), R₀ o'), fin_110 U₁ o')
      rw [h_loc_12687 o o' h, ht])
    show (T.V β N' 0 o, inverse_matrix_relations o) = (T.V β N' 0 o', inverse_matrix_relations o')
    rw [hV, hE]
  let G : (ZMod Y × ZMod M) × ((m : U₁) → Fin (SizedAtLeastTwo.size (m : prime_measure_index))) → ZMod M → ZMod ((P : ℕ) ^ n) :=
    fun v t => w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (T.exists_bounded_degree_map β N' (v.1.1, t))) - w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (T.exists_bounded_degree_map β N' (v.1.1, v.1.2)))
  have hG : ∀ (v : (ZMod Y × ZMod M) × ((m : U₁) → Fin (SizedAtLeastTwo.size (m : prime_measure_index)))) (S : Finset (ZMod ((P : ℕ) ^ n))),
      ((Finset.univ.filter fun x => G v x ∈ S).card : ℝ) / Fintype.card (ZMod M) ≤
        (S.card : ℝ) / Fintype.card (ZMod ((P : ℕ) ^ n)) + ((P : ℕ) ^ n : ℝ) / N' := by
    intro v S
    have := FiniteMeasureComparison.prime_ideal_lift_estimate T β hY hN hP h_loc_12612 v.1.1 (w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (T.exists_bounded_degree_map β N' (v.1.1, v.1.2)))) S
    convert this using 4
  obtain ⟨decode_assignment, h_arg_5500, h_arg_9607, h_arg_4436⟩ :=
    FiniteMeasureComparison.independent_observable_transfer h_loc_20003 (ResidueSums.uniformization_of_modulus_ge_two hM 2) h_le_2645 hZW G hG
  have h_mem_389 : ∀ o, G (W o) (exists_geometric_bound_of_generators M 2 o) = w.pow_100 P n (T.V β N' 1 o) := by
    intro o
    show w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (T.exists_bounded_degree_map β N' (exists_geometric_bound_of_generators Y 0 o, exists_geometric_bound_of_generators M 2 o))) -
        w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (T.exists_bounded_degree_map β N' (exists_geometric_bound_of_generators Y 0 o, exists_geometric_bound_of_generators M 1 o))) = w.pow_100 P n (T.U' β N' o - T.U β N' o)
    rw [map_sub]
    rfl
  have lie_103 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have h_le_6454 : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hm0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
  have analytic_polynomial_condition_of_special_linear : (((P : ℕ) ^ n : ℕ) : ℝ) / ((Y * N' : ℕ) : ℝ) ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) lie_103]
    nlinarith [mul_nonneg hm0 lie_103.le]
  have hb1 : ((P : ℕ) ^ n : ℝ) / N' ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
    rw [div_le_div_iff_of_pos_right lie_103]
    linarith
  refine ⟨![inverse_matrix_relations, decode_assignment], ?_, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact uniform_pair_iff.2 ⟨h_arg_27, h_arg_5500, (ResidueSums.indep_of_observable_relation h_arg_9607 (coordinate_pair_relation _ _)).symm⟩
  · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h_arg_9607
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact (h_arg_3641.trans h_loc_11073).trans analytic_polynomial_condition_of_special_linear
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine le_trans (le_of_eq ?_) (h_arg_4436.trans hb1)
      refine FiniteMeasureModels.frame_matrix_congr fun o => ?_
      rw [h_mem_389 o]

theorem complex_realization_estimate (β : L ≃ₐ[ℚ] L) {S ζ' : ℝ} {n N' : ℕ} [NeZero Y] [NeZero N'] [NeZero (Y * N')] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') (hS : 1 ≤ S) (h_loc_6240 : S ^ 5 ≤ (Y : ℝ)) (hIn : w.GeneratedFunctionAlgebra ω) (h_loc_5707 : ω.complex_realization_condition Y ζ') (hζ : ζ' ≤ 1)
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ)) :
    w.galois_congruence_condition ω S n (T.V β N') β (Y * N') := by
  have h_mem_1528 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have h_le_5311 : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hS0 : (0 : ℝ) < S := by linarith
  refine ⟨T.loc_auxiliary_coordinate β, ⟨T.galois_coordinate_lift β N', T.siegel_uniformization_galois_lift β hY hN, rfl⟩, T.exists_negating_reindexing β hY hN, ?_⟩
  intro P hP
  obtain ⟨h_loc_12612, h_loc_19448⟩ := h_loc_5707 P hP
  have h_loc_14536 : P ∈ w.GermExpressionBound := hIn hP
  have hP2 : (P : ℝ) ≤ 2 * Y := by nlinarith
  have h_lt_117 : 0 < (P : ℕ) := P.2.pos
  have h_mem_1963 : ((P : ℕ) : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) hP2 n
  have h_lt_248 : (1 : ℝ) ≤ 2 * Y := by linarith
  have h_loc_10654 : ((Y * N' : ℕ) : ℝ) = (Y : ℝ) * N' := by push_cast; ring
  have hN' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := h_loc_10654 ▸ hq
  have h_le_1119 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hlo_102 : (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 ≤ (Y : ℝ) * N' := by rw [← pow_add]; exact hN'
  have hmN : (P : ℕ) ^ n ≤ N' := by
    have h1 : (2 * (Y : ℝ)) ^ n * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc (Y : ℝ) ≤ 2 * Y := by linarith
        _ = (2 * (Y : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (2 * (Y : ℝ)) ^ 6 := pow_le_pow_right₀ h_lt_248 (by norm_num)
    have h2 : (2 * (Y : ℝ)) ^ n ≤ N' := by
      have := h1.trans hlo_102
      nlinarith
    exact_mod_cast h_mem_1963.trans h2
  have hlo_101 : 2 * ((P : ℕ) ^ n : ℝ) / N' ≤ local_component_lifting S := by
    have h_loc_9766 : S ^ 20 ≤ (Y : ℝ) ^ 5 := by
      calc S ^ 20 ≤ S ^ 25 := pow_le_pow_right₀ hS (by norm_num)
        _ = (S ^ 5) ^ 5 := by ring
        _ ≤ (Y : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h_loc_6240 5
    have hA : 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 ≤ N' := by
      have h_le_83 : (2 * (Y : ℝ)) ^ 6 = 64 * Y ^ 6 := by ring
      rw [h_le_83] at hlo_102
      nlinarith [pow_pos h_mem_1528 5, pow_pos (show (0:ℝ) < 2 * Y by linarith) n]
    rw [local_component_lifting, div_le_iff₀ h_le_1119]
    rw [inv_pow]
    calc 2 * ((P : ℕ) : ℝ) ^ n ≤ 2 * (2 * (Y : ℝ)) ^ n := by linarith
      _ ≤ (S ^ 20)⁻¹ * N' := by
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc 2 * (2 * (Y : ℝ)) ^ n * S ^ 20 ≤ 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 :=
              mul_le_mul_of_nonneg_left h_loc_9766 (by positivity)
          _ ≤ N' := hA
  obtain ⟨E, hU, hI, he⟩ := T.exists_prime_power_coordinate_pair β hY hN h_loc_14536 h_loc_12612 hmN
  have hE : E = ![E 0, E 1] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨E, ⟨?_, fun α => (he α).trans hlo_101⟩, hI⟩
  rw [hE]
  exact uniformization_pair_iff.2 hU

end FlatUltrafilterModel.PrimeIndexedIdealData

end com_125.Field.Quantitative_1
