module

public import P.ExistsPrimeLinearModel_M82139

public import P.FinitePolynomialSystemEstimate_M25480

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.NormalizedActionData
export _root_.Ari_102.PrimeLocalAnalysis.NormalizedActionData (X adj_100)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.NormalizedActionData
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (finset_sum_character_singleton coordinate_functional_condition)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100 PrimeLinearIndependence_1 PrimeMeasureIndependence

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

section h_arg_5907

variable {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)

include hm

omit [Fact p.Prime] in
theorem measurable_bounded_on_fundamental_interval.integrable_comp_measurable (hγ : measurable_bounded_on_fundamental_interval p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  exact Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C
    ((show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from hm).mono fun μ hμ => by simpa using hC ⟨μ, hμ, rfl⟩)

theorem measurable_bounded_on_fundamental_interval.integral_sq_sub_eq (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m =
    ∫ μ, (γ μ * γ μ : ℝ) ∂m + ∫ μ, (γ' μ * γ' μ : ℝ) ∂m - 2 * ∫ μ, (γ μ * γ' μ : ℝ) ∂m := by
  have i : ∀ {δ δ' : ℝ → ℝ≥0}, measurable_bounded_on_fundamental_interval p δ → measurable_bounded_on_fundamental_interval p δ' →
      Integrable (fun μ => (δ μ : ℝ) * δ' μ) m := fun h h' => by
    simpa using measurable_bounded_on_fundamental_interval.integrable_comp_measurable hm (h.mul h')
  rw [← integral_add (i hγ hγ) (i hγ' hγ'), ← integral_const_mul, ← integral_sub]
  · congr 1 with μ; ring
  · exact (i hγ hγ).add (i hγ' hγ')
  · exact (i hγ hγ').const_mul 2

end h_arg_5907

namespace NormalizedActionData
open _root_.Ari_102.PrimeLocalAnalysis.NormalizedActionData

variable {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ)
  (hγ' : measurable_bounded_on_fundamental_interval p γ')

theorem map_eq_zero_of_condition {d} (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa [MetricCone.nnreal_zero_smul] using B.map_smul_of_ne_zero (measurable_bounded_on_fundamental_interval.const 1) 0 hd

include hγ hγ'

theorem dist_sq_eq_integral_sq_sub_1 {d} (hd : d ≠ 0) :
    dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
  rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, B.bilinear_form_eq_integral_mul hγ hγ hd, B.bilinear_form_eq_integral_mul hγ' hγ' hd, B.bilinear_form_eq_integral_mul hγ hγ' hd,
    measurable_bounded_on_fundamental_interval.integral_sq_sub_eq B.measure_compl_ico_eq_zero hγ hγ']

end NormalizedActionData

theorem PrimeMeasureIndependence.finite_coordinate_shear (c : ZMod p) : LinearIndependent (ZMod p)
    ![(Finsupp.single 0 1 + c • Finsupp.single 1 1 : finite_coordinate_space p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h0 := congrArg (fun f => f 0) hst; have h1 := congrArg (fun f => f 1) hst
  simp at h0 h1
  exact ⟨h0, by simpa [h0] using h1⟩

theorem NormalizedActionData.normalized_action_compare {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ)
    (hγ' : measurable_bounded_on_fundamental_interval p γ') (le : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    B.F γ (Finsupp.single 0 1 + Finsupp.single 1 1) ⊞₂ B.F γ' (Finsupp.single 1 1) =
      B.F γ (Finsupp.single 0 1) ⊞₂ B.F γ' (Finsupp.single 1 1) := by
  set a : finite_coordinate_space p := Finsupp.single 0 1
  set b : finite_coordinate_space p := Finsupp.single 1 1
  have e1 : b ≠ 0 := by simp [b]
  have hδ := hγ'.fg_adjoin_and_is_transcendence_basis hγ.1
  have eq : B.F γ' b = B.F γ b ⊞₂ B.F (γ' - γ) b := by
    rw [← B.configuration_add_eq_union hγ hδ e1]
    exact B.functional_congr hγ' (hγ.add hδ) ((show ∀ᵐ μ ∂B.m, μ ∈ Set.Ico 1 (p : ℝ) from B.measure_compl_ico_eq_zero).mono
      fun μ hμ => by simp [add_tsub_cancel_of_le (le μ hμ)]) e1
  have fin : etale_chart_condition p (indexed_coordinate_functional p 1 - indexed_coordinate_functional p 0) :=
    ⟨fun h0 => by simpa [e, indexed_coordinate_functional] using LinearMap.congr_fun h0 (e p 1),
      (eventually_gt_atTop 1).mono fun m hm => by simp [show 1 ≠ m by omega, show 0 ≠ m by omega]⟩
  obtain ⟨K, f, k, -⟩ := B.exists_pairing_cone_of_dual_family ![a + b, b]
    ![indexed_coordinate_functional p 0, indexed_coordinate_functional p 1 - indexed_coordinate_functional p 0] (fun α => by fin_cases α <;> simp [coordinate_functional_condition, fin])
    fun α β => by fin_cases α <;> fin_cases β <;> simp [indexed_coordinate_functional, a, b]
  obtain ⟨K', f', k', -⟩ := B.exists_pairing_cone_of_dual_family ![a, b]
    ![indexed_coordinate_functional p 0, indexed_coordinate_functional p 1] (fun α => by fin_cases α <;> simp [coordinate_functional_condition])
    fun α β => by fin_cases α <;> fin_cases β <;> simp [indexed_coordinate_functional, a, b]
  rw [eq, ← f.indep_pair_reassoc (show B.F γ (a + b) ∈ K from (k γ 0 hγ).1)
    (show B.F γ b ∈ K from (k γ 1 hγ).1)
    (show B.F (γ' - γ) b ∈ K from (k _ 1 hδ).1),
    B.add_independent_shear_invariant hγ (by simpa [a, b] using finite_coordinate_shear (p := p) 1),
    f'.indep_pair_reassoc (show B.F γ a ∈ K' from (k' γ 0 hγ).1)
      (show B.F γ b ∈ K' from (k' γ 1 hγ).1)
      (show B.F (γ' - γ) b ∈ K' from (k' _ 1 hδ).1)]

private theorem exists_branched_fibers_and_pullback {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {n n' x y : X}
    (h : n ⊞₂ n' = 0) (hx : MetricCone.HomogeneousEliminationData n n' x) (hy : MetricCone.HomogeneousEliminationData n n' y) (hx0 : matrix_family_bilinear_form n x = 0)
    (hy0 : matrix_family_bilinear_form n y = 0) (a b : ℝ≥0) :
    matrix_family_bilinear_form (a • n ⊞₂ x) (b • n ⊞₂ y) = a * b * matrix_family_bilinear_form n n + matrix_family_bilinear_form x y ∧
      (a • n ⊞₂ x) ⊞₂ (b • n ⊞₂ y) = (a + b) • n ⊞₂ (x ⊞₂ y) := by
  have hn := elimination_data_of_sum_eq_zero h
  have submodule_condition_of_iteration := ((hn.smul a).box h hx).bilinear_rat_smul_left b
  refine ⟨?_, ?_⟩
  · rw [binary_sum_comm (b • n), HomogeneousEliminationData.pairing_box_add_of_opposite (compatible_pair_smul_1 h b) (hy.bilinear_rat_smul_left b) submodule_condition_of_iteration, matrix_family_pairing_comm _ y,
      matrix_family_pairing_comm _ (b • n), binary_sum_comm (a • n),
      HomogeneousEliminationData.pairing_box_add_of_opposite (compatible_pair_smul_1 h a) (hx.bilinear_rat_smul_left a) (hy.bilinear_rat_smul_left a),
      HomogeneousEliminationData.pairing_box_add_of_opposite (compatible_pair_smul_1 h a) (hx.bilinear_rat_smul_left a) ((hn.smul b).bilinear_rat_smul_left a)]
    simp only [bilinear_form_smul_left, matrix_family_bilinear_form_smul_right]
    rw [matrix_family_pairing_comm y n, hy0, hx0, matrix_family_pairing_comm y x]
    ring
  · rw [binary_sum_comm (b • n) y, ← HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 h b) submodule_condition_of_iteration (hy.bilinear_rat_smul_left b), binary_sum_comm (a • n) x,
      binary_sum_comm (x ⊞₂ a • n) y, ← HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 h a) (hy.bilinear_rat_smul_left a) (hx.bilinear_rat_smul_left a),
      (HomogeneousEliminationData.opposite_translations_cancel h (hy.box h hx) a b).1, binary_sum_comm (y ⊞₂ x), binary_sum_comm y x]

private theorem orthogonal_smul_box_add {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {n n' x y : X}
    (h : n ⊞₂ n' = 0) (hx : MetricCone.HomogeneousEliminationData n n' x) (hy : MetricCone.HomogeneousEliminationData n n' y) (hx0 : matrix_family_bilinear_form n x = 0)
    (hy0 : matrix_family_bilinear_form n y = 0) (a : ℝ≥0) : (a • n ⊞₂ x) ⊞₂ y = a • n ⊞₂ (x ⊞₂ y) := by
  simpa [MetricCone.nnreal_zero_smul] using (exists_branched_fibers_and_pullback h hx hy hx0 hy0 a 0).2

namespace PrimeLinearModel

variable [W.IsDense] (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {g : fib_100 p j}

def tensor_subspace_condition (g : fib_100 p j) (y : O.T.N.F) : Prop :=
  ∀ i, MetricCone.HomogeneousEliminationData (O.G' (exists_fraction_of_adjoin_eq g i)) (O.fiber_coordinate g i) y ∧ matrix_family_bilinear_form (O.G' (exists_fraction_of_adjoin_eq g i)) y = 0

omit [W.IsDense] in
theorem map_nnreal_smul_1 (c : ℝ≥0) (u : W.M.F) : O.transfer_invariant_valuation_predicate (c • u) = c • O.transfer_invariant_valuation_predicate u := O.T.map_nnreal_smul_1 c u

include h hG

section local_model_submodule_2

variable {u u' : W.M.F} (hu : u ∈ local_model_submodule_2 G g) (hu' : u' ∈ local_model_submodule_2 G g)

include hu hu'

theorem transfer_add_1 : O.transfer_invariant_valuation_predicate (u ⊞₂ u') = O.transfer_invariant_valuation_predicate u ⊞₂ O.transfer_invariant_valuation_predicate u' := (fiber_map_dist_and_add h hG O.T hu hu').2.1

theorem transfer_preserves_pairing : matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate u) (O.transfer_invariant_valuation_predicate u') = matrix_family_bilinear_form u u' := (fiber_map_dist_and_add h hG O.T hu hu').2.2

theorem orthogonal_distance_preservation : dist (O.transfer_invariant_valuation_predicate u) (O.transfer_invariant_valuation_predicate u') = dist u u' := (fiber_map_dist_and_add h hG O.T hu hu').1

theorem valuation_transfer_injective (e : O.transfer_invariant_valuation_predicate u = O.transfer_invariant_valuation_predicate u') : u = u' := by
  rw [← dist_eq_zero, ← O.orthogonal_distance_preservation h hG hu hu', e, dist_self]

end local_model_submodule_2

omit O in
theorem bilinear_form_up_self {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    matrix_family_bilinear_form (G.up (j + 1) L) (G.up (j + 1) L) = j * det_scaled_evaluations_eq_smul η := by
  rw [pairing_self_eq_norm_sq, ReductionCompatible.up, hG.norm_sq_eq_step_sum h (hL.comp (residue_map_of_le j.le_succ))]

omit O in
theorem single_weight_up (g : fib_100 p j) (i : ℕ) :
    fiber_weight_condition_1 G g (Finsupp.single i (1 : ℝ≥0)) (G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) := by
  simpa using (even_coordinate_step h hG g i 1).2

omit O in
theorem even_coordinate_valuation_condition (g : fib_100 p j) (i : ℕ) :
    fiber_weight_condition_1 G g (Finsupp.single i (1 : ℝ≥0)) (witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) := by
  simpa [reindexed_weighted_element, finset_sum_character_singleton, (even_embedding_coordinate_form g i).top, norm_kronecker_eq_mul, Real.toNNReal_of_nonpos, MetricCone.nnreal_zero_smul]
    using fiber_weight_even_embedding h hG g (Finsupp.single i 1)

theorem invariant_coordinate_pairing (g : fib_100 p j) (i : ℕ) : matrix_family_bilinear_form (O.G' (exists_fraction_of_adjoin_eq g i)) (O.G' (exists_fraction_of_adjoin_eq g i)) = j * det_scaled_evaluations_eq_smul η := by
  rw [pairing_self_eq_norm_sq, O.transfer_preserves_size, ← pairing_self_eq_norm_sq, bilinear_form_up_self h hG (even_coordinate_uniformization g i)]

private theorem pairing_distinct_fractions_zero {g : fib_100 p j} {k i : ℕ} (hk : k ≠ i) :
    MetricCone.HomogeneousEliminationData (O.G' (exists_fraction_of_adjoin_eq g i)) (O.fiber_coordinate g i) (O.G' (exists_fraction_of_adjoin_eq g k)) ∧
      matrix_family_bilinear_form (O.G' (exists_fraction_of_adjoin_eq g i)) (O.G' (exists_fraction_of_adjoin_eq g k)) = 0 := by
  obtain ⟨adj_100, off⟩ := O.fiber_compatibility_and_weight h hG g i
  obtain ⟨valuation_specialization_of_integral_generator, e⟩ := off _ ((hG.lifted_filtration_properties h j.le_succ).1.eqv.even_coordinate_polynomial_criterion g hk.symm)
  exact ⟨(adj_100.filtration_split_iff _).1 valuation_specialization_of_integral_generator, e⟩

theorem tensor_subspace_of_ne_zero (g : fib_100 p j) {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) {d} (hd : d ≠ 0) : O.tensor_subspace_condition g (O.Z.F γ d) := by
  intro i
  obtain ⟨adj_100, -⟩ := O.fiber_compatibility_and_weight h hG g i
  obtain ⟨k, e⟩ := O.weighted_matrix_condition_and_pairing_zero h hG hγ g i hd
  have par : MetricCone.HomogeneousEliminationData _ _ _ := (adj_100.filtration_split_iff _).1 k
  exact ⟨par, by rw [MetricCone.HomogeneousEliminationData, matrix_family_pairing_comm _ (O.fiber_coordinate g i), e, add_zero] at par; rwa [matrix_family_pairing_comm]⟩

theorem tensor_subspace_box_cone (g : fib_100 p j) : BoxCone {y | O.tensor_subspace_condition g y} := by
  have adj_100 := O.compatible_pair_of_fiber h hG g
  exact ⟨fun i => ⟨vanishes_iff_of_homogeneous_elimination _ _, bilinear_form_zero_right _⟩,
    fun c y hy i => ⟨(hy i).1.smul c, by rw [matrix_family_bilinear_form_smul_right, (hy i).2, mul_zero]⟩,
    fun y hy y' hy' i => ⟨(hy i).1.box (adj_100 i) (hy' i).1, by
      rw [HomogeneousEliminationData.pairing_add_of_complementary (adj_100 i) (hy i).1 (hy' i).1, (hy i).2, (hy' i).2, add_zero]⟩⟩

theorem tensor_subspace_pairing_expansion {y y' : O.T.N.F} (hy : O.tensor_subspace_condition g y) (hy' : O.tensor_subspace_condition g y') (a b a' b' : ℝ≥0) :
    let x := a • O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ b • O.G' (exists_fraction_of_adjoin_eq g 1)
    let x' := a' • O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ b' • O.G' (exists_fraction_of_adjoin_eq g 1)
    matrix_family_bilinear_form (x ⊞₂ y) (x' ⊞₂ y') = matrix_family_bilinear_form x x' + matrix_family_bilinear_form y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  dsimp only
  have h_loc_18639 : O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ O.fiber_coordinate g 0 = 0 := O.compatible_pair_of_fiber h hG g 0
  have q := O.pairing_distinct_fractions_zero h hG (g := g) one_ne_zero
  have z : ∀ c : ℝ≥0, matrix_family_bilinear_form (O.G' (exists_fraction_of_adjoin_eq g 0)) (c • O.G' (exists_fraction_of_adjoin_eq g 1)) = 0 := fun c => by
    rw [matrix_family_bilinear_form_smul_right, q.2, mul_zero]
  have P : ∀ c {w}, MetricCone.HomogeneousEliminationData (O.G' (exists_fraction_of_adjoin_eq g 0)) (O.fiber_coordinate g 0) w → matrix_family_bilinear_form (O.G' (exists_fraction_of_adjoin_eq g 0)) w = 0 →
      MetricCone.HomogeneousEliminationData (O.G' (exists_fraction_of_adjoin_eq g 0)) (O.fiber_coordinate g 0) (c • O.G' (exists_fraction_of_adjoin_eq g 1) ⊞₂ w) ∧
        matrix_family_bilinear_form (O.G' (exists_fraction_of_adjoin_eq g 0)) (c • O.G' (exists_fraction_of_adjoin_eq g 1) ⊞₂ w) = 0 := fun c w hw hw0 =>
    ⟨(q.1.smul c).box h_loc_18639 hw, by rw [HomogeneousEliminationData.pairing_add_of_complementary h_loc_18639 (q.1.smul c) hw, z, hw0, add_zero]⟩
  have Y := P b (hy 0).1 (hy 0).2
  have Y' := P b' (hy' 0).1 (hy' 0).2
  have l₀ := exists_branched_fibers_and_pullback h_loc_18639 Y.1 Y'.1 Y.2 Y'.2 a a'
  have l₁ := exists_branched_fibers_and_pullback (O.compatible_pair_of_fiber h hG g 1) (hy 1).1 (hy' 1).1 (hy 1).2 (hy' 1).2 b b'
  have lx := exists_branched_fibers_and_pullback h_loc_18639 (q.1.smul b) (q.1.smul b') (z b) (z b') a a'
  rw [orthogonal_smul_box_add h_loc_18639 (q.1.smul b) (hy 0).1 (z b) (hy 0).2,
    orthogonal_smul_box_add h_loc_18639 (q.1.smul b') (hy' 0).1 (z b') (hy' 0).2]
  refine ⟨by rw [l₀.1, l₁.1, lx.1, bilinear_form_smul_left, matrix_family_bilinear_form_smul_right]; ring, ?_⟩
  rw [l₀.2, l₁.2, lx.2, smul_add_smul_same, orthogonal_smul_box_add h_loc_18639 (q.1.smul _) ((hy 0).1.box h_loc_18639 (hy' 0).1) (z _)
    (by rw [HomogeneousEliminationData.pairing_add_of_complementary h_loc_18639 (hy 0).1 (hy' 0).1, (hy 0).2, (hy' 0).2, add_zero])]

theorem orthogonal_sum_pairing_expansion {y y' : O.T.N.F} (hy : O.tensor_subspace_condition g y) (hy' : O.tensor_subspace_condition g y') (a a' : ℝ≥0) :
    matrix_family_bilinear_form (a • O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ y) (a' • O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ y') = a * a' * (j * det_scaled_evaluations_eq_smul η) + matrix_family_bilinear_form y y' ∧
    (a • O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ y) ⊞₂ (a' • O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ y') =
      (a + a') • O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ (y ⊞₂ y') := by
  obtain ⟨e₁, e₂⟩ := O.tensor_subspace_pairing_expansion h hG hy hy' a 0 a' 0
  simp only [MetricCone.nnreal_zero_smul, box_zero_eq_top, bilinear_form_smul_left, matrix_family_bilinear_form_smul_right, smul_add_smul_same,
    O.invariant_coordinate_pairing h hG] at e₁ e₂
  exact ⟨by rw [e₁]; ring, e₂⟩

theorem tensor_subspace_add {y y' : O.T.N.F} (hy : O.tensor_subspace_condition g y) (hy' : O.tensor_subspace_condition g y') (a b : ℝ≥0) :
    (a • O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ y) ⊞₂ (b • O.G' (exists_fraction_of_adjoin_eq g 1) ⊞₂ y') =
      (a • O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ b • O.G' (exists_fraction_of_adjoin_eq g 1)) ⊞₂ (y ⊞₂ y') := by
  simpa [MetricCone.nnreal_zero_smul] using (O.tensor_subspace_pairing_expansion h hG hy hy' a 0 0 b).2

end PrimeLinearModel

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
