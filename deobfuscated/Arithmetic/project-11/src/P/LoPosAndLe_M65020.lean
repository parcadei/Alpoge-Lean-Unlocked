module
public import P.FgAdjoinAndIsTranscendenceBasis_M91256
public import P.HomogeneousMonomialCircuit_M94873
import P.LevelLeOfParameterSubset_M16751
import P.LiftedFiltrationMono_M80197
import all P.ExistsIterateCloseToConstant_M26719

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.PrimeReduction_4
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

def level_weight (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
def low (D : CommonMeasureFamily W) (n : ℕ) (γ : ℝ → ℝ≥0) (j : ℕ) : ReductionCompatible W n := residue_profile_mem D n (level_weight γ j)

theorem measurable_bounded_on_interval_transform {γ : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (j i : ℕ) : measurable_bounded_on_fundamental_interval p (level_weight γ j i) := by
  unfold level_weight
  split_ifs
  exacts [h, PrimeResidueMeasures.measurable_bounded_zero]

variable {D : CommonMeasureFamily W} [W.IsDense] {E : characteristic_locus → ZMod (p ^ n)}

theorem window_pairing_eq_sum_integrals (hp : 7 ≤ p) (hE : siegel_uniformization_1 E) {γ γ' : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') (hj : j ≤ n) :
    matrix_family_bilinear_form (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * pri_101 p γ γ' := by
  rw [low, low, (residue_profile_add_smul (measurable_bounded_on_interval_transform h j) (measurable_bounded_on_interval_transform h' j') 1 hE).2.2, D.measure_eq_real_line (by omega),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => ?_,
    Finset.sum_congr rfl (g := fun _ => pri_101 p γ γ') fun i hi => ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · obtain ⟨h₁, h₂⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
    simp only [level_weight, h₁, h₂, ite_true, pri_101]
  · rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h₁ | h₁ <;> simp [level_weight, h₁.not_gt]

theorem exists_complement_of_equivariant (D : CommonMeasureFamily W) (hE : siegel_uniformization_1 E) :
    ∃ h_arg_3910, Mri_100.compatible_ring_filtrations (invariant_form_matrix W n E) h_arg_3910 ∧ ∀ y ∈ PrimeResidueMeasures.residue_lift_set D E, Mri_100.weighted_witt_matrix_condition (invariant_form_matrix W n E) h_arg_3910 y := by
  obtain ⟨E', -, ind⟩ := exists_independent_subset_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.periodic_relation_of_coefficients ind.symm
  obtain ⟨adj_100, -, -, the_104, -⟩ := compatible_pair_and_cone_bounds (D := D) hE hB
  refine ⟨_, adj_100, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact the_104 γ hγ

omit [W.IsDense] in
theorem lie_commutator_criterion {γ : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (j : ℕ) : low D n γ j E ∈ PrimeResidueMeasures.residue_lift_set D E :=
  ⟨_, measurable_bounded_on_interval_transform h j, rfl⟩

section One
variable (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (L : FiltrationBreakpoints D η l)
include h
theorem invariant_form_corner_bounds (hj : j ≤ n) (hE : siegel_uniformization_1 E) : SquareCornerBounds (invariant_form_matrix W n E) ((L.G j).up n E) (low D n (window_indicator η l) j E) :=
  ((L.good j).lifted_filtration_properties h hj).2.2.2.2.2 E hE
theorem lifted_square_eq_level_mul (hj : j ≤ n) (hE : siegel_uniformization_1 E) : isi_100 ((L.G j).up n E) ^ 2 = j * det_scaled_evaluations_eq_smul η :=
  (L.good j).norm_sq_eq_step_sum h (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hj hE)
theorem lifted_bilinear_form_nonneg (hj : j ≤ n) (hE : siegel_uniformization_1 E) {u : W.M.F} (hu : bou_100 E u) : 0 ≤ matrix_family_bilinear_form ((L.G j).up n E) u :=
  bilinear_form_nonneg_of_equivariant ((L.good j).lifted_filtration_properties h hj).1 ((L.good j).lifted_filtration_properties h hj).2.1 hE (hu.parameter_condition_of_local hE.1)
theorem bilinear_form_lower_bound_of_order (hj : j ≤ n) (hE : siegel_uniformization_1 E) {y : ReductionCompatible W n} (hy : Eqv y) (le : Le ((L.G j).up n) y) :
    j * det_scaled_evaluations_eq_smul η ≤ matrix_family_bilinear_form ((L.G j).up n E) (y E) := by
  obtain ⟨equivariant_filtration_assignment_of_approx, -, le_growth_function, -⟩ := (L.good j).lifted_filtration_properties h hj
  have := equivariant_filtration_local_estimate (ϱ := 1) equivariant_filtration_assignment_of_approx (by simpa only [one_smul] using le_growth_function) hE.1 (f := id) hE (hy.exists_base_coordinates_of_galois_stable_line hE)
    (comparison_iff_forall_uniformizations.1 (valuation_le_iff_inv_mul_mem_comap.1 le) E hE)
  rwa [zero_mul, sub_zero, Function.id_comp, lifted_square_eq_level_mul h L hj hE] at this
theorem lifted_monomial_relation (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    PrimeResidueMeasures.HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (PrimeResidueMeasures.monomial_circuit_one_iff_le.2 (L.lifted_filtration_mono h hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    intro E E' hE
    simpa using weighted_witt_coordinate_set_inclusion.exponential_coordinate_bound h (L.good j') hj hG' hE
end One

section Two
variable (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') (L : FiltrationBreakpoints D η l) (L' : FiltrationBreakpoints D η' l')
include h h'
theorem window_pairing_scaling (hj : j ≤ n) (hj' : j' ≤ n) (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * pri_101 p (window_indicator η l) (window_indicator η' l') := by
  obtain ⟨h_arg_3910, adj_100, the_104⟩ := exists_complement_of_equivariant D hE
  rw [← window_pairing_eq_sum_integrals (D := D) h.meromorphic_data hE (window_indicator_measurable_bounded_1 η l) (window_indicator_measurable_bounded_1 η' l') hj]
  exact (bilinear_le_of_corner_bounds adj_100 (the_104 _ (lie_commutator_criterion (window_indicator_measurable_bounded_1 η l) j)) (the_104 _ (lie_commutator_criterion (window_indicator_measurable_bounded_1 η' l') j'))
    (invariant_form_corner_bounds h L hj hE) (invariant_form_corner_bounds h' L' hj' hE)).1
theorem mul_length_le_pairing (sub : exists_group_factorization η' l' ⊆ exists_group_factorization η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : siegel_uniformization_1 E) :
    j * det_scaled_evaluations_eq_smul η' ≤ matrix_family_bilinear_form ((L'.G j).up n E) ((L.G j').up n E) := by
  have equivariant_filtration_assignment_of_approx := fun i (hi : i ≤ n) => weighted_witt_coordinate_set_inclusion.equivariant_filtration_assignment_up hi (L'.good i).equivariant_filtration_assignment_of_approx
  have top := (weighted_witt_coordinate_set_inclusion.equivariant_filtration_assignment_up hj' (L.good j').equivariant_filtration_assignment_of_approx).eqv
  exact bilinear_form_lower_bound_of_order h' L' (hj.trans hj') hE top (Le.trans (equivariant_filtration_assignment_of_approx j (hj.trans hj')).eqv (equivariant_filtration_assignment_of_approx j' hj') top
    (L'.lifted_filtration_mono h' hj hj') (weighted_witt_coordinate_set_inclusion.lifted_filtration_mono hj' (lev_100 h h' sub L L' j')))
end Two

omit [Fact p.Prime] in
theorem lo_pos_and_le (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) : 0 < lo η l := mul_pos (by linarith [h.exists_square_decomposition_of_quartic]) (by linarith [h.eta_lt_quarter])
omit [Fact p.Prime] in
theorem lo_lt_specialization (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) : lo η l < specialize_at_vanishing_parameter η l := by rw [lo, specialize_at_vanishing_parameter]; nlinarith [h.eta_pos, h.exists_square_decomposition_of_quartic]
omit [Fact p.Prime] in
theorem adic_lifting_of_orthogonality (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) : 5 * specialize_at_vanishing_parameter η l < 6 * lo η l := by rw [lo, specialize_at_vanishing_parameter]; nlinarith [h.eta_lt_quarter, h.exists_square_decomposition_of_quartic]
omit [Fact p.Prime] in
theorem length_eq_log_sub_log (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) : det_scaled_evaluations_eq_smul η = Real.log (specialize_at_vanishing_parameter η l) - Real.log (lo η l) := by
  have analytic_at_of_local_condition : l ≠ 0 := ne_of_gt (by linarith [h.exists_square_decomposition_of_quartic])
  rw [← Real.log_div ((lo_pos_and_le h).trans (lo_lt_specialization h)).ne' (lo_pos_and_le h).ne', lo, specialize_at_vanishing_parameter, mul_div_mul_left _ _ analytic_at_of_local_condition, det_scaled_evaluations_eq_smul]

omit [Fact p.Prime] in
theorem window_intersection_indicator (η l η' l' μ : ℝ) : (window_indicator η l μ * window_indicator η' l' μ : ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (specialize_at_vanishing_parameter η l) (specialize_at_vanishing_parameter η' l'))).indicator 1 μ := by
  rw [← Set.Ioo_inter_Ioo, Set.inter_indicator_one]
  by_cases a : μ ∈ exists_group_factorization η l <;> by_cases b : μ ∈ exists_group_factorization η' l' <;> simp [window_indicator, a, b, ← exists_group_factorization.eq_1]
theorem window_pairing_eq_zero (h : min (specialize_at_vanishing_parameter η l) (specialize_at_vanishing_parameter η' l') ≤ max (lo η l) (lo η' l')) :
    pri_101 p (window_indicator η l) (window_indicator η' l') = 0 := by
  simp [pri_101, window_intersection_indicator, Set.Ioo_eq_empty h.not_gt]
theorem window_indicator_pairing (h : PrimeLocalAnalysis.HomogeneousEliminationData p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : specialize_at_vanishing_parameter η'' l'' = min (specialize_at_vanishing_parameter η l) (specialize_at_vanishing_parameter η' l')) : pri_101 p (window_indicator η l) (window_indicator η' l') = det_scaled_evaluations_eq_smul η'' := by
  rw [← h.window_indicator_moments.1, pri_101]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  simp only [window_intersection_indicator, ← a, ← b]
  by_cases c : μ ∈ exists_group_factorization η'' l'' <;> simp [window_indicator, c, ← exists_group_factorization.eq_1]

theorem elimination_data_compatible (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') (h'' : PrimeLocalAnalysis.HomogeneousEliminationData p η'' l'') (L : FiltrationBreakpoints D η l)
    (L' : FiltrationBreakpoints D η' l') (L'' : FiltrationBreakpoints D η'' l'') (a : lo η' l' = lo η l) (b : specialize_at_vanishing_parameter η' l' = lo η'' l'')
    (c : specialize_at_vanishing_parameter η'' l'' = specialize_at_vanishing_parameter η l) (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have sub' : exists_group_factorization η' l' ⊆ exists_group_factorization η l := Set.Ioo_subset_Ioo a.ge (by rw [b, ← c]; exact (lo_lt_specialization h'').le)
  have h_subset_5 : exists_group_factorization η'' l'' ⊆ exists_group_factorization η l := Set.Ioo_subset_Ioo (by rw [← a, ← b]; exact (lo_lt_specialization h').le) c.le
  have h₁ := mul_length_le_pairing h h' L L' sub' le_rfl hj hE
  have h₂ := mul_length_le_pairing h h'' L L'' h_subset_5 le_rfl hj hE
  have h₃ := window_pairing_scaling h' h'' L' L'' hj hj hE
  rw [window_pairing_eq_zero ((min_le_left _ _).trans (b.le.trans (le_max_right _ _))), mul_zero] at h₃
  have h₄ := pairing_box_add_of_opposite ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  have add : det_scaled_evaluations_eq_smul η = det_scaled_evaluations_eq_smul η' + det_scaled_evaluations_eq_smul η'' := by rw [length_eq_log_sub_log h, length_eq_log_sub_log h', length_eq_log_sub_log h'', a, b, c]; ring
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_sq_eq_symm_integral, norm_add_sq_1, lifted_square_eq_level_mul h L hj hE, lifted_square_eq_level_mul h' L' hj hE, lifted_square_eq_level_mul h'' L'' hj hE, add]
  rw [matrix_family_pairing_comm] at h₁ h₂
  linarith

variable (D) in
theorem exists_elimination_subinterval (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hI : exists_group_factorization η l ⊆ ima_100 p) {a b : ℝ} (ha : lo η l ≤ a) (hab : a < b)
    (hb : b ≤ specialize_at_vanishing_parameter η l) : ∃ η' l', PrimeLocalAnalysis.HomogeneousEliminationData p η' l' ∧ lo η' l' = a ∧ specialize_at_vanishing_parameter η' l' = b ∧ Nonempty (FiltrationBreakpoints D η' l') := by
  obtain ⟨h₁, h₂⟩ := (Set.Ioo_subset_Ioo_iff (lo_lt_specialization h)).1 hI
  obtain ⟨η', l', h', e₁, e₂⟩ := exists_elimination_window_with_endpoints h.meromorphic_data (h₁.trans ha) hab (hb.trans h₂) (by linarith [adic_lifting_of_orthogonality h])
  exact ⟨η', l', h', e₁, e₂, exists_additive_lp_isometry h'⟩

def rooted_direction_relation (L' : FiltrationBreakpoints D η' l') (L : FiltrationBreakpoints D η l) : Prop :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : characteristic_locus → ZMod (p ^ n)⦄, siegel_uniformization_1 E → ∀ ⦃u : W.M.F⦄, bou_100 E u →
    matrix_family_bilinear_form u ((L'.G j).up n E) ≤ matrix_family_bilinear_form u ((L.G j).up n E)

theorem adjacent_window_comparison (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') (h'' : PrimeLocalAnalysis.HomogeneousEliminationData p η'' l'') (L : FiltrationBreakpoints D η l)
    (L' : FiltrationBreakpoints D η' l') (L'' : FiltrationBreakpoints D η'' l'') (a : lo η' l' = lo η l) (b : specialize_at_vanishing_parameter η' l' = lo η'' l'')
    (c : specialize_at_vanishing_parameter η'' l'' = specialize_at_vanishing_parameter η l) : rooted_direction_relation L' L ∧ rooted_direction_relation L'' L := by
  constructor <;> intro n j hj E hE u hu <;> rw [elimination_data_compatible h h' h'' L L' L'' a b c hj hE] <;>
    refine le_trans ?_ (pairing_box_add_of_opposite _ _ _)
  · exact le_add_of_nonneg_right (matrix_family_pairing_comm u _ ▸ lifted_bilinear_form_nonneg h'' L'' hj hE hu)
  · exact le_add_of_nonneg_left (matrix_family_pairing_comm u _ ▸ lifted_bilinear_form_nonneg h' L' hj hE hu)

theorem exists_differentiable_local_inverse (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hI : exists_group_factorization η l ⊆ ima_100 p) (L : FiltrationBreakpoints D η l) {a : ℝ} (ha : lo η l ≤ a)
    (hb : a < specialize_at_vanishing_parameter η l) :
    ∃ η' l', PrimeLocalAnalysis.HomogeneousEliminationData p η' l' ∧ lo η' l' = a ∧ specialize_at_vanishing_parameter η' l' = specialize_at_vanishing_parameter η l ∧ ∃ L' : FiltrationBreakpoints D η' l', rooted_direction_relation L' L := by
  rcases ha.eq_or_lt with e | lt
  · exact ⟨η, l, h, e, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁, l₁, h₁, a₁, b₁, ⟨L₁⟩⟩ := exists_elimination_subinterval D h hI le_rfl lt hb.le
    obtain ⟨η₂, l₂, h₂, a₂, b₂, ⟨L₂⟩⟩ := exists_elimination_subinterval D h hI ha hb le_rfl
    exact ⟨η₂, l₂, h₂, a₂, b₂, L₂, (adjacent_window_comparison h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).2⟩
theorem exists_specialized_breakpoints (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hI : exists_group_factorization η l ⊆ ima_100 p) (L : FiltrationBreakpoints D η l) {b : ℝ} (ha : lo η l < b)
    (hb : b ≤ specialize_at_vanishing_parameter η l) :
    ∃ η' l', PrimeLocalAnalysis.HomogeneousEliminationData p η' l' ∧ lo η' l' = lo η l ∧ specialize_at_vanishing_parameter η' l' = b ∧ ∃ L' : FiltrationBreakpoints D η' l', rooted_direction_relation L' L := by
  rcases hb.eq_or_lt with e | lt
  · exact ⟨η, l, h, rfl, e.symm, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁, l₁, h₁, a₁, b₁, ⟨L₁⟩⟩ := exists_elimination_subinterval D h hI le_rfl ha hb
    obtain ⟨η₂, l₂, h₂, a₂, b₂, ⟨L₂⟩⟩ := exists_elimination_subinterval D h hI ha.le lt le_rfl
    exact ⟨η₁, l₁, h₁, a₁, b₁, L₁, (adjacent_window_comparison h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).1⟩

theorem scaled_window_pairing_bound (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') (hI : exists_group_factorization η l ⊆ ima_100 p) (L : FiltrationBreakpoints D η l)
    (L' : FiltrationBreakpoints D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : siegel_uniformization_1 E) :
    j * pri_101 p (window_indicator η l) (window_indicator η' l') ≤ matrix_family_bilinear_form ((L.G j).up n E) ((L'.G j').up n E) := by
  have fix := (weighted_witt_coordinate_set_inclusion.equivariant_filtration_assignment_up hj' (L'.good j').equivariant_filtration_assignment_of_approx).eqv.exists_base_coordinates_of_galois_stable_line hE
  rcases le_or_gt (min (specialize_at_vanishing_parameter η l) (specialize_at_vanishing_parameter η' l')) (max (lo η l) (lo η' l')) with geometric_reduction_of_scalar_tower | lt
  · rw [window_pairing_eq_zero geometric_reduction_of_scalar_tower, mul_zero]
    exact lifted_bilinear_form_nonneg h L (hj.trans hj') hE fix
  obtain ⟨η₁, l₁, h₁, a₁, b₁, L₁, h_arg_14517⟩ := exists_differentiable_local_inverse h hI L (le_max_left _ (lo η' l'))
    (lt.trans_le (min_le_left _ _))
  have hI₁ : exists_group_factorization η₁ l₁ ⊆ ima_100 p := (Set.Ioo_subset_Ioo (a₁ ▸ le_max_left _ _) b₁.le).trans hI
  obtain ⟨η₂, l₂, h₂, a₂, b₂, L₂, h_arg_6568⟩ := exists_specialized_breakpoints h₁ hI₁ L₁ (a₁ ▸ lt) (b₁ ▸ min_le_left _ _)
  have sub : exists_group_factorization η₂ l₂ ⊆ exists_group_factorization η' l' :=
    Set.Ioo_subset_Ioo (by rw [a₂, a₁]; exact le_max_right _ _) (b₂ ▸ min_le_right _ _)
  rw [window_indicator_pairing h₂ (a₂.trans a₁) b₂, matrix_family_pairing_comm]
  exact ((mul_length_le_pairing h' h₂ L' L₂ sub hj hj' hE).trans_eq (matrix_family_pairing_comm _ _)).trans
    ((h_arg_6568 (hj.trans hj') hE fix).trans (h_arg_14517 (hj.trans hj') hE fix))

omit [W.IsDense] in
theorem prime_profile_pairing_comm (γ γ' : ℝ → ℝ≥0) : pri_101 p γ γ' = pri_101 p γ' γ := by simp only [pri_101, mul_comm]

theorem breakpoint_pairing_bound (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') (hI : exists_group_factorization η l ⊆ ima_100 p) (hI' : exists_group_factorization η' l' ⊆ ima_100 p)
    (L : FiltrationBreakpoints D η l) (L' : FiltrationBreakpoints D η' l') (hj : j ≤ n) (hj' : j' ≤ n) (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * pri_101 p (window_indicator η l) (window_indicator η' l') := by
  refine le_antisymm (window_pairing_scaling h h' L L' hj hj' hE) ?_
  rcases le_total j j' with le | le
  · rw [min_eq_left le]
    exact scaled_window_pairing_bound h h' hI L L' le hj' hE
  · rw [min_eq_right le, prime_profile_pairing_comm, matrix_family_pairing_comm]
    exact scaled_window_pairing_bound h' h hI' L' L le hj hE

end Ari_102.Pri_101.PrimeReduction_4
