module
public import P.FgAdjoinAndIsTranscendenceBasis_M22600
public import P.HomogeneousMonomialCircuit_M18918
import P.LevelLeOfParameterSubset_M21432
import P.LiftedFiltrationMono_M08120
import all P.ExistsIterateCloseToConstant_M15952

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeReduction_4
open _root_.Ari_102
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

def level_weight (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
def low (D : CommonMeasureFamily W) (n : ℕ) (γ : ℝ → ℝ≥0) (j : ℕ) : ReductionCompatible W n := residue_profile_mem D n (level_weight γ j)

theorem measurable_bounded_on_interval_transform {γ : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (j i : ℕ) : measurable_bounded_on_fundamental_interval p (level_weight γ j i) := by
  unfold level_weight
  split_ifs
  exacts [h, PrimeResidueMeasures.measurable_bounded_zero]

omit [Fact p.Prime] in
private theorem level_weight_mul (γ γ' : ℝ → ℝ≥0) (j j' i : ℕ) (μ : ℝ) :
    (level_weight γ j i μ * level_weight γ' j' i μ : ℝ) = if i < min j j' then (γ μ * γ' μ : ℝ) else 0 := by
  simp only [level_weight, lt_min_iff]
  split_ifs <;> simp_all

variable {D : CommonMeasureFamily W} [W.IsDense] {E : characteristic_locus → ZMod (p ^ n)}

theorem window_pairing_eq_sum_integrals (hp : 7 ≤ p) (hE : siegel_uniformization_1 E) {γ γ' : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ')
    (hj : j ≤ n) :
    matrix_family_bilinear_form (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * pri_101 p γ γ' := by
  have hm : min j j' ≤ n := (min_le_left j j').trans hj
  have z : ∑ i ∈ Finset.Ico (min j j') n, ∫ μ, (level_weight γ j i μ * level_weight γ' j' i μ : ℝ) ∂rea_101 p = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [level_weight_mul, (Finset.mem_Ico.1 hi).1.not_gt, ↓reduceIte, integral_zero]
  rw [low, low, (residue_profile_add_smul (measurable_bounded_on_interval_transform h j) (measurable_bounded_on_interval_transform h' j') 1 hE).2.2, D.measure_eq_real_line (by omega),
    ← Finset.sum_range_add_sum_Ico _ hm, z, add_zero,
    Finset.sum_congr rfl (g := fun _ => pri_101 p γ γ') fun i hi => by
      simp only [level_weight_mul, Finset.mem_range.1 hi, ↓reduceIte, pri_101],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem exists_complement_of_equivariant (D : CommonMeasureFamily W) (hE : siegel_uniformization_1 E) :
    ∃ h_arg_3910, Mri_100.compatible_ring_filtrations (invariant_form_matrix W n E) h_arg_3910 ∧ ∀ y ∈ PrimeResidueMeasures.residue_lift_set D E, Mri_100.weighted_witt_matrix_condition (invariant_form_matrix W n E) h_arg_3910 y := by
  obtain ⟨B, hB⟩ := hE.exists_filtered_generators
  obtain ⟨adj_100, -, -, the_104, -⟩ := compatible_pair_and_cone_bounds (D := D) hE hB
  exact ⟨_, adj_100, fun _ ⟨γ, hγ, e⟩ => e ▸ the_104 γ hγ⟩

omit [W.IsDense] in
theorem lie_commutator_criterion {γ : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (j : ℕ) : low D n γ j E ∈ PrimeResidueMeasures.residue_lift_set D E :=
  ⟨level_weight γ j, measurable_bounded_on_interval_transform h j, rfl⟩

section One
variable (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (L : FiltrationBreakpoints D η l)
include h
theorem invariant_form_corner_bounds (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    SquareCornerBounds (invariant_form_matrix W n E) ((L.G j).up n E) (low D n (window_indicator η l) j E) :=
  ((L.good j).lifted_filtration_properties h hj).2.2.2.2.2 E hE

theorem lifted_square_eq_level_mul (hj : j ≤ n) (hE : siegel_uniformization_1 E) : isi_100 ((L.G j).up n E) ^ 2 = j * det_scaled_evaluations_eq_smul η :=
  (L.good j).norm_sq_eq_step_sum h (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hj hE)

theorem lifted_bilinear_form_nonneg (hj : j ≤ n) (hE : siegel_uniformization_1 E) {u : W.M.F} (hu : bou_100 E u) :
    0 ≤ matrix_family_bilinear_form ((L.G j).up n E) u :=
  bilinear_form_nonneg_of_equivariant ((L.good j).lifted_filtration_properties h hj).1 ((L.good j).lifted_filtration_properties h hj).2.1 hE (hu.parameter_condition_of_local hE.1)

theorem bilinear_form_lower_bound_of_order (hj : j ≤ n) (hE : siegel_uniformization_1 E) {y : ReductionCompatible W n} (hy : Eqv y) (le : Le ((L.G j).up n) y) :
    j * det_scaled_evaluations_eq_smul η ≤ matrix_family_bilinear_form ((L.G j).up n E) (y E) := by
  obtain ⟨equivariant_filtration_assignment_of_approx, -, indicator_transform_le_smul, -⟩ := (L.good j).lifted_filtration_properties h hj
  simpa only [Function.id_comp, zero_mul, sub_zero, lifted_square_eq_level_mul h L hj hE] using
    equivariant_filtration_local_estimate (δ := 0) equivariant_filtration_assignment_of_approx (ϱ := 1) (by simpa only [one_smul] using indicator_transform_le_smul) hE.1
      (f := id) hE (hy.exists_base_coordinates_of_galois_stable_line hE) ((comparison_iff_forall_uniformizations.1 (valuation_le_iff_inv_mul_mem_comap.1 le)) E hE)

theorem lifted_monomial_relation (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    PrimeResidueMeasures.HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (PrimeResidueMeasures.monomial_circuit_one_iff_le.2 (FiltrationBreakpoints.lifted_filtration_mono h L hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    refine fun E E' hle_121 => ?_
    simpa using weighted_witt_coordinate_set_inclusion.exponential_coordinate_bound h (L.good j') hj hG' hle_121

end One

section Two
variable (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') (L : FiltrationBreakpoints D η l)
  (L' : FiltrationBreakpoints D η' l')
include h h'
theorem window_pairing_scaling (hj : j ≤ n) (hj' : j' ≤ n) (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * pri_101 p (window_indicator η l) (window_indicator η' l') := by
  obtain ⟨h_arg_3910, adj_100, the_104⟩ := exists_complement_of_equivariant D hE
  rw [← window_pairing_eq_sum_integrals (D := D) h.meromorphic_data hE (window_indicator_measurable_bounded_1 η l) (window_indicator_measurable_bounded_1 η' l') hj]
  exact (bilinear_le_of_corner_bounds adj_100 (the_104 _ (lie_commutator_criterion (window_indicator_measurable_bounded_1 η l) j))
    (the_104 _ (lie_commutator_criterion (window_indicator_measurable_bounded_1 η' l') j')) (invariant_form_corner_bounds h L hj hE) (invariant_form_corner_bounds h' L' hj' hE)).1

theorem mul_length_le_pairing (sub : exists_group_factorization η' l' ⊆ exists_group_factorization η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : siegel_uniformization_1 E) :
    j * det_scaled_evaluations_eq_smul η' ≤ matrix_family_bilinear_form ((L'.G j).up n E) ((L.G j').up n E) := by
  have r := (L.good j').lifted_filtration_properties h hj'
  refine bilinear_form_lower_bound_of_order h' L' (hj.trans hj') hE r.1.eqv
    (Le.trans ?_ ((L'.good j').lifted_filtration_properties h' hj').1 r.1.eqv
    (FiltrationBreakpoints.lifted_filtration_mono h' L' hj hj') (weighted_witt_coordinate_set_inclusion.lifted_filtration_mono hj' (Ari_102.Pri_101.lev_100 h h' sub L L' j')))
  exact ((L'.good j).lifted_filtration_properties h' (hj.trans hj')).1.eqv

end Two

omit [Fact p.Prime] in
theorem lo_pos_and_le (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) : 0 < lo η l := by
  rw [lo]; nlinarith [h.eta_lt_quarter, h.exists_quartic_decomposition]

omit [Fact p.Prime] in
theorem lo_lt_specialization (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) : lo η l < specialize_at_vanishing_parameter η l := by
  rw [lo, specialize_at_vanishing_parameter]; nlinarith [h.eta_pos, h.exists_quartic_decomposition]

omit [Fact p.Prime] in
theorem adic_lifting_of_orthogonality (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) : 5 * specialize_at_vanishing_parameter η l < 6 * lo η l := by
  rw [lo, specialize_at_vanishing_parameter]; nlinarith [h.eta_lt_quarter, h.exists_quartic_decomposition]

omit [Fact p.Prime] in
theorem length_eq_log_sub_log (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) : det_scaled_evaluations_eq_smul η = Real.log (specialize_at_vanishing_parameter η l) - Real.log (lo η l) := by
  rw [← Real.log_div (lo_pos_and_le h |>.trans (lo_lt_specialization h)).ne' (lo_pos_and_le h).ne', det_scaled_evaluations_eq_smul, specialize_at_vanishing_parameter, lo,
    mul_div_mul_left _ _ (by linarith [h.exists_quartic_decomposition] : (0 : ℝ) < l).ne']

omit [Fact p.Prime] in
theorem window_intersection_indicator (η l η' l' μ : ℝ) : (window_indicator η l μ * window_indicator η' l' μ : ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (specialize_at_vanishing_parameter η l) (specialize_at_vanishing_parameter η' l'))).indicator 1 μ := by
  simp only [window_indicator, exists_group_factorization, Set.indicator_apply, Set.mem_Ioo, max_lt_iff, lt_min_iff]
  split_ifs <;> simp_all

theorem window_pairing_eq_zero (h : min (specialize_at_vanishing_parameter η l) (specialize_at_vanishing_parameter η' l') ≤ max (lo η l) (lo η' l')) :
    pri_101 p (window_indicator η l) (window_indicator η' l') = 0 := by
  simp only [pri_101, window_intersection_indicator, Set.Ioo_eq_empty_of_le h, Set.indicator_empty, integral_zero]

theorem window_indicator_pairing (h : PrimeLocalAnalysis.HomogeneousEliminationData p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : specialize_at_vanishing_parameter η'' l'' = min (specialize_at_vanishing_parameter η l) (specialize_at_vanishing_parameter η' l')) : pri_101 p (window_indicator η l) (window_indicator η' l') = det_scaled_evaluations_eq_smul η'' := by
  rw [pri_101, ← h.window_indicator_moments.1]
  congr 1
  funext μ
  rw [window_intersection_indicator, ← a, ← b]
  simp only [window_indicator, exists_group_factorization, Set.indicator_apply]
  split_ifs <;> simp

theorem elimination_data_compatible (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l')
    (h'' : PrimeLocalAnalysis.HomogeneousEliminationData p η'' l'') (L : FiltrationBreakpoints D η l) (L' : FiltrationBreakpoints D η' l')
    (L'' : FiltrationBreakpoints D η'' l'') (a : lo η' l' = lo η l) (b : specialize_at_vanishing_parameter η' l' = lo η'' l'')
    (c : specialize_at_vanishing_parameter η'' l'' = specialize_at_vanishing_parameter η l) (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have s' :=
    mul_length_le_pairing h h' L L' (Set.Ioo_subset_Ioo a.ge (by linarith [lo_lt_specialization h''])) le_rfl hj hE
  have s'' :=
    mul_length_le_pairing h h'' L L'' (Set.Ioo_subset_Ioo (by linarith [lo_lt_specialization h']) c.le) le_rfl hj hE
  have x := window_pairing_scaling h' h'' L' L'' hj hj hE
  rw [window_pairing_eq_zero (by rw [b]; exact (min_le_left _ _).trans (le_max_right _ _)), mul_zero] at x
  have w : (j : ℝ) * det_scaled_evaluations_eq_smul η = j * det_scaled_evaluations_eq_smul η' + j * det_scaled_evaluations_eq_smul η'' := by
    rw [length_eq_log_sub_log h, length_eq_log_sub_log h', length_eq_log_sub_log h'', a, b, c]; ring
  have d := dist_sq_eq_symm_integral ((L.G j).up n E) ((L'.G j).up n E ⊞₂ (L''.G j).up n E)
  rw [norm_add_sq_1, lifted_square_eq_level_mul h L hj hE, lifted_square_eq_level_mul h' L' hj hE, lifted_square_eq_level_mul h'' L'' hj hE] at d
  have uniform_arithmetic_bounds := pairing_box_add_of_opposite ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  rw [matrix_family_pairing_comm _ ((L'.G j).up n E), matrix_family_pairing_comm _ ((L''.G j).up n E)] at uniform_arithmetic_bounds
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))))
  linarith

variable (D) in
theorem exists_elimination_subinterval (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hI : exists_group_factorization η l ⊆ ima_100 p) {a b : ℝ} (ha : lo η l ≤ a)
    (hab : a < b) (hb : b ≤ specialize_at_vanishing_parameter η l) :
    ∃ η' l', PrimeLocalAnalysis.HomogeneousEliminationData p η' l' ∧ lo η' l' = a ∧ specialize_at_vanishing_parameter η' l' = b ∧ Nonempty (FiltrationBreakpoints D η' l') := by
  obtain ⟨h2, hp⟩ := (Set.Ioo_subset_Ioo_iff (lo_lt_specialization h)).1 hI
  obtain ⟨η', l', h', e, e'⟩ :=
    exists_elimination_window_with_endpoints h.meromorphic_data (by linarith) hab (by linarith) (by linarith [adic_lifting_of_orthogonality h])
  exact ⟨η', l', h', e, e', exists_additive_lp_isometry h'⟩

def rooted_direction_relation (L' : FiltrationBreakpoints D η' l') (L : FiltrationBreakpoints D η l) : Prop :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : characteristic_locus → ZMod (p ^ n)⦄, siegel_uniformization_1 E → ∀ ⦃u : W.M.F⦄, bou_100 E u →
    matrix_family_bilinear_form u ((L'.G j).up n E) ≤ matrix_family_bilinear_form u ((L.G j).up n E)

theorem adjacent_window_comparison (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l')
    (h'' : PrimeLocalAnalysis.HomogeneousEliminationData p η'' l'') (L : FiltrationBreakpoints D η l) (L' : FiltrationBreakpoints D η' l')
    (L'' : FiltrationBreakpoints D η'' l'') (a : lo η' l' = lo η l) (b : specialize_at_vanishing_parameter η' l' = lo η'' l'')
    (c : specialize_at_vanishing_parameter η'' l'' = specialize_at_vanishing_parameter η l) : rooted_direction_relation L' L ∧ rooted_direction_relation L'' L := by
  refine ⟨fun n j hj E hE u hu => ?_, fun n j hj E hE u hu => ?_⟩ <;>
    rw [elimination_data_compatible h h' h'' L L' L'' a b c hj hE] <;>
    linarith [pairing_box_add_of_opposite u ((L'.G j).up n E) ((L''.G j).up n E), lifted_bilinear_form_nonneg h'' L'' hj hE hu,
      lifted_bilinear_form_nonneg h' L' hj hE hu, matrix_family_pairing_comm u ((L''.G j).up n E), matrix_family_pairing_comm u ((L'.G j).up n E)]

theorem exists_differentiable_local_inverse (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hI : exists_group_factorization η l ⊆ ima_100 p) (L : FiltrationBreakpoints D η l) {a : ℝ}
    (ha : lo η l ≤ a) (hb : a < specialize_at_vanishing_parameter η l) :
    ∃ η' l', PrimeLocalAnalysis.HomogeneousEliminationData p η' l' ∧ lo η' l' = a ∧ specialize_at_vanishing_parameter η' l' = specialize_at_vanishing_parameter η l ∧
      ∃ L' : FiltrationBreakpoints D η' l', rooted_direction_relation L' L := by
  rcases ha.eq_or_lt with rfl | ha
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := exists_elimination_subinterval D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := exists_elimination_subinterval D h hI ha.le hb le_rfl
  exact ⟨η₂, l₂, h₂, e₂, f₂, L₂, (adjacent_window_comparison h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).2⟩

theorem exists_specialized_breakpoints (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hI : exists_group_factorization η l ⊆ ima_100 p) (L : FiltrationBreakpoints D η l) {b : ℝ}
    (ha : lo η l < b) (hb : b ≤ specialize_at_vanishing_parameter η l) :
    ∃ η' l', PrimeLocalAnalysis.HomogeneousEliminationData p η' l' ∧ lo η' l' = lo η l ∧ specialize_at_vanishing_parameter η' l' = b ∧
      ∃ L' : FiltrationBreakpoints D η' l', rooted_direction_relation L' L := by
  rcases hb.eq_or_lt with rfl | hb
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := exists_elimination_subinterval D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := exists_elimination_subinterval D h hI ha.le hb le_rfl
  exact ⟨η₁, l₁, h₁, e₁, f₁, L₁, (adjacent_window_comparison h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).1⟩

theorem scaled_window_pairing_bound (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') (hI : exists_group_factorization η l ⊆ ima_100 p)
    (L : FiltrationBreakpoints D η l) (L' : FiltrationBreakpoints D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : siegel_uniformization_1 E) :
    j * pri_101 p (window_indicator η l) (window_indicator η' l') ≤ matrix_family_bilinear_form ((L.G j).up n E) ((L'.G j').up n E) := by
  have hu := ((L'.good j').lifted_filtration_properties h' hj').1.eqv.exists_base_coordinates_of_galois_stable_line hE
  by_cases hd : min (specialize_at_vanishing_parameter η l) (specialize_at_vanishing_parameter η' l') ≤ max (lo η l) (lo η' l')
  · rw [window_pairing_eq_zero hd, mul_zero]
    exact lifted_bilinear_form_nonneg h L (hj.trans hj') hE hu
  push Not at hd
  obtain ⟨η₁, l₁, h₁, e₁, f₁, L₁, b₁⟩ :=
    exists_differentiable_local_inverse h hI L (le_max_left _ _) (hd.trans_le (min_le_left _ _))
  have s₁ : exists_group_factorization η₁ l₁ ⊆ exists_group_factorization η l := Set.Ioo_subset_Ioo (e₁ ▸ le_max_left _ _) f₁.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, L₂, b₂⟩ :=
    exists_specialized_breakpoints h₁ (s₁.trans hI) L₁ (e₁ ▸ hd) (f₁ ▸ min_le_left _ _)
  have s := mul_length_le_pairing h' h₂ L' L₂
    (Set.Ioo_subset_Ioo (e₂.trans e₁ ▸ le_max_right _ _) (f₂ ▸ min_le_right _ _)) hj hj' hE
  rw [window_indicator_pairing h₂ (e₂.trans e₁) f₂, matrix_family_pairing_comm]
  exact (s.trans_eq (matrix_family_pairing_comm _ _)).trans ((b₂ (hj.trans hj') hE hu).trans (b₁ (hj.trans hj') hE hu))

omit [W.IsDense] in
theorem prime_profile_pairing_comm (γ γ' : ℝ → ℝ≥0) : pri_101 p γ γ' = pri_101 p γ' γ := by
  simp only [pri_101, mul_comm]

theorem breakpoint_pairing_bound (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') (hI : exists_group_factorization η l ⊆ ima_100 p)
    (hI' : exists_group_factorization η' l' ⊆ ima_100 p) (L : FiltrationBreakpoints D η l) (L' : FiltrationBreakpoints D η' l') (hj : j ≤ n) (hj' : j' ≤ n)
    (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * pri_101 p (window_indicator η l) (window_indicator η' l') := by
  refine le_antisymm (window_pairing_scaling h h' L L' hj hj' hE) ?_
  rcases le_total j j' with h_loc_15441 | h_loc_15441
  · rw [min_eq_left h_loc_15441]
    exact scaled_window_pairing_bound h h' hI L L' h_loc_15441 hj' hE
  · rw [min_eq_right h_loc_15441, matrix_family_pairing_comm, prime_profile_pairing_comm]
    exact scaled_window_pairing_bound h' h hI' L' L h_loc_15441 hj hE

end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeReduction_4
