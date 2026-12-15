module

public import P.FiniteScaleParameters_M19417

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasure_3
open MetricCone

section Defs
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {q P : ℕ} [NeZero q] [NeZero P] (l ρ : ℝ≥0)
  (yo : (characteristic_locus → ZMod q) → W.M.F)

def eva_110 (X : characteristic_locus → ZMod q) (E : characteristic_locus → ZMod P) : W.M.F := ρ • yo (valuation_of_directional_difference X fun ω => -exists_uniform_adjoint_residual_bound E ω) ⊞₂ l • witt_lift_matrix_condition W X
open Classical in
def padic_family_element (E : characteristic_locus → ZMod P) : W.M.F :=
  if h : ∃ X : characteristic_locus → ZMod q, siegel_uniformization_1 (exi_114 X E) then filtration_level_condition_bounded_filtration_map E (eva_110 l ρ yo h.choose E) else 0

variable {yo} (hy : Eqv yo) {X : characteristic_locus → ZMod q} {E : characteristic_locus → ZMod P}
theorem uniformization_coordinate_bound (hu : siegel_uniformization_1 (exi_114 X E)) : siegel_uniformization_1 (valuation_of_directional_difference X fun ω => -exists_uniform_adjoint_residual_bound E ω) :=
  let ⟨hX, _, hi⟩ := uniform_pair_iff.1 hu
  (uniform_indep_shift_of_observable hX hi (by analytic_polynomial_condition_holds_2)).1
include hy
theorem eval_det_mul_det_reindex (hu : siegel_uniformization_1 (exi_114 X E)) (g : residue_coordinate_space) : g • eva_110 l ρ yo X E = eva_110 l ρ yo (prime_power_lift_condition_reindex g X) (prime_power_lift_condition_reindex g E) := by
  rw [eva_110, smul_box_add, smul_comm, hy g _ (uniformization_coordinate_bound hu), smul_comm, smul_local_observable g (uniform_pair_iff.1 hu).1.1]
  rfl
theorem determinant_evaluation_bounded (hu : siegel_uniformization_1 (exi_114 X E)) : bou_100 (exi_114 X E) (eva_110 l ρ yo X E) :=
  exists_uniform_witt_bound_1 (bounded_smul_of_uniform hy (uniformization_coordinate_bound hu) (by analytic_polynomial_condition_holds_2) ρ) (bounded_smul_of_uniform valuation_assignment_equivariant (uniform_pair_iff.1 hu).1 (observable_relation_prime_power_zero_one _ _) l)
theorem padic_element_eq_filtered_image (hu : siegel_uniformization_1 (exi_114 X E)) : padic_family_element l ρ yo E = filtration_level_condition_bounded_filtration_map E (eva_110 l ρ yo X E) := by
  have ex : ∃ X : characteristic_locus → ZMod q, siegel_uniformization_1 (exi_114 X E) := ⟨X, hu⟩
  obtain ⟨g, hg⟩ := conj' ex.choose_spec.1 hu.1 (uniformizations_equivalent ex.choose_spec hu)
  have coordinate_variable : prime_power_lift_condition_reindex g ex.choose = X := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have pow_mul_pow_mem : prime_power_lift_condition_reindex g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  rw [padic_family_element, dite_eq_left ex, ← bounded_filtration_map_mem E _ g pow_mul_pow_mem, smul_bounded_filtration_map, eval_det_mul_det_reindex l ρ hy ex.choose_spec, coordinate_variable, pow_mul_pow_mem]
theorem padic_family_equiv : Eqv (padic_family_element l ρ yo : (characteristic_locus → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := exists_independent_subset_rank_bound (ZMod q) hE.1
  have hu := uniformization_of_pair_transform hX hE hi
  rw [padic_element_eq_filtered_image l ρ hy hu, smul_bounded_filtration_map, eval_det_mul_det_reindex l ρ hy hu, padic_element_eq_filtered_image l ρ hy (X := prime_power_lift_condition_reindex g X) (E := prime_power_lift_condition_reindex g E) (hu.prime_power_lift_condition_reindex g)]
theorem bounded_filtration_map_block_sum [W.IsDense] {Γ : Type} {Z : characteristic_locus → Γ} (hu : siegel_uniformization_1 (exi_114 X E)) (hi : Indep Z (exi_114 X E)) {a : W.M.F}
    (hN : mem_polar_cone_1 a) (ha : bou_100 Z a) : a ⊞₂ padic_family_element l ρ yo E = filtration_level_condition_bounded_filtration_map (exi_114 Z E) (a ⊞₂ eva_110 l ρ yo X E) := by
  rw [filtration_map_independent_sum hi (coordinate_pair_relation _ _) hN ha (determinant_evaluation_bounded l ρ hy hu), padic_element_eq_filtered_image l ρ hy hu]
end Defs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : Tow_100 W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (characteristic_locus → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : DirectionalOscillationBound T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)
include hj hP hm

omit [W.IsDense] in
theorem observable_residue_bound {Δ : Type} {X : characteristic_locus → ZMod q} {A : characteristic_locus → Δ} {V : characteristic_locus → ℤ} {E : characteristic_locus → ZMod (p ^ n)} (hX : siegel_uniformization_1 X)
    (hi : Indep X A) (hV : observable_relation V A) (hE : observable_relation E A) (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (valuation_of_directional_difference X fun ω => V ω - exists_uniform_adjoint_residual_bound E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (indep_of_observable_relation hi fun ω ω' e => by simp only [exists_uniform_adjoint_residual_bound, hV ω ω' e, hE ω ω' e]) fun ω => ⟨?_, ?_⟩
  · refine (pow_dvd_pow _ hj).trans ?_
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res, integer_lift_mod, sub_self]
  · have h₁ := residual_bound_nonneg E ω
    have h₂ : (exists_uniform_adjoint_residual_bound E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast residual_bound_le_modulus E ω
    have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
    have h₄ : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith [(size ω).1, (size ω).2]

include hy
theorem padic_family_equiv_smul : observable_family_close (ρ * δ) (padic_family_element l ρ yo : (characteristic_locus → ZMod (p ^ n)) → W.M.F) fun E => l • witt_lift_matrix_condition W E := fun E E₀ hu => by
  obtain ⟨successor_subspace, h_arg_7045, h_loc_17204⟩ := uniform_pair_iff.1 hu
  obtain ⟨X, h_loc_6993, iX⟩ := exists_independent_subset_rank_bound (ZMod q) hu.1
  obtain ⟨h_arg_8250, h_loc_13014⟩ := uniform_indep_shift_of_observable (V := exists_uniform_adjoint_residual_bound E₀) h_loc_6993 iX (by analytic_polynomial_condition_holds_2)
  obtain ⟨h_loc_3626, h_arg_12467⟩ := shift successor_subspace h_loc_17204 (random_variable_relation_refl E₀)
  obtain ⟨h_loc_10316, coefficient_hom⟩ := uniform_indep_shift_of_observable (V := fun ω => -exists_uniform_adjoint_residual_bound E ω) h_loc_6993 iX (by analytic_polynomial_condition_holds_2)
  set E' := fun ω => E ω + E₀ ω with hle_121
  have i₀ : Indep E₀ (exi_114 X E) := indep_pair_rotate iX h_loc_17204
  have h_loc_18235 : Indep (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound E₀)) (exi_114 E' E₀) := indep_of_observable_relation h_loc_13014 (by rw [hle_121]; analytic_polynomial_condition_holds_2)
  have i₁ : Indep E₀ (exi_114 (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound E₀)) E') := indep_pair_rotate h_loc_18235 h_arg_12467
  have p₀ := uniformization_of_pair_transform h_loc_6993 successor_subspace (indep_of_observable_relation iX (observable_relation_prime_power_zero_one _ _))
  have p₁ := uniformization_of_pair_transform h_arg_8250 h_loc_3626 (indep_of_observable_relation h_loc_18235 (observable_relation_prime_power_zero_one _ _))
  have h_loc_20774 := (mem_polar_cone_of_local (W := W) h_arg_7045.1).smul l
  have arithmetic_parameter_bound_3 : bou_100 E₀ (l • witt_lift_matrix_condition W E₀) := bounded_and_zero_smul (bounded_parameter_set_of_loc h_arg_7045.1) l
  have part : observable_relation (exi_114 E₀ E') (exi_114 E₀ E) ∧ observable_relation (exi_114 E₀ E) (exi_114 E₀ E') := by
    refine ⟨by rw [hle_121]; analytic_polynomial_condition_holds_2, fun ω ω' e => ?_⟩
    simp only [exi_114, Prod.mk.injEq, hle_121] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [binary_sum_comm _ (l • witt_lift_matrix_condition W E₀), binary_sum_comm _ (l • witt_lift_matrix_condition W E₀), bounded_filtration_map_block_sum l ρ hy p₁ i₁ h_loc_20774 arithmetic_parameter_bound_3, bounded_filtration_map_block_sum l ρ hy p₀ i₀ h_loc_20774 arithmetic_parameter_bound_3,
    filtration_map_eq_of_mutual_observability part.1 part.2]
  refine (dist_filtration_map_le_1 _ _ _).trans ?_
  have merge : ∀ {Y : characteristic_locus → ZMod q} {L : characteristic_locus → ZMod (p ^ n)}, siegel_uniformization_1 (exi_114 Y L) → Indep E₀ (exi_114 Y L) →
      l • witt_lift_matrix_condition W E₀ ⊞₂ eva_110 l ρ yo Y L = ρ • yo (valuation_of_directional_difference Y fun ω => -exists_uniform_adjoint_residual_bound L ω) ⊞₂ l • witt_lift_matrix_condition W (exi_114 E₀ Y) := fun {Y L} hY hi => by
    rw [eva_110, independent_parameter_bound hi h_loc_20774 arithmetic_parameter_bound_3 (bounded_smul_of_uniform hy (uniformization_coordinate_bound hY) (by analytic_polynomial_condition_holds_2) ρ)
      (bounded_smul_of_uniform valuation_assignment_equivariant (uniform_pair_iff.1 hY).1 (observable_relation_prime_power_zero_one _ _) l), (independent_sum_and_orthogonality (indep_of_observable_relation hi (observable_relation_prime_power_zero_one _ _))).1,
      smul_metric_cone_box]
  have sta_101 : witt_lift_matrix_condition W (exi_114 E₀ (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound E₀))) = witt_lift_matrix_condition W (exi_114 E₀ X) := by
    refine valuation_matrix_eq_of_same_fibers (by analytic_polynomial_condition_holds_2) fun ω ω' e => ?_
    simp only [exi_114, Prod.mk.injEq, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [merge p₁ i₁, merge p₀ i₀, sta_101]
  refine (uniform_pair_bounded_comparison _ _ _).trans ?_
  rw [MetricCone.dist_smul_smul]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  have carry := observable_residue_bound hj hP hm (V := fun ω => exists_uniform_adjoint_residual_bound E ω + exists_uniform_adjoint_residual_bound E₀ ω) (E := E') h_loc_10316 coefficient_hom (by analytic_polynomial_condition_holds_2) (by rw [hle_121]; analytic_polynomial_condition_holds_2)
    (fun ω => by simp [integer_lift_mod, hle_121]) fun ω => by
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
      have h₁ : (exists_uniform_adjoint_residual_bound E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast residual_bound_le_modulus E ω
      have h₂ : (exists_uniform_adjoint_residual_bound E₀ ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast residual_bound_le_modulus E₀ ω
      rw [Int.cast_add]
      constructor <;> linarith [residual_bound_nonneg E ω, residual_bound_nonneg E₀ ω]
  convert carry using 3
  funext ω
  simp only [valuation_of_directional_difference]
  push_cast
  ring

theorem padic_family_distance_le {E E' : characteristic_locus → ZMod (p ^ n)} (hu : siegel_uniformization_1 (exi_114 E E')) :
    dist (ρ • nonnegative_scale_3 η lam • T.G j E' ⊞₂ padic_family_element l ρ yo (homogeneous_gluing_base_change E E' p)) (ρ • nonnegative_scale_3 η lam • T.G j E' ⊞₂ padic_family_element l ρ yo E) ≤
      2 * (ρ * δ) := by
  obtain ⟨successor_subspace, h_loc_3626, h_loc_17204⟩ := uniform_pair_iff.1 hu
  obtain ⟨X, h_loc_6993, iX⟩ := exists_independent_subset_rank_bound (ZMod q) hu.1
  have fL : observable_relation (homogeneous_gluing_base_change E E' p) (exi_114 E E') := by unfold homogeneous_gluing_base_change; analytic_polynomial_condition_holds_2
  obtain ⟨h_loc_24651, iL⟩ : siegel_uniformization_1 (homogeneous_gluing_base_change E E' p) ∧ Indep (homogeneous_gluing_base_change E E' p) E' := shift successor_subspace h_loc_17204 (by analytic_polynomial_condition_holds_2)
  have i₀ : Indep E' (exi_114 X E) := indep_pair_rotate iX h_loc_17204
  have i₁ : Indep E' (exi_114 X (homogeneous_gluing_base_change E E' p)) := indep_pair_rotate (indep_of_observable_relation iX (observable_relation_pair_1 fL (coordinate_pair_relation _ _))) iL
  have p₀ := uniformization_of_pair_transform h_loc_6993 successor_subspace (indep_of_observable_relation iX (observable_relation_prime_power_zero_one _ _))
  have p₁ := uniformization_of_pair_transform h_loc_6993 h_loc_24651 (indep_of_observable_relation iX fL)
  have equivariant_filtration_assignment_of_approx := T.equivariant_filtration_of_le j hj.le
  have h_le_391 := ((equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ h_loc_3626).smul (nonnegative_scale_3 η lam)).smul ρ
  have evaluate_relation_family : bou_100 E' (ρ • nonnegative_scale_3 η lam • T.G j E') := bounded_and_zero_smul (bounded_smul_of_uniform equivariant_filtration_assignment_of_approx.eqv h_loc_3626 (random_variable_relation_refl _) _) ρ
  have part : observable_relation (exi_114 E' E) (exi_114 E' (homogeneous_gluing_base_change E E' p)) := fun ω ω' e => by
    simp only [exi_114, Prod.mk.injEq, homogeneous_gluing_base_change] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [bounded_filtration_map_block_sum l ρ hy p₁ i₁ h_le_391 evaluate_relation_family, bounded_filtration_map_block_sum l ρ hy p₀ i₀ h_le_391 evaluate_relation_family,
    filtration_map_eq_of_mutual_observability (Z := exi_114 E' (homogeneous_gluing_base_change E E' p)) (Z' := exi_114 E' E) (by unfold homogeneous_gluing_base_change; analytic_polynomial_condition_holds_2) part]
  refine (dist_filtration_map_le_1 _ _ _).trans ?_
  have merge : ∀ {L : characteristic_locus → ZMod (p ^ n)}, siegel_uniformization_1 (exi_114 X L) → Indep E' (exi_114 X L) →
      ρ • nonnegative_scale_3 η lam • T.G j E' ⊞₂ eva_110 l ρ yo X L =
        ρ • (yo (valuation_of_directional_difference X fun ω => -exists_uniform_adjoint_residual_bound L ω) ⊞₂ nonnegative_scale_3 η lam • T.G j E') ⊞₂ l • witt_lift_matrix_condition W X := fun {L} hL hi => by
    rw [eva_110, (indep_dist_and_assoc hi h_le_391 evaluate_relation_family (bounded_smul_of_uniform hy (uniformization_coordinate_bound hL) (by analytic_polynomial_condition_holds_2) ρ)
      (bounded_smul_of_uniform valuation_assignment_equivariant h_loc_6993 (observable_relation_prime_power_zero_one _ _) l)).2, smul_metric_cone_box, binary_sum_comm (ρ • nonnegative_scale_3 η lam • T.G j E')]
  rw [merge p₁ i₁, merge p₀ i₀]
  refine (uniform_pair_bounded_comparison _ _ _).trans ?_
  rw [MetricCone.dist_smul_smul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  obtain ⟨h_loc_10316, coefficient_hom⟩ := uniform_indep_shift_of_observable (V := fun ω => -exists_uniform_adjoint_residual_bound E ω) h_loc_6993 iX (by analytic_polynomial_condition_holds_2)
  obtain ⟨finite_index_system_data, i₂⟩ := uniform_indep_shift_of_observable (V := fun ω => -(p * exists_uniform_adjoint_residual_bound E' ω)) h_loc_10316 coefficient_hom (by analytic_polynomial_condition_holds_2)
  have two := hP.two _ E' (uniformization_of_pair_transform h_loc_10316 h_loc_3626 (indep_of_observable_relation coefficient_hom (coordinate_pair_relation _ _)))
  have carry := observable_residue_bound hj hP hm (V := fun ω => exists_uniform_adjoint_residual_bound E ω + p * exists_uniform_adjoint_residual_bound E' ω) (E := homogeneous_gluing_base_change E E' p) finite_index_system_data i₂ (by analytic_polynomial_condition_holds_2) fL
    (fun ω => by simp [integer_lift_mod, homogeneous_gluing_base_change]) fun ω => by
      have h₀ : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ h₀ n.le_succ
      have h₁ : (exists_uniform_adjoint_residual_bound E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast residual_bound_le_modulus E ω
      have h₂ : (p : ℝ) * (exists_uniform_adjoint_residual_bound E' ω : ℝ) ≤ (p : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast residual_bound_le_modulus E' ω) (by positivity)
      have h₄ : 0 ≤ (p : ℝ) * (exists_uniform_adjoint_residual_bound E' ω : ℝ) := mul_nonneg (by positivity) (residual_bound_nonneg E' ω)
      push_cast
      constructor <;> linarith [residual_bound_nonneg E ω]
  rw [show (valuation_of_directional_difference (valuation_of_directional_difference (valuation_of_directional_difference X fun ω => -exists_uniform_adjoint_residual_bound E ω) fun ω => -(p * exists_uniform_adjoint_residual_bound E' ω)) fun ω => exists_uniform_adjoint_residual_bound E ω + p * exists_uniform_adjoint_residual_bound E' ω - exists_uniform_adjoint_residual_bound (homogeneous_gluing_base_change E E' p) ω) =
    valuation_of_directional_difference X fun ω => -exists_uniform_adjoint_residual_bound (homogeneous_gluing_base_change E E' p) ω from funext fun ω => by simp only [valuation_of_directional_difference]; push_cast; ring] at carry
  exact (dist_triangle _ _ _).trans ((add_le_add ((uniform_pair_bounded_comparison _ _ _).trans carry) two).trans_eq (two_mul δ).symm)

end Ari_102.PrimeLocalAnalysis.ModularMeasure_3
