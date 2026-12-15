module
public import P.ProjectiveImageCriterion_M17294
public import P.Core_M53727
public import P.Closed_M69452
public import P.Core_M09732
public import P.EventuallyFixesFiltration_M19020
import P.ExistsBihomogeneousCoordinates_M78255
import P.FramePredicateRename_M01681
import P.DistNormalizeLeOfZero_M88122
import P.BoundedFiltration_M26432

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

structure NormalizedMeasureAction (K : Type) [Field K] where
  M : Fin_101.{0} K
  mass : M.paired_integrals_eq_diagonal = 1
  F : configuration_space prime_measure_index → M.F
  act : int_102.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) M.toint_102
  ratio_multiplier_eq : ∀ g ι [Fintype ι] (S : M.Sub ι), Fin_101.eta_100 (M := M) ((act.hom g).app ι S) = Fin_101.eta_100 S
  map_step_move : ∀ (g : configuration_permutation_subgroup prime_measure_index) (x : configuration_space prime_measure_index) a, x.EventualResidueModel → (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : configuration_function_condition configuration_space.EventualResidueModel F
  normal : ∀ x x' : configuration_space prime_measure_index, x.EventualResidueModel → x'.EventualResidueModel → ∃ p q r, ∀ a b,
    Fin_101.eta_100 (M := M) ((F x).step a ⊓ (F x').step b) = local_factor p q r a b
  scale : ∀ (ξ : ℝ≥0) (x : configuration_space prime_measure_index), ξ ≠ 0 → x.EventualResidueModel → F (x.eval_weighted_homogeneous_scale ξ) = ξ • F x
  add : ∀ I I' (x x' : configuration_space prime_measure_index), x.FiniteLeftContinuousFiltration I → x'.FiniteLeftContinuousFiltration I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : configuration_space prime_measure_index), x.FiniteLeftContinuousFiltration I → F (x.lift ϱ I) = (ϱ • F (configuration_space.F (exists_integral_tuple_of_valuation_bound I))) ⊞₂ F x
  dist_lift_eq : ∀ (ϱ : ℝ≥0) I (x x' : configuration_space prime_measure_index), x.FiniteLeftContinuousFiltration I → x'.FiniteLeftContinuousFiltration I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')
  power : ∀ {m} (c : DisjointPrimeBlocks m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → configuration_space prime_measure_index) (a : κ → ℝ), (∀ i j, (x i j).FiniteLeftContinuousFiltration (c.I j)) →
    Fin_101.eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      Fin_101.eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i)
        ((F (configuration_space.combine_configurations (List.ofFn (x i)))).step (a i)))

namespace NormalizedMeasureAction
variable {K : Type} [Field K] (A : NormalizedMeasureAction K)
def aeval_preserves_congruence (g : configuration_permutation_subgroup prime_measure_index) (y : A.M.F) : A.M.F := Fin_101.map_mem_cone_of_maps_generators (A.act.hom g) (A.ratio_multiplier_eq g Unit) y
theorem action_step (g : configuration_permutation_subgroup prime_measure_index) (y : A.M.F) (a : ℝ) : (A.aeval_preserves_congruence g y).step a = (A.act.hom g).app Unit (y.step a) :=
  rfl
theorem one_action_eq (y : A.M.F) : A.aeval_preserves_congruence 1 y = y := Mri_100.ext (funext fun _ => A.act.one Unit _)
theorem paired_matrix_action_mul (g h : configuration_permutation_subgroup prime_measure_index) (y : A.M.F) : A.aeval_preserves_congruence (g * h) y = A.aeval_preserves_congruence g (A.aeval_preserves_congruence h y) :=
  Mri_100.ext (funext fun _ => A.act.mul g h Unit _)
instance : MulAction (configuration_permutation_subgroup prime_measure_index) A.M.F where
  smul := A.aeval_preserves_congruence
  one_smul := A.one_action_eq
  mul_smul := A.paired_matrix_action_mul
theorem smul_eq_left_mul_matrix (g : configuration_permutation_subgroup prime_measure_index) (y : A.M.F) : g • y = A.aeval_preserves_congruence g y := rfl
theorem isometry_configuration_permutation (g : configuration_permutation_subgroup prime_measure_index) : Isometry (A.aeval_preserves_congruence g) := Fin_101.isometry_cone_map _ _
instance : IsIsometricSMul (configuration_permutation_subgroup prime_measure_index) A.M.F := ⟨A.isometry_configuration_permutation⟩
theorem configuration_map_equivariant (g : configuration_permutation_subgroup prime_measure_index) {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) : A.aeval_preserves_congruence g (A.F x) = A.F (x.move g.1) :=
  Mri_100.ext (funext fun a => A.map_step_move g x a h)
theorem eventually_bounded_scaled_displacement (g : configuration_permutation_subgroup prime_measure_index) : A.aeval_preserves_congruence g 0 = 0 := Fin_101.cone_map_zero _ _
theorem action_map_add (g : configuration_permutation_subgroup prime_measure_index) (y z : A.M.F) : A.aeval_preserves_congruence g (y ⊞₂ z) = A.aeval_preserves_congruence g y ⊞₂ A.aeval_preserves_congruence g z :=
  Fin_101.map_binary_sum _ _ y z
theorem permutation_smul (g : configuration_permutation_subgroup prime_measure_index) (ξ : ℝ≥0) (y : A.M.F) : A.aeval_preserves_congruence g (ξ • y) = ξ • A.aeval_preserves_congruence g y :=
  Fin_101.map_cone_smul _ _ ξ y
theorem permutation_scalar_action (g : configuration_permutation_subgroup prime_measure_index) (y : A.M.F) (c : ℝ) : A.aeval_preserves_congruence g (y.represents_ultralimit_scalar_action c) = (A.aeval_preserves_congruence g y).represents_ultralimit_scalar_action c :=
  Mri_100.ext rfl
theorem projection_coloring_invariant (g : configuration_permutation_subgroup prime_measure_index) (y : A.M.F) : (A.aeval_preserves_congruence g y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average := by
  unfold aeval_preserves_congruence Fin_101.map_mem_cone_of_maps_generators; exact Mri_100.map_filtration_value _ _ _ y
theorem pairing_permutation_invariant (g : configuration_permutation_subgroup prime_measure_index) (y z : A.M.F) : matrix_family_bilinear_form (A.aeval_preserves_congruence g y) (A.aeval_preserves_congruence g z) = matrix_family_bilinear_form y z :=
  Fin_101.pairing_map_map _ _ y z
def arithmetic_bounds_of_common_scale : Set (A.M.Sub Unit) := {U | ∃ x a, configuration_space.EventualResidueModel x ∧ U = (A.F x).step a}
def GeneratedSublattice {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop := int_102.GeneratedSublattice A.arithmetic_bounds_of_common_scale ι S
theorem map_eq_zero_of_condition : A.F configuration_space.exists_bounded_local_ideal_expansion = 0 := (configuration_function_condition.configuration_map_normalization A.mass eventual_residue_model_closure A.chain).1
theorem top_mem_place_system : ⊤ ∈ A.arithmetic_bounds_of_common_scale :=
  ⟨_, 0, ⟨∅, configuration_space.empty_configuration_filtration⟩, by simp [A.map_eq_zero_of_condition, Mri_100.zero_step]⟩
theorem bottom_satisfies_arithmetic_bounds : ⊥ ∈ A.arithmetic_bounds_of_common_scale :=
  ⟨_, 1, ⟨∅, configuration_space.empty_configuration_filtration⟩, by simp [A.map_eq_zero_of_condition, Mri_100.zero_step]⟩
private theorem generated_sublattice_map_1 {𝒰 𝒰' : Set (A.M.Sub Unit)} (φ : A.M.toint_102.Hom A.M.toint_102)
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒰')
    {ι : Type} [Fintype ι] {S : A.M.Sub ι} (hS : int_102.GeneratedSublattice 𝒰 ι S) : int_102.GeneratedSublattice 𝒰' ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (h _ hU)
  | bot => rw [int_102.Hom.app_bot]; exact .bot _
  | inf _ _ a b => rw [int_102.Hom.app_inf]; exact a.inf b
  | sup _ _ a b => rw [int_102.Hom.app_sup]; exact a.sup b
  | map t _ a => rw [int_102.Hom.map_polynomial_action]; exact a.map t
  | comap t _ a => rw [int_102.Hom.matrix_identity_2]; exact a.comap t
theorem GeneratedSublattice.arithmeticAction_1 {A : NormalizedMeasureAction K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.GeneratedSublattice S) (g : configuration_permutation_subgroup prime_measure_index) :
    A.GeneratedSublattice ((A.act.hom g).app ι S) :=
  generated_sublattice_map_1 A (𝒰 := A.arithmetic_bounds_of_common_scale) (𝒰' := A.arithmetic_bounds_of_common_scale) _
    (fun _ ⟨x, a, hx, e⟩ => ⟨_, a, hx.move g.2, by rw [e]; exact A.map_step_move g x a hx⟩) h
private abbrev finite_support_condition (I : Finset prime_measure_index) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel A.F I) ι S
private theorem finite_support_condition.mono {A : NormalizedMeasureAction K} {I J : Finset prime_measure_index} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.finite_support_condition I S) (le : I ⊆ J) : A.finite_support_condition J S :=
  generated_sublattice_map_1 A (𝒰 := configuration_subspaces configuration_space.EventualResidueModel A.F I) (𝒰' := configuration_subspaces configuration_space.EventualResidueModel A.F J) (int_102.Hom.analytic_at_matrix_of _)
     (fun _ ⟨x, a, hx, hxI, e⟩ => ⟨x, a, hx, hxI.finite_left_continuous_filtration_mono le, e⟩) h
private theorem GeneratedSublattice.polynomial_subalgebra_restriction {A : NormalizedMeasureAction K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.GeneratedSublattice S) :
    ∃ I, A.finite_support_condition I S := by
  unfold GeneratedSublattice at h
  induction h with
  | gen hU => obtain ⟨x, a, ⟨I, hI⟩, e⟩ := hU; exact ⟨I, .gen ⟨x, a, ⟨I, hI⟩, hI, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b =>
    obtain ⟨I, a⟩ := a; obtain ⟨J, b⟩ := b
    exact ⟨I ∪ J, int_102.GeneratedSublattice.inf (a.mono Finset.subset_union_left) (b.mono Finset.subset_union_right)⟩
  | sup _ _ a b =>
    obtain ⟨I, a⟩ := a; obtain ⟨J, b⟩ := b
    exact ⟨I ∪ J, int_102.GeneratedSublattice.sup (a.mono Finset.subset_union_left) (b.mono Finset.subset_union_right)⟩
  | map t _ a => obtain ⟨I, a⟩ := a; exact ⟨I, int_102.GeneratedSublattice.map t a⟩
  | comap t _ a => obtain ⟨I, a⟩ := a; exact ⟨I, int_102.GeneratedSublattice.comap t a⟩
theorem eventual_residue_invariants {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) : (A.F x).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ isi_100 (A.F x) = x.norm :=
  ((configuration_function_condition.configuration_map_normalization A.mass eventual_residue_model_closure A.chain).2.1 x h).imp_right And.left
theorem eventually_bounded_matrix_ratio {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) (b : ℝ) : Fin_101.eta_100 ((A.F x).step b) = matrix_scale_bound x.norm b :=
  ((configuration_function_condition.configuration_map_normalization A.mass eventual_residue_model_closure A.chain).2.1 x h).2.2.1 b
theorem pairing_eq_configuration_sum {I : Finset prime_measure_index} {x x' : configuration_space prime_measure_index} (h : configuration_space.agree_on_finset I x x') :
    matrix_family_bilinear_form (A.F x) (A.F x') = configuration_space.pairing_eq_weighted_sum I x x' :=
  ((configuration_function_condition.configuration_map_normalization A.mass eventual_residue_model_closure A.chain).2.2 I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h).1
theorem pairing_eq_zero_of_disjoint_support {I I' : Finset prime_measure_index} {x x' : configuration_space prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I')
    (hd : Disjoint I I') : matrix_family_bilinear_form (A.F x) (A.F x') = 0 := by
  have e := congrArg (isi_100 · ^ 2) (A.add I I' x x' h h' hd)
  simp only [norm_add_sq_1, (A.eventual_residue_invariants ⟨_, h.add h' hd⟩).2, (A.eventual_residue_invariants ⟨I, h⟩).2, (A.eventual_residue_invariants ⟨I', h'⟩).2,
    configuration_space.norm_add_sq_of_disjoint h h' hd] at e
  linarith
theorem configuration_filtration_compatible (I : Finset prime_measure_index) : Mri_100.compatible_ring_filtrations (A.F (configuration_space.F (exists_integral_tuple_of_valuation_bound I))) (A.F (configuration_space.finite_family_element ⊤ I)) := by
  have e := A.lift 1 I _ (configuration_space.finite_filtration_of_relation le_top)
  rw [NNReal.coe_one, configuration_space.lift_top_one, A.map_eq_zero_of_condition, one_smul] at e
  exact e.symm
theorem configuration_add_relation {I I' : Finset prime_measure_index} {x x' : configuration_space prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I')
    (hd : Disjoint I I') : Mri_100.weighted_witt_matrix_condition (A.F (configuration_space.F (exists_integral_tuple_of_valuation_bound I))) (A.F (configuration_space.finite_family_element ⊤ I)) (A.F (x.add x')) := by
  rw [(A.configuration_filtration_compatible I).weighted_condition_iff_elimination, A.add I I' x x' h h' hd]
  have c := h.exists_agreeing_integral_tuple (ϱ := 0) (h_loc_11591 := 0) le_rfl le_rfl
  rw [h.local_test_iff_exists_nearby_root] at c
  refine HomogeneousEliminationData.box (A.configuration_filtration_compatible I) ?_ ?_
  · show matrix_family_bilinear_form _ _ + matrix_family_bilinear_form _ _ = 0
    rw [A.pairing_eq_configuration_sum c.2.1, A.pairing_eq_configuration_sum c.2.2, configuration_space.weighted_pairing_comm_1 I x, configuration_space.weighted_pairing_comm_1 I x,
      configuration_space.pairing_eq_neg h, add_neg_cancel]
  · show matrix_family_bilinear_form _ _ + matrix_family_bilinear_form _ _ = 0
    rw [A.pairing_eq_zero_of_disjoint_support h' c.2.1.2.1 hd.symm, A.pairing_eq_zero_of_disjoint_support h' c.2.2.2.1 hd.symm, add_zero]
private theorem distance_sq_eq_residue_bound_sub {I : Finset prime_measure_index} {Y Y' : RelationTerm prime_measure_index} (h : Y.power_series_evaluation_condition I) (le : Y ≤ Y') :
    dist (A.F (configuration_space.F Y)) (A.F (configuration_space.F Y')) ^ 2 = exists_uniform_residue_bound I Y - exists_uniform_residue_bound I Y' := by
  have c := configuration_space.exists_pairing_realization h le
  have c₁ := configuration_space.exists_pairing_realization h le_rfl
  have c₂ := configuration_space.exists_pairing_realization (h.trans le) le_rfl
  rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, A.pairing_eq_configuration_sum c.1, A.pairing_eq_configuration_sum c₁.1, A.pairing_eq_configuration_sum c₂.1, c.2, c₁.2, c₂.2]
  ring
private theorem configuration_pairing_zero {I : Finset prime_measure_index} {Y Y' : RelationTerm prime_measure_index} (h : Y.power_series_evaluation_condition I) (h' : Y'.power_series_evaluation_condition I)
    (e : exists_uniform_residue_bound I (Y ⊓ Y') = exists_uniform_residue_bound I Y + exists_uniform_residue_bound I Y') : matrix_family_bilinear_form (A.F (configuration_space.F Y)) (A.F (configuration_space.F Y')) = 0 := by
  obtain ⟨k, I', hd, e, on⟩ := FiniteRenaming.exists_disjoint_moved_supports h h' e
  rw [← A.pairing_permutation_invariant k, A.configuration_map_equivariant k ⟨I, configuration_space.filtration_of_evaluation_condition h⟩, A.configuration_map_equivariant k ⟨I, configuration_space.filtration_of_evaluation_condition h'⟩, configuration_space.move_map, configuration_space.move_map, e]
  exact A.pairing_eq_zero_of_disjoint_support (configuration_space.filtration_of_evaluation_condition h) (configuration_space.filtration_of_evaluation_condition on) hd
theorem dist_le_sqrt_inf_gaps {I : Finset prime_measure_index} {Y Y' : RelationTerm prime_measure_index} (h : Y.power_series_evaluation_condition I) (h' : Y'.power_series_evaluation_condition I) :
    dist (A.F (configuration_space.F Y)) (A.F (configuration_space.F Y')) ≤
      √(exists_uniform_residue_bound I (Y ⊓ Y') - exists_uniform_residue_bound I Y') + √(exists_uniform_residue_bound I (Y ⊓ Y') - exists_uniform_residue_bound I Y) := by
  have int_109 : (Y ⊓ Y').power_series_evaluation_condition I := le_inf h h'
  calc _ ≤ dist (A.F (configuration_space.F (Y ⊓ Y'))) (A.F (configuration_space.F Y)) +
        dist (A.F (configuration_space.F (Y ⊓ Y'))) (A.F (configuration_space.F Y')) := dist_triangle_left _ _ _
    _ = _ := by
      rw [← A.distance_sq_eq_residue_bound_sub int_109 inf_le_left, ← A.distance_sq_eq_residue_bound_sub int_109 inf_le_right, Real.sqrt_sq dist_nonneg,
        Real.sqrt_sq dist_nonneg, add_comm]
theorem configuration_dist_sq {I : Finset prime_measure_index} {Y Y' : RelationTerm prime_measure_index} (h : Y.power_series_evaluation_condition I) (h' : Y'.power_series_evaluation_condition I)
    (hc : Y ≤ Y' ∨ Y' ≤ Y ∨ exists_uniform_residue_bound I (Y ⊓ Y') = exists_uniform_residue_bound I Y + exists_uniform_residue_bound I Y') :
    dist (A.F (configuration_space.F Y)) (A.F (configuration_space.F Y')) ^ 2 = 2 * exists_uniform_residue_bound I (Y ⊓ Y') - exists_uniform_residue_bound I Y - exists_uniform_residue_bound I Y' := by
  rcases hc with le | le | e
  · rw [inf_eq_left.2 le, A.distance_sq_eq_residue_bound_sub h le]; ring
  · rw [inf_eq_right.2 le, dist_comm, A.distance_sq_eq_residue_bound_sub h' le]; ring
  · rw [dist_sq_eq_symm_integral, A.configuration_pairing_zero h h' e, e, (A.eventual_residue_invariants ⟨I, configuration_space.filtration_of_evaluation_condition h⟩).2,
      (A.eventual_residue_invariants ⟨I, configuration_space.filtration_of_evaluation_condition h'⟩).2, (configuration_space.filtration_of_evaluation_condition h).norm_sq_eq_self_pairing,
      (configuration_space.filtration_of_evaluation_condition h').norm_sq_eq_self_pairing, (configuration_space.exists_pairing_realization h le_rfl).2, (configuration_space.exists_pairing_realization h' le_rfl).2]
    ring
private theorem exists_translate_dist_sq (prod : configuration_measure_condition_1 configuration_space.EventualResidueModel A.F) {y : A.M.F} (fin : (Set.range y.step).Finite)
    (differential_membership_iff : ∀ a, A.GeneratedSublattice (y.step a)) (mean : y.mul_volume_ball_le_lintegral_of_circle_average = 0) : ∃ g, dist y (A.aeval_preserves_congruence g y) ^ 2 = 2 * isi_100 y ^ 2 := by
  have : ∀ U : Set.range y.step, ∃ I, A.finite_support_condition I U.1 := fun ⟨_, a, e⟩ => by subst e; exact (differential_membership_iff a).polynomial_subalgebra_restriction
  choose J blo_104 using this
  have := fin.fintype
  obtain ⟨I', g, hd, -, h₁, h₂⟩ := FiniteRenaming.move_exceptional_integer_1 (Finset.univ.sup J)
  have hy (a : ℝ) : A.finite_support_condition (Finset.univ.sup J) (y.step a) :=
    (blo_104 ⟨_, a, rfl⟩).mono (Finset.le_sup (Finset.mem_univ _))
  have zero (I : Finset prime_measure_index) (a : ℝ) : A.finite_support_condition I ((0 : A.M.F).step a) := by
    rw [← A.map_eq_zero_of_condition]; exact .gen ⟨_, a, ⟨∅, configuration_space.empty_configuration_filtration⟩, configuration_space.empty_configuration_filtration, rfl⟩
  have hz' (a : ℝ) : A.finite_support_condition I' ((A.aeval_preserves_congruence g y).step a) :=
    A.generated_sublattice_map_1 (𝒰 := configuration_subspaces configuration_space.EventualResidueModel A.F (Finset.univ.sup J)) (𝒰' := configuration_subspaces configuration_space.EventualResidueModel A.F I') (A.act.hom g)
      (fun _ ⟨x, b, hx, hxI, e⟩ => ⟨_, b, hx.move g.2, hxI.move h₁ h₂,
      by rw [e]; exact A.map_step_move g x b hx⟩) (hy a)
  have := Fin_101.Indep.dist_orthogonal_sum_sq (z := 0) (y' := 0) (configuration_measure_condition_1.alg_100 prod hd) (int_102.generated_sublattice_closed _)
    (int_102.generated_sublattice_closed _) A.mass hy (zero _) (zero _) hz' (by rw [mean, Mri_100.projection_eq_zero_of_galois])
  rw [box_zero_eq_top, zero_box_add_1] at this
  refine ⟨g, this.trans ?_⟩
  have e : dist 0 (A.aeval_preserves_congruence g y) = isi_100 y := by rw [dist_comm, ← A.eventually_bounded_scaled_displacement g]; exact (A.isometry_configuration_permutation g).dist_eq y 0
  rw [e]; show isi_100 y ^ 2 + isi_100 y ^ 2 = _; ring
theorem fixed_point_component_zero (prod : configuration_measure_condition_1 configuration_space.EventualResidueModel A.F)
    (dense : ∀ S : A.M.Sub Unit, ∀ ε > 0, ∃ S', A.GeneratedSublattice S' ∧ Con_101.is_term_conditional_prod S S' < ε)
    (y : A.M.F) (h : ∀ g : configuration_permutation_subgroup prime_measure_index, A.aeval_preserves_congruence g y = y) : y.exists_maximal_ideal_of_valuation = 0 := by
  have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass
  have fix (g : configuration_permutation_subgroup prime_measure_index) : A.aeval_preserves_congruence g y.exists_maximal_ideal_of_valuation = y.exists_maximal_ideal_of_valuation := by
    show A.aeval_preserves_congruence g (y.represents_ultralimit_scalar_action _) = y.represents_ultralimit_scalar_action _; rw [permutation_scalar_action, h]
  have D := Mri_100.dense_finite_step_filtrations (𝒟 := {S | A.GeneratedSublattice S}) (.gen A.top_mem_place_system) (.bot _) (fun _ a _ b => a.sup b) dense
  have key (ε : ℝ) (hε : 0 < ε) : isi_100 y.exists_maximal_ideal_of_valuation < 3 * ε := by
    obtain ⟨z, hz, fin, differential_membership_iff⟩ := Metric.dense_iff.1 D y ε hε
    obtain ⟨g, hg⟩ := A.exists_translate_dist_sq (y := z.exists_maximal_ideal_of_valuation) prod
      (fin.subset (Set.range_subset_iff.2 fun a => Set.mem_range_self _)) (fun a => differential_membership_iff _) (Mri_100.filtration_invariant_eq_zero hm z)
    have d : dist z.exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation < ε := (Mri_100.dist_normalize_le_of_zero hm z y).trans_lt hz
    have e := (A.isometry_configuration_permutation g).dist_eq y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation
    rw [fix] at e
    have t := dist_triangle z.exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation (A.aeval_preserves_congruence g z.exists_maximal_ideal_of_valuation)
    have t' := dist_triangle y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation 0
    have n : isi_100 z.exists_maximal_ideal_of_valuation ≤ 2 * dist z.exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation := by
      nlinarith [dist_nonneg (x := z.exists_maximal_ideal_of_valuation) (y := A.aeval_preserves_congruence g z.exists_maximal_ideal_of_valuation), dist_comm y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation,
        dist_nonneg (x := z.exists_maximal_ideal_of_valuation) (y := 0)]
    linarith [dist_comm y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation, (show dist z.exists_maximal_ideal_of_valuation 0 = isi_100 z.exists_maximal_ideal_of_valuation from rfl),
      (show dist y.exists_maximal_ideal_of_valuation 0 = isi_100 y.exists_maximal_ideal_of_valuation from rfl)]
  refine gauge_eq_zero_iff.1 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) dist_nonneg)
  linarith [key (ε / 3) (by positivity)]
end NormalizedMeasureAction

end Ari_102
