import Statements.BogomolovMiyaokaYau
import P.PolynomialCoefficientCondition_M72967
import P.BogomolovMiyaokaYauCondition_M52319

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace BogomolovMiyaokaYau_1

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain

theorem forms_on_eq_up : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.formsOn = @w_arith.SmoothCurve_1.formsOn_1 := rfl
theorem constants_eq_up : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.constants = @w_arith.SmoothCurve_1.constants_1 := rfl
theorem local_ring_eq_up : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.localRing = @w_arith.SmoothCurve_1.localRing_1 := rfl
theorem power_eq_up : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.power = @w_arith.SmoothCurve_1.exists_joint_modular_model := rfl
theorem pluriforms_on_eq_up : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.pluriformsOn = @w_arith.SmoothCurve_1.differential_tensor_span := rfl
theorem has_value_eq_up : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.HasValue = @w_arith.SmoothCurve_1.has_value_at := rfl
theorem jacobian_with_eq_up : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.jacobianWith = @w_arith.SmoothCurve_1.auxiliary_polynomial_transform := rfl
theorem is_dualising_eq_up : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsDualising = @w_arith.SmoothCurve_1.relative_derivation_condition_1 := rfl
theorem is_nodal_eq_up : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsNodal = @w_arith.SmoothCurve_1.mordell_derivation_hypothesis := rfl
theorem plane_ring_eq_up : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.PlaneRing = @w_arith.SmoothCurve_1.plane_curve_algebra := rfl
theorem is_chart_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsChart = @w_arith.ValuedFieldExtensions_5.SchemeSetting_1.AnalyticGroupCoordinatesAtOne := rfl
theorem wedge_index_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.wedgeIndex = @w_arith.ValuedFieldExtensions_5.SchemeSetting_1.module_tuple_bound := rfl
theorem node_ring_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeRing = @w_arith.ValuedFieldExtensions_5.SchemeSetting_1.principal_algebra := rfl
theorem is_node_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsNode = @w_arith.ValuedFieldExtensions_5.SchemeSetting_1.section_condition_at := rfl
theorem is_thick_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsThick = @w_arith.ValuedFieldExtensions_5.SchemeSetting_1.point_multiplicity_condition := rfl
theorem node_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.Node = @w_arith.ValuedFieldExtensions_5.SchemeSetting_1.marked_geometric_fiber := rfl
theorem local_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.Local = @w_arith.ValuedFieldExtensions_5.SchemeSetting_1.Local_1 := rfl
theorem rho_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.rho = @w_arith.ValuedFieldExtensions_5.SchemeSetting_1.lie_representation_of_adjoint_generation := rfl
theorem node_sum_eq_internal : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nodeSum = @w_arith.ValuedFieldExtensions_5.SchemeSetting_1.arithmetic_scheme_invariant := rfl

variable {F : Type} [Field F]

def up (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F) : w_arith.SmoothCurve_1 F :=
  @w_arith.SmoothCurve_1.mk F _ C.X C.hom C.smooth C.proper C.integral

def down (C : w_arith.SmoothCurve_1 F) : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F :=
  @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem up_down (C : w_arith.SmoothCurve_1 F) : up (down C) = C := rfl
theorem down_up (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F) : down (up C) = C := rfl

theorem exists_bounded_integral_vectors {p : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F → Prop} {q : w_arith.SmoothCurve_1 F → Prop} (h : ∀ C, p C ↔ q (up C)) :
    (∀ C, p C) ↔ ∀ C, q C :=
  ⟨fun H C => (h (down C)).mp (H (down C)), fun H C => (h C).mpr (H (up C))⟩

theorem exists_curve_iff_up {p : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F → Prop} {q : w_arith.SmoothCurve_1 F → Prop} (h : ∀ C, p C ↔ q (up C)) :
    (∃ C, p C) ↔ ∃ C, q C :=
  ⟨fun ⟨C, H⟩ => ⟨_, (h C).mp H⟩, fun ⟨C, H⟩ => ⟨down C, (h _).mpr H⟩⟩

section
variable (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F)

theorem forms_eq_up : C.forms = (up C).filtered_piece_le_homogeneous_image := rfl
theorem genus_eq_lifted_invariant : C.genus = (up C).prime_matrix_condition_of_siegel_geometry := rfl
theorem pluriforms_eq_up : C.pluriforms = (up C).tensor_differentials := rfl
theorem mass_eq_up : C.mass = (up C).paired_integrals_eq_diagonal := rfl
theorem eq_restrict : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.restrict F _ C = @w_arith.ValuedFieldExtensions_5.SchemeSetting_1.exists_algebraically_closed_lift F _ (up C) := rfl
theorem is_generator_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsGenerator F _ C = @w_arith.ValuedFieldExtensions_5.SchemeSetting_1.relative_derivation_pair_condition F _ (up C) := rfl
theorem rel_finset_sup_of_approximation : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral F _ C = @w_arith.ValuedFieldExtensions_5.SchemeSetting_1.finite_monomial_family_bound F _ (up C) := rfl
theorem wedge_norm_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.wedgeNorm F _ C = @w_arith.ValuedFieldExtensions_5.SchemeSetting_1.archimedean_section_weight F _ (up C) := rfl
theorem global_sections_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalSections F _ C = @w_arith.ValuedFieldExtensions_5.SchemeSetting_1.integral_differential_tensor_lattice F _ (up C) := rfl
theorem is_base_change_eq_up {E : Type} [Field E] [Algebra F E] (C' : BogomolovMiyaokaYau.Arithmetic.SmoothCurve E) :
    @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsBaseChange F _ C E _ _ C' = @w_arith.SmoothCurve_1.is_curve_cover F _ (up C) E _ _ (up C') := rfl

theorem is_model_eq_integral_projective_family : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsModel F _ C = @w_arith.ValuedFieldExtensions_5.SchemeSetting_1.IntegralProjectiveFamily F _ (up C) := by
  funext
  exact propext ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem is_frame_eq_lifted_basis : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsFrame F _ C = @w_arith.ValuedFieldExtensions_5.SchemeSetting_1.IntegralDifferentialBasis F _ (up C) := by
  funext
  exact propext ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem is_stable_eq_patch_cover : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsStable F _ C = @w_arith.ValuedFieldExtensions_5.SchemeSetting_1.ValuationPatchCover F _ (up C) := by
  funext
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsStable w_arith.ValuedFieldExtensions_5.SchemeSetting_1.ValuationPatchCover
  rewrite [is_model_eq_integral_projective_family C]
  rfl

variable [NumberField F]

theorem det_degree_eq_differential_tensor_weight : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.detDegree F _ _ C = @w_arith.ValuedFieldExtensions_5.SchemeSetting_1.differential_tensor_weight F _ _ (up C) := rfl

theorem nu_eq_up : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nu C = w_arith.ValuedFieldExtensions_5.SchemeSetting_1.exists_fixed_tripotent_of_idempotent (up C) := by
  funext l
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nu w_arith.ValuedFieldExtensions_5.SchemeSetting_1.exists_fixed_tripotent_of_idempotent
  rewrite [is_model_eq_integral_projective_family C]
  rfl

theorem tau_eq_local_component_lifting_up : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.tau C = w_arith.ValuedFieldExtensions_5.SchemeSetting_1.local_component_lifting (up C) := by
  funext l
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.tau w_arith.ValuedFieldExtensions_5.SchemeSetting_1.local_component_lifting
  rewrite [is_model_eq_integral_projective_family C]
  rfl

end

theorem bounds_with_iff_internal (g d : ℕ) (ε A : ℝ) : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.BoundsWith g d ε A ↔ w_arith.ValuedFieldExtensions_5.SchemeSetting_1.bogomolov_miyaoka_yau_bound g d ε A := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.BoundsWith w_arith.ValuedFieldExtensions_5.SchemeSetting_1.bogomolov_miyaoka_yau_bound BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForCurves w_arith.ValuedFieldExtensions_5.SchemeSetting_1.uniform_field_map_condition
  refine forall₂_congr fun F E => forall₅_congr fun _ _ _ _ _ => exists_bounded_integral_vectors fun C => exists_bounded_integral_vectors fun C' => ?_
  try beta_reduce
  rewrite [is_stable_eq_patch_cover C', is_frame_eq_lifted_basis C', det_degree_eq_differential_tensor_weight C', nu_eq_up C, tau_eq_local_component_lifting_up C, genus_eq_lifted_invariant C, node_sum_eq_internal]
  exact Iff.rfl

theorem computable_bounds_iff_internal : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ComputableBounds ↔ w_arith.ValuedFieldExtensions_5.SchemeSetting_1.polynomial_coefficient_condition_15 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ComputableBounds w_arith.ValuedFieldExtensions_5.SchemeSetting_1.polynomial_coefficient_condition_15
  refine exists_congr fun A => and_congr Iff.rfl ?_
  exact forall₄_congr fun g d n ε => imp_congr Iff.rfl (imp_congr Iff.rfl (bounds_with_iff_internal g d ε _))

theorem section_identities_iff_internal : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.SectionIdentities ↔ w_arith.ValuedFieldExtensions_5.SchemeSetting_1.bogomolov_miyaoka_yau_condition_1 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.SectionIdentities w_arith.ValuedFieldExtensions_5.SchemeSetting_1.bogomolov_miyaoka_yau_condition_1 BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForModels w_arith.ValuedFieldExtensions_5.SchemeSetting_1.differential_system_condition_3
  refine forall₃_congr fun E _ _ => exists_bounded_integral_vectors fun C => ?_
  try beta_reduce
  rewrite [is_model_eq_integral_projective_family C]
  exact Iff.rfl

theorem degree_identities_iff_internal : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.DegreeIdentities ↔ w_arith.ValuedFieldExtensions_5.SchemeSetting_1.tripotent_bogomolov_miyaoka_yau_condition := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.DegreeIdentities w_arith.ValuedFieldExtensions_5.SchemeSetting_1.tripotent_bogomolov_miyaoka_yau_condition BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForModels w_arith.ValuedFieldExtensions_5.SchemeSetting_1.differential_system_condition_3
  refine forall₃_congr fun E _ _ => exists_bounded_integral_vectors fun C => ?_
  try beta_reduce
  rewrite [is_model_eq_integral_projective_family C, is_frame_eq_lifted_basis C, det_degree_eq_differential_tensor_weight C, wedge_norm_eq_up C, rel_finset_sup_of_approximation C, mass_eq_up C]
  exact Iff.rfl

theorem node_identities_iff_internal : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeIdentities ↔ w_arith.ValuedFieldExtensions_5.SchemeSetting_1.geometric_inequality_condition := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeIdentities w_arith.ValuedFieldExtensions_5.SchemeSetting_1.geometric_inequality_condition
  refine forall₂_congr fun E A => forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ => exists_bounded_integral_vectors fun C => ?_
  try beta_reduce
  rewrite [is_model_eq_integral_projective_family C]
  exact Iff.rfl

theorem rank_eq_iff_chern_number_inequality : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.RankEq ↔ w_arith.ValuedFieldExtensions_5.SchemeSetting_1.chern_number_inequality := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.RankEq w_arith.ValuedFieldExtensions_5.SchemeSetting_1.chern_number_inequality BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForCurves w_arith.ValuedFieldExtensions_5.SchemeSetting_1.uniform_field_map_condition
  refine forall₂_congr fun F E => forall₅_congr fun _ _ _ _ _ => exists_bounded_integral_vectors fun C => exists_bounded_integral_vectors fun C' => ?_
  try beta_reduce
  rewrite [is_model_eq_integral_projective_family C', genus_eq_lifted_invariant C]
  exact Iff.rfl

theorem fibre_identities_iff_internal : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.FibreIdentities ↔ w_arith.ValuedFieldExtensions_5.SchemeSetting_1.majorant_bogomolov_miyaoka_yau_condition := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.FibreIdentities w_arith.ValuedFieldExtensions_5.SchemeSetting_1.majorant_bogomolov_miyaoka_yau_condition
  refine forall₂_congr fun E A => forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ => exists_bounded_integral_vectors fun C => ?_
  try beta_reduce
  rewrite [is_model_eq_integral_projective_family C]
  exact Iff.rfl

theorem global_model_iff_internal : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel ↔ w_arith.ValuedFieldExtensions_5.SchemeSetting_1.bogomolov_miyaoka_yau_condition := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel w_arith.ValuedFieldExtensions_5.SchemeSetting_1.bogomolov_miyaoka_yau_condition
  refine exists_curve_iff_up fun C => ?_
  try beta_reduce
  rewrite [is_stable_eq_patch_cover C, genus_eq_lifted_invariant C]
  exact Iff.rfl

theorem iff : BogomolovMiyaokaYau.Statement ↔
    w_arith.ValuedFieldExtensions_5.SchemeSetting_1.polynomial_coefficient_condition_15 ∧
    w_arith.ValuedFieldExtensions_5.SchemeSetting_1.bogomolov_miyaoka_yau_condition_1 ∧
    w_arith.ValuedFieldExtensions_5.SchemeSetting_1.tripotent_bogomolov_miyaoka_yau_condition ∧
    w_arith.ValuedFieldExtensions_5.SchemeSetting_1.geometric_inequality_condition ∧
    w_arith.ValuedFieldExtensions_5.SchemeSetting_1.chern_number_inequality ∧
    w_arith.ValuedFieldExtensions_5.SchemeSetting_1.majorant_bogomolov_miyaoka_yau_condition ∧
    w_arith.ValuedFieldExtensions_5.SchemeSetting_1.bogomolov_miyaoka_yau_condition :=
  and_congr computable_bounds_iff_internal <|
  and_congr section_identities_iff_internal <|
  and_congr degree_identities_iff_internal <|
  and_congr node_identities_iff_internal <|
  and_congr rank_eq_iff_chern_number_inequality <|
  and_congr fibre_identities_iff_internal <|
  global_model_iff_internal

end BogomolovMiyaokaYau_1

end
