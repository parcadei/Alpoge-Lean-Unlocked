module

public import P.ResidueWeightEqSucc_M71103
public import P.DistTranslateScaledSum_M19375
public import P.UltraproductQuotient_M97898
import P.SpecializationValueEqPairingSub_M39259

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Mri_100
variable {L : Type*} [CompleteValuedLattice L]
open MetricCone
theorem pairing_sup_inf_relation (x : Mri_100 L) (S T : L) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top T) x ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (S ⊔ T)) x + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (S ⊓ T)) x :=
  IntegrableFunctions_2.pairing_sup_inf_relation x S T
theorem bilinear_filtration_degree (z x : Mri_100 L) : matrix_family_bilinear_form z x = filtration_degree (fun S => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x) z :=
  IntegrableFunctions_2.bilinear_filtration_degree z x
theorem pairing_top_eq (x : Mri_100 L) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top ⊤) x = x.mul_volume_ball_le_lintegral_of_circle_average := IntegrableFunctions_2.pairing_top_eq x
theorem pairing_le_norm_mul_sqrt (S T : L) (x : Mri_100 L) :
    |matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top T) x| ≤ isi_100 x * √(Con_101.is_term_conditional_prod S T) :=
  IntegrableFunctions_2.pairing_le_norm_mul_sqrt S T x
theorem bilinear_form_mono (S : L) {x y : Mri_100 L} (h : x ≤ y) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) y :=
  IntegrableFunctions_2.bilinear_form_mono S h
theorem projection_coloring_mono {x y : Mri_100 L} (h : x ≤ y) : x.mul_volume_ball_le_lintegral_of_circle_average ≤ y.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [← pairing_top_eq, ← pairing_top_eq]
  exact bilinear_form_mono ⊤ h
theorem eq_of_le_of_reverse_weight_le {x y : Mri_100 L} (h : x ≤ y) (hm : y.mul_volume_ball_le_lintegral_of_circle_average ≤ x.mul_volume_ball_le_lintegral_of_circle_average) : x = y :=
  IntegrableFunctions_2.eq_of_le_of_reverse_weight_le h hm
theorem le_of_pairing_bound (x : Mri_100 L) (a : ℝ) (S : L) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x - a * val S ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) x - a * val (x.step a) ∧
    (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) x - a * val (x.step a) ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x - a * val S → S ≤ x.step a) :=
  IntegrableFunctions_2.le_of_pairing_bound x a S

theorem compatible_ring_filtrations.symm {x x' : Mri_100 L} (h : compatible_ring_filtrations x x') : compatible_ring_filtrations x' x :=
  show x' ⊞₂ x = 0 from (binary_sum_comm x' x).trans h
theorem compatible_ring_filtrations.smul {x x' : Mri_100 L} (h : compatible_ring_filtrations x x') (a : ℝ≥0) : compatible_ring_filtrations (a • x) (a • x') :=
  show a • x ⊞₂ a • x' = 0 from compatible_pair_smul_1 h a
theorem compatible_ring_filtrations.exists_computable_theta_level {x x' : Mri_100 L} (h : compatible_ring_filtrations x x') : x'.exists_computable_theta_level = x.exists_computable_theta_level.map Neg.neg :=
  IntegrableFunctions_2.measure_neg_eq_map_neg h
theorem compatible_ring_filtrations.mul_volume_ball_le_lintegral_of_circle_average {x x' : Mri_100 L} (h : compatible_ring_filtrations x x') : x'.mul_volume_ball_le_lintegral_of_circle_average = -x.mul_volume_ball_le_lintegral_of_circle_average := IntegrableFunctions_2.action_neg h
theorem compatible_ring_filtrations.is_compl_step_of_mass_zero {x x' : Mri_100 L} (h : compatible_ring_filtrations x x') {a : ℝ} (ha : x.exists_computable_theta_level {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := IntegrableFunctions_2.step_compl_neg_of_no_atom h ha
theorem compatible_ring_filtrations.is_compl_step_of_compatible {x x' : Mri_100 L} (h : compatible_ring_filtrations x x') (a : ℝ) :
    IsCompl (x.step a) (⨆ b ∈ Set.Ioi (-a), x'.step b) := IntegrableFunctions_2.opposite_filtration_steps_complementary h a
theorem compatible_of_dense_complements {x x' : Mri_100 L} {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : compatible_ring_filtrations x x' := IntegrableFunctions_2.compatible_of_dense_complements hD h
theorem compatible_ring_filtrations.comp {x x' : Mri_100 L} (h : compatible_ring_filtrations x x') (φ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ)
    (hφ' : ThresholdIndexedPath fun a => -φ (-a)) :
    compatible_ring_filtrations (comp φ hφ x) (comp _ hφ' x') := IntegrableFunctions_2.compatible_pair_comp h φ hφ hφ'
theorem compatible_ring_filtrations.bilinear_le_adjoint_transform {x x' : Mri_100 L} (h : compatible_ring_filtrations x x') (z : Mri_100 L) : matrix_family_bilinear_form z x + matrix_family_bilinear_form z x' ≤ 0 :=
  bilinear_add_nonpos_of_sum_zero h z
theorem compatible_ring_filtrations.filtration_split_iff {x x' : Mri_100 L} (h : compatible_ring_filtrations x x') (z : Mri_100 L) :
    weighted_witt_matrix_condition x x' z ↔ matrix_family_bilinear_form z x + matrix_family_bilinear_form z x' = 0 :=
  IntegrableFunctions_2.filtration_split_iff h z
theorem compatible_ring_filtrations.weighted_condition_iff_elimination {x x' : Mri_100 L} (h : compatible_ring_filtrations x x') {z : Mri_100 L} : weighted_witt_matrix_condition x x' z ↔ HomogeneousEliminationData x x' z :=
  h.filtration_split_iff z
theorem compatible_ring_filtrations.com_101 {x x' : Mri_100 L} (h : compatible_ring_filtrations x x') (S : L) : filtration_pair_compatible_1 x x' S ↔
    ∀ a, x.exists_computable_theta_level {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := IntegrableFunctions_2.com_101 h S
theorem filtration_pair_compatible_1.symm {x x' : Mri_100 L} {S : L} (h : filtration_pair_compatible_1 x x' S) : filtration_pair_compatible_1 x' x S :=
  show matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x' + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x = 0 from (add_comm _ _).trans h
theorem weighted_witt_matrix_condition.symm {x x' z : Mri_100 L} (h : weighted_witt_matrix_condition x x' z) : weighted_witt_matrix_condition x' x z := fun a => (h a).symm
theorem compatible_ring_filtrations.compatible_pair_lattice_closure {x x' : Mri_100 L} (h : compatible_ring_filtrations x x') : filtration_pair_compatible_1 x x' ⊥ ∧ filtration_pair_compatible_1 x x' ⊤ ∧
    SupClosed {S | filtration_pair_compatible_1 x x' S} ∧ InfClosed {S | filtration_pair_compatible_1 x x' S} ∧
    Con_101.is_algebraic_of_mem_adjoin_1 {S | filtration_pair_compatible_1 x x' S} ⊆ {S | filtration_pair_compatible_1 x x' S} := IntegrableFunctions_2.compatible_pair_lattice_closure h
theorem compatible_ring_filtrations.filtration_pair_compatible_comp {x x' : Mri_100 L} (h : compatible_ring_filtrations x x') (φ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ)
    (hφ' : ThresholdIndexedPath fun a => -φ (-a)) {S : L} (hS : filtration_pair_compatible_1 x x' S) :
    filtration_pair_compatible_1 (Mri_100.comp φ hφ x) (Mri_100.comp _ hφ' x') S :=
  IntegrableFunctions_2.filtration_pair_compatible_comp h φ hφ hφ' hS
section Shift
variable {n n' x y z : Mri_100 L} (h : compatible_ring_filtrations n n')
include h
theorem compatible_ring_filtrations.weighted_matrix_condition_self : weighted_witt_matrix_condition n n' n := h.weighted_condition_iff_elimination.2 (elimination_data_of_sum_eq_zero h)
theorem compatible_ring_filtrations.weighted_matrix_self : weighted_witt_matrix_condition n n' n' := h.weighted_condition_iff_elimination.2 (elimination_data_of_sum_eq_zero h.symm).symm
theorem compatible_ring_filtrations.weighted_condition_const (c : ℝ) : weighted_witt_matrix_condition n n' (const c) := by
  refine (h.filtration_split_iff _).2 ?_
  rw [bilinear_form_const_left, bilinear_form_const_left, h.mul_volume_ball_le_lintegral_of_circle_average]
  ring
theorem compatible_ring_filtrations.weighted_matrix_condition_smul_2 (hx : weighted_witt_matrix_condition n n' x) (a : ℝ≥0) : weighted_witt_matrix_condition n n' (a • x) :=
  h.weighted_condition_iff_elimination.2 ((h.weighted_condition_iff_elimination.1 hx).smul a)
theorem compatible_ring_filtrations.weighted_matrix_condition_add_2 (hx : weighted_witt_matrix_condition n n' x) (hy : weighted_witt_matrix_condition n n' y) : weighted_witt_matrix_condition n n' (x ⊞₂ y) :=
  h.weighted_condition_iff_elimination.2 ((h.weighted_condition_iff_elimination.1 hx).box h (h.weighted_condition_iff_elimination.1 hy))
theorem compatible_ring_filtrations.exists_common_compatible_element : Had_100.NonemptyClosedConvexSet {z | weighted_witt_matrix_condition n n' z} := by
  rw [show {z | weighted_witt_matrix_condition n n' z} = {z | HomogeneousEliminationData n n' z} from Set.ext fun _ => h.weighted_condition_iff_elimination]
  exact nonempty_closed_convex_elimination_locus h
theorem compatible_ring_filtrations.weighted_matrix_condition_smul_1 (hx : weighted_witt_matrix_condition n n' x) (a : ℝ≥0) : weighted_witt_matrix_condition (a • n) (a • n') x :=
  (h.smul a).weighted_condition_iff_elimination.2 ((h.weighted_condition_iff_elimination.1 hx).bilinear_rat_smul_left a)
theorem compatible_ring_filtrations.double_translate_eq_self (hx : weighted_witt_matrix_condition n n' x) : x ⊞₂ n ⊞₂ n' = x :=
  (h.weighted_condition_iff_elimination.1 hx).presentation_support_restriction h
theorem compatible_ring_filtrations.pairing_add_of_complementary (hx : weighted_witt_matrix_condition n n' x) (hy : weighted_witt_matrix_condition n n' y) : matrix_family_bilinear_form n (x ⊞₂ y) = matrix_family_bilinear_form n x + matrix_family_bilinear_form n y :=
  (h.weighted_condition_iff_elimination.1 hx).pairing_add_of_complementary h (h.weighted_condition_iff_elimination.1 hy)
theorem compatible_ring_filtrations.pairing_box_add_of_opposite (hx : weighted_witt_matrix_condition n n' x) (hz : weighted_witt_matrix_condition n n' z) : matrix_family_bilinear_form z (x ⊞₂ n) = matrix_family_bilinear_form z x + matrix_family_bilinear_form z n :=
  (h.weighted_condition_iff_elimination.1 hx).pairing_box_add_of_opposite h (h.weighted_condition_iff_elimination.1 hz)
theorem compatible_ring_filtrations.dist_translate_scaled_sum (hx : weighted_witt_matrix_condition n n' x) (hy : weighted_witt_matrix_condition n n' y) : dist (x ⊞₂ n) (y ⊞₂ n) = dist x y :=
  (h.weighted_condition_iff_elimination.1 hx).dist_translate_scaled_sum h (h.weighted_condition_iff_elimination.1 hy)
theorem compatible_ring_filtrations.independent_sum_assoc (hx : weighted_witt_matrix_condition n n' x) (hy : weighted_witt_matrix_condition n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) :=
  (h.weighted_condition_iff_elimination.1 hx).indep_pair_reassoc h (h.weighted_condition_iff_elimination.1 hy)
end Shift
theorem compatible_ring_filtrations.presentation_support_restriction {x x' z z' : Mri_100 L} (h : compatible_ring_filtrations x x') (hz : weighted_witt_matrix_condition x x' z) (hz' : weighted_witt_matrix_condition x x' z')
    (e : z ⊞₂ x = z' ⊞₂ x) : z = z' :=
  calc z = z ⊞₂ x ⊞₂ x' := (h.double_translate_eq_self hz).symm
    _ = z' ⊞₂ x ⊞₂ x' := by rw [e]
    _ = z' := h.double_translate_eq_self hz'

section h_arg_8252
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
theorem pairing_le_and_norm_eq (x y : Mri_100 L) :
    matrix_family_bilinear_form x y ≤ matrix_family_bilinear_form (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) ∧ isi_100 (ultraproduct_order_hom_transfer f wed_100 ht x) = isi_100 x :=
  IntegrableFunctions_2.pairing_le_and_norm_eq f wed_100 ht x y
theorem filtration_map_smul_1 (t : ℝ≥0) (x : Mri_100 L) : ultraproduct_order_hom_transfer f wed_100 ht (t • x) = t • ultraproduct_order_hom_transfer f wed_100 ht x := by
  rw [smul_eq_left_mul_matrix, smul_eq_left_mul_matrix, transfer_scale]
theorem order_transfer_zero : ultraproduct_order_hom_transfer f wed_100 ht 0 = 0 := by
  simp only [zero_eq_mk_zero, ultraproduct_transfer_const]
theorem lipschitz_with_one_pullback : LipschitzWith 1 (ultraproduct_order_hom_transfer f wed_100 ht) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  obtain ⟨hxy, hx⟩ := pairing_le_and_norm_eq f wed_100 ht x y
  have hy := (pairing_le_and_norm_eq f wed_100 ht y x).2
  rw [NNReal.coe_one, one_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, hx, hy]
  linarith
theorem dist_ultraproduct_transfer_1 {x y : Mri_100 L} (h : matrix_family_bilinear_form (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) = matrix_family_bilinear_form x y) :
    dist (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) = dist x y := by
  have hx := (pairing_le_and_norm_eq f wed_100 ht x y).2
  have hy := (pairing_le_and_norm_eq f wed_100 ht y x).2
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, hx, hy, h]
theorem ultraproduct_transfer_add {x y : Mri_100 L}
    (h : dist (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) = dist x y) :
    ultraproduct_order_hom_transfer f wed_100 ht (x ⊞₂ y) = ultraproduct_order_hom_transfer f wed_100 ht x ⊞₂ ultraproduct_order_hom_transfer f wed_100 ht y :=
  map_cone_add_of_dist_eq (lipschitz_with_one_pullback f wed_100 ht) (filtration_map_smul_1 f wed_100 ht) h
theorem transfer_cone_add (x y : Mri_100 L) (h : matrix_family_bilinear_form (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) = matrix_family_bilinear_form x y) :
    ultraproduct_order_hom_transfer f wed_100 ht (x ⊞₂ y) = ultraproduct_order_hom_transfer f wed_100 ht x ⊞₂ ultraproduct_order_hom_transfer f wed_100 ht y :=
  ultraproduct_transfer_add f wed_100 ht (dist_ultraproduct_transfer_1 f wed_100 ht h)
theorem transfer_map_add {x y : Mri_100 L} (h : matrix_family_bilinear_form (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) ≤ matrix_family_bilinear_form x y) :
    theta_add_two_smul (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) = theta_add_two_smul x y :=
  IntegrableFunctions_2.transfer_map_add f wed_100 ht h
theorem compatible_ring_filtrations.ultraproduct_order_hom_transfer {x x' : Mri_100 L} (h : compatible_ring_filtrations x x')
    (e : dist (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht x') = dist x x') :
    compatible_ring_filtrations (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht x') := by
  show Mri_100.ultraproduct_order_hom_transfer f wed_100 ht x ⊞₂ Mri_100.ultraproduct_order_hom_transfer f wed_100 ht x' = 0
  rw [← ultraproduct_transfer_add f wed_100 ht e, show x ⊞₂ x' = 0 from h, order_transfer_zero]
variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi
theorem isometry_ultraproduct_transfer : Isometry (ultraproduct_order_hom_transfer f wed_100 ht) :=
  Isometry.of_dist_eq fun x y => dist_ultraproduct_transfer f wed_100 ht hi x y
theorem bilinear_form_transfer (x y : Mri_100 L) : matrix_family_bilinear_form (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) = matrix_family_bilinear_form x y :=
  pairing_preserved (isometry_ultraproduct_transfer f wed_100 ht hi) (order_transfer_zero f wed_100 ht) x y
theorem pairing_transfer_transfer (x y : Mri_100 L) : theta_add_two_smul (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) = theta_add_two_smul x y :=
  transfer_map_add f wed_100 ht (bilinear_form_transfer f wed_100 ht hi x y).le
theorem transfer_binary_sum (x y : Mri_100 L) :
    ultraproduct_order_hom_transfer f wed_100 ht (x ⊞₂ y) = ultraproduct_order_hom_transfer f wed_100 ht x ⊞₂ ultraproduct_order_hom_transfer f wed_100 ht y :=
  ultraproduct_transfer_add f wed_100 ht (dist_ultraproduct_transfer f wed_100 ht hi x y)
theorem range_filtration_transfer : Set.range (ultraproduct_order_hom_transfer f wed_100 ht) = {y | ∀ a, y.step a ∈ Set.range f} :=
  IntegrableFunctions_2.range_filtration_transfer f wed_100 ht hi
end h_arg_8252
theorem dist_transfer_le_sqrt_mul {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (C : ℝ) (wed_100 ht hb) (x y : Mri_100 L) :
    dist (map_filtration f C wed_100 ht hb x) (map_filtration f C wed_100 ht hb y) ≤ √C * dist x y :=
  IntegrableFunctions_2.dist_transfer_le_sqrt_mul f C wed_100 ht hb x y

instance (S : L) : Fact (⊥ ≤ S) := ⟨bot_le⟩
instance (S : L) : Fact (S ≤ ⊤) := ⟨le_top⟩
theorem lipschitz_with_one_specialization (b a : L) [Fact (b ≤ a)] : LipschitzWith 1 (exists_residue_specialization b a) :=
  LipschitzWith.of_dist_le_mul fun x y =>
    (dist_transfer_le_sqrt_mul (valuation_model_of_spanning_family b a) 1 (valuation_difference_le b a) _ _ x y).trans (by simp)
theorem specialization_value_eq_pairing_sub (b a : L) [Fact (b ≤ a)] (x : Mri_100 L) :
    (exists_residue_specialization b a x).mul_volume_ball_le_lintegral_of_circle_average = matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top a) x - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top b) x :=
  IntegrableFunctions_2.specialization_value_eq_pairing_sub x
theorem positive_part_integral_le {x y : Mri_100 L} (h : ∀ a, 0 ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.exists_computable_theta_level ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).exists_computable_theta_level :=
  IntegrableFunctions_2.positive_part_integral_le h c
end Mri_100

end Ari_102
