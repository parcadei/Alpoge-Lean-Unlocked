module

public import P.TransformSubmoduleMono_M07586
public import P.ExistsBoundAfterMatrixMap_M75375
import P.InfStepLeSumStep_M77897

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace Ari_102.MatrixMeasure_10
universe u
open int_102 int_102.Sub Fin_101 MetricCone

variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem filtration_cardinality_identity (x y : M.F) :
    Mri_100.theta_add_two_smul (submodule_filtration ι x) (submodule_filtration ι y) = (Fintype.card ι : ℝ≥0) • Mri_100.theta_add_two_smul x y := by
  refine Mri_100.joint_measure_eq_of_upper_rectangles _ _ fun a b => ?_
  rw [pow_step, pow_step, ← inf_pow, val_eq_ratio_multiplier, matrix_bounds_of_pow, ← val_eq_ratio_multiplier, ← Mri_100.measure_upper_rectangle_eq_inf]
  simp

theorem filtration_level_eq_card_smul (x : M.F) : (submodule_filtration ι x).exists_computable_theta_level = (Fintype.card ι : ℝ≥0) • x.exists_computable_theta_level := by
  simp only [Mri_100.exists_computable_theta_level, filtration_cardinality_identity]
  exact Measure.map_smul _ measurable_fst.aemeasurable

private theorem product_action_card (x : M.F) : (submodule_filtration ι x).mul_volume_ball_le_lintegral_of_circle_average = Fintype.card ι * x.mul_volume_ball_le_lintegral_of_circle_average := by
  simp only [Mri_100.mul_volume_ball_le_lintegral_of_circle_average, filtration_level_eq_card_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_natCast]

theorem submodule_filtration_add (x y : M.F) : submodule_filtration ι (x ⊞₂ y) = submodule_filtration ι x ⊞₂ submodule_filtration ι y := by
  refine (Mri_100.sum_eq_of_projection_add (fun a b => ?_) ?_).symm
  · rw [pow_step, pow_step, pow_step, ← inf_pow]
    exact span_insert_one_pow_mono (Mri_100.inf_step_le_sum_step_1 x y a b)
  · rw [product_action_card, product_action_card, product_action_card, Mri_100.filtration_sum_projection, mul_add]

theorem submodule_filtration_zero : submodule_filtration ι (0 : M.F) = 0 := by
  refine Mri_100.filtration_ext_of_dense dense_univ fun a _ => ?_
  rw [pow_step, Mri_100.zero_step, Mri_100.zero_step]
  split_ifs <;> simp

theorem submodule_filtrations_compatible {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') : Mri_100.compatible_ring_filtrations (submodule_filtration ι x) (submodule_filtration ι x') := by
  unfold Mri_100.compatible_ring_filtrations at *
  rw [← submodule_filtration_add, h, submodule_filtration_zero]

theorem submodule_filtration_unit (x : M.F) : submodule_filtration Unit x = x :=
  Mri_100.filtration_ext_of_dense dense_univ fun a _ => by rw [pow_step, pow_unit_1]

theorem filtration_compatible_iff_transform_le {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') : ∃ E : Set M.toint_102.admissible_endomorphisms,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι),
      Mri_100.filtration_pair_compatible_1 (submodule_filtration ι x) (submodule_filtration ι x') S ↔ ∀ e ∈ E, S.transform_submodule e ≤ S := by
  refine ⟨{e | ∃ a, x.exists_computable_theta_level {a} = 0 ∧ e * e = e ∧ transform_submodule e ⊤ = x.step a ∧
    transform_submodule (1 - e) ⊤ = x'.step (-a)}, fun ι _ S => ?_⟩
  rw [(submodule_filtrations_compatible h).com_101]
  simp only [filtration_level_eq_card_smul, pow_step]
  constructor
  · rintro hS e ⟨a, ha, he, h1, h2⟩
    rw [invariant_iff_inf_sup_complement he, transform_top_eq_power, transform_top_eq_power (1 - e), h1, h2]
    exact hS a (by simp [ha])
  · intro hS a ha
    by_cases h0 : x.exists_computable_theta_level {a} = 0
    · obtain ⟨e, he, h1, h2⟩ := exists_complementary_projection (h.is_compl_step_of_mass_zero h0)
      have := (invariant_iff_inf_sup_complement he S).1 (hS e ⟨a, h0, he, h1, h2⟩)
      rwa [transform_top_eq_power, transform_top_eq_power (1 - e), h1, h2] at this
    · have : IsEmpty ι := by simpa [h0, Fintype.card_eq_zero_iff] using ha
      refine Sub.ext fun y => ?_
      rw [show y = 0 from funext isEmptyElim]
      exact iff_of_true (zero_mem _) (zero_mem _)

theorem filtration_pair_map {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') (t : Matrix κ ι R) {S : M.Sub ι}
    (hS : Mri_100.filtration_pair_compatible_1 (submodule_filtration ι x) (submodule_filtration ι x') S) :
    Mri_100.filtration_pair_compatible_1 (submodule_filtration κ x) (submodule_filtration κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := filtration_compatible_iff_transform_le h
  refine (hE κ _).2 fun e he => ?_
  rw [transform_submodule_map]
  exact map_monomial_1 t ((hE ι S).1 hS e he)

theorem filtration_pair_matrix_bound {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') (t : Matrix κ ι R) {S : M.Sub κ}
    (hS : Mri_100.filtration_pair_compatible_1 (submodule_filtration κ x) (submodule_filtration κ x') S) :
    Mri_100.filtration_pair_compatible_1 (submodule_filtration ι x) (submodule_filtration ι x') (S.exi_108 t) := by
  obtain ⟨E, hE⟩ := filtration_compatible_iff_transform_le h
  refine (hE ι _).2 fun e he => ?_
  have hS' := (hE κ S).1 hS e he
  rw [le_iff_pointwise]
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_transform_submodule_iff.1 hy
  rw [mem_matrix_preimage_iff] at hz ⊢
  have hc : arithmeticAction_1 _ t (fun i => e.1 (z i)) = fun k => e.1 (arithmeticAction_1 _ t z k) := by
    funext k
    simp [binary_map_apply_eq_sum, map_sum, map_smul]
  rw [hc]
  exact le_iff_pointwise.1 hS' (mem_transform_submodule_iff.2 ⟨_, hz, rfl⟩)

theorem compatible_of_generated_sublattice {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') {𝒰 : Set (M.Sub Unit)}
    (h𝒰 : ∀ U ∈ 𝒰, Mri_100.filtration_pair_compatible_1 x x' U)
    {S : M.Sub ι} (hS : GeneratedSublattice 𝒰 ι S) : Mri_100.filtration_pair_compatible_1 (submodule_filtration ι x) (submodule_filtration ι x') S := by
  induction hS with
  | @gen U hU => rw [submodule_filtration_unit, submodule_filtration_unit]; exact h𝒰 U hU
  | bot ι => exact (submodule_filtrations_compatible h).compatible_pair_lattice_closure.1
  | inf _ _ ha hb => exact (submodule_filtrations_compatible h).compatible_pair_lattice_closure.2.2.2.1 ha hb
  | sup _ _ ha hb => exact (submodule_filtrations_compatible h).compatible_pair_lattice_closure.2.2.1 ha hb
  | map t _ ha => exact filtration_pair_map h t ha
  | comap t _ hb => exact filtration_pair_matrix_bound h t hb

end Ari_102.MatrixMeasure_10
