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

theorem filtration_cardinality_identity (x y : M.F) : Mri_100.theta_add_two_smul (submodule_filtration ι x) (submodule_filtration ι y) = (Fintype.card ι : ℝ≥0) • Mri_100.theta_add_two_smul x y :=
  Mri_100.joint_measure_eq_of_upper_rectangles _ _ fun a b => by
    rw [measureReal_nnreal_smul_apply, Mri_100.measure_upper_rectangle_eq_inf, pow_step, pow_step, ← inf_pow, val_eq_ratio_multiplier, val_eq_ratio_multiplier, matrix_bounds_of_pow,
      NNReal.coe_natCast]

theorem filtration_level_eq_card_smul (x : M.F) : (submodule_filtration ι x).exists_computable_theta_level = (Fintype.card ι : ℝ≥0) • x.exists_computable_theta_level := by
  rw [Mri_100.exists_computable_theta_level, filtration_cardinality_identity, Measure.map_smul _ (by fun_prop), Mri_100.exists_computable_theta_level]

theorem submodule_filtration_add (x y : M.F) : submodule_filtration ι (x ⊞₂ y) = submodule_filtration ι x ⊞₂ submodule_filtration ι y := by
  have law : (submodule_filtration ι (x ⊞₂ y)).exists_computable_theta_level = (submodule_filtration ι x ⊞₂ submodule_filtration ι y).exists_computable_theta_level := by
    rw [filtration_level_eq_card_smul, Mri_100.theta_level_add_eq_map, Mri_100.theta_level_add_eq_map, filtration_cardinality_identity, Measure.map_smul _ (by fun_prop)]
  ext1
  funext c
  refine (Con_101.eq_of_le_of_val_ge ?_ (by rw [← Mri_100.measure_ici_eq_step, ← Mri_100.measure_ici_eq_step, law])).symm
  refine Mri_100.convolution_step_le (fun a b => ?_) c
  rw [pow_step, pow_step, pow_step, ← inf_pow]
  exact span_insert_one_pow_mono (Mri_100.inf_step_le_sum_step_1 x y a b)

theorem submodule_filtration_zero : submodule_filtration ι (0 : M.F) = 0 := by
  ext1
  funext a
  rw [pow_step, Mri_100.zero_step, Mri_100.zero_step]
  split_ifs
  exacts [mul_pow_factorization, bot_pow_1]

theorem submodule_filtrations_compatible {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') : Mri_100.compatible_ring_filtrations (submodule_filtration ι x) (submodule_filtration ι x') := by
  rw [Mri_100.compatible_ring_filtrations, ← submodule_filtration_add, h, submodule_filtration_zero]

theorem submodule_filtration_unit (x : M.F) : submodule_filtration Unit x = x := Mri_100.ext (funext fun a => pow_unit_1 (x.step a))

theorem filtration_compatible_iff_transform_le {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') : ∃ E : Set M.toint_102.admissible_endomorphisms,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), Mri_100.filtration_pair_compatible_1 (submodule_filtration ι x) (submodule_filtration ι x') S ↔ ∀ e ∈ E, S.transform_submodule e ≤ S := by
  choose e he h₁ h₂ using fun a (ha : x.exists_computable_theta_level {a} = 0) => exists_complementary_projection (h.is_compl_step_of_mass_zero ha)
  have cut : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι) a ha,
      S.transform_submodule (e a ha) ≤ S ↔ S = S ⊓ (submodule_filtration ι x).step a ⊔ S ⊓ (submodule_filtration ι x').step (-a) := fun ι _ S a ha => by
    rw [invariant_iff_inf_sup_complement (he a ha), transform_top_eq_power, transform_top_eq_power (1 - e a ha), h₁, h₂, pow_step, pow_step]
  refine ⟨{f | ∃ a ha, e a ha = f}, fun ι _ S => ((submodule_filtrations_compatible h).com_101 S).trans ⟨?_, fun hS a ha => ?_⟩⟩
  · rintro hS _ ⟨a, ha, rfl⟩
    exact (cut ι S a ha).2 (hS a (by rw [filtration_level_eq_card_smul, Measure.smul_apply, ha, _root_.smul_zero]))
  · obtain _ | _ := isEmpty_or_nonempty ι
    · exact Subtype.ext (Subsingleton.elim _ _)
    · rw [filtration_level_eq_card_smul, Measure.smul_apply, smul_eq_zero] at ha
      have atom := ha.resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      exact (cut ι S a atom).1 (hS _ ⟨a, atom, rfl⟩)

theorem filtration_pair_map {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') (t : Matrix κ ι R) {S : M.Sub ι}
    (hS : Mri_100.filtration_pair_compatible_1 (submodule_filtration ι x) (submodule_filtration ι x') S) : Mri_100.filtration_pair_compatible_1 (submodule_filtration κ x) (submodule_filtration κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := filtration_compatible_iff_transform_le h
  refine (hE κ _).2 fun e he => ?_
  rw [transform_submodule_map]
  exact Sub.map_monomial_1 t ((hE ι S).1 hS e he)

theorem filtration_pair_matrix_bound {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') (t : Matrix κ ι R) {S : M.Sub κ}
    (hS : Mri_100.filtration_pair_compatible_1 (submodule_filtration κ x) (submodule_filtration κ x') S) : Mri_100.filtration_pair_compatible_1 (submodule_filtration ι x) (submodule_filtration ι x') (S.exi_108 t) := by
  obtain ⟨E, hE⟩ := filtration_compatible_iff_transform_le h
  refine (hE ι _).2 fun e he => ?_
  rw [← map_le_iff_le_comap_2, ← transform_submodule_map]
  exact (transform_submodule_mono e (map_comap_le_1 t S)).trans ((hE κ S).1 hS e he)

theorem compatible_of_generated_sublattice {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Mri_100.filtration_pair_compatible_1 x x' U)
    {S : M.Sub ι} (hS : GeneratedSublattice 𝒰 ι S) : Mri_100.filtration_pair_compatible_1 (submodule_filtration ι x) (submodule_filtration ι x') S := by
  induction hS with
  | gen hU => rw [submodule_filtration_unit, submodule_filtration_unit]; exact h𝒰 _ hU
  | bot => exact (submodule_filtrations_compatible h).compatible_pair_lattice_closure.1
  | inf _ _ a b => exact (submodule_filtrations_compatible h).compatible_pair_lattice_closure.2.2.2.1 a b
  | sup _ _ a b => exact (submodule_filtrations_compatible h).compatible_pair_lattice_closure.2.2.1 a b
  | map t _ a => exact filtration_pair_map h t a
  | comap t _ a => exact filtration_pair_matrix_bound h t a

end Ari_102.MatrixMeasure_10
