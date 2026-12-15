import P.AdmissiblePairOfWeightNonpos_M74285
import P.LiftedFiltrationMono_M80197

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone ModularMeasure_3

namespace residue_distance_comparison

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {j : ℕ} {l θ R : ℝ≥0} {t π : ℝ}
  {x q y y₄ : ReductionCompatible W (j + 1)} {x' y' : ReductionCompatible W j}

omit [NeZero p] in
theorem reduction_comparison_add (θ : ℝ≥0) (y : ReductionCompatible W (j + 1)) (y' : ReductionCompatible W j) (E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))) :
    reduction_comparison_term θ y y' (homogeneous_gluing_base_change E₁ E₂ 6) E₂ = weighted_triple_value θ fun v => y (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) ⊞₂ y'.up (j + 1) E₂ := by
  unfold reduction_comparison_term
  congr 1
  funext v
  congr 2
  funext ω
  simp only [homogeneous_gluing_base_change]
  push_cast
  ring

theorem equiv_up_1 {z : ReductionCompatible W j} (hz : Eqv z) : Eqv (z.up (j + 1)) :=
  hz.comp (residue_map_of_le (Nat.le_succ j))

theorem base_change_add (hy : Eqv y) (hy' : Eqv y') {E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))}
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : ℤ) :
    bou_100 (exi_114 E₁ E₂) (y (homogeneous_gluing_base_change E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) :=
  exists_uniform_witt_bound_1 ((hy.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 (uniformization_shear_3 hE v)).1).mono
      (observable_relation_glue (observable_relation_prime_power_zero_one _ _) (coordinate_pair_relation _ _) v))
    (((equiv_up_1 hy').exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 hE).2.1).mono (coordinate_pair_relation _ _))

variable [W.IsDense]

theorem independent_sum_reduction_bound (hd : EquivariantReductionBounds l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    {A₁ A₂ E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hA : siegel_uniformization_1 (exi_114 A₁ A₂)) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (hi : Indep (exi_114 A₁ A₂) (exi_114 E₁ E₂)) (v : ℤ) :
    (l • x (homogeneous_gluing_base_change A₁ A₂ v) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (homogeneous_gluing_base_change E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) =
      (l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (homogeneous_gluing_base_change A₁ A₂ v) ⊞₂ y (homogeneous_gluing_base_change E₁ E₂ v)) := by
  obtain ⟨h_loc_24651, h_loc_22076, iL⟩ := uniform_pair_iff.1 (uniformization_shear_3 hA v)
  have hx' := weighted_witt_coordinate_set_inclusion.equivariant_filtration_assignment_up (Nat.le_succ j) hd.equivariant_filtration_assignment_of_approx.2.1
  refine independent_parameter_bound iL (indep_shift_pair hi v) ((hd.equivariant_filtration_assignment_of_approx.1.preserved_under_nonneg_shift _ h_loc_24651).smul _) (bounded_and_zero_smul (hd.equivariant_filtration_assignment_of_approx.1.eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651) _)
    ((hx'.preserved_under_nonneg_shift _ h_loc_22076).smul _) (bounded_and_zero_smul (hx'.eqv.exists_base_coordinates_of_galois_stable_line h_loc_22076) _)
    ((hy.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 (uniformization_shear_3 hE v)).1).mono (observable_relation_glue (observable_relation_prime_power_zero_one _ _) (coordinate_pair_relation _ _) v))
    (((equiv_up_1 hy').exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 hE).2.1).mono (coordinate_pair_relation _ _))

theorem scaled_pair_sum_estimate (hp : 7 ≤ p) (hd : EquivariantReductionBounds l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (ht : 0 ≤ t)
    (hπ : ∀ E E₂, siegel_uniformization_1 (exi_114 E E₂) → isi_100 (exi_148 (reduction_comparison_term θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hA : siegel_uniformization_1 (exi_114 A₁ A₂)) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (hi : Indep (exi_114 A₁ A₂) (exi_114 E₁ E₂)) (σ : residue_coordinate_space) {δ : ℝ}
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
          (l • x (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ y (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ y (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)))) ≤ δ) :
    dist (σ • ((q (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ reduction_comparison_term θ y y' (homogeneous_gluing_base_change E₁ E₂ 6) E₂))
      ((q (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ reduction_comparison_term θ y y' (homogeneous_gluing_base_change E₁ E₂ 6) E₂) ≤
        3 * δ + 2 * √(20 * l * t * π) := by
  have hx' := weighted_witt_coordinate_set_inclusion.equivariant_filtration_assignment_up (Nat.le_succ j) hd.equivariant_filtration_assignment_of_approx.2.1
  have split := hd.split A₁ A₂ (exi_114 E₁ E₂) (fun v => y (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) ⊞₂ y'.up (j + 1) E₂) hA hi
    fun v => base_change_add hy hy' hE _
  have hπ' := hπ _ _ (uniformization_shear_3 hE 6)
  rw [reduction_comparison_add] at hπ' ⊢
  set u := (q (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂
    weighted_triple_value θ fun v => y (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) ⊞₂ y'.up (j + 1) E₂
  set w := weighted_triple_value θ fun v => (l • x (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂
      (y (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) ⊞₂ y'.up (j + 1) E₂)
  have mab_100 : dist w u ≤ √(20 * l * t * π) := by
    refine Real.le_sqrt_of_sq_le (split.trans ?_)
    have : (0 : ℝ) ≤ 20 * l * t := by positivity
    exact mul_le_mul_of_nonneg_left hπ' this
  have int_109 : Loc (exi_114 (exi_114 A₁ A₂) (exi_114 E₁ E₂)) := hA.1.exi_114 hE.1
  have fl : ∀ v : Fin 3, bou_100 (exi_114 (exi_114 A₁ A₂) (exi_114 E₁ E₂))
      ((l • x (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂
          (y (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) ⊞₂ y'.up (j + 1) E₂)) := fun v => by
    obtain ⟨h_loc_24651, h_loc_22076, -⟩ := uniform_pair_iff.1 (uniformization_shear_3 hA (polynomial_bound_by_sixth_power v))
    refine exists_uniform_witt_bound_1 (exists_uniform_witt_bound_1 ?_ ?_) ((base_change_add hy hy' hE _).mono (coordinate_pair_relation _ _))
    · exact ((bounded_and_zero_smul (hd.equivariant_filtration_assignment_of_approx.1.eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651) _).mono
          (observable_relation_glue (observable_relation_prime_power_zero_one _ _) (coordinate_pair_relation _ _) _)).mono
        (observable_relation_prime_power_zero_one _ _)
    · exact ((bounded_and_zero_smul (hx'.eqv.exists_base_coordinates_of_galois_stable_line h_loc_22076) _).mono (coordinate_pair_relation _ _)).mono (observable_relation_prime_power_zero_one _ _)
  have move : dist (σ • w) w ≤ 3 * δ := by
    refine (dist_smul_weighted_triple_le hp int_109 fl θ σ).trans
        ((Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp))
    rw [independent_sum_reduction_bound hd hy hy' hA hE hi]
    exact hσ v
  have exi_200 := dist_triangle4 (σ • u) (σ • w) w u
  rw [_root_.dist_smul, dist_comm u w] at exi_200
  linarith

theorem equivariant_reduction_independence (hp : 7 ≤ p) (hd : EquivariantReductionBounds l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (hr : reduction_step_compatible θ y y' y₄)
    {A₁ A₂ E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hA : siegel_uniformization_1 (exi_114 A₁ A₂)) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (hi : Indep (exi_114 A₁ A₂) (exi_114 E₁ E₂)) :
    filtration_level_condition_bounded_filtration_map (exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (homogeneous_gluing_base_change E₁ E₂ 6))
            ((q (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ reduction_comparison_term θ y y' (homogeneous_gluing_base_change E₁ E₂ 6) E₂) =
      q (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ y₄ (homogeneous_gluing_base_change E₁ E₂ 6) := by
  obtain ⟨h_loc_24651, h_loc_22076, iL⟩ := uniform_pair_iff.1 (uniformization_shear_3 hA 6)
  have hx' := weighted_witt_coordinate_set_inclusion.equivariant_filtration_assignment_up (Nat.le_succ j) hd.equivariant_filtration_assignment_of_approx.2.1
  rw [hr.2 _ _ (uniformization_shear_3 hE 6)]
  refine bounded_polar_pair_condition iL (indep_shift_pair hi 6) (observable_relation_glue (observable_relation_prime_power_zero_one _ _) (coordinate_pair_relation _ _) 6)
      (hd.equivariant_filtration_assignment_of_approx.2.2.preserved_under_nonneg_shift _ h_loc_24651)
    (hd.equivariant_filtration_assignment_of_approx.2.2.eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651) ((hx'.preserved_under_nonneg_shift _ h_loc_22076).smul _) (bounded_and_zero_smul (hx'.eqv.exists_base_coordinates_of_galois_stable_line h_loc_22076) _) ?_
  rw [reduction_comparison_add]
  exact bounded_parameter_combination hp hE.1 (fun v => base_change_add hy hy' hE _) θ

theorem equivariant_reduction_projector_bound (hp : 7 ≤ p) (hd : EquivariantReductionBounds l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (hr : reduction_step_compatible θ y y' y₄) (ht : 0 ≤ t)
    (hπ : ∀ E E₂, siegel_uniformization_1 (exi_114 E E₂) → isi_100 (exi_148 (reduction_comparison_term θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hA : siegel_uniformization_1 (exi_114 A₁ A₂)) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (hi : Indep (exi_114 A₁ A₂) (exi_114 E₁ E₂)) (σ : residue_coordinate_space) {δ : ℝ}
    (keep : observable_relation (prime_power_lift_condition_reindex σ (exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (homogeneous_gluing_base_change E₁ E₂ 6))) (exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (homogeneous_gluing_base_change E₁ E₂ 6)))
    (h_loc_24923 : observable_relation (exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (homogeneous_gluing_base_change E₁ E₂ 6)) (prime_power_lift_condition_reindex σ (exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (homogeneous_gluing_base_change E₁ E₂ 6))))
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
          (l • x (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ y (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ y (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)))) ≤ δ) :
    dist (σ • (q (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ y₄ (homogeneous_gluing_base_change E₁ E₂ 6))) (q (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ y₄ (homogeneous_gluing_base_change E₁ E₂ 6)) ≤
      3 * δ + 2 * √(20 * l * t * π) := by
  rw [← equivariant_reduction_independence hp hd hy hy' hr hA hE hi]
  exact (dist_smul_filtration_le keep h_loc_24923 _).trans (scaled_pair_sum_estimate hp hd hy hy' ht hπ hA hE hi σ hσ)

end residue_distance_comparison

open residue_distance_comparison in
theorem compare_residue_distances : residue_distance_comparison := by
  intro p _ _ W _ j l θ R t d π x y q y₄ x' y' hp hd hy hy' hr ht hπ
  obtain ⟨E, hE, -⟩ := exists_independent_subset_rank_bound (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
      (⟨∅, fun _ _ _ => rfl⟩ : Loc fun _ : characteristic_locus => ())
  set E₁ : characteristic_locus → ZMod (p ^ (j + 1)) := fun ω => (E ω).1
  set E₂ : characteristic_locus → ZMod (p ^ (j + 1)) := fun ω => (E ω).2
  replace hE : siegel_uniformization_1 (exi_114 E₁ E₂) := hE
  obtain ⟨A, hA, hi⟩ := exists_independent_subset_rank_bound (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) hE.1
  set A₁ : characteristic_locus → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : characteristic_locus → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : siegel_uniformization_1 (exi_114 A₁ A₂) := hA
  replace hi : Indep (exi_114 A₁ A₂) (exi_114 E₁ E₂) := hi
  have hx := hd.equivariant_filtration_assignment_of_approx.1
  have hx' := weighted_witt_coordinate_set_inclusion.equivariant_filtration_assignment_up (Nat.le_succ j) hd.equivariant_filtration_assignment_of_approx.2.1
  have hq := hd.equivariant_filtration_assignment_of_approx.2.2
  have h_loc_22076 := (uniform_pair_iff.1 hA).2.1
  have h_loc_20767 := (uniform_pair_iff.1 hE).2.1
  have h_loc_24651 : ∀ s, siegel_uniformization_1 (homogeneous_gluing_base_change A₁ A₂ s) := fun s => (uniform_pair_iff.1 (uniformization_shear_3 hA s)).1
  have h_loc_1673 : ∀ s, siegel_uniformization_1 (homogeneous_gluing_base_change E₁ E₂ s) := fun s => (uniform_pair_iff.1 (uniformization_shear_3 hE s)).1
  have fL : ∀ s, observable_relation (homogeneous_gluing_base_change A₁ A₂ s) (exi_114 A₁ A₂) := observable_relation_glue (observable_relation_prime_power_zero_one _ _) (coordinate_pair_relation _ _)
  have fL' : ∀ s, observable_relation (homogeneous_gluing_base_change E₁ E₂ s) (exi_114 E₁ E₂) := observable_relation_glue (observable_relation_prime_power_zero_one _ _) (coordinate_pair_relation _ _)
  have h_loc_14999 : ∀ s, siegel_uniformization_1 (exi_114 (homogeneous_gluing_base_change A₁ A₂ s) (homogeneous_gluing_base_change E₁ E₂ s)) :=
      fun s => uniformization_of_pair_transform (h_loc_24651 s) (h_loc_1673 s) (hi.mono (fL s) (fL' s))
  have h_loc_18245 : ∀ s, siegel_uniformization_1 (exi_114 (homogeneous_gluing_base_change E₁ E₂ s) (homogeneous_gluing_base_change A₁ A₂ s)) := fun s =>
    uniformization_of_pair_transform (h_loc_1673 s) (h_loc_24651 s) (hi.symm.mono (fL' s) (fL s))
  have finite_index_system_data : siegel_uniformization_1 (exi_114 (dist_le_of_rare_residue_error p j ∘ A₂) (dist_le_of_rare_residue_error p j ∘ E₂)) :=
      weighted_witt_coordinate_set_inclusion.uniformization_truncate_pair (Nat.le_succ j) (Nat.le_succ j)
    (uniformization_of_pair_transform h_loc_22076 h_loc_20767 (hi.mono (coordinate_pair_relation _ _) (coordinate_pair_relation _ _)))
  have u₂' : siegel_uniformization_1 (exi_114 (dist_le_of_rare_residue_error p j ∘ E₂) (dist_le_of_rare_residue_error p j ∘ A₂)) :=
      weighted_witt_coordinate_set_inclusion.uniformization_truncate_pair (Nat.le_succ j) (Nat.le_succ j)
    (uniformization_of_pair_transform h_loc_20767 h_loc_22076 (hi.symm.mono (coordinate_pair_relation _ _) (coordinate_pair_relation _ _)))
  have cast_lift_eq : ∀ z : ReductionCompatible W j, z.up (j + 1) (fun ω => A₂ ω + E₂ ω) = z fun ω =>
      (dist_le_of_rare_residue_error p j ∘ A₂) ω + (dist_le_of_rare_residue_error p j ∘ E₂) ω :=
    fun z => congrArg z (weighted_witt_coordinate_set_inclusion.residue_map_add_comp (Nat.le_succ j) _ _)
  have h_loc_20893 : ∀ z : ReductionCompatible W j, z.up (j + 1) (fun ω => E₂ ω + A₂ ω) = z fun ω =>
      (dist_le_of_rare_residue_error p j ∘ E₂) ω + (dist_le_of_rare_residue_error p j ∘ A₂) ω :=
    fun z => congrArg z (weighted_witt_coordinate_set_inclusion.residue_map_add_comp (Nat.le_succ j) _ _)
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  ·
    obtain ⟨σ, σ₁, σ₂, h_loc_5533⟩ := exists_common_residue_reindex hA hi (observable_relation_prime_power_zero_one E₁ E₂) (coordinate_pair_relation E₁ E₂)
    have h_loc_16526 : ∀ s, prime_power_lift_condition_reindex σ (homogeneous_gluing_base_change A₁ A₂ s) = fun ω => homogeneous_gluing_base_change A₁ A₂ s ω + homogeneous_gluing_base_change E₁ E₂ s ω := fun s => by
      rw [gluing_reindex_base_change, σ₁, σ₂, gluing_base_change_add]
    have h_loc_13007 : ∀ s, prime_power_lift_condition_reindex σ (homogeneous_gluing_base_change E₁ E₂ s) = homogeneous_gluing_base_change E₁ E₂ s := fun s => reindex_eq_of_observable h_loc_5533 (fL' s)
    have h_loc_15723 : prime_power_lift_condition_reindex σ E₂ = E₂ := reindex_eq_of_observable h_loc_5533 (coordinate_pair_relation _ _)
    have part : prime_power_lift_condition_reindex σ (exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (homogeneous_gluing_base_change E₁ E₂ 6)) =
        exi_114 (fun ω => homogeneous_gluing_base_change A₁ A₂ 6 ω + homogeneous_gluing_base_change E₁ E₂ 6 ω) (homogeneous_gluing_base_change E₁ E₂ 6) := by
      funext ω
      exact Prod.ext (congrFun (h_loc_16526 6) ω) (congrFun (h_loc_13007 6) ω)
    have keep : observable_relation (prime_power_lift_condition_reindex σ (exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (homogeneous_gluing_base_change E₁ E₂ 6)))
        (exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (homogeneous_gluing_base_change E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [exi_114, Prod.mk.injEq] at e ⊢
      exact ⟨by rw [e.1, e.2], e.2⟩
    have h_loc_24923 : observable_relation (exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (homogeneous_gluing_base_change E₁ E₂ 6))
        (prime_power_lift_condition_reindex σ (exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (homogeneous_gluing_base_change E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [exi_114, Prod.mk.injEq] at e ⊢
      exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ y (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
              (l • x (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ y (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)))) ≤ 2 * d := by
      intro v
      rw [smul_box_add, smul_box_add, smul_box_add, smul_comm σ l, smul_comm σ l, (equiv_up_1 hd.equivariant_filtration_assignment_of_approx.2.1.eqv) σ _ h_loc_22076,
          hx.eqv σ _ (h_loc_24651 _),
        h_loc_16526, σ₂, (equiv_up_1 hy').exists_base_coordinates_of_galois_stable_line h_loc_20767 σ h_loc_15723, hy.exists_base_coordinates_of_galois_stable_line (h_loc_1673 _) σ (h_loc_13007 _), cast_lift_eq]
      exact (dist_translate_scaled_sum _ _ _ _).trans ((add_le_add (h₂ _ _ finite_index_system_data) (h₁ _ _ (h_loc_14999 _))).trans_eq (by ring))
    have main := equivariant_reduction_projector_bound hp hd hy hy' hr ht hπ hA hE hi σ keep h_loc_24923 hσ
    rw [smul_box_add, hq.eqv σ _ (h_loc_24651 6), h_loc_16526, hr.1.exists_base_coordinates_of_galois_stable_line (h_loc_1673 6) σ (h_loc_13007 6)] at main
    exact equivariant_bound_of_indep hq.eqv hr.1 (h_loc_14999 6) (main.trans_eq (by ring))
  ·
    obtain ⟨σ, σ₁, σ₂, σA⟩ := exists_common_residue_reindex hE hi.symm (observable_relation_prime_power_zero_one A₁ A₂) (coordinate_pair_relation A₁ A₂)
    have h_loc_13007 : ∀ s, prime_power_lift_condition_reindex σ (homogeneous_gluing_base_change E₁ E₂ s) = fun ω => homogeneous_gluing_base_change E₁ E₂ s ω + homogeneous_gluing_base_change A₁ A₂ s ω := fun s => by
      rw [gluing_reindex_base_change, σ₁, σ₂, gluing_base_change_add]
    have h_loc_16526 : ∀ s, prime_power_lift_condition_reindex σ (homogeneous_gluing_base_change A₁ A₂ s) = homogeneous_gluing_base_change A₁ A₂ s := fun s => reindex_eq_of_observable σA (fL s)
    have h_loc_4008 : prime_power_lift_condition_reindex σ A₂ = A₂ := reindex_eq_of_observable σA (coordinate_pair_relation _ _)
    have part : prime_power_lift_condition_reindex σ (exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (homogeneous_gluing_base_change E₁ E₂ 6)) =
        exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (fun ω => homogeneous_gluing_base_change E₁ E₂ 6 ω + homogeneous_gluing_base_change A₁ A₂ 6 ω) := by
      funext ω
      exact Prod.ext (congrFun (h_loc_16526 6) ω) (congrFun (h_loc_13007 6) ω)
    have keep : observable_relation (prime_power_lift_condition_reindex σ (exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (homogeneous_gluing_base_change E₁ E₂ 6)))
        (exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (homogeneous_gluing_base_change E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [exi_114, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by rw [e.1, e.2]⟩
    have h_loc_24923 : observable_relation (exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (homogeneous_gluing_base_change E₁ E₂ 6))
        (prime_power_lift_condition_reindex σ (exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (homogeneous_gluing_base_change E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [exi_114, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (e.2.trans (by rw [e.1]))⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ y (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
              (l • x (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ y (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)))) ≤ 2 * d := by
      intro v
      rw [smul_box_add, smul_box_add, smul_box_add, smul_comm σ l, smul_comm σ l, (equiv_up_1 hd.equivariant_filtration_assignment_of_approx.2.1.eqv).exists_base_coordinates_of_galois_stable_line h_loc_22076 σ h_loc_4008,
        hx.eqv.exists_base_coordinates_of_galois_stable_line (h_loc_24651 _) σ (h_loc_16526 _), (equiv_up_1 hy') σ _ h_loc_20767, hy σ _ (h_loc_1673 _), σ₂, h_loc_13007, h_loc_20893]
      refine (dist_translate_scaled_sum _ _ _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul d).symm)
      · rw [binary_sum_comm (l • _), binary_sum_comm (l • _)]
        exact h₂ _ _ u₂'
      · rw [binary_sum_comm (l • _), binary_sum_comm (l • _)]
        exact h₁ _ _ (h_loc_18245 _)
    have main := equivariant_reduction_projector_bound hp hd hy hy' hr ht hπ hA hE hi σ keep h_loc_24923 hσ
    rw [smul_box_add, hq.eqv.exists_base_coordinates_of_galois_stable_line (h_loc_24651 6) σ (h_loc_16526 6), hr.1 σ _ (h_loc_1673 6), h_loc_13007, binary_sum_comm (q _),
        binary_sum_comm (q _)] at main
    exact equivariant_bound_of_indep hr.1 hq.eqv (h_loc_18245 6) (main.trans_eq (by ring))

end w_arith.E.PrimePowerResidues

end

end

section

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

namespace WeightedLatticeFiltration

theorem constant_radius_family_estimate {K : Type} [Field K] {W : NormalizedMeasureAction K} {u v : W.M.F} {d : ℝ}
    (h : isi_100 v ^ 2 - d * isi_100 v ≤ matrix_family_bilinear_form v u) : dist u v ^ 2 ≤
        isi_100 u ^ 2 - isi_100 v ^ 2 + 2 * d * isi_100 v := by
  rw [matrix_family_bilinear_form, dist_comm] at h
  linarith

end WeightedLatticeFiltration

open WeightedLatticeFiltration in
theorem lifting_weight_le_relative_weight : WeightedLatticeFiltration := by
  intro p _ _ W _ j l d η η' ν D L L' y h h' hw hw' hy hlo height_linear_forms_le hν E hE
  set a := isi_100 (L.G j E)
  set b := isi_100 (L'.G j E)
  have ha : a ^ 2 = j * det_scaled_evaluations_eq_smul η := (L.good j).norm_sq_eq_step_sum h hE
  have hb : b ^ 2 = j * det_scaled_evaluations_eq_smul η' := (L'.good j).norm_sq_eq_step_sum h' hE
  have ha0 : 0 ≤ a := dist_nonneg
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := dist_nonneg
  have harnack_imaginary_part : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hl : (0 : ℝ) ≤ l := l.2
  have hn := equivariant_filtration_integral_bound hy (PrimeIndexedMeasures.equivariant_filtration_smul_1 (L.good j).equivariant_filtration_assignment_of_approx l) height_linear_forms_le hE
  rw [gauss_valuation_smul] at hn
  have hp0 : isi_100 (exi_148 (y E)) ≤ ν := hν E hE
  have form_nonneg_of_mem : 0 ≤ isi_100 (y E) := dist_nonneg
  have hp1 : 0 ≤ isi_100 (exi_148 (y E)) := dist_nonneg
  have hip := equivariant_filtration_local_estimate (PrimeIndexedMeasures.equivariant_filtration_smul_1 (L'.good j).equivariant_filtration_assignment_of_approx l)
      (((L'.good j).indicator_transform_le_smul h').smul l) hE.1
    (f := id) hE (hy.exists_base_coordinates_of_galois_stable_line hE) (comparison_iff_forall_uniformizations.1 hlo E hE)
  have hd : dist (y E) (l • L'.G j E) ^ 2 ≤ isi_100 (y E) ^ 2 - (l * b) ^ 2 + 2 * d * (l * b) := by
    simpa only [Function.id_comp, gauss_valuation_smul] using constant_radius_family_estimate hip
  obtain ⟨E', hle_121, ind⟩ := exists_independent_subset_rank_bound (ZMod (p ^ j)) hE.1
  have has_matrix_derivative_at_ratio : 0 ≤ d := dist_nonneg.trans (hlo E' E (uniform_pair_iff.2 ⟨hle_121, hE, ind⟩))
  have hsq : isi_100 (y E) ^ 2 ≤ (l * a + ν + d) ^ 2 := pow_le_pow_left₀ form_nonneg_of_mem (by linarith) 2
  have shifted_commutator_sandwich_eq_zero : 0 ≤ l * (d + ν) * (1 - a) := mul_nonneg (mul_nonneg hl (by linarith)) (by linarith)
  have mul_106 : 0 ≤ l * d * (1 - b) := mul_nonneg (mul_nonneg hl has_matrix_derivative_at_ratio) (by linarith)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 0 ≤ l * ν := mul_nonneg hl (by linarith)
  rw [mul_sub, ← ha, ← hb]
  nlinarith

end w_arith.E.PrimePowerResidues

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures Ari_102.PrimeLocalAnalysis.PrimeAverages MetricCone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

private theorem uniformization_of_trace_reduction {L L' : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 (exi_114 L L')) :
    siegel_uniformization_1 (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) ∧ siegel_uniformization_1 (exi_114 (reduce_prime_power p j ∘ L) (reduce_prime_power p j ∘ L')) ∧
      Indep (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) (exi_114 (reduce_prime_power p j ∘ L) (reduce_prime_power p j ∘ L')) :=
  uniform_pair_iff.1 ((uniform_comp_bijective hL ((bijective_residue_digit_split j).prodMap (bijective_residue_digit_split j))).comp
    (uniform_fibers_of_equiv (Equiv.prodProdProdComm _ _ _ _)))

private theorem scaled_matrix_sum_identity [W.IsDense] (c : ℝ≥0) {L L' : characteristic_locus → ZMod (p ^ (j + 1))}
    (hL : siegel_uniformization_1 (exi_114 L L'))
    {x y : W.M.F} (hx : bou_100 (reduce_prime_power p j ∘ L) x) (hy : bou_100 (reduce_prime_power p j ∘ L') y) :
    (c • witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ x) ⊞₂ (c • witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L') ⊞₂ y) =
      c • witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    c • witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) ⊞₂ (x ⊞₂ y) =
      (c • witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) ⊞₂ x) ⊞₂ y := by
  obtain ⟨low, -, ind⟩ := uniformization_of_trace_reduction hL
  obtain ⟨e, e', bounded_decomposition_of_component_bounds⟩ := uniform_pair_iff.1 low
  have hx := hx.mono (observable_relation_prime_power_zero_one _ (reduce_prime_power p j ∘ L'))
  have hy := hy.mono (coordinate_pair_relation (reduce_prime_power p j ∘ L) _)
  have cont_diff_at_smul_fderiv_apply : c • witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) =
      c • witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ c • witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L') := by
    rw [(independent_sum_and_orthogonality bounded_decomposition_of_component_bounds).1, smul_metric_cone_box]
  refine ⟨?_, (indep_dist_and_assoc ind ((mem_polar_cone_of_local low.1).smul c) (bounded_and_zero_smul (bounded_parameter_set_of_loc low.1) c) hx hy).2⟩
  rw [cont_diff_at_smul_fderiv_apply]
  exact (polar_cone_of_indep ind ((mem_polar_cone_of_local e.1).smul c) ((mem_polar_cone_of_local e'.1).smul c) (cont_diff_at_smul_fderiv_apply ▸ (mem_polar_cone_of_local low.1).smul c)
    (bounded_and_zero_smul ((bounded_parameter_set_of_loc e.1).mono (observable_relation_prime_power_zero_one _ _)) c)
        (bounded_and_zero_smul ((bounded_parameter_set_of_loc e'.1).mono (coordinate_pair_relation _ _)) c) hx hy).2.2

private theorem prime_power_reduction_correction (s : ℤ) : ∃ κ : ZMod p × ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    reduce_prime_power p j (x + (s : ZMod (p ^ (j + 1))) * y) =
            reduce_prime_power p j x + (s : ZMod (p ^ j)) * reduce_prime_power p j y + κ (admissible_ray_of_local_bounds p 0 x, admissible_ray_of_local_bounds p 0 y) := by
  obtain ⟨κ₁, h₁⟩ := residue_add_carry (p := p) j
  obtain ⟨κ₂, h₂⟩ := reduce_prime_power_mul (p := p) j (s : ZMod (p ^ (j + 1)))
  refine ⟨fun a => κ₁ a.1 (admissible_ray_of_local_bounds p 0 (s : ZMod (p ^ (j + 1))) * a.2) + κ₂ a.2, fun x y => ?_⟩
  rw [h₁, h₂, residue_zero_mul, prime_power_reduction_eq_cast_hom (Nat.le_succ j), map_intCast]
  ring

private theorem trace_bound_reduction_compatibility (A₁ A₂ : characteristic_locus → ZMod (p ^ (j + 1))) (s : ℤ) :
    witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ homogeneous_gluing_base_change A₁ A₂ s) (admissible_ray_of_local_bounds p 0 ∘ A₂)) =
        witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ A₁) (admissible_ray_of_local_bounds p 0 ∘ A₂)) := by
  refine valuation_matrix_eq_of_same_fibers (fun _ _ e => ?_) fun _ _ e => ?_ <;>
    simp only [exi_114, homogeneous_gluing_base_change, Prod.mk.injEq, Function.comp, residue_digit_zero_add, residue_zero_mul] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨by simpa [e.2] using e.1, e.2⟩

theorem prime_lifting_condition_holds : prime_lifting_condition := by
  intro p _ _ W _ j c x x' hx hxF hx' A₁ A₂ hA s
  have hL := uniformization_shear_3 hA s
  obtain ⟨-, h_arg_10524, -⟩ := uniformization_of_trace_reduction hL
  obtain ⟨h_loc_24651, finite_index_system_data, -⟩ := uniform_pair_iff.1 h_arg_10524
  obtain ⟨low, high, ind⟩ := uniformization_of_trace_reduction hA
  obtain ⟨-, h_loc_22076, -⟩ := uniform_pair_iff.1 high
  obtain ⟨s₁, s₂⟩ := scaled_matrix_sum_identity c hL (hx.eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651) (hx'.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data)
  obtain ⟨κ, hκ⟩ := prime_power_reduction_correction (p := p) (j := j) s
  set lie_functional_bound := exi_114 (admissible_ray_of_local_bounds p 0 ∘ A₁) (admissible_ray_of_local_bounds p 0 ∘ A₂)
  set H := homogeneous_gluing_base_change (reduce_prime_power p j ∘ A₁) (reduce_prime_power p j ∘ A₂) s
  have uH : siegel_uniformization_1 H := (uniform_pair_iff.1 (uniformization_shear_3 high s)).1
  have bounded_degree_functions : observable_relation H (exi_114 (reduce_prime_power p j ∘ A₁) (reduce_prime_power p j ∘ A₂)) :=
      observable_relation_glue (observable_relation_prime_power_zero_one _ _) (coordinate_pair_relation _ _) s
  have scaled_pairing_coeff_square_bound : reduce_prime_power p j ∘ homogeneous_gluing_base_change A₁ A₂ s = fun ω => H ω + κ (lie_functional_bound ω) := funext fun ω => hκ (A₁ ω) (A₂ ω)
  have carry : c • witt_lift_matrix_condition W lie_functional_bound ⊞₂ x (fun ω => H ω + κ (lie_functional_bound ω)) = c • witt_lift_matrix_condition W lie_functional_bound ⊞₂ x H := by
    rw [binary_sum_comm, independent_shift_identity hx.eqv hxF uH (ind.symm.mono bounded_degree_functions fun _ _ e => e) κ, binary_sum_comm]
  show (c • witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ homogeneous_gluing_base_change A₁ A₂ s) ⊞₂ x (reduce_prime_power p j ∘ homogeneous_gluing_base_change A₁ A₂ s)) ⊞₂
      (c • witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ A₂) ⊞₂ x' (reduce_prime_power p j ∘ A₂)) = _
  rw [s₁, s₂, trace_bound_reduction_compatibility, scaled_pairing_coeff_square_bound, carry]
  exact (indep_dist_and_assoc ind ((mem_polar_cone_of_local low.1).smul c) (bounded_and_zero_smul (bounded_parameter_set_of_loc low.1) c)
      ((hx.eqv.exists_base_coordinates_of_galois_stable_line uH).mono bounded_degree_functions)
    ((hx'.eqv.exists_base_coordinates_of_galois_stable_line h_loc_22076).mono (coordinate_pair_relation _ _))).2.symm

end w_arith.E.PrimePowerResidues

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone Ari_102.PrimeLocalAnalysis.PrimeAverages

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {j : ℕ}

private theorem homogeneous_gluing_one {m : ℕ} (E₁ E₂ : characteristic_locus → ZMod m) : homogeneous_gluing_base_change E₁ E₂ 1 = fun ω => E₁ ω + E₂ ω :=
  funext fun _ => by simp [homogeneous_gluing_base_change]

private theorem homogeneous_gluing_zero {m : ℕ} (E₁ E₂ : characteristic_locus → ZMod m) : homogeneous_gluing_base_change E₁ E₂ 0 = E₁ :=
  funext fun _ => by simp [homogeneous_gluing_base_change]

private theorem uniform_independent_residue_digits {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    siegel_uniformization_1 (admissible_ray_of_local_bounds p 0 ∘ L) ∧ siegel_uniformization_1 (reduce_prime_power p j ∘ L) ∧ Indep (admissible_ray_of_local_bounds p 0 ∘ L) (reduce_prime_power p j ∘ L) :=
  uniform_pair_iff.1 (uniform_comp_bijective hL (bijective_residue_digit_split j))

private theorem equivariant_assignment_precomp {c : ℝ≥0} {x : ReductionCompatible W j} (hx : EquivariantFiltrationAssignment x) : EquivariantFiltrationAssignment (pre c x) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := uniform_independent_residue_digits hL
  · simp only [pre]
    rw [smul_box_add, smul_comm, smul_local_observable g e.1, hx.eqv g _ L₁]
    rfl
  · exact (indep_sum_polar_properties ind ((mem_polar_cone_of_local e.1).smul c) ((box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ (bounded_parameter_set_of_loc e.1))
        (hx.eqv.exists_base_coordinates_of_galois_stable_line L₁)).2
      (hx.preserved_under_nonneg_shift _ L₁)

omit [W.IsDense] in
private theorem equivariant_filtration_smul_valuation (c : ℝ≥0) : EquivariantFiltrationAssignment fun E : characteristic_locus → ZMod (p ^ j) => c • witt_lift_matrix_condition W E :=
  ⟨fun g E hE => by rw [smul_comm, smul_local_observable g hE.1], fun _ hE => (mem_polar_cone_of_local hE.1).smul c⟩

omit [W.IsDense] in
private theorem valuation_matrix_map_smul (c : ℝ≥0) {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    pre c (fun E : characteristic_locus → ZMod (p ^ j) => c • witt_lift_matrix_condition W E) L = c • witt_lift_matrix_condition W L := by
  have split : witt_lift_matrix_condition W L = witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ witt_lift_matrix_condition W (reduce_prime_power p j ∘ L) :=
    (valuation_matrix_eq_of_same_fibers (fun _ _ e => (bijective_residue_digit_split j).1 e)
        (observable_relation_comp_1 (fun y => (admissible_ray_of_local_bounds p 0 y, reduce_prime_power p j y)) L)).trans
      (independent_sum_and_orthogonality (uniform_independent_residue_digits hL).2.2).1
  simp only [pre]
  rw [split, smul_metric_cone_box]

private theorem pre_mono (h_loc_11661 : prime_lifting_condition) {c : ℝ≥0} {x x' : ReductionCompatible W j} (hx : EquivariantFiltrationAssignment x)
    (hF : Le x fun E => c • witt_lift_matrix_condition W E)
    (hx' : EquivariantFiltrationAssignment x') (h : Le x x') : Le (pre c x) (pre c x') := by
  intro L L' hL
  have one := h_loc_11661 hx hF hx' L L' hL 1
  have zero := h_loc_11661 hx hF hx' L L' hL 0
  rw [homogeneous_gluing_one, homogeneous_gluing_one, h _ _ (uniformization_comp hL (padic_condition_reduce_prime_power j) (padic_condition_reduce_prime_power j))] at one
  rw [homogeneous_gluing_zero, homogeneous_gluing_zero] at zero
  rw [one, zero]

theorem prime_condition_of_stronger_condition (h_arg_8479 : prime_lifting_condition) : modular_prime_condition_7 := by
  intro p _ _ W _ j c x hx hF
  refine ⟨equivariant_assignment_precomp hx, fun L L' hL => ?_, fun x' hx' h => pre_mono h_arg_8479 hx hF hx' h⟩
  have := pre_mono h_arg_8479 hx hF (equivariant_filtration_smul_valuation c) hF L L' hL
  rwa [valuation_matrix_map_smul c (uniform_pair_iff.1 hL).2.1] at this

end w_arith.E.PrimePowerResidues

end

end
