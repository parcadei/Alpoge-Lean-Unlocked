module
public import P.Bounded_M58991
public import P.ExistsComputableGrowthExponent_M88990
public import P.MemCoordinateProductIff_M17767
public import P.Core_M38654

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

theorem cast_matrix_mul_eq_one {ι κ : Type} [Fintype κ] [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (R : Type) [CommRing R] (h : s * t = 1) : cast_int_matrix R s * cast_int_matrix R t = 1 := by
  exact Matrix.map_mul.symm.trans
    ((congrArg (Matrix.map · (Int.castRingHom R)) h).trans (Matrix.map_one _ (map_zero _) (map_one _)))

theorem cast_reindexing_matrix {ι κ : Type} (R : Type) [CommRing R] (e : ι ≃ κ) : cast_int_matrix R (reindexing_matrix ℤ e) = reindexing_matrix R e := by
  ext k i; by_cases h : e i = k <;> simp [cast_int_matrix, reindexing_matrix, h]

theorem reindex_symm_mul_reindex {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : ι ≃ κ) : reindexing_matrix ℤ e.symm * reindexing_matrix ℤ e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j) (fun k _ hk => by simp [reindexing_matrix, Ne.symm hk]) (by simp)]
  by_cases hij : i = j <;> simp [reindexing_matrix, Matrix.one_apply, hij, eq_comm]

theorem int_102.Sub.map_coordinatewise_eq_sup {R : Type} [CommRing R] {M : int_102.{0} R} {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    (int_102.Sub.wei_100 U).map (fun (_ : Unit) (_ : Unit × J) => (1 : R)) = Finset.univ.sup U := by
  classical
  show (int_102.Sub.wei_100 U).map (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : R)) = _
  refine le_antisymm (int_102.Sub.map_le_iff_le_comap_2.2 fun v wed_100 => ?_) (Finset.sup_le fun j _ w hw => ?_)
  · show arithmeticAction_1 M.W _ v ∈ (Finset.univ.sup U).1
    rw [show arithmeticAction_1 M.W (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : R)) v = ∑ j, fun _ => v ((), j) by
      funext ⟨⟩; simp [binary_map_apply_eq_sum, Fintype.sum_prod_type, Finset.sum_apply], int_102.Sub.finset_sup_val]
    exact Submodule.sum_mem _ fun j _ =>
      Finset.le_sup (f := fun j => (U j).1) (Finset.mem_univ j) (int_102.Sub.mem_weighted_product_iff.1 wed_100 j)
  · refine int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨fun p => if p.2 = j then w p.1 else 0, int_102.Sub.mem_weighted_product_iff.2 fun k => ?_, ?_⟩
    · obtain rfl | hk := eq_or_ne k j; exacts [by simpa using hw, by simp only [hk, ite_false]; exact zero_mem _]
    · funext ⟨⟩; simp [binary_map_apply_eq_sum, Fintype.sum_prod_type]

namespace DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem local_bound_image_eq_bot_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    local_bound_matrix_image t S = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot ℚ).2 ?_
  simpa [← matrix_mul_action_eq_comp_apply, cast_matrix_mul_eq_one ℚ h, one_matrix_action] using
    congrArg (arithmeticAction_1 A.M.W (cast_int_matrix ℚ s)) ((Submodule.mem_bot ℚ).1 hx.2)

theorem masked_coefficient_bot (n : A.X ℓ) : A.local_subspace_mass ℓ (⊥ : A.M.Sub ι) n = 0 := by
  rw [DenseRationalPlaceSystem.local_subspace_mass, local_image_bot]; exact (A.pl ℓ).T.measure_bot_eq_zero n.pt.2

theorem top_coeff_eq_zero_of_density_eq_zero {n : A.X ℓ} (hn : (A.pl ℓ).compact_chart_density_gluing n = 0) : A.local_subspace_mass ℓ (⊤ : A.M.Sub ι) n = 0 := by
  rw [local_subspace_mass, image_top_eq_power, (A.pl ℓ).T.measure_pow_eq_card_mul n.pt.2, show (A.pl ℓ).T.toCommensurableSublatticeFamily.compact_chart_density_gluing n.pt.1 = 0 from hn, mul_zero]

theorem local_subspace_mass_add (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X ℓ) :
    A.local_subspace_mass ℓ (is_big_o_finset_sum S S') n = A.local_subspace_mass ℓ S n + A.local_subspace_mass ℓ S' n := by
  rw [local_subspace_mass, local_subspace_mass, local_subspace_mass, is_big_o_finset_sum, A.prime_comparison_eq]; exact Closed_1.relative_weight_direct_sum (A.prime_congruence_1 ℓ S).1 (A.prime_congruence_1 ℓ S').1 n.pt.2

theorem local_subspace_mass_unit_invariant [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι)
    (n : A.X ℓ) : A.local_subspace_mass ℓ (prime_degree_bounds_map_cast_int_matrix t S) n = A.local_subspace_mass ℓ S n := by
  rw [local_subspace_mass, local_subspace_mass, map_split_matrix_image ℓ h]; exact Closed_1.relative_weight_map h (A.prime_congruence_1 ℓ S).1 n.pt.2

theorem local_subspace_mass_permutation (e : ι ≃ κ) (S : A.M.Sub ι) (n : A.X ℓ) : A.local_subspace_mass ℓ (exists_perm_iff_constant_on_classes e S) n = A.local_subspace_mass ℓ S n := by
  classical
  rw [exists_perm_iff_constant_on_classes, ← cast_reindexing_matrix]; exact local_subspace_mass_unit_invariant ℓ (reindex_symm_mul_reindex e) S n

theorem local_mass_direct_sum (U : ι → A.M.Sub Unit) (n : A.X ℓ) : A.local_subspace_mass ℓ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) n = ∑ j, A.local_subspace_mass ℓ (U j) n := by
  revert U
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∀ U : ι → A.M.Sub Unit, A.local_subspace_mass ℓ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) n = ∑ j, A.local_subspace_mass ℓ (U j) n) ?_ ?_ ?_ ι
  · intro α β _ e ih U
    let : Fintype α := Fintype.ofEquiv β e.symm
    rw [show weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U = exists_perm_iff_constant_on_classes e (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (U ∘ e)) by rw [HasComplexityBound.weighted_sum_reindex]; congr 1; funext b; simp, local_subspace_mass_permutation, ih]
    exact e.sum_comp (fun b => A.local_subspace_mass ℓ (U b) n)
  · intro U; rw [show U = fun _ => ⊥ from funext (·.elim), HasComplexityBound.submodule_sum_bot, masked_coefficient_bot]; simp
  · intro α _ ih U
    rw [show weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U = exists_perm_iff_constant_on_classes (Equiv.optionEquivSumPUnit α).symm (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (Sum.elim (U ∘ some) fun _ => U none))
      by rw [HasComplexityBound.weighted_sum_reindex]; congr 1; funext o; cases o <;> rfl, local_subspace_mass_permutation, HasComplexityBound.weighted_transform_derivative_congr, local_subspace_mass_add, ih,
      HasComplexityBound.submodule_sum_unit, Fintype.sum_option, add_comm]
    rfl

theorem eq_step_integral_of_vanishing {y : A.M.F} (hy : (range y.step).Finite) {n : A.X ℓ} (hn : (A.pl ℓ).compact_chart_density_gluing n = 0) :
    (A.pl ℓ).b y n = ∫ a, A.local_subspace_mass ℓ (y.step a) n := by
  rw [(A.pl ℓ).coefficient_eq_step_integral y hy n hn]; simp only [DenseRationalPlaceSystem.local_subspace_mass, A.pointwise_eq]

theorem average_bounds_sup [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.local_matrix_error ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (is_big_o_finset_sum S S') =
      (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (S ⊔ S')) (A.disjoint_average_norm_dist_bounds ℓ S ⊔ A.disjoint_average_norm_dist_bounds ℓ S') := by
  simp [local_matrix_error, cast_int_matrix, Matrix.fromCols_map, Matrix.map_one, int_102.Sub.map_sum_index_from_cols, A.prime_comparison_eq]

theorem local_mass_supermodular (d : SubspaceDegree A) {S S' : A.M.Sub ι} (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') (n : A.X ℓ) :
    A.local_subspace_mass ℓ S n + A.local_subspace_mass ℓ S' n - A.prime_local_discrepancy ℓ S S' ≤ A.local_subspace_mass ℓ (S ⊔ S') n + A.local_subspace_mass ℓ (S ⊓ S') n := by
  classical
  simpa only [DenseRationalPlaceSystem.local_subspace_mass, prime_local_discrepancy, prime_map_inf] using (A.pl ℓ).T.relative_weight_sup_bound (A.prime_congruence_1 ℓ S).1 (A.prime_congruence_1 ℓ S').1
    (A.prime_congruence_1 ℓ (S ⊔ S')).1 (sup_le ((A.disjoint_average_norm_dist_bounds ℓ).monotone le_sup_left) ((A.disjoint_average_norm_dist_bounds ℓ).monotone le_sup_right))
    (by rw [← average_bounds_sup]; exact prime_bound_sum_ne_top ℓ (d.summable _ _ (generated_sublattice_combine hS hS'))) n.pt.2

theorem average_distance_bound_finset_sup (P : Nat.Primes) {J : Type} (s : Finset J) (S : J → A.M.Sub Unit) :
    (A.res P).M.rel (A.red P (s.sup S)) (s.sup fun j => A.red P (S j)) ≤
      (A.pl P).T.rel (A.disjoint_average_norm_dist_bounds P (s.sup S)) (s.sup fun j => A.disjoint_average_norm_dist_bounds P (S j)) := by
  have c : ∀ (K : Type) [CommRing K], cast_int_matrix K (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) =
      fun _ _ => 1 := fun K _ => by ext; simp [cast_int_matrix]
  have key := (A.relation_bound_map_int_matrix P (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (int_102.Sub.wei_100 fun j : s => S j)).2
  rw [c, c, reduction_weighted_product, weighted_product_comparison_1, show (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) = fun _ _ => 1 from rfl,
    int_102.Sub.map_coordinatewise_eq_sup, int_102.Sub.map_coordinatewise_eq_sup, int_102.Sub.map_coordinatewise_eq_sup, Finset.univ_eq_attach, Finset.sup_attach] at key
  convert key using 2 <;> exact le_antisymm
    (Finset.sup_le fun j hj => Finset.le_sup_of_le (Finset.mem_attach s ⟨j, hj⟩) le_rfl)
    (Finset.sup_le fun j _ => Finset.le_sup_of_le j.2 le_rfl)

theorem scale_radius_condition_map_residue (P : Nat.Primes) {y : A.M.F} {δ R : ℝ} (hy : scale_radius_condition_1 y δ R) : scale_radius_condition_1 (A.map_105 P y) δ R :=
  ⟨fun a => by simp only [map_to_residue_field_step, hy.1 a], by rw [map_to_residue_field_step, hy.2.1, red_top],
    fun a ha => by rw [map_to_residue_field_step, hy.2.2 a ha, reduction_bot_1]⟩

end DenseRationalPlaceSystem

namespace SubspaceDegree
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {y z : A.M.F} {δ R : ℝ}
include d

theorem residue_map_step_comparison (hδ : 0 < δ) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R)
    (P : Nat.Primes) (i : ℤ) :
    Con_101.rel ((A.map_105 P (y ⊞₂ z)).step (i * δ)) ((A.map_105 P y ⊞₂ A.map_105 P z).step (i * δ)) ≤
      ((A.pl P).T.rel (A.disjoint_average_norm_dist_bounds P ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.disjoint_average_norm_dist_bounds P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  have hfin := d.step_sum_grid_comparison hδ exists_map_of_commuting_action finite_of_separating_valuations hy hz P i
  simp only [scale_radius_condition_1.sum_step_eq_finset_sup hδ (scale_radius_condition_map_residue P hy) (scale_radius_condition_map_residue P hz) i, map_to_residue_field_step]
  refine (Con_101.rel_antitone_right_1 _ (Finset.sup_mono_fun
    (f := fun j : ℤ => A.red P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))
    fun j _ => (A.red P).monotone.map_inf_le _ _)).trans ?_
  rw [scale_radius_condition_1.sum_step_eq_finset_sup hδ hy hz i] at hfin ⊢; rw [← Fin_101.rel_to_real_eq_sub]
  exact ENNReal.toReal_mono hfin (average_distance_bound_finset_sup P _ _)

theorem residue_map_add_error (hδ : 0 < δ) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R)
    (P : Nat.Primes) :
    ∫ p, |p.1 - p.2| ∂Mri_100.theta_add_two_smul (A.map_105 P (y ⊞₂ z)) (A.map_105 P y ⊞₂ A.map_105 P z) ≤ 2 * A.homogeneous_gradient_estimate P y z := by
  have hX := scale_radius_condition_map_residue P (scale_radius_condition_1.box hδ (scale_radius_condition_1.scale_radius_floor hδ hy) (scale_radius_condition_1.scale_radius_floor hδ hz))
  have hY := scale_radius_condition_1.box hδ (scale_radius_condition_map_residue P (scale_radius_condition_1.scale_radius_floor hδ hy)) (scale_radius_condition_map_residue P (scale_radius_condition_1.scale_radius_floor hδ hz))
  have hI := integral_step_eq_sum (r := 2 * ⌊R / δ⌋₊)
    (f := fun a => Con_101.rel ((A.map_105 P (y ⊞₂ z)).step a) ((A.map_105 P y ⊞₂ A.map_105 P z).step a)) hδ
    (fun a => by simp only [← hX.1 a, ← hY.1 a])
    (fun a ha => by
      have h : a ≤ -(⌊R / δ⌋₊ * δ + ⌊R / δ⌋₊ * δ) := by push_cast at ha; linarith
      simp [top_unique (hX.2.1.symm.trans_le (Mri_100.anti _ h)), top_unique (hY.2.1.symm.trans_le (Mri_100.anti _ h)),
        Con_101.rel])
    (fun a ha => by simp [hX.2.2 a (by push_cast at ha; linarith), Con_101.rel])
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hI
  rw [Mri_100.integral_abs_sub_eq_twice_rel (by simp only [residue_map_preserves_invariants, Mri_100.filtration_sum_projection]), hI, step_average_lattice_relation P hδ hy hz]
  gcongr with i; exact residue_map_step_comparison d hδ exists_map_of_commuting_action finite_of_separating_valuations hy hz P i

end SubspaceDegree
end Ari_102
