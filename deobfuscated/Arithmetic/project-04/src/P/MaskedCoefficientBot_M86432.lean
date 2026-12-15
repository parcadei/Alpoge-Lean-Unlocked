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
  have := Matrix.map_mul (L := s) (M := t) (f := Int.castRingHom R)
  rw [h, Matrix.map_one _ (map_zero _) (map_one _)] at this
  exact this.symm

theorem cast_reindexing_matrix {ι κ : Type} (R : Type) [CommRing R] (e : ι ≃ κ) : cast_int_matrix R (reindexing_matrix ℤ e) = reindexing_matrix R e := by
  ext k i
  simp [reindexing_matrix]

theorem reindex_symm_mul_reindex {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : ι ≃ κ) : reindexing_matrix ℤ e.symm * reindexing_matrix ℤ e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j) (fun k _ hk => by simp [reindexing_matrix, hk.symm]) (by simp)]
  simp [reindexing_matrix, Matrix.one_apply, eq_comm]

theorem int_102.Sub.map_coordinatewise_eq_sup {R : Type} [CommRing R] {M : int_102.{0} R} {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    (int_102.Sub.wei_100 U).map (fun (_ : Unit) (_ : Unit × J) => (1 : R)) = Finset.univ.sup U := by
  refine (int_102.Sub.block_subspace_eq_map_product (fun (_ : Unit) (_ : J) => (1 : R)) U).symm.trans ?_
  refine Finset.sup_congr rfl fun j _ => ?_
  have one : (fun _ _ => 1 : Matrix Unit Unit R) = 1 := by ext; simp
  exact (congrArg (fun t : Matrix Unit Unit R => (U j).map t) one).trans (int_102.Sub.map_one_1 _)

namespace DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem local_bound_image_eq_bot_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    local_bound_matrix_image t S = ⊥ := by
  rw [local_bound_matrix_image, int_102.Sub.map_bot_of_left_inverse (cast_matrix_mul_eq_one ℚ h), inf_bot_eq]

theorem masked_coefficient_bot (n : A.X ℓ) : A.local_subspace_mass ℓ (⊥ : A.M.Sub ι) n = 0 := by
  rw [local_subspace_mass, local_image_bot, Closed_1.measure_bot_eq_zero n.pt.2]

theorem top_coeff_eq_zero_of_density_eq_zero {n : A.X ℓ} (hn : (A.pl ℓ).compact_chart_density_gluing n = 0) : A.local_subspace_mass ℓ (⊤ : A.M.Sub ι) n = 0 := by
  rw [local_subspace_mass, image_top_eq_power, Closed_1.measure_pow_eq_card_mul n.pt.2, ← Place_1.compact_chart_density_gluing, hn, mul_zero]

theorem local_subspace_mass_add (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X ℓ) :
    A.local_subspace_mass ℓ (is_big_o_finset_sum S S') n = A.local_subspace_mass ℓ S n + A.local_subspace_mass ℓ S' n := by
  rw [local_subspace_mass, is_big_o_finset_sum, A.prime_comparison_eq, Closed_1.relative_weight_direct_sum (A.prime_congruence_1 ℓ S).1 (A.prime_congruence_1 ℓ S').1 n.pt.2, local_subspace_mass, local_subspace_mass]

theorem local_subspace_mass_unit_invariant [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι)
    (n : A.X ℓ) : A.local_subspace_mass ℓ (prime_degree_bounds_map_cast_int_matrix t S) n = A.local_subspace_mass ℓ S n := by
  rw [local_subspace_mass, map_split_matrix_image ℓ h, Closed_1.relative_weight_map h (A.prime_congruence_1 ℓ S).1 n.pt.2, local_subspace_mass]

theorem local_subspace_mass_permutation (e : ι ≃ κ) (S : A.M.Sub ι) (n : A.X ℓ) : A.local_subspace_mass ℓ (exists_perm_iff_constant_on_classes e S) n = A.local_subspace_mass ℓ S n := by
  classical
  rw [← local_subspace_mass_unit_invariant ℓ (reindex_symm_mul_reindex e) S n, prime_degree_bounds_map_cast_int_matrix, cast_reindexing_matrix]

theorem local_mass_direct_sum (U : ι → A.M.Sub Unit) (n : A.X ℓ) : A.local_subspace_mass ℓ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) n = ∑ j, A.local_subspace_mass ℓ (U j) n := by
  revert U
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ U : ι → A.M.Sub Unit,
    A.local_subspace_mass ℓ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) n = ∑ j, A.local_subspace_mass ℓ (U j) n) (fun α β _ e ih U => ?_) (fun U => ?_) (fun α _ ih U => ?_) ι
  · let : Fintype α := .ofEquiv β e.symm
    have h := local_subspace_mass_permutation ℓ e (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (U ∘ e)) n
    rw [HasComplexityBound.weighted_sum_reindex, Function.comp_assoc, e.self_comp_symm, Function.comp_id, ih] at h
    rw [h, ← e.sum_comp]
    rfl
  · rw [HasComplexityBound.sub_eq_of_is_empty (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) ⊥, masked_coefficient_bot, Fintype.sum_empty]
  · have h := local_subspace_mass_permutation ℓ (Equiv.optionEquivSumPUnit α) (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) n
    have e : U ∘ (Equiv.optionEquivSumPUnit α).symm = Sum.elim (U ∘ some) fun _ : Unit => U none := by
      funext j
      cases j <;> rfl
    rw [HasComplexityBound.weighted_sum_reindex, e, HasComplexityBound.weighted_transform_derivative_congr, HasComplexityBound.submodule_sum_unit, local_subspace_mass_add, ih] at h
    rw [← h, Fintype.sum_option, add_comm]
    rfl

theorem eq_step_integral_of_vanishing {y : A.M.F} (hy : (range y.step).Finite) {n : A.X ℓ} (hn : (A.pl ℓ).compact_chart_density_gluing n = 0) :
    (A.pl ℓ).b y n = ∫ a, A.local_subspace_mass ℓ (y.step a) n := by
  simp only [(A.pl ℓ).coefficient_eq_step_integral y hy n hn, local_subspace_mass, A.pointwise_eq]

theorem average_bounds_sup [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.local_matrix_error ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (is_big_o_finset_sum S S') =
      (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (S ⊔ S')) (A.disjoint_average_norm_dist_bounds ℓ S ⊔ A.disjoint_average_norm_dist_bounds ℓ S') := by
  have cast : cast_int_matrix ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [Matrix.one_apply]
  simp only [local_matrix_error, is_big_o_finset_sum, cast, A.prime_comparison_eq, int_102.Sub.map_sum_index_from_cols, int_102.Sub.map_one_1]

theorem local_mass_supermodular (d : SubspaceDegree A) {S S' : A.M.Sub ι} (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') (n : A.X ℓ) :
    A.local_subspace_mass ℓ S n + A.local_subspace_mass ℓ S' n - A.prime_local_discrepancy ℓ S S' ≤ A.local_subspace_mass ℓ (S ⊔ S') n + A.local_subspace_mass ℓ (S ⊓ S') n := by
  classical
  have fin := prime_bound_sum_ne_top ℓ (d.summable (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) _ (generated_sublattice_combine hS hS'))
  rw [average_bounds_sup] at fin
  simp only [local_subspace_mass, prime_map_inf]
  exact Closed_1.relative_weight_sup_bound (A.prime_congruence_1 ℓ S).1 (A.prime_congruence_1 ℓ S').1 (A.prime_congruence_1 ℓ _).1 ((A.disjoint_average_norm_dist_bounds ℓ).mono.le_map_sup S S') fin n.pt.2

theorem average_distance_bound_finset_sup (P : Nat.Primes) {J : Type} (s : Finset J) (S : J → A.M.Sub Unit) :
    (A.res P).M.rel (A.red P (s.sup S)) (s.sup fun j => A.red P (S j)) ≤
      (A.pl P).T.rel (A.disjoint_average_norm_dist_bounds P (s.sup S)) (s.sup fun j => A.disjoint_average_norm_dist_bounds P (S j)) := by
  have h := (A.relation_bound_map_int_matrix P (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (int_102.Sub.wei_100 fun j : s => S j)).2
  have cast : ∀ (R : Type) [CommRing R],
      cast_int_matrix R (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) = fun _ _ => 1 := fun R _ => by
    funext _ _
    exact Int.cast_one
  rw [reduction_weighted_product, weighted_product_comparison_1, cast, cast, int_102.Sub.map_coordinatewise_eq_sup, int_102.Sub.map_coordinatewise_eq_sup, int_102.Sub.map_coordinatewise_eq_sup] at h
  simpa only [Finset.univ_eq_attach, Finset.sup_attach s S, Finset.sup_attach s fun j => A.red P (S j),
    Finset.sup_attach s fun j => A.disjoint_average_norm_dist_bounds P (S j)] using h

theorem scale_radius_condition_map_residue (P : Nat.Primes) {y : A.M.F} {δ R : ℝ} (hy : scale_radius_condition_1 y δ R) : scale_radius_condition_1 (A.map_105 P y) δ R :=
  hy.ultraproduct_order_hom_transfer _ _ _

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
  have fin := d.step_sum_grid_comparison hδ exists_map_of_commuting_action finite_of_separating_valuations hy hz P i
  rw [map_to_residue_field_step, (scale_radius_condition_map_residue P hy).sum_step_eq_finset_sup hδ (scale_radius_condition_map_residue P hz)]
  rw [hy.sum_step_eq_finset_sup hδ hz] at fin ⊢
  set s := Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊
  set S : ℤ → A.M.Sub Unit := fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)
  have low : (s.sup fun j => A.red P (S j)) ≤ A.red P (s.sup S) :=
    Finset.sup_le fun j hj => (A.red P).mono (Finset.le_sup hj)
  refine (Con_101.rel_antitone_right_1 _ (b := s.sup fun j => A.red P (S j))
    (Finset.sup_mono_fun fun j _ => (A.red P).mono.map_inf_le _ _)).trans ?_
  rw [Con_101.rel, inf_eq_right.2 low, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier, ← Fin_101.relative_rank_eq_sub low]
  exact ENNReal.toReal_mono fin (average_distance_bound_finset_sup P s S)

theorem residue_map_add_error (hδ : 0 < δ) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R)
    (P : Nat.Primes) :
    ∫ p, |p.1 - p.2| ∂Mri_100.theta_add_two_smul (A.map_105 P (y ⊞₂ z)) (A.map_105 P y ⊞₂ A.map_105 P z) ≤ 2 * A.homogeneous_gradient_estimate P y z := by
  have hw := scale_radius_condition_map_residue P ((hy.scale_radius_floor hδ).box hδ (hz.scale_radius_floor hδ))
  have hw' := (scale_radius_condition_map_residue P (hy.scale_radius_floor hδ)).box hδ (scale_radius_condition_map_residue P (hz.scale_radius_floor hδ))
  have two : ((2 * ⌊R / δ⌋₊ : ℕ) : ℝ) * δ = ⌊R / δ⌋₊ * δ + ⌊R / δ⌋₊ * δ := by push_cast; ring
  rw [Mri_100.integral_abs_sub_eq_twice_rel (by simp only [residue_map_preserves_invariants, Mri_100.filtration_sum_projection]), step_average_lattice_relation P hδ hy hz,
    integral_step_eq_sum hδ (r := 2 * ⌊R / δ⌋₊) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => Con_101.ree_100 (by rw [hw'.exists_computable_growth_exponent.low a (two ▸ ha)]; exact le_top))
      (fun a ha => Con_101.ree_100 (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hδ.le) zero_le_two
  push_cast
  exact Finset.sum_le_sum fun i _ => by exact_mod_cast d.residue_map_step_comparison hδ exists_map_of_commuting_action finite_of_separating_valuations hy hz P i

end SubspaceDegree
end Ari_102
