module

public import P.PrimeIdealExtensionStep_M57646
public import P.ExistsEqOfMixedMoments_M78848
import P.RelNeTopOfGenericFiberwise_M93406
import P.ResidueWeightEqSucc_M71103
import P.MatrixActionMemOfMapsLe_M48381

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace Ari_102
namespace IntegralMatrices
open DenseRationalPlaceSystem int_102.Sub Matrix Closed_1

theorem weight_difference_le_relative_measure {T : Closed_1} {S n : T.toint_102.Sub Unit} (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) :
    T.relative_subobject_weight S n - T.toCommensurableSublatticeFamily.compact_chart_density_gluing n ≤ (T.rel T.o (n ⊔ S)).toReal := by
  refine le_of_tendsto ((tendsto_relative_weight hS hn).sub_const _)
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hP : T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ⊓ T.o.pow Unit = S := by
    simpa only [zero_stage_eq_self hS.1, zero_stage_eq_self origin_mem_unit_cone_1] using FiniteMatrixIntegration.filtration_inf_eq hS (neg_nonpos.2 hφ)
  obtain ⟨h1, e1⟩ := principal_part_density_bound hS hn φ
  obtain ⟨h2, e2⟩ := principal_part_density_bound hS FiniteMatrixIntegration.origin_mem_lattice φ
  rw [inf_comm, hP, FiniteMatrixIntegration.relative_dimension_self, CommensurableSublatticeFamily.map_origin_eq_zero] at e2
  have h3 := T.rel_finset_sup_le_integral T.o (n ⊔ S) (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S)
  rw [sup_assoc, sup_eq_right.2 (hP.symm.le.trans inf_le_left)] at h3
  have h4 := (CommensurableSublatticeFamily.density_sub_eq_relative_difference ⟨_, h2⟩ ⟨_, h1⟩).trans_le (sub_le_self _ ENNReal.toReal_nonneg)
  simp only [int_102.Sub.pow_unit_1] at *
  have := ENNReal.toReal_mono (FiniteMatrixIntegration.rel_ne_top_trans (FiniteMatrixIntegration.rel_ne_top_of_generic_fiberwise (T.matrix_card_le _ FiniteMatrixIntegration.origin_mem_lattice) hn)
    ((T.ree_100 le_sup_left).trans_ne ENNReal.zero_ne_top)) h3
  linarith
variable {A : DenseRationalPlaceSystem} (ℓ : Nat.Primes) {y z : A.M.F} {R₀ R₁ e : ℕ} {u : ℤ}

def exists_kernel_vector_or_bounded_multiplier (q : ℕ) (y : A.M.F) (R₀ j : ℕ) : (A.pl ℓ).T.toint_102.Sub Unit :=
  (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (q * (R₀ - j)) ((A.pl ℓ).filtration_point ((q : ℝ≥0) • y)).pt.1

theorem lattice_embedding_mem_local_family (q j : ℕ) : exists_kernel_vector_or_bounded_multiplier ℓ q y R₀ j ∈ (A.pl ℓ).T.L Unit := by
  exact transform_mem_of_mem _ ((A.pl ℓ).filtration_point _).pt.2
theorem scaled_subobject_weight_bound (q j : ℕ) (S : A.M.Sub Unit) :
    (A.pl ℓ).T.relative_subobject_weight (A.disjoint_average_norm_dist_bounds ℓ S) (exists_kernel_vector_or_bounded_multiplier ℓ q y R₀ j) - (A.pl ℓ).T.toCommensurableSublatticeFamily.compact_chart_density_gluing (exists_kernel_vector_or_bounded_multiplier ℓ q y R₀ j) =
      A.local_subspace_mass ℓ S ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((q : ℝ≥0) • y)) + q * ((1 - Fin_101.eta_100 S) * (R₀ - j - y.mul_volume_ball_le_lintegral_of_circle_average)) := by
  have hN := ((A.pl ℓ).filtration_point ((q : ℝ≥0) • y)).pt.2
  have h := fun t => relative_weight_shift (A.prime_congruence_1 ℓ S).1 hN (-t)
  have h0 := (A.pl ℓ).filtration_point_value ((q : ℝ≥0) • y)
  simp only [neg_neg, Place_1.compact_chart_density_gluing, Mri_100.residue_weight_eq_succ] at h h0
  rw [exists_kernel_vector_or_bounded_multiplier, local_subspace_mass, Place_1.filtration_point_bound, h, h, chart_density_shift _ hN, h0, Mri_100.residue_weight_eq_succ, (A.prime_congruence_1 ℓ S).2]
  push_cast [Fintype.card_unit]; ring
theorem scalar_image_le_local_lattice (hy : A.type_a_weight_parity_condition y) (hu : u ≠ 0) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) {i j : ℕ} {w : ℤ}
    (hw : u ^ (i - j) ∣ w) :
    (A.disjoint_average_norm_dist_bounds ℓ (y.step (R₀ - i))).map (w • (1 : Matrix Unit Unit ℤ)) ≤
      exists_kernel_vector_or_bounded_multiplier ℓ (padicValInt ℓ u) y R₀ j := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  set q := padicValInt ℓ u
  have hq' : q ≠ 0 := by simp [q, padicValInt.eq_zero_iff, hu, hℓ, ℓ.2.ne_one]
  have hq : (q : ℝ≥0) ≠ 0 := by exact_mod_cast hq'
  have wed_100 := ((padicValInt_dvd_iff_of_ne_one ℓ.2.ne_one (q * (i - j)) w).1
    ((pow_mul (ℓ : ℤ) q (i - j) ▸ pow_dvd_pow_of_dvd (padicValInt_dvd u) _).trans hw)).resolve_left
      hw0
  have hB := (A.prime_congruence_1 ℓ (y.step (R₀ - i))).1.1
  have hN := (A.pl ℓ).T.matrix_card_le _ ((A.pl ℓ).filtration_point ((q : ℝ≥0) • y)).pt.2
  have h1 := ((A.pl ℓ).finite_range_condition _ (hy.1.subset (Set.range_subset_iff.2 fun a =>
    ⟨_, (Mri_100.smul_step_bounds hq y a).symm⟩))).1 ⟨q * (R₀ - i), rfl⟩
  dsimp only at h1
  rw [Mri_100.smul_step_bounds hq, NNReal.coe_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hq'),
    ← A.pointwise_eq] at h1
  rw [A.exists_monic_annihilator_of_commute ℓ _ hB w hw0]
  refine (span_power_bound_antitone_1 (s := q * (R₀ - j) + -(q * (R₀ - i))) ?_ hB).trans ?_
  · have := (Nat.cast_le (α := ℝ)).2 wed_100; push_cast at this
    nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q),
      (by exact_mod_cast le_tsub_add : (i : ℝ) ≤ (i - j : ℕ) + j)]
  · rw [matrix_pow_prod_add_single _ _ hB, exists_kernel_vector_or_bounded_multiplier]; exact (transform_le_transform_iff _ ((A.pl ℓ).T.iterate_mem_ratio_closure _ _ hB) hN).2 h1
theorem coordinate_mem_of_mem_sum {ι : Type} [Fintype ι] {U : ι → A.M.Sub Unit} {x}
    (hx : x ∈ (A.disjoint_average_norm_dist_bounds ℓ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)).1) (j : ι) :
    (fun _ : Unit => x j) ∈ (A.disjoint_average_norm_dist_bounds ℓ (U j)).1 := by
  classical
  rw [projection_matrix_bound] at hx
  exact (mem_reindex_comap_iff (f := fun _ => j)).1 (mem_finset_inf_iff.1 hx j (Finset.mem_univ j))
theorem symmetric_power_image_bound {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    A.disjoint_average_norm_dist_bounds ℓ (prime_ideal_extension_step (cast_int_matrix ℚ g) y R₀ e) = (A.disjoint_average_norm_dist_bounds ℓ (exists_nonzero_coeff_expansion y R₀ e)).map (weighted_atlas_transform.symmetric_power_matrix g e) := by
  have h : weighted_atlas_transform.symmetric_power_matrix (adjugate g) e * weighted_atlas_transform.symmetric_power_matrix g e = 1 := by
    rw [← weighted_atlas_transform.symmetric_power_matrix_mul, mul_adjugate, hg, one_smul, weighted_atlas_transform.symmetric_power_matrix_one]
  rw [prime_ideal_extension_step, show weighted_atlas_transform.symmetric_power_matrix (cast_int_matrix ℚ g) e = cast_int_matrix ℚ (weighted_atlas_transform.symmetric_power_matrix g e) from
    (weighted_atlas_transform.map_symmetric_power_matrix (Int.castRingHom ℚ) g e).symm]
  exact map_split_matrix_image ℓ h _
variable (d : SubspaceDegree A) {Γ : A.M.Sub (Fin e)} {g : Matrix (Fin 2) (Fin 2) ℤ}
  {r : Matrix (Fin (2 * R₁)) (Fin e) ℤ}
include d

theorem generated_lattice_auxiliary_space (hΓ : A.GeneratedSublattice Γ) (hy : A.type_a_weight_parity_condition y) (hz : A.type_a_weight_parity_condition z) (hR : weighted_atlas_transform.is_bounded_integral_filtration z R₁)
    (hg : g.det = 1)
    (le : Γ ≤ prime_ideal_extension_step (cast_int_matrix ℚ g) y R₀ e)
    (top : prime_degree_bounds_map_cast_int_matrix (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (is_big_o_finset_sum Γ (weighted_atlas_transform.exists_common_integral_basis z R₁)) = ⊤)
    (hu : u ≠ 0) (dvd : ∀ j i, u ^ (i.1 - j.1) ∣ (r * weighted_atlas_transform.symmetric_power_matrix g e) j i)
    (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) :
    (A.pl ℓ).b z ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ u : ℝ≥0) • y)) +
        padicValInt ℓ u * ∑ j, prime_coordinate_weight_1 z R₁ j * (R₀ - j - y.mul_volume_ball_le_lintegral_of_circle_average) ≤
      A.prime_subspace_weight ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
        (is_big_o_finset_sum Γ (weighted_atlas_transform.exists_common_integral_basis z R₁)) := by
  set q := padicValInt ℓ u
  have h0 := ((A.pl ℓ).filtration_projection_properties ((q : ℝ≥0) • y) 0).2.1
  have hX : (A.disjoint_average_norm_dist_bounds ℓ (is_big_o_finset_sum Γ (weighted_atlas_transform.exists_common_integral_basis z R₁))).map (fromCols r 1) ≤
      (A.disjoint_average_norm_dist_bounds ℓ (exists_nonzero_coeff_expansion y R₀ e)).map (r * weighted_atlas_transform.symmetric_power_matrix g e) ⊔ A.disjoint_average_norm_dist_bounds ℓ (weighted_atlas_transform.exists_common_integral_basis z R₁) := by
    rw [is_big_o_finset_sum, A.prime_comparison_eq, map_sum_index_from_cols, int_102.Sub.map_one_1, ← int_102.Sub.ring_map_comp_compatible, ← symmetric_power_image_bound ℓ hg]
    exact sup_le_sup_right (int_102.Sub.map_monomial_1 _ ((A.disjoint_average_norm_dist_bounds ℓ).mono le)) _
  have hs := ((A.pl ℓ).T.sum_relative_measures_le_product (A.pl ℓ).T.o
    (fun j : Fin (2 * R₁) => exists_kernel_vector_or_bounded_multiplier ℓ q y R₀ j ⊔ A.disjoint_average_norm_dist_bounds ℓ (z.step (R₁ - j))) fun x hx j => by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_inv_iff_mul_pow_mem.1 (hX hx)
      obtain ⟨c, hc, rfl⟩ := variable_pow_eq_sum_iff_map.1 ha
      exact mem_adjoin_inv_iff_mul_pow_mem.2 ⟨_, matrix_action_mem_of_maps_le j (coordinate_mem_of_mem_sum ℓ hc) fun i => scalar_image_le_local_lattice ℓ hy hu hℓ (dvd j i), _,
        coordinate_mem_of_mem_sum ℓ hb j, rfl⟩).trans_eq (by rw [← image_top_eq_power ℓ, ← top])
  have hf := prime_bound_sum_ne_top ℓ (d.summable (fromCols r 1) (is_big_o_finset_sum Γ (weighted_atlas_transform.exists_common_integral_basis z R₁))
    (generated_sublattice_combine hΓ (generated_sublattice_product fun _ => hz.2 _)))
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum fun j _ =>
    weight_difference_le_relative_measure (A.prime_congruence_1 ℓ _).1 (lattice_embedding_mem_local_family ℓ _ _)).trans ((ENNReal.toReal_sum
    (ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top hf hs))).symm.trans_le (ENNReal.toReal_mono hf hs)))
  rw [Place_1.coefficient_eq_step_integral _ _ hz.1 _ h0, (scale_radius_one_iff.2 hR).integral_step_eq_sum_1 one_pos
    (fun S => (A.pl ℓ).T.relative_subobject_weight ((A.pl ℓ).disjoint_average_norm_dist_bounds S) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((q : ℝ≥0) • y)).pt.1)
    (by rw [Place_1.local_image_bot, measure_bot_eq_zero ((A.pl ℓ).exists_fixed_tripotent_of_idempotent _).pt.2])
    (by rw [Place_1.image_top_eq_power, ← int_102.Sub.pow_unit_1 (A.pl ℓ).T.o, measure_pow_eq_card_mul ((A.pl ℓ).exists_fixed_tripotent_of_idempotent _).pt.2]
        simpa [Place_1.compact_chart_density_gluing] using h0) (r := R₁) (by simp), one_mul]
  simp only [mul_one]
  rw [sum_int_ioc_eq_sum_range_reverse R₁ fun a =>
      (A.pl ℓ).T.relative_subobject_weight ((A.pl ℓ).disjoint_average_norm_dist_bounds (z.step a)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((q : ℝ≥0) • y)).pt.1,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [scaled_subobject_weight_bound]
  simp only [prime_coordinate_weight_1, local_subspace_mass, A.pointwise_eq]
theorem generated_lattice_block_estimate (hΓ : A.GeneratedSublattice Γ) (hy : A.type_a_weight_parity_condition y) (hz : A.type_a_weight_parity_condition z) (hR : weighted_atlas_transform.is_bounded_integral_filtration z R₁)
    (hg : g.det = 1)
    (le : Γ ≤ prime_ideal_extension_step (cast_int_matrix ℚ g) y R₀ e)
    (top : prime_degree_bounds_map_cast_int_matrix (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (is_big_o_finset_sum Γ (weighted_atlas_transform.exists_common_integral_basis z R₁)) = ⊤)
    {u : ℕ} (hu : u ≠ 0) (dvd : ∀ j i, (u : ℤ) ^ (i.1 - j.1) ∣ (r * weighted_atlas_transform.symmetric_power_matrix g e) j i) :
    A.local_exponent_sum_sub_correction u z y + Real.log u * ∑ j, prime_coordinate_weight_1 z R₁ j * (R₀ - j - y.mul_volume_ball_le_lintegral_of_circle_average) ≤ ∑ ℓ ∈ finite_place_sum_bound u, Real.log ℓ *
      A.prime_subspace_weight ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
        (is_big_o_finset_sum Γ (weighted_atlas_transform.exists_common_integral_basis z R₁)) := by
  rw [interval_endpoint_difference_bound hu, ← sum_log_prime_mul_valuation_eq_log hu, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [prime_shift_pairing, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (generated_lattice_auxiliary_space ℓ d hΓ hy hz hR hg le top (by exact_mod_cast hu) dvd
    (Int.natCast_dvd_natCast.2 ((mem_bad_places_iff hu).1 hℓ)))
    (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
end IntegralMatrices
end Ari_102
