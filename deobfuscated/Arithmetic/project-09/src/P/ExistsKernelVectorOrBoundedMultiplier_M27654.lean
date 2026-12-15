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
  have ho : T.o ∈ T.L Unit := FiniteMatrixIntegration.origin_mem_lattice
  have lim := (tendsto_relative_weight hS hn).sub (tendsto_relative_weight hS ho)
  rw [relative_weight_principal_basis hS, sub_zero] at lim
  refine le_of_tendsto (lim.sub_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  obtain ⟨four_mul_sq_le_size, hnφ⟩ := principal_part_density_bound hS hn φ
  obtain ⟨h_loc_14323, h_arg_6497⟩ := principal_part_density_bound hS ho φ
  have le : S ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S := (zero_stage_eq_self hS.1).ge.trans (span_power_bound_antitone_1 (neg_nonpos.2 hφ) hS.1)
  have h₁ := T.rel_finset_sup_le_integral T.o (n ⊔ S) (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S)
  rw [sup_assoc, sup_eq_right.2 le] at h₁
  have h₂ := ENNReal.toReal_mono (FiniteMatrixIntegration.rel_ne_top_of_generic_fiberwise (T.matrix_card_le _ ho)
    ((mem_iff_relative_measure_ne_top ((T.C _).sup_mem (T.matrix_card_le _ hn) hS.1)).2
      (ne_top_of_le_ne_top (T.fin _ hn).2 (T.rel_antitone_right_1 _ le_sup_left)))) h₁
  have h₃ := chart_density_sub h_loc_14323 four_mul_sq_le_size
  have h₄ : 0 ≤ (T.rel (n ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) (T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S)).toReal := ENNReal.toReal_nonneg
  rw [hnφ, h_arg_6497, CommensurableSublatticeFamily.map_origin_eq_zero]
  simp only [exists_common_coordinate_indexing, int_102.Sub.pow_unit_1] at h₃ ⊢
  linarith

variable {A : DenseRationalPlaceSystem} (ℓ : Nat.Primes) {y z : A.M.F} {R₀ R₁ e : ℕ} {u : ℤ}

def exists_kernel_vector_or_bounded_multiplier (q : ℕ) (y : A.M.F) (R₀ j : ℕ) : (A.pl ℓ).T.toint_102.Sub Unit :=
  (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (q * (R₀ - j)) ((A.pl ℓ).filtration_point ((q : ℝ≥0) • y)).pt.1

theorem lattice_embedding_mem_local_family (q j : ℕ) : exists_kernel_vector_or_bounded_multiplier ℓ q y R₀ j ∈ (A.pl ℓ).T.L Unit := transform_mem_of_mem _ ((A.pl ℓ).filtration_point _).pt.2

theorem scaled_subobject_weight_bound (q j : ℕ) (S : A.M.Sub Unit) :
    (A.pl ℓ).T.relative_subobject_weight (A.disjoint_average_norm_dist_bounds ℓ S) (exists_kernel_vector_or_bounded_multiplier ℓ q y R₀ j) - (A.pl ℓ).T.toCommensurableSublatticeFamily.compact_chart_density_gluing (exists_kernel_vector_or_bounded_multiplier ℓ q y R₀ j) =
      A.local_subspace_mass ℓ S ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((q : ℝ≥0) • y)) + q * ((1 - Fin_101.eta_100 S) * (R₀ - j - y.mul_volume_ball_le_lintegral_of_circle_average)) := by
  have hν := ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((q : ℝ≥0) • y)).pt.2
  have e : exists_kernel_vector_or_bounded_multiplier ℓ q y R₀ j = (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (-(-(q * (R₀ - j - y.mul_volume_ball_le_lintegral_of_circle_average)))) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((q : ℝ≥0) • y)).pt.1 := by
    rw [Place_1.filtration_point_bound, ← matrix_pow_prod_add_single _ _ ((A.pl ℓ).T.matrix_card_le _ ((A.pl ℓ).filtration_point _).pt.2), Mri_100.residue_weight_eq_succ, exists_kernel_vector_or_bounded_multiplier]
    congr 1
    push_cast
    ring
  have compact_chart_density_gluing : (A.pl ℓ).T.toCommensurableSublatticeFamily.compact_chart_density_gluing ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((q : ℝ≥0) • y)).pt.1 = 0 := ((A.pl ℓ).filtration_projection_properties _ y).2.1
  rw [e, relative_weight_shift (A.prime_congruence_1 ℓ S).1 hν, chart_density_shift _ hν, compact_chart_density_gluing, (A.prime_congruence_1 ℓ S).2, local_subspace_mass, Fintype.card_unit]
  push_cast
  ring

theorem scalar_image_le_local_lattice (hy : A.type_a_weight_parity_condition y) (hu : u ≠ 0) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) {i j : ℕ} {w : ℤ} (hw : u ^ (i - j) ∣ w) :
    (A.disjoint_average_norm_dist_bounds ℓ (y.step (R₀ - i))).map (w • (1 : Matrix Unit Unit ℤ)) ≤ exists_kernel_vector_or_bounded_multiplier ℓ (padicValInt ℓ u) y R₀ j := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  set q := padicValInt ℓ u with hq
  have hq₀ : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 fun h => by
    simp [hq, padicValInt.eq_zero_iff, ℓ.2.ne_one, hu, hℓ] at h
  have hC := (A.prime_congruence_1 ℓ (y.step (R₀ - i))).1.1
  obtain ⟨w, rfl⟩ := hw
  have val : padicValInt ℓ (u ^ (i - j)) = (i - j) * q := by
    rw [padicValInt, Int.natAbs_pow, padicValNat.pow, hq, padicValInt]
  have h₂ : (q : ℝ) * (R₀ - j) + -(q * (R₀ - i)) ≤ ((i - j) * q : ℕ) := by
    have : (i : ℝ) ≤ (i - j : ℕ) + j := by exact_mod_cast le_tsub_add
    have := mul_le_mul_of_nonneg_left this q.cast_nonneg
    push_cast
    linarith
  have h₃ := ((A.pl ℓ).finite_range_condition _ (hy.smul q).1).1 ⟨q * (R₀ - i), rfl⟩
  simp only [Mri_100.smul_step_bounds hq₀, NNReal.coe_natCast, ← A.pointwise_eq] at h₃
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hq₀)] at h₃
  rw [mul_comm, mul_smul]
  refine (map_smul_le _ _ _).trans (le_trans ?_
    ((transform_le_transform_iff _ ((A.pl ℓ).T.iterate_mem_ratio_closure _ _ hC) ((A.pl ℓ).T.matrix_card_le _ ((A.pl ℓ).filtration_point _).pt.2)).2 h₃))
  rw [← matrix_pow_prod_add_single _ _ hC, A.exists_monic_annihilator_of_commute ℓ _ hC _ (pow_ne_zero _ hu), val]
  exact span_power_bound_antitone_1 h₂ hC

theorem coordinate_mem_of_mem_sum {ι : Type} [Fintype ι] {U : ι → A.M.Sub Unit} {x} (hx : x ∈ (A.disjoint_average_norm_dist_bounds ℓ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)).1) (j : ι) :
    (fun _ : Unit => x j) ∈ (A.disjoint_average_norm_dist_bounds ℓ (U j)).1 := by
  rw [projection_matrix_bound] at hx
  exact mem_reindex_comap_iff.1 (mem_finset_inf_iff.1 hx j (Finset.mem_univ j))

theorem symmetric_power_image_bound {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    A.disjoint_average_norm_dist_bounds ℓ (prime_ideal_extension_step (cast_int_matrix ℚ g) y R₀ e) = (A.disjoint_average_norm_dist_bounds ℓ (exists_nonzero_coeff_expansion y R₀ e)).map (weighted_atlas_transform.symmetric_power_matrix g e) := by
  have split : weighted_atlas_transform.symmetric_power_matrix g.adjugate e * weighted_atlas_transform.symmetric_power_matrix g e = 1 := by
    rw [← weighted_atlas_transform.symmetric_power_matrix_mul, mul_adjugate, hg, one_smul, weighted_atlas_transform.symmetric_power_matrix_one]
  rw [← map_split_matrix_image ℓ split, prime_ideal_extension_step]
  exact congrArg (fun t => A.disjoint_average_norm_dist_bounds ℓ (int_102.Sub.map t _)) (weighted_atlas_transform.map_symmetric_power_matrix (Int.castRingHom ℚ) g e).symm

variable (d : SubspaceDegree A) {Γ : A.M.Sub (Fin e)} {g : Matrix (Fin 2) (Fin 2) ℤ} {r : Matrix (Fin (2 * R₁)) (Fin e) ℤ}
include d

theorem generated_lattice_auxiliary_space (hΓ : A.GeneratedSublattice Γ) (hy : A.type_a_weight_parity_condition y) (hz : A.type_a_weight_parity_condition z) (hR : weighted_atlas_transform.is_bounded_integral_filtration z R₁) (hg : g.det = 1)
    (le : Γ ≤ prime_ideal_extension_step (cast_int_matrix ℚ g) y R₀ e)
    (top : prime_degree_bounds_map_cast_int_matrix (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (is_big_o_finset_sum Γ (weighted_atlas_transform.exists_common_integral_basis z R₁)) = ⊤)
    (hu : u ≠ 0) (dvd : ∀ j i, u ^ (i.1 - j.1) ∣ (r * weighted_atlas_transform.symmetric_power_matrix g e) j i) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) :
    (A.pl ℓ).b z ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ u : ℝ≥0) • y)) +
        padicValInt ℓ u * ∑ j, prime_coordinate_weight_1 z R₁ j * (R₀ - j - y.mul_volume_ball_le_lintegral_of_circle_average) ≤
      A.prime_subspace_weight ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (is_big_o_finset_sum Γ (weighted_atlas_transform.exists_common_integral_basis z R₁)) := by
  have fin := prime_bound_sum_ne_top ℓ (d.summable (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) _
    (generated_sublattice_combine hΓ (generated_sublattice_product fun j : Fin (2 * R₁) => hz.2 (R₁ - j))))
  have image : (A.disjoint_average_norm_dist_bounds ℓ Γ).map r ≤ (A.disjoint_average_norm_dist_bounds ℓ (exists_nonzero_coeff_expansion y R₀ e)).map (r * weighted_atlas_transform.symmetric_power_matrix g e) := by
    rw [← int_102.Sub.ring_map_comp_compatible, ← symmetric_power_image_bound ℓ hg]
    exact map_monomial_1 r ((A.disjoint_average_norm_dist_bounds ℓ).mono le)
  have coords := (A.pl ℓ).T.sum_relative_measures_le_product (A.pl ℓ).T.o
    (fun j : Fin (2 * R₁) => exists_kernel_vector_or_bounded_multiplier ℓ (padicValInt ℓ u) y R₀ j ⊔ A.disjoint_average_norm_dist_bounds ℓ (z.step (R₁ - j)))
    (X := (A.disjoint_average_norm_dist_bounds ℓ Γ).map r ⊔ A.disjoint_average_norm_dist_bounds ℓ (weighted_atlas_transform.exists_common_integral_basis z R₁)) fun x hx j => by
      obtain ⟨f, hf, s, hs, rfl⟩ := mem_adjoin_inv_iff_mul_pow_mem.1 hx
      obtain ⟨c, hc, rfl⟩ := image hf
      exact mem_adjoin_inv_iff_mul_pow_mem.2 ⟨_, matrix_action_mem_of_maps_le j (coordinate_mem_of_mem_sum ℓ hc) fun i => scalar_image_le_local_lattice ℓ hy hu hℓ (dvd j i), _,
        coordinate_mem_of_mem_sum ℓ hs j, rfl⟩
  have tau : A.local_matrix_error ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (is_big_o_finset_sum Γ (weighted_atlas_transform.exists_common_integral_basis z R₁)) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow _) ((A.disjoint_average_norm_dist_bounds ℓ Γ).map r ⊔ A.disjoint_average_norm_dist_bounds ℓ (weighted_atlas_transform.exists_common_integral_basis z R₁)) := by
    rw [local_matrix_error, show int_102.Sub.map _ _ = _ from top, image_top_eq_power, A.prime_comparison_eq, map_sum_index_from_cols, int_102.Sub.map_one_1]
  rw [← tau] at coords
  rw [local_mass_eq_sum_steps ℓ hR _ ((A.pl ℓ).filtration_projection_properties _ y).2.1, sum_int_ioc_eq_sum_range_reverse R₁ fun a => A.local_subspace_mass ℓ (z.step a) _, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine le_trans ?_ (ENNReal.toReal_mono fin coords)
  rw [ENNReal.toReal_sum fun j hj => ne_top_of_le_ne_top fin
    ((Finset.single_le_sum (fun _ _ => zero_le) hj).trans coords)]
  exact Finset.sum_le_sum fun j _ => (scaled_subobject_weight_bound ℓ _ j _).ge.trans
    (weight_difference_le_relative_measure (A.prime_congruence_1 ℓ _).1 (lattice_embedding_mem_local_family ℓ _ _))

theorem generated_lattice_block_estimate (hΓ : A.GeneratedSublattice Γ) (hy : A.type_a_weight_parity_condition y) (hz : A.type_a_weight_parity_condition z) (hR : weighted_atlas_transform.is_bounded_integral_filtration z R₁) (hg : g.det = 1)
    (le : Γ ≤ prime_ideal_extension_step (cast_int_matrix ℚ g) y R₀ e)
    (top : prime_degree_bounds_map_cast_int_matrix (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (is_big_o_finset_sum Γ (weighted_atlas_transform.exists_common_integral_basis z R₁)) = ⊤)
    {u : ℕ} (hu : u ≠ 0) (dvd : ∀ j i, (u : ℤ) ^ (i.1 - j.1) ∣ (r * weighted_atlas_transform.symmetric_power_matrix g e) j i) :
    A.local_exponent_sum_sub_correction u z y + Real.log u * ∑ j, prime_coordinate_weight_1 z R₁ j * (R₀ - j - y.mul_volume_ball_le_lintegral_of_circle_average) ≤ ∑ ℓ ∈ finite_place_sum_bound u, Real.log ℓ *
      A.prime_subspace_weight ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (is_big_o_finset_sum Γ (weighted_atlas_transform.exists_common_integral_basis z R₁)) := by
  rw [interval_endpoint_difference_bound hu, ← sum_log_prime_mul_valuation_eq_log hu, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [prime_shift_pairing, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (generated_lattice_auxiliary_space ℓ d hΓ hy hz hR hg le top (Int.natCast_ne_zero.2 hu) dvd
    (Int.natCast_dvd_natCast.2 ((mem_bad_places_iff hu).1 hℓ))) (Real.log_natCast_nonneg _)

end IntegralMatrices
end Ari_102
