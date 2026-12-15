module
public import P.IntegralSubalgebraOfInjectiveMap_M85505
public import P.IntegralOverWeightAdjoin_M07867

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 IntegralSpecialization

attribute [local instance] ProjectiveImageCriterion.polynomial_algebra_structure ProjectiveImageCriterion.rational_function_algebra_structure

theorem exists_compatible_extensions_to_alg_closure : field_extension_type_of_theta_locus := by
  intro h_loc_5358 hCS G G' blo_104 hS h_le_5382 h_loc_13705 E g ι _ w hw
  have hG : Num_100 G := blo_104.1
  have hA : Pol_100.integral_subfield_condition_1 G := hS.1.1
  have hR : Pol_100.is_adapted_family G := hS.1.2.1
  have hQ : Pol_100.Quot G := hS.1.2.2.2.2.1
  obtain ⟨M⟩ := h_le_5382 E g ι w hw
  have h1 : G g ≤ G^[1] g := le_rfl
  have h_loc_21473 : 1000 ≤ G^[2] g := hG.thousand_le_majorant g
  have h2 : 2 * G g + 1 ≤ G^[3] g := by
    have := hG.lev_100 (hG.lev_100 h1 h1) (le_trans (by norm_num) h_loc_21473 : 1 ≤ G^[2] g)
    rw [two_mul]; exact this
  have h_loc_9582 : 8 * G g ^ 2 ≤ G^[3] g := by
    have hsq : G g ^ 2 ≤ G^[2] g := by rw [sq]; exact hG.mat_101 h1 h1
    exact hG.mat_101 (le_trans (by norm_num) h_loc_21473 : 8 ≤ G^[2] g) hsq
  have hdim : M.dim ≤ G^[6] g := M.size.1.trans (hG.up h1 (by norm_num))
  have exists_weighted_homogeneous_monic_relation : M.minimal.natDegree ≤ G^[6] g := M.size.2.2.2.2.2.1.1.trans (hG.up h1 (by norm_num))
  have hsize : G (2 * G g + 1) ≤ G^[6] g := hG.up (hG.apply_le_iterate_succ h2) (by norm_num)
  have hdisc : ∀ k, Bounded_1 (G^[k] (G^[6] g)) M.scaled_ball_mean_le_integral := fun k =>
    bounded_of_lift ((hG.up h_loc_9582 (by norm_num)).trans (hG.le_iterate_of_growth k _)) M.order_scale_bounded
  have h_ne_zero_248 : map (algebraMap ℤ ℚ) M.scaled_ball_mean_le_integral ≠ 0 := fun h =>
    M.aeval_ne_zero_of_invariant_specialization (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h, map_zero]))
  have exists_square_parameter_configuration : ∀ k (O O' : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)), M.generated_subalgebra_condition (G^[k] (G^[6] g)) O →
      M.order ≤ O → (O' : Set (gen w)) = root_relation_subgroup (denominator_submodule O (map (algebraMap ℤ ℚ) M.scaled_ball_mean_le_integral)) →
      M.generated_subalgebra_condition (G^[k + 1] (G^[6] g)) O' := fun k O O' hP h_loc_11990 h_loc_12522 => by
    rw [Function.iterate_succ_apply']; exact M.integral_model_valuation_condition G h_loc_13705 (hdisc k) hP h_loc_11990 h_loc_12522
  have hchain : ∃ j ≤ M.generic_power_basis.dim * (map (algebraMap ℤ ℚ) M.scaled_ball_mean_le_integral).totalDegree,
      ∃ O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w), M.generated_subalgebra_condition (G^[j] (G^[6] g)) O ∧ M.order ≤ O ∧
        (Subalgebra.toSubmodule O).FG ∧ ∀ x : gen w, IsIntegral (MvPolynomial (Fin M.dim) ℚ) x → x ∈ O :=
    integral_subalgebra_of_injective_map h_loc_5358 hCS G M.generated_subalgebra_condition (G^[6] g) M.generic_power_basis.dim M.generic_power_basis.basis
      (map (algebraMap ℤ ℚ) M.scaled_ball_mean_le_integral) M.order M.polynomial_algebra_map_injective M.linear_independent_of_fin_independent M.order_eq_span_power_basis h_ne_zero_248
      (fun _ hx => M.scaled_integral_mem_order hx) M.order_submodule_integral (M.model_order_polynomial_bound G hR hdim exists_weighted_homogeneous_monic_relation hsize) exists_square_parameter_configuration
  obtain ⟨j, hj, O, ⟨z, hz, extended_function_family⟩, -, hfg, szp_100⟩ := hchain
  have h_le_535 : j + 8 ≤ G^[99] g := by
    have h_le_6221 : (map (algebraMap ℤ ℚ) M.scaled_ball_mean_le_integral).totalDegree ≤ 8 * G g ^ 2 := M.mapped_polynomial_total_degree_bound
    have hpd : M.generic_power_basis.dim ≤ G g := by rw [M.power_basis_dim_eq_nat_degree]; exact M.size.2.2.2.2.2.1.1
    have hj' : j ≤ G g * (8 * G g ^ 2) := hj.trans (Nat.mul_le_mul hpd h_le_6221)
    have height_bound_prod : G g * (8 * G g ^ 2) ≤ G^[4] g := hG.mat_101 (hG.up h1 (by norm_num)) h_loc_9582
    have h_loc_20698 : 8 ≤ G^[4] g := hG.up (le_trans (by norm_num) h_loc_21473 : 8 ≤ G^[2] g) (by norm_num)
    exact (hG.lev_100 (hj'.trans height_bound_prod) h_loc_20698).trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
  have h_le_4222 : G^[j + 8] g ≤ G' g := by
    have := blo_104.2 g
    rw [Function.iterate_one] at this
    exact (hG.iterate_le_size_add_mul h_le_535 le_rfl).trans this
  have h_le_2117 : G^[j] (G^[6] g) = G^[j + 6] g := (Function.iterate_add_apply G j 6 g).symm
  have h_le_5658 : G (G (G^[j] (G^[6] g))) = G^[j + 8] g := by
    rw [h_le_2117, ← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G]
  have h_le_8078 : G^[j] (G^[6] g) ≤ G' g := by
    rw [h_le_2117]; exact (hG.iterate_le_size_add_mul (by omega) le_rfl).trans h_le_4222
  have h_lt_203 : 0 < G^[j] (G^[6] g) :=
    lt_of_lt_of_le (Nat.zero_lt_of_lt (hG.weight_lt_of_boundary_bound g)) ((hG.up h1 (by norm_num)).trans (hG.le_iterate_of_growth j _))
  have h_le_472 : g ≤ G^[j] (G^[6] g) := (hG.le_iterate_of_growth 6 g).trans (hG.le_iterate_of_growth j _)
  let valuation_subring_coordinate_criterion : Fin (G' g) → E.K := fun i => (z ⟨i % G^[j] (G^[6] g), Nat.mod_lt _ h_lt_203⟩ : E.K)
  have hmem : ∀ k, z k ∈ O := fun k => by
    have : z k ∈ Subalgebra.toSubmodule O := hz ▸ Submodule.subset_span ⟨k, rfl⟩
    exact this
  have log_height_le_of_size_bound : ∀ k, Alg_102 (G' g) E.y (z k : E.K) := fun k => by
    have h_loc_4252 : M.canonical_indexed_field.Inv_100 (G^[j] (G^[6] g)) w := ⟨extended_function_family.1, hw.2.1.trans h_le_472, fun l => alg_of_size_mono
      ((hG.iterate_le_iterate_add_1 3 h2).trans ((hG.up le_rfl (by norm_num)).trans (hG.le_iterate_of_growth j _)))
      (M.weight_size_bound G hA hG l)⟩
    have hq := hQ M.canonical_indexed_field _ ι w (z k : E.K) h_loc_4252 (extended_function_family.2.2 k) (z k).2
    have hr := (hR E (G (G^[j] (G^[6] g))) ι).1 w (z k : E.K)
      (fun l => alg_of_size_mono (h_le_472.trans (hG.weight_lt_of_boundary_bound _).le) (hw.2.2 l)) hq
    rw [h_le_5658] at hr
    exact alg_of_size_mono h_le_4222 hr
  refine ⟨valuation_subring_coordinate_criterion, ⟨hw.1.trans (h_le_472.trans h_le_8078), (Fintype.card_fin _).le, fun i => log_height_le_of_size_bound _⟩, fun i => ⟨(z _).2, ?_⟩, ?_⟩
  · exact M.integral_over_generator_adjoin (M.integral_over_weight_adjoin (IsIntegral.of_mem_of_fg O hfg _ (hmem _)))
  · intro x hxw hx
    let xl : gen w := ⟨x, hxw⟩
    have h_loc_13692 : xl ∈ Subalgebra.toSubmodule O := szp_100 xl (M.integral_of_multiindex_weight (M.integral_over_weight_adjoin_1 hx))
    rw [hz] at h_loc_13692
    have h_mem_2034 : x ∈ (Submodule.span (rat_adjoin_range M.multiindex_weight) (Set.range fun k => (z k : E.K)) : Set E.K) := by
      rw [M.span_image_description z]; exact ⟨xl, h_loc_13692, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h_mem_2034
    rw [← hc]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hk : (k : ℕ) < G' g := lt_of_lt_of_le k.2 h_le_8078
    have hzf : valuation_subring_coordinate_criterion ⟨k, hk⟩ = (z k : E.K) := by simp only [valuation_subring_coordinate_criterion, Nat.mod_eq_of_lt k.2]
    have aeval_smul_of_homogeneous_2 : c k • (z k : E.K) = (Subalgebra.inclusion M.adjoin_multiindex_weight_le (c k)) • valuation_subring_coordinate_criterion ⟨k, hk⟩ := by
      rw [hzf]; rfl
    rw [aeval_smul_of_homogeneous_2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end w_arith.number_field_absolute_value_condition_33
