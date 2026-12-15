import P.IntegralFiltrationAtInfty_M29951
import P.FiltrationSumProjection_M65838
import P.AevalPreservesCongruence_M34102
import P.ExistsCommonExceptionalInteger_M13400
import P.ExistsIterateStablePrimeSubset_M55892
import P.LocalizedIndicatorWeightSubEq_M07097
import P.DistNormalizeLeOfZero_M88122

section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace padic_tuple_weight_lower_bound

variable (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k)

theorem masked_coefficient_bot (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.local_subspace_mass ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [PrimeLocalModels.local_subspace_mass, A.B.pointwise_eq, (A.exi_101 ℓ).local_image_bot, Closed_1.measure_bot_eq_zero n.pt.2]

theorem top_coeff_eq_zero_of_density_eq_zero (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.exi_101 ℓ).compact_chart_density_gluing n = 0) :
    A.B.local_subspace_mass ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed_1.measure_pow_eq_card_mul (ι := Unit) n.pt.2
  rw [Closed_1.pow_unit_1] at top
  rw [PrimeLocalModels.local_subspace_mass, A.B.pointwise_eq, (A.exi_101 ℓ).image_top_eq_power, top]
  exact mul_eq_zero_of_right _ hn

theorem local_mass_eq_sum_steps (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : is_bounded_integral_filtration y R) {n : A.X ℓ}
    (hn : (A.exi_101 ℓ).compact_chart_density_gluing n = 0) :
    (A.exi_101 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.local_subspace_mass ℓ (y.step i) n := by
  rw [(A.exi_101 ℓ).coefficient_eq_step_integral y ((scale_radius_one_iff.2 hy).finite_range_of_map_mem_finset one_pos) n hn]
  simp only [← A.B.pointwise_eq]
  exact hy.integral_step_eq_sum_1 (fun S => A.B.local_subspace_mass ℓ S n) (masked_coefficient_bot A ℓ n) (top_coeff_eq_zero_of_density_eq_zero A ℓ hn)

theorem eval_matrix_eq_binary_row (u : ℤ) (e : ℕ) : cast_int_matrix A.F (PolynomialMatrixMethods.ev u e) = binary_monomial_row ((u : A.F), 1) e := by
  ext r i
  simp [binary_monomial_row]

theorem sum_reindex_successor (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) E.arithmetic_compatibility_of_three_comparisons, f (E.exists_common_coordinate_indexing i) =
    ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.arithmetic_compatibility_of_three_comparisons - i).toNat) (fun e => E.arithmetic_compatibility_of_three_comparisons - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data_1.exists_common_coordinate_indexing, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem sum_local_contributions_eq : ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), E.lie_representation_of_adjoint_generation (e + 1) = E.arithmetic_compatibility_of_three_comparisons + ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average := by
  have fil_101 := E.weighted_sum_bound_2 0
  have zero : Fin_101.eta_100 (E.map_111 0) = 0 := by rw [int_102.Sub.sub_eq_of_is_empty (E.map_111 0) ⊥, Fin_101.bottom_weight_eq_zero]
  rw [zero_add (2 * E.arithmetic_compatibility_of_three_comparisons)] at fil_101
  refine (Finset.sum_range_sub (fun e => Fin_101.eta_100 (E.map_111 e)) _).trans ?_
  rw [zero, fil_101, A.paired_integrals_eq_diagonal, Finset.sum_add_distrib]
  simp [Data_1.arithmetic_compatibility_of_three_comparisons, add_comm]

theorem matrix_action_weight_zero_level (z : A.M.F) (R : ℕ) : (E.model_at_level 0).matrix_action_weight 1 z R = 0 := by
  have e : E.model_at_level 0 = SaturatedSiegelFamilyData.const ⊥ := SaturatedSiegelFamilyData.ext
      (funext fun e' => (E.filtered_piece_zero_eq_bot e').trans (SaturatedSiegelFamilyData.const_bot_apply e').symm)
  rw [e, SaturatedSiegelFamilyData.matrix_action_weight, SaturatedSiegelFamilyData.glue_const _ (by simp), SaturatedSiegelFamilyData.const_rank_eq, submodule_sum_bot, bot_inf_eq, Fin_101.bottom_weight_eq_zero,
      Fin_101.bottom_weight_eq_zero,
    mul_zero, sub_zero]

theorem matrix_action_weight_eq_projection {z : A.M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) {e : ℕ} (he : 2 * E.arithmetic_compatibility_of_three_comparisons < e) :
    (E.model_at_level e).matrix_action_weight 1 z R = z.mul_volume_ball_le_lintegral_of_circle_average := by
  have top : E.model_at_level e = SaturatedSiegelFamilyData.const ⊤ := SaturatedSiegelFamilyData.ext
      (funext fun e' => (E.degree_map_eq_top he e').trans (SaturatedSiegelFamilyData.const_top_apply e').symm)
  rw [top, SaturatedSiegelFamilyData.matrix_action_weight, SaturatedSiegelFamilyData.glue_const _ (by simp), SaturatedSiegelFamilyData.const_rank_eq, product_top_eq_top, top_inf_eq, exists_common_integral_basis, rank_direct_sum_eq_sum,
    Fin.sum_univ_eq_sum_range fun i => Fin_101.eta_100 (z.step (R - i)), ← hz.projection_coloring_eq, Fin_101.paired_integrals_eq_diagonal,
        add_sub_cancel_right]

theorem matrix_action_weight_error_bound {z : A.M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) : (E.h A.paired_integrals_eq_diagonal).matrix_action_weight 1 z R =
    ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (E.model_at_level (e + 1)).matrix_action_weight 1 z R - E.arithmetic_compatibility_of_three_comparisons * z.mul_volume_ball_le_lintegral_of_circle_average := by
  have ae : (fun a : ℝ => (E.model_at_level (E.exists_common_coordinate_indexing a)).matrix_action_weight 1 z R - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0) =ᵐ[volume]
      fun a => (E.model_at_level (E.exists_common_coordinate_indexing a)).matrix_action_weight 1 z R - if a ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) E.arithmetic_compatibility_of_three_comparisons, (if (i : ℝ) ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0) =
      E.arithmetic_compatibility_of_three_comparisons * z.mul_volume_ball_le_lintegral_of_circle_average := by
    have : (Finset.Ioc (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) E.arithmetic_compatibility_of_three_comparisons).filter (fun i : ℤ => (i : ℝ) ≤ 0) =
        Finset.Ioc (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [integral_step_eq_sum one_pos (r := E.arithmetic_compatibility_of_three_comparisons) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, sum_reindex_successor A E fun e => (E.model_at_level e).matrix_action_weight 1 z R]
  · simp only [div_one, one_mul, Data_1.exists_common_coordinate_indexing, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.arithmetic_compatibility_of_three_comparisons : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [matrix_action_weight_eq_projection A E hz (by rw [Data_1.exists_common_coordinate_indexing]; omega), ite_eq_left (ha.trans (by simp)),
        sub_self]
  · have : (E.arithmetic_compatibility_of_three_comparisons : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.exists_common_coordinate_indexing a = 0 by rw [Data_1.exists_common_coordinate_indexing]; omega, matrix_action_weight_zero_level,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

end padic_tuple_weight_lower_bound

open padic_tuple_weight_lower_bound in
theorem prime_distribution_of_splitting (h : number_field_prime_splitting_condition) : padic_tuple_weight_lower_bound := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have scaled_pair_sum := E.integral_filtration_at_infty hoff.1
  rw [E.fiber_value_eq_of_criterion hoff] at scaled_pair_sum
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [local_mass_eq_sum_steps A ℓ scaled_pair_sum ((A.exi_101 ℓ).filtration_projection_properties _ 0).2.1]
  simp only [E.step_eq_map_binary_monomial hoff, ← eval_matrix_eq_binary_row]
  rw [sum_reindex_successor A E fun e => A.B.local_subspace_mass ℓ ((E.map_111 e).map (cast_int_matrix A.F (PolynomialMatrixMethods.ev u e))) _,
      matrix_action_weight_error_bound A E hz, local_tuple_weight]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum,
    sum_local_contributions_eq A E]
  ring

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.weighted_atlas_transform MetricCone Ari_102.int_102.Sub w_arith.AllDegreesForm_1

theorem finite_matrix_measure_bound : number_field_prime_condition_3 := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) A.F := !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, Matrix.det_fin_two]
  have pt : matrix_coordinate_pair g = (s, 1) := by simp [hg, matrix_coordinate_pair]
  have idx : E.exists_common_coordinate_indexing ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) = j + 1 := by
    rw [Data_1.exists_common_coordinate_indexing, show ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j : ℝ) =
        ((E.arithmetic_compatibility_of_three_comparisons - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have exists_glued_residue_data := NumberFieldGenerationBounds.matrix_coordinate_exceptional_fiber E.toData_1 hk det (pt ▸ hs) ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) (j + 1)
  rw [pt, E.fiber_value_eq_of_criterion hs, show E.exi_107.step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) =
      E.model_at_level (j + 1) from congrArg E.model_at_level idx] at exists_glued_residue_data
  have one : trunc A.F (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.map_111 (j + 1)).exi_108 (symmetric_power_matrix g (j + 1)) ≤ (E.model_at_level (j + 1)).exists_glued_residue_data g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, int_102.Sub.map_one_1]; exact monotone_setoid_comap _ (E.degree_piece_le_of_le le_rfl))
  have unit := (det_symmetric_power_ne_zero det (j + 1)).isUnit
  have back : E.map_111 (j + 1) = ((E.map_111 (j + 1)).exi_108 (symmetric_power_matrix g (j + 1))).map
      (symmetric_power_matrix g (j + 1)) := by
    rw [map_eq_comap_of_inverse_2 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), matrix_pullback_comp,
      Matrix.mul_nonsing_inv _ unit, comap_valuation_eq_one_iff_3]
  refine back.le.trans (map_monomial_1 _ ((low.trans exists_glued_residue_data).trans (submodule_family_sum_mono fun i => Mri_100.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace has_density_bound

theorem singleton_matrix_mul {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]

theorem singleton_matrix_mul_1 {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ :
        Unit => b := by
  ext x y
  simp [Matrix.mul_apply]

theorem initial_term_expansion {R : Type} [CommRing R] (a : R) (e : ℕ) :
    weighted_atlas_transform.binary_monomial_row (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • weighted_atlas_transform.exists_geometric_bound_of_generators R e i := by
  ext x c
  simp [weighted_atlas_transform.binary_monomial_row, weighted_atlas_transform.exists_geometric_bound_of_generators, Matrix.sum_apply, Fin.val_inj]

theorem map_weighted_sum_le {K : Type} [Field K] {M : Fin_101.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit)
    (i : Fin e) :
    (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum V).map (weighted_atlas_transform.exists_geometric_bound_of_generators K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (weighted_atlas_transform.mem_coordinate_product_iff V x).1 hx i
  convert hx' using 1
  funext k
  simp [binary_map_apply_eq_sum, weighted_atlas_transform.exists_geometric_bound_of_generators, Fin.val_inj]

variable (A : MaskedCoefficientBounds) (ℓ : Nat.Primes)

theorem prime_operator_mono {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.Pol_101) {S S' : (A.exi_101 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

theorem average_operator_le {ι : Type} [Fintype ι] (t : Matrix Unit ι A.Pol_101) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.disjoint_average_norm_dist_bounds ℓ S) ≤ (A.exi_101 ℓ).T.o := by
  refine (A.B.matrix_bound ℓ t S).trans ?_
  rw [← (A.exi_101 ℓ).image_top_eq_power, ← A.B.pointwise_eq]
  exact (A.B.disjoint_average_norm_dist_bounds ℓ).mono le_top

theorem map_scalar_matrix_le_1 (a : A.Pol_101) (V : A.M.Sub Unit) :
    V.map (integer_matrix_to_field (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arithmeticAction_1 A.M.W (integer_matrix_to_field (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [binary_map_apply_eq_sum]
  rw [e]
  exact V.1.smul_mem _ hx

end has_density_bound

open has_density_bound in
theorem density_bound_of_finite_condition : ∀ (h : number_field_prime_condition_3), has_density_bound := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i =>
      (E.exi_113 ((s : A.F), 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.disjoint_average_norm_dist_bounds ℓ ((E.exi_113 ((s : A.F), 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - G * k)) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.exi_101 ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.Pol_101 := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.Pol_101 :=
      fun i => weighted_atlas_transform.exists_geometric_bound_of_generators A.Pol_101 (j + 1) i * weighted_atlas_transform.symmetric_power_matrix g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.disjoint_average_norm_dist_bounds ℓ (E.map_111 (j + 1))) ≤ A.B.disjoint_average_norm_dist_bounds ℓ (V i) := by
    intro i
    refine (A.B.matrix_bound ℓ _ _).trans ((A.B.disjoint_average_norm_dist_bounds ℓ).mono ((int_102.Sub.map_monomial_1 _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map
        (algebraMap A.Pol_101 A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (weighted_atlas_transform.exists_geometric_bound_of_generators A.Pol_101 (j + 1) i).map (algebraMap A.Pol_101 A.F) = weighted_atlas_transform.exists_geometric_bound_of_generators A.F (j + 1) i := by
      ext x c
      simp [weighted_atlas_transform.exists_geometric_bound_of_generators, apply_ite (algebraMap A.Pol_101 A.F)]
    have ht : integer_matrix_to_field (C i) * weighted_atlas_transform.symmetric_power_matrix !![1, -(s : A.F); 0, 1] (j + 1) =
        weighted_atlas_transform.exists_geometric_bound_of_generators A.F (j + 1) i := by
      rw [integer_matrix_to_field, Matrix.map_mul, hc, weighted_atlas_transform.map_symmetric_power_matrix, Matrix.mul_assoc, ← weighted_atlas_transform.symmetric_power_matrix_mul, hg,
          weighted_atlas_transform.symmetric_power_matrix_one,
        Matrix.mul_one]
    rw [int_102.Sub.ring_map_comp_compatible, ht]
    exact map_weighted_sum_le _ i
  have exi_115 : cast_int_matrix A.Pol_101 (PolynomialMatrixMethods.ev 0 (j + 1)) =
      ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : weighted_atlas_transform.symmetric_power_matrix !![1, -s; 0, 1] (j + 1) * weighted_atlas_transform.symmetric_power_matrix g (j + 1) = 1 := by
      rw [← weighted_atlas_transform.symmetric_power_matrix_mul]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, weighted_atlas_transform.symmetric_power_matrix_one]
    have h0 : cast_int_matrix A.Pol_101 (PolynomialMatrixMethods.ev 0 (j + 1)) = weighted_atlas_transform.binary_monomial_row ((0 : A.Pol_101), 1) (j + 1) := by
      simpa [cast_int_matrix] using weighted_atlas_transform.map_binary_monomial_row (Int.castRingHom A.Pol_101) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc cast_int_matrix A.Pol_101 (PolynomialMatrixMethods.ev 0 (j + 1))
        = weighted_atlas_transform.binary_monomial_row ((0 : A.Pol_101), 1) (j + 1) * weighted_atlas_transform.symmetric_power_matrix !![1, -s; 0, 1] (j + 1) * weighted_atlas_transform.symmetric_power_matrix g
            (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = weighted_atlas_transform.binary_monomial_row (-s, 1) (j + 1) * weighted_atlas_transform.symmetric_power_matrix g (j + 1) := by
          rw [weighted_atlas_transform.binary_monomial_row_mul_symmetric_power]
          simp
      _ = _ := by
          rw [initial_term_expansion, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, singleton_matrix_mul]
  have key : (A.B.disjoint_average_norm_dist_bounds ℓ (E.map_111 (j + 1))).map (PolynomialMatrixMethods.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.matrix_identity_at_prime, exi_115]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.disjoint_average_norm_dist_bounds ℓ (E.map_111 (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.Pol_101))
          (o := Fin (j + 1)),
        A.B.op_mul]
      exact le_sup_of_le_right (prime_operator_mono A ℓ _ (average_operator_le A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((prime_operator_mono A ℓ _ (coef i)).trans ((A.B.matrix_bound ℓ _ _).trans
        ((A.B.disjoint_average_norm_dist_bounds ℓ).mono ((map_scalar_matrix_le_1 A _ _).trans (Mri_100.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, singleton_matrix_mul_1, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (prime_operator_mono A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact average_operator_le A ℓ _ _
  have e0 : (E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) =
      (E.map_111 (j + 1)).map (cast_int_matrix A.F (PolynomialMatrixMethods.ev 0 (j + 1))) := by
    rw [PrimeMatrixMethods.filtration_map_binary_row E.toData_1 h₀ j]
    congr 1
    simpa [cast_int_matrix] using (weighted_atlas_transform.map_binary_monomial_row (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  calc (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ ((E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j))) Y
      ≤ (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ ((E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)))
          ((A.B.disjoint_average_norm_dist_bounds ℓ (E.map_111 (j + 1))).map (PolynomialMatrixMethods.ev 0 (j + 1))) +
        (A.exi_101 ℓ).T.rel ((A.B.disjoint_average_norm_dist_bounds ℓ (E.map_111 (j + 1))).map (PolynomialMatrixMethods.ev 0 (j + 1))) Y :=
        RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _
    _ = A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (j + 1)) (E.map_111 (j + 1)) := by
        rw [(A.exi_101 ℓ).T.ree_100 key, add_zero, e0]
        rfl

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace NumberFieldLattice_2

theorem integral_of_rational_place_bounds (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {p : A.F × A.F} (hp : E.uniform_polynomial_criterion p) :
    isi_100 (E.exi_113 p).exists_maximal_ideal_of_valuation ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), Fin_101.eta_100 (E.map_111 (e + 1)) -
        (2 * E.arithmetic_compatibility_of_three_comparisons + 1) * ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average - E.arithmetic_compatibility_of_three_comparisons *
            (E.arithmetic_compatibility_of_three_comparisons + 1) * A.M.paired_integrals_eq_diagonal - (∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average) ^ 2 := by
  have a := weighted_atlas_transform.Data_1.sum_bound_of_nonzero_pair E.toData_1 hp.1
  have b := weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 E.toData_1 hp.1
  rw [weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion E.toData_1 hp] at a b
  have hm : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
  rw [Mri_100.centered_norm_sq hm, b]
  linarith

theorem integral_of_nonzero_pairs (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {p p' : A.F × A.F} (hp : E.uniform_polynomial_criterion p)
    (hp' : E.uniform_polynomial_criterion p') :
    isi_100 (E.exi_113 p).exists_maximal_ideal_of_valuation = isi_100 (E.exi_113 p').exists_maximal_ideal_of_valuation := by
  rw [← Real.sqrt_sq (matrix_norm_nonneg (E.exi_113 p).exists_maximal_ideal_of_valuation), ← Real.sqrt_sq (matrix_norm_nonneg (E.exi_113 p').exists_maximal_ideal_of_valuation),
    integral_of_rational_place_bounds A E hp, integral_of_rational_place_bounds A E hp']

end NumberFieldLattice_2

open NumberFieldLattice_2 in
theorem prime_distribution_of_log_bound (h_loc_2605 : PrimeDistributions.prime_log_weight_bound) (h_loc_10714 : PrimeDistributions.padic_tuple_weight_lower_bound) : prime_distribution_hypothesis_1 := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_loc_4634 : C.E.arithmetic_compatibility_of_three_comparisons = k * R := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, C.range]
  have hs0 : ∀ v, (0 : A.Pol_101) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have h_loc_8574 : C.E.uniform_polynomial_criterion (0, 1) := by simpa using NumberFieldPrimeMeasures.finite_arithmetic_condition.exists_common_exceptional_integer C hs0
  have exists_uniform_representation_parameters : A.type_a_weight_parity_condition (C.E.exi_113 (0, 1)) := by
    simpa [MaskedCoefficientBounds.FixedPairDecomposition.exi_113] using NumberFieldPrimeMeasures.finite_arithmetic_condition.fin C hs0
  have polynomial_ideal_complexity_bound : weighted_atlas_transform.is_bounded_integral_filtration (C.E.exi_113 (0, 1)) (k * R) := by
    simpa [MaskedCoefficientBounds.FixedPairDecomposition.exi_113] using NumberFieldPrimeMeasures.finite_arithmetic_condition.integral_filtration_double_weight C hs0
  refine ⟨PrimeDistributions.local_tuple_weight A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg,
      fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (h_loc_2605 A C.E h_loc_8574 s).trans ?_
    have hD := A.degree_nonneg_of_rank_zero exists_uniform_representation_parameters
    have exh_100 : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [prime_counting_scale, C.scaled_pair_sum, h_loc_4634, C.bounded_weight_decomposition]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) exh_100]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have mem_sup_of_positive_height : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have finite_family_of_valuation_bound : ∀ v, (((q : ℕ) ^ m : ℕ) : A.Pol_101) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have h_loc_4530 : C.E.uniform_polynomial_criterion ((u : A.F), 1) := by simpa [hu] using NumberFieldPrimeMeasures.finite_arithmetic_condition.exists_common_exceptional_integer C finite_family_of_valuation_bound
  have e0 : C.exi_113 0 = C.E.exi_113 (0, 1) := by simp [MaskedCoefficientBounds.FixedPairDecomposition.exi_113]
  have e1 : C.exi_113 ((q : ℕ) ^ m) = C.E.exi_113 ((u : A.F), 1) := by simp [MaskedCoefficientBounds.FixedPairDecomposition.exi_113, hu]
  obtain ⟨z', finite_of_separating_valuations, polynomial_index_of_pair, -, derivation_eq_on_transcendence_basis⟩ := A.exists_scaled_filtration_approximation_1 exists_uniform_representation_parameters (weighted_atlas_transform.is_bounded_integral_filtration.exists_computable_growth_exponent polynomial_ideal_complexity_bound) ((k : ℝ≥0)⁻¹)
  have h_loc_15687 : weighted_atlas_transform.is_bounded_integral_filtration z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at polynomial_index_of_pair
  have G := h_loc_10714 A C.E q h_loc_8574 mem_sup_of_positive_height.ne' h_loc_4530 finite_of_separating_valuations h_loc_15687
  rw [hvu] at G
  push_cast at G
  have matrix_reduction_of_auxiliary_bounds := weighted_atlas_transform.matrix_reduction_of_auxiliary_bounds A.paired_integrals_eq_diagonal C.E.toData_1 hk 1 (by simp) (by simpa using h_loc_8574) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) h_loc_15687
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at matrix_reduction_of_auxiliary_bounds
  have hm : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
  have short := Mri_100.dist_normalize_le_of_zero hm z' ((k : ℝ≥0)⁻¹ • C.E.exi_113 (0, 1))
  rw [Mri_100.filtration_value_smul] at short
  have pol_105 : 0 ≤ isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation := matrix_norm_nonneg _
  have hQ : isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation ^ 2 / k - 2 * isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation ≤
      (C.E.h A.paired_integrals_eq_diagonal).matrix_action_weight 1 z' (R + 1) - z'.mul_volume_ball_le_lintegral_of_circle_average * ∑ v, (C.E.z v).mul_volume_ball_le_lintegral_of_circle_average := by
    nlinarith [matrix_reduction_of_auxiliary_bounds, mul_le_mul_of_nonneg_right (short.trans derivation_eq_on_transcendence_basis) pol_105]
  have hb : ((m : ℝ≥0) : ℝ) * ((isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k) ^ 2 - 2 *
      (isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k)) -
      2 * ((R : ℝ) + 1) * PrimeDistributions.local_tuple_weight A C.E q / k ≤
      (A.exi_101 q).b ((k : ℝ≥0)⁻¹ • C.E.exi_113 ((u : A.F), 1)) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • z')) := by
    have h := (A.exi_101 q).bound_smul (k : ℝ≥0)⁻¹ 0 (C.E.exi_113 ((u : A.F), 1)) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • z'))
    rw [Mri_100.scalar_action_zero, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * PrimeDistributions.local_tuple_weight A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h_loc_24386 : isi_100 ((k : ℝ≥0)⁻¹ • C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation = isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k := by
    rw [Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : isi_100 ((k : ℝ≥0)⁻¹ • C.E.exi_113 ((u : A.F), 1)).exists_maximal_ideal_of_valuation = isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k := by
    rw [Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul, integral_of_nonzero_pairs A C.E h_loc_4530 h_loc_8574, NNReal.coe_inv,
        NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := coprime_power_twist_height_bound.norm_le_of_filtration hm (Nat.cast_nonneg _) (scale_radius_one_iff.2 polynomial_ideal_complexity_bound)
    push_cast at h
    linarith
  have step := w_arith.E.ResidueIndices.InseparableResidueComparison.prime_weighted_distance_estimate.exists_iterate_stable_prime_subset (A.exi_101 q) _ _ z' (m : ℝ≥0) _ _ h_loc_24386 hX1 derivation_eq_on_transcendence_basis hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have combine_arithmetic_bounds : (m : ℝ) ^ 2 * (8 * (isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * PrimeDistributions.local_tuple_weight A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * PrimeDistributions.local_tuple_weight A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (isi_100 (C.E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation / k) + 4) ≤
        (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * PrimeDistributions.local_tuple_weight A C.E q / k) =
        4 * m * (R + 1) * PrimeDistributions.local_tuple_weight A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt combine_arithmetic_bounds]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction

end

end
