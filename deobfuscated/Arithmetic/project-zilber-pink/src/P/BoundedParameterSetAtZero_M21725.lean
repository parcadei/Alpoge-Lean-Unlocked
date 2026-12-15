module
public import P.RankOneModulusNeZero_M25680
public import P.NonnegativeFamilyBoundZero_M66618
public import P.CoordinateMeasureEquivariant_M18102
public import P.PolarConeSmulAdd_M19620
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ} [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair]

namespace PlaceMass

theorem bounded_parameter_set_at_zero (w : FlatUltrafilterModel L) {Γ : Type} (Z : characteristic_locus → Γ) : bou_100 Z (0 : w.W.M.F) := fun g _ => pri_109 g

theorem zero_mem_polar_cone (w : FlatUltrafilterModel L) : mem_polar_cone_1 (0 : w.W.M.F) := by
  have h0 : mem_polar_cone_1 (witt_lift_matrix_condition w.W (fun _ : characteristic_locus => ())) := mem_polar_cone_of_local ⟨∅, fun _ _ _ => rfl⟩
  have := (w.toExt.polar_cone_smul_add).2.2 0 _ h0
  rwa [MetricCone.nnreal_zero_smul] at this

theorem polar_cone_of_bounded_parameters (w : FlatUltrafilterModel L) {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) (hu : ∀ i, mem_polar_cone_1 (u i)) :
    mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => exact zero_mem_polar_cone w
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (w.toExt.polar_cone_smul_add).2.1 _ _ (hu a) ih

theorem cast_val_mod_eq {m0 add_le_pow_add_succ q : ℕ} [NeZero add_le_pow_add_succ] (hd : m0 ∣ add_le_pow_add_succ) (x : ZMod q) :
    ((x.val : ℕ) : ZMod m0) = ((((x.val : ZMod add_le_pow_add_succ)).val : ℕ) : ZMod m0) := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_mod]
  rw [Nat.mod_mod_of_dvd _ hd, ZMod.natCast_mod]

theorem split_coordinates_observable_1 {D : Type} [Fintype D] {m0 M v₁ add_le_pow_add_succ q : ℕ} [NeZero add_le_pow_add_succ] (hA : add_le_pow_add_succ = m0 * M * v₁)
    (Y : characteristic_locus → mem_of_coordinate_extension D q) :
    observable_relation (fun o => split_modular_coordinates m0 M v₁ add_le_pow_add_succ (Y o)) (fun o => reduce_coordinates add_le_pow_add_succ (Y o)) := by
  intro o o' h
  have h' : reduce_coordinates add_le_pow_add_succ (Y o) = reduce_coordinates add_le_pow_add_succ (Y o') := h
  have hd : m0 ∣ add_le_pow_add_succ := ⟨M * v₁, by rw [hA]; ring⟩
  simp only [split_modular_coordinates]
  refine Prod.ext (funext fun j => by simp only [h']) (funext fun j => ?_)
  show (((Y o j).val : ℕ) : ZMod m0) = (((Y o' j).val : ℕ) : ZMod m0)
  rw [cast_val_mod_eq (add_le_pow_add_succ := add_le_pow_add_succ) hd (Y o j), cast_val_mod_eq (add_le_pow_add_succ := add_le_pow_add_succ) hd (Y o' j)]
  exact congrArg (fun t : ZMod add_le_pow_add_succ => ((t.val : ℕ) : ZMod m0)) (congrFun h' j)

end PlaceMass

namespace PlaceIntegration_2

theorem equivariant_pair_ball_approximation (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair) {a : ℕ} (ha : 20 ≤ a) {s s₁ sU : RationalUltrascale}
    (hs : ultrascale_condition D a s) (h₁ : galois_interval_comparison s s₁) (hU : ultrascale_compatible w s sU)
    (unit_scale_pair_approx : ∀ α, w.InvariantPairApproximation s₁ 1 (add_le_pow_add_succ α) (D.g.ball_pair_weight (D.iA α) (D.is_term_binary_apply α)))
    (JB : ∀ α, w.InvariantPairApproximation s D.σ representation_mem_of_pair ((D.exists_common_period_mod_ideal α).measure_profile (D.iA α)))
    (h_arg_2516 : ∀ α, w.InvariantPairApproximation s D.σ (add_le_pow_add_succ α) ((D.exists_common_period_mod_ideal α).measure_profile (D.iA α)))
    (J : ∀ α, w.scaled_measure_family s (D.M α) (fun τ' => (conjugate_bound_family D.σ (D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)) ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)) τ').concatenate_intervals))
    (α : κ) (Y : characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair) (hY : siegel_uniformization_1 Y) :
    dist ((((unit_scale_pair_approx α).Y (fun o => reduce_coordinates (add_le_pow_add_succ α) (Y o))) ⊞₂ ((JB α).Y Y ⊞₂
        witt_lift_matrix_condition w.W (fun o => integral_coordinate_lift_1 (add_le_pow_add_succ α) (D.v' α) (Y o)))) ⊞₂ witt_lift_matrix_condition w.W (fun o => split_modular_coordinates w.m0 (D.M α) D.v₁ (add_le_pow_add_succ α) (Y o)))
      (w.coordinate_measure (J α) (fun o => change_coordinate_modulus w.m0 (D.M α) (Y o)) ⊞₂
        witt_lift_matrix_condition w.W (fun o => split_witt_coordinates w.m0 (D.M α) (D.v₁ * D.v' α) (Y o))) ≤ 50 * s.e + 50 * sU.e := by
  classical
  have := w.toExt.is_dense_of_hypotheses
  have : NeZero w.m0 := rank_one_modulus_ne_zero D
  obtain ⟨-, -, -, -, -, -, -, -, h_loc_2028⟩ := hs
  obtain ⟨h_loc_17953, h_loc_14336, h_loc_24037, h_loc_7839, h_arg_2089, h_le_5345, h_arg_6609, h_loc_18984⟩ := h₁
  obtain ⟨h_arg_2705, h_ne_zero_462, h_le_1262, hUY, hUT, h_arg_4288, -, h_le_8723, h_arg_6727, h_arg_44, h_mem_317⟩ := hU
  obtain ⟨⟨-, hW⟩, -, -, h_le_7833⟩ := h_loc_2028
  obtain ⟨-, -, h_loc_22088, h_le_6179, -⟩ := hW
  have h_loc_22210 : (100 : ℝ) ≤ s.T := s.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ s.T := by linarith
  have h_loc_6340 : w.extension_set_of_finset ≤ s.T := by
    by_cases h : w.extension_set_of_finset ≤ 1
    · linarith
    · exact (le_self_pow₀ (by linarith) (by norm_num)).trans h_le_7833
  have h_le_1699 : (1 : ℝ) ≤ D.g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_mem_2083 : s.T ≤ D.g.β * s.T := le_mul_of_one_le_left (by linarith) h_le_1699
  have polynomial_relation_iff : s.T ^ 2 ≤ (D.g.β * s.T) ^ a :=
    (pow_le_pow_right₀ pol_110 (by omega : 2 ≤ a)).trans (pow_le_pow_left₀ (by linarith) h_mem_2083 a)
  have h_le_3126 : s.T < s.lo := by nlinarith
  have hlo : 1 < s.lo := by linarith
  have hclo : w.extension_set_of_finset < s.lo := lt_of_le_of_lt h_loc_6340 h_le_3126
  have hm0 : (w.m0 : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.initial_mass_le_extension
  have hA : add_le_pow_add_succ α = w.m0 * D.M α * D.v₁ := by
    rw [D.factor_eq_prime_prod α]; simp only [RankOneComparisonData.M, RankOneComparisonData.N₀]; ring
  have hq : representation_mem_of_pair = add_le_pow_add_succ α * D.v' α := D.eq_mul_factor α
  obtain ⟨h_loc_20966, h_arg_10628, hlt⟩ := uniform_pair_iff.1 (integral_coordinate_lift_relation hA hq hY)
  obtain ⟨h_arg_2189, h_arg_7409, h_arg_12562⟩ := (uniform_pair_iff (E := fun o => change_coordinate_modulus w.m0 (D.M α) (Y o))
    (E' := exi_114 (fun o => split_modular_coordinates w.m0 (D.M α) D.v₁ (add_le_pow_add_succ α) (Y o)) (fun o => integral_coordinate_lift_1 (add_le_pow_add_succ α) (D.v' α) (Y o)))).1
    (siegel_uniformization_split_lift hA hq hY)
  obtain ⟨h_arg_12232, -, hct⟩ := uniform_pair_iff.1 h_arg_7409
  have hAN := (unit_scale_pair_approx α).toEquivariantApproximation.preserved_under_nonneg_shift _ h_loc_20966
  have hAF := (unit_scale_pair_approx α).toEquivariantApproximation.fix _ h_loc_20966
  have hBN := (h_arg_2516 α).toEquivariantApproximation.preserved_under_nonneg_shift _ h_loc_20966
  have automorphic_norm_condition_holds := (h_arg_2516 α).toEquivariantApproximation.fix _ h_loc_20966
  have h_loc_22926 := (w.toExt.polar_cone_smul_add).2.1 _ _ hAN hBN
  have h_loc_3712 := (Eqv.box (unit_scale_pair_approx α).eqv (h_arg_2516 α).eqv).exists_base_coordinates_of_galois_stable_line h_loc_20966
  have h_loc_20724 := bounded_parameter_set_of_loc (W := w.W) h_arg_10628.1
  have h_loc_24854 := bounded_parameter_set_of_loc (W := w.W) h_arg_12232.1
  have h_loc_23900 := mem_polar_cone_of_local (W := w.W) h_arg_12232.1
  have h_loc_3667 := h_loc_24854.mono (PlaceMass.split_coordinates_observable_1 hA Y)
  have h_loc_4173 := (w.toExt.polar_cone_smul_add).2.1 _ _ h_loc_22926 h_loc_23900
  have complex_linear_part_basis := (polar_cone_of_indep hlt hAN hBN h_loc_22926 hAF automorphic_norm_condition_holds (PlaceMass.bounded_parameter_set_at_zero w _) h_loc_20724).2.2
  simp only [box_zero_eq_top, zero_box_add_1] at complex_linear_part_basis
  have antilinear_part_eq := (polar_cone_of_indep hlt h_loc_22926 h_loc_23900 h_loc_4173 h_loc_3712 h_loc_3667 h_loc_20724 (PlaceMass.bounded_parameter_set_at_zero w _)).2.2
  simp only [box_zero_eq_top] at antilinear_part_eq
  have coordinate_polynomial_5 := (GaloisExtensions_1.coordinate_measure_equivariant w (J α)).exists_base_coordinates_of_galois_stable_line h_arg_2189
  have hMN : mem_polar_cone_1 (w.coordinate_measure (J α) fun o => change_coordinate_modulus w.m0 (D.M α) (Y o)) :=
    PlaceMass.polar_cone_of_bounded_parameters w _ _ fun τ' => (J α τ').toEquivariantApproximation.preserved_under_nonneg_shift _ h_arg_2189
  have h_loc_9355 := h_loc_24854.mono (fun o o' h => congrArg Prod.fst h :
    observable_relation (fun o => split_modular_coordinates w.m0 (D.M α) D.v₁ (add_le_pow_add_succ α) (Y o))
      (exi_114 (fun o => split_modular_coordinates w.m0 (D.M α) D.v₁ (add_le_pow_add_succ α) (Y o)) (fun o => integral_coordinate_lift_1 (add_le_pow_add_succ α) (D.v' α) (Y o))))
  have h_loc_15158 := h_loc_20724.mono (fun o o' h => congrArg Prod.snd h :
    observable_relation (fun o => integral_coordinate_lift_1 (add_le_pow_add_succ α) (D.v' α) (Y o))
      (exi_114 (fun o => split_modular_coordinates w.m0 (D.M α) D.v₁ (add_le_pow_add_succ α) (Y o)) (fun o => integral_coordinate_lift_1 (add_le_pow_add_succ α) (D.v' α) (Y o))))
  have aeval_tower_eq_eval_map := (polar_cone_of_indep h_arg_12562 hMN (PlaceMass.zero_mem_polar_cone w) (by rwa [box_zero_eq_top]) coordinate_polynomial_5
    (PlaceMass.bounded_parameter_set_at_zero w _) h_loc_9355 h_loc_15158).2.2
  simp only [box_zero_eq_top, zero_box_add_1] at aeval_tower_eq_eval_map
  have hk := split_lift_pair_identity (D := w.D) (m0 := w.m0) (M := D.M α) (v₁ := D.v₁) (v' := D.v' α) (q := representation_mem_of_pair) hA hq
  have key : ∀ x y : mem_of_coordinate_extension w.D representation_mem_of_pair, split_witt_coordinates w.m0 (D.M α) (D.v₁ * D.v' α) x = split_witt_coordinates w.m0 (D.M α) (D.v₁ * D.v' α) y ↔
      (split_modular_coordinates w.m0 (D.M α) D.v₁ (add_le_pow_add_succ α) x, integral_coordinate_lift_1 (add_le_pow_add_succ α) (D.v' α) x) =
        (split_modular_coordinates w.m0 (D.M α) D.v₁ (add_le_pow_add_succ α) y, integral_coordinate_lift_1 (add_le_pow_add_succ α) (D.v' α) y) := fun x y =>
    Setoid.ext_iff.mp hk x y
  have hPR : observable_relation (exi_114 (fun o => split_modular_coordinates w.m0 (D.M α) D.v₁ (add_le_pow_add_succ α) (Y o)) (fun o => integral_coordinate_lift_1 (add_le_pow_add_succ α) (D.v' α) (Y o)))
      (fun o => split_witt_coordinates w.m0 (D.M α) (D.v₁ * D.v' α) (Y o)) := fun o o' h => (key _ _).1 h
  have h_inj_100 : observable_relation (fun o => split_witt_coordinates w.m0 (D.M α) (D.v₁ * D.v' α) (Y o))
      (exi_114 (fun o => split_modular_coordinates w.m0 (D.M α) D.v₁ (add_le_pow_add_succ α) (Y o)) (fun o => integral_coordinate_lift_1 (add_le_pow_add_succ α) (D.v' α) (Y o))) :=
    fun o o' h => (key _ _).2 h
  rw [← (independent_sum_and_orthogonality (W := w.W) hct).1, valuation_matrix_eq_of_same_fibers hPR h_inj_100] at aeval_tower_eq_eval_map
  have h1 := w.pair_approximation_product_modulus s h_loc_6340 hlo (D.eq_mul_factor α) (JB α) (h_arg_2516 α) Y hY
  have h2 := w.ultrascale_transfer_of_level_one s s₁ sU D.g h_loc_17953 h_loc_14336 h_loc_24037 h_loc_7839 h_arg_2089 h_le_5345 h_arg_6609 h_loc_18984 h_loc_6340 hUT.ge h_arg_2705 h_ne_zero_462 h_le_1262 hUY
    h_arg_4288.le h_arg_6727 h_arg_44 (by rw [h_le_8723, hUT]) h_mem_317 D.σ (D.exists_common_period_mod_ideal α) (D.iA α) (D.is_term_binary_apply α) (D.tiles α).2.1 (D.tiles α).2.2
    hA hq hm0 hclo (by rw [h_arg_4288]; exact (J α 1).hat) (unit_scale_pair_approx α) (h_arg_2516 α) (J α) Y hY
  refine (dist_triangle _ ((((unit_scale_pair_approx α).Y fun o => reduce_coordinates (add_le_pow_add_succ α) (Y o)) ⊞₂ ((h_arg_2516 α).Y (fun o => reduce_coordinates (add_le_pow_add_succ α) (Y o)) ⊞₂
    witt_lift_matrix_condition w.W (fun o => integral_coordinate_lift_1 (add_le_pow_add_succ α) (D.v' α) (Y o)))) ⊞₂ witt_lift_matrix_condition w.W (fun o => split_modular_coordinates w.m0 (D.M α) D.v₁ (add_le_pow_add_succ α) (Y o))) _).trans
    (add_le_add ?_ ?_)
  · refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact h1
  · rw [complex_linear_part_basis, antilinear_part_eq, ← aeval_tower_eq_eval_map]
    refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2

end PlaceIntegration_2
end com_125.Field.Quantitative_1
