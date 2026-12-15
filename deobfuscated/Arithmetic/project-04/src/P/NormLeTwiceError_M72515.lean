import P.AevalEqZeroOfAlgHom_M53164
import P.NormalLevelSubgroup_M05441
import P.PrimePowerWindowAlgebraMap_M42519
import P.NumberFieldCoordinateConditions_M32256
import P.LocalComponentLifting_M78924
import P.ExistsBoundedLocalIdealExpansion_M71404
import P.EffectiveFormBoundMono_M87990
import P.PowLeSpanBoundedMonomials_M49539

namespace w_arith.ProjectiveHeights_1

open V.EffectiveForm_1 HeightTransfer_1 PolynomialLinearAlgebra_1 Brody_1 ArithmeticExtensions_1

theorem stable_lift_family_of_prime_power_window {G : ℕ → ℕ} (h : Num_100 G) : StableLiftFamily (jump_1^[5] G) subgroup_growth_of_polynomial_size_bounds := by
  have t := residue_model_polynomial_vector_condition.valuation_criterion_of_polynomial_bounds_1 (h.prime_power_window_iterate_jump_1 3) fun _ h' => effective_bound_condition_holds _ _ ⟨h, h'⟩
  have exists_auxiliary_scale : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[5] G = f (f (f^[3] G)) := fun _ => rfl
  rw [exists_auxiliary_scale]
  generalize jump_1 (jump_1^[3] G) = H at t
  have h₀ := t.good
  have e := residue_model_polynomial_vector_condition.model_lifting_principles_1
  have p := Cone.model_lifting_principles_1
  have differential_system_pairing := p.divisors p.present (e.integral_valuation_condition_11 t.integral_submodule_valuation_data t.field_valuation_condition_1 t.integral_submodule_data)
    (e.valuation_integrality_bound t.field_valuation_condition_1 t.dual t.ext)
  have ul := h₀.stable_lift_family_succ 0 fun _ h => e.integral_valuation_condition_4 t.conductor _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 0) (t.generator.at h₀ 0)
  have zero_free_polydisc_iff_ring_bifiltration := h₀.stable_lift_family_succ 0 fun _ h => e.bounded_degree_values t.pole _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 0) (t.generator.at h₀ 0)
  have eventually_one_le_weighted_norm_sq := h₀.stable_lift_family_succ 0 fun _ h => e.cut _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 0)
  have cl := h₀.stable_lift_family_succ 0 fun _ h => p.clear _ _ h
  have chart_coordinate_criterion := h₀.stable_lift_family_succ 1 fun _ h => p.absolute_value_extension_estimate p.present _ _ h (ul.at h₀ 1) (zero_free_polydisc_iff_ring_bifiltration.at h₀ 1)
    (e.valuation_integrality_condition_11 t.pole _ (t.integral_extension_condition_iterate_jump.at h₀ 1)) (eventually_one_le_weighted_norm_sq.at h₀ 1)
  have ce := h₀.stable_lift_family_succ 2 fun _ h => number_field_subextension_bound_1 t.pole differential_system_pairing _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 2) (chart_coordinate_criterion.at h₀ 2) (cl.at h₀ 2)
  exact (h₀.stable_lift_family_succ 3 fun _ h => field_bound_of_coefficient_estimate (dedekind_weierstrass t.pole) finite_span_condition_holds _ _ h (ce.at h₀ 3)).next h₀

theorem iterate_ack_mono_level {m k : ℕ} (h : m ≤ k) (b : ℕ) : (ack m)^[5] b ≤ (ack k)^[5] b :=
  (ack_mono_right _).iterate_le_of_le (fun x => ack_mono_left x h) 5 b

theorem norm_le_twice_error (k b : ℕ) : (ack k)^[5] b ≤ ack (k + 1) (b + 5) := Nat.add_comm 5 b ▸ iterate_ack_le_succ k 5 b

theorem normal_level_of_ackermann_iterate {m : ℕ} (hm : 16 ≤ m) : NormalLevelSubgroup (jump_1 (ack m)^[5]) :=
  normal_level_subgroup_jump (prime_power_window_ack (m := 4) (by norm_num)) (prime_power_window_ack (by omega))
    (fun b => (iterate_jump_le_ack (fun _ => le_rfl) 9 b).trans (iterate_ack_mono_level (by omega) b))
    (fun b => (field_computation_bound_le_iterate_ack b).trans (iterate_ack_mono_level hm b)) integral_submodule_inequalities.1.2.1

theorem stable_lift_ack_iterate (mono : filtration_extension_condition) {m : ℕ} (hm : 16 ≤ m) : StableLiftFamily (jump_1 (ack m)^[5])^[99 ^ 1] height_alternative_with_auxiliary_family :=
  have k := normal_level_of_ackermann_iterate hm
  have hK : Num_100 (ack m)^[5] := prime_power_window_ack (by omega)
  k.good.stable_lift_family_succ 0 fun _ h => height_condition_of_lift mono valued_polynomial_specialization packing_polynomial_relation ⟨hK, hK.iterate_pow_le_jump (i := 1) (by norm_num)⟩
    (stable_lift_family_of_prime_power_window (prime_power_window_ack (m := 4) (by norm_num)) _ fun b =>
      (iterate_jump_le_ack (fun _ => le_rfl) 5 b).trans (iterate_ack_mono_level (by omega) b)) h (k.height_bound_of_error_estimate _ fun _ => le_rfl)

theorem double_jump_ack_le {m : ℕ} (hm : 4 ≤ m) (b : ℕ) : jump_1 (jump_1 (ack m)^[5]) b ≤ ack (m + 3) (b + 5) :=
  (jump_le_iterate_ack (by omega) (jump_le_iterate_ack hm fun _ => le_rfl) b).trans (norm_le_twice_error _ b)

theorem ack_multivariate_bound (mono : filtration_extension_condition) {m : ℕ} (hm : 16 ≤ m) : height_alternative_with_auxiliary_family fun g => ack (m + 3) (g + 5) :=
  (stable_lift_ack_iterate mono hm).next (normal_level_of_ackermann_iterate hm).good (by norm_num) _ (double_jump_ack_le (by omega))

theorem field_bound_of_adapted_basis (mono : filtration_extension_condition) {j m : ℕ} (hj : j ≤ m) (hm : 16 ≤ m) (levels : FiltrationBreakpoints fun n => n * ack j (n + 1)) :
    (height_discriminant_alternative fun g => ack (m + 3) (g + 5)) ∧ (log_height_bound_of_nonvanishing fun g => ack (m + 5) (g + 5)) ∧
      (SearchHeights_1.adapted_derivation_basis → projective_valuation_of_general_type → exceptional_tuples_or_log_height_bound fun g => ack (m + 5) (g + 5)) := by
  have k := normal_level_of_ackermann_iterate hm
  have k' := normal_level_of_ackermann_iterate (hm.trans m.le_succ)
  have hK : Num_100 (ack m)^[5] := prime_power_window_ack (by omega)
  have hK' : Num_100 (ack (m + 1))^[5] := prime_power_window_ack (by omega)
  have up : ∀ b, jump_1 (ack m)^[5] b ≤ (ack (m + 1))^[5] b := jump_le_iterate_ack (by omega) fun _ => le_rfl
  have small : ∀ b, ack j b ≤ jump_1 (ack m)^[5] b := fun b => ((ack_mono_left b hj).trans
    (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right m x).le) 4 _)).trans (hK.le_jump_of_two_iterate_bounds b)
  have top : ∀ b, jump_1 (jump_1 (jump_1 (ack (m + 1))^[5])) b ≤ ack (m + 5) (b + 5) := fun b =>
    (jump_le_iterate_ack (by omega) (jump_le_iterate_ack (by omega) (jump_le_iterate_ack (m := m + 1) (by omega) fun _ => le_rfl)) b).trans
      (norm_le_twice_error _ b)
  have two := double_jump_ack_le (m := m) (by omega)
  have le := stable_lift_ack_iterate mono hm
  have mid := hK'.iterate_pow_le_jump (i := 2) (by norm_num)
  generalize jump_1 (ack m)^[5] = G at *
  generalize (ack (m + 1))^[5] = K at *
  have hG := k.good
  have group_action_of_lie_data := hG.stable_lift_family_succ 1 fun _ h => exists_countable_alg_closed_coeff_field levels (fun n hn => Nat.mul_pos hn (ack_pos _ _))
    (fun n => hG.up (hG.mat_101 (hG.le_iterate_of_growth 2 n) ((small _).trans (hG.apply_le_iterate_succ (i := 1)
      ((Nat.le_succ _).trans (hG.add_two_le_majorant_1 n))))) (by norm_num)) h (le.at hG 1)
  have lift : Lift (jump_1 (jump_1 K)) fun g => ack (m + 5) (g + 5) :=
    ⟨k'.good.jump_1, fun b => (k'.good.jump_1.iterate_pow_le_jump (i := 1) (by norm_num) b).trans (top b)⟩
  have field := group_action_of_lie_data _ fun b => (hG.1.iterate_le_of_le up _ b).trans (mid b)
  exact ⟨group_action_of_lie_data.next hG (by norm_num) _ two, valuation_bound_of_relation k'.good k'.good.le_jump_of_two_iterate_bounds lift k'.exists_bihomogeneous_coordinates k'.exists_supported_symplectic_reduction field,
    fun dual all => field_bound_of_polynomial_relation dual all k'.good k'.good.le_jump_of_two_iterate_bounds lift k'.exists_bihomogeneous_coordinates k'.exists_supported_symplectic_reduction field⟩

end w_arith.ProjectiveHeights_1
