import P.PolynomialBoundTransfer_M57218
import P.CurvePolynomialOfTranscendental_M36293
import P.ValuationConditionTransfer_M37916
import P.IntegralSubmoduleInequalities_M93362
import P.StableLiftOfDegreeHeightBounds_M86467
import P.ModelLiftingPrinciples_M74950
import P.ModelLiftingPrinciples_M98665
import P.ExistsBoundedQuotientFamily_M11575
import P.ExistsChartForParameterFiber_M09790

namespace w_arith.ArithmeticExtensions_1

open V.EffectiveForm_1 PolynomialLinearAlgebra_1 PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

structure NormalLevelSubgroup (G : ℕ → ℕ) : Prop where
  good : Num_100 G
  exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G
  exists_supported_symplectic_reduction : HeightTransfer_1.polynomial_relation_condition_1 G (jump_1 G)
  height_bound_of_error_estimate : StableLiftFamily G valuation_condition_on_number_fields_1

theorem normal_level_subgroup_jump {G₀ G K : ℕ → ℕ} (h₀ : Num_100 G) (hK : Num_100 K) (le : ∀ b, jump_1^[9] G b ≤ K b) (h_le_7118 : ∀ b, G₀ b ≤ K b)
    (v : polynomial_submodule_integrality_condition.height_comparison_principle G₀) : NormalLevelSubgroup (jump_1 K) := by
  have t := valuation_criterion_of_polynomial_bounds_1 (h₀.prime_power_window_iterate_jump_1 3) fun _ h => effective_bound_condition_holds _ _ ⟨h₀, h⟩
  have nine : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[9] G = f (f (f (f (f (f (f^[3] G)))))) := fun _ => rfl
  rw [nine] at le
  generalize jump_1 (jump_1^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.jump_1.jump_1.jump_1.jump_1
  have down : ∀ {A P}, (∀ b, A b ≤ K b) → StableLiftFamily A^[99 ^ 0] P → StableLiftFamily K^[99 ^ 0] P :=
    fun l h _ h' => h _ fun b => (l b).trans (h' b)
  have small := down le ((Cone.stable_lift_family_of_lifting_principles t residue_model_polynomial_vector_condition.model_lifting_principles_1 Cone.model_lifting_principles_1).next h₈)
  have exists_bihomogeneous_coordinates := down le (((((t.exists_bihomogeneous_coordinates.next h₄).next h₄.jump_1).next h₄.jump_1.jump_1).next h₄.jump_1.jump_1.jump_1).next h₈)
  have is_term_sum := hK.stable_lift_family_succ 0 fun _ h => valuation_condition_transfer h_le_7118 h (exists_bihomogeneous_coordinates.at hK 0) v
  have cont_diff_at_smul_fderiv_apply := hK.stable_lift_family_succ 0 fun _ h => HeightTransfer_1.local_valuation_bound_holds _ _ h (exists_bihomogeneous_coordinates.at hK 0) (small.at hK 0)
  have theta_valuation_criterion := (hK.stable_lift_family_succ 1 fun _ h => small_polynomial_transfer h (is_term_sum.at hK 1) (cont_diff_at_smul_fderiv_apply.at hK 1)).next hK
  have h₉ := hK.jump_1
  have h_loc_21993 := (exists_bihomogeneous_coordinates.next hK).at h₉ 0
  exact ⟨h₉, h_loc_21993, HeightTransfer_1.number_field_height_bound_holds _ _ (polynomial_relation_of_dedekind_hypotheses t.lift t.etale t.dual t.ext _ h₉ h_loc_21993), theta_valuation_criterion⟩

theorem prime_power_window_iterate {f : ℕ → ℕ} (hf : Monotone f) (h : ∀ x, 2 ^ (x + 2) ≤ f x) : Num_100 f^[5] := by
  refine ⟨hf.iterate 5, fun b => ?_⟩
  have up : ∀ {x y}, x ≤ y → 2 ^ x ≤ f y := fun l => (Nat.pow_le_pow_right two_pos (by omega)).trans (h _)
  have lt : b + 2 ≤ 2 ^ (b + 2) := Nat.lt_two_pow_self.le
  have h₂ : (b + 2) * (b + 2) ≤ f (f b) := by
    refine le_trans ?_ (up ((Nat.mul_le_pow (by norm_num) (b + 2)).trans (h b)))
    rw [two_mul, pow_add 2 (b + 2)]
    exact Nat.mul_le_mul lt lt
  have h₃ : (b + 2) ^ (b + 2) ≤ f (f (f b)) := by
    refine le_trans ?_ (up h₂)
    rw [pow_mul]
    exact Nat.pow_le_pow_left lt _
  exact h₃.trans ((Nat.lt_two_pow_self.le.trans (up le_rfl)).trans (Nat.lt_two_pow_self.le.trans (up le_rfl)))

theorem prime_power_window_ack {m : ℕ} (hm : 3 ≤ m) : Num_100 (ack m)^[5] := prime_power_window_iterate (ack_mono_right m) fun x => by
  have := eight_mul_pow_le_ack_add hm x
  have := Nat.two_pow_pos x
  rw [pow_add]
  omega

theorem field_computation_bound_le_iterate_ack (b : ℕ) : polynomial_submodule_integrality_condition.field_computation_bound_1 b ≤ (ack 16)^[5] b := by
  have exists_auxiliary_scale : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  rw [polynomial_submodule_integrality_condition.field_computation_bound_1, three]
  refine jump_le_iterate_ack (m := 15) (by norm_num) (jump_le_iterate_ack (m := 14) (by norm_num) (jump_le_iterate_ack (m := 13) (by norm_num)
    (exists_auxiliary_scale _ (ack_mono_right 13) fun x => ?_))) b
  have := add_add_one_le_ack 13 x
  omega

theorem exists_ackermann_bounded_double_jump : ∃ G, NormalLevelSubgroup G ∧ (∀ b, G b ≤ ack 18 (b + 5)) ∧ ∀ b, jump_1 (jump_1 G) b ≤ ack 20 (b + 5) := by
  have row : ∀ k b, (ack k)^[5] b ≤ ack (k + 1) (b + 5) := fun k b => Nat.add_comm 5 b ▸ iterate_ack_le_succ k 5 b
  have key : ∀ m, 13 ≤ m → (∀ b, polynomial_submodule_integrality_condition.field_computation_bound_1 b ≤ (ack m)^[5] b) → ∃ G, NormalLevelSubgroup G ∧
      (∀ b, G b ≤ ack (m + 2) (b + 5)) ∧ ∀ b, jump_1 (jump_1 G) b ≤ ack (m + 4) (b + 5) := fun m hm h_le_7118 => by
    have le : ∀ b, jump_1^[9] (ack 4)^[5] b ≤ (ack m)^[5] b := fun b => (iterate_jump_le_ack (fun _ => le_rfl) 9 b).trans
      ((ack_mono_right _).iterate_le_of_le (fun x => ack_mono_left x hm) 5 b)
    have h := normal_level_subgroup_jump (prime_power_window_ack (by norm_num)) (prime_power_window_ack (m := m) (by omega)) le h_le_7118 integral_submodule_inequalities.1.2.1
    have j₁ := jump_le_iterate_ack (m := m) (by omega) fun _ => le_rfl
    generalize jump_1 (ack m)^[5] = K at h j₁
    exact ⟨K, h, fun b => (j₁ b).trans (row _ b),
      fun b => (jump_le_iterate_ack (by omega) (jump_le_iterate_ack (by omega) j₁) b).trans (row _ b)⟩
  exact key 16 (by norm_num) field_computation_bound_le_iterate_ack

theorem NormalLevelSubgroup.stable_lift_iterate_jump {G : ℕ → ℕ} (k : NormalLevelSubgroup G) : StableLiftFamily (jump_1 G)^[99 ^ 1] log_height_bound_in_terms_of_discriminant :=
  k.good.jump_1.stable_lift_family_succ 0 fun _ h => polynomial_bound_transfer archimedean_log_sum_le k.good h k.exists_bihomogeneous_coordinates k.exists_supported_symplectic_reduction (k.height_bound_of_error_estimate _ fun _ => le_rfl)

theorem uniform_bound_of_galois_measure : ExplicitInequalities_1 :=
  have ⟨_, k, a, b⟩ := exists_ackermann_bounded_double_jump
  ⟨k.height_bound_of_error_estimate _ a, k.stable_lift_iterate_jump.next k.good.jump_1 (by norm_num) _ b⟩

theorem exists_common_number_field : ∃ G, Lift G (fun g => ack 20 (g + 5)) ∧ log_height_bound_in_terms_of_discriminant G :=
  have ⟨_, k, _, b⟩ := exists_ackermann_bounded_double_jump
  ⟨_, k.good.jump_1.lift_iterate_of_prime_power_window 1 fun g => (k.good.jump_1.iterate_pow_le_jump (by norm_num) g).trans (b g),
    k.stable_lift_iterate_jump _ fun _ => le_rfl⟩

end w_arith.ArithmeticExtensions_1
