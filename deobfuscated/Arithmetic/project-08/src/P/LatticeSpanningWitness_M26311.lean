module

public import P.ExistsSpecializationAlgebra_M57633

@[expose] public section

namespace Ari_102.PolynomialEliminationData.Place_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {J J' O : Type} [Fintype J] {n b B q T : ℕ}

def wit_100 (B : ℕ) (c : O → Option (Fin b) → F) : Prop := ∀ o, c o none = 1 → integral_field_realization_norm_of_coords (fun t => c o (some t)) < B

lemma wit_100.valuation_bound_of_not_integral {G P : Type} [Fintype O] {c : O → Option (Fin b) → F} (h : wit_100 B c) {Ψ : O → Option (G × (J ⊕ P))}
    (hΨ : admissible_partial_map Ψ) : wit_100 B (valuation_bound_of_not_integral Ψ c) := fun p e => by
  obtain ⟨o, ho⟩ := exists_point_of_indicator_one e
  rw [valuation_bound_of_some hΨ c ho] at e ⊢
  exact h o e

lemma predicate_count_equiv (σ : J ≃ J) (p : J → Prop) : common_zero_iff_of_span_eq (fun s => p (σ s)) = common_zero_iff_of_span_eq p :=
  card_bij (fun s _ => σ s) (by simp) (by simp) fun s hs => ⟨σ.symm s, by simpa using hs, by simp⟩

lemma sum_fiber_counts {G : Type} [Fintype G] (p : G × J → Prop) : ∑ g, common_zero_iff_of_span_eq (fun a => p (g, a)) = common_zero_iff_of_span_eq p := by
  simp only [common_zero_iff_of_span_eq, card_filter, Fintype.sum_prod_type]

def optional_coordinate_vector {π : ℕ} (b : ℕ) (s : Fin B × Fin π) : Option (Fin b) → F := arithmeticAction_1 (valuation_nat_cast_eq_one_of_ne_zero b s.1)

lemma orbit_fiber_count_lower_bound {π : ℕ} {γ : Fin b → F} (h : integral_field_realization_norm_of_coords γ < B) :
    π ≤ common_zero_iff_of_span_eq fun s : Fin B × Fin π => optional_coordinate_vector b s = arithmeticAction_1 γ := by
  rw [← card_filter_eq_count]
  refine (card_fin π).ge.trans (card_le_card_of_injOn (fun p => (⟨_, h⟩, p)) (fun p _ => ?_) fun _ _ _ _ e => by
    simpa using e)
  exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, congrArg arithmeticAction_1 (tuple_eq_of_code rfl).symm⟩)

lemma eq_zero_of_left_inverse_action {γ γ' : Fin b → F} (h : arithmeticAction_1 γ = arithmeticAction_1 γ') : γ = γ' := funext (eq_arithmetic_action_iff.1 h).2

section
variable {Num_100 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}
  {σ : (J → Option (Fin b) → F) → J ≃ J} {e : J ≃ Fin n}

def modular_transition (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J'))
    (σ : (J → Option (Fin b) → F) → J ≃ J) (d : J ⊕ J' → modular_matrix_space T) (c : modular_matrix_space T × J → Option (Fin b) → F) :
    modular_matrix_space T × J → Option (modular_matrix_space T × (J ⊕ J')) :=
  matrix_specialization_of_nonzero_coord d fun g => φ (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)

lemma translated_frame_combination {k : modular_matrix_space T → J → Option (Fin b) → F} {c : modular_matrix_space T × J → Option (Fin b) → F}
    {φ : modular_matrix_space T → J → Option (J ⊕ J')} (h : ∀ g, TranslatedFrame (k g) (fun a => c (g, a)) (φ g)) (d : J ⊕ J' → modular_matrix_space T)
    (o : modular_matrix_space T × J) (e : c o none = 1) : matrix_specialization_of_nonzero_coord d φ o ≠ none := by
  simpa [matrix_specialization_of_nonzero_coord] using (h o.1).total o.2 e

lemma modular_family_permutation (h1 : ∀ k c, translated_frame_condition B q k c → Num_100 k c) (h2 : ∀ k c, Num_100 k c → TranslatedFrame k c (φ k c))
    (hσ : ∀ c : J → Option (Fin b) → F, ordered_tuple_condition e fun s => c (σ c s)) {m : ℕ} (hm : 0 < m) (ι : ℕ → modular_matrix_space T)
    {c : modular_matrix_space T × J → Option (Fin b) → F} (hc : wit_100 B c) :
    (∀ g, Num_100 (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)) ∧ admissible_partial_map (modular_transition φ σ (shift e m ι) c) ∧
    (∀ o, c o none = 1 → modular_transition φ σ (shift e m ι) c o ≠ none) ∧
    ∀ γ g, m * common_zero_iff_of_span_eq (fun s => valuation_bound_of_not_integral (modular_transition φ σ (shift e m ι) c) c (g, s) = arithmeticAction_1 γ) ≤
      ∑ j ∈ range m, common_zero_iff_of_span_eq (fun a => c (g - ι j, a) = arithmeticAction_1 γ) + m * m := by
  have g1 : ∀ g, Num_100 (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a) := fun g =>
    h1 _ _ ⟨fun a => hc (g, a), fun γ _ => by rw [predicate_count_equiv _ fun a => c (g, a) = arithmeticAction_1 γ]; exact Nat.le_add_right ..⟩
  have g2 := fun g => h2 _ _ (g1 g)
  refine ⟨g1, admissible_partial_map.matrix_specialization_of_nonzero_coord fun g => (g2 g).inj, translated_frame_combination g2 _, fun γ g => ?_⟩
  exact (translated_frame_family_estimate e hm ι c _ _ g2 (fun g => hσ fun a => c (g, a)) γ g).trans_eq
    (congrArg (· + m * m) (sum_congr rfl fun j _ => predicate_count_equiv _ fun a => c (g - ι j, a) = arithmeticAction_1 γ))
end

abbrev LatticeSpanningWitness (J J' : Type) := ((J ⊕ J') ⊕ J') ⊕ J'

theorem prime_power_modulus_comparison {c₁ : ℕ} (hM : arithmetic_action_joint_weight_bound c₁) : ∃ c, ∀ (T B π q b : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T →
    ∃ (J' : Type) (_ : Fintype J') (Num_100 : (modular_matrix_space T × Fin B × Fin π → Option (Fin b) → F) → Prop)
      (Ψ : (modular_matrix_space T × Fin B × Fin π → Option (Fin b) → F) → modular_matrix_space T × Fin B × Fin π →
        Option (modular_matrix_space T × LatticeSpanningWitness (Fin B × Fin π) J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * (B * π) ∧
      (∀ k : modular_matrix_space T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | integral_field_realization_norm_of_coords (k o) = γ} ≤ (π + 1) * 2 ^ T) →
        (∀ o, integral_field_realization_norm_of_coords (k o) < B) → Num_100 (fun o => arithmeticAction_1 (k o)) ∧ admissible_partial_map (Ψ fun o => arithmeticAction_1 (k o)) ∧
          (∀ o, Ψ (fun o => arithmeticAction_1 (k o)) o ≠ none) ∧
          ∀ o g s, Ψ (fun o => arithmeticAction_1 (k o)) o = some (g, .inl (.inl (.inl s))) → integral_field_realization_norm_of_coords (k o) = s.1) ∧
      is_admissible_selector (Fin ((T + 1) ^ 4)) (c * q ^ 2 * (B * π) * (T + 1) ^ 4) Num_100 Ψ := by
  obtain ⟨c, hS⟩ := exp_bound_of_based_comparison hM
  refine ⟨9 * c + 10 ^ 6, fun T B π q b hq hB hb hT h1 h2 => ?_⟩
  have blo_104 : card (Fin B × Fin π) = B * π := by simp
  have hq' : q * 2 ^ (T / 2 + 3) ≤ B * π := le_trans (by gcongr; exact Nat.le_mul_of_pos_right _ hB) h1
  have h_le_6852 : q ≤ B * π := (Nat.le_mul_of_pos_right _ (by positivity)).trans hq'
  obtain ⟨n, hn⟩ : ∃ n, B * π = n + 1 := ⟨B * π - 1, by omega⟩
  have tez_100 : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by simp) _
  obtain ⟨J', _, Num_100, φ, s1, -, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102⟩ := hS (Fin B × Fin π) (Fin ((T + 1) ^ 4)) b B q T (3 * (T + 1) ^ 4) hq hB
    (blo_104 ▸ h_le_6852) (blo_104 ▸ h2) (by simp; omega)
  let e : Fin B × Fin π ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (blo_104.trans hn)
  have : Nonempty (Fin B × Fin π) := ⟨e.symm 0⟩
  obtain ⟨σ, hσ, hlo_116⟩ := exists_joint_weight_filtration (C := Option (Fin b)) e (hn ▸ h2) (by simpa)
  obtain ⟨ι₁, ι₂, hι⟩ := dyadic_sum_injective (show T / 2 + (T - T / 2) = T by omega)
  have operator_family_lipschitz_bound := ((det_102.sorted hlo_116).matrix_specialization_of_nonzero_coord (shift e (2 ^ (T / 2)) ι₁)).power_series_map_of_derivations
    (((det_102.sorted hlo_116).matrix_specialization_of_nonzero_coord (shift e (2 ^ (T - T / 2)) ι₂)).power_series_map_of_derivations ((det_102.nor_100 (optional_coordinate_vector b)).matrix_specialization_of_nonzero_coord 0))
  refine ⟨J', inferInstance, _, _, s1.trans (by rw [blo_104]; gcongr; omega), fun k shifted_commutator_sandwich_eq_zero mul_106 => ?_, operator_family_lipschitz_bound.mono ?_⟩
  swap
  · simp only [blo_104, Fintype.card_option, Fintype.card_fin, ← hn]
    have a1 : (T + 1) ^ 3 ≤ (T + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have a2 : 1 ≤ q ^ 2 := by apply Nat.one_le_pow; exact hq
    have a3 : B * π * (b + 1) ≤ B * π * (T + 1) ^ 4 := by gcongr; omega
    have le_one_sub_inv_mul := Nat.mul_le_mul_left (B * π) a1
    have iterate_two_pow_le_ack := Nat.mul_le_mul_right (B * π * (T + 1) ^ 4) a2
    generalize (T + 1) ^ 4 = w, (T + 1) ^ 3 = w', B * π = N, q ^ 2 = Q at a3 le_one_sub_inv_mul iterate_two_pow_le_ack ⊢
    nlinarith
  have analytic_at_of_local_condition : wit_100 B fun o => arithmeticAction_1 (k o) := fun o _ => mul_106 o
  obtain ⟨g1, ist_101, t1, n1⟩ := modular_family_permutation mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos hσ (Nat.two_pow_pos (T / 2)) ι₁ analytic_at_of_local_condition
  have l1 := analytic_at_of_local_condition.valuation_bound_of_not_integral ist_101
  obtain ⟨g2, ite_101, t2, power_growth_estimate_of_le_pow⟩ := modular_family_permutation mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos hσ (Nat.two_pow_pos (T - T / 2)) ι₂ l1
  have exists_square_decomposition_of_quartic := l1.valuation_bound_of_not_integral ite_101
  set Ψ₁ := modular_transition φ σ (shift e (2 ^ (T / 2)) ι₁) fun o => arithmeticAction_1 (k o)
  set x₁ := valuation_bound_of_not_integral Ψ₁ fun o => arithmeticAction_1 (k o)
  set Ψ₂ := modular_transition φ σ (shift e (2 ^ (T - T / 2)) ι₂) x₁
  set x₂ := valuation_bound_of_not_integral Ψ₂ x₁
  have lift_compatibility_of_intertwining : ∀ g, Num_100 (optional_coordinate_vector b) fun a => x₂ (g, a) := fun g => mul_vec_eq_zero_of_det_ne_zero _ _ ⟨fun a => exists_square_decomposition_of_quartic (g, a), fun γ hγ => by
    have e0 : ∑ g, common_zero_iff_of_span_eq (fun a => arithmeticAction_1 (k (g, a)) = arithmeticAction_1 γ) ≤ (π + 1) * (2 ^ (T / 2) * 2 ^ (T - T / 2)) := by
      rw [sum_fiber_counts fun o => arithmeticAction_1 (k o) = arithmeticAction_1 γ, ← pow_add, show T / 2 + (T - T / 2) = T by omega, ← card_filter_eq_count]
      exact (card_le_card fun o ho => by simpa using congrArg integral_field_realization_norm_of_coords (eq_zero_of_left_inverse_action (mem_filter.1 ho).2)).trans (shifted_commutator_sandwich_eq_zero ⟨_, hγ⟩)
    have e1 := injective_sum_count_estimate (Nat.two_pow_pos _) (Nat.two_pow_pos _) ι₁ ι₂ hι _ _ _ e0 (n1 γ) (power_growth_estimate_of_le_pow γ) g
    have e2 := orbit_fiber_count_lower_bound (π := π) hγ
    have spe_100 : 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have finite_prime_condition_of_max_valuation_diff : 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 3) := by
      have := Nat.two_pow_pos (T / 2); simp only [pow_succ] at spe_100 ⊢; omega
    rw [blo_104]
    exact (Nat.mul_le_mul_left q (e1.trans (by omega))).trans ((mul_add q _ _).le.trans (Nat.add_le_add_left hq' _))⟩
  have ad_cube_apply_eq_ad_apply := fun g => determinant_product_equations_of_pos _ _ (lift_compatibility_of_intertwining g)
  refine ⟨⟨g1, g2, lift_compatibility_of_intertwining⟩, ist_101.power_series_map_of_derivations (ite_101.power_series_map_of_derivations (admissible_partial_map.matrix_specialization_of_nonzero_coord fun g => (ad_cube_apply_eq_ad_apply g).inj)), fun o => lift_ne_none_of_point_defined (t1 o rfl) fun p hp => ?_,
    fun o g s h => ?_⟩
  · have a1 : x₁ p none = 1 := congrFun (valuation_bound_of_some ist_101 _ hp) none
    exact lift_ne_none_of_point_defined (t2 p a1) fun p' hp' => translated_frame_combination ad_cube_apply_eq_ad_apply _ _ ((congrFun (valuation_bound_of_some ite_101 _ hp') none).trans a1)
  · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 (bind_left_result_iff.1 h)
    obtain ⟨p', hp', h⟩ := Option.bind_eq_some_iff.1 (bind_left_result_iff.1 h)
    have := ((valuation_bound_of_some ite_101 x₁ hp').trans (valuation_bound_of_some ist_101 _ hp)).symm.trans ((ad_cube_apply_eq_ad_apply p'.1).key _ _ (weierstrass_values_comparison.1 h).1).1
    rw [eq_zero_of_left_inverse_action this, decode_encode_of_lt_two_pow (s.1.2.trans_le hb)]

end
end Ari_102.PolynomialEliminationData.Place_1
