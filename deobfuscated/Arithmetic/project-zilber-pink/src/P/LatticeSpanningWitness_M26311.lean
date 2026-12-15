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
    (hΨ : admissible_partial_map Ψ) : wit_100 B (valuation_bound_of_not_integral Ψ c) := by
  intro o ho
  obtain ⟨o', e⟩ := exists_point_of_indicator_one ho
  rw [valuation_bound_of_some hΨ c e] at ho ⊢
  exact h o' ho

lemma predicate_count_equiv (σ : J ≃ J) (p : J → Prop) : common_zero_iff_of_span_eq (fun s => p (σ s)) = common_zero_iff_of_span_eq p := by
  unfold common_zero_iff_of_span_eq
  exact Finset.card_equiv σ (by simp)

lemma sum_fiber_counts {G : Type} [Fintype G] (p : G × J → Prop) : ∑ g, common_zero_iff_of_span_eq (fun a => p (g, a)) = common_zero_iff_of_span_eq p := by
  simp only [common_zero_iff_of_span_eq, Finset.card_filter, Fintype.sum_prod_type]

def optional_coordinate_vector {π : ℕ} (b : ℕ) (s : Fin B × Fin π) : Option (Fin b) → F := arithmeticAction_1 (valuation_nat_cast_eq_one_of_ne_zero b s.1)

lemma orbit_fiber_count_lower_bound {π : ℕ} {γ : Fin b → F} (h : integral_field_realization_norm_of_coords γ < B) :
    π ≤ common_zero_iff_of_span_eq fun s : Fin B × Fin π => optional_coordinate_vector b s = arithmeticAction_1 γ := by
  have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin π)))
    (t := {s : Fin B × Fin π | optional_coordinate_vector b s = arithmeticAction_1 γ}) (fun p => ((⟨integral_field_realization_norm_of_coords γ, h⟩ : Fin B), p))
    (by
      intro p _
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, congrArg arithmeticAction_1 (tuple_eq_of_code rfl).symm⟩) (by intro p _ p' _ e; simpa using e)
  simpa [common_zero_iff_of_span_eq] using this

lemma eq_zero_of_left_inverse_action {γ γ' : Fin b → F} (h : arithmeticAction_1 γ = arithmeticAction_1 γ') : γ = γ' := by
  funext t
  simpa [arithmeticAction_1] using congrFun h (some t)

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
  have hg : ∀ g, Num_100 (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a) := fun g =>
    h1 _ _ ⟨fun a => hc (g, a), fun γ _ => by dsimp only; rw [predicate_count_equiv (σ fun a => c (g, a)) (fun a => c (g, a) = arithmeticAction_1 γ)]; omega⟩
  have h_cont_63 := fun g => h2 _ _ (hg g)
  refine ⟨hg, admissible_partial_map.matrix_specialization_of_nonzero_coord fun g => (h_cont_63 g).inj, fun o => translated_frame_combination h_cont_63 _ o, fun γ g => ?_⟩
  have := translated_frame_family_estimate e hm ι c _ _ h_cont_63 (fun g => hσ fun a => c (g, a)) γ g
  rwa [Finset.sum_congr rfl fun j _ => predicate_count_equiv (σ fun a => c (g - ι j, a)) (fun a => c (g - ι j, a) = arithmeticAction_1 γ)] at this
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
  obtain ⟨c₀, hc₀⟩ := exp_bound_of_based_comparison hM
  refine ⟨9 * c₀ + 10 ^ 6, fun T B π q b hq hB h_loc_7283 h_loc_2699 h_loc_560 h_loc_16457 => ?_⟩
  have hp2 : 1 ≤ 2 ^ (T / 2 + 3) := Nat.one_le_two_pow
  have h_le_6852 : q ≤ B * π := le_trans (by
    calc q = q * 1 * 1 := by ring
      _ ≤ q * B * 2 ^ (T / 2 + 3) := by gcongr; omega) h_loc_560
  have integral_base_eq : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  obtain ⟨J', _, Num_100, φ, hJ', -, h1, h2, hst⟩ := hc₀ (Fin B × Fin π) (Fin ((T + 1) ^ 4)) b B q T (3 * (T + 1) ^ 4)
    hq hB (by simpa using h_le_6852) (by simpa using h_loc_16457) (by simp; omega)
  obtain ⟨n, hn⟩ : ∃ n, B * π = n + 1 := Nat.exists_eq_add_one.mpr (by omega)
  have : Nonempty (Fin B × Fin π) := ⟨(⟨0, hB⟩, ⟨0, by rcases Nat.eq_zero_or_pos π with h | h <;> simp_all⟩)⟩
  let e : Fin B × Fin π ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by simpa using hn)
  obtain ⟨σ, hσ, h_le_702⟩ := exists_joint_weight_filtration (C := Option (Fin b)) e (T := T) (hn ▸ h_loc_16457) (by simpa using h_loc_2699)
  obtain ⟨ι₁, ι₂, hι⟩ := dyadic_sum_injective (T := T) (T₁ := T / 2) (T₂ := T - T / 2) (by omega)
  have hA := ((hst.sorted h_le_702).matrix_specialization_of_nonzero_coord (shift e (2 ^ (T / 2)) ι₁ : _ ⊕ J' → modular_matrix_space T))
  have hB' := ((hst.sorted h_le_702).matrix_specialization_of_nonzero_coord (shift e (2 ^ (T - T / 2)) ι₂ : _ ⊕ J' → modular_matrix_space T))
  have hC := (hst.nor_100 (optional_coordinate_vector (π := π) b)).matrix_specialization_of_nonzero_coord (0 : _ ⊕ J' → modular_matrix_space T)
  refine ⟨J', inferInstance, _, _,
    le_trans hJ' (by simp only [Fintype.card_prod, Fintype.card_fin]; gcongr; omega), ?_, (hA.power_series_map_of_derivations (hB'.power_series_map_of_derivations hC)).mono ?_⟩
  · intro k h_loc_20465 hk
    set c0 : modular_matrix_space T × (Fin B × Fin π) → Option (Fin b) → F := fun o => arithmeticAction_1 (k o) with hc0
    have h_lt_325 : wit_100 B c0 := fun o _ => hk o
    obtain ⟨g1, p1, t1, n1⟩ := modular_family_permutation h1 h2 hσ (m := 2 ^ (T / 2)) (by positivity) ι₁ h_lt_325
    have coefficient_norm_4 := h_lt_325.valuation_bound_of_not_integral p1
    obtain ⟨g2, p2, t2, power_growth_estimate_of_le_pow⟩ := modular_family_permutation h1 h2 hσ (m := 2 ^ (T - T / 2)) (by positivity) ι₂ coefficient_norm_4
    have hL2 := coefficient_norm_4.valuation_bound_of_not_integral p2
    set c1 := valuation_bound_of_not_integral (modular_transition φ σ (shift e (2 ^ (T / 2)) ι₁) c0) c0 with hc1
    set c2 := valuation_bound_of_not_integral (modular_transition φ σ (shift e (2 ^ (T - T / 2)) ι₂) c1) c1 with nor_101
    have h_loc_9582 : 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 3) := by
      have a1 : 2 ^ (T - T / 2) ≤ 2 ^ (T / 2) * 2 :=
        (Nat.pow_le_pow_right (by norm_num) (show T - T / 2 ≤ T / 2 + 1 by omega)).trans_eq (pow_succ _ _)
      have a2 : 2 ^ (T / 2 + 3) = 2 ^ (T / 2) * 8 := by rw [pow_add]; norm_num
      have a3 := Nat.one_le_two_pow (n := T / 2)
      omega
    have lift_compatibility_of_intertwining : ∀ g, Num_100 (optional_coordinate_vector b) fun a => c2 (g, a) := by
      intro g
      refine h1 _ _ ⟨fun a => hL2 (g, a), fun γ hγ => ?_⟩
      have hsum : ∑ g, common_zero_iff_of_span_eq (fun a => c0 (g, a) = arithmeticAction_1 γ) ≤ (π + 1) * (2 ^ (T / 2) * 2 ^ (T - T / 2)) := by
        rw [sum_fiber_counts (fun o => c0 o = arithmeticAction_1 γ), ← pow_add, show T / 2 + (T - T / 2) = T by omega]
        refine le_trans (Finset.card_le_card ?_) (h_loc_20465 ⟨integral_field_realization_norm_of_coords γ, hγ⟩)
        intro o
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => congrArg integral_field_realization_norm_of_coords (eq_zero_of_left_inverse_action h)
      have h_loc_102 := injective_sum_count_estimate (by positivity) (by positivity) ι₁ ι₂ hι (fun g => common_zero_iff_of_span_eq fun a => c0 (g, a) = arithmeticAction_1 γ)
        (fun g => common_zero_iff_of_span_eq fun a => c1 (g, a) = arithmeticAction_1 γ) (fun g => common_zero_iff_of_span_eq fun a => c2 (g, a) = arithmeticAction_1 γ) hsum (fun g => n1 γ g)
        (fun g => power_growth_estimate_of_le_pow γ g) g
      have hP := orbit_fiber_count_lower_bound (π := π) hγ
      simp only [Fintype.card_prod, Fintype.card_fin]
      have shifted_commutator_sandwich_eq_zero := Nat.mul_le_mul_left q h_loc_102
      have mul_106 := Nat.mul_le_mul_left q hP
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := Nat.mul_le_mul_left q h_loc_9582
      have scaled_product_le_scaled_sq : q * 2 ^ (T / 2 + 3) ≤ q * B * 2 ^ (T / 2 + 3) := by
        rw [mul_comm q B, mul_assoc]; exact Nat.le_mul_of_pos_left _ hB
      exact (shifted_commutator_sandwich_eq_zero.trans_eq (by ring : q * (π + 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2)) =
        q * π + q * (1 + 2 ^ (T    / 2) + 2 ^ (T - T / 2)))).trans (add_le_add mul_106 ((ad_mul_vec_eq_inclusion_mul_ad_mul_projection.trans scaled_product_le_scaled_sq).trans h_loc_560))
    have hM3 := fun g => h2 _ _ (lift_compatibility_of_intertwining g)
    refine ⟨⟨g1, g2, lift_compatibility_of_intertwining⟩, admissible_partial_map.power_series_map_of_derivations p1 (admissible_partial_map.power_series_map_of_derivations p2 (admissible_partial_map.matrix_specialization_of_nonzero_coord fun g => (hM3 g).inj)), fun o => ?_, fun o g s h => ?_⟩
    · refine lift_ne_none_of_point_defined (t1 o rfl) fun p hp => lift_ne_none_of_point_defined (t2 p ?_) fun p' hp' => translated_frame_combination hM3 0 p' ?_
      · rw [hc1, valuation_bound_of_some p1 c0 hp]; rfl
      · rw [nor_101, valuation_bound_of_some p2 c1 hp', hc1, valuation_bound_of_some p1 c0 hp]; rfl
    · rw [bind_left_result_iff, Option.bind_eq_some_iff] at h
      obtain ⟨p, hp, h⟩ := h
      rw [bind_left_result_iff, Option.bind_eq_some_iff] at h
      obtain ⟨p', hp', h⟩ := h
      rw [weierstrass_values_comparison] at h
      have hk' := ((hM3 p'.1).key p'.2 s h.1).1
      change c2 p' = optional_coordinate_vector b s at hk'
      rw [nor_101, valuation_bound_of_some p2 c1 hp', hc1, valuation_bound_of_some p1 c0 hp] at hk'
      rw [eq_zero_of_left_inverse_action hk', decode_encode_of_lt_two_pow (s.1.isLt.trans_le h_loc_7283)]
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    rw [← hn]
    have shifted_commutator_sandwich_eq_zero : B * π * (b + 1) ≤ B * π * (T + 1) ^ 4 := Nat.mul_le_mul_left _ (by omega)
    have mul_106 : B * π * (T + 1) ^ 3 ≤ B * π * (T + 1) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : B * π * (T + 1) ^ 4 ≤ q ^ 2 * (B * π * (T + 1) ^ 4) := Nat.le_mul_of_pos_left _ (by positivity)
    generalize B * π = X at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection ⊢
    generalize (T + 1) ^ 4 = Y at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection ⊢
    generalize (T + 1) ^ 3 = Z at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection ⊢
    generalize q ^ 2 = Q at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection ⊢
    nlinarith [Nat.zero_le (X * Y)]

end
end Ari_102.PolynomialEliminationData.Place_1
