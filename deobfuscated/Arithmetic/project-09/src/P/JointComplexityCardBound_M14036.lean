module

public import P.ExistsRescaledParameterBounds_M76823

@[expose] public section

namespace Ari_102.PolynomialEliminationData.complex_pair_condition
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {T η : ℕ} {PrimeAdicLiftingHypotheses Kv : Type}

abbrev modular_matrix_space_1 (η : ℕ) (Kv : Type) := (Bool × Bool × F × modular_matrix_space η) × (Option (Bool × Fin η) ⊕ Kv)
abbrev adic_lifting_data (η : ℕ) (PrimeAdicLiftingHypotheses Kv : Type) := modular_matrix_space η × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) ⊕ modular_matrix_space_1 η Kv
abbrev modular_index_space (η : ℕ) (PrimeAdicLiftingHypotheses : Type) := modular_matrix_space η × (Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Bool × (F × modular_matrix_space η) × Option (Bool × Fin η)
def adic_matrix_embedding : modular_index_space η PrimeAdicLiftingHypotheses → adic_lifting_data η PrimeAdicLiftingHypotheses Kv :=
  Sum.map (fun p => (p.1, .inl p.2)) fun p => ((p.1, false, p.2.1), .inl p.2.2)

def modular_coordinate_function (x : adic_lifting_data η PrimeAdicLiftingHypotheses Kv → F) : Fin 3 → ((F × modular_matrix_space η) ⊕ F × modular_matrix_space η) × ((Bool ⊕ Option (Fin η)) ⊕ Kv) → F :=
  ![combined_coordinate (Sum.elim (fun n => if n.1 = 0 then x (.inl (n.2, .inl (.inl true))) else 0)
            fun n => x (.inr ((false, false, n), .inl none))) (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim exists_bounded_projection_code fun n => exists_bounded_projection_code (0, fun t => x (.inr ((false, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inl (n.2, .inr k))) fun n k => x (.inr ((false, false, n), .inr k))),
    combined_coordinate (Sum.elim (fun n => x (.inr ((false, true, n), .inl none))) fun n => x (.inr ((true, false, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim exists_bounded_projection_code fun n => exists_bounded_projection_code (n.1, fun t => x (.inr ((true, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inr ((false, true, n), .inr k))) fun n k => x (.inr ((true, false, n), .inr k))),
    combined_coordinate (Sum.elim (fun _ => 0) fun n => x (.inr ((true, true, n), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim exists_bounded_projection_code fun n => exists_bounded_projection_code (0, fun t => x (.inr ((true, true, n), .inl (some (true, t))))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((true, true, n), .inr k)))]

lemma affine_matrix_coordinate (q p) : depends_on_one_coordinate fun x : adic_lifting_data η PrimeAdicLiftingHypotheses Kv → F => modular_coordinate_function x q p := by
  have : Nonempty (adic_lifting_data η PrimeAdicLiftingHypotheses Kv) := ⟨.inr ((true, true, 0, 0), .inl none)⟩
  fin_cases q <;> refine coordinate_dependency_compatibility ?_ ?_ ?_ ?_ p <;> rintro (j | j) <;>
    first
    | exact .exists_complex_lattice_realization _
    | exact .const _
    | exact depends_on_one_coordinate.depends_on_one_coordinate_dite (fun _ => .exists_complex_lattice_realization _) fun _ => .const _
    | exact fun _ => .exists_complex_lattice_realization _
    | exact fun _ => .const _
    | (rintro (_ | t); exacts [.const _, .exists_complex_lattice_realization _])

variable [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv]

def threshold_vanishing_and_translation (G : TranslatedThresholdFamily T η) (y : modular_matrix_space T × adic_lifting_data η PrimeAdicLiftingHypotheses Kv → F) : Prop := ∀ (s : Bool) (n : F × modular_matrix_space η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.valuation_of_directional_difference s n.2, .inr ((s, false, n), r))

lemma modular_indicator_affine (G : TranslatedThresholdFamily T η) :
    joint_weight_filtration (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : modular_matrix_space T × adic_lifting_data η PrimeAdicLiftingHypotheses Kv → F => algebraic_independent_of_adjoin_eq_top (threshold_vanishing_and_translation G y) := by
  refine growth_le_of_power_bound (joint_weight_filtration_forall fun s => joint_weight_filtration_forall fun n => joint_weight_filtration_and
    (joint_weight_filtration_forall fun k => joint_weight_filtration_ternary (.exists_complex_lattice_realization _) (.exists_complex_lattice_realization _) (.exists_complex_lattice_realization (0, .inr ((s, false, n), .inl none))) fun a b _ => a ≠ 1 → b = 0)
    (joint_weight_filtration_forall fun r => joint_weight_filtration_ternary (.exists_complex_lattice_realization _) (.exists_complex_lattice_realization _) (.exists_complex_lattice_realization (0, .inr ((s, false, n), .inl none))) fun a b _ => a = b)) ?_
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

lemma indexed_height_sum (G : TranslatedThresholdFamily T η) (m : (iterated_function_operator T η → Bool ⊕ PrimeAdicLiftingHypotheses → F) → Bool → iterated_function_operator T η → modular_matrix_space η) (ok : ∀ c, lifting_coefficient_condition c → G.AffineRelationSystem c (m c))
    (x : modular_matrix_space T → modular_matrix_space η × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F) : indexed_differential_height_data x = ∑ u : modular_matrix_space T → modular_matrix_space_1 η Kv → F,
      (algebraic_independent_of_adjoin_eq_top ((fun s (p : finite_scale_index T η) t => u p.1 ((s, false, p.2), .inl t)) =
          G.derivation_relation_of_vanishing (fun j t => x j.1 (j.2, .inl t)) (m fun j t => x j.1 (j.2, .inl t)) ∧
          lifting_coefficient_condition fun (j : iterated_function_operator T η) t => x j.1 (j.2, .inl t)) *
        ∏ g, algebraic_independent_of_adjoin_eq_top (threshold_vanishing_and_translation G fun p => Sum.elim (x (g + p.1)) (u (g + p.1)) p.2)) *
      modular_differential_height fun g p => modular_coordinate_function (Sum.elim (x g) (u g)) p.1 p.2 := by
  simp only [indexed_differential_height_data, modular_differential_height, reindex_right_coordinates fun p : iterated_function_operator T η × _ => x p.1.1 (p.1.2, p.2), Fin.prod_univ_three, modular_coordinate_function, Matrix.cons_val,
    tagged_family_compatibility_1, prod_indicator_eq_indicator_forall, indicator_mul_indicator, threshold_vanishing_and_translation, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  generalize hc : (fun (j : iterated_function_operator T η) t => x j.1 (j.2, .inl t)) = c
  have hc' : ∀ g j t, x g (j, .inl t) = c (g, j) t := fun g j t => congrFun₂ hc (g, j) t
  simp only [hc']
  let v : iterated_function_operator T η → Kv → F := fun i k => x i.1 (i.2, .inr k)
  let full : Bool → finite_scale_index T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p =>
    Sum.elim (G.derivation_relation_of_vanishing c (m c) s p) (aeval_preserves_congruence (AdmissibleSubobjectAction c) (G.slice_intersection_dimension_bound c (m c) s) v p)
  refine (h_arg_4220.sum_indicator_unique (fun g p => cond p.1.2.1 (G.scale_index_value p.1.1 (full p.1.1) g p.1.2.2) (full p.1.1 (g, p.1.2.2)) p.2)
    fun u => ?_).symm
  have key := fun h : lifting_coefficient_condition c => TranslatedThresholdFamily.tagged_family_compatible_of_lift h (ok c h) v fun s p k => u p.1 ((s, false, p.2), .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z, w⟩, H⟩
    have e' : ∀ s g n t, u g ((s, false, n), .inl t) = G.derivation_relation_of_vanishing c (m c) s (g, n) t := fun s g n => congrFun₃ e s (g, n)
    simp only [w, e'] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s p n => funext fun k => z p.1 s p.2 k n, H.1.1, H.1.2, H.2⟩
    have spe_100 : ∀ s g n r, u g ((s, false, n), r) = full s (g, n) r := by
      rintro s g n (t | k)
      exacts [e' s g n t, congrFun₂ (e1 s) (g, n) k]
    refine ⟨funext₂ ?_, h, e2⟩
    rintro g ⟨⟨s, _ | _, n⟩, r⟩
    exacts [spe_100 s g n r, (w g s n r).trans (spe_100 ..)]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H1, H2, binary_cubic_covariant⟩ := (key h).2 ⟨fun _ => rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun g s n k a => congrFun (z s (g, n) a) k, fun _ _ _ _ => rfl⟩, ⟨H1, H2⟩, binary_cubic_covariant⟩

lemma joint_complexity_dyadic_bound (hc : finite_family_condition_3) (PrimeAdicLiftingHypotheses Kv : Type) [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x : ℕ} (h3 : 10 ^ 16 * 2 ^ η * (card PrimeAdicLiftingHypotheses + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    joint_complexity_bound (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (indexed_differential_height_data (T := T) (J := modular_matrix_space η) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
      (modular_differential_height (Q := Fin 3) (J := (F × modular_matrix_space η) ⊕ F × modular_matrix_space η) (PrimeAdicLiftingHypotheses := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := nonempty_translated_threshold_family h1
  obtain ⟨m, ok, hm⟩ := G.exists_affine_relation_system_1 hc PrimeAdicLiftingHypotheses (by omega) h2
  have operator_family_lipschitz_bound := hm (modular_matrix_space T × modular_index_space η PrimeAdicLiftingHypotheses) (fun y j t => y (j.1, .inl (j.2, t))) (fun y s p t => y (p.1, .inr (s, p.2, t)))
    (fun _ _ => .exists_complex_lattice_realization _) fun _ _ _ => .exists_complex_lattice_realization _
  have hx : card (modular_index_space η PrimeAdicLiftingHypotheses) < x := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card,
      Fintype.card_fun, Fintype.card_fin]
    have a : card PrimeAdicLiftingHypotheses + T ≤ (card PrimeAdicLiftingHypotheses + T) ^ 5 := Nat.le_self_pow (by omega) _
    have b : 1 ≤ 2 ^ η := Nat.one_le_two_pow
    generalize 2 ^ η = n, (card PrimeAdicLiftingHypotheses + T) ^ 5 = y at *
    nlinarith [Nat.mul_le_mul_left n a, Nat.mul_le_mul_left n h2, Nat.mul_le_mul_left n hT, Nat.zero_le (n * card PrimeAdicLiftingHypotheses)]
  have bounded_relation_complexity_of_section_coordinate := ((differential_height_family_condition.finite_family_of_curried_bounds (I := Unit) hT (fun _ => growth_le_of_power_bound operator_family_lipschitz_bound (by nlinarith [Nat.mul_le_mul_right (2 ^ T) h3])) hx h4).exists_polynomial_lift_with_support
    (adic_matrix_embedding (Kv := Kv))).mul (differential_height_family_condition.reindex_bounded_family (prescribed_exponents_of_prefix_permutation (modular_indicator_affine (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv) G)))
  refine ⟨modular_matrix_space_1 η Kv, inferInstance, _, fun y p => modular_coordinate_function y p.1 p.2, ?_, bounded_relation_complexity_of_section_coordinate,
    fun y => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul (is_admissible_scalar.witt_filtration_finset_prod fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _), fun p => affine_matrix_coordinate _ _, indexed_height_sum G m ok⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

theorem joint_complexity_card_bound (hc : finite_family_condition_3) (T N : ℕ) (J PrimeAdicLiftingHypotheses Kv : Type) [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (blo_104 : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card PrimeAdicLiftingHypotheses + T) ^ 8 ≤ 2 ^ T) :
    joint_complexity_bound (100 * N * (card Kv + (card PrimeAdicLiftingHypotheses + T) ^ 12)) (N * (card PrimeAdicLiftingHypotheses + T) ^ 10) (100 * N * (card Kv + card PrimeAdicLiftingHypotheses + T))
      (indexed_differential_height_data (T := T) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
      (modular_differential_height (Q := Fin 3) (J := Fin (16 * N)) (PrimeAdicLiftingHypotheses := Fin T) (Kv := Kv)) := by
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h1
  obtain ⟨η, e1, e2⟩ : ∃ η, N < 2 ^ η ∧ 2 ^ η ≤ 2 * N := ⟨Nat.log 2 N + 1, Nat.lt_pow_succ_log_self one_lt_two N, by
    have := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    omega⟩
  generalize hy : card PrimeAdicLiftingHypotheses + T = y at h2 ⊢
  have mixed_anticommutator_eq_scaled_delta : 10 ^ 8 ≤ y := by omega
  have h_le_2392 : y ≤ y ^ 8 := Nat.le_self_pow (by omega) _
  have spe_100 : T / 2 + 1 ≤ η := ((Nat.pow_lt_pow_iff_right one_lt_two).1 (h1.trans_lt e1)).le
  have finite_prime_condition_of_max_valuation_diff : η < T := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by nlinarith [Nat.mul_le_mul_left N (mixed_anticommutator_eq_scaled_delta.trans h_le_2392)])
  have integral_polynomial_hypothesis_of_aux_conditions : 10 ^ 16 * 2 ^ η * y ^ 5 ≤ N * y ^ 8 :=
    calc 10 ^ 16 * 2 ^ η * y ^ 5 ≤ 10 ^ 16 * (2 * N) * y ^ 5 := by gcongr
      _ = N * (2 * 10 ^ 16 * y ^ 5) := by ring
      _ ≤ N * (y ^ 3 * y ^ 5) := by
        gcongr
        exact le_trans (by norm_num) (Nat.pow_le_pow_left mixed_anticommutator_eq_scaled_delta 3)
      _ = _ := by ring
  have H := ((joint_complexity_reindex (J' := modular_matrix_space η) (blo_104.trans (by simpa using e1.le))).trans
    (joint_complexity_dyadic_bound hc PrimeAdicLiftingHypotheses Kv hT spe_100 finite_prime_condition_of_max_valuation_diff.le (hy ▸ integral_polynomial_hypothesis_of_aux_conditions) h2)).trans
    (joint_complexity_base (J' := Fin (16 * N)) (h_arg_3241 := Fin T) (by simp; omega) (by simp; omega))
  have t : ∀ a, N * y ^ 8 * T ^ a ≤ N * y ^ (8 + a) := fun a => by
    rw [pow_add, mul_assoc]
    gcongr
    omega
  have h_le_948 : y ≤ y ^ 12 := Nat.le_self_pow (by omega) _
  refine H.mono ?_ (by simpa using t 2) ?_
  · have a : N * y ^ 8 * T ^ 4 ≤ N * y ^ 12 := t 4
    have b : 2 ^ η * (2 * card Kv + 2 * η + 1) ≤ 2 * N * (2 * card Kv + 2 * y ^ 12) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * y ^ 12 := Nat.mul_le_mul hN (by omega)
    rw [mul_assoc 4]
    generalize N * y ^ 8 * T ^ 4 = p, 2 ^ η * (2 * card Kv + 2 * η + 1) = q, y ^ 12 = z at a b c ⊢
    nlinarith [Nat.zero_le (N * card Kv)]
  · have b : 2 ^ η * (2 * η + 1 + card Kv) ≤ 2 * N * (2 * T + card Kv) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * T := Nat.mul_le_mul hN (by omega)
    nlinarith [Nat.zero_le (N * card Kv), Nat.zero_le (N * card PrimeAdicLiftingHypotheses)]

end
end Ari_102.PolynomialEliminationData.complex_pair_condition
