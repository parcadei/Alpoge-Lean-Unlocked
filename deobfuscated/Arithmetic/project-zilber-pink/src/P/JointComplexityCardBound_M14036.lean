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

private lemma depends_on_one_coordinate_ite {ι : Type} {c : Prop} [Decidable c] {f g : (ι → F) → F} (hf : depends_on_one_coordinate f) (hg : depends_on_one_coordinate g) :
    depends_on_one_coordinate fun x => if c then f x else g x := by
  by_cases h : c <;> simpa [h]

lemma affine_matrix_coordinate (q p) : depends_on_one_coordinate fun x : adic_lifting_data η PrimeAdicLiftingHypotheses Kv → F => modular_coordinate_function x q p := by
  have : Nonempty (adic_lifting_data η PrimeAdicLiftingHypotheses Kv) := ⟨.inl (0, .inl (.inl true))⟩
  fin_cases q <;> refine coordinate_dependency_compatibility (fun n => ?_) (fun n => ?_) (fun n k => ?_) (fun n k => ?_) p <;>
    rcases n with n | n <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
    first
    | exact depends_on_one_coordinate.exists_complex_lattice_realization _
    | exact depends_on_one_coordinate.const _
    | exact depends_on_one_coordinate_ite (depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.const _)
    | (cases k <;> first | exact depends_on_one_coordinate.exists_complex_lattice_realization _ | exact depends_on_one_coordinate.const _)

variable [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv]

def threshold_vanishing_and_translation (G : TranslatedThresholdFamily T η) (y : modular_matrix_space T × adic_lifting_data η PrimeAdicLiftingHypotheses Kv → F) : Prop := ∀ (s : Bool) (n : F × modular_matrix_space η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.valuation_of_directional_difference s n.2, .inr ((s, false, n), r))

lemma modular_indicator_affine (G : TranslatedThresholdFamily T η) :
    joint_weight_filtration (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : modular_matrix_space T × adic_lifting_data η PrimeAdicLiftingHypotheses Kv → F => algebraic_independent_of_adjoin_eq_top (threshold_vanishing_and_translation G y) := by
  have h (j : Bool × F × modular_matrix_space η) := joint_weight_filtration_and
    (joint_weight_filtration_forall fun k : Kv => joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (ι := modular_matrix_space T × adic_lifting_data η PrimeAdicLiftingHypotheses Kv) (0, .inr ((j.1, false, j.2), .inl none)))
      (depends_on_one_coordinate.exists_complex_lattice_realization (0, .inr ((j.1, false, j.2), .inr k))) (depends_on_one_coordinate.exists_complex_lattice_realization (0, .inr ((j.1, false, j.2), .inl none)))
      fun a b _ => a ≠ 1 → b = 0)
    (joint_weight_filtration_forall fun r : Option (Bool × Fin η) ⊕ Kv =>
      joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (ι := modular_matrix_space T × adic_lifting_data η PrimeAdicLiftingHypotheses Kv) (0, .inr ((j.1, true, j.2), r)))
        (depends_on_one_coordinate.exists_complex_lattice_realization (G.valuation_of_directional_difference j.1 j.2.2, .inr ((j.1, false, j.2), r))) (depends_on_one_coordinate.exists_complex_lattice_realization (0, .inr ((j.1, true, j.2), r)))
        fun a b _ => a = b)
  refine (joint_weight_filtration_forall h).mono (le_of_eq ?_) fun y => ?_
  · simp [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, ZMod.card]
    ring
  · simp only [threshold_vanishing_and_translation, Prod.forall]

lemma indexed_height_sum (G : TranslatedThresholdFamily T η) (m : (iterated_function_operator T η → Bool ⊕ PrimeAdicLiftingHypotheses → F) → Bool → iterated_function_operator T η → modular_matrix_space η) (ok : ∀ c, lifting_coefficient_condition c → G.AffineRelationSystem c (m c))
    (x : modular_matrix_space T → modular_matrix_space η × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F) : indexed_differential_height_data x = ∑ u : modular_matrix_space T → modular_matrix_space_1 η Kv → F,
      (algebraic_independent_of_adjoin_eq_top ((fun s (p : finite_scale_index T η) t => u p.1 ((s, false, p.2), .inl t)) =
          G.derivation_relation_of_vanishing (fun j t => x j.1 (j.2, .inl t)) (m fun j t => x j.1 (j.2, .inl t)) ∧
          lifting_coefficient_condition fun (j : iterated_function_operator T η) t => x j.1 (j.2, .inl t)) *
        ∏ g, algebraic_independent_of_adjoin_eq_top (threshold_vanishing_and_translation G fun p => Sum.elim (x (g + p.1)) (u (g + p.1)) p.2)) *
      modular_differential_height fun g p => modular_coordinate_function (Sum.elim (x g) (u g)) p.1 p.2 := by
  rw [indexed_differential_height_data, reindex_right_coordinates]
  simp only [modular_differential_height, Fin.prod_univ_three, modular_coordinate_function, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, tagged_family_compatibility_1, prod_indicator_eq_indicator_forall, ← indicator_and_1, Sum.elim_inl, Sum.elim_inr]
  let c : iterated_function_operator T η → Bool ⊕ PrimeAdicLiftingHypotheses → F := fun j t => x j.1 (j.2, .inl t)
  let v : iterated_function_operator T η → Kv → F := fun i k => x i.1 (i.2, .inr k)
  let full : Bool → finite_scale_index T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p =>
    Sum.elim (G.derivation_relation_of_vanishing c (m c) s p) (aeval_preserves_congruence (AdmissibleSubobjectAction c) (G.slice_intersection_dimension_bound c (m c) s) v p)
  let u₀ : modular_matrix_space T → modular_matrix_space_1 η Kv → F := fun g q =>
    cond q.1.2.1 (G.scale_index_value q.1.1 (full q.1.1) g q.1.2.2) (full q.1.1 (g, q.1.2.2)) q.2
  refine (h_arg_4220.sum_indicator_unique u₀ fun u => ?_).symm
  constructor
  · rintro ⟨⟨⟨h_loc_18609, h_loc_15804⟩, hw⟩, hp⟩
    have hc : ∀ s g n t, u g ((s, false, n), .inl t) = G.derivation_relation_of_vanishing c (m c) s (g, n) t := fun s g n t =>
      congrFun (congrFun (congrFun h_loc_18609 s) (g, n)) t
    have hr : ∀ s g n r, u g ((s, true, n), r) = u (g + G.valuation_of_directional_difference s n.2) ((s, false, n), r) := fun s g n r => by
      simpa only [add_zero, Sum.elim_inr] using (hw g s n).2 r
    have h0 : ∀ s g n k, G.derivation_relation_of_vanishing c (m c) s (g, n) none ≠ 1 → u g ((s, false, n), .inr k) = 0 := fun s g n k h => by
      have := (hw g s n).1 k
      simp only [add_zero, Sum.elim_inr, hc] at this
      exact this h
    have key := (TranslatedThresholdFamily.tagged_family_compatible_of_lift h_loc_15804 (ok c h_loc_15804) v fun s p k => u p.1 ((s, false, p.2), .inr k)).1
      ⟨fun s p h => funext fun k => h0 s p.1 p.2 k h, fun g => ?_, fun g => ?_, fun g => ?_⟩
    rotate_left
    · have := (hp g).1.1
      simp only [hc] at this
      exact this
    · have := (hp g).1.2
      simp only [hr, hc] at this
      exact this
    · have := (hp g).2
      simp only [hr, hc] at this
      exact this
    refine ⟨funext fun g => funext fun q => ?_, h_loc_15804, key.2⟩
    obtain ⟨⟨s, b, n⟩, r⟩ := q
    have e : ∀ g, u g ((s, false, n), r) = full s (g, n) r := fun g => by
      rcases r with t | k
      · exact hc s g n t
      · exact congrFun (congrFun (key.1 s) (g, n)) k
    cases b
    · exact e g
    · rw [hr]
      exact e _
  · rintro ⟨rfl, h_loc_15804, hmt⟩
    obtain ⟨h0, h1, h2, h3⟩ :=
      (TranslatedThresholdFamily.tagged_family_compatible_of_lift h_loc_15804 (ok c h_loc_15804) v fun s => aeval_preserves_congruence (AdmissibleSubobjectAction c) (G.slice_intersection_dimension_bound c (m c) s) v).2 ⟨fun _ => rfl, hmt⟩
    refine ⟨⟨⟨rfl, h_loc_15804⟩, fun g s n => ⟨fun k h => ?_, fun r => ?_⟩⟩, fun g => ⟨⟨h1 g, h2 g⟩, h3 g⟩⟩
    · simp only [add_zero, Sum.elim_inr] at h ⊢
      exact congrFun (h0 s (g, n) h) k
    · simp only [add_zero, Sum.elim_inr]
      rfl

lemma joint_complexity_dyadic_bound (hc : finite_family_condition_3) (PrimeAdicLiftingHypotheses Kv : Type) [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x : ℕ} (h3 : 10 ^ 16 * 2 ^ η * (card PrimeAdicLiftingHypotheses + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    joint_complexity_bound (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (indexed_differential_height_data (T := T) (J := modular_matrix_space η) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
      (modular_differential_height (Q := Fin 3) (J := (F × modular_matrix_space η) ⊕ F × modular_matrix_space η) (PrimeAdicLiftingHypotheses := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := nonempty_translated_threshold_family h1
  obtain ⟨m, hm, hpc⟩ := G.exists_affine_relation_system_1 hc PrimeAdicLiftingHypotheses (by omega) h2
  have hy : card PrimeAdicLiftingHypotheses + T ≤ (card PrimeAdicLiftingHypotheses + T) ^ 5 := Nat.le_self_pow (by norm_num) _
  have hK : card (modular_index_space η PrimeAdicLiftingHypotheses) < x := calc
    card (modular_index_space η PrimeAdicLiftingHypotheses) = 2 ^ η * (2 + card PrimeAdicLiftingHypotheses + 4 * (2 * η + 1)) := by
      simp [modular_index_space, Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_option]
      ring
    _ ≤ 2 ^ η * (15 * (card PrimeAdicLiftingHypotheses + T)) := Nat.mul_le_mul_left _ (by omega)
    _ < 2 ^ η * (10 ^ 16 * (card PrimeAdicLiftingHypotheses + T) ^ 5) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ hy)) (by positivity)
    _ = 10 ^ 16 * 2 ^ η * (card PrimeAdicLiftingHypotheses + T) ^ 5 := by ring
    _ ≤ x := h3
  have hle : 10 ^ 16 * (2 ^ T * 2 ^ η) * (card PrimeAdicLiftingHypotheses + T) ^ 5 ≤ x * 2 ^ T := by
    rw [show 10 ^ 16 * (2 ^ T * 2 ^ η) * (card PrimeAdicLiftingHypotheses + T) ^ 5 = 2 ^ T * (10 ^ 16 * 2 ^ η * (card PrimeAdicLiftingHypotheses + T) ^ 5) by ring,
      mul_comm x]
    exact Nat.mul_le_mul_left _ h3
  have h_loc_18609 := hpc (modular_matrix_space T × modular_index_space η PrimeAdicLiftingHypotheses) (fun z j t => z (j.1, .inl (j.2, t)))
    (fun z s p t => z (p.1, .inr (s, p.2, t))) (fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
  refine ⟨modular_matrix_space_1 η Kv, inferInstance, fun y : modular_matrix_space T → adic_lifting_data η PrimeAdicLiftingHypotheses Kv → F =>
      algebraic_independent_of_adjoin_eq_top ((fun s (p : finite_scale_index T η) t => y p.1 (.inr ((s, false, p.2), .inl t))) =
              G.derivation_relation_of_vanishing (fun j t => y j.1 (.inl (j.2, .inl t))) (m fun j t => y j.1 (.inl (j.2, .inl t))) ∧
        lifting_coefficient_condition fun (j : iterated_function_operator T η) t => y j.1 (.inl (j.2, .inl t))) * ∏ g, algebraic_independent_of_adjoin_eq_top (threshold_vanishing_and_translation G fun p => y (g + p.1) p.2),
    fun y p => modular_coordinate_function y p.1 p.2, le_of_eq ?_, ?_, fun y => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul (is_admissible_scalar.witt_filtration_finset_prod fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _),
    fun _ => affine_matrix_coordinate _ _, fun y => indexed_height_sum G m hm y⟩
  · simp [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_option]
    ring
  · exact ((differential_height_family_condition.finite_family_of_curried_bounds hT (fun _ => growth_le_of_power_bound h_loc_18609 hle) hK h4).exists_polynomial_lift_with_support adic_matrix_embedding).mul (differential_height_family_condition.reindex_bounded_family (prescribed_exponents_of_prefix_permutation (modular_indicator_affine G)))

theorem joint_complexity_card_bound (hc : finite_family_condition_3) (T N : ℕ) (J PrimeAdicLiftingHypotheses Kv : Type) [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (blo_104 : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card PrimeAdicLiftingHypotheses + T) ^ 8 ≤ 2 ^ T) :
    joint_complexity_bound (100 * N * (card Kv + (card PrimeAdicLiftingHypotheses + T) ^ 12)) (N * (card PrimeAdicLiftingHypotheses + T) ^ 10) (100 * N * (card Kv + card PrimeAdicLiftingHypotheses + T))
      (indexed_differential_height_data (T := T) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
      (modular_differential_height (Q := Fin 3) (J := Fin (16 * N)) (PrimeAdicLiftingHypotheses := Fin T) (Kv := Kv)) := by
  have hN : 1 ≤ N := le_trans Nat.one_le_two_pow h1
  have h_loc_16076 : 4 ≤ (card PrimeAdicLiftingHypotheses + T) ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have hA1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hA2 : 2 ^ (Nat.log 2 N + 1) ≤ 2 * N := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    omega
  have h_le_3447 : T / 2 + 1 ≤ Nat.log 2 N + 1 := by
    have := Nat.le_log_of_pow_le (by norm_num) h1
    omega
  have h_loc_13417 : Nat.log 2 N + 1 < T := by
    have h4 : N * 4 ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ h_loc_16076) h2
    have e : 2 ^ T = 2 ^ (T - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega : N ≠ 0) (show N < 2 ^ (T - 1) by omega)
    omega
  generalize Nat.log 2 N + 1 = η at hA1 hA2 h_le_3447 h_loc_13417
  set y := card PrimeAdicLiftingHypotheses + T with hy
  have h_loc_2078 : T ≤ y := by omega
  have hx3 : 10 ^ 16 * 2 ^ η * y ^ 5 ≤ N * y ^ 8 := calc
    10 ^ 16 * 2 ^ η * y ^ 5 ≤ 10 ^ 16 * (2 * N) * y ^ 5 := by gcongr
    _ = N * (2 * 10 ^ 16) * y ^ 5 := by ring
    _ ≤ N * y ^ 3 * y ^ 5 := by
      gcongr
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ^ 8 ≤ y) 3)
    _ = N * y ^ 8 := by ring
  refine joint_complexity_bound.mono (((joint_complexity_reindex ?_).trans (joint_complexity_dyadic_bound hc PrimeAdicLiftingHypotheses Kv hT h_le_3447 h_loc_13417.le hx3 h2)).trans (joint_complexity_base ?_ ?_)) ?_ ?_ ?_
  · simp [ZMod.card]
    omega
  · simp [ZMod.card]
    omega
  · simp
    omega
  · have e1 : N * y ^ 8 * T ^ 4 ≤ N * y ^ 12 := calc
      N * y ^ 8 * T ^ 4 ≤ N * y ^ 8 * y ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_loc_2078 4)
      _ = N * y ^ 12 := by ring
    have e2 : 4 * 2 ^ η * (2 * card Kv + 2 * η + 1) ≤ 4 * (2 * N) * (2 * card Kv + 2 * T + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hA2) (by omega)
    have spe_100 : N * T ≤ N * y ^ 12 := Nat.mul_le_mul_left _ (le_trans h_loc_2078 (Nat.le_self_pow (by norm_num) _))
    have finite_prime_condition_of_max_valuation_diff : N ≤ N * y ^ 12 := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  · simp only [zero_add, add_zero]
    calc N * y ^ 8 * T ^ 2 ≤ N * y ^ 8 * y ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_loc_2078 2)
      _ = N * y ^ 10 := by ring
  · have integral_polynomial_hypothesis_of_aux_conditions : 8 * 2 ^ η * (2 * η + 1 + card Kv) ≤ 8 * (2 * N) * (2 * T + 1 + card Kv) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hA2) (by omega)
    have eval_zero_combination_eq_sq : N ≤ N * T := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith

end
end Ari_102.PolynomialEliminationData.complex_pair_condition
