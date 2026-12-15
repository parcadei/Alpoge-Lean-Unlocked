module

public import P.ExistsPolynomialLiftWithSupport_M32581

@[expose] public section

namespace Ari_102.PolynomialEliminationData.SeparatedPrimeScales
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {R X complex_scalar_tuple_condition V : Type} [Fintype X] [Fintype complex_scalar_tuple_condition] [Fintype V] {J γ : ℕ}

lemma mem_iff_exists_enumeration {S : complex_scalar_tuple_condition → Prop} {n : ℕ} (h : common_zero_iff_of_span_eq S ≤ n) (j : complex_scalar_tuple_condition) :
    S j ↔ ∃ s : Fin n, height_bound_of_cm_count S s = some j := by
  exact ⟨fun hj => ⟨⟨_, (submodule_indices_lt hj).trans_le h⟩, lookup_eq_some_iff_1.2 ⟨hj, rfl⟩⟩, fun ⟨_, e⟩ => (lookup_eq_some_iff_1.1 e).1⟩

lemma height_lookup_injective {S : complex_scalar_tuple_condition → Prop} {i i' : ℕ} {j : complex_scalar_tuple_condition} (h : height_bound_of_cm_count S i = some j)
    (h' : height_bound_of_cm_count S i' = some j) : i = i' := by
  exact (lookup_eq_some_iff_1.1 h).2.symm.trans (lookup_eq_some_iff_1.1 h').2

def EncodingSizeBounds (γ : ℕ) (ac : Bool → complex_scalar_tuple_condition → Prop) (j : ℕ) : Prop := ∀ b, common_zero_iff_of_span_eq (ac b) ≤ 2 ^ j * cond b 1 γ
def PolynomialListBounds (γ : ℕ) (ac : X → Bool → complex_scalar_tuple_condition → Prop) (j : ℕ) (v : X) : Prop :=
  EncodingSizeBounds γ (ac v) j ∧ (j = 0 ∨ ¬ EncodingSizeBounds γ (ac v) (j - 1))
def select_player_value (γ : ℕ) (ac : X → Bool → complex_scalar_tuple_condition → Prop) (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)]
    (p : Σ j, Pl j) :
    Option X := height_bound_of_cm_count (PolynomialListBounds γ ac p.1) (Fintype.equivFin _ p.2)

lemma EncodingSizeBounds.mono {ac : Bool → complex_scalar_tuple_condition → Prop} {i j : ℕ} (H : EncodingSizeBounds γ ac i) (h : i ≤ j) : EncodingSizeBounds γ ac j := by
  exact fun b => (H b).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos h))

variable {ac : X → Bool → complex_scalar_tuple_condition → Prop} {Pl : Fin (J + 1) → Type} [∀ j, Fintype (Pl j)]

lemma PolynomialListBounds.plane_interpolation_bound {i j : ℕ} {v : X} (hi : PolynomialListBounds γ ac i v) (hj : PolynomialListBounds γ ac j v) : i = j := by
  by_contra eva_108
  rcases Nat.lt_or_gt_of_ne eva_108 with l | l
  · exact hj.2.resolve_left (by omega) (hi.1.mono (by omega))
  · exact hi.2.resolve_left (by omega) (hj.1.mono (by omega))

lemma exists_polynomial_list_index (hγ : 1 ≤ γ) (h1 : card complex_scalar_tuple_condition ≤ 2 ^ J) (v : X) : ∃ j : Fin (J + 1), PolynomialListBounds γ ac j v := by
  have blo_104 : EncodingSizeBounds γ (ac v) J := fun b =>
    (card_le_univ _).trans (h1.trans (Nat.le_mul_of_pos_right _ (by cases b <;> simp; omega)))
  refine ⟨⟨Nat.find ⟨J, blo_104⟩, Nat.lt_succ_of_le (Nat.find_min' _ blo_104)⟩, Nat.find_spec ⟨J, blo_104⟩, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find ⟨J, blo_104⟩) with h | h
  exacts [.inl h, .inr (Nat.find_min _ (Nat.sub_lt h one_pos))]

lemma PolynomialListBounds.log_terms_le_fractional_powers {j : ℕ} {v : X} (h : PolynomialListBounds γ ac j v) :
    2 ^ j * γ ≤ 2 * (γ * (1 + common_zero_iff_of_span_eq (ac v true)) + common_zero_iff_of_span_eq (ac v false)) := by
  obtain ⟨h1, h | h⟩ := h
  · subst h; simp; nlinarith
  cases j with
  | zero => exact absurd h1 h
  | succ k =>
    simp only [EncodingSizeBounds, not_forall, not_le, Nat.add_sub_cancel] at h
    obtain ⟨_ | _, h⟩ := h <;> simp [pow_succ] at h ⊢ <;> nlinarith

lemma sum_polynomial_list_bound (j : ℕ) :
    common_zero_iff_of_span_eq (PolynomialListBounds γ ac j) * (2 ^ j * γ) ≤ 2 * ∑ v, (γ * (1 + common_zero_iff_of_span_eq (ac v true)) + common_zero_iff_of_span_eq (ac v false)) := by
  unfold common_zero_iff_of_span_eq
  rw [card_eq_sum_ones, sum_mul, mul_sum]
  simp only [one_mul]
  exact (sum_le_sum fun v wed_100 => PolynomialListBounds.log_terms_le_fractional_powers (by simpa using wed_100)).trans
    (sum_le_sum_of_subset (filter_subset _ _))

lemma size_le_of_select_player {p : Σ j, Pl j} {v : X} (h : select_player_value γ ac Pl p = some v) (b : Bool) :
    common_zero_iff_of_span_eq (ac v b) ≤ 2 ^ p.1.1 * cond b 1 γ := by
  exact (lookup_eq_some_iff_1.1 h).1.1 b

lemma exists_unique_player (hγ : 1 ≤ γ) (h1 : card complex_scalar_tuple_condition ≤ 2 ^ J)
    (h3 : ∀ j, 2 * ∑ v, (γ * (1 + common_zero_iff_of_span_eq (ac v true)) + common_zero_iff_of_span_eq (ac v false)) ≤ card (Pl j) * (2 ^ j.1 * γ))
    (v : X) :
    ∃! p, select_player_value γ ac Pl p = some v := by
  obtain ⟨j, hj⟩ := exists_polynomial_list_index (ac := ac) hγ h1 v
  have hc := Nat.le_of_mul_le_mul_right ((sum_polynomial_list_bound j).trans (h3 j))
    (Nat.mul_pos (Nat.two_pow_pos _) hγ)
  refine ⟨⟨j, (Fintype.equivFin _).symm ⟨_, (submodule_indices_lt hj).trans_le hc⟩⟩, lookup_eq_some_iff_1.2 ⟨hj, by simp⟩, ?_⟩
  rintro ⟨j', x⟩ h
  obtain rfl := Fin.ext (PolynomialListBounds.plane_interpolation_bound (lookup_eq_some_iff_1.1 h).1 hj)
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  exact (Fintype.equivFin _).injective (Fin.ext (by simpa using (lookup_eq_some_iff_1.1 h).2.symm))

set_option maxHeartbeats 2000000 in
lemma ass_100 {N q σ : ℕ} [Fact (2 ≤ q)] (ac : (R → F) → X → Bool → complex_scalar_tuple_condition → Prop)
    (eigenvalue_valuation_eq_of_integral_left_mul : (R → F) → X → complex_scalar_tuple_condition → V → F)
    (ha : ∀ v b j, Mie_100 q fun κ (_ : Unit) => algebraic_independent_of_adjoin_eq_top (ac κ v b j))
    (wed_100 : ∀ v j k, Mie_100 q fun κ (_ : Unit) => eigenvalue_valuation_eq_of_integral_left_mul κ v j k)
    (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (hγ : 1 ≤ γ) (h1 : card complex_scalar_tuple_condition ≤ 2 ^ J)
    (h2 : ∀ j, card (Pl j) ≤ N)
    (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q) (abv_100 : card V ≤ q) (h7 : σ ≤ q) (h_loc_9582 : 10 ^ 5 ≤ q)
    (h_loc_102 : 2 * N ≤ 2 ^ σ) (hlo_156 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    Mie_100 (N * q ^ 100) fun κ (y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V) =>
      (select_player_value γ (ac κ) Pl y.1).elim 0 fun v =>
        (height_bound_of_cm_count (ac κ v y.2.1) y.2.2.1).elim 0 (eigenvalue_valuation_eq_of_integral_left_mul κ v) y.2.2.2 := by
  have h_loc_20698 : 100000 ≤ q := by simpa using h_loc_9582
  have hn : 2 ^ J ≤ 2 ^ J * γ := Nat.le_mul_of_pos_right _ hγ
  have blo_104 : J < 2 ^ J := Nat.lt_two_pow_self
  have orbit_height : ∀ m, m ≤ J → ∀ b,
      (Fin.ofNat (2 ^ J * γ + 1) (2 ^ m * cond b 1 γ) : ℕ) = 2 ^ m * cond b 1 γ := fun m h b =>
    Nat.mod_eq_of_lt (by
      have := Nat.mul_le_mul (ana_101 h) (show cond b 1 γ ≤ γ by cases b <;> simp [hγ]); omega)
  have extend_with_witnesses := Mie_100.lie_100 (s := q) (g := fun κ (t : X × complex_scalar_tuple_condition × (Bool ⊕ Option V)) =>
      t.2.2.elim (fun b => algebraic_independent_of_adjoin_eq_top (ac κ t.1 b t.2.1)) fun (o : Option V) =>
        o.elim 1 (eigenvalue_valuation_eq_of_integral_left_mul κ t.1 t.2.1)) fun
    | (v, j, .inl b) => ha v b j
    | (_, _, .inr none) => (Mie_100.lie_101 (ι := R) (κ := Empty) nofun fun _ => 1).le (by simp; omega)
        fun _ => rfl
    | (v, j, .inr (some k)) => wed_100 v j k
  have assemble_complex_blocks := Mie_100.lie_100 fun t : (X × Fin (J + 1)) ⊕ (X × Bool) × Fin (2 ^ J * γ + 1) × Option V =>
    Mie_100.lie_101 (t.elim (fun vj e => ((vj.1, e.1),
      Fin.ofNat (2 ^ J * γ + 1) (2 ^ cond e.2 vj.2.1 (vj.2.1 - 1) * cond e.1 1 γ), none))
      fun p _ => p)
      (t.elim (fun vj y => algebraic_independent_of_adjoin_eq_top ((∀ b, y (b, true) = 0) ∧ (vj.2.1 = 0 ∨ ¬ ∀ b, y (b, false) = 0)))
        fun _ y => y (true, true))
  have bounded_integral_relation_of_rational := Mie_100.lie_100 fun y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V =>
    Mie_100.lie_101 (fun _ : Unit => (y.1.1, (Fintype.equivFin _ y.1.2).castLE (h2 _), y.2)) fun z => z ()
  refine ((((extend_with_witnesses.comp (Mie_100.wei_100 fun vb : X × Bool => Mie_100.lie_word_functional_of_card_bound (V := Option V) (σ := σ)
    (n := 2 ^ J * γ + 1) (by omega) (fun j => (vb.1, j, .inl vb.2)) fun j o =>
    (vb.1, j, .inr o))).comp
    assemble_complex_blocks).comp (Mie_100.wei_100 fun j : Fin (J + 1) => Mie_100.lie_word_functional_of_card_bound (V := Bool × Fin (2 ^ J * γ + 1) × V) (σ := σ)
    (n := N) (by omega) (fun v => .inl (v, j)) fun v t => .inr ((v, t.1), t.2.1, some t.2.2))).comp
    bounded_integral_relation_of_rational).le ?_ ?_
  · have h_le_8361 : J + 1 ≤ q := by omega
    have hs : ∑ j, card (Pl j) ≤ N * q ^ 1 :=
      (sum_le_sum fun j _ => h2 j).trans (by simp; nlinarith)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_sigma, Fintype.card_unit, Nat.reducePow, Nat.reduceMul] at hs ⊢
    generalize ∑ j, card (Pl j) = P at hs ⊢
    have h_loc_24784 : card complex_scalar_tuple_condition ≤ q := by omega
    generalize 2 ^ J * γ = g at h5 ⊢
    have one : 1 ≤ q ^ 1 := valuation_mul_le_of_le_one_1 (by omega)
    have definable_formula_exists_arrays : 2 ≤ q ^ 1 := valuation_mul_le_of_le_one_1 (by omega)
    have h_le_557 : g + 1 ≤ q ^ 1 := valuation_mul_le_of_le_one_1 h5
    have map_symplectic_form_1 : J + 1 ≤ q ^ 1 := valuation_mul_le_of_le_one_1 h_le_8361
    have normal_level_polynomial_bound : 100000 ≤ q ^ 1 := valuation_mul_le_of_le_one_1 h_loc_20698
    have h_loc_17834 := normalized_inverse_data_add_1 (valuation_mul_le_of_le_one_1 abv_100) one
    have rescaled_profile := normalized_inverse_data_add_1 (valuation_mul_le_of_le_one_1 h7) one
    have h_loc_11531 := int_cast_matrix_mul definable_formula_exists_arrays (int_cast_matrix_mul h_le_557 (valuation_mul_le_of_le_one_1 abv_100))
    have h_loc_10860 := int_cast_matrix_mul (valuation_mul_le_of_le_one_1 h_loc_24784) (normalized_inverse_data_add_1 definable_formula_exists_arrays h_loc_17834)
    have nN : N ≤ N * q ^ 0 := le_mul_pow_zero le_rfl
    have measure_element : card X ≤ N * q ^ 0 := le_mul_pow_zero h4
    have h_loc_9159 := mul_le_mul_pow_add measure_element definable_formula_exists_arrays
    have vector_submodule_of_matrix := mul_le_mul_pow_add measure_element map_symplectic_form_1
    have differential_field_condition_11 := mul_le_mul_pow_add h_loc_9159 (int_cast_matrix_mul h_le_557 h_loc_17834)
    exact le_mul_pow_of_le_exponent (add_le_scaled_power (exists_uniform_correspondence_bound_1 (mul_le_mul_pow_add nN h_loc_11531) map_symplectic_form_1) (add_le_scaled_power (add_le_scaled_power (add_le_scaled_power vector_submodule_of_matrix differential_field_condition_11) (add_le_scaled_power (add_le_scaled_power differential_field_condition_11 (add_le_scaled_power (add_le_scaled_power (mul_le_mul_pow_add measure_element h_loc_10860)
      (add_le_scaled_power (mul_le_mul_pow_add (mul_le_mul_pow_add measure_element h_loc_10860) (valuation_mul_le_of_le_one_1 le_rfl)) (mul_le_mul_pow_add h_loc_9159 (int_cast_matrix_mul (int_cast_matrix_mul (int_cast_matrix_mul normal_level_polynomial_bound (normalized_inverse_data_add_1 (valuation_mul_le_of_le_one_1 h_loc_24784) h_le_557))
      (normalized_inverse_data_add_1 (normalized_inverse_data_add_1 h_loc_17834 (valuation_mul_le_of_le_one_1 h7)) one)) (pow_le_pow_mul_of_le_pow_2 2 rescaled_profile))))) (mul_le_mul_pow_add (add_le_scaled_power vector_submodule_of_matrix differential_field_condition_11) (valuation_mul_le_of_le_one_1 (by omega)))))
      (exists_uniform_correspondence_bound_1 (mul_le_mul_pow_add (mul_le_mul_pow_add (exists_uniform_correspondence_bound_1 (add_le_scaled_power measure_element nN) normal_level_polynomial_bound) (normalized_inverse_data_add_1 (normalized_inverse_data_add_1 h_loc_11531 (valuation_mul_le_of_le_one_1 h7)) one)) (pow_le_pow_mul_of_le_pow_2 2 rescaled_profile)) map_symplectic_form_1)))
      (mul_le_mul_pow_add (mul_le_mul_pow_add hs h_loc_11531) (valuation_mul_le_of_le_one_1 (by omega))))) (by omega)
  intro κ; funext y; obtain ⟨⟨j, x⟩, b, i, k⟩ := y
  have e1 : ∀ {α β : Type} (o : Option α) (f : α → β → F) (w : β),
      (o.elim 0 f) w = o.elim 0 (f · w) := fun o _ _ => by cases o <;> rfl
  have e2 : ∀ {α : Type} (o : Option α), (o.elim 0 fun _ => (1 : F)) = 0 ↔ o = none := fun o => by
    cases o <;> simp
  have hj : j.1 ≤ J ∧ j.1 - 1 ≤ J := by omega
  simp only [select_player_value, functional_apply_eq_option_elim, indicator_eq_one_eq, Sum.elim_inl, Sum.elim_inr, Fin.coe_castLE, e1,
    Option.elim_none, Option.elim_some, e2, index_eq_none_iff, orbit_height _ hj.1, orbit_height _ hj.2,
    cond_true, cond_false]
  rfl
end
end Ari_102.PolynomialEliminationData.SeparatedPrimeScales
