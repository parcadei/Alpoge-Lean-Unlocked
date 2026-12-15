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

lemma mem_iff_exists_enumeration {S : complex_scalar_tuple_condition → Prop} {n : ℕ} (h : common_zero_iff_of_span_eq S ≤ n) (j : complex_scalar_tuple_condition) : S j ↔ ∃ s : Fin n, height_bound_of_cm_count S s = some j :=
  ⟨fun a => ⟨⟨_, (submodule_indices_lt a).trans_le h⟩, lookup_eq_some_iff_1.2 ⟨a, rfl⟩⟩, fun ⟨_, a⟩ => (lookup_eq_some_iff_1.1 a).1⟩

lemma height_lookup_injective {S : complex_scalar_tuple_condition → Prop} {i i' : ℕ} {j : complex_scalar_tuple_condition} (h : height_bound_of_cm_count S i = some j) (h' : height_bound_of_cm_count S i' = some j) : i = i' :=
  (lookup_eq_some_iff_1.1 h).2.symm.trans (lookup_eq_some_iff_1.1 h').2

def EncodingSizeBounds (γ : ℕ) (ac : Bool → complex_scalar_tuple_condition → Prop) (j : ℕ) : Prop := ∀ b, common_zero_iff_of_span_eq (ac b) ≤ 2 ^ j * cond b 1 γ
def PolynomialListBounds (γ : ℕ) (ac : X → Bool → complex_scalar_tuple_condition → Prop) (j : ℕ) (v : X) : Prop :=
  EncodingSizeBounds γ (ac v) j ∧ (j = 0 ∨ ¬ EncodingSizeBounds γ (ac v) (j - 1))
def select_player_value (γ : ℕ) (ac : X → Bool → complex_scalar_tuple_condition → Prop) (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (p : Σ j, Pl j) :
    Option X := height_bound_of_cm_count (PolynomialListBounds γ ac p.1) (Fintype.equivFin _ p.2)

lemma EncodingSizeBounds.mono {ac : Bool → complex_scalar_tuple_condition → Prop} {i j : ℕ} (H : EncodingSizeBounds γ ac i) (h : i ≤ j) : EncodingSizeBounds γ ac j := fun b =>
  (H b).trans (Nat.mul_le_mul_right _ (ana_101 h))

variable {ac : X → Bool → complex_scalar_tuple_condition → Prop} {Pl : Fin (J + 1) → Type} [∀ j, Fintype (Pl j)]

lemma PolynomialListBounds.plane_interpolation_bound {i j : ℕ} {v : X} (hi : PolynomialListBounds γ ac i v) (hj : PolynomialListBounds γ ac j v) : i = j := by
  have k : ∀ i j, PolynomialListBounds γ ac i v → PolynomialListBounds γ ac j v → j ≤ i := fun i j a b => not_lt.1 fun l =>
    b.2.resolve_left (by omega) (a.1.mono (by omega))
  exact (k _ _ hj hi).antisymm (k _ _ hi hj)

lemma exists_polynomial_list_index (hγ : 1 ≤ γ) (h1 : card complex_scalar_tuple_condition ≤ 2 ^ J) (v : X) : ∃ j : Fin (J + 1), PolynomialListBounds γ ac j v := by
  have e : EncodingSizeBounds γ (ac v) J := fun b => ((card_le_univ _).trans h1).trans
    (Nat.le_mul_of_pos_right _ (by cases b <;> simp; omega))
  exact ⟨⟨Nat.find ⟨J, e⟩, Nat.lt_succ_of_le (Nat.find_min' _ e)⟩, Nat.find_spec ⟨J, e⟩,
    (Nat.eq_zero_or_pos _).imp id fun h => Nat.find_min ⟨J, e⟩ (Nat.sub_lt h one_pos)⟩

lemma PolynomialListBounds.log_terms_le_fractional_powers {j : ℕ} {v : X} (h : PolynomialListBounds γ ac j v) :
    2 ^ j * γ ≤ 2 * (γ * (1 + common_zero_iff_of_span_eq (ac v true)) + common_zero_iff_of_span_eq (ac v false)) := by
  rcases j with _ | j
  · rw [mul_add γ]; omega
  obtain ⟨b, hb⟩ := not_forall.1 (h.2.resolve_left (by omega))
  cases b <;> simp [pow_succ] at hb ⊢ <;> nlinarith [Nat.zero_le (γ * common_zero_iff_of_span_eq (ac v true))]

lemma sum_polynomial_list_bound (j : ℕ) :
    common_zero_iff_of_span_eq (PolynomialListBounds γ ac j) * (2 ^ j * γ) ≤ 2 * ∑ v, (γ * (1 + common_zero_iff_of_span_eq (ac v true)) + common_zero_iff_of_span_eq (ac v false)) := by
  rw [common_zero_iff_of_span_eq, card_filter, sum_mul, mul_sum]
  refine sum_le_sum fun u _ => ?_
  split_ifs with hu
  · simpa using hu.log_terms_le_fractional_powers
  · simp

lemma size_le_of_select_player {p : Σ j, Pl j} {v : X} (h : select_player_value γ ac Pl p = some v) (b : Bool) :
    common_zero_iff_of_span_eq (ac v b) ≤ 2 ^ p.1.1 * cond b 1 γ := (lookup_eq_some_iff_1.1 h).1.1 b

lemma exists_unique_player (hγ : 1 ≤ γ) (h1 : card complex_scalar_tuple_condition ≤ 2 ^ J)
    (h3 : ∀ j, 2 * ∑ v, (γ * (1 + common_zero_iff_of_span_eq (ac v true)) + common_zero_iff_of_span_eq (ac v false)) ≤ card (Pl j) * (2 ^ j.1 * γ)) (v : X) :
    ∃! p, select_player_value γ ac Pl p = some v := by
  obtain ⟨j, hj⟩ := exists_polynomial_list_index (ac := ac) hγ h1 v
  have hcap : common_zero_iff_of_span_eq (PolynomialListBounds γ ac j) ≤ card (Pl j) :=
    Nat.le_of_mul_le_mul_right ((sum_polynomial_list_bound j).trans (h3 j)) (by positivity)
  refine ⟨⟨j, (Fintype.equivFin _).symm ⟨_, (submodule_indices_lt hj).trans_le hcap⟩⟩, lookup_eq_some_iff_1.2 ⟨hj, by simp⟩, ?_⟩
  rintro ⟨i, p⟩ h
  obtain ⟨hi, hp⟩ := lookup_eq_some_iff_1.1 h
  obtain rfl : i = j := Fin.ext (hi.plane_interpolation_bound hj)
  exact congrArg _ ((Equiv.eq_symm_apply _).2 (Fin.ext hp.symm))

lemma ass_100 {N q σ : ℕ} [Fact (2 ≤ q)] (ac : (R → F) → X → Bool → complex_scalar_tuple_condition → Prop) (eigenvalue_valuation_eq_of_integral_left_mul : (R → F) → X → complex_scalar_tuple_condition → V → F)
    (ha : ∀ v b j, Mie_100 q fun κ (_ : Unit) => algebraic_independent_of_adjoin_eq_top (ac κ v b j)) (wed_100 : ∀ v j k, Mie_100 q fun κ (_ : Unit) => eigenvalue_valuation_eq_of_integral_left_mul κ v j k)
    (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (hγ : 1 ≤ γ) (h1 : card complex_scalar_tuple_condition ≤ 2 ^ J) (h2 : ∀ j, card (Pl j) ≤ N)
    (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q) (abv_100 : card V ≤ q) (h7 : σ ≤ q) (h_loc_9582 : 10 ^ 5 ≤ q)
    (h_loc_102 : 2 * N ≤ 2 ^ σ) (hlo_156 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    Mie_100 (N * q ^ 100) fun κ (y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V) =>
      (select_player_value γ (ac κ) Pl y.1).elim 0 fun v => (height_bound_of_cm_count (ac κ v y.2.1) y.2.2.1).elim 0 (eigenvalue_valuation_eq_of_integral_left_mul κ v) y.2.2.2 := by
  have hc : ∀ j ≤ J, ∀ b, 2 ^ j * cond b 1 γ < 2 ^ J * γ + 1 := fun j hj b =>
    Nat.lt_succ_of_le (Nat.mul_le_mul (ana_101 hj) (by cases b <;> simp [hγ]))
  have blo_104 := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have g1 := Mie_100.lie_100 (s := q) (g := fun κ (y : X × complex_scalar_tuple_condition × (Bool ⊕ Option V)) => y.2.2.elim
    (fun b => algebraic_independent_of_adjoin_eq_top (ac κ y.1 b y.2.1)) fun o => o.elim 1 (eigenvalue_valuation_eq_of_integral_left_mul κ y.1 y.2.1)) (by
      rintro ⟨v, j, b | _ | k⟩
      exacts [ha .., (Mie_100.lie_101 Empty.elim fun _ => 1).le (by simp; omega) fun _ => rfl, wed_100 ..])
  have g2 := g1.comp (Mie_100.wei_100 fun y : X × Bool => Mie_100.lie_word_functional_of_card_bound (σ := σ) (n := 2 ^ J * γ + 1) (by omega)
    (fun j => (y.1, j, .inl y.2)) fun j k => (y.1, j, .inr k))
  have lift_compatibility_of_intertwining := g2.comp (Mie_100.lie_100 (s := 256) (g := fun x (y : X × (Fin (J + 1) ⊕ Bool × Fin (2 ^ J * γ + 1) × V)) =>
    y.2.elim (fun j : Fin (J + 1) => algebraic_independent_of_adjoin_eq_top ((∀ b, x ((y.1, b), (Fin.mk _ (hc j (by omega) b)), none) = 0) ∧
      (j.1 = 0 ∨ ¬ ∀ b, x ((y.1, b), (Fin.mk _ (hc (j - 1) (by omega) b)), none) = 0)))
      fun z => x ((y.1, z.1), z.2.1, some z.2.2)) (by
    rintro ⟨v, j | z⟩
    · exact Mie_100.lie_101 (fun z : Bool × Bool => ((v, z.2), cond z.1 (Fin.mk _ (hc j (by omega) z.2))
        (Fin.mk _ (hc (j - 1) (by omega) z.2)), none)) fun x => algebraic_independent_of_adjoin_eq_top ((∀ b, x (true, b) = 0) ∧
        (j.1 = 0 ∨ ¬ ∀ b, x (false, b) = 0))
    · exact (Mie_100.lie_101 (fun _ : Unit => _) fun x => x ()).le (by simp) fun _ => rfl))
  have level_subgroup_of_matrix_and_polynomial := lift_compatibility_of_intertwining.comp (Mie_100.wei_100 fun j : Fin (J + 1) => Mie_100.lie_word_functional_of_card_bound (σ := σ) (n := N) (by omega)
    (fun v => (v, .inl j)) fun v k => (v, .inr k))
  have polynomial_bound_of_joint_filtration := level_subgroup_of_matrix_and_polynomial.comp (Mie_100.lie_100 fun y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V => Mie_100.lie_101
    (fun _ : Unit => (y.1.1, (Fintype.equivFin _ y.1.2).castLE (h2 _), y.2)) fun x => x ())
  refine polynomial_bound_of_joint_filtration.le ?_ fun κ => funext fun y => ?_
  · have a1 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
    have a2 : card (Σ j, Pl j) ≤ N * q ^ 1 := by
      rw [Fintype.card_sigma]
      exact (sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans (by simp; rw [mul_comm]; gcongr)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    have a3 : card complex_scalar_tuple_condition ≤ q := by omega
    clear g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration
    generalize 2 ^ J * γ + 1 = K, card (Σ j, Pl j) = P at *
    nb
  have e : ∀ v b i, ((height_bound_of_cm_count (ac κ v b) i).elim (0 : Option V → F) (fun j o => o.elim 1 (eigenvalue_valuation_eq_of_integral_left_mul κ v j)) none = 0) =
      (common_zero_iff_of_span_eq (ac κ v b) ≤ i) := fun v b i => by rw [← index_eq_none_iff]; cases height_bound_of_cm_count (ac κ v b) i <;> simp
  simp only [functional_apply_eq_option_elim, Sum.elim_inl, Sum.elim_inr, indicator_eq_one_eq, e, Fin.val_castLE]
  change (height_bound_of_cm_count (PolynomialListBounds γ (ac κ) _) _).elim _ _ = Option.elim (β := _ → F) (height_bound_of_cm_count (PolynomialListBounds γ (ac κ) _) _) _ _ _
  cases height_bound_of_cm_count (PolynomialListBounds γ (ac κ) _) _
  · rfl
  · simp only [Option.elim_some]; cases height_bound_of_cm_count (ac κ _ _) _ <;> rfl

end
end Ari_102.PolynomialEliminationData.SeparatedPrimeScales
