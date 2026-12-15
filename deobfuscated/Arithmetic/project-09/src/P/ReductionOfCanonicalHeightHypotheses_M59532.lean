module

public import P.ExistsCommonExceptionalInteger_M27888

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace FiniteFamilies_5

def three_term_support : Bool ⊕ Unit → finite_support_data := Sum.elim some fun _ => none
def ternary_coordinate_condition (b : Bool ⊕ Unit → F) : Prop := ∃ s, ∀ t, b t = 1 ↔ t = s
def exists_bounded_projection_code (act : Prop) (g : finite_support_data → DifferentialHeightData) (b : Bool ⊕ Unit → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top ((act → ternary_coordinate_condition b) ∧ (¬ act → ∀ t, b t ≠ 1)) * ∏ t, if act ∧ b t = 1 then g (three_term_support t) else 1

lemma projection_code_eq_zero_of_both_one (act : Prop) (g : finite_support_data → DifferentialHeightData) {b : Bool ⊕ Unit → F} (h0 : b (.inl false) = 1)
    (h1 : b (.inl true) = 1) : exists_bounded_projection_code act g b = 0 := by
  rw [exists_bounded_projection_code, indicator_eq_zero_of_not, zero_mul]
  rintro ⟨h, h'⟩
  by_cases ha : act
  · obtain ⟨s, hs⟩ := h ha
    simpa using ((hs _).1 h0).trans ((hs _).1 h1).symm
  · exact h' ha _ h0

lemma projection_code_indicator_factorization (act : Prop) (g : finite_support_data → DifferentialHeightData) (s : finite_support_data) : (if act then g s else algebraic_independent_of_adjoin_eq_top (s = none)) =
    ∑ b : Bool ⊕ Unit → F, algebraic_independent_of_adjoin_eq_top (∀ c, b (.inl c) = algebraic_independent_of_adjoin_eq_top (s = some c)) * exists_bounded_projection_code act g b := by
  have two : ∀ Φ : (Unit → F) → DifferentialHeightData, ∑ v, Φ v = Φ (fun _ => 0) + Φ fun _ => 1 := fun Φ => by
    rw [← (Equiv.funUnique Unit F).symm.sum_comp]
    exact Fin.sum_univ_two fun a : F => Φ fun _ => a
  rw [sum_pi_sum_type_mul]
  simp only [Sum.elim_inl, ← funext_iff, ← mul_sum, sum_indicator_eq_mul]
  rw [two]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [exists_bounded_projection_code, ternary_coordinate_condition, ha, three_term_support, Fintype.prod_sum_type, indep_congr_1]

variable {H G Λ : Type} [Fintype H] [Fintype G] {z β ld r : ℕ} {𝓦 : EtaleSubstitutionSystem}

abbrev UniformBounds_1 (z : ℕ) (H : Type) := (Fin z × H) × (Bool ⊕ Unit)
def uniform_index_bound (β ld r : ℕ) (b : UniformBounds_1 z H → F) (i : UniformBounds_1 z H) : ℕ :=
  if i.1.1 < r ∧ b i = 1 then support_complexity_bound (card H) β ld (three_term_support i.2) else 0
def lattice_height_data_1 (r : ℕ) (b : UniformBounds_1 z H → F) : ℕ := o097893 fun p : (Fin z × H) × Bool => p.1.1 < r ∧ b (p.1, .inl p.2) = 1

lemma scale_dominates_arithmetic_action (T : Type) [Fintype T] : o097893 (fun p : (Fin z × H) × T => p.1.1 < r) ≤ r * card H * card T := by
  have : o097893 (fun i : Fin z => i < r) ≤ r := by simp [prime_index_count_eq_card, Fin.card_filter_val_lt]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
  simp only [count_eq_sum_indicator, Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

lemma sum_lattice_height_sq_le (b : UniformBounds_1 z H → F) : lattice_height_data_1 r b ≤ r * card H * 2 :=
  (bounded_lift_relation_mono fun _ h => h.1).trans ((scale_dominates_arithmetic_action Bool).trans_eq (by simp))

lemma residue_model_sum_bound (b : UniformBounds_1 z H → F) :
    ∑ i, uniform_index_bound β ld r b i ≤ r * card H * (ld + 1) + 2 * β * card H * lattice_height_data_1 r b := by
  have e : ∑ i, uniform_index_bound β ld r b i = ∑ p : (Fin z × H) × Bool, uniform_index_bound β ld r b (p.1, .inl p.2) +
      ∑ p : (Fin z × H) × Unit, uniform_index_bound β ld r b (p.1, .inr p.2) := by
    simp only [Fintype.sum_prod_type (α₁ := Fin z × H), Fintype.sum_sum_type, sum_add_distrib]
  rw [e, add_comm]
  refine add_le_add (le_trans ?_ (Nat.mul_le_mul_right _
    ((scale_dominates_arithmetic_action (z := z) (H := H) (r := r) Unit).trans_eq (by simp)))) (le_of_eq ?_)
  · rw [count_eq_sum_indicator, sum_mul]
    refine sum_le_sum fun p _ => ?_
    rw [uniform_index_bound]
    split_ifs with h h'
    exacts [(one_mul _).ge, absurd h.1 h', zero_le, zero_le]
  · rw [lattice_height_data_1, count_eq_sum_indicator, mul_sum]
    exact sum_congr rfl fun p _ => by simp [uniform_index_bound, three_term_support, support_complexity_bound]

lemma sum_uniform_index_bound_le (b : UniformBounds_1 z H → F) : ∑ i, uniform_index_bound β ld r b i ≤ card H * (ld + 1 + 4 * β * card H) * r :=
  (residue_model_sum_bound b).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_lattice_height_sq_le b)) _).trans_eq (by ring))

def divided_difference_bound (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
lemma exists_action_endpoint (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : ∃ b, action_endpoint fl (divided_difference_bound fl v q) b = v := by
  rcases q with ⟨_ | _, g⟩
  exacts [⟨false, rfl⟩, ⟨true, by simp [action_endpoint, divided_difference_bound]⟩]

def finite_support_height_data (fl : G → Equiv.Perm H) (A : finite_family_index_3 𝓦.W H G β ld) (x : H → Bool × Fin β → 𝓦.W) (s : finite_support_data) : DifferentialHeightData :=
  ∑ θ : H × G → Fin (support_complexity_bound (card H) β ld s) → 𝓦.W, ∏ v, A s v (Sum.elim (x v) fun q => θ (divided_difference_bound fl v q.1) q.2)

def reduction_of_canonical_height_hypotheses (r : ℕ) (b : UniformBounds_1 z H → F) : Option (Fin z × H) → Prop
  | none => #{i : UniformBounds_1 z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ ternary_coordinate_condition fun t => b (j, t)

lemma reduction_size_le (b : UniformBounds_1 z H → F) : o097893 (reduction_of_canonical_height_hypotheses r b) ≤ 1 + r * card H := by
  rw [count_eq_sum_indicator, Fintype.sum_option]
  refine add_le_add (by split_ifs <;> simp) ?_
  rw [← count_eq_sum_indicator fun j => reduction_of_canonical_height_hypotheses r b (some j)]
  refine (card_le_of_surj_on (q := fun p : (Fin z × H) × Unit => p.1.1 < r) Prod.fst fun j h => ⟨(j, ()), h.1, rfl⟩).trans ?_
  simpa using scale_dominates_arithmetic_action (z := z) (H := H) (r := r) Unit

lemma not_coprime_triple_sequence (b : UniformBounds_1 z H → F) : (∀ i, ¬ reduction_of_canonical_height_hypotheses r b i) ↔
    ∀ j : Fin z × H, (j.1 < r → ternary_coordinate_condition fun t => b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  simp only [Option.forall, reduction_of_canonical_height_hypotheses, not_not, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_const, not_and,
    forall_and]
  exact ⟨fun h => ⟨h.2, fun j hj t => h.1 (x := (j, t)) hj⟩, fun h => ⟨fun i hi => h.2 i.1 hi i.2, h.1⟩⟩

variable [Fact (2 ≤ z)]
def coordinate_height_data (fl : G → Equiv.Perm H) (A : H → finite_family_index_3 𝓦.W H G β ld) (eventually_one_le_weighted_norm_sq : H → Fin z × H → Bool × Fin β → Λ)
    (r : ℕ) (b : UniformBounds_1 z H → F) (v : H) (c : UniformBounds_1 z H ⊕ Option (Fin z × H)) : (Λ ⊕ (H × G) × Fin z → 𝓦.W) → DifferentialHeightData :=
  c.elim (fun i => differential_height_of_vector (divided_difference_bound fl) (fun v w => A i.1.2 (three_term_support i.2) v fun l => w (l.map (eventually_one_le_weighted_norm_sq v i.1) id))
    (i.1.1 < r ∧ b i = 1) (exists_common_exceptional_integer (uniform_index_bound β ld r b) i) v) fun i _ => algebraic_independent_of_adjoin_eq_top (¬ reduction_of_canonical_height_hypotheses r b i)

lemma differential_height_of_index_sum_le [Nonempty H] (fl : G → Equiv.Perm H) (A : H → finite_family_index_3 𝓦.W H G β ld) (hA : ∀ q s v, 𝓦.EtaleSolution _ (A q s v))
    (eventually_one_le_weighted_norm_sq : H → Fin z × H → Bool × Fin β → Λ) (b : UniformBounds_1 z H → F) (hz : ∑ i, uniform_index_bound β ld r b i ≤ z) :
    differential_height_operator_expansion (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * (r + 1)) (action_endpoint fl)
      (fun _ => ∑ i, uniform_index_bound β ld r b i)
      (fun x => ∏ j : Fin z × H, exists_bounded_projection_code (j.1 < r) (finite_support_height_data fl (A j.2) fun v t => x v (eventually_one_le_weighted_norm_sq v j t)) fun t => b (j, t))
      (id : (H × G) × Fin z → _) (fun v s => (∃ c, action_endpoint fl s.1 c = v) ∧ s.2 < ∑ i, uniform_index_bound β ld r b i)
      (coordinate_height_data fl A eventually_one_le_weighted_norm_sq r b) := by
  obtain ⟨h1, h2, h3⟩ := differential_height_operator_expansion.guard (etale_solution_weight_bound (Λ := Λ) (divided_difference_bound fl) (exists_action_endpoint fl) (fun i : UniformBounds_1 z H => i.1.1 < r ∧ b i = 1)
    (fun i => support_complexity_bound (card H) β ld (three_term_support i.2)) (fun i v w => A i.1.2 (three_term_support i.2) v fun l => w (l.map (eventually_one_le_weighted_norm_sq v i.1) id))
    (fun i v => EtaleSubstitutionSystem.comp (hA ..) _) (wd := uniform_index_bound β ld r b) (fun i => by rw [uniform_index_bound]; congr) rfl hz) (reduction_of_canonical_height_hypotheses r b)
  refine ⟨h1, h2.trans ?_, fun x => Eq.trans ?_ (h3 x)⟩
  · have shifted_commutator_sandwich_eq_zero : o097893 (fun i : UniformBounds_1 z H => i.1.1 < r ∧ b i = 1) ≤ r * card H * 3 :=
      (bounded_lift_relation_mono fun _ h => h.1).trans ((scale_dominates_arithmetic_action _).trans_eq (by simp))
    have mul_106 := Nat.mul_le_mul_left (card H * card G) (sum_uniform_index_bound_le (β := β) (ld := ld) (r := r) b)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := reduction_size_le (r := r) b
    rw [← mul_add, mul_assoc, Fintype.card_prod]
    refine Nat.mul_le_mul_left _ ?_
    generalize card H * (ld + 1 + 4 * β * card H) = L at *
    nlinarith [Nat.zero_le (card H * card G * L)]
  · have e : ∀ (j : Fin z × H) (v : H) (m : ℕ) (θ : (Bool × G) × Fin m → 𝓦.W),
        (fun l => Sum.elim (x v) θ (Sum.map (eventually_one_le_weighted_norm_sq v j) id l)) = Sum.elim (fun t => x v (eventually_one_le_weighted_norm_sq v j t)) θ :=
      fun j v m θ => by ext (l | l) <;> rfl
    simp only [exists_bounded_projection_code, prod_mul_distrib, prod_indicator_eq_indicator_forall, not_coprime_triple_sequence, e, finite_support_height_data, Fintype.prod_prod_type (α₁ := Fin z × H)]
    congr!

end FiniteFamilies_5

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
