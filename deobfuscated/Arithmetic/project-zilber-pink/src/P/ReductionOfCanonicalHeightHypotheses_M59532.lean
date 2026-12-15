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

private lemma projection_code_singleton {act : Prop} (ha : act) (g : finite_support_data → DifferentialHeightData) {b : Bool ⊕ Unit → F} (s : Bool ⊕ Unit)
    (hb : ∀ t, b t = 1 ↔ t = s) : exists_bounded_projection_code act g b = g (three_term_support s) := by
  unfold exists_bounded_projection_code
  rw [indicator_eq_one_of_true ⟨fun _ => ⟨s, hb⟩, fun h => absurd ha h⟩, one_mul,
    prod_eq_single s (fun t _ ht => by simp [(hb t).not.2 ht]) (by simp)]
  simp [ha, (hb s).2 rfl]

private lemma projection_code_eq_zero {act : Prop} (ha : act) (g : finite_support_data → DifferentialHeightData) {b : Bool ⊕ Unit → F}
    (hb : ∀ t, b t ≠ 1) : exists_bounded_projection_code act g b = 0 := by
  unfold exists_bounded_projection_code
  rw [indicator_eq_zero_of_not, zero_mul]
  rintro ⟨h, -⟩
  obtain ⟨s, hs⟩ := h ha
  exact hb s ((hs s).2 rfl)

private lemma projection_code_eq_one {act : Prop} (ha : ¬ act) (g : finite_support_data → DifferentialHeightData) {b : Bool ⊕ Unit → F}
    (hb : ∀ t, b t ≠ 1) : exists_bounded_projection_code act g b = 1 := by
  unfold exists_bounded_projection_code
  rw [indicator_eq_one_of_true ⟨fun h => absurd h ha, fun _ => hb⟩, one_mul]
  simp [ha]

private lemma projection_code_eq_zero_of_inactive {act : Prop} (ha : ¬ act) (g : finite_support_data → DifferentialHeightData) {b : Bool ⊕ Unit → F} (t : Bool ⊕ Unit)
    (hb : b t = 1) : exists_bounded_projection_code act g b = 0 := by
  unfold exists_bounded_projection_code
  rw [indicator_eq_zero_of_not fun h => h.2 ha t hb, zero_mul]

private lemma projection_code_multiple_eq_zero (act : Prop) (g : finite_support_data → DifferentialHeightData) {b : Bool ⊕ Unit → F} {t t' : Bool ⊕ Unit} (ht : t ≠ t')
    (h : b t = 1) (h' : b t' = 1) : exists_bounded_projection_code act g b = 0 := by
  unfold exists_bounded_projection_code
  rw [indicator_eq_zero_of_not, zero_mul]
  rintro ⟨h2, h3⟩
  by_cases ha : act
  · obtain ⟨s, hs⟩ := h2 ha
    exact ht (((hs _).1 h).trans ((hs _).1 h').symm)
  · exact h3 ha _ h

lemma projection_code_eq_zero_of_both_one (act : Prop) (g : finite_support_data → DifferentialHeightData) {b : Bool ⊕ Unit → F} (h0 : b (.inl false) = 1)
    (h1 : b (.inl true) = 1) : exists_bounded_projection_code act g b = 0 := by
  exact projection_code_multiple_eq_zero act g (by simp) h0 h1

lemma projection_code_indicator_factorization (act : Prop) (g : finite_support_data → DifferentialHeightData) (s : finite_support_data) : (if act then g s else algebraic_independent_of_adjoin_eq_top (s = none)) =
    ∑ b : Bool ⊕ Unit → F, algebraic_independent_of_adjoin_eq_top (∀ c, b (.inl c) = algebraic_independent_of_adjoin_eq_top (s = some c)) * exists_bounded_projection_code act g b := by
  rw [sum_pi_sum_type_mul]
  simp only [Sum.elim_inl]
  simp_rw [show ∀ u : Bool → F, (algebraic_independent_of_adjoin_eq_top (∀ c, u c = algebraic_independent_of_adjoin_eq_top (s = some c)) : DifferentialHeightData) = algebraic_independent_of_adjoin_eq_top (u = fun c => algebraic_independent_of_adjoin_eq_top (s = some c))
    from fun u => indicator_congr funext_iff.symm, ← mul_sum, sum_indicator_eq_mul]
  have hei_103 : (fun _ => 0 : Unit → F) ≠ fun _ => 1 := fun h => by simpa using congrFun h ()
  rw [Fintype.sum_eq_add _ _ hei_103 fun v wed_100 => by
    exfalso
    have : v () = 0 ∨ v () = 1 := by generalize v () = y; fin_cases y; exacts [Or.inl rfl, Or.inr rfl]
    rcases this with h | h
    · exact wed_100.1 (funext fun u => by cases u; exact h)
    · exact wed_100.2 (funext fun u => by cases u; exact h)]
  by_cases ha : act <;> rcases s with _ | c
  · rw [projection_code_eq_zero ha g (by rintro ((_ | _) | _) <;> simp [algebraic_independent_of_adjoin_eq_top]),
      projection_code_singleton ha g (.inr ()) (by rintro ((_ | _) | _) <;> simp [algebraic_independent_of_adjoin_eq_top]), zero_add]
    simp [ha, three_term_support]
  · rw [projection_code_singleton ha g (.inl c) (by rintro ((_ | _) | _) <;> cases c <;> simp [algebraic_independent_of_adjoin_eq_top]),
      projection_code_multiple_eq_zero act g (t := .inl c) (t' := .inr ()) (by simp) (by simp [algebraic_independent_of_adjoin_eq_top]) (by simp), add_zero]
    simp [ha, three_term_support]
  · rw [projection_code_eq_one ha g (by rintro ((_ | _) | _) <;> simp [algebraic_independent_of_adjoin_eq_top]),
      projection_code_eq_zero_of_inactive ha g (.inr ()) (by simp), add_zero]
    simp [ha, algebraic_independent_of_adjoin_eq_top]
  · rw [projection_code_eq_zero_of_inactive ha g (.inl c) (by simp [algebraic_independent_of_adjoin_eq_top]), projection_code_eq_zero_of_inactive ha g (.inl c) (by simp [algebraic_independent_of_adjoin_eq_top]), add_zero]
    simp [ha, algebraic_independent_of_adjoin_eq_top]

variable {H G Λ : Type} [Fintype H] [Fintype G] {z β ld r : ℕ} {𝓦 : EtaleSubstitutionSystem}

abbrev UniformBounds_1 (z : ℕ) (H : Type) := (Fin z × H) × (Bool ⊕ Unit)
def uniform_index_bound (β ld r : ℕ) (b : UniformBounds_1 z H → F) (i : UniformBounds_1 z H) : ℕ :=
  if i.1.1 < r ∧ b i = 1 then support_complexity_bound (card H) β ld (three_term_support i.2) else 0
def lattice_height_data_1 (r : ℕ) (b : UniformBounds_1 z H → F) : ℕ := o097893 fun p : (Fin z × H) × Bool => p.1.1 < r ∧ b (p.1, .inl p.2) = 1

private lemma card_filter_val_lt_le : #{i : Fin z | (i : ℕ) < r} ≤ r := by
  calc #{i : Fin z | (i : ℕ) < r} ≤ #(range r) :=
        card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => by simp at hi ⊢; exact hi)
          fun a _ b _ h => Fin.ext h
    _ = r := card_range r

lemma scale_dominates_arithmetic_action (T : Type) [Fintype T] : o097893 (fun p : (Fin z × H) × T => p.1.1 < r) ≤ r * card H * card T := by
  unfold o097893
  refine (congrArg card (?_ : _ = ((univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H)) ×ˢ
    (univ : Finset T))).le.trans ?_
  · ext p; simp
  rw [card_product, card_product, card_univ, card_univ]
  gcongr
  exact card_filter_val_lt_le

lemma sum_lattice_height_sq_le (b : UniformBounds_1 z H → F) : lattice_height_data_1 r b ≤ r * card H * 2 := by
  refine le_trans ?_ ((scale_dominates_arithmetic_action (z := z) (H := H) (r := r) Bool).trans (by simp))
  exact card_le_card fun p hp => by simp at hp ⊢; exact hp.1

lemma residue_model_sum_bound (b : UniformBounds_1 z H → F) :
    ∑ i, uniform_index_bound β ld r b i ≤ r * card H * (ld + 1) + 2 * β * card H * lattice_height_data_1 r b := by
  have hA : ∑ j : Fin z × H, ∑ c : Bool, uniform_index_bound β ld r b (j, .inl c) = 2 * β * card H * lattice_height_data_1 r b := by
    rw [← Fintype.sum_prod_type', lattice_height_data_1, o097893, card_filter, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    unfold uniform_index_bound
    split_ifs <;> simp [three_term_support, support_complexity_bound]
  have hB : ∑ j : Fin z × H, uniform_index_bound β ld r b (j, .inr ()) ≤ r * card H * (ld + 1) := by
    calc _ ≤ ∑ j : Fin z × H, if (j.1 : ℕ) < r then ld + 1 else 0 := sum_le_sum fun j _ => by
            unfold uniform_index_bound; split_ifs <;> simp_all [three_term_support, support_complexity_bound]
      _ = #{j : Fin z × H | (j.1 : ℕ) < r} * (ld + 1) := by rw [card_filter, sum_mul]; simp
      _ ≤ _ := by
        gcongr
        refine (congrArg card (?_ : _ = (univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H))).le.trans ?_
        · ext p; simp
        rw [card_product, card_univ]; gcongr; exact card_filter_val_lt_le
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, sum_add_distrib]
  rw [hA, add_comm]
  exact Nat.add_le_add_right hB _

lemma sum_uniform_index_bound_le (b : UniformBounds_1 z H → F) : ∑ i, uniform_index_bound β ld r b i ≤ card H * (ld + 1 + 4 * β * card H) * r := by
  calc _ ≤ _ := residue_model_sum_bound b
    _ ≤ r * card H * (ld + 1) + 2 * β * card H * (r * card H * 2) := by gcongr; exact sum_lattice_height_sq_le b
    _ = _ := by ring

def divided_difference_bound (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
lemma exists_action_endpoint (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : ∃ b, action_endpoint fl (divided_difference_bound fl v q) b = v := by
  rcases q with ⟨_ | _, g⟩
  · exact ⟨false, rfl⟩
  · exact ⟨true, by simp [action_endpoint, divided_difference_bound]⟩

def finite_support_height_data (fl : G → Equiv.Perm H) (A : finite_family_index_3 𝓦.W H G β ld) (x : H → Bool × Fin β → 𝓦.W) (s : finite_support_data) : DifferentialHeightData :=
  ∑ θ : H × G → Fin (support_complexity_bound (card H) β ld s) → 𝓦.W, ∏ v, A s v (Sum.elim (x v) fun q => θ (divided_difference_bound fl v q.1) q.2)

def reduction_of_canonical_height_hypotheses (r : ℕ) (b : UniformBounds_1 z H → F) : Option (Fin z × H) → Prop
  | none => #{i : UniformBounds_1 z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ ternary_coordinate_condition fun t => b (j, t)

lemma reduction_size_le (b : UniformBounds_1 z H → F) : o097893 (reduction_of_canonical_height_hypotheses r b) ≤ 1 + r * card H := by
  unfold o097893
  rw [card_filter, Fintype.sum_option]
  have h2 : ∑ a : Fin z × H, (if reduction_of_canonical_height_hypotheses r b (some a) then 1 else 0) ≤ r * card H := by
    rw [← card_filter]
    calc _ ≤ #((univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H)) :=
          card_le_card (by
            intro a ha
            rw [mem_filter] at ha
            simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
            exact ha.2.1)
      _ ≤ _ := by rw [card_product, card_univ]; gcongr; exact card_filter_val_lt_le
  have h1 : (if reduction_of_canonical_height_hypotheses r b none then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

lemma not_coprime_triple_sequence (b : UniformBounds_1 z H → F) : (∀ i, ¬ reduction_of_canonical_height_hypotheses r b i) ↔
    ∀ j : Fin z × H, (j.1 < r → ternary_coordinate_condition fun t => b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  rw [Option.forall]
  simp only [reduction_of_canonical_height_hypotheses, not_not, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_and]
  constructor
  · rintro ⟨h0, h1⟩ j
    exact ⟨h1 j, fun hj t => h0 (x := (j, t)) hj⟩
  · intro h
    exact ⟨fun i hi => (h i.1).2 hi i.2, fun j hj => (h j).1 hj⟩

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
  obtain ⟨h1, h2, h3⟩ := differential_height_operator_expansion.guard (etale_solution_weight_bound (divided_difference_bound fl) (exists_action_endpoint fl) (fun i : UniformBounds_1 z H => i.1.1 < r ∧ b i = 1)
    (fun i => support_complexity_bound (card H) β ld (three_term_support i.2)) (fun i v w => A i.1.2 (three_term_support i.2) v fun l => w (l.map (eventually_one_le_weighted_norm_sq v i.1) id))
    (fun i v => EtaleSubstitutionSystem.comp (hA _ _ v) _) (wd := uniform_index_bound β ld r b) (fun i => by unfold uniform_index_bound; split_ifs <;> rfl) rfl hz) (reduction_of_canonical_height_hypotheses r b)
  refine ⟨h1, h2.trans ?_, fun x => (?_ : _ = _).trans (h3 x)⟩
  · have e1 := sum_uniform_index_bound_le (β := β) (ld := ld) (r := r) b
    have e2 : o097893 (fun i : UniformBounds_1 z H => i.1.1 < r ∧ b i = 1) ≤ r * card H * 3 := by
      refine le_trans ?_ ((scale_dominates_arithmetic_action (z := z) (H := H) (r := r) (Bool ⊕ Unit)).trans (by simp))
      unfold o097893
      exact card_le_card (by intro p hp; simp at hp ⊢; exact hp.1)
    have spe_100 := reduction_size_le (r := r) b
    rw [Fintype.card_prod]
    calc _ ≤ card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H) * r) + r * card H * 3) +
          card H * (1 + r * card H) := by gcongr
      _ ≤ _ := le_of_le_of_eq (Nat.le_add_right _ (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H))) +
          4 * card H * card H + card H * r)) (by ring)
  · simp only [exists_bounded_projection_code, prod_mul_distrib, prod_indicator_eq_indicator_forall]
    rw [← not_coprime_triple_sequence, ← Fintype.prod_prod_type']
    congr 1
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · unfold finite_support_height_data
      refine sum_congr rfl fun θ _ => prod_congr rfl fun v _ => ?_
      congr 1
      funext l
      rcases l with _ | _ <;> rfl
    · rfl

end FiniteFamilies_5

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
