module
public import P.FgAdjoinAndIsTranscendenceBasis_M78752

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def exists_full_root_presentation {J P : Type} [Fintype J] (S : J → F) (ν : J → P) (v : J → F) (p : P) : F :=
  ∑ j, algebraic_independent_of_adjoin_eq_top (S j = 1 ∧ ν j = p) * v j

namespace FiniteIndexSet_2
section
variable {J P P' : Type} [Fintype J] [Fintype P] {S v : J → F} {ν : J → P}

lemma root_presentation_eq_zero {p : P} (h : ∀ j, S j = 1 → ν j ≠ p) : exists_full_root_presentation S ν v p = 0 := by
  exact Finset.sum_eq_zero fun j _ => by rw [indicator_eq_zero_of_not fun h' => h j h'.1 h'.2, zero_mul]

lemma transport_derivation_apply (h : Set.InjOn ν {j | S j = 1}) {j : J} (hj : S j = 1) : exists_full_root_presentation S ν v (ν j) = v j := by
  unfold exists_full_root_presentation
  rw [Fintype.sum_eq_single j fun i hi => by
    rw [indicator_eq_zero_of_not fun h' => hi (h h'.1 hj h'.2), zero_mul], indicator_eq_one_of_true ⟨hj, rfl⟩, one_mul]

lemma pushforward_eq_one_iff (h : Set.InjOn ν {j | S j = 1}) {p : P} : exists_full_root_presentation S ν S p = 1 ↔ ∃ j, S j = 1 ∧ ν j = p := by
  constructor
  · intro h1
    by_contra hn
    simp only [not_exists, not_and] at hn
    rw [root_presentation_eq_zero hn] at h1
    exact zero_ne_one h1
  · rintro ⟨j, hj, rfl⟩
    exact (transport_derivation_apply h hj).trans hj

lemma pushforward_comp_1 (h : Set.InjOn ν {j | S j = 1}) (ν' : P → P') (p : P') :
    exists_full_root_presentation (exists_full_root_presentation S ν S) ν' (exists_full_root_presentation S ν v) p = exists_full_root_presentation S (fun j => ν' (ν j)) v p := by
  have key : ∀ j, ∑ q, algebraic_independent_of_adjoin_eq_top (exists_full_root_presentation S ν S q = 1 ∧ ν' q = p) * (algebraic_independent_of_adjoin_eq_top (S j = 1 ∧ ν j = q) * v j) =
      algebraic_independent_of_adjoin_eq_top (S j = 1 ∧ ν' (ν j) = p) * v j := fun j => by
    rw [Fintype.sum_eq_single (ν j) fun q hq => by rw [indicator_eq_zero_of_not (p := S j = 1 ∧ ν j = q) fun h' => hq h'.2.symm, zero_mul, mul_zero]]
    by_cases hj : S j = 1
    · rw [transport_derivation_apply h hj]; simp [hj]
    · simp [hj]
  calc exists_full_root_presentation (exists_full_root_presentation S ν S) ν' (exists_full_root_presentation S ν v) p
      = ∑ q, algebraic_independent_of_adjoin_eq_top (exists_full_root_presentation S ν S q = 1 ∧ ν' q = p) * ∑ j, algebraic_independent_of_adjoin_eq_top (S j = 1 ∧ ν j = q) * v j := rfl
    _ = ∑ j, ∑ q, algebraic_independent_of_adjoin_eq_top (exists_full_root_presentation S ν S q = 1 ∧ ν' q = p) * (algebraic_independent_of_adjoin_eq_top (S j = 1 ∧ ν j = q) * v j) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => key j

end

variable [Val]

def prime_power_window_condition (s : ℕ) (Kv : Type) {J P : Type} [Fintype J] (Num_100 : (J → F) → Prop) (ν : (J → F) → J → P) : Prop :=
  (∀ S, Num_100 S → Set.InjOn (ν S) {j | S j = 1}) ∧
  joint_weight_filtration s fun x : J ⊕ (J ⊕ P) × Kv → F => algebraic_independent_of_adjoin_eq_top (Num_100 (fun j => x (.inl j)) ∧ ∀ p k, x (.inr (.inr p, k)) =
    exists_full_root_presentation (fun j => x (.inl j)) (ν fun j => x (.inl j)) (fun j => x (.inr (.inl j, k))) p)

def modular_coordinate_change_condition {T : ℕ} (s : ℕ) (Kv : Type) {Q Q' : Type} [Fintype Q] (Num_100 : (modular_matrix_space T × Q → F) → Prop)
    (ν : (modular_matrix_space T × Q → F) → modular_matrix_space T × Q → modular_matrix_space T × Q') : Prop :=
  (∀ S, Num_100 S → Set.InjOn (ν S) {p | S p = 1}) ∧
  has_prescribed_valuation_exponents s fun x : modular_matrix_space T → Q ⊕ (Q ⊕ Q') × Kv → F => algebraic_independent_of_adjoin_eq_top (Num_100 (fun p => x p.1 (.inl p.2)) ∧ ∀ g q k,
    x g (.inr (.inr q, k)) = exists_full_root_presentation (fun p => x p.1 (.inl p.2)) (ν fun p => x p.1 (.inl p.2))
      (fun p => x p.1 (.inr (.inl p.2, k))) (g, q))

variable {T s s' : ℕ} {Kv Q Q₁ Q₂ : Type} [Fintype Kv] [Fintype Q] [Fintype Q₁]

def shift (ν : (Q → F) → Q → Q₁) (sh : Q₁ → modular_matrix_space T) (S : modular_matrix_space T × Q → F) (p : modular_matrix_space T × Q) : modular_matrix_space T × Q₁ :=
  (p.1 + sh (ν (fun q => S (p.1, q)) p.2), ν (fun q => S (p.1, q)) p.2)

omit [Val] in
lemma pushforward_fiber (ν : (Q → F) → Q → Q₁) (sh : Q₁ → modular_matrix_space T) (S v : modular_matrix_space T × Q → F) (g : modular_matrix_space T) (p : Q₁) :
    exists_full_root_presentation S (shift ν sh S) v (g + sh p, p) =
      exists_full_root_presentation (fun q => S (g, q)) (ν fun q => S (g, q)) (fun q => v (g, q)) p := by
  simp only [exists_full_root_presentation]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single g fun g' hg => Finset.sum_eq_zero fun q _ => by
    rw [indicator_eq_zero_of_not, zero_mul]
    rintro ⟨-, he⟩
    simp only [shift, Prod.mk.injEq] at he
    rw [he.2] at he
    exact hg (add_right_cancel he.1)]
  refine Finset.sum_congr rfl fun q _ => congrArg (· * _) (indicator_congr ?_)
  simp only [shift, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by rw [h.2], h.2⟩⟩

lemma prime_power_window_condition.shift {Num_100 : (Q → F) → Prop} {ν : (Q → F) → Q → Q₁} (h : prime_power_window_condition s Kv Num_100 ν) (sh : Q₁ → modular_matrix_space T) :
    modular_coordinate_change_condition s Kv (fun S => ∀ g, Num_100 fun q => S (g, q)) (shift ν sh) := by
  refine ⟨fun S hS => ?_, ?_⟩
  · rintro ⟨g₁, q₁⟩ h₁ ⟨g₂, q₂⟩ h₂ he
    simp only [FiniteIndexSet_2.shift, Prod.mk.injEq] at he
    obtain ⟨e₁, e₂⟩ := he
    rw [e₂] at e₁
    obtain rfl : g₁ = g₂ := add_right_cancel e₁
    rw [h.1 _ (hS g₁) h₁ h₂ e₂]
  · have H := prescribed_exponents_of_prefix_permutation (T := T) (joint_weight_filtration_reindex h.2 fun i : Q ⊕ (Q ⊕ Q₁) × Kv =>
      (Sum.elim (fun q => ((0 : modular_matrix_space T), Sum.inl q))
        (fun c => (c.1.elim (fun _ => 0) sh, Sum.inr c)) i : modular_matrix_space T × (Q ⊕ (Q ⊕ Q₁) × Kv)))
    refine prescribed_exponents_mono_congr H le_rfl fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero, prod_indicator_eq_indicator_forall]
    refine indicator_congr ⟨fun ⟨hG, hO⟩ g => ⟨hG g, fun p k => ?_⟩, fun H => ⟨fun g => (H g).1, fun g q k => ?_⟩⟩
    · rw [hO, pushforward_fiber]
    · have e := (H (g - sh q)).2 q k
      rw [sub_add_cancel] at e
      rw [e]
      conv_rhs => rw [← sub_add_cancel g (sh q)]
      exact (pushforward_fiber ν sh (fun p => x p.1 (Sum.inl p.2)) (fun p => x p.1 (Sum.inr (Sum.inl p.2, k))) _ _).symm

lemma modular_coordinate_change_condition.comp {G : (modular_matrix_space T × Q → F) → Prop} {ν : (modular_matrix_space T × Q → F) → modular_matrix_space T × Q → modular_matrix_space T × Q₁}
    {G' : (modular_matrix_space T × Q₁ → F) → Prop} {ν' : (modular_matrix_space T × Q₁ → F) → modular_matrix_space T × Q₁ → modular_matrix_space T × Q₂}
    (h : modular_coordinate_change_condition s (Option Kv) G ν) (h' : modular_coordinate_change_condition s' Kv G' ν') :
    modular_coordinate_change_condition (card Q₁ * (card Kv + 1) + (s + s')) Kv (fun S => G S ∧ G' (exists_full_root_presentation S (ν S) S))
      fun S p => ν' (exists_full_root_presentation S (ν S) S) (ν S p) := by
  refine ⟨fun S ⟨hG, hG'⟩ => ?_, ?_⟩
  · intro p₁ h₁ p₂ h₂ he
    have a₁ : exists_full_root_presentation S (ν S) S (ν S p₁) = 1 := (transport_derivation_apply (h.1 S hG) h₁).trans h₁
    have a₂ : exists_full_root_presentation S (ν S) S (ν S p₂) = 1 := (transport_derivation_apply (h.1 S hG) h₂).trans h₂
    exact h.1 S hG h₁ h₂ (h'.1 _ hG' a₁ a₂ he)
  · let r₁ : Q ⊕ (Q ⊕ Q₁) × Option Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
      Sum.elim (fun q => .inl (.inl q)) fun c =>
        c.1.elim (fun q => c.2.elim (.inl (.inl q)) fun k => .inl (.inr (.inl q, k))) fun q₁ => .inr (q₁, c.2)
    let r₂ : Q₁ ⊕ (Q₁ ⊕ Q₂) × Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
      Sum.elim (fun q₁ => .inr (q₁, none)) fun c =>
        c.1.elim (fun q₁ => .inr (q₁, some c.2)) fun q₂ => .inl (.inr (.inr q₂, c.2))
    have H := prescribed_exponents_sum (B := Q₁ × Option Kv)
      (real_matrix_map_mul (prescribed_exponents_comp_coordinatewise h.2 (f := fun z i => z (r₁ i)) fun i => ⟨r₁ i, id, fun _ => rfl⟩)
        (prescribed_exponents_comp_coordinatewise h'.2 (f := fun z i => z (r₂ i)) fun i => ⟨r₂ i, id, fun _ => rfl⟩))
    refine prescribed_exponents_mono_congr H (le_of_eq (by rw [Fintype.card_prod, Fintype.card_option])) fun x => ?_
    simp only [r₁, r₂, Sum.elim_inl, Sum.elim_inr, ← indicator_and_1]
    refine (h_arg_4220.sum_indicator_unique (fun g (c : Q₁ × Option Kv) => exists_full_root_presentation (fun p => x p.1 (Sum.inl p.2))
      (ν fun p => x p.1 (Sum.inl p.2)) (fun p => c.2.elim (x p.1 (Sum.inl p.2)) fun k => x p.1 (Sum.inr (Sum.inl p.2, k)))
      (g, c.1)) fun b => ?_).symm
    constructor
    · rintro ⟨⟨hG, hb⟩, hG', hO⟩
      have hb' : b = (fun g (c : Q₁ × Option Kv) => exists_full_root_presentation (fun p => x p.1 (Sum.inl p.2))
      (ν fun p => x p.1 (Sum.inl p.2)) (fun p => c.2.elim (x p.1 (Sum.inl p.2)) fun k => x p.1 (Sum.inr (Sum.inl p.2, k)))
      (g, c.1)) := funext fun g => funext fun c => by
        rw [hb]; rcases c with ⟨q, _ | k⟩ <;> rfl
      subst hb'
      simp only [Option.elim, Prod.mk.eta] at hG' hO
      refine ⟨rfl, ⟨hG, hG'⟩, fun g q k => ?_⟩
      rw [hO, pushforward_comp_1 (h.1 _ hG)]
    · rintro ⟨rfl, ⟨hG, hG'⟩, hO⟩
      refine ⟨⟨hG, fun g q o => by cases o <;> rfl⟩, ?_, fun g q k => ?_⟩
      · simpa only [Option.elim, Prod.mk.eta] using hG'
      · simp only [Option.elim, Prod.mk.eta]
        rw [hO, pushforward_comp_1 (h.1 _ hG)]

lemma modular_coordinate_change_condition.mono {G : (modular_matrix_space T × Q → F) → Prop} {ν : (modular_matrix_space T × Q → F) → modular_matrix_space T × Q → modular_matrix_space T × Q₂}
    (h : modular_coordinate_change_condition s Kv G ν) (hs : s ≤ s') : modular_coordinate_change_condition s' Kv G ν := by
  exact ⟨h.1, prescribed_exponents_mono_congr h.2 hs fun _ => rfl⟩

omit [Val] in
lemma shifted_presentation_weight_bound {D : Type} [Fintype D] {ν : (Q → F) → Q → Q₁} (col : Q₁ → D) (ι : D → modular_matrix_space T) {S : modular_matrix_space T × Q → F}
    (h : Set.InjOn (shift ν (fun p => ι (col p)) S) {p | S p = 1}) (g : modular_matrix_space T) :
    wt (fun p => exists_full_root_presentation S (shift ν (fun p => ι (col p)) S) S (g, p)) ≤
      ∑ d, #{q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} := by
  have hsub : ({p | exists_full_root_presentation S (shift ν (fun p => ι (col p)) S) S (g, p) = 1} : Finset Q₁) ⊆
      Finset.univ.biUnion fun d => ({q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} : Finset Q).image
        (ν fun q => S (g - ι d, q)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pushforward_eq_one_iff h] at hp
    obtain ⟨⟨g', q⟩, hq, he⟩ := hp
    simp only [shift, Prod.mk.injEq] at he
    obtain ⟨e₁, e₂⟩ := he
    rw [e₂] at e₁
    obtain rfl : g' = g - ι (col p) := eq_sub_of_add_eq e₁
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
    exact ⟨col p, q, ⟨hq, by rw [e₂]⟩, e₂⟩
  unfold wt
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun d _ => Finset.card_image_le

end FiniteIndexSet_2
end
end Ari_102.PolynomialEliminationData
