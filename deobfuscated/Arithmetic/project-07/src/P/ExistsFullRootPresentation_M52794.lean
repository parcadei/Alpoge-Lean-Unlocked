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

lemma root_presentation_eq_zero {p : P} (h : ∀ j, S j = 1 → ν j ≠ p) : exists_full_root_presentation S ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [indicator_eq_zero_of_not fun e => h j e.1 e.2, zero_mul]

lemma transport_derivation_apply (h : Set.InjOn ν {j | S j = 1}) {j : J} (hj : S j = 1) : exists_full_root_presentation S ν v (ν j) = v j := by
  rw [exists_full_root_presentation, Fintype.sum_eq_single j fun i hi => by rw [indicator_eq_zero_of_not fun e => hi (h e.1 hj e.2), zero_mul]]
  simp [hj]

lemma pushforward_eq_one_iff (h : Set.InjOn ν {j | S j = 1}) {p : P} : exists_full_root_presentation S ν S p = 1 ↔ ∃ j, S j = 1 ∧ ν j = p := by
  refine ⟨fun e => by_contra fun n => ?_, ?_⟩
  · rw [root_presentation_eq_zero fun j a b => n ⟨j, a, b⟩] at e
    exact zero_ne_one e
  · rintro ⟨j, hj, rfl⟩
    rw [transport_derivation_apply h hj, hj]

lemma pushforward_comp_1 (h : Set.InjOn ν {j | S j = 1}) (ν' : P → P') (p : P') :
    exists_full_root_presentation (exists_full_root_presentation S ν S) ν' (exists_full_root_presentation S ν v) p = exists_full_root_presentation S (fun j => ν' (ν j)) v p := by
  have key : ∀ j, ∑ q, algebraic_independent_of_adjoin_eq_top (exists_full_root_presentation S ν S q = 1 ∧ ν' q = p) * (algebraic_independent_of_adjoin_eq_top (S j = 1 ∧ ν j = q) * v j) =
      algebraic_independent_of_adjoin_eq_top (S j = 1 ∧ ν' (ν j) = p) * v j := fun j => by
    rw [Fintype.sum_eq_single (ν j) fun q hq => by rw [indicator_eq_zero_of_not (p := _ ∧ ν j = q) fun e => hq e.2.symm]; simp]
    by_cases hj : S j = 1
    · simp [transport_derivation_apply h hj, hj]
    · simp [hj]
  conv_rhs => rw [exists_full_root_presentation, ← sum_congr rfl fun j _ => key j, sum_comm]
  exact sum_congr rfl fun q _ => by rw [exists_full_root_presentation.eq_1 S ν v, mul_sum]

lemma injective_on_support_comp (h : Set.InjOn ν {j | S j = 1}) {ν' : P → P'} (h' : Set.InjOn ν' {p | exists_full_root_presentation S ν S p = 1}) :
    Set.InjOn (fun j => ν' (ν j)) {j | S j = 1} := fun i hi j hj e =>
  h hi hj (h' ((pushforward_eq_one_iff h).2 ⟨i, hi, rfl⟩) ((pushforward_eq_one_iff h).2 ⟨j, hj, rfl⟩) e)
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
  rw [exists_full_root_presentation, Fintype.sum_prod_type, Fintype.sum_eq_single g fun g' hg => sum_eq_zero fun q _ => ?_]
  · refine sum_congr rfl fun q _ => congrArg (· * _) (indicator_congr (and_congr_right fun _ => ?_))
    simp only [shift, Prod.mk.injEq]
    exact ⟨fun e => e.2, fun e => ⟨by rw [e], e⟩⟩
  · rw [indicator_eq_zero_of_not, zero_mul]
    simp only [shift, Prod.mk.injEq]
    rintro ⟨-, e, rfl⟩
    exact hg (add_right_cancel e)

lemma prime_power_window_condition.shift {Num_100 : (Q → F) → Prop} {ν : (Q → F) → Q → Q₁} (h : prime_power_window_condition s Kv Num_100 ν) (sh : Q₁ → modular_matrix_space T) :
    modular_coordinate_change_condition s Kv (fun S => ∀ g, Num_100 fun q => S (g, q)) (shift ν sh) := by
  refine ⟨fun S hS p hp p' hp' e => ?_, ?_⟩
  · obtain ⟨g, q⟩ := p
    obtain ⟨g', q'⟩ := p'
    simp only [FiniteIndexSet_2.shift, Prod.mk.injEq] at e
    obtain rfl : g = g' := add_right_cancel (e.2 ▸ e.1)
    exact congrArg _ (h.1 _ (hS g) hp hp' e.2)
  refine prescribed_exponents_mono_congr (prescribed_exponents_of_prefix_permutation (joint_weight_filtration_reindex h.2 fun i => (i.elim (fun _ => 0) fun r => r.1.elim (fun _ => 0) sh, i))) le_rfl
    fun x => ?_
  simp only [prod_indicator_eq_indicator_forall, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  refine indicator_congr (and_congr_right fun _ => ⟨fun H g p k => ?_, fun H g p k => ?_⟩)
  · rw [H, pushforward_fiber]
  · rw [← sub_add_cancel g (sh p), H, pushforward_fiber]

lemma modular_coordinate_change_condition.comp {G : (modular_matrix_space T × Q → F) → Prop} {ν : (modular_matrix_space T × Q → F) → modular_matrix_space T × Q → modular_matrix_space T × Q₁}
    {G' : (modular_matrix_space T × Q₁ → F) → Prop} {ν' : (modular_matrix_space T × Q₁ → F) → modular_matrix_space T × Q₁ → modular_matrix_space T × Q₂}
    (h : modular_coordinate_change_condition s (Option Kv) G ν) (h' : modular_coordinate_change_condition s' Kv G' ν') :
    modular_coordinate_change_condition (card Q₁ * (card Kv + 1) + (s + s')) Kv (fun S => G S ∧ G' (exists_full_root_presentation S (ν S) S))
      fun S p => ν' (exists_full_root_presentation S (ν S) S) (ν S p) := by
  refine ⟨fun S hS => injective_on_support_comp (h.1 S hS.1) (h'.1 _ hS.2), ?_⟩
  let r₁ : Q ⊕ (Q ⊕ Q₁) × Option Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
    Sum.elim (fun q => .inl (.inl q)) fun r => r.1.elim
      (fun q => r.2.elim (.inl (.inl q)) fun k => .inl (.inr (.inl q, k))) fun p => .inr (p, r.2)
  let r₂ : Q₁ ⊕ (Q₁ ⊕ Q₂) × Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
    Sum.elim (fun p => .inr (p, none)) fun r => r.1.elim
      (fun p => .inr (p, some r.2)) fun p => .inl (.inr (.inr p, r.2))
  refine prescribed_exponents_mono_congr (prescribed_exponents_sum (real_matrix_map_mul (prescribed_exponents_comp_coordinatewise (f := fun y i => y (r₁ i)) h.2 fun _ => .exists_complex_lattice_realization _)
    (prescribed_exponents_comp_coordinatewise (f := fun y i => y (r₂ i)) h'.2 fun _ => .exists_complex_lattice_realization _))) (by simp) fun x => ?_
  simp only [r₁, r₂, Sum.elim_inl, Sum.elim_inr, indicator_mul_indicator, Option.forall, Option.elim_none, Option.elim_some]
  generalize (fun p : modular_matrix_space T × Q => x p.1 (.inl p.2)) = S
  refine (h_arg_4220.sum_indicator_unique (fun g b => exists_full_root_presentation S (ν S) (b.2.elim S fun k p => x p.1 (.inr (.inl p.2, k))) (g, b.1))
    fun u => ⟨?_, ?_⟩).symm
  · rintro ⟨⟨g₁, m₁⟩, g₂, m₂⟩
    have e : (fun p : modular_matrix_space T × Q₁ => u p.1 (p.2, none)) = exists_full_root_presentation S (ν S) S := funext fun p => (m₁ _ _).1
    refine ⟨funext₂ fun g b => ?_, ⟨g₁, e ▸ g₂⟩, fun g q k => ?_⟩
    · rcases b with ⟨p, _ | k⟩
      exacts [(m₁ g p).1, (m₁ g p).2 k]
    · rw [m₂, e, ← pushforward_comp_1 (h.1 S g₁)]
      exact congrArg (exists_full_root_presentation _ _ · _) (funext fun p => (m₁ _ _).2 k)
  · rintro ⟨rfl, ⟨g₁, g₂⟩, m⟩
    exact ⟨⟨g₁, fun g p => ⟨rfl, fun _ => rfl⟩⟩, g₂, fun g q k => (m g q k).trans (pushforward_comp_1 (h.1 S g₁) _ _).symm⟩

lemma modular_coordinate_change_condition.mono {G : (modular_matrix_space T × Q → F) → Prop} {ν : (modular_matrix_space T × Q → F) → modular_matrix_space T × Q → modular_matrix_space T × Q₂}
    (h : modular_coordinate_change_condition s Kv G ν) (hs : s ≤ s') : modular_coordinate_change_condition s' Kv G ν := ⟨h.1, exists_nonzero_twisted_power_sum.mono h.2 hs⟩

omit [Val] in
lemma shifted_presentation_weight_bound {D : Type} [Fintype D] {ν : (Q → F) → Q → Q₁} (col : Q₁ → D) (ι : D → modular_matrix_space T) {S : modular_matrix_space T × Q → F}
    (h : Set.InjOn (shift ν (fun p => ι (col p)) S) {p | S p = 1}) (g : modular_matrix_space T) :
    wt (fun p => exists_full_root_presentation S (shift ν (fun p => ι (col p)) S) S (g, p)) ≤
      ∑ d, #{q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} := by
  refine (card_le_card (t := univ.biUnion fun d => image (ν fun q => S (g - ι d, q))
    {q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d}) fun p hp => ?_).trans
    (card_biUnion_le.trans (sum_le_sum fun d _ => card_image_le))
  obtain ⟨⟨g', q⟩, a, e⟩ := (pushforward_eq_one_iff h).1 (mem_filter.1 hp).2
  simp only [shift, Prod.mk.injEq] at e
  obtain rfl : g' = g - ι (col p) := eq_sub_of_add_eq (e.2 ▸ e.1)
  exact mem_biUnion.2 ⟨col p, mem_univ _, mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, a, congrArg col e.2⟩, e.2⟩⟩

end FiniteIndexSet_2
end
end Ari_102.PolynomialEliminationData
