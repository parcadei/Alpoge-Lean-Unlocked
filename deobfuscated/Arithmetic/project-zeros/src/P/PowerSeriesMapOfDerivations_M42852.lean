module
public import P.AevalPreservesCongruence_M85880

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

variable {J J' P Q C Kv ι : Type} {s s' T : ℕ}

lemma sum_elim_evaluation {B : Type} [Fintype B] {p : (modular_matrix_space T → ι ⊕ B → F) → Prop} {q : (modular_matrix_space T → ι → F) → Prop}
    (h : has_prescribed_valuation_exponents s fun x => algebraic_independent_of_adjoin_eq_top (p x)) (f : (modular_matrix_space T → ι → F) → modular_matrix_space T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : has_prescribed_valuation_exponents (card B + s) fun x => algebraic_independent_of_adjoin_eq_top (q x) :=
  prescribed_exponents_mono_congr (prescribed_exponents_sum h) le_rfl fun x => (h_arg_4220.sum_indicator_unique (f x) fun b => e x b).symm

lemma bounded_exponents_and {p q : (modular_matrix_space T → ι → F) → Prop} (h : has_prescribed_valuation_exponents s fun x => algebraic_independent_of_adjoin_eq_top (p x)) (h' : has_prescribed_valuation_exponents s' fun x => algebraic_independent_of_adjoin_eq_top (q x)) :
    has_prescribed_valuation_exponents (s + s') fun x => algebraic_independent_of_adjoin_eq_top (p x ∧ q x) :=
  prescribed_exponents_mono_congr (real_matrix_map_mul h h') le_rfl fun x => indicator_and_1 _ _

lemma joint_indicator_bound {I : Type} [Fintype I] {p : I → (modular_matrix_space T → ι → F) → Prop} (h : ∀ i, has_prescribed_valuation_exponents s fun x => algebraic_independent_of_adjoin_eq_top (p i x)) :
    has_prescribed_valuation_exponents (card I * s) fun x => algebraic_independent_of_adjoin_eq_top (∀ i, p i x) := by
  have key (S : Finset I) : has_prescribed_valuation_exponents (S.card * s) fun x => algebraic_independent_of_adjoin_eq_top (∀ i ∈ S, p i x) := by
    induction S using Finset.induction_on with
    | empty => exact prescribed_exponents_mono_congr (valuation_exponent_laws.loc (T := T) (joint_weight_filtration_one (s := 0) (ι := ι))) (by simp) fun x => by simp [algebraic_independent_of_adjoin_eq_top]
    | insert a S ha ih =>
      exact prescribed_exponents_mono_congr (bounded_exponents_and (h a) ih) (by rw [Finset.card_insert_of_notMem ha]; exact le_of_eq (by ring))
        fun x => by simp [forall_eq_or_imp]
  exact prescribed_exponents_mono_congr (key univ) (by simp) fun x => by simp

variable [Fintype J] [Fintype J']

def theta_matrix_compatibility (Kv : Type) (s : ℕ) (Num_100 : (J → C → F) → Prop) (φ : (J → C → F) → J → Option P) : Prop :=
  joint_weight_filtration s fun x : (J ⊕ P) × (C ⊕ Kv) → F => algebraic_independent_of_adjoin_eq_top (Num_100 (fun a t => x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = aeval_preserves_congruence (φ fun a t => x (.inl a, .inl t)) (fun a => x (.inl a, r)) p)

def is_admissible_selector (Kv : Type) (s : ℕ) (Num_100 : (modular_matrix_space T × J → C → F) → Prop)
    (Ψ : (modular_matrix_space T × J → C → F) → modular_matrix_space T × J → Option (modular_matrix_space T × P)) : Prop :=
  has_prescribed_valuation_exponents s fun x : modular_matrix_space T → (J ⊕ P) × (C ⊕ Kv) → F => algebraic_independent_of_adjoin_eq_top (Num_100 (fun o t => x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = aeval_preserves_congruence (Ψ fun o t => x o.1 (.inl o.2, .inl t)) (fun o => x o.1 (.inl o.2, r)) (g, p))

lemma is_admissible_selector.mono {Num_100 : (modular_matrix_space T × J → C → F) → Prop} {Ψ : (modular_matrix_space T × J → C → F) → modular_matrix_space T × J → Option (modular_matrix_space T × P)}
    (h : is_admissible_selector Kv s Num_100 Ψ) (hs : s ≤ s') : is_admissible_selector Kv s' Num_100 Ψ :=
  prescribed_exponents_mono_congr h hs fun _ => rfl

lemma theta_matrix_compatibility.matrix_specialization_of_nonzero_coord {Num_100 : (J → C → F) → Prop} {φ : (J → C → F) → J → Option P} (h : theta_matrix_compatibility Kv s Num_100 φ) (d : P → modular_matrix_space T) :
    is_admissible_selector Kv s (fun c => ∀ g, Num_100 fun a => c (g, a)) fun c => matrix_specialization_of_nonzero_coord d fun g => φ fun a => c (g, a) := by
  refine prescribed_exponents_mono_congr (prescribed_exponents_of_prefix_permutation (T := T) (joint_weight_filtration_reindex h fun y => ((Sum.elim 0 d y.1 : modular_matrix_space T), y))) le_rfl fun x => ?_
  rw [← residual_independence_product_formula]; congr 1
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, eq_iff_iff]
  constructor
  · rintro ⟨hG, hm⟩ g
    refine ⟨hG g, fun p r => ?_⟩
    rw [hm (g + d p) p r, eval_shifted_coordinate_1]
  · intro H
    refine ⟨fun g => (H g).1, fun g p r => ?_⟩
    have e := (H (g - d p)).2 p r; rw [sub_add_cancel] at e
    have e2 := eval_shifted_coordinate_1 (d := d) (φ := fun g => φ fun a t => x g (.inl a, .inl t))
      (fun o => x o.1 (.inl o.2, r)) (g - d p) p
    rw [sub_add_cancel] at e2; rw [e, e2]

def valuation_bound_of_not_integral {O G : Type} [Fintype O] (Ψ : O → Option (G × (J' ⊕ P))) (c : O → C → F) (o : G × J') (t : C) : F :=
  aeval_preserves_congruence (uniform_points_of_dehomogenization_2 Ψ) (c · t) o

lemma is_admissible_selector.power_series_map_of_derivations [Fintype C] [Fintype Kv] {Num_100 : (modular_matrix_space T × J → C → F) → Prop} {h_arg_9994 : (modular_matrix_space T × J' → C → F) → Prop}
    {Ψ : (modular_matrix_space T × J → C → F) → modular_matrix_space T × J → Option (modular_matrix_space T × (J' ⊕ P))}
    {h_loc_7724 : (modular_matrix_space T × J' → C → F) → modular_matrix_space T × J' → Option (modular_matrix_space T × Q)} (h : is_admissible_selector Kv s Num_100 Ψ) (h' : is_admissible_selector Kv s' h_arg_9994 h_loc_7724) :
    is_admissible_selector Kv (card J' * (card C + card Kv) + (s + s')) (fun c => Num_100 c ∧ h_arg_9994 (valuation_bound_of_not_integral (Ψ c) c))
      fun c => power_series_map_of_derivations (Ψ c) (h_loc_7724 (valuation_bound_of_not_integral (Ψ c) c)) := by
  let r1 : (J ⊕ (J' ⊕ P)) × (C ⊕ Kv) → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) := fun i =>
    i.1.elim (fun a => .inl (.inl a, i.2)) fun k => k.elim (fun j => .inr (j, i.2)) fun p => .inl (.inr (.inr p), i.2)
  let r2 : (J' ⊕ Q) × (C ⊕ Kv) → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) := fun i =>
    i.1.elim (fun j => .inr (j, i.2)) fun q => .inl (.inr (.inl q), i.2)
  have H := bounded_exponents_and (prescribed_exponents_comp_coordinatewise (f := fun z i => z (r1 i)) h fun i => ⟨r1 i, id, fun _ => rfl⟩)
    (prescribed_exponents_comp_coordinatewise (f := fun z i => z (r2 i)) h' fun i => ⟨r2 i, id, fun _ => rfl⟩)
  let c : (modular_matrix_space T → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) → F) → modular_matrix_space T × J → C → F := fun x o t => x o.1 (.inl o.2, .inl t)
  have H2 := sum_elim_evaluation (q := fun x => (Num_100 (c x) ∧ h_arg_9994 (valuation_bound_of_not_integral (Ψ (c x)) (c x))) ∧ ∀ g p r,
      x g (.inr p, r) = aeval_preserves_congruence (Place_1.power_series_map_of_derivations (Ψ (c x)) (h_loc_7724 (valuation_bound_of_not_integral (Ψ (c x)) (c x)))) (fun o => x o.1 (.inl o.2, r)) (g, p)) H
    (fun x g ad_intertwine_mul_vec => aeval_preserves_congruence (uniform_points_of_dehomogenization_2 (Ψ (c x))) (fun o => x o.1 (.inl o.2, ad_intertwine_mul_vec.2)) (g, ad_intertwine_mul_vec.1)) ?_
  · rw [show card J' * (card C + card Kv) = card (J' × (C ⊕ Kv)) by simp]
    exact H2
  intro x b
  constructor
  · rintro ⟨⟨hG, h1⟩, hG', h2⟩
    have hb : b = fun g ad_intertwine_mul_vec => aeval_preserves_congruence (uniform_points_of_dehomogenization_2 (Ψ (c x))) (fun o => x o.1 (.inl o.2, ad_intertwine_mul_vec.2)) (g, ad_intertwine_mul_vec.1) := by
      funext g ad_intertwine_mul_vec
      rw [eval_dehomogenized_inl]; exact h1 g (.inl ad_intertwine_mul_vec.1) ad_intertwine_mul_vec.2
    subst hb
    refine ⟨rfl, ⟨hG, hG'⟩, fun g p r => ?_⟩
    cases p with
    | inl q => rw [dehomogenized_eval_identity]; exact h2 g q r
    | inr p => rw [eval_right_coordinate]; exact h1 g (.inr p) r
  · rintro ⟨rfl, ⟨hG, hG'⟩, hq⟩
    refine ⟨⟨hG, fun g p r => ?_⟩, hG', fun g q r => ?_⟩
    · cases p with
      | inl j => exact eval_dehomogenized_inl (Ψ := Ψ (c x)) _ (g, j)
      | inr p => have e := hq g (.inr p) r; rw [eval_right_coordinate] at e; exact e
    · have e := hq g (.inl q) r; rw [dehomogenized_eval_identity] at e; exact e

end
end Ari_102.PolynomialEliminationData.Place_1
