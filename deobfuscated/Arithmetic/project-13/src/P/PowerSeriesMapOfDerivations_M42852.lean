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
  prescribed_exponents_mono_congr (prescribed_exponents_sum h) le_rfl fun x => (h_arg_4220.sum_indicator_unique _ (e x)).symm

lemma bounded_exponents_and {p q : (modular_matrix_space T → ι → F) → Prop} (h : has_prescribed_valuation_exponents s fun x => algebraic_independent_of_adjoin_eq_top (p x)) (h' : has_prescribed_valuation_exponents s' fun x => algebraic_independent_of_adjoin_eq_top (q x)) :
    has_prescribed_valuation_exponents (s + s') fun x => algebraic_independent_of_adjoin_eq_top (p x ∧ q x) := prescribed_exponents_mono_congr (real_matrix_map_mul h h') le_rfl fun _ => indicator_and_1 _ _

lemma joint_indicator_bound {I : Type} [Fintype I] {p : I → (modular_matrix_space T → ι → F) → Prop} (h : ∀ i, has_prescribed_valuation_exponents s fun x => algebraic_independent_of_adjoin_eq_top (p i x)) :
    has_prescribed_valuation_exponents (card I * s) fun x => algebraic_independent_of_adjoin_eq_top (∀ i, p i x) := by
  have key : ∀ S : Finset I, has_prescribed_valuation_exponents (#S * s) fun x => algebraic_independent_of_adjoin_eq_top (∀ i ∈ S, p i x) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact prescribed_exponents_mono_congr (exists_nonzero_twisted_power_sum.loc (joint_weight_filtration_one (s := 0))) (by simp) fun x => by simp
    | insert i S hi ih => exact prescribed_exponents_mono_congr (bounded_exponents_and (h i) ih) (by simp [hi, add_mul, add_comm]) fun x => by simp
  simpa using key univ

variable [Fintype J] [Fintype J']

def theta_matrix_compatibility (Kv : Type) (s : ℕ) (Num_100 : (J → C → F) → Prop) (φ : (J → C → F) → J → Option P) : Prop :=
  joint_weight_filtration s fun x : (J ⊕ P) × (C ⊕ Kv) → F => algebraic_independent_of_adjoin_eq_top (Num_100 (fun a t => x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = aeval_preserves_congruence (φ fun a t => x (.inl a, .inl t)) (fun a => x (.inl a, r)) p)

def is_admissible_selector (Kv : Type) (s : ℕ) (Num_100 : (modular_matrix_space T × J → C → F) → Prop)
    (Ψ : (modular_matrix_space T × J → C → F) → modular_matrix_space T × J → Option (modular_matrix_space T × P)) : Prop :=
  has_prescribed_valuation_exponents s fun x : modular_matrix_space T → (J ⊕ P) × (C ⊕ Kv) → F => algebraic_independent_of_adjoin_eq_top (Num_100 (fun o t => x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = aeval_preserves_congruence (Ψ fun o t => x o.1 (.inl o.2, .inl t)) (fun o => x o.1 (.inl o.2, r)) (g, p))

lemma is_admissible_selector.mono {Num_100 : (modular_matrix_space T × J → C → F) → Prop} {Ψ : (modular_matrix_space T × J → C → F) → modular_matrix_space T × J → Option (modular_matrix_space T × P)}
    (h : is_admissible_selector Kv s Num_100 Ψ) (hs : s ≤ s') : is_admissible_selector Kv s' Num_100 Ψ := exists_nonzero_twisted_power_sum.mono h hs

lemma theta_matrix_compatibility.matrix_specialization_of_nonzero_coord {Num_100 : (J → C → F) → Prop} {φ : (J → C → F) → J → Option P} (h : theta_matrix_compatibility Kv s Num_100 φ) (d : P → modular_matrix_space T) :
    is_admissible_selector Kv s (fun c => ∀ g, Num_100 fun a => c (g, a)) fun c => matrix_specialization_of_nonzero_coord d fun g => φ fun a => c (g, a) := by
  refine prescribed_exponents_mono_congr (prescribed_exponents_of_prefix_permutation (joint_weight_filtration_reindex h fun y => (y.1.elim 0 d, y))) le_rfl fun x => ?_
  simp only [prod_indicator_eq_indicator_forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, forall_and]
  refine indicator_congr (and_congr_right' ⟨fun H g p r => by rw [H, eval_shifted_coordinate_1], fun H g p r => ?_⟩)
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + d p := ⟨g - d p, by simp⟩
  rw [H, eval_shifted_coordinate_1]

def valuation_bound_of_not_integral {O G : Type} [Fintype O] (Ψ : O → Option (G × (J' ⊕ P))) (c : O → C → F) (o : G × J') (t : C) : F :=
  aeval_preserves_congruence (uniform_points_of_dehomogenization_2 Ψ) (c · t) o

lemma is_admissible_selector.power_series_map_of_derivations [Fintype C] [Fintype Kv] {Num_100 : (modular_matrix_space T × J → C → F) → Prop} {h_arg_9994 : (modular_matrix_space T × J' → C → F) → Prop}
    {Ψ : (modular_matrix_space T × J → C → F) → modular_matrix_space T × J → Option (modular_matrix_space T × (J' ⊕ P))}
    {h_loc_7724 : (modular_matrix_space T × J' → C → F) → modular_matrix_space T × J' → Option (modular_matrix_space T × Q)} (h : is_admissible_selector Kv s Num_100 Ψ) (h' : is_admissible_selector Kv s' h_arg_9994 h_loc_7724) :
    is_admissible_selector Kv (card J' * (card C + card Kv) + (s + s')) (fun c => Num_100 c ∧ h_arg_9994 (valuation_bound_of_not_integral (Ψ c) c))
      fun c => power_series_map_of_derivations (Ψ c) (h_loc_7724 (valuation_bound_of_not_integral (Ψ c) c)) := by
  have h1 := prescribed_exponents_comp_coordinatewise (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J ⊕ J' ⊕ P) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inl (.inl a, i.2)) (Sum.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inr p), i.2))))
    h fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  have h2 := prescribed_exponents_comp_coordinatewise (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J' ⊕ Q) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inl p), i.2))) h' fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  refine prescribed_exponents_mono_congr (sum_elim_evaluation (bounded_exponents_and h1 h2) (fun x g i => aeval_preserves_congruence (uniform_points_of_dehomogenization_2 (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
    (fun o => x o.1 (.inl o.2, i.2)) (g, i.1)) fun x b => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := J'), Sum.forall (α := Q), dehomogenized_eval_identity, eval_right_coordinate]
  constructor
  · rintro ⟨⟨g1, e1⟩, g2, e2⟩
    obtain rfl : b = fun g i => aeval_preserves_congruence (uniform_points_of_dehomogenization_2 (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
        (fun o => x o.1 (.inl o.2, i.2)) (g, i.1) :=
      funext₂ fun g i => ((e1 g).1 i.1 i.2).trans (eval_dehomogenized_inl _ (g, i.1)).symm
    exact ⟨rfl, ⟨g1, g2⟩, fun g => ⟨e2 g, (e1 g).2⟩⟩
  · rintro ⟨rfl, ⟨g1, g2⟩, e⟩
    exact ⟨⟨g1, fun g => ⟨fun _ _ => eval_dehomogenized_inl .., (e g).2⟩⟩, g2, fun g => (e g).1⟩

end
end Ari_102.PolynomialEliminationData.Place_1
