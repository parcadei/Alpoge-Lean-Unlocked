module

public import P.EquivariantPrimeFamilyBound_M44042
public import P.ControlledDifferential_M72641

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

namespace FiniteMatching
section
variable {J : Type} (E : J → J → Prop) (g : Equiv.Perm J) (A B : J → F)

def exists_strip_exp_power (a : J) : Prop := A a = 1 ∧ B (g a) = 1 ∧ E a (g a)
def indexed_field_element_1 (a : J) : F := A a + algebraic_independent_of_adjoin_eq_top (exists_strip_exp_power E g A B a)
def section_coefficient (s : J) : F := B s + algebraic_independent_of_adjoin_eq_top (exists_strip_exp_power E g A B (g.symm s))
def basis_comparison_of_congruent_brackets : List (Equiv.Perm J) → (J → F) → (J → F) → J → Option J
  | [], _, _, _ => none
  | g :: integral_and_residue_independent, A, B, a => if exists_strip_exp_power E g A B a then some (g a) else basis_comparison_of_congruent_brackets integral_and_residue_independent (indexed_field_element_1 E g A B) (section_coefficient E g A B) a

variable {E g A B} {integral_and_residue_independent : List (Equiv.Perm J)} {a a' s : J}

lemma left_remainder_eq_one_iff : indexed_field_element_1 E g A B a = 1 ↔ A a = 1 ∧ ¬ exists_strip_exp_power E g A B a := by
  by_cases h : exists_strip_exp_power E g A B a
  · simp [indexed_field_element_1, h, h.1]
  · simp [indexed_field_element_1, h]

lemma right_remainder_eq_one_iff : section_coefficient E g A B s = 1 ↔ B s = 1 ∧ ¬ exists_strip_exp_power E g A B (g.symm s) := by
  by_cases h : exists_strip_exp_power E g A B (g.symm s)
  · have : B s = 1 := by simpa using h.2.1
    simp [section_coefficient, h, this]
  · simp [section_coefficient, h]

lemma lookup_head_succeeds (h : exists_strip_exp_power E g A B a) : basis_comparison_of_congruent_brackets E (g :: integral_and_residue_independent) A B a = some (g a) := by simp [basis_comparison_of_congruent_brackets, h]
lemma section_lookup_identity (h : ¬ exists_strip_exp_power E g A B a) : basis_comparison_of_congruent_brackets E (g :: integral_and_residue_independent) A B a = basis_comparison_of_congruent_brackets E integral_and_residue_independent (indexed_field_element_1 E g A B) (section_coefficient E g A B) a := by
  simp [basis_comparison_of_congruent_brackets, h]

lemma matching_some_spec (h : basis_comparison_of_congruent_brackets E integral_and_residue_independent A B a = some s) : A a = 1 ∧ B s = 1 ∧ E a s := by
  induction integral_and_residue_independent generalizing A B with
  | nil => exact absurd h nofun
  | cons g integral_and_residue_independent ih =>
    by_cases c : exists_strip_exp_power E g A B a
    · obtain rfl := Option.some.inj ((lookup_head_succeeds c).symm.trans h)
      exact c
    · obtain ⟨h1, h2, h3⟩ := ih ((section_lookup_identity c).symm.trans h)
      exact ⟨(left_remainder_eq_one_iff.1 h1).1, (right_remainder_eq_one_iff.1 h2).1, h3⟩

lemma bracket_comparison_eq_none (h : exists_strip_exp_power E g A B a) : basis_comparison_of_congruent_brackets E integral_and_residue_independent (indexed_field_element_1 E g A B) (section_coefficient E g A B) a = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e => (left_remainder_eq_one_iff.1 (matching_some_spec e).1).2 h

lemma partial_assignment_injective (h : basis_comparison_of_congruent_brackets E integral_and_residue_independent A B a = some s) (h' : basis_comparison_of_congruent_brackets E integral_and_residue_independent A B a' = some s) : a = a' := by
  induction integral_and_residue_independent generalizing A B with
  | nil => exact absurd h nofun
  | cons g integral_and_residue_independent ih =>
    have theta_coordinate_value_pow_four_transform : ∀ {a a'}, exists_strip_exp_power E g A B a → ¬ exists_strip_exp_power E g A B a' → basis_comparison_of_congruent_brackets E (g :: integral_and_residue_independent) A B a = some s →
        basis_comparison_of_congruent_brackets E (g :: integral_and_residue_independent) A B a' ≠ some s := fun c c' h h' => by
      obtain rfl := Option.some.inj ((lookup_head_succeeds c).symm.trans h)
      exact (right_remainder_eq_one_iff.1 (matching_some_spec ((section_lookup_identity c').symm.trans h')).2.1).2 (by simpa using c)
    by_cases c : exists_strip_exp_power E g A B a <;> by_cases c' : exists_strip_exp_power E g A B a'
    · rw [lookup_head_succeeds c] at h
      rw [lookup_head_succeeds c', ← h] at h'
      exact (g.injective (Option.some.inj h')).symm
    · exact absurd h' (theta_coordinate_value_pow_four_transform c c' h)
    · exact absurd h (theta_coordinate_value_pow_four_transform c' c h')
    · exact ih ((section_lookup_identity c).symm.trans h) ((section_lookup_identity c').symm.trans h')

lemma image_ne_of_unassigned (ha : A a = 1) (hs : B s = 1) (e : E a s) (h : basis_comparison_of_congruent_brackets E integral_and_residue_independent A B a = none)
    (h' : ∀ a', basis_comparison_of_congruent_brackets E integral_and_residue_independent A B a' ≠ some s) : ∀ g ∈ integral_and_residue_independent, g a ≠ s := by
  induction integral_and_residue_independent generalizing A B with
  | nil => exact nofun
  | cons g integral_and_residue_independent ih =>
    have c : ¬ exists_strip_exp_power E g A B a := fun c => absurd ((lookup_head_succeeds c).symm.trans h) nofun
    have c' : ¬ exists_strip_exp_power E g A B (g.symm s) := fun c => h' _ ((lookup_head_succeeds c).trans (by simp))
    refine List.forall_mem_cons.2 ⟨fun n => c ⟨ha, n ▸ hs, n ▸ e⟩, ih (left_remainder_eq_one_iff.2 ⟨ha, c⟩)
      (right_remainder_eq_one_iff.2 ⟨hs, c'⟩) ((section_lookup_identity c).symm.trans h) fun a' n => h' a' ?_⟩
    exact (section_lookup_identity (left_remainder_eq_one_iff.1 (matching_some_spec n).1).2).trans n

lemma partial_assignment_domain_criterion : (algebraic_independent_of_adjoin_eq_top (basis_comparison_of_congruent_brackets E (g :: integral_and_residue_independent) A B a ≠ none) : F) =
    algebraic_independent_of_adjoin_eq_top (exists_strip_exp_power E g A B a) + algebraic_independent_of_adjoin_eq_top (basis_comparison_of_congruent_brackets E integral_and_residue_independent (indexed_field_element_1 E g A B) (section_coefficient E g A B) a ≠ none) := by
  by_cases c : exists_strip_exp_power E g A B a
  · simp [lookup_head_succeeds c, bracket_comparison_eq_none c, c]
  · simp [section_lookup_identity c, c]

lemma constant_weight_root_presentation [Fintype J] (u : J → F) : exists_full_root_presentation (fun _ => 1) (basis_comparison_of_congruent_brackets E (g :: integral_and_residue_independent) A B) u (some s) =
    algebraic_independent_of_adjoin_eq_top (exists_strip_exp_power E g A B (g.symm s)) * u (g.symm s) +
      exists_full_root_presentation (fun _ => 1) (basis_comparison_of_congruent_brackets E integral_and_residue_independent (indexed_field_element_1 E g A B) (section_coefficient E g A B)) u (some s) := by
  rw [← sum_indicator_eq_mul (g.symm s) fun a => algebraic_independent_of_adjoin_eq_top (exists_strip_exp_power E g A B a) * u a, exists_full_root_presentation, exists_full_root_presentation, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases c : exists_strip_exp_power E g A B a
  · simp [lookup_head_succeeds c, bracket_comparison_eq_none c, c, Equiv.eq_symm_apply]
  · simp [section_lookup_identity c, c]
end

lemma joint_filtration_sum {ι κ : Type} [Fintype κ] {s s' : ℕ} {G : (ι → F) → κ → F} {Φ : (ι ⊕ κ → F) → DifferentialHeightData}
    (h : ∀ k, joint_weight_filtration s fun x : ι ⊕ κ → F => algebraic_independent_of_adjoin_eq_top (x (.inr k) = G (fun i => x (.inl i)) k)) (h' : joint_weight_filtration s' Φ) :
    joint_weight_filtration (card κ + (card κ * s + s')) fun x => Φ (Sum.elim x (G x)) :=
  Mie_100.use (joint_weight_filtration_congr (joint_weight_filtration_forall h) fun _ => indicator_congr funext_iff) h'

lemma joint_filtration_of_coordinate_dependence {coordinate_bilinear_form : Type} (L : Finset coordinate_bilinear_form) : ∀ {ι : Type} {o a b : (ι → F) → F} {f f' : (ι → F) → coordinate_bilinear_form → F},
    depends_on_one_coordinate o → depends_on_one_coordinate a → depends_on_one_coordinate b → (∀ t, depends_on_one_coordinate (f · t)) → (∀ t, depends_on_one_coordinate (f' · t)) →
    joint_weight_filtration (129 * #L + 1) fun x => algebraic_independent_of_adjoin_eq_top (o x = algebraic_independent_of_adjoin_eq_top (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    exact fun ho ha hb _ _ => joint_weight_filtration_congr (joint_weight_filtration_ternary ho ha hb fun o a b => o = algebraic_independent_of_adjoin_eq_top (a = 1 ∧ b = 1)) fun x => by simp
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    have before := ih (ι := ι ⊕ Unit) (.exists_complex_lattice_realization (.inr ())) (ha.exists_polynomial_lift_with_support .inl) (hb.exists_polynomial_lift_with_support .inl) (fun t => (hf t).exists_polynomial_lift_with_support .inl)
      fun t => (hf' t).exists_polynomial_lift_with_support .inl
    have step := joint_filtration_four_inputs (ι := ι ⊕ Unit) (ho.exists_polynomial_lift_with_support .inl) (.exists_complex_lattice_realization (.inr ())) ((hf t).exists_polynomial_lift_with_support .inl) ((hf' t).exists_polynomial_lift_with_support .inl)
      fun o w c c' => o = w * algebraic_independent_of_adjoin_eq_top (c = c')
    refine (joint_filtration_sum (G := fun x _ => algebraic_independent_of_adjoin_eq_top (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) (fun _ => before) step).mono
      (by simp [ht]; omega) fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, indicator_mul_indicator, forall_mem_insert]
    exact congrArg (fun p => algebraic_independent_of_adjoin_eq_top (o x = algebraic_independent_of_adjoin_eq_top p)) (propext (by tauto))

variable {J coordinate_bilinear_form Kv : Type} [Fintype J] [Fintype coordinate_bilinear_form] [Fintype Kv]

lemma joint_filtration_of_pairwise_dependence (integral_and_residue_independent : List (Equiv.Perm J)) : ∀ {ι : Type} {A B m : (ι → F) → J → F} {f f' : (ι → F) → J → coordinate_bilinear_form → F}
    {u o : (ι → F) → J → Kv → F}, (∀ a, depends_on_one_coordinate (A · a)) → (∀ s, depends_on_one_coordinate (B · s)) → (∀ a, depends_on_one_coordinate (m · a)) →
    (∀ a t, depends_on_one_coordinate (f · a t)) → (∀ s t, depends_on_one_coordinate (f' · s t)) → (∀ a v, depends_on_one_coordinate (u · a v)) → (∀ s v, depends_on_one_coordinate (o · s v)) →
    joint_weight_filtration ((400 * integral_and_residue_independent.length + 1) * (card J * (card coordinate_bilinear_form + card Kv + 1))) fun x =>
      algebraic_independent_of_adjoin_eq_top ((∀ a, m x a = algebraic_independent_of_adjoin_eq_top (basis_comparison_of_congruent_brackets (fun a s => ∀ t, f x a t = f' x s t) integral_and_residue_independent (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v = exists_full_root_presentation (fun _ => 1) (basis_comparison_of_congruent_brackets (fun a s => ∀ t, f x a t = f' x s t) integral_and_residue_independent (A x) (B x))
          (u x · v) (some s)) := by
  induction integral_and_residue_independent with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    refine (joint_weight_filtration_and (joint_weight_filtration_forall fun a => joint_weight_filtration_ternary (hm a) (hm a) (hm a) fun c _ _ => c = 0)
      (joint_weight_filtration_forall fun p : J × Kv => joint_weight_filtration_ternary (ho p.1 p.2) (ho p.1 p.2) (ho p.1 p.2) fun c _ _ => c = 0)).mono ?_ fun x => ?_
    · simp only [Fintype.card_prod, List.length_nil]
      nlinarith [Nat.zero_le (card J * card coordinate_bilinear_form)]
    · simp [basis_comparison_of_congruent_brackets, exists_full_root_presentation]
  | cons g integral_and_residue_independent ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have padic_complex_valuation_partial_deriv : ∀ {φ : (ι → F) → F}, depends_on_one_coordinate φ →
        depends_on_one_coordinate fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => φ fun i => x (.inl (.inl i)) :=
      fun h => h.exists_polynomial_lift_with_support fun i => Sum.inl (Sum.inl i)
    have hh : ∀ a, depends_on_one_coordinate fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => x (.inl (.inr a)) := fun _ => .exists_complex_lattice_realization _
    have support_condition_1 := ih (ι := (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv) (A := fun x a => x (.inr (.inl (.inl a))))
      (B := fun x s => x (.inr (.inl (.inr s)))) (m := fun x a => x (.inr (.inr (.inl a))))
      (o := fun x s v => x (.inr (.inr (.inr (s, v))))) (fun _ => .exists_complex_lattice_realization _) (fun _ => .exists_complex_lattice_realization _) (fun _ => .exists_complex_lattice_realization _)
      (fun a t => padic_complex_valuation_partial_deriv (hf a t)) (fun s t => padic_complex_valuation_partial_deriv (hf' s t)) (fun a v => padic_complex_valuation_partial_deriv (hu a v)) fun _ _ => .exists_complex_lattice_realization _
    have update := joint_filtration_sum (s := 128) (G := fun x : ι ⊕ J → F => Sum.elim
      (Sum.elim (fun a => A (fun i => x (.inl i)) a + x (.inr a)) fun s =>
        B (fun i => x (.inl i)) s + x (.inr (g.symm s)))
      (Sum.elim (fun a => m (fun i => x (.inl i)) a + x (.inr a)) fun p =>
        o (fun i => x (.inl i)) p.1 p.2 + x (.inr (g.symm p.1)) * u (fun i => x (.inl i)) (g.symm p.1) p.2)) (by
        rintro ((a | s) | a | ⟨s, v⟩)
        · exact growth_le_of_power_bound (joint_weight_filtration_ternary (.exists_complex_lattice_realization _) (padic_complex_valuation_partial_deriv (hA a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact growth_le_of_power_bound (joint_weight_filtration_ternary (.exists_complex_lattice_realization _) (padic_complex_valuation_partial_deriv (hB s)) (hh (g.symm s)) fun w c h => w = c + h) (by omega)
        · exact growth_le_of_power_bound (joint_weight_filtration_ternary (.exists_complex_lattice_realization _) (padic_complex_valuation_partial_deriv (hm a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact joint_filtration_four_inputs (.exists_complex_lattice_realization _) (padic_complex_valuation_partial_deriv (ho s v)) (hh (g.symm s)) (padic_complex_valuation_partial_deriv (hu (g.symm s) v)) fun w c h y => w = c + h * y) support_condition_1
    have round := joint_filtration_sum (G := fun x a => algebraic_independent_of_adjoin_eq_top (exists_strip_exp_power (fun a s => ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a => joint_weight_filtration_congr (joint_filtration_of_coordinate_dependence univ (.exists_complex_lattice_realization (.inr a)) ((hA a).exists_polynomial_lift_with_support .inl) ((hB (g a)).exists_polynomial_lift_with_support .inl)
        (fun t => (hf a t).exists_polynomial_lift_with_support .inl) fun t => (hf' (g a) t).exists_polynomial_lift_with_support .inl) fun x => by simp [exists_strip_exp_power]) update
    refine round.mono ?_ fun x => indicator_congr ?_
    · simp only [Fintype.card_sum, Fintype.card_prod, List.length_cons, card_univ]
      nlinarith [Nat.zero_le (card J * card coordinate_bilinear_form), Nat.zero_le (card J * card Kv)]
    have flip : ∀ c h w : F, c + h = w ↔ c = h + w := by decide
    simp only [Sum.elim_inl, Sum.elim_inr, partial_assignment_domain_criterion, constant_weight_root_presentation, flip]
    rfl

end FiniteMatching

open FiniteMatching in
theorem exists_uniform_partial_matching : ∃ c, ∀ (J coordinate_bilinear_form Kv : Type) [Fintype J] [Fintype coordinate_bilinear_form] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option coordinate_bilinear_form → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : coordinate_bilinear_form → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      joint_weight_filtration (c * q ^ 2 * card J * (card coordinate_bilinear_form + card Kv + 1)) fun x : Bool × J × Option coordinate_bilinear_form ⊕ J ⊕ Bool × J × Kv → F =>
        algebraic_independent_of_adjoin_eq_top ((∀ a, x (.inr (.inl a)) = algebraic_independent_of_adjoin_eq_top (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = exists_full_root_presentation (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := by
  refine ⟨801, fun J coordinate_bilinear_form Kv _ _ _ q hq => ?_⟩
  obtain ⟨g, hg⟩ := exists_map_hitting_large_finsets (J := J) q
  refine ⟨fun k => basis_comparison_of_congruent_brackets (fun a s => ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a => k (false, a, none)) fun s => k (true, s, none), fun k a b s => partial_assignment_injective, fun k a s => matching_some_spec,
    fun k γ => ?_, ?_⟩
  · by_contra exi_138
    rw [not_or, not_le, not_le] at exi_138
    obtain ⟨r, a, ha, hs⟩ := hg _ _ exi_138.1 exi_138.2
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 ha
    obtain ⟨-, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := mem_filter.1 hs
    refine image_ne_of_unassigned ?_ ?_ ?_ a3 mul_vec_eq_zero_of_det_ne_zero (g r) (List.mem_ofFn.2 ⟨r, rfl⟩) rfl
    exacts [a1, s1, fun t => (a2 t).trans (s2 t).symm]
  · refine growth_le_of_power_bound (joint_filtration_of_pairwise_dependence (List.ofFn g) (fun _ => .exists_complex_lattice_realization _) (fun _ => .exists_complex_lattice_realization _) (fun _ => .exists_complex_lattice_realization _) (fun _ _ => .exists_complex_lattice_realization _)
      (fun _ _ => .exists_complex_lattice_realization _) (fun _ _ => .exists_complex_lattice_realization _) fun _ _ => .exists_complex_lattice_realization _) ?_
    rw [List.length_ofFn, mul_assoc (801 * q ^ 2)]
    exact Nat.mul_le_mul_right _ (by nlinarith)

end
end Ari_102.PolynomialEliminationData
