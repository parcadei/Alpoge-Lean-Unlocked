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
  | g :: integral_and_residue_independent, A, B, a =>
    if exists_strip_exp_power E g A B a then some (g a) else basis_comparison_of_congruent_brackets integral_and_residue_independent (indexed_field_element_1 E g A B) (section_coefficient E g A B) a

variable {E g A B} {integral_and_residue_independent : List (Equiv.Perm J)} {a a' s : J}

lemma left_remainder_eq_one_iff : indexed_field_element_1 E g A B a = 1 ↔ A a = 1 ∧ ¬ exists_strip_exp_power E g A B a := by
  by_cases h : exists_strip_exp_power E g A B a <;> simp [indexed_field_element_1, h]
  all_goals simp [h.1]

lemma right_remainder_eq_one_iff : section_coefficient E g A B s = 1 ↔ B s = 1 ∧ ¬ exists_strip_exp_power E g A B (g.symm s) := by
  by_cases h : exists_strip_exp_power E g A B (g.symm s) <;> simp [section_coefficient, h]
  all_goals simp [(by simpa using h.2.1 : B s = 1)]

lemma lookup_head_succeeds (h : exists_strip_exp_power E g A B a) : basis_comparison_of_congruent_brackets E (g :: integral_and_residue_independent) A B a = some (g a) := by simp [basis_comparison_of_congruent_brackets, h]
lemma section_lookup_identity (h : ¬ exists_strip_exp_power E g A B a) :
    basis_comparison_of_congruent_brackets E (g :: integral_and_residue_independent) A B a = basis_comparison_of_congruent_brackets E integral_and_residue_independent (indexed_field_element_1 E g A B) (section_coefficient E g A B) a := by simp [basis_comparison_of_congruent_brackets, h]

lemma matching_some_spec (h : basis_comparison_of_congruent_brackets E integral_and_residue_independent A B a = some s) : A a = 1 ∧ B s = 1 ∧ E a s := by
  induction integral_and_residue_independent generalizing A B with
  | nil => simp [basis_comparison_of_congruent_brackets] at h
  | cons g integral_and_residue_independent ih =>
    by_cases hh : exists_strip_exp_power E g A B a
    · rw [lookup_head_succeeds hh] at h; cases h; exact hh
    · rw [section_lookup_identity hh] at h
      obtain ⟨h1, h2, h3⟩ := ih (A := _) (B := _) h
      exact ⟨(left_remainder_eq_one_iff.1 h1).1, (right_remainder_eq_one_iff.1 h2).1, h3⟩

lemma bracket_comparison_eq_none (h : exists_strip_exp_power E g A B a) : basis_comparison_of_congruent_brackets E integral_and_residue_independent (indexed_field_element_1 E g A B) (section_coefficient E g A B) a = none := by
  rcases e : basis_comparison_of_congruent_brackets E integral_and_residue_independent (indexed_field_element_1 E g A B) (section_coefficient E g A B) a with _ | s
  · rfl
  · exact ((left_remainder_eq_one_iff.1 (matching_some_spec e).1).2 h).elim

lemma partial_assignment_injective (h : basis_comparison_of_congruent_brackets E integral_and_residue_independent A B a = some s) (h' : basis_comparison_of_congruent_brackets E integral_and_residue_independent A B a' = some s) : a = a' := by
  induction integral_and_residue_independent generalizing A B with
  | nil => simp [basis_comparison_of_congruent_brackets] at h
  | cons g integral_and_residue_independent ih =>
    by_cases ha : exists_strip_exp_power E g A B a <;> by_cases ha' : exists_strip_exp_power E g A B a'
    · rw [lookup_head_succeeds ha] at h; rw [lookup_head_succeeds ha'] at h'
      exact g.injective (Option.some_injective _ (h.trans h'.symm))
    · rw [lookup_head_succeeds ha] at h; cases h; rw [section_lookup_identity ha'] at h'
      exact ((right_remainder_eq_one_iff.1 (matching_some_spec h').2.1).2 (by rwa [Equiv.symm_apply_apply])).elim
    · rw [lookup_head_succeeds ha'] at h'; cases h'; rw [section_lookup_identity ha] at h
      exact ((right_remainder_eq_one_iff.1 (matching_some_spec h).2.1).2 (by rwa [Equiv.symm_apply_apply])).elim
    · rw [section_lookup_identity ha] at h; rw [section_lookup_identity ha'] at h'
      exact ih (A := _) (B := _) h h'

lemma image_ne_of_unassigned (ha : A a = 1) (hs : B s = 1) (e : E a s) (h : basis_comparison_of_congruent_brackets E integral_and_residue_independent A B a = none)
    (h' : ∀ a', basis_comparison_of_congruent_brackets E integral_and_residue_independent A B a' ≠ some s) : ∀ g ∈ integral_and_residue_independent, g a ≠ s := by
  induction integral_and_residue_independent generalizing A B with
  | nil => simp
  | cons g integral_and_residue_independent ih =>
    have hn : ¬ exists_strip_exp_power E g A B a := fun hh => by rw [lookup_head_succeeds hh] at h; cases h
    rw [section_lookup_identity hn] at h
    have hs' : ¬ exists_strip_exp_power E g A B (g.symm s) := fun hh =>
      h' (g.symm s) (by rw [lookup_head_succeeds hh, Equiv.apply_symm_apply])
    rintro g' (_ | ⟨_, hg'⟩)
    · intro q; subst q; exact hn (by unfold exists_strip_exp_power; exact ⟨ha, hs, e⟩)
    · refine ih (A := indexed_field_element_1 E g A B) (B := section_coefficient E g A B) (left_remainder_eq_one_iff.2 ⟨ha, hn⟩)
        (right_remainder_eq_one_iff.2 ⟨hs, hs'⟩) h (fun a' q => ?_) g' hg'
      by_cases ha' : exists_strip_exp_power E g A B a'
      · rw [bracket_comparison_eq_none ha'] at q; cases q
      · exact h' a' (by rw [section_lookup_identity ha']; exact q)

lemma partial_assignment_domain_criterion : (algebraic_independent_of_adjoin_eq_top (basis_comparison_of_congruent_brackets E (g :: integral_and_residue_independent) A B a ≠ none) : F) =
    algebraic_independent_of_adjoin_eq_top (exists_strip_exp_power E g A B a) + algebraic_independent_of_adjoin_eq_top (basis_comparison_of_congruent_brackets E integral_and_residue_independent (indexed_field_element_1 E g A B) (section_coefficient E g A B) a ≠ none) := by
  by_cases hh : exists_strip_exp_power E g A B a <;> simp [lookup_head_succeeds, section_lookup_identity, bracket_comparison_eq_none, hh]

lemma constant_weight_root_presentation [Fintype J] (u : J → F) : exists_full_root_presentation (fun _ => 1) (basis_comparison_of_congruent_brackets E (g :: integral_and_residue_independent) A B) u (some s) =
    algebraic_independent_of_adjoin_eq_top (exists_strip_exp_power E g A B (g.symm s)) * u (g.symm s) +
      exists_full_root_presentation (fun _ => 1) (basis_comparison_of_congruent_brackets E integral_and_residue_independent (indexed_field_element_1 E g A B) (section_coefficient E g A B)) u (some s) := by
  simp only [exists_full_root_presentation]
  rw [← sum_indicator_eq_mul (g.symm s) fun j => (algebraic_independent_of_adjoin_eq_top (exists_strip_exp_power E g A B j) : F) * u j, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hh : exists_strip_exp_power E g A B j <;> simp [lookup_head_succeeds, section_lookup_identity, bracket_comparison_eq_none, hh, Equiv.eq_symm_apply]
end

lemma joint_filtration_sum {ι κ : Type} [Fintype κ] {s s' : ℕ} {G : (ι → F) → κ → F} {Φ : (ι ⊕ κ → F) → DifferentialHeightData}
    (h : ∀ k, joint_weight_filtration s fun x : ι ⊕ κ → F => algebraic_independent_of_adjoin_eq_top (x (.inr k) = G (fun i => x (.inl i)) k))
    (h' : joint_weight_filtration s' Φ) : joint_weight_filtration (card κ + (card κ * s + s')) fun x => Φ (Sum.elim x (G x)) := by
  exact Mie_100.use (g := G) (joint_weight_filtration_congr (joint_weight_filtration_forall h) fun _ => indicator_congr funext_iff) h'

lemma joint_filtration_of_coordinate_dependence {coordinate_bilinear_form : Type} (L : Finset coordinate_bilinear_form) : ∀ {ι : Type} {o a b : (ι → F) → F}
    {f f' : (ι → F) → coordinate_bilinear_form → F}, depends_on_one_coordinate o → depends_on_one_coordinate a → depends_on_one_coordinate b → (∀ t, depends_on_one_coordinate (f · t)) → (∀ t, depends_on_one_coordinate (f' · t)) →
    joint_weight_filtration (129 * #L + 1) fun x => algebraic_independent_of_adjoin_eq_top (o x = algebraic_independent_of_adjoin_eq_top (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι o a b f f' ho ha hb _ _
    exact (joint_weight_filtration_ternary ho ha hb fun o a b => o = algebraic_independent_of_adjoin_eq_top (a = 1 ∧ b = 1)).mono (by simp)
      fun x => indicator_congr (by simp)
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    refine (joint_filtration_sum (κ := Unit) (G := fun x _ => algebraic_independent_of_adjoin_eq_top (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t))
      (fun _ => ih (depends_on_one_coordinate.exists_complex_lattice_realization _) (ha.exists_polynomial_lift_with_support Sum.inl) (hb.exists_polynomial_lift_with_support Sum.inl) (fun t => (hf t).exists_polynomial_lift_with_support Sum.inl)
        fun t => (hf' t).exists_polynomial_lift_with_support Sum.inl)
      (joint_filtration_four_inputs (ho.exists_polynomial_lift_with_support Sum.inl) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr ())) ((hf t).exists_polynomial_lift_with_support Sum.inl) ((hf' t).exists_polynomial_lift_with_support Sum.inl)
        fun o w c c' => o = w * algebraic_independent_of_adjoin_eq_top (c = c'))).mono
      (by simp [card_insert_of_notMem ht] <;> omega) fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, indicator_mul_indicator]
    congr 2
    exact indicator_congr (by rw [forall_mem_insert]; tauto)

variable {J coordinate_bilinear_form Kv : Type} [Fintype J] [Fintype coordinate_bilinear_form] [Fintype Kv]

lemma joint_filtration_of_pairwise_dependence (integral_and_residue_independent : List (Equiv.Perm J)) : ∀ {ι : Type} {A B m : (ι → F) → J → F}
    {f f' : (ι → F) → J → coordinate_bilinear_form → F} {u o : (ι → F) → J → Kv → F}, (∀ a, depends_on_one_coordinate (A · a)) →
    (∀ s, depends_on_one_coordinate (B · s)) → (∀ a, depends_on_one_coordinate (m · a)) → (∀ a t, depends_on_one_coordinate (f · a t)) → (∀ s t, depends_on_one_coordinate (f' · s t)) →
    (∀ a v, depends_on_one_coordinate (u · a v)) → (∀ s v, depends_on_one_coordinate (o · s v)) →
    joint_weight_filtration ((400 * integral_and_residue_independent.length + 1) * (card J * (card coordinate_bilinear_form + card Kv + 1))) fun x =>
      algebraic_independent_of_adjoin_eq_top ((∀ a, m x a = algebraic_independent_of_adjoin_eq_top (basis_comparison_of_congruent_brackets (fun a s => ∀ t, f x a t = f' x s t) integral_and_residue_independent (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v =
          exists_full_root_presentation (fun _ => 1) (basis_comparison_of_congruent_brackets (fun a s => ∀ t, f x a t = f' x s t) integral_and_residue_independent (A x) (B x)) (u x · v)
            (some s)) := by
  induction integral_and_residue_independent with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    exact (joint_weight_filtration_and (joint_weight_filtration_forall fun a => joint_weight_filtration_ternary (hm a) (hm a) (hm a) fun c _ _ => c = 0)
      (joint_weight_filtration_forall fun s => joint_weight_filtration_forall fun v => joint_weight_filtration_ternary (ho s v) (ho s v) (ho s v) fun c _ _ => c = 0)).mono
      (by simp only [List.length_nil]; nlinarith [Nat.zero_le (card J * card coordinate_bilinear_form)])
      fun x => by simp [basis_comparison_of_congruent_brackets, exists_full_root_presentation]
  | cons g integral_and_residue_independent ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have key : ∀ c h w : F, c + h = w ↔ c = h + w := by decide
    refine (joint_filtration_sum (κ := J)
      (G := fun x a => algebraic_independent_of_adjoin_eq_top (exists_strip_exp_power (fun a s => ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a => joint_weight_filtration_congr (joint_filtration_of_coordinate_dependence univ (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr a))
        ((hA a).exists_polynomial_lift_with_support Sum.inl) ((hB (g a)).exists_polynomial_lift_with_support Sum.inl) (fun t => (hf a t).exists_polynomial_lift_with_support Sum.inl)
        fun t => (hf' (g a) t).exists_polynomial_lift_with_support Sum.inl) fun x => by simp [exists_strip_exp_power])
      (joint_filtration_sum (s := 128) (G := fun (y : ι ⊕ J → F) => let x := fun i => y (.inl i)
          Sum.elim (Sum.elim (fun a => A x a + y (.inr a)) fun s => B x s + y (.inr (g.symm s)))
            (Sum.elim (fun a => m x a + y (.inr a)) fun p : J × Kv =>
              o x p.1 p.2 + y (.inr (g.symm p.1)) * u x (g.symm p.1) p.2))
        (fun k => ?_) (ih (fun a => depends_on_one_coordinate.exists_complex_lattice_realization (.inr (.inl (.inl a))))
          (fun s => depends_on_one_coordinate.exists_complex_lattice_realization (.inr (.inl (.inr s))))
          (fun a => depends_on_one_coordinate.exists_complex_lattice_realization (.inr (.inr (.inl a)))) (fun a t => ((hf a t).exists_polynomial_lift_with_support Sum.inl).exists_polynomial_lift_with_support Sum.inl)
          (fun s t => ((hf' s t).exists_polynomial_lift_with_support Sum.inl).exists_polynomial_lift_with_support Sum.inl)
          (fun a v => ((hu a v).exists_polynomial_lift_with_support Sum.inl).exists_polynomial_lift_with_support Sum.inl)
          fun s v => depends_on_one_coordinate.exists_complex_lattice_realization (.inr (.inr (.inr (s, v))))))).mono ?_ fun x => ?_
    · rcases k with (a | s) | a | ⟨s, v⟩
      · exact growth_le_of_power_bound (joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization _) (((hA a).exists_polynomial_lift_with_support Sum.inl).exists_polynomial_lift_with_support Sum.inl) (depends_on_one_coordinate.exists_complex_lattice_realization _)
          fun c a h => c = a + h) (by norm_num)
      · exact growth_le_of_power_bound (joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization _) (((hB s).exists_polynomial_lift_with_support Sum.inl).exists_polynomial_lift_with_support Sum.inl) (depends_on_one_coordinate.exists_complex_lattice_realization _)
          fun c b h => c = b + h) (by norm_num)
      · exact growth_le_of_power_bound (joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization _) (((hm a).exists_polynomial_lift_with_support Sum.inl).exists_polynomial_lift_with_support Sum.inl) (depends_on_one_coordinate.exists_complex_lattice_realization _)
          fun c a h => c = a + h) (by norm_num)
      · exact joint_filtration_four_inputs (depends_on_one_coordinate.exists_complex_lattice_realization _) (((ho s v).exists_polynomial_lift_with_support Sum.inl).exists_polynomial_lift_with_support Sum.inl) (depends_on_one_coordinate.exists_complex_lattice_realization _)
          (((hu (g.symm s) v).exists_polynomial_lift_with_support Sum.inl).exists_polynomial_lift_with_support Sum.inl) fun c o h w => c = o + h * w
    · simp only [List.length_cons, Fintype.card_sum, Fintype.card_prod, card_univ]
      nlinarith [Nat.zero_le (card J * card coordinate_bilinear_form), Nat.zero_le (card J * card Kv)]
    · simp only [Sum.elim_inl, Sum.elim_inr]
      refine indicator_congr (and_congr (forall_congr' fun a => ?_)
        (forall_congr' fun s => forall_congr' fun v => ?_))
      · rw [partial_assignment_domain_criterion]; exact key _ _ _
      · rw [constant_weight_root_presentation]; exact key _ _ _

end FiniteMatching

open FiniteMatching in
theorem exists_uniform_partial_matching : ∃ c, ∀ (J coordinate_bilinear_form Kv : Type) [Fintype J] [Fintype coordinate_bilinear_form] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option coordinate_bilinear_form → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : coordinate_bilinear_form → F),
        q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤
          card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤
          card J) ∧
      joint_weight_filtration (c * q ^ 2 * card J * (card coordinate_bilinear_form + card Kv + 1))
        fun x : Bool × J × Option coordinate_bilinear_form ⊕ J ⊕ Bool × J × Kv → F =>
        algebraic_independent_of_adjoin_eq_top ((∀ a, x (.inr (.inl a)) = algebraic_independent_of_adjoin_eq_top (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = exists_full_root_presentation (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := by
  refine ⟨801, fun J coordinate_bilinear_form Kv _ _ _ q hq => ?_⟩
  obtain ⟨g, hg⟩ := exists_map_hitting_large_finsets (J := J) q
  refine ⟨fun k => basis_comparison_of_congruent_brackets (fun a s => ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a => k (false, a, none)) (fun s => k (true, s, none)), fun k a b s h h' => partial_assignment_injective h h',
    fun k a s h => matching_some_spec h, fun k γ => ?_, ?_⟩
  · by_contra! hc
    obtain ⟨r, a, ha, hs⟩ := hg _ _ hc.1 hc.2
    simp only [mem_filter, mem_univ, true_and] at ha hs
    exact image_ne_of_unassigned (a := a) (s := g r a) ha.1
      hs.1 (fun t => (ha.2.1 t).trans (hs.2.1 t).symm) ha.2.2 hs.2.2 (g r) (by simp) rfl
  · have h2 := Nat.le_mul_of_pos_left (card J * (card coordinate_bilinear_form + card Kv + 1)) (Nat.one_le_pow 2 q hq)
    refine (joint_filtration_of_pairwise_dependence (ι := Bool × J × Option coordinate_bilinear_form ⊕ J ⊕ Bool × J × Kv) (List.ofFn g)
      (fun a => depends_on_one_coordinate.exists_complex_lattice_realization (.inl (false, a, none))) (fun s => depends_on_one_coordinate.exists_complex_lattice_realization (.inl (true, s, none)))
      (fun a => depends_on_one_coordinate.exists_complex_lattice_realization (.inr (.inl a))) (fun a t => depends_on_one_coordinate.exists_complex_lattice_realization (.inl (false, a, some t)))
      (fun s t => depends_on_one_coordinate.exists_complex_lattice_realization (.inl (true, s, some t))) (fun a v => depends_on_one_coordinate.exists_complex_lattice_realization (.inr (.inr (false, a, v))))
      fun s v => depends_on_one_coordinate.exists_complex_lattice_realization (.inr (.inr (true, s, v)))).mono ?_ fun _ => rfl
    rw [List.length_ofFn]; nlinarith

end
end Ari_102.PolynomialEliminationData
