module

public import P.ExistsUniformTraceBound_M64137
import P.ExistsAlgebraicallyClosedLift_M75839
import P.ValCongrOfEqOnSupport_M58202

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false

section projective_valuation_matrix_condition
variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N]

theorem Renaming.mono {g : Equiv.Perm (local_residue_space N)} {I I' : Finset N} (h : Renaming g I) (le : I ⊆ I') :
    Renaming g I' := coefficient_order_condition.renaming_mono h le
theorem Renaming.mul {g h : Equiv.Perm (local_residue_space N)} {I : Finset N} (hg : Renaming g I) (hh : Renaming h I) :
    Renaming (g * h) I :=
  ⟨fun ω => (exists_common_exceptional_integer I).trans (hg.1 (h ω)) (hh.1 ω), fun _ _ e => hg.2 _ _ (hh.2 _ _ e)⟩
theorem Renaming.exi_104 {g : Equiv.Perm (local_residue_space N)} {I : Finset N} (hg : Renaming g I) : Renaming g⁻¹ I :=
  FiniteCounting_2.renaming_symm hg
theorem Renaming.tendsto_of_flat_valuation_transfer (I : Finset N) : Renaming (1 : Equiv.Perm (local_residue_space N)) I :=
  ⟨fun _ => (exists_common_exceptional_integer I).refl' _, fun _ _ h => h⟩
theorem admissible_permutation.mul {g h : Equiv.Perm (local_residue_space N)} (hg : admissible_permutation g) (hh : admissible_permutation h) :
    admissible_permutation (g * h) :=
  let ⟨I, hI⟩ := hg
  let ⟨J, blo_104⟩ := hh
  ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (blo_104.mono Finset.subset_union_right)⟩

def residue_permutation_subgroup (I : Finset N) : Subgroup (Equiv.Perm (local_residue_space N)) where
  carrier := {g | Renaming g I}
  mul_mem' := Renaming.mul
  one_mem' := Renaming.tendsto_of_flat_valuation_transfer I
  inv_mem' := Renaming.exi_104

def configuration_permutation_subgroup (N : Type) [SizedAtLeastTwo N] [DecidableEq N] : Subgroup (Equiv.Perm (local_residue_space N)) where
  carrier := {g | admissible_permutation g}
  mul_mem' := admissible_permutation.mul
  one_mem' := ⟨∅, Renaming.tendsto_of_flat_valuation_transfer ∅⟩
  inv_mem' := fun ⟨I, h⟩ => ⟨I, h.exi_104⟩

theorem finite_residue_permutation_subgroup (I : Finset N) : Finite (residue_permutation_subgroup I) :=
  Finite.of_injective (fun g : residue_permutation_subgroup I => FiniteCounting_2.map_derivation_eq_derivation_map I g.1) fun g g' e =>
    Subtype.ext (FiniteCounting_2.renaming_ext g.2 g'.2 e)
theorem configuration_permutation_subgroup.reduced_algebra_integrality (s : Finset (configuration_permutation_subgroup N)) : Finite (Subgroup.closure (s : Set (configuration_permutation_subgroup N))) := by
  choose I hI using fun g : configuration_permutation_subgroup N => (g.2 : admissible_permutation g.1)
  have le : Subgroup.closure (s : Set (configuration_permutation_subgroup N)) ≤ (residue_permutation_subgroup (s.sup I)).subgroupOf (configuration_permutation_subgroup N) :=
    (Subgroup.closure_le _).2 fun g hg => (hI g).mono (Finset.le_sup (f := I) hg)
  have := finite_residue_permutation_subgroup (s.sup I)
  exact Finite.of_injective (fun g : Subgroup.closure (s : Set (configuration_permutation_subgroup N)) => (⟨g.1.1, le g.2⟩ : residue_permutation_subgroup (s.sup I)))
    fun g g' e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
theorem exists_admissible_permutation (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (SizedAtLeastTwo.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m => ω m) n :=
  ⟨FiniteCounting_2.extend_finite_permutation I e, FiniteCounting_2.permutation_is_renaming e, fun ω n => congrFun (FiniteCounting_2.algebraic_lift_equivariant e ω) n⟩

theorem RelationTerm.move_one (Y : RelationTerm N) : Y.move 1 = Y := rfl
theorem RelationTerm.move_mul (g h : Equiv.Perm (local_residue_space N)) (Y : RelationTerm N) : Y.move (g * h) = (Y.move h).move g := rfl
theorem RelationTerm.move_inf (g : Equiv.Perm (local_residue_space N)) (Y Y' : RelationTerm N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g := rfl
theorem RelationTerm.move_sup (g : Equiv.Perm (local_residue_space N)) (Y Y' : RelationTerm N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (coefficient_order_condition.relation_term_order_iso g).map_sup Y Y'
theorem RelationTerm.move_le_move_iff (g : Equiv.Perm (local_residue_space N)) {Y Y' : RelationTerm N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (coefficient_order_condition.relation_term_order_iso g).le_iff_le
theorem Renaming.move_prefix_image {g : Equiv.Perm (local_residue_space N)} {I : Finset N} (h : Renaming g I) :
    (exists_integral_tuple_of_valuation_bound I).move g = exists_integral_tuple_of_valuation_bound I ∧ (exists_common_exceptional_integer I).move g = exists_common_exceptional_integer I :=
  ⟨coefficient_order_condition.integral_tuple_fixed h h.exi_104, coefficient_order_condition.relation_order_iso_fixes_exceptional_index h.exi_104⟩
theorem Renaming.move_eq_self_of_support {g : Equiv.Perm (local_residue_space N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : RelationTerm N} (hY : Y.power_series_evaluation_condition I') : Y.move g = Y := by
  ext a b
  exact FiniteCounting_2.relation_congr hY (FiniteCounting_2.exceptional_integer_le_of_disjoint hd (h.exi_104.1 a)) (FiniteCounting_2.exceptional_integer_le_of_disjoint hd (h.exi_104.1 b))
theorem Renaming.move_preserves_residue_bound {g : Equiv.Perm (local_residue_space N)} {I : Finset N} (h : Renaming g I) {Y : RelationTerm N}
    (hY : Y.power_series_evaluation_condition I) : (Y.move g).power_series_evaluation_condition I ∧ exists_uniform_residue_bound I (Y.move g) = exists_uniform_residue_bound I Y :=
  ⟨h.move_prefix_image.1.ge.trans ((RelationTerm.move_le_move_iff g).2 hY), FiniteCounting_2.move_preserves_residue_bound h hY⟩
theorem configuration_space.move_one (x : configuration_space N) : x.move 1 = x := rfl
theorem configuration_space.move_mul (g h : Equiv.Perm (local_residue_space N)) (x : configuration_space N) : x.move (g * h) = (x.move h).move g := rfl

open Classical in
def residue_fiber_card {α : Type} (I : Finset N) (f : local_residue_space N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun b : (n : I) → Fin (SizedAtLeastTwo.size (n : N)) => f (exists_countable_compatible_extension I b) = a).card
theorem exists_disjoint_reindexing {α : Type} (I : Finset N) (f f' : local_residue_space N → α) (hf : RelationTerm.power_series_evaluation_condition (Setoid.ker f) I)
    (hf' : RelationTerm.power_series_evaluation_condition (Setoid.ker f') I) (h : ∀ a, residue_fiber_card I f a = residue_fiber_card I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  obtain ⟨e, he⟩ := FiniteCounting_2.exists_perm_of_card_fibers_eq (fun b => f (exists_countable_compatible_extension I b)) (fun b => f' (exists_countable_compatible_extension I b)) h
  refine ⟨FiniteCounting_2.extend_finite_permutation I e, FiniteCounting_2.permutation_is_renaming e, fun ω => ?_⟩
  have h₁ : f' (exists_countable_compatible_extension I (FiniteCounting_2.exists_algebraically_closed_lift I (FiniteCounting_2.extend_finite_permutation I e ω))) = f' (FiniteCounting_2.extend_finite_permutation I e ω) :=
    hf' (FiniteCounting_2.valuation_bound_of_lift _)
  have h₂ : f (exists_countable_compatible_extension I (FiniteCounting_2.exists_algebraically_closed_lift I ω)) = f ω := hf (FiniteCounting_2.valuation_bound_of_lift _)
  rw [← h₁, FiniteCounting_2.algebraic_lift_equivariant, he, h₂]
theorem move_eq_image_of_perm (σ : Equiv.Perm N) (hσ : ∀ n, SizedAtLeastTwo.size (σ n) = SizedAtLeastTwo.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (exists_integral_tuple_of_valuation_bound I).move g = exists_integral_tuple_of_valuation_bound (I.image σ) ∧ (exists_common_exceptional_integer I).move g = exists_common_exceptional_integer (I.image σ) :=
  ⟨FiniteCounting_2.residue_space_permutation σ hσ, FiniteCounting_2.renaming_of_fixed_complement_1 hσ hS, FiniteCounting_2.residue_reindex_apply hσ,
    fun I => ⟨FiniteCounting_2.integral_tuple_move_eq_image hσ I, FiniteCounting_2.exceptional_integer_move_eq_image hσ I⟩⟩
end projective_valuation_matrix_condition

theorem pointwise_relation_mul (Z : RelationTerm prime_measure_index) {g h : configuration_permutation_subgroup prime_measure_index} (hg : ∀ ω, Z (g.1 ω) ω) (hh : ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g * h).1 ω) ω := Z.trans' (hg _) (hh ω)
theorem inverse_stabilizes_filtration (Z : RelationTerm prime_measure_index) {g : configuration_permutation_subgroup prime_measure_index} (hg : ∀ ω, Z (g.1 ω) ω) (ω) : Z ((g⁻¹).1 ω) ω := by
  simpa using Z.symm' (hg (g.1⁻¹ ω))
def trace_span_of_paired_scalars (Z : RelationTerm prime_measure_index) : Subgroup (configuration_permutation_subgroup prime_measure_index) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh => pointwise_relation_mul Z hg hh
  one_mem' := fun _ => Z.refl' _
  inv_mem' := fun hg => inverse_stabilizes_filtration Z hg

theorem exists_negating_reindexing (J A : Finset prime_measure_index) : ∃ σ : Equiv.Perm prime_measure_index, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := FiniteCounting_2.exists_negating_reindexing J A

def prime_measure_index.exists_map_of_aeval_eq_zero_iff (c : ℕ) (n : prime_measure_index) : prime_measure_index := (n.1, Nat.pair c n.2)
theorem prime_measure_index.initial_term_injective {c c' : ℕ} {n n' : prime_measure_index} (h : prime_measure_index.exists_map_of_aeval_eq_zero_iff c n = prime_measure_index.exists_map_of_aeval_eq_zero_iff c' n') : c = c' ∧ n = n' := by
  obtain ⟨hc, h₂⟩ := Nat.pair_eq_pair.1 (congrArg Prod.snd h :)
  exact ⟨hc, Prod.ext (congrArg Prod.fst h :) h₂⟩
def prime_measure_index.exists_residue_specialization (c : ℕ) (ω : local_residue_space prime_measure_index) : local_residue_space prime_measure_index := fun n => ω (prime_measure_index.exists_map_of_aeval_eq_zero_iff c n)
def prime_measure_index.prime_relation_term (c : ℕ) : RelationTerm prime_measure_index := Setoid.ker fun (ω : local_residue_space prime_measure_index) (n : {n // ∀ m, prime_measure_index.exists_map_of_aeval_eq_zero_iff c m ≠ n}) => ω n
def configuration_space.nonempty_limit_model_reindex (c : ℕ) (x : configuration_space prime_measure_index) : configuration_space prime_measure_index := fun t =>
  if t ≤ 0 then Setoid.comap (prime_measure_index.exists_residue_specialization c) (x t) ⊓ prime_measure_index.prime_relation_term c else Setoid.comap (prime_measure_index.exists_residue_specialization c) (x t)
private theorem exceptional_integer_eq_image_bound (c : ℕ) (I : Finset prime_measure_index) :
    Setoid.comap (prime_measure_index.exists_residue_specialization c) (exists_common_exceptional_integer I) ⊓ prime_measure_index.prime_relation_term c = exists_common_exceptional_integer (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) := by
  ext a b
  constructor
  · rintro ⟨h₁, h₂⟩
    refine coefficient_order_condition.uniform_criterion_iff_congruent.2 fun n hn => ?_
    by_cases copy : ∃ m, prime_measure_index.exists_map_of_aeval_eq_zero_iff c m = n
    · obtain ⟨m, rfl⟩ := copy
      exact coefficient_order_condition.uniform_criterion_iff_congruent.1 h₁ m fun hm => hn (Finset.mem_image_of_mem _ hm)
    · exact congrFun h₂ ⟨n, fun m hm => copy ⟨m, hm⟩⟩
  · intro h
    refine ⟨coefficient_order_condition.uniform_criterion_iff_congruent.2 fun m hm => coefficient_order_condition.uniform_criterion_iff_congruent.1 h (prime_measure_index.exists_map_of_aeval_eq_zero_iff c m) fun mem => ?_,
      funext fun n => coefficient_order_condition.uniform_criterion_iff_congruent.1 h n fun mem => ?_⟩
    · obtain ⟨m', hm', e⟩ := Finset.mem_image.1 mem
      exact hm ((prime_measure_index.initial_term_injective e).2 ▸ hm')
    · obtain ⟨m, -, e⟩ := Finset.mem_image.1 mem
      exact n.2 m e

theorem exists_configuration_permutation (c : ℕ) (I : Finset prime_measure_index) : ∃ g : configuration_permutation_subgroup prime_measure_index,
    (exists_integral_tuple_of_valuation_bound I).move g.1 = exists_integral_tuple_of_valuation_bound (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) ∧ (exists_common_exceptional_integer I).move g.1 = exists_common_exceptional_integer (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) ∧
      ∀ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration I → x.nonempty_limit_model_reindex c = x.move g.1 := by
  obtain ⟨σ, S, keep, h_loc_25158, fix⟩ :=
    FiniteCounting_2.exists_finite_support_extension I (prime_measure_index.exists_map_of_aeval_eq_zero_iff c) (fun _ _ _ _ e => (prime_measure_index.initial_term_injective e).2) fun _ _ => rfl
  obtain ⟨g, hg, derivation_minor_term, mat_109⟩ := move_eq_image_of_perm σ (fun n => congrArg (· + 2) (keep n)) S fix
  have image : I.image σ = I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c) := Finset.image_congr h_loc_25158
  have agree (ω : local_residue_space prime_measure_index) : exists_integral_tuple_of_valuation_bound I (prime_measure_index.exists_residue_specialization c ω) (g.symm ω) :=
    coefficient_order_condition.invariant_pair_approximation_iff.2 fun n hn => Fin.ext <| by
      rw [← derivation_minor_term (g.symm ω) n, g.apply_symm_apply]
      exact FiniteCounting_2.val_congr_of_eq_on_support ω (h_loc_25158 n hn).symm
  have comap_eq {Y : RelationTerm prime_measure_index} (hY : Y.power_series_evaluation_condition I) : Setoid.comap (prime_measure_index.exists_residue_specialization c) Y = Y.move g := by
    ext a b
    exact FiniteCounting_2.relation_congr hY (agree a) (agree b)
  refine ⟨⟨g, S, hg⟩, image ▸ (mat_109 I).1, image ▸ (mat_109 I).2, fun x hx => funext fun t => ?_⟩
  change configuration_space.nonempty_limit_model_reindex c x t = RelationTerm.move g (x t)
  rcases le_or_gt t 0 with ht | ht
  · rw [configuration_space.nonempty_limit_model_reindex, ite_eq_left ht, hx.neg t ht, RelationTerm.move_inf, (mat_109 I).2, image, ← exceptional_integer_eq_image_bound,
      ← comap_eq (Y := x.relative_differential_annulus_bound I t) le_sup_right, ← inf_assoc]
    rfl
  · rw [configuration_space.nonempty_limit_model_reindex, ite_eq_right ht.not_ge, comap_eq (hx.pos t ht)]

end Ari_102
