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
  ⟨fun ω => (exists_common_exceptional_integer I).refl' ω, fun _ _ e => e⟩
theorem admissible_permutation.mul {g h : Equiv.Perm (local_residue_space N)} (hg : admissible_permutation g) (hh : admissible_permutation h) :
    admissible_permutation (g * h) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨J, blo_104⟩ := hh
  exact ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (blo_104.mono Finset.subset_union_right)⟩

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
  Finite.of_injective (fun g : residue_permutation_subgroup I => FiniteCounting_2.renaming_perm (g.2 : Renaming g.1 I))
    fun a b h => Subtype.ext (FiniteCounting_2.renaming_ext a.2 b.2 (congrArg DFunLike.coe h))
theorem configuration_permutation_subgroup.reduced_algebra_integrality (s : Finset (configuration_permutation_subgroup N)) : Finite (Subgroup.closure (s : Set (configuration_permutation_subgroup N))) := by
  choose J blo_104 using fun g : configuration_permutation_subgroup N => (g.2 : ∃ I : Finset N, Renaming g.1 I)
  let H : Subgroup (configuration_permutation_subgroup N) := (residue_permutation_subgroup (s.biUnion J)).comap (configuration_permutation_subgroup N).subtype
  have hle : Subgroup.closure (s : Set (configuration_permutation_subgroup N)) ≤ H :=
    (Subgroup.closure_le H).2 fun g hg => (blo_104 g).mono (Finset.subset_biUnion_of_mem J hg)
  have : Finite H := @Finite.of_injective _ _ (finite_residue_permutation_subgroup _) (fun g : H => (⟨g.1.1, g.2⟩ : residue_permutation_subgroup (s.biUnion J)))
    fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : residue_permutation_subgroup (s.biUnion J) => x.1) h))
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
theorem exists_admissible_permutation (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (SizedAtLeastTwo.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m => ω m) n :=
  ⟨FiniteCounting_2.extend_finite_permutation I e, FiniteCounting_2.permutation_is_renaming e, fun ω n => congrFun (FiniteCounting_2.algebraic_lift_equivariant e ω) n⟩

theorem RelationTerm.move_one (Y : RelationTerm N) : Y.move 1 = Y := Setoid.ext fun _ _ => Iff.rfl
theorem RelationTerm.move_mul (g h : Equiv.Perm (local_residue_space N)) (Y : RelationTerm N) : Y.move (g * h) = (Y.move h).move g :=
  Setoid.ext fun _ _ => Iff.rfl
theorem RelationTerm.move_inf (g : Equiv.Perm (local_residue_space N)) (Y Y' : RelationTerm N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g :=
  (coefficient_order_condition.relation_term_order_iso g).map_inf Y Y'
theorem RelationTerm.move_sup (g : Equiv.Perm (local_residue_space N)) (Y Y' : RelationTerm N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (coefficient_order_condition.relation_term_order_iso g).map_sup Y Y'
theorem RelationTerm.move_le_move_iff (g : Equiv.Perm (local_residue_space N)) {Y Y' : RelationTerm N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (coefficient_order_condition.relation_term_order_iso g).le_iff_le
theorem Renaming.move_prefix_image {g : Equiv.Perm (local_residue_space N)} {I : Finset N} (h : Renaming g I) :
    (exists_integral_tuple_of_valuation_bound I).move g = exists_integral_tuple_of_valuation_bound I ∧ (exists_common_exceptional_integer I).move g = exists_common_exceptional_integer I :=
  ⟨coefficient_order_condition.integral_tuple_fixed h (FiniteCounting_2.renaming_symm h), coefficient_order_condition.relation_order_iso_fixes_exceptional_index (FiniteCounting_2.renaming_symm h)⟩
theorem Renaming.move_eq_self_of_support {g : Equiv.Perm (local_residue_space N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : RelationTerm N} (hY : Y.power_series_evaluation_condition I') : Y.move g = Y := by
  have k : ∀ a, Y (g.symm a) a := fun a => hY (FiniteCounting_2.exceptional_integer_le_of_disjoint hd ((FiniteCounting_2.renaming_symm h).1 a))
  exact Setoid.ext fun a b => ⟨fun e => Y.trans (Y.symm (k a)) (Y.trans e (k b)),
    fun e => Y.trans (k a) (Y.trans e (Y.symm (k b)))⟩
theorem Renaming.move_preserves_residue_bound {g : Equiv.Perm (local_residue_space N)} {I : Finset N} (h : Renaming g I) {Y : RelationTerm N}
    (hY : Y.power_series_evaluation_condition I) : (Y.move g).power_series_evaluation_condition I ∧ exists_uniform_residue_bound I (Y.move g) = exists_uniform_residue_bound I Y :=
  ⟨fun a b e => hY ((FiniteCounting_2.renaming_symm h).2 a b e), FiniteCounting_2.move_preserves_residue_bound h hY⟩
theorem configuration_space.move_one (x : configuration_space N) : x.move 1 = x := funext fun t => RelationTerm.move_one (x t)
theorem configuration_space.move_mul (g h : Equiv.Perm (local_residue_space N)) (x : configuration_space N) : x.move (g * h) = (x.move h).move g :=
  funext fun t => RelationTerm.move_mul g h (x t)

open Classical in
def residue_fiber_card {α : Type} (I : Finset N) (f : local_residue_space N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun b : (n : I) → Fin (SizedAtLeastTwo.size (n : N)) => f (exists_countable_compatible_extension I b) = a).card
theorem exists_disjoint_reindexing {α : Type} (I : Finset N) (f f' : local_residue_space N → α) (hf : RelationTerm.power_series_evaluation_condition (Setoid.ker f) I)
    (hf' : RelationTerm.power_series_evaluation_condition (Setoid.ker f') I) (h : ∀ a, residue_fiber_card I f a = residue_fiber_card I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  unfold residue_fiber_card at h
  obtain ⟨e, he⟩ := FiniteCounting_2.exists_perm_of_card_fibers_eq (fun b => f (exists_countable_compatible_extension I b)) (fun b => f' (exists_countable_compatible_extension I b))
    fun a => by convert h a
  refine ⟨FiniteCounting_2.extend_finite_permutation I e, FiniteCounting_2.permutation_is_renaming e, fun ω => ?_⟩
  have h₁ : exists_integral_tuple_of_valuation_bound I (FiniteCounting_2.extend_finite_permutation I e ω) (exists_countable_compatible_extension I (e (FiniteCounting_2.exists_algebraically_closed_lift I ω))) :=
    FiniteCounting_2.comparison_iff_lift_eq.2 (by rw [FiniteCounting_2.algebraic_lift_equivariant, FiniteCounting_2.extension_restrict_eq])
  exact (hf' h₁).trans ((he _).trans (hf (FiniteCounting_2.valuation_bound_of_lift ω)))
theorem move_eq_image_of_perm (σ : Equiv.Perm N) (hσ : ∀ n, SizedAtLeastTwo.size (σ n) = SizedAtLeastTwo.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (exists_integral_tuple_of_valuation_bound I).move g = exists_integral_tuple_of_valuation_bound (I.image σ) ∧ (exists_common_exceptional_integer I).move g = exists_common_exceptional_integer (I.image σ) :=
  ⟨FiniteCounting_2.residue_space_permutation σ hσ, FiniteCounting_2.renaming_of_fixed_complement_1 hσ hS, FiniteCounting_2.residue_reindex_apply hσ,
    fun I => ⟨FiniteCounting_2.integral_tuple_move_eq_image hσ I, FiniteCounting_2.exceptional_integer_move_eq_image hσ I⟩⟩
end projective_valuation_matrix_condition

theorem pointwise_relation_mul (Z : RelationTerm prime_measure_index) {g h : configuration_permutation_subgroup prime_measure_index} (hg : ∀ ω, Z (g.1 ω) ω) (hh : ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g * h).1 ω) ω := Z.trans (hg (h.1 ω)) (hh ω)
theorem inverse_stabilizes_filtration (Z : RelationTerm prime_measure_index) {g : configuration_permutation_subgroup prime_measure_index} (hg : ∀ ω, Z (g.1 ω) ω) (ω) : Z ((g⁻¹).1 ω) ω := by
  have k := hg (g.1.symm ω)
  rw [Equiv.apply_symm_apply] at k
  exact Z.symm k
def trace_span_of_paired_scalars (Z : RelationTerm prime_measure_index) : Subgroup (configuration_permutation_subgroup prime_measure_index) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh => pointwise_relation_mul Z hg hh
  one_mem' := fun _ => Z.refl' _
  inv_mem' := fun hg => inverse_stabilizes_filtration Z hg

theorem exists_negating_reindexing (J A : Finset prime_measure_index) : ∃ σ : Equiv.Perm prime_measure_index, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := FiniteCounting_2.exists_negating_reindexing J A

def prime_measure_index.exists_map_of_aeval_eq_zero_iff (c : ℕ) (n : prime_measure_index) : prime_measure_index := (n.1, Nat.pair c n.2)
theorem prime_measure_index.initial_term_injective {c c' : ℕ} {n n' : prime_measure_index} (h : prime_measure_index.exists_map_of_aeval_eq_zero_iff c n = prime_measure_index.exists_map_of_aeval_eq_zero_iff c' n') : c = c' ∧ n = n' := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact ⟨(Nat.pair_eq_pair.1 h₂).1, Prod.ext h₁ (Nat.pair_eq_pair.1 h₂).2⟩
def prime_measure_index.exists_residue_specialization (c : ℕ) (ω : local_residue_space prime_measure_index) : local_residue_space prime_measure_index := fun n => ω (prime_measure_index.exists_map_of_aeval_eq_zero_iff c n)
def prime_measure_index.prime_relation_term (c : ℕ) : RelationTerm prime_measure_index := Setoid.ker fun (ω : local_residue_space prime_measure_index) (n : {n // ∀ m, prime_measure_index.exists_map_of_aeval_eq_zero_iff c m ≠ n}) => ω n
def configuration_space.nonempty_limit_model_reindex (c : ℕ) (x : configuration_space prime_measure_index) : configuration_space prime_measure_index := fun t =>
  if t ≤ 0 then Setoid.comap (prime_measure_index.exists_residue_specialization c) (x t) ⊓ prime_measure_index.prime_relation_term c else Setoid.comap (prime_measure_index.exists_residue_specialization c) (x t)

private theorem exceptional_integer_eq_image_bound (c : ℕ) (I : Finset prime_measure_index) :
    Setoid.comap (prime_measure_index.exists_residue_specialization c) (exists_common_exceptional_integer I) ⊓ prime_measure_index.prime_relation_term c = exists_common_exceptional_integer (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) := by
  ext a b
  refine ⟨fun ⟨h₁, h₂⟩ => coefficient_order_condition.uniform_criterion_iff_congruent.2 fun m hm => ?_, fun h => ⟨coefficient_order_condition.uniform_criterion_iff_congruent.2 fun n hn => ?_, ?_⟩⟩
  · rcases em (∃ n, prime_measure_index.exists_map_of_aeval_eq_zero_iff c n = m) with ⟨n, rfl⟩ | hc
    · exact coefficient_order_condition.uniform_criterion_iff_congruent.1 h₁ n fun hn => hm (Finset.mem_image_of_mem _ hn)
    · exact congrFun h₂ ⟨m, fun n e => hc ⟨n, e⟩⟩
  · refine coefficient_order_condition.uniform_criterion_iff_congruent.1 h _ fun hm => ?_
    obtain ⟨_, hn', e⟩ := Finset.mem_image.1 hm
    exact hn ((prime_measure_index.initial_term_injective e).2 ▸ hn')
  · exact funext fun m => coefficient_order_condition.uniform_criterion_iff_congruent.1 h m.1 fun hm => by
      obtain ⟨n, -, e⟩ := Finset.mem_image.1 hm
      exact m.2 n e

theorem exists_configuration_permutation (c : ℕ) (I : Finset prime_measure_index) : ∃ g : configuration_permutation_subgroup prime_measure_index,
    (exists_integral_tuple_of_valuation_bound I).move g.1 = exists_integral_tuple_of_valuation_bound (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) ∧ (exists_common_exceptional_integer I).move g.1 = exists_common_exceptional_integer (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) ∧
      ∀ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration I → x.nonempty_limit_model_reindex c = x.move g.1 := by
  obtain ⟨σ, S, h_loc_6297, h_loc_2414, h_loc_10511⟩ := FiniteCounting_2.exists_finite_support_extension I (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)
    (fun a _ b _ e => (prime_measure_index.initial_term_injective e).2) fun _ _ => rfl
  have hσ : ∀ n, SizedAtLeastTwo.size (σ n) = SizedAtLeastTwo.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [h_loc_6297]
  obtain ⟨g, hg, h_loc_12568, h_loc_6318⟩ := move_eq_image_of_perm σ hσ S h_loc_10511
  have has_fderiv_at_im_of_has_deriv_at : I.image σ = I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c) := Finset.image_congr fun n hn => h_loc_2414 n hn
  obtain ⟨h_cont_47, hoff⟩ := h_loc_6318 I
  rw [has_fderiv_at_im_of_has_deriv_at] at h_cont_47 hoff
  have key : ∀ a, exists_integral_tuple_of_valuation_bound I (g.symm a) (prime_measure_index.exists_residue_specialization c a) := fun a => coefficient_order_condition.invariant_pair_approximation_iff.2 fun n hn => Fin.ext <| by
    have k := h_loc_12568 (g.symm a) n
    rw [Equiv.apply_symm_apply, h_loc_2414 n hn] at k
    exact k.symm
  have h_loc_25158 : ∀ R : RelationTerm prime_measure_index, R.power_series_evaluation_condition I → Setoid.comap (prime_measure_index.exists_residue_specialization c) R = R.move g := fun R hR =>
    Setoid.ext fun a b => (FiniteCounting_2.relation_congr hR (key a) (key b)).symm
  refine ⟨⟨g, S, hg⟩, h_cont_47, hoff, fun x hx => funext fun t => ?_⟩
  show (if t ≤ 0 then _ else _) = RelationTerm.move g (x t)
  split_ifs with ht
  · have hR : (x.relative_differential_annulus_bound I t).power_series_evaluation_condition I := show exists_integral_tuple_of_valuation_bound I ≤ x t ⊔ exists_integral_tuple_of_valuation_bound I from le_sup_right
    have hc : ∀ A B : RelationTerm prime_measure_index, Setoid.comap (prime_measure_index.exists_residue_specialization c) (A ⊓ B) =
        Setoid.comap (prime_measure_index.exists_residue_specialization c) A ⊓ Setoid.comap (prime_measure_index.exists_residue_specialization c) B := fun _ _ => Setoid.ext fun _ _ => Iff.rfl
    rw [hx.neg t ht, RelationTerm.move_inf, hoff, hc, inf_assoc, exceptional_integer_eq_image_bound, h_loc_25158 _ hR]
  · exact h_loc_25158 _ (hx.pos t (lt_of_not_ge ht))
end Ari_102
