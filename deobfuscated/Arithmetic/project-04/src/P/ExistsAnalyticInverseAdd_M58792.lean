module

public import P.Core_M53727

@[expose] public section

noncomputable section
namespace Ari_102.ConfigurationIndex

private theorem invariant_pair_approximation_iff {I : Finset prime_measure_index} {ω ω' : local_residue_space prime_measure_index} : exists_integral_tuple_of_valuation_bound I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

private theorem uniform_criterion_iff_congruent {I : Finset prime_measure_index} {ω ω' : local_residue_space prime_measure_index} : exists_common_exceptional_integer I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

structure PrescribedLocalFactors (g : Equiv.Perm (local_residue_space prime_measure_index)) (I B : Finset prime_measure_index) : Prop where
  mat_109 : (exists_integral_tuple_of_valuation_bound I).move g = exists_integral_tuple_of_valuation_bound B
  move_exceptional_integer : (exists_common_exceptional_integer I).move g = exists_common_exceptional_integer B

namespace PrescribedLocalFactors
variable {g g' : Equiv.Perm (local_residue_space prime_measure_index)} {I B B' : Finset prime_measure_index}

theorem mul (h' : PrescribedLocalFactors g' B B') (h : PrescribedLocalFactors g I B) : PrescribedLocalFactors (g' * g) I B' :=
  ⟨by rw [RelationTerm.move_mul, h.mat_109, h'.mat_109], by rw [RelationTerm.move_mul, h.move_exceptional_integer, h'.move_exceptional_integer]⟩

theorem exi_104 (h : PrescribedLocalFactors g I B) : PrescribedLocalFactors g⁻¹ B I :=
  ⟨by rw [← h.mat_109, ← RelationTerm.move_mul, inv_mul_cancel, RelationTerm.move_one],
    by rw [← h.move_exceptional_integer, ← RelationTerm.move_mul, inv_mul_cancel, RelationTerm.move_one]⟩

theorem finite_filtration_move (h : PrescribedLocalFactors g I B) {x : configuration_space prime_measure_index} (hx : x.FiniteLeftContinuousFiltration I) : (x.move g).FiniteLeftContinuousFiltration B := hx.move h.mat_109 h.move_exceptional_integer

theorem agreement_iff_coeff_eq (h : PrescribedLocalFactors g I B) {ω ω' : local_residue_space prime_measure_index} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← invariant_pair_approximation_iff, ← invariant_pair_approximation_iff, ← h.mat_109]
  change exists_integral_tuple_of_valuation_bound I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [g.symm_apply_apply, g.symm_apply_apply]
end PrescribedLocalFactors

section Swap
variable {u : Equiv.Perm (local_residue_space prime_measure_index)} {B B' : Finset prime_measure_index}

private def patch_permutation (u : Equiv.Perm (local_residue_space prime_measure_index)) (B B' : Finset prime_measure_index) (ω : local_residue_space prime_measure_index) : local_residue_space prime_measure_index :=
  fun n => if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n

private theorem patch_permutation_apply {n : prime_measure_index} (hn : n ∈ B') (ω : local_residue_space prime_measure_index) : patch_permutation u B B' ω n = u ω n :=
  ite_eq_left hn

private theorem patch_permutation_apply_left (hd : Disjoint B B') {n : prime_measure_index} (hn : n ∈ B) (ω : local_residue_space prime_measure_index) :
    patch_permutation u B B' ω n = u⁻¹ ω n := by
  rw [patch_permutation, ite_eq_right (Finset.disjoint_left.1 hd hn), ite_eq_left hn]

private theorem patch_permutation_outside {n : prime_measure_index} (hn : n ∉ B) (hn' : n ∉ B') (ω : local_residue_space prime_measure_index) :
    patch_permutation u B B' ω n = ω n := by
  rw [patch_permutation, ite_eq_right hn', ite_eq_right hn]

private theorem patch_permutation_involutive (hu : PrescribedLocalFactors u B B') (hd : Disjoint B B') :
    Function.Involutive (patch_permutation u B B') := fun ω => funext fun n => by
  by_cases hn' : n ∈ B'
  · rw [patch_permutation_apply hn', hu.agreement_iff_coeff_eq.2 (fun m hm => patch_permutation_apply_left hd hm ω) n hn']
    simp
  by_cases hn : n ∈ B
  · rw [patch_permutation_apply_left hd hn, hu.exi_104.agreement_iff_coeff_eq.2 (fun m hm => patch_permutation_apply hm ω) n hn]
    simp
  · rw [patch_permutation_outside hn hn', patch_permutation_outside hn hn']

theorem PrescribedLocalFactors.exists_admissible_permutation (hu : PrescribedLocalFactors u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration B → x.move h = x.move u := by
  have inv := patch_permutation_involutive hu hd
  have on : ∀ Y : RelationTerm prime_measure_index, Y.power_series_evaluation_condition B → Y.move inv.toPerm = Y.move u := fun Y hY => by
    have mab_100 : ∀ ω, Y (patch_permutation u B B' ω) (u⁻¹ ω) := fun ω => hY (invariant_pair_approximation_iff.2 fun n hn => patch_permutation_apply_left hd hn ω)
    ext ω ω'
    exact ⟨fun e => Y.trans' (Y.symm' (mab_100 ω)) (Y.trans' e (mab_100 ω')),
      fun e => Y.trans' (mab_100 ω) (Y.trans' e (Y.symm' (mab_100 ω')))⟩
  have away : (exists_common_exceptional_integer B).move inv.toPerm = exists_common_exceptional_integer B' := by
    ext ω ω'
    change exists_common_exceptional_integer B (patch_permutation u B B' ω) (patch_permutation u B B' ω') ↔ _
    rw [uniform_criterion_iff_congruent, uniform_criterion_iff_congruent]
    refine ⟨fun e n hn' => ?_, fun e n hn => ?_⟩
    · by_cases hn : n ∈ B
      · refine hu.agreement_iff_coeff_eq.1 (fun m hm => ?_) n hn
        simpa only [patch_permutation_apply hm] using e m (Finset.disjoint_right.1 hd hm)
      · simpa only [patch_permutation_outside hn hn'] using e n hn
    · by_cases hn' : n ∈ B'
      · rw [patch_permutation_apply hn', patch_permutation_apply hn']
        exact hu.agreement_iff_coeff_eq.2 (fun m hm => e m (Finset.disjoint_left.1 hd hm)) n hn'
      · rw [patch_permutation_outside hn hn', patch_permutation_outside hn hn', e n hn']
  refine ⟨inv.toPerm, ⟨fun ω => uniform_criterion_iff_congruent.2 fun n hn => ?_, fun ω ω' e => invariant_pair_approximation_iff.2 fun n hn => ?_⟩, fun x hx => ?_⟩
  · rw [Finset.notMem_union] at hn
    exact patch_permutation_outside hn.1 hn.2 ω
  · rw [invariant_pair_approximation_iff] at e
    change patch_permutation u B B' ω n = patch_permutation u B B' ω' n
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [patch_permutation_apply_left hd hn, patch_permutation_apply_left hd hn]
      exact hu.exi_104.agreement_iff_coeff_eq.2 (fun m hm => e m (Finset.mem_union_right _ hm)) n hn
    · rw [patch_permutation_apply hn, patch_permutation_apply hn]
      exact hu.agreement_iff_coeff_eq.2 (fun m hm => e m (Finset.mem_union_left _ hm)) n hn
  · funext t
    rcases le_or_gt t 0 with ht | ht
    · rw [configuration_space.move, configuration_space.move, hx.neg t ht, RelationTerm.move_inf, RelationTerm.move_inf, away, hu.move_exceptional_integer,
        on (x.relative_differential_annulus_bound B t) le_sup_right]
    · exact on _ (hx.pos t ht)
end Swap

variable {A : Type} {s : Finset A} {u : A → Equiv.Perm (local_residue_space prime_measure_index)} {B B' : A → Finset prime_measure_index}

private theorem prescribed_local_family_union (hu : ∀ a ∈ s, PrescribedLocalFactors (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a => B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a => B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.tendsto_of_flat_valuation_transfer _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, exists_polynomial_lift_with_support, e⟩ := ih (fun b hb => hu b (Finset.mem_insert_of_mem hb))
      (fun b hb => hd b (Finset.mem_insert_of_mem hb)) (hs.subset (by simp))
    obtain ⟨h₀, h_arg_8265, e₀⟩ := (hu a (Finset.mem_insert_self _ _)).exists_admissible_permutation (hd a (Finset.mem_insert_self _ _))
    have exists_uniform_weight_relation : ∀ b ∈ s, Disjoint (B a ∪ B' a) (B b ∪ B' b) := fun b hb =>
      hs (by simp) (by simp [hb]) fun eq => ha (eq ▸ hb)
    rw [Finset.biUnion_insert]
    refine ⟨h₀ * h, (h_arg_8265.mono Finset.subset_union_left).mul (exists_polynomial_lift_with_support.mono Finset.subset_union_right), fun b hb x hx => ?_⟩
    rw [configuration_space.move_mul]
    rcases Finset.mem_insert.1 hb with rfl | hb'
    · rw [hx.move_eq_self_of_support exists_polynomial_lift_with_support, e₀ x hx]
      exact (Finset.disjoint_biUnion_left _ _ _).2 fun c hc => (exists_uniform_weight_relation c hc).symm.mono_right Finset.subset_union_left
    · rw [e b hb' x hx]
      exact ((hu b hb).finite_filtration_move hx).move_eq_self_of_support h_arg_8265 ((exists_uniform_weight_relation b hb').mono_right Finset.subset_union_right)

theorem exists_move_agreeing_on_filtration (hu : ∀ a ∈ s, PrescribedLocalFactors (u a) (B a) (B' a)) (hB : (s : Set A).PairwiseDisjoint B)
    (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ h, admissible_permutation h ∧ ∀ a ∈ s, ∀ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration (B a) → x.move h = x.move (u a) := by
  obtain ⟨σ, size, -, scaled_box_comparison, fix⟩ := exists_negating_reindexing (s.biUnion B') (s.biUnion B)
  obtain ⟨τ, exists_polynomial_lift_with_support, -, carry⟩ := move_eq_image_of_perm σ (fun n => congrArg (· + 2) (size n)) _ fix
  have exists_uniform_weight_relation : ∀ a ∈ s, ∀ b ∈ s, Disjoint (B a) ((B' b).image σ) := fun a ha b hb =>
    scaled_box_comparison.symm.mono ((Finset.subset_biUnion_of_mem B ha).trans Finset.subset_union_left)
      (Finset.image_subset_image (Finset.subset_biUnion_of_mem B' hb))
  obtain ⟨h, h_arg_10649, e⟩ := prescribed_local_family_union (u := fun a => τ * u a) (B' := fun a => (B' a).image σ)
    (fun a ha => PrescribedLocalFactors.mul ⟨(carry _).1, (carry _).2⟩ (hu a ha)) (fun a ha => exists_uniform_weight_relation a ha a ha)
    fun a ha b hb ne => Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_right.2 ⟨hB ha hb ne, exists_uniform_weight_relation a ha b hb⟩, Finset.disjoint_union_right.2
        ⟨(exists_uniform_weight_relation b hb a ha).symm, (Finset.disjoint_image σ.injective).2 (hB' ha hb ne)⟩⟩
  refine ⟨τ⁻¹ * h, admissible_permutation.mul ⟨_, exists_polynomial_lift_with_support.exi_104⟩ ⟨_, h_arg_10649⟩, fun a ha x hx => ?_⟩
  rw [configuration_space.move_mul, e a ha x hx, ← configuration_space.move_mul, inv_mul_cancel_left]

def configuration_map_condition (φ : configuration_space prime_measure_index → configuration_space prime_measure_index) (I B : Finset prime_measure_index) : Prop :=
  ∃ g, admissible_permutation g ∧ PrescribedLocalFactors g I B ∧ ∀ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration I → φ x = x.move g

namespace configuration_map_condition
variable {φ φ' : configuration_space prime_measure_index → configuration_space prime_measure_index} {I B B' : Finset prime_measure_index} {x : configuration_space prime_measure_index}

theorem finite_filtration_move (h : configuration_map_condition φ I B) (hx : x.FiniteLeftContinuousFiltration I) : (φ x).FiniteLeftContinuousFiltration B :=
  let ⟨_, _, carry, e⟩ := h
  e x hx ▸ carry.finite_filtration_move hx

theorem norm (h : configuration_map_condition φ I B) (hx : x.FiniteLeftContinuousFiltration I) : (φ x).norm = x.norm :=
  let ⟨_, exists_polynomial_lift_with_support, _, e⟩ := h
  e x hx ▸ configuration_space.EventualResidueModel.norm_move ⟨I, hx⟩ exists_polynomial_lift_with_support

theorem comp (h' : configuration_map_condition φ' B B') (h : configuration_map_condition φ I B) : configuration_map_condition (fun x => φ' (φ x)) I B' :=
  let ⟨g, exists_polynomial_lift_with_support, carry, e⟩ := h
  let ⟨g', closed_of_reindex, h_loc_12042, e'⟩ := h'
  ⟨g' * g, closed_of_reindex.mul exists_polynomial_lift_with_support, h_loc_12042.mul carry, fun x hx => by
    rw [configuration_space.move_mul, ← e x hx, ← e' _ (h.finite_filtration_move hx)]⟩
end configuration_map_condition

theorem configuration_map_reindex (c : ℕ) (I : Finset prime_measure_index) : configuration_map_condition (configuration_space.nonempty_limit_model_reindex c) I (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) :=
  let ⟨g, exists_integral_tuple_of_valuation_bound, off, e⟩ := exists_configuration_permutation c I
  ⟨g.1, g.2, ⟨exists_integral_tuple_of_valuation_bound, off⟩, e⟩

theorem configuration_map_move {m : ℕ} (c : DisjointPrimeBlocks m) (j : Fin m) (k : Fin (c.q j)) :
    configuration_map_condition (configuration_space.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.mat_109 j k, c.move_exceptional_integer j k⟩, fun _ _ => rfl⟩

theorem glue_disjoint_filtration_maps {I : A → Finset prime_measure_index} {φ φ' : A → configuration_space prime_measure_index → configuration_space prime_measure_index}
    (h : ∀ a ∈ s, configuration_map_condition (φ a) (I a) (B a)) (h' : ∀ a ∈ s, configuration_map_condition (φ' a) (I a) (B' a))
    (hB : (s : Set A).PairwiseDisjoint B) (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ g, admissible_permutation g ∧ ∀ a ∈ s, ∀ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration (I a) → (φ a x).move g = φ' a x := by
  choose! g _ carry e using h
  choose! g' _ h_loc_12042 e' using h'
  obtain ⟨r, exists_polynomial_lift_with_support, hr⟩ := exists_move_agreeing_on_filtration (u := fun a => g' a * (g a)⁻¹)
    (fun a ha => (h_loc_12042 a ha).mul (carry a ha).exi_104) hB hB'
  refine ⟨r, exists_polynomial_lift_with_support, fun a ha x hx => ?_⟩
  rw [e a ha x hx, hr a ha _ ((carry a ha).finite_filtration_move hx), ← configuration_space.move_mul, inv_mul_cancel_right, e' a ha x hx]

end Ari_102.ConfigurationIndex
