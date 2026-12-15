module
public import P.Core_M53727

@[expose] public section

noncomputable section
namespace Ari_102.ConfigurationIndex

structure PrescribedLocalFactors (g : Equiv.Perm (local_residue_space prime_measure_index)) (I B : Finset prime_measure_index) : Prop where
  mat_109 : (exists_integral_tuple_of_valuation_bound I).move g = exists_integral_tuple_of_valuation_bound B
  move_exceptional_integer : (exists_common_exceptional_integer I).move g = exists_common_exceptional_integer B

private theorem invariant_pair_approximation_iff {I : Finset prime_measure_index} {ω ω' : local_residue_space prime_measure_index} : exists_integral_tuple_of_valuation_bound I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

private theorem uniform_criterion_iff_congruent {I : Finset prime_measure_index} {ω ω' : local_residue_space prime_measure_index} : exists_common_exceptional_integer I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

namespace PrescribedLocalFactors
variable {g g' : Equiv.Perm (local_residue_space prime_measure_index)} {I B B' : Finset prime_measure_index}

theorem mul (h' : PrescribedLocalFactors g' B B') (h : PrescribedLocalFactors g I B) : PrescribedLocalFactors (g' * g) I B' :=
  ⟨by rw [RelationTerm.move_mul, h.mat_109, h'.mat_109], by rw [RelationTerm.move_mul, h.move_exceptional_integer, h'.move_exceptional_integer]⟩

theorem exi_104 (h : PrescribedLocalFactors g I B) : PrescribedLocalFactors g⁻¹ B I :=
  ⟨by rw [← h.mat_109, ← RelationTerm.move_mul, inv_mul_cancel, RelationTerm.move_one],
    by rw [← h.move_exceptional_integer, ← RelationTerm.move_mul, inv_mul_cancel, RelationTerm.move_one]⟩

theorem finite_filtration_move (h : PrescribedLocalFactors g I B) {x : configuration_space prime_measure_index} (hx : x.FiniteLeftContinuousFiltration I) : (x.move g).FiniteLeftContinuousFiltration B :=
  hx.move h.mat_109 h.move_exceptional_integer

theorem agreement_iff_coeff_eq (h : PrescribedLocalFactors g I B) {ω ω' : local_residue_space prime_measure_index} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← invariant_pair_approximation_iff, ← invariant_pair_approximation_iff, ← h.mat_109]
  show exists_integral_tuple_of_valuation_bound I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
end PrescribedLocalFactors

private theorem move_eq_of_agree_on_support {B : Finset prime_measure_index} {g g' : Equiv.Perm (local_residue_space prime_measure_index)}
    (h₁ : ∀ ω, exists_integral_tuple_of_valuation_bound B (g.symm ω) (g'.symm ω)) (h₂ : (exists_common_exceptional_integer B).move g = (exists_common_exceptional_integer B).move g')
    {x : configuration_space prime_measure_index} (hx : x.FiniteLeftContinuousFiltration B) : x.move g = x.move g' := by
  have key : ∀ Y : RelationTerm prime_measure_index, exists_integral_tuple_of_valuation_bound B ≤ Y → Y.move g = Y.move g' := fun Y hY => by
    ext a b
    show Y (g.symm a) (g.symm b) ↔ Y (g'.symm a) (g'.symm b)
    exact ⟨fun e => Y.trans (Y.symm (hY (h₁ a))) (Y.trans e (hY (h₁ b))),
      fun e => Y.trans (hY (h₁ a)) (Y.trans e (Y.symm (hY (h₁ b))))⟩
  funext t
  show RelationTerm.move g (x t) = RelationTerm.move g' (x t)
  by_cases ht : t ≤ 0
  · rw [hx.neg t ht, RelationTerm.move_inf, RelationTerm.move_inf, h₂, key (x.relative_differential_annulus_bound B t) le_sup_right]
  · exact key _ (hx.pos t (not_le.1 ht))

section Swap
variable {u : Equiv.Perm (local_residue_space prime_measure_index)} {B B' : Finset prime_measure_index}

private def patch_permutation (u : Equiv.Perm (local_residue_space prime_measure_index)) (B B' : Finset prime_measure_index) (ω : local_residue_space prime_measure_index) : local_residue_space prime_measure_index :=
  fun n => if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n

private theorem patch_permutation_apply {n : prime_measure_index} (hn : n ∈ B') (ω : local_residue_space prime_measure_index) :
    patch_permutation u B B' ω n = u ω n := by simp [patch_permutation, hn]

private theorem patch_permutation_apply_left (hd : Disjoint B B') {n : prime_measure_index} (hn : n ∈ B) (ω : local_residue_space prime_measure_index) :
    patch_permutation u B B' ω n = u⁻¹ ω n := by simp [patch_permutation, hn, Finset.disjoint_left.1 hd hn]

private theorem patch_permutation_outside {n : prime_measure_index} (hn : n ∉ B) (hn' : n ∉ B') (ω : local_residue_space prime_measure_index) :
    patch_permutation u B B' ω n = ω n := by simp [patch_permutation, hn, hn']

private theorem patch_permutation_involutive (hu : PrescribedLocalFactors u B B') (hd : Disjoint B B') :
    Function.Involutive (patch_permutation u B B') := by
  intro ω
  funext n
  by_cases h' : n ∈ B'
  · rw [patch_permutation_apply h', hu.agreement_iff_coeff_eq.2 (fun m hm => patch_permutation_apply_left hd hm ω) n h',
      ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  · by_cases h : n ∈ B
    · rw [patch_permutation_apply_left hd h, hu.exi_104.agreement_iff_coeff_eq.2 (fun m hm => patch_permutation_apply hm ω) n h,
        ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    · rw [patch_permutation_outside h h', patch_permutation_outside h h']

theorem PrescribedLocalFactors.exists_admissible_permutation (hu : PrescribedLocalFactors u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration B → x.move h = x.move u := by
  have hi := patch_permutation_involutive hu hd
  refine ⟨⟨patch_permutation u B B', patch_permutation u B B', hi, hi⟩, ⟨fun ω => ?_, fun ω ω' hω => ?_⟩,
    fun x hx => move_eq_of_agree_on_support (fun ω => ?_) ?_ hx⟩
  · show exists_common_exceptional_integer (B ∪ B') (patch_permutation u B B' ω) ω
    refine uniform_criterion_iff_congruent.2 fun n hn => ?_
    rw [Finset.mem_union, not_or] at hn
    exact patch_permutation_outside hn.1 hn.2 ω
  · show exists_integral_tuple_of_valuation_bound (B ∪ B') (patch_permutation u B B' ω) (patch_permutation u B B' ω')
    have h_loc_10146 := invariant_pair_approximation_iff.1 hω
    refine invariant_pair_approximation_iff.2 fun n hn => ?_
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [patch_permutation_apply_left hd hn, patch_permutation_apply_left hd hn]
      exact hu.exi_104.agreement_iff_coeff_eq.2 (fun m hm => h_loc_10146 m (Finset.mem_union_right _ hm)) n hn
    · rw [patch_permutation_apply hn, patch_permutation_apply hn]
      exact hu.agreement_iff_coeff_eq.2 (fun m hm => h_loc_10146 m (Finset.mem_union_left _ hm)) n hn
  · exact invariant_pair_approximation_iff.2 fun n hn => patch_permutation_apply_left hd hn ω
  · rw [hu.move_exceptional_integer]
    ext a b
    show exists_common_exceptional_integer B (patch_permutation u B B' a) (patch_permutation u B B' b) ↔ exists_common_exceptional_integer B' a b
    rw [uniform_criterion_iff_congruent, uniform_criterion_iff_congruent]
    constructor
    · intro h n hn
      by_cases hB : n ∈ B
      · refine hu.agreement_iff_coeff_eq.1 (fun m hm => ?_) n hB
        rw [← patch_permutation_apply hm, ← patch_permutation_apply hm]
        exact h m (Finset.disjoint_right.1 hd hm)
      · simpa only [patch_permutation_outside hB hn] using h n hB
    · intro h n hn
      by_cases hB' : n ∈ B'
      · rw [patch_permutation_apply hB', patch_permutation_apply hB']
        exact hu.agreement_iff_coeff_eq.2 (fun m hm => h m (Finset.disjoint_left.1 hd hm)) n hB'
      · rw [patch_permutation_outside hn hB', patch_permutation_outside hn hB']
        exact h n hB'
end Swap

variable {A : Type} {s : Finset A} {u : A → Equiv.Perm (local_residue_space prime_measure_index)} {B B' : A → Finset prime_measure_index}

private theorem exists_finite_support_family (hu : ∀ a ∈ s, PrescribedLocalFactors (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a => B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a => B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.tendsto_of_flat_valuation_transfer _, by simp⟩
  | insert b s hb ih =>
    obtain ⟨h₁, hr₁, hm₁⟩ := ih (fun a ha => hu a (Finset.mem_insert_of_mem ha))
      (fun a ha => hd a (Finset.mem_insert_of_mem ha)) (hs.subset (by simp))
    obtain ⟨h₀, hr₀, hm₀⟩ := (hu b (Finset.mem_insert_self b s)).exists_admissible_permutation
      (hd b (Finset.mem_insert_self b s))
    have hdis : Disjoint (B b ∪ B' b) (s.biUnion fun a => B a ∪ B' a) := by
      refine (Finset.disjoint_biUnion_right _ _ _).2 fun a ha =>
        hs (by simp) (by simp [ha]) fun e => hb (e ▸ ha)
    refine ⟨h₁ * h₀, ?_, fun a ha x hx => ?_⟩
    · rw [Finset.biUnion_insert]
      exact (hr₁.mono Finset.subset_union_right).mul (hr₀.mono Finset.subset_union_left)
    rw [configuration_space.move_mul]
    obtain rfl | ha := Finset.mem_insert.1 ha
    · rw [hm₀ x hx]
      exact ((hu a (Finset.mem_insert_self a s)).finite_filtration_move hx).move_eq_self_of_support hr₁
        (hdis.symm.mono_right Finset.subset_union_right)
    · rw [hx.move_eq_self_of_support hr₀ (hdis.mono_right
        (Finset.subset_union_left.trans (Finset.subset_biUnion_of_mem (fun a => B a ∪ B' a) ha))), hm₁ a ha x hx]

theorem exists_move_agreeing_on_filtration (hu : ∀ a ∈ s, PrescribedLocalFactors (u a) (B a) (B' a)) (hB : (s : Set A).PairwiseDisjoint B)
    (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ h, admissible_permutation h ∧ ∀ a ∈ s, ∀ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration (B a) → x.move h = x.move (u a) := by
  classical
  obtain ⟨σ, hσ, -, h_arg_3587, hfix⟩ := Ari_102.exists_negating_reindexing (s.biUnion B) (s.biUnion B')
  obtain ⟨w, hw, -, h_lt_729⟩ := move_eq_image_of_perm σ (fun n => congrArg (· + 2) (hσ n)) _ hfix
  have hC : ∀ a ∈ s, (B a).image σ ⊆ (s.biUnion B).image σ := fun a ha =>
    Finset.image_subset_image (Finset.subset_biUnion_of_mem B ha)
  have hwc : ∀ a, PrescribedLocalFactors w (B a) ((B a).image σ) := fun a => ⟨(h_lt_729 _).1, (h_lt_729 _).2⟩
  have scaled_box_comparison : ∀ a ∈ s, ∀ b ∈ s, Disjoint ((B a).image σ) (B' b) := fun a ha b hb =>
    (h_arg_3587.mono (hC a ha) Finset.subset_union_left).mono_right (Finset.subset_biUnion_of_mem B' hb)
  obtain ⟨h₂, hr₂, hm₂⟩ := exists_finite_support_family (u := fun a => u a * w⁻¹)
    (B := fun a => (B a).image σ) (B' := B') (fun a ha => (hu a ha).mul (hwc a).exi_104)
    (fun a ha => scaled_box_comparison a ha a ha) (fun a ha b hb hab => by
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨?_, scaled_box_comparison a ha b hb⟩,
        Finset.disjoint_union_right.2 ⟨(scaled_box_comparison b hb a ha).symm, hB' ha hb hab⟩⟩
      exact (Finset.disjoint_image σ.injective).2 (hB ha hb hab))
  refine ⟨h₂ * w, admissible_permutation.mul ⟨_, hr₂⟩ ⟨_, hw⟩, fun a ha x hx => ?_⟩
  rw [configuration_space.move_mul, hm₂ a ha _ ((hwc a).finite_filtration_move hx), ← configuration_space.move_mul, inv_mul_cancel_right]

def configuration_map_condition (φ : configuration_space prime_measure_index → configuration_space prime_measure_index) (I B : Finset prime_measure_index) : Prop :=
  ∃ g, admissible_permutation g ∧ PrescribedLocalFactors g I B ∧ ∀ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration I → φ x = x.move g

namespace configuration_map_condition
variable {φ φ' : configuration_space prime_measure_index → configuration_space prime_measure_index} {I B B' : Finset prime_measure_index} {x : configuration_space prime_measure_index}

theorem finite_filtration_move (h : configuration_map_condition φ I B) (hx : x.FiniteLeftContinuousFiltration I) : (φ x).FiniteLeftContinuousFiltration B :=
  let ⟨_, _, hc, hφ⟩ := h
  hφ x hx ▸ hc.finite_filtration_move hx

theorem norm (h : configuration_map_condition φ I B) (hx : x.FiniteLeftContinuousFiltration I) : (φ x).norm = x.norm :=
  let ⟨_, hg, _, hφ⟩ := h
  hφ x hx ▸ configuration_space.EventualResidueModel.norm_move ⟨I, hx⟩ hg

theorem comp (h' : configuration_map_condition φ' B B') (h : configuration_map_condition φ I B) : configuration_map_condition (fun x => φ' (φ x)) I B' := by
  obtain ⟨g, hg, hc, hφ⟩ := h
  obtain ⟨g', hg', hc', hφ'⟩ := h'
  refine ⟨g' * g, hg'.mul hg, hc'.mul hc, fun x hx => ?_⟩
  show φ' (φ x) = _
  rw [hφ x hx, hφ' _ (hc.finite_filtration_move hx), configuration_space.move_mul]
end configuration_map_condition

theorem configuration_map_reindex (c : ℕ) (I : Finset prime_measure_index) : configuration_map_condition (configuration_space.nonempty_limit_model_reindex c) I (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := exists_configuration_permutation c I
  exact ⟨g.1, g.2, ⟨h₁, h₂⟩, h₃⟩

theorem configuration_map_move {m : ℕ} (c : DisjointPrimeBlocks m) (j : Fin m) (k : Fin (c.q j)) :
    configuration_map_condition (configuration_space.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.mat_109 j k, c.move_exceptional_integer j k⟩, fun _ _ => rfl⟩

theorem glue_disjoint_filtration_maps {I : A → Finset prime_measure_index} {φ φ' : A → configuration_space prime_measure_index → configuration_space prime_measure_index}
    (h : ∀ a ∈ s, configuration_map_condition (φ a) (I a) (B a)) (h' : ∀ a ∈ s, configuration_map_condition (φ' a) (I a) (B' a))
    (hB : (s : Set A).PairwiseDisjoint B) (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ g, admissible_permutation g ∧ ∀ a ∈ s, ∀ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration (I a) → (φ a x).move g = φ' a x := by
  simp only [configuration_map_condition] at h h'
  choose! g hg using h
  choose! g' hg' using h'
  obtain ⟨k, hk, global_bound_of_local_estimates_1⟩ := exists_move_agreeing_on_filtration (u := fun a => g' a * (g a)⁻¹)
    (fun a ha => (hg' a ha).2.1.mul (hg a ha).2.1.exi_104) hB hB'
  refine ⟨k, hk, fun a ha x hx => ?_⟩
  rw [(hg a ha).2.2 x hx, global_bound_of_local_estimates_1 a ha _ ((hg a ha).2.1.finite_filtration_move hx), ← configuration_space.move_mul, inv_mul_cancel_right, (hg' a ha).2.2 x hx]

end Ari_102.ConfigurationIndex
