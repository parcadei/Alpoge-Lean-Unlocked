module
public import P.ExistsResidueSpecialization_M85227
public import P.ValCongrOfEqOnSupport_M58202
public import P.ExistsAlgebraicallyClosedLift_M75839
public import P.EvalWeightedHomogeneousScale_M73749
public import P.ExistsBoundAfterMatrixMap_M52415

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.FiniteProduct_3

open Ari_102

universe u

section invariant_pair_family

theorem invariant_pair_approximation_iff {I : Finset prime_measure_index} {a b : local_residue_space prime_measure_index} : exists_integral_tuple_of_valuation_bound I a b ↔ ∀ n ∈ I, a n = b n := by
  unfold exists_integral_tuple_of_valuation_bound
  rw [Setoid.ker_def]
  exact ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

theorem uniform_criterion_iff_congruent {I : Finset prime_measure_index} {a b : local_residue_space prime_measure_index} : exists_common_exceptional_integer I a b ↔ ∀ n ∉ I, a n = b n := by
  unfold exists_common_exceptional_integer
  rw [Setoid.ker_def]
  exact ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

variable {σ : Equiv.Perm prime_measure_index} {s : Equiv.Perm (local_residue_space prime_measure_index)}

theorem symm_coordinate_val (hs : ∀ (ω : local_residue_space prime_measure_index) (n : prime_measure_index), (s ω (σ n) : ℕ) = ω n) (ω : local_residue_space prime_measure_index) (n : prime_measure_index) :
    (s.symm ω n : ℕ) = ω (σ n) := by
  have := hs (s.symm ω) n
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

theorem residue_action_apply (hs : ∀ (ω : local_residue_space prime_measure_index) (n : prime_measure_index), (s ω (σ n) : ℕ) = ω n) (ω : local_residue_space prime_measure_index) (m : prime_measure_index) :
    (s ω m : ℕ) = ω (σ.symm m) :=
  (FiniteCounting_2.val_congr_of_eq_on_support (s ω) (σ.apply_symm_apply m)).symm.trans (hs ω (σ.symm m))

theorem reindex_zero_eq_move {I : Finset prime_measure_index} {x : configuration_space prime_measure_index} (hx : x.FiniteLeftContinuousFiltration I)
    (hs : ∀ (ω : local_residue_space prime_measure_index) (n : prime_measure_index), (s ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 n) :
    x.nonempty_limit_model_reindex 0 = x.move s := by
  have h_cont_47 : ∀ ω : local_residue_space prime_measure_index, exists_integral_tuple_of_valuation_bound I (s.symm ω) (prime_measure_index.exists_residue_specialization 0 ω) := fun ω =>
    invariant_pair_approximation_iff.2 fun n hn => Fin.ext ((symm_coordinate_val hs ω n).trans (FiniteCounting_2.val_congr_of_eq_on_support ω (hσ n hn)))
  have hoff : ∀ ω ω' : local_residue_space prime_measure_index,
      exists_common_exceptional_integer I (s.symm ω) (s.symm ω') ↔ ∀ m ∉ I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0), ω m = ω' m := by
    intro ω ω'
    rw [uniform_criterion_iff_congruent]
    constructor
    · intro h m hm
      have hn : σ.symm m ∉ I := fun hn =>
        hm (Finset.mem_image.2 ⟨_, hn, by rw [← hσ _ hn, σ.apply_symm_apply]⟩)
      have e := congrArg Fin.val (h _ hn)
      rw [symm_coordinate_val hs, symm_coordinate_val hs] at e
      exact Fin.ext ((FiniteCounting_2.val_congr_of_eq_on_support ω (σ.apply_symm_apply m)).symm.trans
        (e.trans (FiniteCounting_2.val_congr_of_eq_on_support ω' (σ.apply_symm_apply m))))
    · intro h n hn
      have hm : σ n ∉ I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0) := by
        intro hm
        obtain ⟨k, hk, pullback_vector_eq⟩ := Finset.mem_image.1 hm
        rw [← hσ k hk] at pullback_vector_eq
        obtain rfl := σ.injective pullback_vector_eq
        exact hn hk
      exact Fin.ext ((symm_coordinate_val hs ω n).trans ((congrArg Fin.val (h _ hm)).trans (symm_coordinate_val hs ω' n).symm))
  have h_mem_832 : ∀ ω ω' : local_residue_space prime_measure_index, (exists_common_exceptional_integer I (prime_measure_index.exists_residue_specialization 0 ω) (prime_measure_index.exists_residue_specialization 0 ω') ∧ prime_measure_index.prime_relation_term 0 ω ω') ↔
      ∀ m ∉ I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0), ω m = ω' m := by
    intro ω ω'
    rw [uniform_criterion_iff_congruent]
    unfold prime_measure_index.prime_relation_term
    rw [Setoid.ker_def]
    constructor
    · rintro ⟨h, h'⟩ m hm
      by_cases hc : ∃ k, prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 k = m
      · obtain ⟨k, rfl⟩ := hc
        exact h k fun hk => hm (Finset.mem_image_of_mem _ hk)
      · push_neg at hc
        exact congrFun h' ⟨m, hc⟩
    · intro h
      refine ⟨fun n hn => h _ fun hm => hn ?_, funext fun m => h _ fun hm => ?_⟩
      · obtain ⟨k, hk, pullback_vector_eq⟩ := Finset.mem_image.1 hm
        rw [(prime_measure_index.initial_term_injective pullback_vector_eq).2] at hk
        exact hk
      · obtain ⟨k, -, pullback_vector_eq⟩ := Finset.mem_image.1 hm
        exact m.2 k pullback_vector_eq
  funext t
  by_cases ht : t ≤ 0
  · have hY : RelationTerm.power_series_evaluation_condition (x.relative_differential_annulus_bound I t) I := by
      show exists_integral_tuple_of_valuation_bound I ≤ x t ⊔ exists_integral_tuple_of_valuation_bound I
      exact le_sup_right
    simp only [configuration_space.nonempty_limit_model_reindex, configuration_space.move, if_pos ht]
    rw [hx.neg t ht, show ∀ Y : RelationTerm prime_measure_index, RelationTerm.move s Y = Setoid.comap s.symm Y from fun _ => rfl]
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.inf_iff_and, Setoid.comap_rel]
    rw [← FiniteCounting_2.relation_congr hY (h_cont_47 ω) (h_cont_47 ω'), hoff, and_assoc, h_mem_832]
  · have hY : RelationTerm.power_series_evaluation_condition (x t) I := hx.pos t (not_le.1 ht)
    simp only [configuration_space.nonempty_limit_model_reindex, configuration_space.move, if_neg ht]
    rw [show ∀ Y : RelationTerm prime_measure_index, RelationTerm.move s Y = Setoid.comap s.symm Y from fun _ => rfl]
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.comap_rel]
    exact (FiniteCounting_2.relation_congr hY (h_cont_47 ω) (h_cont_47 ω')).symm

theorem residue_orbit_value_bound {I S₀ S₁ : Finset prime_measure_index} {σ' : Equiv.Perm prime_measure_index} {s' : Equiv.Perm (local_residue_space prime_measure_index)}
    (hs : ∀ (ω : local_residue_space prime_measure_index) (n : prime_measure_index), (s ω (σ n) : ℕ) = ω n)
    (hs' : ∀ (ω : local_residue_space prime_measure_index) (n : prime_measure_index), (s' ω (σ' n) : ℕ) = ω n) (hI : ∀ n ∈ I, σ' n = σ n)
    (h_loc_5334 : ∀ n ∉ S₀, σ n = n) (hS₁ : ∀ n ∉ S₁, σ' n = n) : Renaming (s⁻¹ * s') ((S₀ ∪ S₁) \ I) := by
  have com_102 : ∀ (ω : local_residue_space prime_measure_index) (n : prime_measure_index), (((s⁻¹ * s') ω) n : ℕ) = ω (σ'.symm (σ n)) := fun ω n =>
    (symm_coordinate_val hs (s' ω) n).trans (residue_action_apply hs' ω (σ n))
  have hπ : ∀ n ∉ (S₀ ∪ S₁) \ I, σ'.symm (σ n) = n := by
    intro n hn
    by_cases hnI : n ∈ I
    · rw [← hI n hnI, Equiv.symm_apply_apply]
    · have hn' : n ∉ S₀ ∪ S₁ := fun h => hn (Finset.mem_sdiff.2 ⟨h, hnI⟩)
      rw [h_loc_5334 n (fun h => hn' (Finset.mem_union_left _ h)), Equiv.symm_apply_eq,
        hS₁ n (fun h => hn' (Finset.mem_union_right _ h))]
  have hinj : Function.Injective fun n => σ'.symm (σ n) := fun a b h => σ.injective (σ'.symm.injective h)
  refine ⟨fun ω => uniform_criterion_iff_congruent.2 fun n hn => Fin.ext ((com_102 ω n).trans (FiniteCounting_2.val_congr_of_eq_on_support ω (hπ n hn))),
    fun ω ω' h => invariant_pair_approximation_iff.2 fun n hn => ?_⟩
  have blo_104 : σ'.symm (σ n) ∈ (S₀ ∪ S₁) \ I := by
    by_contra hc
    have e : σ'.symm (σ n) = n := hinj (hπ _ hc)
    rw [e] at hc
    exact hc hn
  exact Fin.ext ((com_102 ω n).trans ((congrArg Fin.val (invariant_pair_approximation_iff.1 h _ blo_104)).trans (com_102 ω' n).symm))

theorem renaming_conj {I' : Finset prime_measure_index} {g : Equiv.Perm (local_residue_space prime_measure_index)}
    (hs : ∀ (ω : local_residue_space prime_measure_index) (n : prime_measure_index), (s ω (σ n) : ℕ) = ω n) (hg : Renaming g I') :
    Renaming (s⁻¹ * g * s) (I'.image σ.symm) := by
  have com_102 : ∀ (ω : local_residue_space prime_measure_index) (n : prime_measure_index), (((s⁻¹ * g * s) ω) n : ℕ) = g (s ω) (σ n) := fun ω n =>
    symm_coordinate_val hs (g (s ω)) n
  refine ⟨fun ω => uniform_criterion_iff_congruent.2 fun n hn => Fin.ext ?_, fun ω ω' h => invariant_pair_approximation_iff.2 fun n hn => Fin.ext ?_⟩
  · have h_loc_5199 : σ n ∉ I' := fun h => hn (Finset.mem_image.2 ⟨σ n, h, σ.symm_apply_apply n⟩)
    rw [com_102, uniform_criterion_iff_congruent.1 (hg.1 (s ω)) _ h_loc_5199, hs]
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    have h_loc_20862 : exists_integral_tuple_of_valuation_bound I' (s ω) (s ω') := invariant_pair_approximation_iff.2 fun k hk => Fin.ext (by
      rw [residue_action_apply hs, residue_action_apply hs]
      exact congrArg Fin.val (invariant_pair_approximation_iff.1 h _ (Finset.mem_image_of_mem _ hk)))
    rw [com_102, com_102, σ.apply_symm_apply, invariant_pair_approximation_iff.1 (hg.2 _ _ h_loc_20862) m hm]

end invariant_pair_family

theorem generated_sublattice_mono_1 {R : Type} [CommRing R] {M : int_102.{u} R} {𝒰 𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ 𝒱)
    {ι : Type} [Fintype ι] {S : M.Sub ι} (hS : int_102.GeneratedSublattice 𝒰 ι S) : int_102.GeneratedSublattice 𝒱 ι S := by
  induction hS with
  | gen hU => exact int_102.GeneratedSublattice.gen (h hU)
  | bot ι => exact int_102.GeneratedSublattice.bot ι
  | inf _ _ h_arg_9163 h_arg_14040 => exact int_102.GeneratedSublattice.inf h_arg_9163 h_arg_14040
  | sup _ _ h_arg_9163 h_arg_14040 => exact int_102.GeneratedSublattice.sup h_arg_9163 h_arg_14040
  | map t _ ih => exact int_102.GeneratedSublattice.map t ih
  | comap t _ ih => exact int_102.GeneratedSublattice.comap t ih

theorem exists_finite_coordinate_permutation (I : Finset prime_measure_index) : ∃ (σ : Equiv.Perm prime_measure_index) (s : configuration_permutation_subgroup prime_measure_index) (S : Finset prime_measure_index),
    (∀ (ω : local_residue_space prime_measure_index) (n : prime_measure_index), (s.1 ω (σ n) : ℕ) = ω n) ∧ (∀ n ∈ I, σ n = prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 n) ∧
      ∀ n ∉ S, σ n = n := by
  obtain ⟨σ, S, hl, hI, hS⟩ := FiniteCounting_2.exists_finite_support_extension I (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0)
    (fun a _ b _ h => (prime_measure_index.initial_term_injective h).2) (fun n _ => rfl)
  have hσ : ∀ n, SizedAtLeastTwo.size (σ n) = SizedAtLeastTwo.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [hl n]
  exact ⟨σ, ⟨FiniteCounting_2.residue_space_permutation σ hσ, (⟨S, FiniteCounting_2.renaming_of_fixed_complement_1 hσ hS⟩ : admissible_permutation (FiniteCounting_2.residue_space_permutation σ hσ))⟩, S,
    FiniteCounting_2.residue_reindex_apply hσ, hI, hS⟩

end ExtendedRiemannHypothesis_1.Sub_100.FiniteProduct_3
