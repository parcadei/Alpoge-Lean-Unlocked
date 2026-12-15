module
public import P.ExistsUniformAdjointResidualBound_M84161
public import P.EventFunctionalMono_M01722

@[expose] public section

open scoped BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

def integer_coordinate_tail (n' : ℕ) (ℓ : ℕ → characteristic_locus → ℤ) (j : ℕ) : characteristic_locus → (Fin (n' - j) → ℤ) := fun ω i => ℓ (j + i) ω

def fin_succ_zmod_equiv (j m : ℕ) : (Fin j → ZMod m) × ZMod m ≃ (Fin (j + 1) → ZMod m) where
  toFun p := Fin.snoc (α := fun _ => ZMod m) p.1 p.2
  invFun g := (Fin.init g, g (Fin.last j))
  left_inv p := by simp [Fin.init_snoc, Fin.snoc_last]
  right_inv g := by simp [Fin.snoc_init_self]

theorem observable_relation_step {n' : ℕ} {ℓ : ℕ → characteristic_locus → ℤ} {j : ℕ} (hj : j < n') :
    observable_relation (exi_114 (ℓ j) (integer_coordinate_tail n' ℓ (j + 1))) (integer_coordinate_tail n' ℓ j) := by
  intro ω ω' h
  have h0 := congrFun h ⟨0, by omega⟩
  simp only [integer_coordinate_tail, Nat.add_zero] at h0
  refine Prod.ext h0 (funext fun i => ?_)
  have h3 := congrFun h ⟨(i : ℕ) + 1, by omega⟩
  simp only [integer_coordinate_tail] at h3 ⊢
  rwa [show j + ((i : ℕ) + 1) = j + 1 + i by omega] at h3

theorem observable_residual_right {Q : ℕ} [NeZero Q] (Y : characteristic_locus → ZMod Q) : observable_relation Y (exists_uniform_adjoint_residual_bound Y) := by
  intro ω ω' h
  simp only [exists_uniform_adjoint_residual_bound, Nat.cast_inj] at h
  exact ZMod.val_injective Q h

theorem independent_residue_error_bound (n' m : ℕ) [NeZero m] (ℓ : ℕ → characteristic_locus → ℤ) (ε : ℕ → ℝ)
    (hY : ∀ j < n', ∃ (Q : ℕ) (_ : NeZero Q) (Y : characteristic_locus → ZMod Q), siegel_uniformization_1 Y ∧ ℓ j = exists_uniform_adjoint_residual_bound Y ∧ (m : ℝ) / Q ≤ ε j)
    (hI : ∀ j < n', Indep (ℓ j) (integer_coordinate_tail n' ℓ (j + 1))) :
    ∃ G : characteristic_locus → (Fin n' → ZMod m), siegel_uniformization_1 G ∧ ∀ j : Fin n', thi_100 (fun ω => G ω j ≠ derivation_residue_set m (ℓ j) ω) ≤ ε j := by
  have hloc : ∀ j ≤ n', Loc (integer_coordinate_tail n' ℓ j) := by
    intro j hj
    exact Loc.wei_100 fun i => (hI (j + i) (by omega)).1
  suffices h : ∀ j ≤ n', ∃ G : characteristic_locus → (Fin j → ZMod m), siegel_uniformization_1 G ∧ Indep G (integer_coordinate_tail n' ℓ j) ∧
      ∀ i : Fin j, thi_100 (fun ω => G ω i ≠ derivation_residue_set m (ℓ i) ω) ≤ ε i by
    obtain ⟨G, hG, -, he⟩ := h n' le_rfl
    exact ⟨G, hG, he⟩
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ i => i.elim0, ⟨ResidueSums.loc_const _, fun c => ?_⟩, ?_, fun i => i.elim0⟩
    · rw [show Fintype.card (Fin 0 → ZMod m) = 1 by simp]
      rw [FiniteMeasureModels.probability_eq_one_of_forall fun ω => Subsingleton.elim _ _]
      norm_num
    · exact (ResidueSums.indep_const_of_loc (hloc 0 (Nat.zero_le _))).symm.mono (fun _ _ _ => Subsingleton.elim _ _)
        (fun _ _ h => h)
  | succ j ih =>
    intro hj
    obtain ⟨G, h_loc_17460, h_ne_zero_631, h_loc_10555⟩ := ih (by omega)
    obtain ⟨Q, hQ, Y, h_mem_1021, hℓ, hε⟩ := hY j (by omega)
    haveI := hQ
    have h1 : Indep G (exi_114 (ℓ j) (integer_coordinate_tail n' ℓ (j + 1))) :=
      h_ne_zero_631.mono (fun _ _ h => h) (observable_relation_step (by omega))
    obtain ⟨h2, h3⟩ := Indep.indep_pair_reassoc h1 (hI j (by omega))
    have h_loc_14753 : observable_relation Y (ℓ j) := by rw [hℓ]; exact observable_residual_right Y
    have h4 : Indep Y (exi_114 G (integer_coordinate_tail n' ℓ (j + 1))) := h3.mono h_loc_14753 (fun _ _ h => h)
    obtain ⟨E, h_loc_22855, h_loc_24041, h_loc_18923⟩ : ∃ E : characteristic_locus → ZMod m, siegel_uniformization_1 E ∧ Indep E (exi_114 G (integer_coordinate_tail n' ℓ (j + 1))) ∧
        thi_100 (fun ω => E ω ≠ derivation_residue_set m (ℓ j) ω) ≤ ε j := by
      by_cases h_loc_17958 : m ≤ Q
      · obtain ⟨E, NoetherianSetSystem, hu, hi, hp⟩ := exists_uniform_indep_residue_pair h_loc_17958 h_mem_1021 h4
        refine ⟨E, (uniform_pair_iff.mp hu).1, hi.mono (fun ω ω' h => congrArg Prod.fst h) (fun _ _ h => h), ?_⟩
        refine le_trans (ResidueSums.event_functional_mono fun ω hω => ?_) (le_trans hp hε)
        intro heq
        apply hω
        show E ω = ((ℓ j ω : ℤ) : ZMod m)
        rw [hℓ, heq]
        simp [exists_uniform_adjoint_residual_bound]
      · obtain ⟨E, h_loc_22855, h_loc_24041⟩ := exists_independent_subset_rank_bound (ZMod m) h4.2.1
        refine ⟨E, h_loc_22855, h_loc_24041, le_trans (ResidueSums.event_weight_le_one _) ?_⟩
        have h_lt_421 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
        have : (1 : ℝ) ≤ m / Q := by
          rw [le_div_iff₀ h_lt_421, one_mul]
          exact_mod_cast (le_of_lt (not_le.mp h_loc_17958))
        linarith
    have hGE : Indep G E := (h_loc_24041.mono (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)).symm
    refine ⟨fun ω => fin_succ_zmod_equiv j m (G ω, E ω), ?_, ?_, ?_⟩
    · exact FiniteMeasureModels.siegel_uniformization_comp_equiv (uniform_pair_iff.mpr ⟨h_loc_17460, h_loc_22855, hGE⟩) (fin_succ_zmod_equiv j m)
    · have h5 : Indep G (integer_coordinate_tail n' ℓ (j + 1)) := h2.mono (fun ω ω' h => congrArg Prod.fst h) (fun _ _ h => h)
      obtain ⟨abv_100, -⟩ := Indep.indep_pair_reassoc h_loc_24041 h5
      refine abv_100.mono (fun ω ω' h => ?_) (fun _ _ h => h)
      simp only [exi_114, Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [fin_succ_zmod_equiv, Fin.snoc_last] using h_loc_18923
      · simpa [fin_succ_zmod_equiv, Fin.snoc_castSucc] using h_loc_10555 i
end com_125
