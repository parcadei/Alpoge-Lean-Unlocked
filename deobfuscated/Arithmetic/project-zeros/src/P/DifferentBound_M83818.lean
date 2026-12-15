module

public import P.WeightSequenceBounds_M17198

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.FinitePlaceMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : BlowupSequenceOpenCover L}

theorem different_bound (F : E.WeightSequenceData) {k transfer_of_algebraic_independent_images : ℕ} (hk : k < F.r) (h_le_515 : transfer_of_algebraic_independent_images = k ∨ transfer_of_algebraic_independent_images = k + 1) :
    exists_iterate_close_to_constant F transfer_of_algebraic_independent_images = prime_power_fiber_scaling_finset_sum Finset.univ fun α : Option (Spec k F.S.r ⊕ Unit) =>
      E.ℛ.pow_100 (F.e (localized_indicator_weight_sub_eq k F.S.r α)) (F.S.N (localized_indicator_weight_sub_eq k F.S.r α)) (integer_constraint_entry F transfer_of_algebraic_independent_images (localized_indicator_weight_sub_eq k F.S.r α)) := by
  classical
  have hR : F.S.r = F.r := F.r_eq
  have h_loc_23798 : k < F.S.r := by omega
  have h_loc_19063 : transfer_of_algebraic_independent_images ≤ F.S.r := by rcases h_le_515 with rfl | rfl <;> omega
  let g : ℕ → E.w.W.M.F := fun n => E.ℛ.pow_100 (F.e n) (F.S.N n) (integer_constraint_entry F transfer_of_algebraic_independent_images n)
  let u : Fin (F.S.r + 1) → E.w.W.M.F := fun n => g n
  let idx : Fin transfer_of_algebraic_independent_images ⊕ Fin (F.S.r + 1 - transfer_of_algebraic_independent_images) → ℕ := fun α =>
    Sum.elim (fun i : Fin transfer_of_algebraic_independent_images => (i : ℕ)) (fun i : Fin (F.S.r + 1 - transfer_of_algebraic_independent_images) => transfer_of_algebraic_independent_images + (i : ℕ)) α
  let Γ : Fin transfer_of_algebraic_independent_images ⊕ Fin (F.S.r + 1 - transfer_of_algebraic_independent_images) → Type := fun α => mem_of_coordinate_extension E.w.D (F.S.N (idx α))
  let Z : ∀ α, characteristic_locus → Γ α := fun α => integer_constraint_entry F transfer_of_algebraic_independent_images (idx α)
  have hU := F.X.uniformization_of_basis_images transfer_of_algebraic_independent_images h_loc_19063
  have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv hU (Equiv.prodAssoc _ _ _).symm
  have h2 := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h1
  have int_109 : siegel_uniformization_1 fun ω α => Z α ω := by
    have h3 := FiniteMeasureModels.siegel_uniformization_comp_equiv h2 (Equiv.sumPiEquivProdPi Γ).symm
    convert h3 using 2 with ω
    funext α
    rcases α with i | i
    · have hi : (i : ℕ) < transfer_of_algebraic_independent_images := i.isLt
      show integer_constraint_entry F transfer_of_algebraic_independent_images (i : ℕ) ω = F.X.X' (i : ℕ) ω
      simp [integer_constraint_entry, hi]
    · have hi : ¬ transfer_of_algebraic_independent_images + (i : ℕ) < transfer_of_algebraic_independent_images := by omega
      show integer_constraint_entry F transfer_of_algebraic_independent_images (transfer_of_algebraic_independent_images + (i : ℕ)) ω = F.X.X (transfer_of_algebraic_independent_images + (i : ℕ)) ω
      simp [integer_constraint_entry, hi]
  obtain ⟨h_loc_8499, h_loc_5685⟩ := joint_iff_marginals_and_independence.mp int_109
  have hidx : ∀ α, idx α ≤ F.S.r := by
    intro α; rcases α with i | i
    · have := i.isLt; show (i : ℕ) ≤ F.S.r; omega
    · have := i.isLt; show transfer_of_algebraic_independent_images + (i : ℕ) ≤ F.S.r; omega
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ α, mem_polar_cone_1 (g (idx α)) ∧ bou_100 (Z α) (g (idx α)) := by
    intro α
    have ht : ExtendedRiemannHypothesis_1.SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e (idx α)) :=
      ⟨le_trans F.one_le_m F.nat_abs_le_level_bound, F.index_le_scale_size, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, weight_sequence_power_series_condition F (idx α)⟩
    have ha : ExtendedRiemannHypothesis_1.SmallRangeSequence E.w E.sc F.m' (F.S.N (idx α)) := F.adm _ (by have := hidx α; omega)
    exact ⟨E.ℛ.preserved_under_nonneg_shift (Z α) ht ha (h_loc_8499 α), E.ℛ.fix (Z α) ht ha (h_loc_8499 α)⟩
  have : E.w.W.IsDense := E.w.toExt.is_dense_of_hypotheses
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar h_loc_5685 exists_ad_nilpotent_eigenvector_of_row_pairings
  have hu : ∀ n, u n ∈ K := by
    intro n
    by_cases hn : (n : ℕ) < transfer_of_algebraic_independent_images
    · exact hmem (.inl ⟨n, hn⟩)
    · obtain ⟨j, hj⟩ : ∃ j, (n : ℕ) = transfer_of_algebraic_independent_images + j := ⟨n - transfer_of_algebraic_independent_images, by omega⟩
      have hj' : j < F.S.r + 1 - transfer_of_algebraic_independent_images := by have := n.isLt; omega
      have := hmem (.inr ⟨j, hj'⟩)
      simp only [u, hj]
      exact this
  have hF : ∀ t : Finset (Fin (F.S.r + 1)), PrimeMeasureTheory_1.finite_family_measure_condition t u := fun t => ⟨K, hK, fun i _ => hu i⟩
  have hcomp : ∀ {ι : Type} [DecidableEq ι] (e : ι → Fin (F.S.r + 1)) (s : Finset ι),
      (∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) → prime_power_fiber_scaling_finset_sum s (fun i => u (e i)) = prime_power_fiber_scaling_finset_sum (s.image e) u := by
    intro ι _ e s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro he
      have hF' : PrimeMeasureTheory_1.finite_family_measure_condition (insert a s) (fun i => u (e i)) := ⟨K, hK, fun i _ => hu _⟩
      have lie_bracket_eq_zero_of_ne : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj => he i (by simp [hi]) j (by simp [hj])
      have h_loc_7203 : e a ∉ s.image e := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro j hj h_ne_28
        exact ha ((he j (by simp [hj]) a (by simp) h_ne_28) ▸ hj)
      rw [hF'.insert_least_update ha, Finset.image_insert, (hF _).insert_least_update h_loc_7203, ih lie_bracket_eq_zero_of_ne]
  have hL : exists_iterate_close_to_constant F transfer_of_algebraic_independent_images = prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin F.S.r => u j.castSucc := rfl
  have hcs : ∀ i ∈ (Finset.univ : Finset (Fin F.S.r)), ∀ j ∈ (Finset.univ : Finset (Fin F.S.r)),
      Fin.castSucc i = Fin.castSucc j → i = j := fun i _ j _ h => Fin.castSucc_injective _ h
  have h_loc_10884 : (Finset.univ : Finset (Fin F.S.r)).image Fin.castSucc = Finset.univ.erase (Fin.last F.S.r) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨j, rfl⟩; exact Fin.castSucc_ne_last j
    · intro h; exact ⟨n.castPred h, Fin.castSucc_castPred n h⟩
  have hlast : u (Fin.last F.S.r) = 0 := by
    show E.ℛ.pow_100 (F.e F.S.r) (F.S.N F.S.r) (integer_constraint_entry F transfer_of_algebraic_independent_images F.S.r) = 0
    rw [weight_eq_zero_of_rank_le F (by omega)]
    exact E.ℛ.zero _ _
  have h_loc_14014 : prime_power_fiber_scaling_finset_sum Finset.univ u = prime_power_fiber_scaling_finset_sum (Finset.univ.erase (Fin.last F.S.r)) u := by
    rw [(hF _).erase (Finset.mem_univ (Fin.last F.S.r)), hlast, zero_box_add_1]
  let h_loc_22240 : Option (Spec k F.S.r ⊕ Unit) → Fin (F.S.r + 1) := fun α =>
    ⟨localized_indicator_weight_sub_eq k F.S.r α, by have := indicator_index_le_rank F hk α; omega⟩
  have h_inj_65 : ∀ a ∈ (Finset.univ : Finset (Option (Spec k F.S.r ⊕ Unit))), ∀ b ∈ Finset.univ,
      h_loc_22240 a = h_loc_22240 b → a = b := by
    intro a _ b _ hab
    have h : localized_indicator_weight_sub_eq k F.S.r a = localized_indicator_weight_sub_eq k F.S.r b := congrArg Fin.val hab
    rcases a with _ | ((i | i) | ⟨⟩) <;> rcases b with _ | ((j | j) | ⟨⟩) <;> simp only [localized_indicator_weight_sub_eq] at h <;>
      (try have := i.isLt) <;> (try have := j.isLt) <;>
      first | rfl | omega | (congr 2; congr 1; exact Fin.ext (by omega))
  have h_loc_9993 : (Finset.univ : Finset (Option (Spec k F.S.r ⊕ Unit))).image h_loc_22240 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro n
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hn := n.isLt
    rcases lt_trichotomy (n : ℕ) k with h | h | h
    · exact ⟨some (.inl (.inl ⟨n, h⟩)), Fin.ext rfl⟩
    · exact ⟨none, Fin.ext (by simp [h_loc_22240, localized_indicator_weight_sub_eq, h])⟩
    · by_cases h1 : (n : ℕ) = k + 1
      · exact ⟨some (.inr ()), Fin.ext (by simp [h_loc_22240, localized_indicator_weight_sub_eq, h1])⟩
      · exact ⟨some (.inl (.inr ⟨n - k - 2, by omega⟩)), Fin.ext (by simp [h_loc_22240, localized_indicator_weight_sub_eq]; omega)⟩
  show exists_iterate_close_to_constant F transfer_of_algebraic_independent_images = prime_power_fiber_scaling_finset_sum Finset.univ fun α => u (h_loc_22240 α)
  rw [hcomp h_loc_22240 Finset.univ h_inj_65, h_loc_9993, hL, hcomp Fin.castSucc Finset.univ hcs, h_loc_10884, ← h_loc_14014]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.FinitePlaceMeasure

end
