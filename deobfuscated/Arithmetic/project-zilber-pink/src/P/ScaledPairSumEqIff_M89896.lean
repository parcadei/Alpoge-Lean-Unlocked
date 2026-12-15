module

public import P.ExistsResidueSpecialization_M70545
import P.EvalWeightedHomogeneousScale_M73749
import P.UniformCriterionIffCongruent_M12953
import P.ResiduePolynomialEstimate_M24550

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {I I' J : Finset indexed_three_by_three_matrix} {j : ℕ}

def CMFieldProperties_1.split (h : I ⊆ J) (h' : I' ⊆ J) (ω : CMFieldProperties_1 J j) : CMFieldProperties_1 I j × CMFieldProperties_1 I' j :=
  (ω.exists_residue_specialization h, ω.exists_residue_specialization h')

theorem CMFieldProperties_1.split_injective (h : I ⊆ J) (h' : I' ⊆ J) (blo_104 : J ⊆ I ∪ I') :
    Function.Injective (CMFieldProperties_1.split h h' : CMFieldProperties_1 J j → _) := by
  intro ω ω' e
  simp only [CMFieldProperties_1.split, Prod.mk.injEq] at e
  refine Subtype.ext (funext fun i => funext fun n => ?_)
  rcases mem_union.1 (blo_104 n.2) with hn | hn
  exacts [congrArg (·.1 i ⟨n, hn⟩) e.1, congrArg (·.1 i ⟨n, hn⟩) e.2]

private theorem CMFieldProperties_1.scaled_pair_sum_eq_iff {Y : RelationTerm indexed_three_by_three_matrix} {ω ω' : CMFieldProperties_1 I j} :
    ω.scaled_pair_sum Y = ω'.scaled_pair_sum Y ↔ ∀ i, Y (exists_countable_compatible_extension I (ω.1 i)) (exists_countable_compatible_extension I (ω'.1 i)) := by
  simp only [funext_iff, CMFieldProperties_1.scaled_pair_sum, exists_multiple_of_eigenvalue_mem, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun i => ⟨fun e => (e _).2 (Y.refl' _),
    fun e _ => ⟨Y.trans' (Y.symm' e), Y.trans' e⟩⟩

theorem CMFieldProperties_1.scaled_pair_sum_specialization_eq (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : RelationTerm indexed_three_by_three_matrix} (hY : Y.power_series_evaluation_condition I) (hY' : Y'.power_series_evaluation_condition I')
    (ω ω' : CMFieldProperties_1 J j) :
    ω.scaled_pair_sum (Y ⊓ Y') = ω'.scaled_pair_sum (Y ⊓ Y') ↔
      (ω.exists_residue_specialization h).scaled_pair_sum Y = (ω'.exists_residue_specialization h).scaled_pair_sum Y ∧ (ω.exists_residue_specialization h').scaled_pair_sum Y' = (ω'.exists_residue_specialization h').scaled_pair_sum Y' := by
  rw [← CMFieldProperties_1.specialized_pair_sum_congr h hY, ← CMFieldProperties_1.specialized_pair_sum_congr h' hY']
  simp only [CMFieldProperties_1.scaled_pair_sum_eq_iff, ← forall_and]
  exact forall_congr' fun _ => Setoid.inf_iff_and

private theorem image_card_le_scaled_pair_sum_card (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : RelationTerm indexed_three_by_three_matrix} (hY : Y.power_series_evaluation_condition I)
    (hY' : Y'.power_series_evaluation_condition I') :
    #(univ.image (CMFieldProperties_1.scaled_pair_sum (Y ⊓ Y') : CMFieldProperties_1 J j → AdmissibleSequenceBounds J j)) ≤
      #(univ.image (CMFieldProperties_1.scaled_pair_sum Y : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j)) *
        #(univ.image (CMFieldProperties_1.scaled_pair_sum Y' : CMFieldProperties_1 I' j → AdmissibleSequenceBounds I' j)) := by
  let P := fun ω : CMFieldProperties_1 J j => ((ω.exists_residue_specialization h).scaled_pair_sum Y, (ω.exists_residue_specialization h').scaled_pair_sum Y')
  have hP : Function.FactorsThrough (CMFieldProperties_1.scaled_pair_sum (Y ⊓ Y')) P :=
    fun ⦃_ _⦄ e => (CMFieldProperties_1.scaled_pair_sum_specialization_eq h h' hY hY' _ _).2 (Prod.ext_iff.1 e)
  rw [← card_product]
  refine card_le_card_of_surjOn (Function.extend P (CMFieldProperties_1.scaled_pair_sum (Y ⊓ Y')) fun _ _ => ∅) ?_
  intro x hx
  obtain ⟨ω, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
  exact ⟨P ω, by simp [P], hP.extend_apply _ ω⟩

private theorem scaled_pair_image_card_pos (hj : #I ≤ j) (Y : RelationTerm indexed_three_by_three_matrix) :
    (0 : ℝ) < #(univ.image (CMFieldProperties_1.scaled_pair_sum Y : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j)) := by
  obtain ⟨ω⟩ := CMFieldProperties_1.nonempty_blowup_comparison hj
  exact_mod_cast card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ ω)⟩

theorem relation_term_bound_add (I I' : Finset indexed_three_by_three_matrix) (hd : Disjoint I I') :
    ∃ C : ℝ, ∀ (j : ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y' : RelationTerm indexed_three_by_three_matrix, Y.power_series_evaluation_condition I → Y'.power_series_evaluation_condition I' →
      relation_term_bound (Y ⊓ Y') (I ∪ I') j ≤ relation_term_bound Y I j + relation_term_bound Y' I' j ∧
      relation_term_bound Y I j + relation_term_bound Y' I' j ≤ relation_term_bound (Y ⊓ Y') (I ∪ I') j + C * (j + 1) := by
  obtain ⟨C₁, h₁⟩ := exists_uniform_relation_error I
  obtain ⟨C₂, h₂⟩ := exists_uniform_relation_error I'
  obtain ⟨C₃, h₃⟩ := exists_uniform_relation_error (I ∪ I')
  refine ⟨C₁ + C₂ + C₃, fun j blo_104 Y Y' hY hY' => ?_⟩
  have hI := (card_le_card subset_union_left).trans blo_104
  have hI' := (card_le_card subset_union_right).trans blo_104
  refine ⟨?_, ?_⟩
  · have := image_card_le_scaled_pair_sum_card (j := j) subset_union_left subset_union_right hY hY'
    unfold relation_term_bound
    rw [← Real.log_mul (scaled_pair_image_card_pos hI Y).ne' (scaled_pair_image_card_pos hI' Y').ne']
    exact Real.log_le_log (scaled_pair_image_card_pos blo_104 _) (by exact_mod_cast this)
  · obtain ⟨-, b₁⟩ := abs_le.1 (h₁ Y j hI)
    obtain ⟨-, b₂⟩ := abs_le.1 (h₂ Y' j hI')
    obtain ⟨a₃, -⟩ := abs_le.1 (h₃ (Y ⊓ Y') j blo_104)
    rw [residue_bound_union_inf hd hY hY', mul_add] at a₃
    linarith

private theorem relation_term_bound_eq : relation_term_bound (exists_integral_tuple_of_valuation_bound I) I j = CompatibleLieEmbedding I j := by
  have inj : Function.Injective (CMFieldProperties_1.scaled_pair_sum (exists_integral_tuple_of_valuation_bound I) : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j) := by
    refine fun ω ω' e => Subtype.ext (funext fun i => funext fun n => ?_)
    have e' : (fun n : I => exists_countable_compatible_extension I (ω.1 i) n) = fun n : I => exists_countable_compatible_extension I (ω'.1 i) n :=
      CMFieldProperties_1.scaled_pair_sum_eq_iff.1 e i
    simpa [exists_countable_compatible_extension] using congrFun e' n
  rw [relation_term_bound, CompatibleLieEmbedding, card_image_of_injective _ inj, card_univ]

private theorem relation_term_bound_le_embedding_bound (hj : #I ≤ j) (Y : RelationTerm indexed_three_by_three_matrix) : relation_term_bound Y I j ≤ CompatibleLieEmbedding I j :=
  Real.log_le_log (scaled_pair_image_card_pos hj Y) (by exact_mod_cast card_image_le.trans_eq card_univ)

private theorem card_cast_pos (hj : #I ≤ j) : (0 : ℝ) < Fintype.card (CMFieldProperties_1 I j) := by
  have := CMFieldProperties_1.nonempty_blowup_comparison hj
  exact_mod_cast Fintype.card_pos

private theorem cardinality_le_fiber_product_mul_image : Fintype.card (CMFieldProperties_1 I j) ≤ Fintype.card (HomogeneousAdditionLaw I) ^ 2 ^ j := by
  have := Fintype.card_le_of_injective (fun ω : CMFieldProperties_1 I j => ω.1) Subtype.val_injective
  rwa [Fintype.card_fun, Fintype.card_fin] at this

private theorem card_product_le_scaled_union_card (hd : Disjoint I I') :
    ∃ c : ℕ, ∀ j : ℕ, #(I ∪ I') + 1 ≤ j →
    (Fintype.card (CMFieldProperties_1 I j) * Fintype.card (CMFieldProperties_1 I' j) : ℝ) ≤
      (2 ^ j) ^ c * Fintype.card (CMFieldProperties_1 (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := relation_term_bound_add I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj => ?_⟩
  have blo_104 : #(I ∪ I') ≤ j := by omega
  have hI := (card_le_card subset_union_left).trans blo_104
  have hI' := (card_le_card subset_union_right).trans blo_104
  have key := (hC j blo_104 (exists_integral_tuple_of_valuation_bound I) (exists_integral_tuple_of_valuation_bound I') le_rfl le_rfl).2
  rw [relation_term_bound_eq, relation_term_bound_eq] at key
  have hle := relation_term_bound_le_embedding_bound blo_104 (exists_integral_tuple_of_valuation_bound I ⊓ exists_integral_tuple_of_valuation_bound I')
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have h_mem_803 : C * (j + 1) ≤ ⌈4 * |C|⌉₊ * j * Real.log 2 := by
    have hX : (j + 1 : ℝ) ≤ 4 * (j * Real.log 2) := by nlinarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ j + 1),
      mul_le_mul_of_nonneg_left hX (abs_nonneg C),
      mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * |C|)) (by positivity : (0 : ℝ) ≤ j * Real.log 2)]
  have hW := card_cast_pos blo_104
  rw [← Real.log_le_log_iff (mul_pos (card_cast_pos hI) (card_cast_pos hI')) (by positivity),
    Real.log_mul (card_cast_pos hI).ne' (card_cast_pos hI').ne',
    Real.log_mul (by positivity) hW.ne', Real.log_pow, Real.log_pow]
  unfold CompatibleLieEmbedding at key hle
  linarith

open Classical in
theorem exists_bounded_permutation_pairs (h : I ⊆ J) (h' : I' ⊆ J) (hd : Disjoint I I') (blo_104 : J ⊆ I ∪ I') :
    ∃ C : ℕ, ∀ j : ℕ, #J + 1 ≤ j →
      ∃ (m lo hi : ℕ) (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))),
      0 < lo ∧ m ≤ (2 ^ j) ^ C ∧
      (1 - 1 / 2 ^ j : ℝ) * m * Fintype.card (CMFieldProperties_1 J j) ≤
        lo * (Fintype.card (CMFieldProperties_1 I j) * Fintype.card (CMFieldProperties_1 I' j)) ∧
      (hi : ℝ) * (Fintype.card (CMFieldProperties_1 I j) * Fintype.card (CMFieldProperties_1 I' j)) ≤
        (1 + 1 / 2 ^ j : ℝ) * m * Fintype.card (CMFieldProperties_1 J j) ∧
      ∀ (a : CMFieldProperties_1 I j) (a' : CMFieldProperties_1 I' j),
        #{c | ∃ ω : CMFieldProperties_1 J j, ((g c).1 • ω.exists_residue_specialization h, (g c).2 • ω.exists_residue_specialization h') = (a, a')} ∈
          Set.Icc lo hi := by
  obtain rfl : J = I ∪ I' := Subset.antisymm blo_104 (union_subset h h')
  obtain ⟨c, hc⟩ := card_product_le_scaled_union_card hd
  set D := Fintype.card (HomogeneousAdditionLaw I) * Fintype.card (HomogeneousAdditionLaw I')
  refine ⟨c + D + 5, fun j hj => ?_⟩
  have h_le_8515 : #(I ∪ I') ≤ j := by omega
  have hI := (card_le_card subset_union_left).trans h_le_8515
  have hI' := (card_le_card subset_union_right).trans h_le_8515
  have hW := card_cast_pos h_le_8515
  set N : ℝ := Fintype.card (CMFieldProperties_1 I j) * Fintype.card (CMFieldProperties_1 I' j)
  have hN : 0 < N := mul_pos (card_cast_pos hI) (card_cast_pos hI')
  set p : ℝ := Fintype.card (CMFieldProperties_1 (I ∪ I') j) / N
  have h_loc_6042 : p * N = Fintype.card (CMFieldProperties_1 (I ∪ I') j) := div_mul_cancel₀ _ hN.ne'
  have hp0 : 0 < p := div_pos hW hN
  have hk : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  have hε : (1 : ℝ) / 2 ^ j < 1 :=
    (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have h_loc_9999 : N ≤ (D : ℝ) ^ 2 ^ j := by
    simp only [N]
    exact_mod_cast (Nat.mul_le_mul (cardinality_le_fiber_product_mul_image (I := I) (j := j))
      (cardinality_le_fiber_product_mul_image (I := I') (j := j))).trans_eq (mul_pow _ _ _).symm
  have hp : 1 ≤ ((2 ^ j : ℕ) : ℝ) ^ c * p := by
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]; push_cast; exact hc j (by omega)
  have hm := FiniteFiberBounds.power_cardinality_estimate hk hN h_loc_9999 hp
  push_cast at hm
  obtain ⟨g, hg⟩ := FiniteFiberBounds.transitive_action_count (Equiv.Perm (Fin (2 ^ j)))
    (S := univ.map ⟨CMFieldProperties_1.split h h', CMFieldProperties_1.split_injective h h' blo_104⟩) (p := p) (ε := 1 / 2 ^ j)
    (by rw [card_map, card_univ]; exact h_loc_6042) (by positivity) hε.le
    (m := (2 ^ j) ^ (c + D + 5)) (by push_cast; exact hm)
  set q : ℝ := ((2 ^ j) ^ (c + D + 5) : ℕ) * p with hq
  have tan_101 : 0 < q := mul_pos (by positivity) hp0
  refine ⟨_, ⌈(1 - 1 / 2 ^ j) * q⌉₊, ⌊(1 + 1 / 2 ^ j) * q⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (by linarith) tan_101), le_rfl, ?_, ?_, fun a a' => ?_⟩
  · calc _ = (1 - 1 / 2 ^ j) * q * N := by rw [hq, ← h_loc_6042]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hN.le
  · calc _ ≤ (1 + 1 / 2 ^ j) * q * N :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (by positivity) tan_101.le)) hN.le
      _ = _ := by rw [hq, ← h_loc_6042]; ring
  · simpa [CMFieldProperties_1.split] using hg (a, a')

end Ari_102.FiniteConfigurations
