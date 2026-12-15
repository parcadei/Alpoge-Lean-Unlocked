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

def CMFieldProperties_1.split (h : I ⊆ J) (h' : I' ⊆ J) (ω : CMFieldProperties_1 J j) : CMFieldProperties_1 I j × CMFieldProperties_1 I' j := (ω.exists_residue_specialization h, ω.exists_residue_specialization h')

theorem CMFieldProperties_1.split_injective (h : I ⊆ J) (h' : I' ⊆ J) (blo_104 : J ⊆ I ∪ I') :
    Function.Injective (CMFieldProperties_1.split h h' : CMFieldProperties_1 J j → _) := by
  intro ω ω' e
  refine Subtype.ext (funext fun i => funext fun n => ?_)
  rcases mem_union.1 (blo_104 n.2) with hn | hn
  · exact congrArg (fun η : CMFieldProperties_1 I j × CMFieldProperties_1 I' j => η.1.1 i ⟨n, hn⟩) e
  · exact congrArg (fun η : CMFieldProperties_1 I j × CMFieldProperties_1 I' j => η.2.1 i ⟨n, hn⟩) e

private theorem CMFieldProperties_1.scaled_pair_sum_eq_iff {Y : RelationTerm indexed_three_by_three_matrix} {ω ω' : CMFieldProperties_1 I j} :
    ω.scaled_pair_sum Y = ω'.scaled_pair_sum Y ↔ ∀ i, Y (exists_countable_compatible_extension I (ω.1 i)) (exists_countable_compatible_extension I (ω'.1 i)) := by
  simp only [funext_iff, CMFieldProperties_1.scaled_pair_sum, exists_multiple_of_eigenvalue_mem, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun _ => ⟨fun h => (h _).2 (Y.refl _), fun h _ => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩

theorem CMFieldProperties_1.scaled_pair_sum_specialization_eq (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : RelationTerm indexed_three_by_three_matrix} (hY : Y.power_series_evaluation_condition I) (hY' : Y'.power_series_evaluation_condition I') (ω ω' : CMFieldProperties_1 J j) :
    ω.scaled_pair_sum (Y ⊓ Y') = ω'.scaled_pair_sum (Y ⊓ Y') ↔
      (ω.exists_residue_specialization h).scaled_pair_sum Y = (ω'.exists_residue_specialization h).scaled_pair_sum Y ∧ (ω.exists_residue_specialization h').scaled_pair_sum Y' = (ω'.exists_residue_specialization h').scaled_pair_sum Y' := by
  rw [← CMFieldProperties_1.specialized_pair_sum_congr h hY, ← CMFieldProperties_1.specialized_pair_sum_congr h' hY']
  simp only [CMFieldProperties_1.scaled_pair_sum_eq_iff]
  exact forall_and

private theorem image_card_le_scaled_pair_sum_card (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : RelationTerm indexed_three_by_three_matrix} (hY : Y.power_series_evaluation_condition I) (hY' : Y'.power_series_evaluation_condition I') :
    #(univ.image (CMFieldProperties_1.scaled_pair_sum (Y ⊓ Y') : CMFieldProperties_1 J j → AdmissibleSequenceBounds J j)) ≤
      #(univ.image (CMFieldProperties_1.scaled_pair_sum Y : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j)) *
        #(univ.image (CMFieldProperties_1.scaled_pair_sum Y' : CMFieldProperties_1 I' j → AdmissibleSequenceBounds I' j)) := by
  let pair (ω : CMFieldProperties_1 J j) := ((ω.exists_residue_specialization h).scaled_pair_sum Y, (ω.exists_residue_specialization h').scaled_pair_sum Y')
  have hfac : Function.FactorsThrough (CMFieldProperties_1.scaled_pair_sum (Y ⊓ Y')) pair := fun ω ω' e =>
    (CMFieldProperties_1.scaled_pair_sum_specialization_eq h h' hY hY' ω ω').2 (Prod.ext_iff.1 e)
  rw [← card_product]
  refine card_le_card_of_surjOn (Function.extend pair (CMFieldProperties_1.scaled_pair_sum (Y ⊓ Y')) fun _ _ => ∅) fun z hz => ?_
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hz
  exact ⟨pair ω, mem_coe.2 (mem_product.2 ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩),
    hfac.extend_apply _ ω⟩

private theorem scaled_pair_image_card_pos (hj : #I ≤ j) (Y : RelationTerm indexed_three_by_three_matrix) :
    (0 : ℝ) < #(univ.image (CMFieldProperties_1.scaled_pair_sum Y : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j)) :=
  have := CMFieldProperties_1.nonempty_blowup_comparison hj
  Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _))

theorem relation_term_bound_add (I I' : Finset indexed_three_by_three_matrix) (hd : Disjoint I I') : ∃ C : ℝ, ∀ (j : ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y' : RelationTerm indexed_three_by_three_matrix, Y.power_series_evaluation_condition I → Y'.power_series_evaluation_condition I' →
      relation_term_bound (Y ⊓ Y') (I ∪ I') j ≤ relation_term_bound Y I j + relation_term_bound Y' I' j ∧
      relation_term_bound Y I j + relation_term_bound Y' I' j ≤ relation_term_bound (Y ⊓ Y') (I ∪ I') j + C * (j + 1) := by
  obtain ⟨C, hC⟩ := exists_uniform_relation_error I
  obtain ⟨C', hC'⟩ := exists_uniform_relation_error I'
  obtain ⟨C'', hC''⟩ := exists_uniform_relation_error (I ∪ I')
  refine ⟨C + C' + C'', fun j hj Y Y' hY hY' => ⟨?_, ?_⟩⟩
  · have hI := (card_le_card (subset_union_left (s₂ := I'))).trans hj
    have hI' := (card_le_card (subset_union_right (s₁ := I))).trans hj
    rw [relation_term_bound, relation_term_bound, relation_term_bound, ← Real.log_mul (scaled_pair_image_card_pos hI Y).ne' (scaled_pair_image_card_pos hI' Y').ne', ← Nat.cast_mul]
    exact Real.log_le_log (scaled_pair_image_card_pos hj _)
      (Nat.cast_le.2 (image_card_le_scaled_pair_sum_card subset_union_left subset_union_right hY hY'))
  · have h₁ := (abs_le.1 (hC Y j ((card_le_card subset_union_left).trans hj))).2
    have h₂ := (abs_le.1 (hC' Y' j ((card_le_card subset_union_right).trans hj))).2
    have h₃ := (abs_le.1 (hC'' (Y ⊓ Y') j hj)).1
    rw [residue_bound_union_inf hd hY hY'] at h₃
    linarith

private theorem relation_term_bound_eq : relation_term_bound (exists_integral_tuple_of_valuation_bound I) I j = CompatibleLieEmbedding I j := by
  have hinj : Function.Injective (CMFieldProperties_1.scaled_pair_sum (exists_integral_tuple_of_valuation_bound I) : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => by
      simpa [exists_countable_compatible_extension] using coefficient_order_condition.invariant_pair_approximation_iff.1 (CMFieldProperties_1.scaled_pair_sum_eq_iff.1 e i) n n.2
  rw [relation_term_bound, card_image_of_injective _ hinj, card_univ, CompatibleLieEmbedding]

private theorem relation_term_bound_le_embedding_bound (hj : #I ≤ j) (Y : RelationTerm indexed_three_by_three_matrix) : relation_term_bound Y I j ≤ CompatibleLieEmbedding I j :=
  Real.log_le_log (scaled_pair_image_card_pos hj Y) (Nat.cast_le.2 card_image_le)

private theorem card_cast_pos (hj : #I ≤ j) : (0 : ℝ) < Fintype.card (CMFieldProperties_1 I j) :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 (CMFieldProperties_1.nonempty_blowup_comparison hj))

private theorem cardinality_le_fiber_product_mul_image : Fintype.card (CMFieldProperties_1 I j) ≤ Fintype.card (HomogeneousAdditionLaw I) ^ 2 ^ j := by
  have := Fintype.card_le_of_injective (fun ω : CMFieldProperties_1 I j => ω.1) Subtype.val_injective
  rwa [Fintype.card_fun, Fintype.card_fin] at this

private theorem card_product_le_scaled_union_card (hd : Disjoint I I') : ∃ c : ℕ, ∀ j : ℕ, #(I ∪ I') + 1 ≤ j →
    (Fintype.card (CMFieldProperties_1 I j) * Fintype.card (CMFieldProperties_1 I' j) : ℝ) ≤ (2 ^ j) ^ c * Fintype.card (CMFieldProperties_1 (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := relation_term_bound_add I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj => ?_⟩
  have blo_104 : #(I ∪ I') ≤ j := by omega
  have hI := card_cast_pos ((card_le_card subset_union_left).trans blo_104)
  have hI' := card_cast_pos ((card_le_card subset_union_right).trans blo_104)
  have h := (hC j blo_104 (exists_integral_tuple_of_valuation_bound I) (exists_integral_tuple_of_valuation_bound I') le_rfl le_rfl).2
  rw [relation_term_bound_eq, relation_term_bound_eq] at h
  have hconst : C * (j + 1) ≤ ⌈4 * |C|⌉₊ * (j * Real.log 2) := by
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
    have exh_100 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc C * (j + 1) ≤ |C| * (j + j) := by gcongr; exact le_abs_self C
      _ = 4 * |C| * (j * (1 / 2)) := by ring
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  rw [← Real.log_le_log_iff (mul_pos hI hI') (mul_pos (by positivity) (card_cast_pos blo_104)),
    Real.log_mul hI.ne' hI'.ne', Real.log_mul (by positivity) (card_cast_pos blo_104).ne', Real.log_pow, Real.log_pow]
  exact h.trans ((add_le_add (relation_term_bound_le_embedding_bound blo_104 _) hconst).trans_eq (add_comm _ _))

open Classical in
theorem exists_bounded_permutation_pairs (h : I ⊆ J) (h' : I' ⊆ J) (hd : Disjoint I I') (blo_104 : J ⊆ I ∪ I') :
    ∃ C : ℕ, ∀ j : ℕ, #J + 1 ≤ j → ∃ (m lo hi : ℕ) (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))),
      0 < lo ∧ m ≤ (2 ^ j) ^ C ∧
      (1 - 1 / 2 ^ j : ℝ) * m * Fintype.card (CMFieldProperties_1 J j) ≤
        lo * (Fintype.card (CMFieldProperties_1 I j) * Fintype.card (CMFieldProperties_1 I' j)) ∧
      (hi : ℝ) * (Fintype.card (CMFieldProperties_1 I j) * Fintype.card (CMFieldProperties_1 I' j)) ≤
        (1 + 1 / 2 ^ j : ℝ) * m * Fintype.card (CMFieldProperties_1 J j) ∧
      ∀ (a : CMFieldProperties_1 I j) (a' : CMFieldProperties_1 I' j),
        #{c | ∃ ω : CMFieldProperties_1 J j, ((g c).1 • ω.exists_residue_specialization h, (g c).2 • ω.exists_residue_specialization h') = (a, a')} ∈ Set.Icc lo hi := by
  obtain rfl : J = I ∪ I' := blo_104.antisymm (union_subset h h')
  obtain ⟨c, hc⟩ := card_product_le_scaled_union_card hd
  let D := Fintype.card (HomogeneousAdditionLaw I) * Fintype.card (HomogeneousAdditionLaw I')
  refine ⟨c + D + 5, fun j hj => ?_⟩
  have h_le_8515 : #(I ∪ I') ≤ j := by omega
  have hk : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  set N : ℝ := Fintype.card (CMFieldProperties_1 I j) * Fintype.card (CMFieldProperties_1 I' j) with hN
  have lie_103 : 0 < N :=
    mul_pos (card_cast_pos ((card_le_card h).trans h_le_8515)) (card_cast_pos ((card_le_card h').trans h_le_8515))
  have h_loc_9999 : N ≤ (D : ℝ) ^ 2 ^ j := by
    rw [hN, Nat.cast_mul, mul_pow]
    exact_mod_cast Nat.mul_le_mul cardinality_le_fiber_product_mul_image cardinality_le_fiber_product_mul_image
  let p : ℝ := Fintype.card (CMFieldProperties_1 (I ∪ I') j) / N
  have hp0 : 0 < p := div_pos (card_cast_pos h_le_8515) lie_103
  have h_loc_6042 : p * N = Fintype.card (CMFieldProperties_1 (I ∪ I') j) := div_mul_cancel₀ _ lie_103.ne'
  have h_loc_23040 : 1 ≤ ((2 ^ j : ℕ) : ℝ) ^ c * p := by
    rw [← mul_div_assoc, one_le_div lie_103, Nat.cast_pow, Nat.cast_two]
    exact hc j hj
  have hε : (0 : ℝ) < 1 / 2 ^ j := by positivity
  have hε' : (1 / 2 ^ j : ℝ) < 1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have hm := FiniteFiberBounds.power_cardinality_estimate hk lie_103 h_loc_9999 h_loc_23040
  set m := (2 ^ j) ^ (c + D + 5)
  have hm0 : (0 : ℝ) < m := by positivity
  rw [Nat.cast_pow 2 j, Nat.cast_two] at hm
  obtain ⟨g, hg⟩ := FiniteFiberBounds.transitive_action_count (Equiv.Perm (Fin (2 ^ j)))
    (S := univ.map ⟨CMFieldProperties_1.split h h', CMFieldProperties_1.split_injective h h' blo_104⟩) (p := p) (by rw [card_map, card_univ, h_loc_6042])
    hε hε'.le hm
  refine ⟨m, ⌈(1 - 1 / 2 ^ j) * (m * p)⌉₊, ⌊(1 + 1 / 2 ^ j) * (m * p)⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (sub_pos.2 hε') (mul_pos hm0 hp0)), le_rfl, ?_, ?_, fun a a' => ?_⟩
  · rw [← h_loc_6042, ← mul_assoc _ p, mul_assoc _ (m : ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) lie_103.le
  · rw [← h_loc_6042, ← mul_assoc _ p, mul_assoc _ (m : ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) lie_103.le
  · convert hg (a, a') using 4
    simp [CMFieldProperties_1.split]

end Ari_102.FiniteConfigurations
