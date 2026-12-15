module

public import P.ExistsColumnChoiceForDetProduct_M70893

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.FiniteCardinalityIdentities

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

theorem exists_disjoint_configurations (q : ℕ) (hq : 0 < q) : ∀ (n : ℕ) (I : Finset prime_measure_index),
    ∃ J : Fin n → Finset prime_measure_index, (∀ i, Disjoint I (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧
      ∀ i, Fintype.card (finite_configuration_1 (J i)) = q
  | 0, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, I => by
    obtain ⟨J₀, hJ₀, hc₀⟩ := exists_disjoint_configuration_card I hq
    obtain ⟨J, blo_104, hd, hc⟩ := exists_disjoint_configurations q hq n (I ∪ J₀)
    refine ⟨Fin.cons (α := fun _ => Finset prime_measure_index) J₀ J, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hJ₀
      · simpa using (Finset.disjoint_union_left.1 (blo_104 i)).1
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa using (Finset.disjoint_union_left.1 (blo_104 j)).2
      | succ i =>
        induction j using Fin.cases with
        | zero => simpa using ((Finset.disjoint_union_left.1 (blo_104 i)).2).symm
        | succ j => simpa using hd i j (fun h => hij (by rw [h]))
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hc₀
      · simpa using hc i

theorem card_configuration_eq_prod (J : Finset prime_measure_index) : Fintype.card (finite_configuration_1 J) = ∏ n ∈ J, SizedAtLeastTwo.size n := by
  rw [Fintype.card_pi, ← Finset.prod_coe_sort J]
  simp

def encode_finite_configuration {Γ : Type} [Fintype Γ] (J : Finset prime_measure_index) (h : Fintype.card (finite_configuration_1 J) = Fintype.card Γ) :
    characteristic_locus → Γ :=
  fun ω => Fintype.equivOfCardEq h (fin_110 J ω)

theorem restriction_eq_iff {Γ : Type} [Fintype Γ] (J : Finset prime_measure_index)
    (h : Fintype.card (finite_configuration_1 J) = Fintype.card Γ) (ω ω' : characteristic_locus) :
    encode_finite_configuration J h ω = encode_finite_configuration J h ω' ↔ ∀ n ∈ J, ω n = ω' n := by
  unfold encode_finite_configuration
  rw [(Fintype.equivOfCardEq h).injective.eq_iff]
  constructor
  · intro e n hn
    exact congrFun e ⟨n, hn⟩
  · intro e
    funext n
    exact e n n.2

theorem joint_observation_eq_iff {Γ Δ : Type} {E : characteristic_locus → Γ} {F : characteristic_locus → Δ} {J K : Finset prime_measure_index}
    (hE : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) (hF : ∀ ω ω', F ω = F ω' ↔ ∀ n ∈ K, ω n = ω' n)
    (ω ω' : characteristic_locus) : exi_114 E F ω = exi_114 E F ω' ↔ ∀ n ∈ J ∪ K, ω n = ω' n := by
  simp only [exi_114, Prod.mk.injEq, hE, hF, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2⟩ n (hn | hn)
    exacts [h1 n hn, h2 n hn]
  · intro H
    exact ⟨fun n hn => H n (Or.inl hn), fun n hn => H n (Or.inr hn)⟩

theorem family_eq_iff_eq_on_biunion {κ Γ : Type} [Fintype κ] {E : κ → characteristic_locus → Γ} {J : κ → Finset prime_measure_index}
    (h : ∀ k ω ω', E k ω = E k ω' ↔ ∀ n ∈ J k, ω n = ω' n) (ω ω' : characteristic_locus) :
    (fun k => E k ω) = (fun k => E k ω') ↔ ∀ n ∈ Finset.univ.biUnion J, ω n = ω' n := by
  rw [funext_iff]
  simp only [h, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro H n ⟨k, hk⟩
    exact H k n hk
  · intro H k n hk
    exact H n ⟨k, hk⟩

theorem coordinate_partition_of_eq_iff {Γ : Type} {E : characteristic_locus → Γ} {J : Finset prime_measure_index}
    (h : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) : (FilteredNilpotentGenerators.extract_weighted_indices J).Is E := by
  rw [is_iff_ker_eq]
  refine Setoid.ext fun ω ω' => ?_
  rw [Setoid.ker_def, h]
  show _ ↔ Setoid.ker (fun (ω : characteristic_locus) (n : J) => ω n) ω ω'
  rw [Setoid.ker_def, funext_iff, Subtype.forall]

theorem depends_on_of_eq_iff {Γ : Type} {E : characteristic_locus → Γ} {J : Finset prime_measure_index}
    (h : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) : DependsOn E (J : Set prime_measure_index) :=
  fun ω ω' h' => (h ω ω').2 fun n hn => h' n (Finset.mem_coe.2 hn)

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.FiniteCardinalityIdentities

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels ExtendedRiemannHypothesis_1.DiscreteScaleBounds.FiniteCardinalityIdentities

theorem filtered_generator_sum_bound {r : ℕ} {ν Θ Γ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ] [Nonempty Θ]
    [Fintype Γ] [Nonempty Γ] (I : Finset prime_measure_index) :
    ∃ (X : Fin (r + 1) × ν → characteristic_locus → Γ) (T : characteristic_locus → Θ) (B : Fin (r + 1) → FilteredNilpotentGenerators) (J : Finset prime_measure_index),
      Disjoint I J ∧ DependsOn (exi_114 (fun o x => X x o) T) (J : Set prime_measure_index) ∧
      siegel_uniformization_1 (exi_114 (fun o x => X x o) T) ∧ (∀ l, (B l).I ⊆ J) ∧
      (∀ l, (B l).Is (exi_114 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o)) ∧
      ∀ l, (B l).filtered_generator_condition fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o := by
  classical
  obtain ⟨normalized_witness_ratio_conditions, h_le_1328, h_loc_6340⟩ := exists_disjoint_configuration_card I (Fintype.card_pos (α := Θ))
  obtain ⟨period_pairing_condition_1, h_mem_1851, h_loc_10630, hcF⟩ := exists_disjoint_configurations (Fintype.card Γ) Fintype.card_pos
    (Fintype.card (Fin (r + 1) × ν)) (I ∪ normalized_witness_ratio_conditions)
  obtain ⟨e⟩ : Nonempty (Fin (r + 1) × ν ≃ Fin (Fintype.card (Fin (r + 1) × ν))) :=
    ⟨Fintype.equivFin _⟩
  set ExtendedLieSubalgebraData : Fin (r + 1) × ν → Finset prime_measure_index := fun x => period_pairing_condition_1 (e x) with hJx
  have hcx : ∀ x, Fintype.card (finite_configuration_1 (ExtendedLieSubalgebraData x)) = Fintype.card Γ := fun x => hcF (e x)
  have h_loc_6446 : ∀ x, Disjoint normalized_witness_ratio_conditions (ExtendedLieSubalgebraData x) := fun x => (Finset.disjoint_union_left.1 (h_mem_1851 (e x))).2
  have hxI : ∀ x, Disjoint I (ExtendedLieSubalgebraData x) := fun x => (Finset.disjoint_union_left.1 (h_mem_1851 (e x))).1
  have hxx : ∀ x y, x ≠ y → Disjoint (ExtendedLieSubalgebraData x) (ExtendedLieSubalgebraData y) := fun x y h => h_loc_10630 _ _ (e.injective.ne h)
  let T : characteristic_locus → Θ := encode_finite_configuration normalized_witness_ratio_conditions h_loc_6340
  let X : Fin (r + 1) × ν → characteristic_locus → Γ := fun x => encode_finite_configuration (ExtendedLieSubalgebraData x) (hcx x)
  have hT : ∀ ω ω', T ω = T ω' ↔ ∀ n ∈ normalized_witness_ratio_conditions, ω n = ω' n := restriction_eq_iff normalized_witness_ratio_conditions h_loc_6340
  have hX : ∀ x ω ω', X x ω = X x ω' ↔ ∀ n ∈ ExtendedLieSubalgebraData x, ω n = ω' n := fun x => restriction_eq_iff _ _
  have hP := joint_observation_eq_iff (family_eq_iff_eq_on_biunion hX) hT
  have hlo_148 : ((Finset.univ : Finset (Fin (r + 1) × ν)) : Set (Fin (r + 1) × ν)).PairwiseDisjoint ExtendedLieSubalgebraData :=
    fun x _ y _ h => hxx x y h
  have hdU : Disjoint (Finset.univ.biUnion ExtendedLieSubalgebraData) normalized_witness_ratio_conditions :=
    (Finset.disjoint_biUnion_left _ _ _).2 fun x _ => (h_loc_6446 x).symm
  refine ⟨X, T, fun l => FilteredNilpotentGenerators.extract_weighted_indices (normalized_witness_ratio_conditions ∪ (Finset.univ : Finset {x : Fin (r + 1) × ν // x.1 < l}).biUnion
    fun x => ExtendedLieSubalgebraData x.1), Finset.univ.biUnion ExtendedLieSubalgebraData ∪ normalized_witness_ratio_conditions, ?_, depends_on_of_eq_iff hP, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_union_right.2 ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun x _ => hxI x, h_le_1328⟩
  · refine siegel_uniformization_of_card_eq (coordinate_partition_of_eq_iff hP) ?_
    calc Fintype.card (finite_configuration_1 (Finset.univ.biUnion ExtendedLieSubalgebraData ∪ normalized_witness_ratio_conditions))
        = (∏ x, ∏ n ∈ ExtendedLieSubalgebraData x, SizedAtLeastTwo.size n) * ∏ n ∈ normalized_witness_ratio_conditions, SizedAtLeastTwo.size n := by
          rw [card_configuration_eq_prod, Finset.prod_union hdU, Finset.prod_biUnion hlo_148]
      _ = (∏ _x : Fin (r + 1) × ν, Fintype.card Γ) * Fintype.card Θ := by
          simp only [← card_configuration_eq_prod, hcx, h_loc_6340]
      _ = Fintype.card ((Fin (r + 1) × ν → Γ) × Θ) := by
          rw [Fintype.card_prod, Fintype.card_fun, Finset.prod_const, Finset.card_univ]
  · intro l
    refine Finset.union_subset Finset.subset_union_right ?_
    refine Finset.biUnion_subset.2 fun x _ => ?_
    exact (Finset.subset_biUnion_of_mem ExtendedLieSubalgebraData (Finset.mem_univ x.1)).trans Finset.subset_union_left
  · intro l
    exact coordinate_partition_of_eq_iff (joint_observation_eq_iff hT (family_eq_iff_eq_on_biunion fun x => hX x.1))
  · intro l
    refine extracted_indices_satisfy_generator_condition (J := (Finset.univ : Finset {x : Fin (r + 1) × ν // l ≤ x.1}).biUnion
      fun x => ExtendedLieSubalgebraData x.1) ?_ (depends_on_of_eq_iff (family_eq_iff_eq_on_biunion fun x => hX x.1))
    refine Finset.disjoint_union_left.2 ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun y _ => h_loc_6446 y.1, ?_⟩
    refine (Finset.disjoint_biUnion_left _ _ _).2 fun x _ => (Finset.disjoint_biUnion_right _ _ _).2 fun y _ => ?_
    refine hxx _ _ fun h => ?_
    have hx := x.2
    rw [h] at hx
    exact absurd y.2 (not_le.2 hx)

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
