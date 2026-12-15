module

public import P.ExistsLipschitzRemainder_M12605

import P.UniformCriterionIffCongruent_M12953

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis

variable {Γ Δ Θ : Type}

namespace FiniteMeasureModels

theorem is_iff_ker_eq {J : Finset prime_measure_index} {E : characteristic_locus → Γ} :
    (FilteredNilpotentGenerators.extract_weighted_indices J).Is E ↔ Setoid.ker E = exists_integral_tuple_of_valuation_bound J := Iff.rfl

theorem depends_on_of_finite_support {J : Finset prime_measure_index} {E : characteristic_locus → Γ} (h : (FilteredNilpotentGenerators.extract_weighted_indices J).Is E) : DependsOn E
    (J : Set prime_measure_index) := by
  intro x y hxy
  have exists_det_difference_representation : (exists_integral_tuple_of_valuation_bound J) x y := funext fun n : J => hxy n n.2
  rwa [← is_iff_ker_eq.mp h] at exists_det_difference_representation

theorem siegel_uniformization_of_card_eq [Fintype Γ] {J : Finset prime_measure_index} {E : characteristic_locus → Γ} (h : (FilteredNilpotentGenerators.extract_weighted_indices J).Is E)
    (card : Fintype.card (finite_configuration_1 J) = Fintype.card Γ) : siegel_uniformization_1 E := by
  let f : finite_configuration_1 J → Γ := fun x => E (exists_countable_compatible_extension J x)
  have hf : Function.Injective f := fun x y hxy => by
    have h_loc_20356 : fin_110 J (exists_countable_compatible_extension J x) = fin_110 J (exists_countable_compatible_extension J y) := (is_iff_ker_eq.mp h ▸ hxy : exists_integral_tuple_of_valuation_bound J _ _)
    rwa [projection_extension, projection_extension] at h_loc_20356
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, card⟩)
  have h_loc_5482 : E = fun ω => e (fin_110 J ω) := funext fun ω => (apply_extension_projection (depends_on_of_finite_support h) ω).symm
  exact h_loc_5482 ▸ siegel_uniformization_comp_equiv (finite_projection_uniformization J) e

theorem singleton_configuration_card {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : Fintype.card (finite_configuration_1 {sum_sq_norm_inner_matrix_mul_vec_eq q l}) = q := by
  simp; exact Nat.sub_add_cancel hq

theorem exists_disjoint_configuration_card (I : Finset prime_measure_index) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset prime_measure_index, Disjoint I J ∧ Fintype.card (finite_configuration_1 J) = q := by
  rcases Nat.lt_or_ge q 2 with h | h
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp; omega⟩
  · exact ⟨{sum_sq_norm_inner_matrix_mul_vec_eq q ((I.image Prod.snd).sup id + 1)}, Finset.disjoint_singleton_right.mpr fun hmem =>
      Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.snd hmem)),
      singleton_configuration_card h _⟩

end FiniteMeasureModels

theorem finsupp_dual_coordinate_relation (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset prime_measure_index) :
    ∃ (E : characteristic_locus → Γ) (J : Finset prime_measure_index), Disjoint I J ∧ siegel_uniformization_1 E ∧ (FilteredNilpotentGenerators.extract_weighted_indices J).Is E := by
  obtain ⟨J, hIJ, hcard⟩ := FiniteMeasureModels.exists_disjoint_configuration_card I (Fintype.card_pos (α := Γ))
  let e : FiniteMeasureModels.finite_configuration_1 J ≃ Γ := Fintype.equivOfCardEq hcard
  have his : (FilteredNilpotentGenerators.extract_weighted_indices J).Is fun ω => e (fin_110 J ω) :=
    FiniteMeasureModels.is_iff_ker_eq.mpr (by ext x y; exact e.injective.eq_iff)
  exact ⟨_, J, hIJ, FiniteMeasureModels.siegel_uniformization_of_card_eq his hcard, his⟩

theorem exists_independent_subset_rank_bound (Γ : Type) [Fintype Γ] [Nonempty Γ] {Z : characteristic_locus → Δ} (h : Loc Z) :
    ∃ E : characteristic_locus → Γ, siegel_uniformization_1 E ∧ Indep E Z := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨E, J, hIJ, hunif, his⟩ := finsupp_dual_coordinate_relation Γ I
  exact ⟨E, hunif, indep_of_disjoint_supports (FiniteMeasureModels.depends_on_of_finite_support his) hI hIJ.symm⟩

namespace FiniteMeasureModels

theorem measure_and_comm {X : Type} [Fintype X]
    (p q : X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    complex_function_condition_2.thi_100 (fun x : {x // p x} => q x) * complex_function_condition_2.thi_100 p = complex_function_condition_2.thi_100 fun x => q x ∧ p x := by
  classical
  have hpos := (Fintype.card_pos (α := { x // p x })).ne'
  unfold complex_function_condition_2.thi_100
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
    Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter p q).trans
      (Equiv.subtypeEquivRight fun _ => and_comm))]
  field_simp

private theorem compatible_extension_property {Z : characteristic_locus → Δ} {I : Finset prime_measure_index} (h : DependsOn Z (I : Set prime_measure_index))
    (P : Δ → Prop) :
    thi_100 (fun ω => P (Z ω)) = complex_function_condition_2.thi_100 fun x : finite_configuration_1 I => P (Z (exists_countable_compatible_extension I x)) := by
  rw [event_weight_eq_finite_weight fun ω ω' hh => congrArg P (h hh)]; unfold finite_event_weight; congr 1

private theorem ker_restrict_iff {p : prime_measure_index → Prop} {ω ω' : characteristic_locus} :
    Setoid.ker (fun (ω : characteristic_locus) (n : {n // p n}) => ω n) ω ω' ↔ ∀ n, p n → ω n = ω' n :=
  Setoid.ker_def.trans (funext_iff.trans ⟨fun h n hn => h ⟨n, hn⟩, fun h n => h n n.2⟩)

theorem exists_exceptional_set_of_average_bound {Z' : characteristic_locus → Δ} {E : characteristic_locus → Θ} (h' : Loc Z') (hE : Loc E) (I : Finset prime_measure_index) :
    ∃ (φ : Set.range E → characteristic_locus → Δ) (J : Finset prime_measure_index), Disjoint I J ∧
        (∀ e, DependsOn (φ e) (J : Set prime_measure_index)) ∧
      ∀ e z, thi_100 (fun ω => φ e ω = z) * thi_100 (fun ω => E ω = e) = thi_100 fun ω => Z' ω = z ∧ E ω = e := by
  classical
  have : Fintype (Set.range E) := (Loc.finite_range_of_map_mem_finset hE).fintype
  obtain ⟨K, hK⟩ := Loc.exi_114 h' hE
  have h_loc_3842 : DependsOn E (K : Set prime_measure_index) := fun _ _ h => congrArg Prod.snd (hK h)
  have _ : ∀ e : Set.range E, Nonempty {x : finite_configuration_1 K // E (exists_countable_compatible_extension K x) = e} :=
    fun ⟨_, ω, he⟩ => ⟨⟨fin_110 K ω, (apply_extension_projection h_loc_3842 ω).trans he⟩⟩
  obtain ⟨T, J, hIJ, hT, h_loc_17646⟩ := finsupp_dual_coordinate_relation
    ((e : Set.range E) → {x : finite_configuration_1 K // E (exists_countable_compatible_extension K x) = e}) I
  refine ⟨fun e ω => Z' (exists_countable_compatible_extension K (T ω e).1), J, hIJ, fun e ω ω' h => congrArg
    (fun t => Z' (exists_countable_compatible_extension K (t e).1)) (depends_on_of_finite_support h_loc_17646 h), fun e z => ?_⟩
  rw [uniform_event_pullback_eq (((joint_iff_marginals_and_independence (E := fun α ω => T ω α)).1 hT).1 e)
      (fun x => Z' (exists_countable_compatible_extension K x.1) = z),
    compatible_extension_property h_loc_3842 (· = e.1), compatible_extension_property (Z := exi_114 Z' E) hK (fun c => c.1 = z ∧ c.2 = e.1)]
  convert measure_and_comm (fun x => E (exists_countable_compatible_extension K x) = e.1) (fun x => Z' (exists_countable_compatible_extension K x) = z) using 2

end FiniteMeasureModels

theorem characteristic_locus_compatibility_1.exists_disjoint_reindexing {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {E : characteristic_locus → Θ} (h : characteristic_locus_compatibility_1 Z Z' E)
    (hE : observable_relation E Z)
    {I : Finset prime_measure_index} (hI : DependsOn Z (I : Set prime_measure_index)) : ∃ (g : residue_coordinate_space) (I₁ : Finset prime_measure_index),
        Disjoint I I₁ ∧
      prime_power_lift_condition_reindex g Z = Z ∧ observable_relation (prime_power_lift_condition_reindex g Z') (exi_114 E (fin_110 I₁)) := by
  obtain ⟨int_109, hZ', hle_121, h_exists_120⟩ := h
  obtain ⟨φ, J, hIJ, h_loc_4491, hφ⟩ := FiniteMeasureModels.exists_exceptional_set_of_average_bound hZ' hle_121 I
  let Y : characteristic_locus → Δ := fun ω => φ ⟨E ω, ω, rfl⟩ ω
  have hY : observable_relation Y (exi_114 E (fin_110 J)) := fun ω ω' h => by
    have he : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst h)
    exact (congrArg (φ · ω) he).trans (h_loc_4491 _ fun n hn => congrFun (congrArg Prod.snd h) ⟨n, hn⟩)
  suffices h_loc_11455 : residue_families_compatible (exi_114 Z Z') (exi_114 Z Y) by
    obtain ⟨g, hg, hg'⟩ := FiniteMeasureModels.weight_three_modular_form_comparison (Loc.exi_114 int_109 hZ')
      (Loc.exi_114 int_109 (Loc.smooth_curve_pair_function (Loc.exi_114 hle_121 (FiniteMeasureModels.loc_finite_coordinate_projection J)) hY)) h_loc_11455
    exact ⟨g, J, hIJ, hg, hg' ▸ hY⟩
  rintro ⟨a, z⟩
  obtain ⟨h_loc_16306, rfl⟩ | ha := em (∃ ω, Z ω = a)
  swap
  · rw [FiniteMeasureModels.measure_eq_zero_of_forall_not fun ω h => ha ⟨ω, congrArg Prod.fst h⟩,
      FiniteMeasureModels.measure_eq_zero_of_forall_not fun ω h => ha ⟨ω, congrArg Prod.fst h⟩]
  set e : Set.range E := ⟨E h_loc_16306, h_loc_16306, rfl⟩
  have h_diff_28 : ∀ ω, Z ω = Z h_loc_16306 → Y ω = φ e ω :=
    fun ω h => congrArg (φ · ω) (Subtype.ext (hE ω h_loc_16306 h) : (⟨E ω, ω, rfl⟩ : Set.range E) = e)
  have hleft : (thi_100 fun ω => exi_114 Z Z' ω = (Z h_loc_16306, z)) =
      thi_100 fun ω => Z ω = Z h_loc_16306 ∧ Z' ω = z ∧ E ω = E h_loc_16306 := FiniteMeasureModels.frame_matrix_congr fun ω =>
    ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h, hE ω h_loc_16306 (congrArg Prod.fst h)⟩,
      fun h => Prod.ext h.1 h.2.1⟩
  have hright : (thi_100 fun ω => exi_114 Z Y ω = (Z h_loc_16306, z)) =
      (thi_100 fun ω => Z ω = Z h_loc_16306) * thi_100 fun ω => φ e ω = z := by
    rw [← FiniteMeasureModels.independent_intersection_product (A := fun ω => Z ω = Z h_loc_16306)
      (fun ω ω' h => congrArg (· = Z h_loc_16306) (hI h)) (fun ω ω' h => congrArg (· = z) (h_loc_4491 _ h)) hIJ]
    exact FiniteMeasureModels.frame_matrix_congr fun ω => ⟨fun h => ⟨congrArg Prod.fst h,
      (h_diff_28 ω (congrArg Prod.fst h)).symm.trans (congrArg Prod.snd h)⟩,
        fun h => Prod.ext h.1 ((h_diff_28 ω h.1).trans h.2)⟩
  have h_loc_11651 : (thi_100 fun ω => Z ω = Z h_loc_16306) = thi_100 fun ω => Z ω = Z h_loc_16306 ∧ E ω = E h_loc_16306 :=
    FiniteMeasureModels.frame_matrix_congr fun ω => ⟨fun h => ⟨h, hE ω h_loc_16306 h⟩, And.left⟩
  rw [hleft, hright, h_loc_11651]
  refine mul_right_cancel₀ (?_ : 0 < thi_100 fun ω => E ω = E h_loc_16306).ne' ?_
  · exact FiniteMeasureModels.realization_order_pos (Loc.comp hle_121 (· = E h_loc_16306)) rfl
  rw [h_exists_120, ← hφ e z, mul_assoc]

namespace FiniteMeasureModels

theorem moved_realization {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} (h : B.Is Z) (g : residue_coordinate_space) : (B.move g).Is (prime_power_lift_condition_reindex g Z) :=
  (ker_reindex_eq_move g Z).trans (congrArg _ h)

theorem filtered_generator_condition_move {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} (h : B.filtered_generator_condition_1 Z) (g : residue_coordinate_space) : (B.move g).filtered_generator_condition_1 (prime_power_lift_condition_reindex g Z) :=
  ((RelationTerm.move_le_move_iff g.1).2 h).trans_eq (ker_reindex_eq_move g Z).symm

theorem filtered_generator_move {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} (h : B.filtered_generator_condition Z) (g : residue_coordinate_space) :
    (B.move g).filtered_generator_condition (prime_power_lift_condition_reindex g Z) :=
  ⟨Loc.prime_power_lift_condition_reindex h.1 g, ((RelationTerm.move_le_move_iff g.1).2 h.2).trans_eq (ker_reindex_eq_move g Z).symm⟩

theorem move_inverse_eq_indices (B : FilteredNilpotentGenerators) : B.move B.g⁻¹ = FilteredNilpotentGenerators.extract_weighted_indices B.I :=
  congrArg (fun g => (⟨g, B.I⟩ : FilteredNilpotentGenerators)) (inv_mul_cancel B.g)

theorem extracted_indices_satisfy_generator_condition {I J : Finset prime_measure_index} (hd : Disjoint I J) {Z : characteristic_locus → Γ}
    (h : DependsOn Z (J : Set prime_measure_index)) :
    (FilteredNilpotentGenerators.extract_weighted_indices I).filtered_generator_condition Z :=
  ⟨⟨J, h⟩, fun {_ _} h' => Setoid.ker_def.2 (h fun n hn =>
    ker_restrict_iff.1 h' n (Finset.disjoint_right.1 hd hn))⟩

theorem integral_tuple_inf_union {I J : Finset prime_measure_index} (hd : Disjoint I J) : exists_common_exceptional_integer I = exists_integral_tuple_of_valuation_bound J ⊓ exists_common_exceptional_integer (I ∪ J) := by
  ext ω ω'
  unfold exists_common_exceptional_integer exists_integral_tuple_of_valuation_bound
  rw [Setoid.inf_iff_and, ker_restrict_iff, ker_restrict_iff, ker_restrict_iff]
  refine ⟨fun h => ⟨fun n hn => h n (Finset.disjoint_right.1 hd hn),
    fun n hn => h n fun hI => hn (Finset.mem_union_left J hI)⟩, fun ⟨blo_104, hIJ'⟩ n hn => ?_⟩
  exact if h_mem_733 : n ∈ J then blo_104 n h_mem_733 else hIJ' n (Finset.notMem_union.2 ⟨hn, h_mem_733⟩)

private theorem nonempty_of_observable {Γ : Type} (Z : characteristic_locus → Γ) : Nonempty Γ :=
  ⟨Z fun n => ⟨0, lt_of_lt_of_le two_pos (SizedAtLeastTwo.two_le n)⟩⟩

private theorem unimodular_lift_house_bound {g : Equiv.Perm characteristic_locus} {K : Finset prime_measure_index} (hg : Renaming g K) :
    RelationTerm.move g (exists_common_exceptional_integer K) = exists_common_exceptional_integer K := by
  have e ω : exists_common_exceptional_integer K ω (g.symm ω) := by simpa using hg.1 (g.symm ω)
  exact Setoid.ext fun ω ω' => ⟨fun h => ((e ω).trans h).trans ((exists_common_exceptional_integer K).symm' (e ω')),
    fun h => ((exists_common_exceptional_integer K).symm' (e ω)).trans (h.trans (e ω'))⟩

private theorem generators_reindex_inv {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} (h : B.Is Z) : (FilteredNilpotentGenerators.extract_weighted_indices B.I).Is
    (prime_power_lift_condition_reindex B.g⁻¹ Z) := by
  simpa [move_inverse_eq_indices] using moved_realization h B.g⁻¹

theorem exists_residue_reindex [Fintype Γ] {I J : Finset prime_measure_index} (hd : Disjoint I J) {X Y : characteristic_locus → Γ}
    (hX : (FilteredNilpotentGenerators.extract_weighted_indices I).Is X) (hY : (FilteredNilpotentGenerators.extract_weighted_indices J).Is Y) (h_loc_6993 : siegel_uniformization_1 X) (h_loc_7414 : siegel_uniformization_1 Y) :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g Y = X ∧ (exists_common_exceptional_integer J).move g.1 = exists_common_exceptional_integer I := by
  obtain ⟨dX, lift_radius⟩ := And.intro (depends_on_of_finite_support hX) (depends_on_of_finite_support hY)
  obtain ⟨g, hg, e⟩ := conj (depends_on_pair_union lift_radius dX)
    ((depends_on_pair_union dX lift_radius).mono (Finset.coe_subset.2 (Finset.union_comm I J).le))
    (joint_law_eq_of_uniform_indep (indep_of_disjoint_supports lift_radius dX hd.symm) (indep_of_disjoint_supports dX lift_radius hd)
      (uniformizations_equivalent h_loc_7414 h_loc_6993) (uniformizations_equivalent h_loc_6993 h_loc_7414))
  have residue_coordinate_1 : prime_power_lift_condition_reindex g X = Y := funext fun ω => congrArg Prod.snd (congrFun e ω)
  refine ⟨g, funext fun ω => congrArg Prod.fst (congrFun e ω), ?_⟩
  rw [integral_tuple_inf_union hd.symm, show ∀ A B : RelationTerm prime_measure_index, RelationTerm.move (↑g) (A ⊓ B) =
    RelationTerm.move ↑g A ⊓ RelationTerm.move ↑g B from fun _ _ => Setoid.ext fun _ _ => Iff.rfl,
    ← is_iff_ker_eq.1 hX, ← ker_reindex_eq_move, residue_coordinate_1, is_iff_ker_eq.1 hY, unimodular_lift_house_bound hg, Finset.union_comm J I,
    ← integral_tuple_inf_union hd]

theorem exists_orbit_reindex [Fintype Γ] {B B' : FilteredNilpotentGenerators} {X Y : characteristic_locus → Γ} (hX : B.Is X)
    (hY : B'.Is Y) (h_loc_6993 : siegel_uniformization_1 X)
    (h_loc_7414 : siegel_uniformization_1 Y) : ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g Y = X ∧ (B'.move g).local_orbit_comparison = B.local_orbit_comparison := by
  have := FiniteMeasureModels.nonempty_of_observable X
  obtain ⟨E, K, hK, successor_subspace, hE⟩ := finsupp_dual_coordinate_relation Γ (B.I ∪ B'.I)
  obtain ⟨g₁, e₁, c₁⟩ := exists_residue_reindex (Finset.disjoint_union_left.1 hK).2.symm
    hE (generators_reindex_inv hY) successor_subspace (siegel_uniformization_1.prime_power_lift_condition_reindex h_loc_7414 B'.g⁻¹)
  obtain ⟨g₂, e₂, c₂⟩ := exists_residue_reindex (Finset.disjoint_union_left.1 hK).1
    (generators_reindex_inv hX) hE (siegel_uniformization_1.prime_power_lift_condition_reindex h_loc_6993 B.g⁻¹) successor_subspace
  refine ⟨B.g * g₂ * g₁ * B'.g⁻¹, ?_, ?_⟩
  · simp only [reindex_mul, e₁, e₂, reindex_inv_cancel]
  · change RelationTerm.move (↑(B.g * g₂ * g₁ * B'.g⁻¹ * B'.g)) (exists_common_exceptional_integer B'.I) = RelationTerm.move (↑B.g) (exists_common_exceptional_integer B.I)
    rw [inv_mul_cancel_right, ← c₂, ← c₁]; rfl

theorem integral_bound_meet (I J : Finset prime_measure_index) : exists_integral_tuple_of_valuation_bound (I ∪ J) = exists_integral_tuple_of_valuation_bound I ⊓ exists_integral_tuple_of_valuation_bound J := by
  ext ω ω'
  unfold exists_integral_tuple_of_valuation_bound
  simp only [Setoid.inf_iff_and, Setoid.ker_def, funext_iff, Subtype.forall, Finset.mem_union,
    or_imp, forall_and]

end FiniteMeasureModels

theorem Indep.periodic_relation_of_coefficients {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ}
    (h : Indep Z Z') : ∃ B : FilteredNilpotentGenerators, B.filtered_generator_condition_1 Z ∧ B.filtered_generator_condition Z' := by
  obtain ⟨int_109, hZ', -⟩ := id h
  obtain ⟨g₁, I₁, -, h₁⟩ := FiniteMeasureModels.exists_disjoint_dependency_set int_109 ∅
  obtain ⟨g₂, I₂, hI, h₂⟩ := FiniteMeasureModels.exists_disjoint_dependency_set hZ' I₁
  have hi := indep_of_disjoint_supports h₁ h₂ hI
  obtain ⟨g, e₁, e₂⟩ := FiniteMeasureModels.weight_three_modular_form_comparison (Loc.exi_114 hi.1 hi.2.1) (Loc.exi_114 int_109 hZ')
    (FiniteMeasureModels.joint_law_eq_of_uniform_indep hi h (FiniteMeasureModels.residue_compatible_of_local int_109 g₁)
      (FiniteMeasureModels.residue_compatible_of_local hZ' g₂))
  have h_mem_1067 : (FilteredNilpotentGenerators.extract_weighted_indices I₁).filtered_generator_condition_1 (PrimeLocalAnalysis.prime_power_lift_condition_reindex g₁ Z) := fun _ _ hω => h₁ fun i hi =>
      congrFun hω ⟨i, hi⟩
  exact ⟨FilteredNilpotentGenerators.move g (FilteredNilpotentGenerators.extract_weighted_indices I₁), e₁ ▸ FiniteMeasureModels.filtered_generator_condition_move h_mem_1067 g,
    e₂ ▸ FiniteMeasureModels.filtered_generator_move (FiniteMeasureModels.extracted_indices_satisfy_generator_condition hI h₂) g⟩

theorem siegel_uniformization_1.periodic_relation_of_coefficients [Fintype Γ] {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (h : Indep E Z) :
    ∃ B : FilteredNilpotentGenerators, B.Is E ∧ B.filtered_generator_condition Z := by
  obtain ⟨h_loc_1640, ⟨I, hI⟩, -⟩ := id h
  have := FiniteMeasureModels.nonempty_of_observable E
  obtain ⟨E₀, J, hIJ, h_loc_16118, blo_104⟩ := finsupp_dual_coordinate_relation Γ I
  have lift_residue_coordinates_2 := FiniteMeasureModels.depends_on_of_finite_support blo_104
  obtain ⟨g, e₁, e₂⟩ := FiniteMeasureModels.weight_three_modular_form_comparison (Loc.exi_114 ⟨J, lift_residue_coordinates_2⟩ ⟨I, hI⟩) (Loc.exi_114 h_loc_1640 ⟨I, hI⟩)
    (FiniteMeasureModels.joint_law_eq_of_uniform_indep (indep_of_disjoint_supports lift_residue_coordinates_2 hI hIJ.symm) h
      (FiniteMeasureModels.uniformizations_equivalent h_loc_16118 hE) fun _ => rfl)
  exact ⟨FilteredNilpotentGenerators.move g (FilteredNilpotentGenerators.extract_weighted_indices J), e₁ ▸ FiniteMeasureModels.moved_realization blo_104 g,
    e₂ ▸ FiniteMeasureModels.filtered_generator_move (FiniteMeasureModels.extracted_indices_satisfy_generator_condition hIJ.symm hI) g⟩

theorem FilteredNilpotentGenerators.exists_uniform_indep_residue_pair [Fintype Γ] [Fintype Δ] {B : FilteredNilpotentGenerators} {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ}
    (h : B.Is (exi_114 E E'))
    (hu : siegel_uniformization_1 (exi_114 E E')) : ∃ B₁ B₂, B.MatrixSplittingConditions B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  obtain ⟨_, _⟩ : Nonempty Γ ∧ Nonempty Δ :=
      ⟨FiniteMeasureModels.nonempty_of_observable E, FiniteMeasureModels.nonempty_of_observable E'⟩
  obtain ⟨E₁, J₁, -, u₁, h₁⟩ := finsupp_dual_coordinate_relation Γ ∅
  obtain ⟨E₂, J₂, blo_104, finite_index_system_data, h₂⟩ := finsupp_dual_coordinate_relation Δ J₁
  have h₁₂ : (FilteredNilpotentGenerators.extract_weighted_indices (J₁ ∪ J₂)).Is (exi_114 E₁ E₂) := by
    rw [FiniteMeasureModels.is_iff_ker_eq, FiniteMeasureModels.integral_bound_meet,
      ← FiniteMeasureModels.is_iff_ker_eq.1 h₁, ← FiniteMeasureModels.is_iff_ker_eq.1 h₂]
    exact Setoid.ext fun _ _ => Prod.ext_iff
  have u₁₂ := uniform_pair_iff.2 ⟨u₁, finite_index_system_data, indep_of_disjoint_supports
    (FiniteMeasureModels.depends_on_of_finite_support h₁) (FiniteMeasureModels.depends_on_of_finite_support h₂) blo_104⟩
  obtain ⟨g, e, c⟩ := FiniteMeasureModels.exists_orbit_reindex h h₁₂ hu u₁₂
  have e₁ : prime_power_lift_condition_reindex g E₁ = E := funext fun ω => congrArg Prod.fst (congrFun e ω)
  have e₂ : prime_power_lift_condition_reindex g E₂ = E' := funext fun ω => congrArg Prod.snd (congrFun e ω)
  exact ⟨_, _, ⟨g * 1, J₁, J₂, blo_104, rfl, rfl, rfl, rfl,
    h ▸ e ▸ FiniteMeasureModels.moved_realization h₁₂ g, c.symm⟩,
    e₁ ▸ FiniteMeasureModels.moved_realization h₁ g, e₂ ▸ FiniteMeasureModels.moved_realization h₂ g⟩

theorem FilteredNilpotentGenerators.Is.exists_column_choice_for_det_product {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} (h : B.Is Z) : Loc Z := by
  rw [← FiniteMeasureModels.reindex_inv_cancel B.g Z]
  exact Loc.prime_power_lift_condition_reindex ⟨B.I, FiniteMeasureModels.depends_on_of_finite_support (FiniteMeasureModels.generators_reindex_inv h)⟩ B.g

private theorem factorial_exp_bound_size {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : SizedAtLeastTwo.size (sum_sq_norm_inner_matrix_mul_vec_eq q k) = q :=
  show q - 2 + 2 = q by omega

theorem factorial_exp_bound_spec {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : (FilteredNilpotentGenerators.extract_weighted_indices {sum_sq_norm_inner_matrix_mul_vec_eq q l}).Is (exists_geometric_bound_of_generators q l) := by
  refine FiniteMeasureModels.is_iff_ker_eq.2 (Setoid.ext fun ω ω' => ?_)
  unfold exists_integral_tuple_of_valuation_bound
  simp [exists_geometric_bound_of_generators, Setoid.ker_def, funext_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (factorial_exp_bound_size hq _)), Fin.val_inj]

private theorem reindexed_generator_realization {q : ℕ} (hq : 2 ≤ q) {σ : Type} [Fintype σ] (i : σ ↪ ℕ) :
    (FilteredNilpotentGenerators.extract_weighted_indices (Finset.univ.image fun α => sum_sq_norm_inner_matrix_mul_vec_eq q (i α))).Is fun ω α => exists_geometric_bound_of_generators q (i α) ω := by
  refine FiniteMeasureModels.is_iff_ker_eq.2 (Setoid.ext fun ω ω' => ?_)
  unfold exists_integral_tuple_of_valuation_bound
  simp [exists_geometric_bound_of_generators, Setoid.ker_def, funext_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (factorial_exp_bound_size hq _)), Fin.val_inj]

theorem uniformization_row_sum {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    siegel_uniformization_1 fun ω α => exists_geometric_bound_of_generators q (i α) ω := by
  refine FiniteMeasureModels.siegel_uniformization_of_card_eq (reindexed_generator_realization hq i) ?_
  simp only [Fintype.card_pi, ZMod.card, Fintype.card_fin]
  rw [Finset.prod_coe_sort _ SizedAtLeastTwo.size,
    Finset.prod_image (g := fun α => sum_sq_norm_inner_matrix_mul_vec_eq q (i α)) fun _ _ _ _ h => i.injective (Prod.mk.inj h).2]
  simp [factorial_exp_bound_size hq]

theorem FilteredNilpotentGenerators.exists_residue_approximation {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] {B : FilteredNilpotentGenerators}
    {E : σ → characteristic_locus → ZMod q} (hB : B.Is fun ω α => E α ω) (hE : siegel_uniformization_1 fun ω α => E α ω) (i : σ ↪ ℕ) :
    ∃ g : residue_coordinate_space, (∀ α, prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators q (i α)) = E α) ∧
      (FilteredNilpotentGenerators.mk g (Finset.univ.image fun α => sum_sq_norm_inner_matrix_mul_vec_eq q (i α))).local_orbit_comparison = B.local_orbit_comparison := by
  obtain ⟨g, hg, hcov⟩ := FiniteMeasureModels.exists_orbit_reindex hB (reindexed_generator_realization hq i) hE
      (uniformization_row_sum hq i)
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun hg ω) α, by
      simpa [FilteredNilpotentGenerators.move, FilteredNilpotentGenerators.extract_weighted_indices] using hcov⟩

end Ari_102.PrimeLocalAnalysis
