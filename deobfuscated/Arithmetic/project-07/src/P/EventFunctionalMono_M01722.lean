module

public import P.Core_M98568

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ResidueSums

variable {Γ Δ Θ : Type}

theorem frame_weight_nonneg (A : characteristic_locus → Prop) : 0 ≤ thi_100 A := measureReal_nonneg
theorem event_weight_le_one (A : characteristic_locus → Prop) : thi_100 A ≤ 1 := measureReal_le_one
theorem event_functional_mono {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B := measureReal_mono h
theorem frame_matrix_congr {A B : characteristic_locus → Prop} (h : ∀ ω, A ω ↔ B ω) : thi_100 A = thi_100 B := congrArg thi_100 (funext fun ω => propext (h ω))
theorem measure_eq_zero_of_forall_not_1 {A : characteristic_locus → Prop} (h : ∀ ω, ¬A ω) : thi_100 A = 0 := by
  rw [thi_100, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
theorem uniform_probability_true : thi_100 (fun _ => True) = 1 := by simp [thi_100]
theorem complement_bound_mono {A B : characteristic_locus → Prop} {τ : ℝ} (hB : thi_100 (fun ω => ¬B ω) ≤ τ) (h : ∀ ω, B ω → A ω) :
    thi_100 (fun ω => ¬A ω) ≤ τ := (event_functional_mono fun ω => mt (h ω)).trans hB
theorem measure_le_add_of_cover {A B C : characteristic_locus → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : thi_100 A ≤ thi_100 B + thi_100 C :=
  calc thi_100 A ≤ thi_100 fun ω => B ω ∨ C ω := event_functional_mono fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ thi_100 B + thi_100 C := measureReal_union_le {ω | B ω} {ω | C ω}
theorem event_probability_le_of_disagreement (Z Z' : characteristic_locus → Γ) (P : Γ → Prop) :
    thi_100 (fun ω => P (Z ω)) ≤ thi_100 (fun ω => P (Z' ω)) + thi_100 fun ω => Z ω ≠ Z' ω :=
  measure_le_add_of_cover fun _ h h' => not_not.1 h' ▸ h
theorem abs_prob_sub_le_prob_ne (Z Z' : characteristic_locus → Γ) (P : Γ → Prop) :
    |thi_100 (fun ω => P (Z ω)) - thi_100 fun ω => P (Z' ω)| ≤ thi_100 fun ω => Z ω ≠ Z' ω := by
  have h := event_probability_le_of_disagreement Z' Z P
  rw [frame_matrix_congr (A := fun ω => Z' ω ≠ Z ω) fun _ => ne_comm] at h
  exact abs_sub_le_iff.2 ⟨by linarith [event_probability_le_of_disagreement Z Z' P], by linarith⟩

theorem loc_map_two {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.exi_114 h').comp fun c => f c.1 c.2
theorem loc_const (c : Γ) : Loc fun _ : characteristic_locus => c := ⟨∅, fun _ _ _ => rfl⟩
theorem measurable_set_of_local {A : characteristic_locus → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact (Measurable.of_eval fun n => measurable_pi_apply n.1) (MeasurableSet.of_discrete (s := {x | g x}))
theorem frame_mass_partition (A : characteristic_locus → Prop) {B : characteristic_locus → Prop} (hB : Loc B) :
    thi_100 A = thi_100 (fun ω => A ω ∧ B ω) + thi_100 fun ω => A ω ∧ ¬B ω :=
  (measureReal_inter_add_sdiff (s := {ω | A ω}) (measurable_set_of_local hB)).symm
theorem sum_over_fibers_2 {A : characteristic_locus → Prop} {W : characteristic_locus → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ} (hs : ∀ ω, W ω ∈ s) :
    thi_100 A = ∑ w ∈ s, thi_100 fun ω => A ω ∧ W ω = w := by
  have e : {ω | A ω} = ⋃ w ∈ s, {ω | A ω ∧ W ω = w} := by
    ext ω
    simp [hs ω]
  rw [thi_100, e, measureReal_biUnion_finset]
  · rfl
  · exact fun w _ w' _ eva_108 => Set.disjoint_left.2 fun ω h h' => eva_108 (h.2.symm.trans h'.2)
  · exact fun w _ => measurable_set_of_local (loc_map_two hA hW fun a b => a ∧ b = w)
theorem exists_common_number_field_extension {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset prime_measure_index, DependsOn Z (I : Set prime_measure_index) ∧ DependsOn Z' (I : Set prime_measure_index) :=
  let ⟨I, hI⟩ := h.exi_114 h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩

theorem indep_const_of_loc {Z : characteristic_locus → Γ} (h : Loc Z) : Indep Z fun _ => () :=
  ⟨h, loc_const _, fun _ _ => by simp [thi_100]⟩
theorem indep_of_observable_left {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {Y : characteristic_locus → Θ} (h : Indep Z Z') (hY : observable_relation Y Z) : Indep Y Z' :=
  h.mono hY fun _ _ e => e
theorem indep_of_observable_relation {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {Y : characteristic_locus → Θ} (h : Indep Z Z') (hY : observable_relation Y Z') : Indep Z Y :=
  h.mono (fun _ _ e => e) hY
theorem independent_event_factorization {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) :
    thi_100 (fun ω => P (Z ω) ∧ Z' ω = z) = thi_100 (fun ω => P (Z ω)) * thi_100 fun ω => Z' ω = z := by
  simpa using (indep_of_observable_left h (Y := fun ω => P (Z ω)) fun _ _ e => congrArg P e).2.2 True z
theorem expectation_eq_average_constant [Fintype Γ] {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (h : Indep E Z) (P : Δ → Γ → Prop) :
    thi_100 (fun ω => P (Z ω) (E ω)) = 𝔼 c, thi_100 fun ω => P (Z ω) c := by
  rw [sum_over_fibers_2 (loc_map_two h.2.1 h.1 P) h.1 fun ω => Finset.mem_univ (E ω), Fintype.expect_eq_sum_div_card,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [frame_matrix_congr (B := fun ω => P (Z ω) c ∧ E ω = c) fun ω => and_congr_left fun e => by rw [e],
    independent_event_factorization h.symm (P · c) c, hE.2, mul_one_div]
open Classical in
theorem event_measure_eq_average [Fintype Γ] {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) (P : Γ → Prop) :
    thi_100 (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0 := by
  rw [expectation_eq_average_constant hE (indep_const_of_loc hE.1) fun _ c => P c]
  refine Finset.expect_congr rfl fun c _ => ?_
  by_cases hc : P c <;> simp [thi_100, hc]
open Classical in
theorem uniform_probability_le_of_card [Fintype Γ] {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (h : Indep E Z) (P : Δ → Γ → Prop)
    {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) :
    thi_100 (fun ω => P (Z ω) (E ω)) ≤ m / Fintype.card Γ := by
  have hs : ∀ ω, Z ω ∈ h.2.1.finite_range_of_map_mem_finset.toFinset := fun ω => by simp
  have bounded_field_representation_one := sum_over_fibers_2 (loc_const True) h.2.1 hs
  rw [uniform_probability_true] at bounded_field_representation_one
  rw [sum_over_fibers_2 (loc_map_two h.2.1 h.1 P) h.2.1 hs, ← mul_one (m / _), bounded_field_representation_one, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  obtain ⟨h_loc_16306, rfl⟩ : z ∈ Set.range Z := by simpa using hz
  rw [frame_matrix_congr (B := fun ω => P (Z h_loc_16306) (E ω) ∧ Z ω = Z h_loc_16306) fun ω => and_congr_left fun e => by rw [e],
    independent_event_factorization h, event_measure_eq_average hE, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  simp only [true_and]
  gcongr
  · exact frame_weight_nonneg _
  · exact hm h_loc_16306

open Classical in
theorem exists_residue_approximation_reindex {Z : characteristic_locus → Δ} {V V' : characteristic_locus → Γ} (int_109 : Loc Z) (hV : Loc V) (hV' : Loc V') {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), thi_100 (fun ω => (Z ω, V ω) ∈ A) - thi_100 (fun ω => (Z ω, V' ω) ∈ A) ≤ τ) :
    ∃ k : residue_coordinate_space, prime_power_lift_condition_reindex k Z = Z ∧ thi_100 (fun ω => prime_power_lift_condition_reindex k V' ω ≠ V ω) ≤ τ := by
  obtain ⟨I, hI, hI'⟩ := exists_common_number_field_extension (int_109.exi_114 hV) (int_109.exi_114 hV')
  obtain ⟨g, -, hg⟩ := exists_residue_coupling_1 hI hI' h
  obtain ⟨good, hlo_168⟩ : ∃ good : characteristic_locus → Prop, good = fun ω => prime_power_lift_condition_reindex g (exi_114 Z V) ω = exi_114 Z V' ω := ⟨_, rfl⟩
  have h_loc_12547 : Loc good := hlo_168 ▸ loc_map_two ((int_109.exi_114 hV).prime_power_lift_condition_reindex g) (int_109.exi_114 hV') Eq
  set h_loc_515 : characteristic_locus → Prop := prime_power_lift_condition_reindex g⁻¹ good
  have h_loc_12302 : Loc h_loc_515 := h_loc_12547.prime_power_lift_condition_reindex g⁻¹
  have move : ∀ P : Δ × Γ → Prop, thi_100 (fun ω => P (Z ω, V' ω) ∧ good ω) = thi_100 fun ω => P (Z ω, V ω) ∧ h_loc_515 ω := by
    intro P
    rw [← frame_matrix_reindex_eq g⁻¹ (loc_map_two (int_109.exi_114 hV') h_loc_12547 fun c b => P c ∧ b)]
    refine frame_matrix_congr fun ω => and_congr_left fun e => ?_
    have e' : exi_114 Z V (g.1.symm (g.1 ω)) = exi_114 Z V' (g.1 ω) := by
      rw [hlo_168] at e
      exact e
    rw [Equiv.symm_apply_apply] at e'
    exact (iff_of_eq (congrArg P e')).symm
  have law : residue_families_compatible (fun ω => (Z ω, if good ω then some (V' ω) else none))
      fun ω => (Z ω, if h_loc_515 ω then some (V ω) else none) := by
    rintro ⟨z, _ | c⟩
    · have h₁ := frame_mass_partition (fun ω => Z ω = z) h_loc_12547
      have h₂ := frame_mass_partition (fun ω => Z ω = z) h_loc_12302
      have h₃ := move fun c => c.1 = z
      simp only [Prod.mk.injEq, ite_eq_right_iff, reduceCtorEq, imp_false]
      linarith
    · simpa [and_assoc, and_comm, and_left_comm] using move fun c' => c' = (z, c)
  obtain ⟨k, hk⟩ := conj' (loc_map_two (int_109.exi_114 hV') h_loc_12547 fun c b => (c.1, if b then some c.2 else none))
    (loc_map_two (int_109.exi_114 hV) h_loc_12302 fun c b => (c.1, if b then some c.2 else none)) law
  refine ⟨k, funext fun ω => congrArg Prod.fst (congrFun hk ω), ?_⟩
  have h_loc_9509 : thi_100 (fun ω => ¬h_loc_515 ω) ≤ τ := (frame_matrix_reindex_eq g⁻¹ (h_loc_12547.comp Not)).trans_le (hlo_168 ▸ hg)
  refine complement_bound_mono h_loc_9509 fun ω hω => ?_
  have e := congrArg Prod.snd (congrFun hk ω)
  simp only [Function.comp, ite_eq_left (show h_loc_515 ω from hω), Option.ite_none_right_eq_some, Option.some.injEq] at e
  exact e.2

theorem exists_exceptional_set_of_average_bound [Fintype Γ] [Nonempty Γ] {Z : characteristic_locus → Δ} {V : characteristic_locus → Γ} (int_109 : Loc Z) (hV : Loc V) {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), thi_100 (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, thi_100 fun ω => (Z ω, c) ∈ A) + τ) :
    ∃ E : characteristic_locus → Γ, siegel_uniformization_1 E ∧ Indep E Z ∧ thi_100 (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E, hE, hi⟩ := exists_independent_subset_rank_bound Γ int_109
  obtain ⟨k, hk, hτ⟩ := exists_residue_approximation_reindex int_109 hV hE.1 (τ := τ) fun A => by
    rw [expectation_eq_average_constant hE hi fun z c => (z, c) ∈ A]
    linarith [h A]
  exact ⟨prime_power_lift_condition_reindex k E, hE.prime_power_lift_condition_reindex k, hk ▸ hi.prime_power_lift_condition_reindex k, hτ⟩

theorem exists_independent_coupling [Fintype Γ] [Nonempty Γ] {L L' : characteristic_locus → Δ} {V E : characteristic_locus → Γ} (hL : Loc L) (hV : Loc V)
    (hE : siegel_uniformization_1 E) (hi : Indep E L') : ∃ E' : characteristic_locus → Γ, siegel_uniformization_1 E' ∧ Indep E' L ∧
      thi_100 (fun ω => E' ω ≠ V ω) ≤ thi_100 (fun ω => E ω ≠ V ω) + 2 * thi_100 fun ω => L ω ≠ L' ω := by
  refine exists_exceptional_set_of_average_bound hL hV fun A => ?_
  have h₁ : thi_100 (fun ω => (L ω, V ω) ∈ A) ≤ thi_100 (fun ω => (L' ω, V ω) ∈ A) + thi_100 fun ω => L ω ≠ L' ω :=
    measure_le_add_of_cover fun _ h h' => not_not.1 h' ▸ h
  have h₂ : thi_100 (fun ω => (L' ω, V ω) ∈ A) ≤ thi_100 (fun ω => (L' ω, E ω) ∈ A) + thi_100 fun ω => E ω ≠ V ω :=
    measure_le_add_of_cover fun _ h h' => not_not.1 h' ▸ h
  have h₃ : (𝔼 c : Γ, thi_100 fun ω => (L' ω, c) ∈ A) ≤
      𝔼 c : Γ, ((thi_100 fun ω => (L ω, c) ∈ A) + thi_100 fun ω => L ω ≠ L' ω) :=
    Finset.expect_le_expect fun c _ => measure_le_add_of_cover fun _ h h' => not_not.1 h' ▸ h
  rw [Finset.expect_add_distrib, Fintype.expect_const] at h₃
  rw [expectation_eq_average_constant hE hi fun z c => (z, c) ∈ A] at h₂
  linarith

theorem exists_disjoint_independent_frame [Fintype Γ] {Z : characteristic_locus → Δ} {V E₀ : characteristic_locus → Γ} (hV : Loc V) (h₀ : siegel_uniformization_1 E₀) (hi : Indep E₀ Z)
    (I : Finset prime_measure_index) : ∃ (E : characteristic_locus → Γ) (U : Finset prime_measure_index), Disjoint I U ∧ siegel_uniformization_1 E ∧ Indep E Z ∧
      thi_100 (fun ω => E ω ≠ V ω) ≤ thi_100 (fun ω => E₀ ω ≠ V ω) ∧ observable_relation E (exi_114 (exi_114 Z V) (fin_110 U)) := by
  have hW := hi.2.1.exi_114 hV
  have hc : characteristic_locus_compatibility_1 (exi_114 Z V) E₀ (exi_114 Z V) := by
    refine ⟨hW, h₀.1, hW, fun c z e => ?_⟩
    rcases eq_or_ne c e with rfl | eva_108
    · rw [frame_matrix_congr (B := fun ω => E₀ ω = z ∧ exi_114 Z V ω = c) (by tauto), mul_comm]
      simp only [and_self]
    · rw [measure_eq_zero_of_forall_not_1 fun ω h => eva_108 (h.1.symm.trans h.2.2),
        measure_eq_zero_of_forall_not_1 (A := fun ω => exi_114 Z V ω = c ∧ exi_114 Z V ω = e) fun ω h => eva_108 (h.1.symm.trans h.2),
        zero_mul, zero_mul]
  obtain ⟨I', hI'⟩ := hW
  obtain ⟨g, U, hU, hg, hf⟩ := hc.exists_disjoint_reindexing (fun _ _ e => e) (I := I ∪ I') (hI'.mono (by simp))
  have int_109 : prime_power_lift_condition_reindex g Z = Z := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have h_loc_3394 : prime_power_lift_condition_reindex g V = V := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨prime_power_lift_condition_reindex g E₀, U, hU.mono_left Finset.subset_union_left, h₀.prime_power_lift_condition_reindex g, int_109 ▸ hi.prime_power_lift_condition_reindex g, ?_, hf⟩
  rw [← frame_matrix_reindex_eq g (loc_map_two h₀.1 hV Ne)]
  exact event_functional_mono fun ω h e => h (e.trans (congrFun h_loc_3394 ω))

end Ari_102.PrimeLocalAnalysis.ResidueSums
