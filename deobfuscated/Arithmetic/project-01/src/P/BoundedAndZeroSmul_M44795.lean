module

public import P.DistLeOfObservableFamilyClose_M80661

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
open MetricCone

variable {Γ Δ : Type}

theorem eventually_uniform_local_bound [Fintype Γ] {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (h' : siegel_uniformization_1 E') : ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

theorem exists_reindex_fixing_independent [Fintype Γ] {E E' : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (h : siegel_uniformization_1 E) (h' : siegel_uniformization_1 E') (i : Indep E Z)
    (i' : Indep E' Z) : ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g E = E' ∧ prime_power_lift_condition_reindex g Z = Z := by
  have law : residue_families_compatible (exi_114 E Z) (exi_114 E' Z) := fun c => by
    simp only [Prod.ext_iff]
    rw [i.2.2, i'.2.2, h.2, h'.2]
  obtain ⟨g, hg⟩ := conj' (h.1.exi_114 i.2.1) (h'.1.exi_114 i.2.1) law
  exact ⟨g, congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩

theorem reindex_fixed_of_fixed {g : residue_coordinate_space} {Z : characteristic_locus → Γ} {E : characteristic_locus → Δ} (h : observable_relation E Z) (hg : prime_power_lift_condition_reindex g Z = Z) : prime_power_lift_condition_reindex g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)

theorem finite_coordinate_projection_depends_on (I : Finset prime_measure_index) : DependsOn (fin_110 I) (I : Set prime_measure_index) :=
  fun _ _ h => funext fun n => h n n.2

theorem exists_disjoint_uniformization_support (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset prime_measure_index) :
    ∃ (E : characteristic_locus → Γ) (J : Finset prime_measure_index), Disjoint I J ∧ siegel_uniformization_1 E ∧ DependsOn E (J : Set prime_measure_index) := by
  obtain ⟨E, J, hd, hE, hB⟩ := finsupp_dual_coordinate_relation Γ I
  refine ⟨E, J, hd, hE, fun ω ω' h => ?_⟩
  have ker : Setoid.ker E = Setoid.ker (fin_110 J) := hB.trans (ker_reindex_eq_move 1 (fin_110 J)).symm
  have : Setoid.ker E ω ω' := ker ▸ finite_coordinate_projection_depends_on J h
  exact this

theorem exists_residue_stabilizer_sequence [Fintype Γ] {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (hi : Indep E Z) :
    ∃ (matrix_pair_compatible_1 : ℕ → characteristic_locus → Γ) (g : ℕ → residue_coordinate_space), matrix_pair_compatible_1 0 = E ∧ ResidueStabilizerSequence Z matrix_pair_compatible_1 g := by
  classical
  have : Nonempty Γ := ⟨E default⟩
  obtain ⟨I, hI⟩ := hE.1.exi_114 hi.2.1
  obtain ⟨f, hf, disjoint_span_image_1⟩ := exists_seq_of_forall_finset_exists
    (fun x : (characteristic_locus → Γ) × Finset prime_measure_index => siegel_uniformization_1 x.1 ∧ DependsOn x.1 (x.2 : Set prime_measure_index) ∧ Disjoint I x.2)
    (fun x y => Disjoint x.2 y.2) fun s _ => by
      obtain ⟨E', J, hd, hle_121, dep⟩ := exists_disjoint_uniformization_support Γ (I ∪ s.biUnion Prod.snd)
      rw [Finset.disjoint_union_left, Finset.disjoint_biUnion_left] at hd
      exact ⟨(E', J), ⟨hle_121, dep, hd.1⟩, hd.2⟩
  let matrix_pair_compatible_1 : ℕ → characteristic_locus → Γ := fun l => Nat.casesOn l E fun l => (f l).1
  have eventually_norm_sub_fderiv_le_second_variable : ∀ l, siegel_uniformization_1 (matrix_pair_compatible_1 l) := fun l => by cases l; exacts [hE, (hf _).1]
  have ind : ∀ i, Indep (matrix_pair_compatible_1 i) (exi_114 Z fun ω (l : Fin i) => matrix_pair_compatible_1 l ω) := by
    rintro (_ | i)
    · exact hi.mono (fun _ _ h => h) fun _ _ h => Prod.ext h (funext fun l => l.elim0)
    · refine indep_of_disjoint_supports (I' := I ∪ (Finset.range i).biUnion fun l => (f l).2) (hf i).2.1 ?_ ?_
      · intro ω ω' h
        have e := hI fun n hn => h n (by simp [Finset.mem_coe.1 hn])
        refine Prod.ext (congrArg Prod.snd e) (funext fun ⟨l, hl⟩ => ?_)
        cases l with
        | zero => exact congrArg Prod.fst e
        | succ l =>
          refine (hf l).2.1 fun n hn => h n ?_
          simp only [Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion]
          exact .inr ⟨l, by simpa using hl, hn⟩
      · rw [Finset.disjoint_union_right, Finset.disjoint_biUnion_right]
        exact ⟨(hf i).2.2.symm, fun l hl => (disjoint_span_image_1 l i (Finset.mem_range.1 hl)).symm⟩
  choose g move keep using fun l => exists_reindex_fixing_independent hE (eventually_norm_sub_fderiv_le_second_variable l) hi
    ((ind l).mono (fun _ _ h => h) fun _ _ h => congrArg Prod.fst h)
  exact ⟨matrix_pair_compatible_1, g, rfl, keep, move, ind⟩

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}

theorem equivariant_bound_of_indep {x y : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 E E'))
    (hd : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : observable_family_close δ x y := fun F F' hF => by
  obtain ⟨g, hg⟩ := eventually_uniform_local_bound h hF
  obtain rfl : prime_power_lift_condition_reindex g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : prime_power_lift_condition_reindex g E' = F' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hle_121, hi⟩ := uniform_pair_iff.1 h
  have sum : siegel_uniformization_1 fun ω => E ω + E' ω := (hi.finite_polynomial_system_estimate hE fun c => Equiv.addRight c).1
  rw [← dist_smul g, smul_box_add, smul_box_add, hx g _ sum, hx g _ hE, hy g _ hle_121] at hd
  exact hd

theorem translated_pair_dist_bound [Fintype Δ] {x : (characteristic_locus → Γ) → W.M.F} {y : (characteristic_locus → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {f : Δ → Γ} {E : characteristic_locus → Γ} {X : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 E X))
    (hd : dist (x (fun ω => E ω + f (X ω)) ⊞₂ y X) (x E ⊞₂ y X) ≤ δ) (X' : characteristic_locus → Δ) (hX' : siegel_uniformization_1 X') :
    finite_group_approximation_condition δ x X' f (y X') := fun F hF hi' => by
  obtain ⟨g, hg⟩ := eventually_uniform_local_bound h (uniform_pair_iff.2 ⟨hF, hX', hi'⟩)
  obtain rfl : prime_power_lift_condition_reindex g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : prime_power_lift_condition_reindex g X = X' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hX, hi⟩ := uniform_pair_iff.1 h
  have sum : siegel_uniformization_1 fun ω => E ω + f (X ω) := (hi.finite_polynomial_system_estimate hE fun c => Equiv.addRight (f c)).1
  rw [← dist_smul g, smul_box_add, smul_box_add, hx g _ sum, hx g _ hE, hy g _ hX] at hd
  exact hd

theorem bounded_filtration_displacement_le {g : residue_coordinate_space} {Z : characteristic_locus → Δ} (h : observable_relation Z (prime_power_lift_condition_reindex g Z)) (h' : observable_relation (prime_power_lift_condition_reindex g Z) Z) (v : W.M.F) :
    dist (g • filtration_level_condition_bounded_filtration_map Z v) (filtration_level_condition_bounded_filtration_map Z v) ≤ dist (g • v) v := by
  rw [smul_bounded_filtration_map, ← filtration_map_eq_of_mutual_observability h h']
  simpa [filtration_level_condition_bounded_filtration_map] using (Had_100.lipschitz_with_proj ((box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2)).dist_le_mul (g • v) v

theorem bounded_filtration_map_mem (Z : characteristic_locus → Δ) (v : W.M.F) : bou_100 Z (filtration_level_condition_bounded_filtration_map Z v) := (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 v).1

theorem filtration_map_eq_self {Z : characteristic_locus → Δ} {v : W.M.F} (h : bou_100 Z v) : filtration_level_condition_bounded_filtration_map Z v = v :=
  Had_100.pro_108 ((box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2) h

theorem exists_uniform_witt_bound_1 {Z : characteristic_locus → Δ} {x y : W.M.F} (hx : bou_100 Z x) (hy : bou_100 Z y) : bou_100 Z (x ⊞₂ y) :=
  (box_cone_and_is_closed_of_bounded_parameters Z).1.box x hx y hy

theorem bounded_and_zero_smul {Z : characteristic_locus → Δ} {x : W.M.F} (hx : bou_100 Z x) (c : ℝ≥0) : bou_100 Z (c • x) := (box_cone_and_is_closed_of_bounded_parameters Z).1.smul c x hx

end Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
