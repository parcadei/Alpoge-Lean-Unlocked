module

public import P.DistLeOfObservableFamilyClose_M80661

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
open MetricCone

variable {Γ Δ : Type}

theorem eventually_uniform_local_bound [Fintype Γ] {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (h' : siegel_uniformization_1 E') :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g E = E' :=
  conj' h.1 h'.1 fun c => by rw [h.2, h'.2]

theorem exists_reindex_fixing_independent [Fintype Γ] {E E' : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (h : siegel_uniformization_1 E) (h' : siegel_uniformization_1 E')
    (i : Indep E Z) (i' : Indep E' Z) : ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g E = E' ∧ prime_power_lift_condition_reindex g Z = Z :=
  FiniteMeasureModels.weight_three_modular_form_comparison (i.1.exi_114 i.2.1) (i'.1.exi_114 i'.2.1) fun c => by
    simp only [Prod.ext_iff]; rw [i.2.2, i'.2.2, h.2, h'.2]

theorem reindex_fixed_of_fixed {g : residue_coordinate_space} {Z : characteristic_locus → Γ} {E : characteristic_locus → Δ} (h : observable_relation E Z) (hg : prime_power_lift_condition_reindex g Z = Z) :
    prime_power_lift_condition_reindex g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)

theorem finite_coordinate_projection_depends_on (I : Finset prime_measure_index) : DependsOn (fin_110 I) (I : Set prime_measure_index) :=
  FiniteMeasureModels.finite_coordinate_projection_depends_on I

theorem exists_disjoint_uniformization_support (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset prime_measure_index) :
    ∃ (E : characteristic_locus → Γ) (J : Finset prime_measure_index), Disjoint I J ∧ siegel_uniformization_1 E ∧ DependsOn E (J : Set prime_measure_index) :=
  let ⟨E, J, hd, hE, blo_104⟩ := finsupp_dual_coordinate_relation Γ I
  ⟨E, J, hd, hE, FiniteMeasureModels.depends_on_of_finite_support blo_104⟩

theorem exists_residue_stabilizer_sequence [Fintype Γ] {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (hi : Indep E Z) :
    ∃ (matrix_pair_compatible_1 : ℕ → characteristic_locus → Γ) (g : ℕ → residue_coordinate_space), matrix_pair_compatible_1 0 = E ∧ ResidueStabilizerSequence Z matrix_pair_compatible_1 g := by
  obtain ⟨A, hA⟩ := hi.2.1
  obtain ⟨B, hB⟩ := hi.1
  have : Nonempty Γ := ⟨E (Classical.arbitrary _)⟩
  choose F J hd hF blo_104 using exists_disjoint_uniformization_support Γ
  let U : ℕ → Finset prime_measure_index := fun n => Nat.rec (A ∪ B) (fun _ S => S ∪ J S) n
  have mono : Monotone U := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  let matrix_pair_compatible_1 : ℕ → characteristic_locus → Γ := fun i => Nat.casesOn i E fun k => F (U k)
  have hu : ∀ i, siegel_uniformization_1 (matrix_pair_compatible_1 i) := fun i => by cases i; exacts [hE, hF _]
  have ind : ∀ i, Indep (matrix_pair_compatible_1 i) (exi_114 Z fun ω (l : Fin i) => matrix_pair_compatible_1 l ω) := fun i => by
    cases i with
    | zero => exact hi.mono (fun _ _ e => e) fun _ _ e => Prod.ext e (funext fun l => l.elim0)
    | succ k =>
      have hU : A ∪ B ⊆ U k := mono (Nat.zero_le k)
      refine indep_of_disjoint_supports (blo_104 (U k)) (fun x y hxy => Prod.ext ?_ (funext fun l => ?_))
        (hd _).symm
      · exact hA fun n hn => hxy n (hU (Finset.mem_union_left _ hn))
      · obtain ⟨_ | m, hm⟩ := l
        · exact hB fun n hn => hxy n (hU (Finset.mem_union_right _ hn))
        · exact blo_104 (U m) fun n hn =>
            hxy n (mono (show m + 1 ≤ k by omega) (Finset.mem_union_right _ hn))
  choose g hg using fun i =>
    exists_reindex_fixing_independent hE (hu i) hi ((ind i).mono (fun _ _ e => e) fun _ _ e => congrArg Prod.fst e)
  exact ⟨matrix_pair_compatible_1, g, rfl, fun i => (hg i).2, fun i => (hg i).1, ind⟩

private theorem finite_box_estimate [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] {E : characteristic_locus → Γ} {X : characteristic_locus → Δ}
    (f : Δ → Γ) (h : siegel_uniformization_1 (exi_114 E X)) : siegel_uniformization_1 fun ω => E ω + f (X ω) :=
  FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := X) (FiniteMeasureModels.siegel_uniformization_comp_equiv h
    { toFun := fun p => (p.1 + f p.2, p.2), invFun := fun p => (p.1 - f p.2, p.2),
      left_inv := fun p => by simp, right_inv := fun p => by simp })

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}

theorem equivariant_bound_of_indep {x y : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : characteristic_locus → Γ}
    (h : siegel_uniformization_1 (exi_114 E E'))
    (hd : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : observable_family_close δ x y := by
  intro F F' hF
  obtain ⟨g, e1, e2⟩ := FiniteMeasureModels.weight_three_modular_form_comparison h.1 hF.1 fun c => by rw [h.2, hF.2]
  have eval_sum_smul_basis : prime_power_lift_condition_reindex g (fun ω => E ω + E' ω) = fun ω => F ω + F' ω := by rw [← e1, ← e2]; rfl
  rw [← eval_sum_smul_basis, ← e1, ← e2, ← hx g (fun ω => E ω + E' ω) (finite_box_estimate id h),
    ← hx g _ (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h), ← hy g _ (FiniteMeasureModels.uniformization_right h), ← smul_box_add,
    ← smul_box_add, _root_.dist_smul]
  exact hd

theorem translated_pair_dist_bound [Fintype Δ] {x : (characteristic_locus → Γ) → W.M.F} {y : (characteristic_locus → Δ) → W.M.F} (hx : Eqv x)
    (hy : Eqv y) {f : Δ → Γ} {E : characteristic_locus → Γ} {X : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 E X))
    (hd : dist (x (fun ω => E ω + f (X ω)) ⊞₂ y X) (x E ⊞₂ y X) ≤ δ) (X' : characteristic_locus → Δ)
    (hX' : siegel_uniformization_1 X') : finite_group_approximation_condition δ x X' f (y X') := by
  intro F hF hi
  have hp : siegel_uniformization_1 (exi_114 F X') := ⟨hF.1.exi_114 hi.2.1, fun c => by
    simp only [Prod.ext_iff]
    rw [hi.2.2, hF.2, hX'.2, Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]⟩
  obtain ⟨g, e1, e2⟩ := FiniteMeasureModels.weight_three_modular_form_comparison h.1 hp.1 fun c => by rw [h.2, hp.2]
  have eval_sum_smul_basis : prime_power_lift_condition_reindex g (fun ω => E ω + f (X ω)) = fun ω => F ω + f (X' ω) := by rw [← e1, ← e2]; rfl
  rw [← eval_sum_smul_basis, ← e1, ← e2, ← hx g _ (finite_box_estimate f h), ← hx g _ (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h),
    ← hy g _ (FiniteMeasureModels.uniformization_right h), ← smul_box_add, ← smul_box_add, _root_.dist_smul]
  exact hd

theorem bounded_filtration_displacement_le {g : residue_coordinate_space} {Z : characteristic_locus → Δ} (h : observable_relation Z (prime_power_lift_condition_reindex g Z)) (h' : observable_relation (prime_power_lift_condition_reindex g Z) Z)
    (v : W.M.F) : dist (g • filtration_level_condition_bounded_filtration_map Z v) (filtration_level_condition_bounded_filtration_map Z v) ≤ dist (g • v) v := by
  rw [smul_bounded_filtration_map, filtration_map_eq_of_mutual_observability h' h]
  simpa [filtration_level_condition_bounded_filtration_map] using (Had_100.lipschitz_with_proj ((box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2)).dist_le_mul (g • v) v

theorem bounded_filtration_map_mem (Z : characteristic_locus → Δ) (v : W.M.F) : bou_100 Z (filtration_level_condition_bounded_filtration_map Z v) :=
  Had_100.proj_mem ((box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2) v

theorem filtration_map_eq_self {Z : characteristic_locus → Δ} {v : W.M.F} (h : bou_100 Z v) : filtration_level_condition_bounded_filtration_map Z v = v :=
  Had_100.pro_108 ((box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2) h

theorem exists_uniform_witt_bound_1 {Z : characteristic_locus → Δ} {x y : W.M.F} (hx : bou_100 Z x) (hy : bou_100 Z y) : bou_100 Z (x ⊞₂ y) :=
  fun g hg => by rw [smul_box_add, hx g hg, hy g hg]

theorem bounded_and_zero_smul {Z : characteristic_locus → Δ} {x : W.M.F} (hx : bou_100 Z x) (c : ℝ≥0) : bou_100 Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

end Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
