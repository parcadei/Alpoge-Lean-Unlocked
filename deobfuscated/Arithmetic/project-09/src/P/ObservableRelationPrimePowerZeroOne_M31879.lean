module

public import P.FinsetSumCharacterCongr_M81169
public import P.DistLeOfRareResidueError_M07926
public import P.DistLeOfObservableFamilyClose_M80661

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeAverages
open MetricCone Had_100

section Var
variable {Γ Δ Γ' Δ' : Type}
theorem observable_relation_comp_1 (f : Γ → Δ) (Z : characteristic_locus → Γ) : observable_relation (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem observable_relation_prime_power_zero_one (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z (exi_114 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem coordinate_pair_relation (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z' (exi_114 Z Z') := fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
theorem uniform_comp_bijective {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) {f : Γ → Δ} (hf : Function.Bijective f) : siegel_uniformization_1 (f ∘ E) :=
  h.comp (uniform_fibers_of_equiv (Equiv.ofBijective f hf))
theorem uniformization_comp {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 E E')) {f : Γ → Γ'} {f' : Δ → Δ'}
    (hf : padic_coefficient_condition f) (hf' : padic_coefficient_condition f') : siegel_uniformization_1 (exi_114 (f ∘ E) (f' ∘ E')) :=
  let ⟨u, u', ind⟩ := uniform_pair_iff.1 h
  uniform_pair_iff.2 ⟨u.comp hf, u'.comp hf', ind.mono (observable_relation_comp_1 f E) (observable_relation_comp_1 f' E')⟩
theorem uniformization_add_left [AddCommGroup Γ] {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 E E')) :
    siegel_uniformization_1 (exi_114 (fun ω => E ω + E' ω) E') :=
  let ⟨u, u', ind⟩ := uniform_pair_iff.1 h
  let ⟨v, bounded_decomposition_of_component_bounds⟩ := ind.finite_polynomial_system_estimate u fun c => Equiv.addRight c
  uniform_pair_iff.2 ⟨v, u', bounded_decomposition_of_component_bounds⟩
theorem exists_filtered_generators {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) : ∃ B : FilteredNilpotentGenerators, B.Is E :=
  let ⟨_, _, ind⟩ := exists_independent_subset_rank_bound Unit h.1
  (h.periodic_relation_of_coefficients ind.symm).imp fun _ hB => hB.1
end Var

variable {p : ℕ} [Fact p.Prime] {j : ℕ}
variable (p) in
def residue_coordinate_family_1 (s : Finset ℕ) {q : ℕ} (E : characteristic_locus → ZMod q) : characteristic_locus → s → ZMod p := fun ω i => admissible_ray_of_local_bounds p i (E ω)

theorem eq_of_digits_eq_2 {x y : ZMod (p ^ j)} (h : ∀ i < j, admissible_ray_of_local_bounds p i x = admissible_ray_of_local_bounds p i y) : x = y :=
  (residue_digits_bijective j).1 (funext fun i => h i i.2)
theorem reduction_eq_iff_digits_eq {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    dist_le_of_rare_residue_error p i x = dist_le_of_rare_residue_error p i y ↔ ∀ l < i, admissible_ray_of_local_bounds p l x = admissible_ray_of_local_bounds p l y :=
  ⟨fun e l hl => by rw [← ray_truncate_of_lt hl hi, e, ray_truncate_of_lt hl hi],
    fun e => eq_of_digits_eq_2 fun l hl => by rw [ray_truncate_of_lt hl hi, ray_truncate_of_lt hl hi, e l hl]⟩
theorem local_bounds_eq_on_interval {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    x.val / p ^ i = y.val / p ^ i ↔ ∀ l, i ≤ l → l < j → admissible_ray_of_local_bounds p l x = admissible_ray_of_local_bounds p l y := by
  have pos : ∀ n, 0 < p ^ n := fun n => pow_pos (Fact.out : p.Prime).pos n
  have high : ∀ (l : ℕ) (z : ZMod (p ^ j)), admissible_ray_of_local_bounds p (i + l) z = ((z.val / p ^ i / p ^ l : ℕ) : ZMod p) := fun l z => by
    rw [admissible_ray_of_local_bounds, Nat.div_div_eq_div_mul, pow_add]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have val : ∀ z : ZMod (p ^ (i + k)), ((z.val / p ^ i : ℕ) : ZMod (p ^ k)).val = z.val / p ^ i := fun z =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow_add p i k ▸ z.val_lt))
  refine ⟨fun e l hl _ => ?_, fun e => ?_⟩
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [high, high, e]
  · rw [← val x, ← val y]
    refine congrArg ZMod.val (eq_of_digits_eq_2 fun l hl => ?_)
    rw [admissible_ray_of_local_bounds, admissible_ray_of_local_bounds, val, val, ← high, ← high, e _ (Nat.le_add_right i l) (by omega)]
theorem reduce_prime_power_succ {n : ℕ} (h : j ≤ n) (x : ZMod (p ^ (n + 1))) :
    dist_le_of_rare_residue_error p j (reduce_prime_power p n x) = reduce_prime_power p j (dist_le_of_rare_residue_error p (j + 1) x) := eq_of_digits_eq_2 fun i hi => by
  rw [ray_truncate_of_lt hi h, residue_digit_reduce_prime_power, residue_digit_reduce_prime_power, ray_truncate_of_lt (by omega) (by omega)]

variable {E : characteristic_locus → ZMod (p ^ j)} {s t : Finset ℕ}
omit [Fact p.Prime] in
theorem local_ray_eq_of_agree {Γ : Type} {Z : characteristic_locus → Γ} : observable_relation (residue_coordinate_family_1 p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, admissible_ray_of_local_bounds p i (E ω) = admissible_ray_of_local_bounds p i (E ω') :=
  forall₃_congr fun _ _ _ => funext_iff.trans Subtype.forall
omit [Fact p.Prime] in
theorem observable_residue_family {Γ : Type} {Z : characteristic_locus → Γ}
    (h : ∀ ω ω', (∀ i ∈ s, admissible_ray_of_local_bounds p i (E ω) = admissible_ray_of_local_bounds p i (E ω')) → Z ω = Z ω') : observable_relation Z (residue_coordinate_family_1 p s E) :=
  fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
theorem observable_relation_of_subset (h : s ⊆ t) : observable_relation (residue_coordinate_family_1 p s E) (residue_coordinate_family_1 p t E) :=
  observable_residue_family fun _ _ e => funext fun i => e i (h i.2)
omit [Fact p.Prime] in
theorem observable_residue_coordinate {i : ℕ} (h : i ∈ s) : observable_relation (admissible_ray_of_local_bounds p i ∘ E) (residue_coordinate_family_1 p s E) := observable_residue_family fun _ _ e => e i h

theorem siegel_uniformization_digits (hE : siegel_uniformization_1 E) : siegel_uniformization_1 fun ω (i : Fin j) => (admissible_ray_of_local_bounds p i ∘ E) ω := uniform_comp_bijective hE (residue_digits_bijective j)
theorem uniformization_reduce (hE : siegel_uniformization_1 E) {i : ℕ} (hi : i < j) : siegel_uniformization_1 (admissible_ray_of_local_bounds p i ∘ E) := hE.comp (admissible_ray_prime_power hi)
theorem residue_coordinate_trace_bound (hE : siegel_uniformization_1 E) (hs : s ⊆ Finset.range j) :
    siegel_uniformization_1 (exi_114 (residue_coordinate_family_1 p s E) (residue_coordinate_family_1 p (Finset.range j \ s) E)) := by
  refine uniform_comp_bijective hE (f := fun x => (fun i : s => admissible_ray_of_local_bounds p i x, fun i : ↥(Finset.range j \ s) => admissible_ray_of_local_bounds p i x)) ?_
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => eq_of_digits_eq_2 fun i hi => ?_, ?_⟩
  · by_cases h : i ∈ s
    exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]
  · simp only [ZMod.card, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [← pow_add, add_comm, Finset.card_sdiff_add_card_eq_card hs, Finset.card_range]
theorem independent_disjoint_residue_coordinates (hE : siegel_uniformization_1 E) (hs : s ⊆ Finset.range j) (ht : t ⊆ Finset.range j) (hd : Disjoint s t) :
    Indep (residue_coordinate_family_1 p s E) (residue_coordinate_family_1 p t E) :=
  (uniform_pair_iff.1 (residue_coordinate_trace_bound hE hs)).2.2.mono (fun _ _ e => e) (observable_relation_of_subset (Finset.subset_sdiff.2 ⟨ht, hd.symm⟩))
theorem indep_rays_of_ne (hE : siegel_uniformization_1 E) {i l : ℕ} (hi : i < j) (hl : l < j) (h : i ≠ l) : Indep (admissible_ray_of_local_bounds p i ∘ E) (admissible_ray_of_local_bounds p l ∘ E) :=
  (independent_disjoint_residue_coordinates hE (s := {i}) (t := {l}) (by simpa) (by simpa) (by simpa)).mono (observable_residue_coordinate (by simp))
    (observable_residue_coordinate (by simp))

variable {K : Type} [Field K] {W : NormalizedMeasureAction K}
theorem residue_error_valuation_eq {i : ℕ} (hi : i ≤ j) : witt_lift_matrix_condition W (dist_le_of_rare_residue_error p i ∘ E) = witt_lift_matrix_condition W (residue_coordinate_family_1 p (Finset.range i) E) :=
  valuation_matrix_eq_of_same_fibers (observable_residue_family fun _ _ e => (reduction_eq_iff_digits_eq hi).2 (by simpa using e))
    (local_ray_eq_of_agree.2 fun _ _ e => by simpa using (reduction_eq_iff_digits_eq hi).1 e)
theorem residue_family_range_difference {i : ℕ} (hi : i ≤ j) :
    witt_lift_matrix_condition W (fun ω => (E ω).val / p ^ i) = witt_lift_matrix_condition W (residue_coordinate_family_1 p (Finset.range j \ Finset.range i) E) :=
  valuation_matrix_eq_of_same_fibers (observable_residue_family fun _ _ e => (local_bounds_eq_on_interval hi).2 fun l h h' => e l (by simp [h, h']))
    (local_ray_eq_of_agree.2 fun _ _ e l hl => (local_bounds_eq_on_interval hi).1 e l (by simpa using (Finset.mem_sdiff.1 hl).2)
      (by simpa using (Finset.mem_sdiff.1 hl).1))
theorem valuation_matrix_residue_family (hE : siegel_uniformization_1 E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    witt_lift_matrix_condition W (residue_coordinate_family_1 p (insert a s) E) = witt_lift_matrix_condition W (admissible_ray_of_local_bounds p a ∘ E) ⊞₂ witt_lift_matrix_condition W (residue_coordinate_family_1 p s E) := by
  obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
  have ind := (independent_disjoint_residue_coordinates hE (s := {a}) (by simpa using ha') hs' (by simpa)).mono (observable_residue_coordinate (i := a) (by simp))
    fun _ _ e => e
  rw [← (independent_sum_and_orthogonality ind).1]
  refine valuation_matrix_eq_of_same_fibers (local_ray_eq_of_agree.2 fun _ _ e i hi => ?_) (observable_residue_family fun _ _ e =>
    Prod.ext (e a (by simp)) (funext fun i => e i (by simp)))
  rcases Finset.mem_insert.1 hi with rfl | hi
  exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) ⟨i, hi⟩]
omit [Fact p.Prime] in
theorem empty_coordinate_matrix_zero : witt_lift_matrix_condition W (residue_coordinate_family_1 p ∅ E) = 0 := by
  rw [← valuation_matrix_const (W := W) ()]
  exact valuation_matrix_eq_of_same_fibers (local_ray_eq_of_agree.2 (by simp)) fun _ _ _ => rfl
theorem coordinate_matrix_mem (hE : siegel_uniformization_1 E) {𝒦 : Set W.M.F} (h : BoxCone 𝒦) (hd : ∀ i < j, witt_lift_matrix_condition W (admissible_ray_of_local_bounds p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : witt_lift_matrix_condition W (residue_coordinate_family_1 p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact empty_coordinate_matrix_zero (W := W) (E := E) ▸ h.zero
  | insert a s ha ih =>
    obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
    rw [valuation_matrix_residue_family hE ha hs]
    exact h.box _ (hd a (by simpa using ha')) _ (ih hs')
theorem valuation_character_eq_sum (hE : siegel_uniformization_1 E) {𝒦 : Set W.M.F} (h : AdditivePairingCone 𝒦) (hd : ∀ i < j, witt_lift_matrix_condition W (admissible_ray_of_local_bounds p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : witt_lift_matrix_condition W (residue_coordinate_family_1 p s E) = prime_power_fiber_scaling_finset_sum s fun i => witt_lift_matrix_condition W (admissible_ray_of_local_bounds p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => exact empty_coordinate_matrix_zero.trans (sum_character_empty _).symm
  | insert a s ha ih =>
    rw [valuation_matrix_residue_family hE ha hs, ih (Finset.insert_subset_iff.1 hs).2,
      uniformized_polar_family_bound h ha fun i hi => hd i (by simpa using hs hi)]
theorem valuation_condition_residue_invariant : witt_lift_matrix_condition W E = witt_lift_matrix_condition W (residue_coordinate_family_1 p (Finset.range j) E) := by
  rw [← residue_error_valuation_eq le_rfl]
  exact congrArg _ (funext fun ω => (residue_comp_self _).symm)
theorem residue_coordinate_partition (hE : siegel_uniformization_1 E) {B : FilteredNilpotentGenerators} (hB : B.Is E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.MatrixSplittingConditions B₁ B₂ ∧ B₁.Is (residue_coordinate_family_1 p s E) ∧ B₂.Is (residue_coordinate_family_1 p (Finset.range j \ s) E) := by
  refine FilteredNilpotentGenerators.exists_uniform_indep_residue_pair ?_ (residue_coordinate_trace_bound hE hs)
  rw [FilteredNilpotentGenerators.Is, ← hB]
  refine le_antisymm (ker_le_of_observable_relation fun _ _ e => eq_of_digits_eq_2 fun i hi => ?_) (ker_le_of_observable_relation fun _ _ e =>
    Prod.ext (funext fun i => congrArg (admissible_ray_of_local_bounds p i) e) (funext fun i => congrArg (admissible_ray_of_local_bounds p i) e))
  by_cases h : i ∈ s
  exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]

variable [W.IsDense]
theorem exists_cone_of_valuation_matrices (hE : siegel_uniformization_1 E) : ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧ ∀ i < j, witt_lift_matrix_condition W (admissible_ray_of_local_bounds p i ∘ E) ∈ 𝒦 :=
  let ⟨𝒦, flat, mem, _⟩ := exists_pairing_cone_subset_polar (joint_iff_marginals_and_independence.1 (siegel_uniformization_digits hE)).2 (x := fun i : Fin j => witt_lift_matrix_condition W (admissible_ray_of_local_bounds p i ∘ E))
    fun i => ⟨mem_polar_cone_of_local (uniformization_reduce hE i.2).1, bounded_parameter_set_of_loc (uniformization_reduce hE i.2).1⟩
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩
theorem binary_sum_eq_zero_of_polar_condition (hE : siegel_uniformization_1 E) {B : FilteredNilpotentGenerators} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = witt_lift_matrix_condition W (residue_coordinate_family_1 p s E)) (hn' : n' = witt_lift_matrix_condition W (residue_coordinate_family_1 p (Finset.range j \ s) E) ⊞₂ B.exi_106 W) :
    n ⊞₂ n' = 0 ∧ (mem_polar_cone_1 n ∧ is_admissible_point n) ∧ (mem_polar_cone_1 n' ∧ is_admissible_point n') ∧ (∀ i < j, ∀ y, bou_100 (admissible_ray_of_local_bounds p i ∘ E) y → HomogeneousEliminationData n n' y) ∧
      HomogeneousEliminationData n n' (B.exi_106 W) ∧ ∀ y, B.uniform_polynomial_criterion W y → HomogeneousEliminationData n n' y := by
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := residue_coordinate_partition hE hB hs
  obtain ⟨-, neg, h_arg_1000⟩ := split.level_seven_fiber_relations (W := W)
  rw [← h₁.top] at hn
  rw [← h₂.top, ← h_arg_1000] at hn'
  subst hn hn'
  have h_loc_3098 : ∀ y : W.M.F, B₁.power_series_evaluation_condition y → HomogeneousEliminationData (B₁.top W) (B₁.exi_106 W) y := fun y hy =>
    (B₁.adj_100.filtration_split_iff y).1 (FilteredNilpotentGenerators.weighted_condition_of_power_series hy)
  have h_loc_23154 : ∀ y : W.M.F, B₁.uniform_polynomial_criterion W y → HomogeneousEliminationData (B₁.top W) (B₁.exi_106 W) y := fun y hy =>
    (B₁.adj_100.filtration_split_iff y).1 (FilteredNilpotentGenerators.local_affine_relation hy)
  refine ⟨B₁.adj_100, ⟨B₁.preserved_under_nonneg_shift.1, B₁.power_series_evaluation_conditions.1.parameter_condition_of_loc⟩, ⟨B₁.preserved_under_nonneg_shift.2, B₁.power_series_evaluation_conditions.2.parameter_condition_of_loc⟩, fun i hi y hy => ?_, ?_,
    fun y hy => h_loc_23154 y (split.exists_common_exceptional_integer hy)⟩
  · by_cases h : i ∈ s
    · exact h_loc_3098 y ((hy.mono (observable_residue_coordinate h)).on h₁.ge)
    · exact h_loc_23154 y (split.uniform_criterion_of_series_eval ((hy.mono (observable_residue_coordinate (by simp [h, hi]))).on h₂.ge))
  · rw [neg]
    exact HomogeneousEliminationData.box B₁.adj_100 (h_loc_3098 _ B₁.power_series_evaluation_conditions.2) (h_loc_23154 _ (split.uniform_criterion_of_series_eval B₂.power_series_evaluation_conditions.2))

section Order
variable {Γ Δ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ] {x y x' y' : (characteristic_locus → Γ) → W.M.F}
omit [W.IsDense] in
theorem le_congr_on_uniformizations_1 (h : Le x y) (hx : ∀ E, siegel_uniformization_1 E → x E = x' E) (hy : ∀ E, siegel_uniformization_1 E → y E = y' E) : Le x' y' :=
  fun E E' hE => by
    obtain ⟨u, u', -⟩ := uniform_pair_iff.1 hE
    rw [← hx _ (uniform_pair_iff.1 (uniformization_add_left hE)).1, ← hx _ u, ← hy _ u', h E E' hE]
omit [W.IsDense] in
theorem le_comp_add (h : Le x y) {f : Δ → Γ} (hf : padic_coefficient_condition f) (add : ∀ a b, f (a + b) = f a + f b) :
    Le (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun E E' hE => by
  have := h _ _ (uniformization_comp hE hf hf)
  simpa only [Function.comp_def, add] using this
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
theorem equivariant_precomposition (h : EquivariantFiltrationAssignment x) {f : Δ → Γ} (hf : padic_coefficient_condition f) : EquivariantFiltrationAssignment fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.preserved_under_nonneg_shift _ (hE.comp hf)⟩
omit [W.IsDense] in
theorem finite_approximation_zero (h : Le x y) {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) : finite_group_approximation_condition 0 x E id (y E) :=
  comparison_iff_forall_uniformizations.1 (valuation_le_iff_inv_mul_mem_comap.1 h) E hE
theorem le_exp_neg_pos_log (hx : EquivariantFiltrationAssignment x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y) : Le x fun E => y E ⊞₂ y' E :=
  valuation_le_iff_inv_mul_mem_comap.2 (comparison_iff_forall_uniformizations.2 fun _ hE => (finite_approximation_zero h hE).box hx (hy.exists_base_coordinates_of_galois_stable_line hE) (hy'.exists_base_coordinates_of_galois_stable_line hE))
theorem matrix_invariant_under_shift (hx : Eqv x) (h : Le x (witt_lift_matrix_condition W)) {E : characteristic_locus → Γ} {Z : characteristic_locus → Θ} (hE : siegel_uniformization_1 E) (hi : Indep E Z) (κ : Θ → Γ) :
    witt_lift_matrix_condition W Z ⊞₂ x (fun ω => E ω + κ (Z ω)) = witt_lift_matrix_condition W Z ⊞₂ x E := by
  have := independent_shift_identity hx (ϱ := 1) (by simpa only [one_smul] using h) hE hi κ
  rwa [one_smul, binary_sum_comm, binary_sum_comm (x E)] at this
end Order

end Ari_102.PrimeLocalAnalysis.PrimeAverages
