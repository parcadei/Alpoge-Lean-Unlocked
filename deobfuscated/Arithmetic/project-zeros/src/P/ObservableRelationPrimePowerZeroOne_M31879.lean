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
theorem observable_relation_prime_power_zero_one (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z (exi_114 Z Z') :=
  fun _ _ e => congrArg Prod.fst e
theorem coordinate_pair_relation (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z' (exi_114 Z Z') :=
  fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
theorem uniform_comp_bijective {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) {f : Γ → Δ} (hf : Function.Bijective f) : siegel_uniformization_1 (f ∘ E) :=
  h.comp (uniform_fibers_of_equiv (Equiv.ofBijective f hf))
theorem uniformization_comp {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 E E')) {f : Γ → Γ'} {f' : Δ → Δ'}
    (hf : padic_coefficient_condition f) (hf' : padic_coefficient_condition f') : siegel_uniformization_1 (exi_114 (f ∘ E) (f' ∘ E')) := by
  obtain ⟨u, u', i⟩ := uniform_pair_iff.1 h
  exact uniform_pair_iff.2 ⟨u.comp hf, u'.comp hf', i.mono (observable_relation_comp_1 f E) (observable_relation_comp_1 f' E')⟩
theorem uniformization_add_left [AddCommGroup Γ] {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 E E')) :
    siegel_uniformization_1 (exi_114 (fun ω => E ω + E' ω) E') := uniform_comp_bijective h (f := fun x => (x.1 + x.2, x.2))
    (Function.bijective_iff_has_inverse.2
      ⟨fun x => (x.1 - x.2, x.2), fun x => by simp, fun x => by simp⟩)
theorem exists_filtered_generators {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) : ∃ B : FilteredNilpotentGenerators, B.Is E :=
  (siegel_uniformization_1.periodic_relation_of_coefficients h (exists_independent_subset_rank_bound Unit h.1).choose_spec.2.symm).imp fun _ hB => hB.1
end Var

variable {p : ℕ} [Fact p.Prime] {j : ℕ}
variable (p) in
def residue_coordinate_family_1 (s : Finset ℕ) {q : ℕ} (E : characteristic_locus → ZMod q) : characteristic_locus → s → ZMod p := fun ω i => admissible_ray_of_local_bounds p i (E ω)
theorem eq_of_digits_eq_2 {x y : ZMod (p ^ j)} (h : ∀ i < j, admissible_ray_of_local_bounds p i x = admissible_ray_of_local_bounds p i y) : x = y :=
  (residue_digits_bijective _).1 (funext fun i => h i i.2)
theorem reduction_eq_iff_digits_eq {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    dist_le_of_rare_residue_error p i x = dist_le_of_rare_residue_error p i y ↔ ∀ l < i, admissible_ray_of_local_bounds p l x = admissible_ray_of_local_bounds p l y := by
  refine ⟨fun e l hl => ?_, fun h => eq_of_digits_eq_2 fun l hl => ?_⟩
  · rw [← ray_truncate_of_lt hl hi x, e, ray_truncate_of_lt hl hi y]
  · rw [ray_truncate_of_lt hl hi, ray_truncate_of_lt hl hi]; exact h l hl
theorem local_bounds_eq_on_interval {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    x.val / p ^ i = y.val / p ^ i ↔ ∀ l, i ≤ l → l < j → admissible_ray_of_local_bounds p l x = admissible_ray_of_local_bounds p l y := by
  have hp := (Fact.out : p.Prime).pos
  refine ⟨fun h l hl _ => by
    rw [← Nat.add_sub_cancel' hl]
    simp only [admissible_ray_of_local_bounds, pow_add, ← Nat.div_div_eq_div_mul, h], fun h => ?_⟩
  have val : ∀ z : ZMod (p ^ j), ((z.val / p ^ i : ℕ) : ZMod (p ^ (j - i))).val = z.val / p ^ i :=
    fun z => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (pow_pos hp _)).2
      (by rw [← pow_add, Nat.sub_add_cancel hi]; exact z.val_lt))]
  rw [← val x, ← val y]
  refine congrArg ZMod.val (eq_of_digits_eq_2 fun m hm => ?_)
  simpa only [admissible_ray_of_local_bounds, val, Nat.div_div_eq_div_mul, ← pow_add] using h (i + m) (by omega) (by omega)
theorem reduce_prime_power_succ {n : ℕ} (h : j ≤ n) (x : ZMod (p ^ (n + 1))) :
    dist_le_of_rare_residue_error p j (reduce_prime_power p n x) = reduce_prime_power p j (dist_le_of_rare_residue_error p (j + 1) x) := eq_of_digits_eq_2 fun l hl => by
  rw [ray_truncate_of_lt hl h, residue_digit_reduce_prime_power, residue_digit_reduce_prime_power, ray_truncate_of_lt (by omega : l + 1 < j + 1) (by omega)]
variable {E : characteristic_locus → ZMod (p ^ j)} {s t : Finset ℕ}
omit [Fact p.Prime] in
theorem local_ray_eq_of_agree {Γ : Type} {Z : characteristic_locus → Γ} : observable_relation (residue_coordinate_family_1 p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, admissible_ray_of_local_bounds p i (E ω) = admissible_ray_of_local_bounds p i (E ω') :=
      ⟨fun h ω ω' e i hi => congrFun (h ω ω' e) ⟨i, hi⟩,
        fun h ω ω' e => funext fun i => h ω ω' e i i.2⟩
omit [Fact p.Prime] in
theorem observable_residue_family {Γ : Type} {Z : characteristic_locus → Γ}
    (h : ∀ ω ω', (∀ i ∈ s, admissible_ray_of_local_bounds p i (E ω) = admissible_ray_of_local_bounds p i (E ω')) → Z ω = Z ω') : observable_relation Z (residue_coordinate_family_1 p s E) :=
      fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
theorem observable_relation_of_subset (h : s ⊆ t) : observable_relation (residue_coordinate_family_1 p s E) (residue_coordinate_family_1 p t E) :=
  local_ray_eq_of_agree.2 fun _ _ e i hi => congrFun e ⟨i, h hi⟩
omit [Fact p.Prime] in
theorem observable_residue_coordinate {i : ℕ} (h : i ∈ s) : observable_relation (admissible_ray_of_local_bounds p i ∘ E) (residue_coordinate_family_1 p s E) :=
  fun _ _ e => congrFun e ⟨i, h⟩
private theorem eq_of_local_rays_eq {x y : ZMod (p ^ j)} (h : ∀ i ∈ s, admissible_ray_of_local_bounds p i x = admissible_ray_of_local_bounds p i y)
    (h' : ∀ i ∈ Finset.range j \ s, admissible_ray_of_local_bounds p i x = admissible_ray_of_local_bounds p i y) : x = y :=
  eq_of_digits_eq_2 fun i hi => if m : i ∈ s then h i m else h' i (by simp [m, hi])
theorem siegel_uniformization_digits (hE : siegel_uniformization_1 E) : siegel_uniformization_1 fun ω (i : Fin j) => (admissible_ray_of_local_bounds p i ∘ E) ω :=
  uniform_comp_bijective hE (residue_digits_bijective _)
theorem uniformization_reduce (hE : siegel_uniformization_1 E) {i : ℕ} (hi : i < j) : siegel_uniformization_1 (admissible_ray_of_local_bounds p i ∘ E) :=
  hE.comp (admissible_ray_prime_power hi)
theorem residue_coordinate_trace_bound (hE : siegel_uniformization_1 E) (hs : s ⊆ Finset.range j) :
    siegel_uniformization_1 (exi_114 (residue_coordinate_family_1 p s E) (residue_coordinate_family_1 p (Finset.range j \ s) E)) := by
  refine uniform_comp_bijective hE (f :=
    fun x => (fun i : s => admissible_ray_of_local_bounds p i x, fun i : ↥(Finset.range j \ s) => admissible_ray_of_local_bounds p i x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y e => eq_of_local_rays_eq (fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩)
    fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩, ?_⟩)
  have := Finset.card_le_card hs
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ZMod.card,
    Finset.card_sdiff_of_subset hs, Finset.card_range, ← pow_add] at this ⊢
  rw [Nat.add_sub_cancel' this]
theorem independent_disjoint_residue_coordinates (hE : siegel_uniformization_1 E) (hs : s ⊆ Finset.range j) (ht : t ⊆ Finset.range j)
    (hd : Disjoint s t) :
    Indep (residue_coordinate_family_1 p s E) (residue_coordinate_family_1 p t E) :=
      ((uniform_pair_iff.1 (residue_coordinate_trace_bound hE hs)).2.2).mono (fun _ _ e => e)
    (observable_relation_of_subset fun _ hl => Finset.mem_sdiff.2 ⟨ht hl, Finset.disjoint_right.1 hd hl⟩)
theorem indep_rays_of_ne (hE : siegel_uniformization_1 E) {i l : ℕ} (hi : i < j) (hl : l < j) (h : i ≠ l) :
    Indep (admissible_ray_of_local_bounds p i ∘ E) (admissible_ray_of_local_bounds p l ∘ E) :=
  (independent_disjoint_residue_coordinates hE (s := {i}) (t := {l}) (by simpa using hi) (by simpa using hl)
    (Finset.disjoint_singleton.2 h)).mono (observable_residue_coordinate (Finset.mem_singleton_self i))
    (observable_residue_coordinate (Finset.mem_singleton_self l))
variable {K : Type} [Field K] {W : NormalizedMeasureAction K}
theorem residue_error_valuation_eq {i : ℕ} (hi : i ≤ j) : witt_lift_matrix_condition W (dist_le_of_rare_residue_error p i ∘ E) = witt_lift_matrix_condition W (residue_coordinate_family_1 p (Finset.range i) E) :=
  valuation_matrix_eq_of_same_fibers (observable_residue_family fun _ _ e => (reduction_eq_iff_digits_eq hi).2 fun l hl => e l (Finset.mem_range.2 hl))
    (local_ray_eq_of_agree.2 fun _ _ e l hl => (reduction_eq_iff_digits_eq hi).1 e l (Finset.mem_range.1 hl))
theorem residue_family_range_difference {i : ℕ} (hi : i ≤ j) :
    witt_lift_matrix_condition W (fun ω => (E ω).val / p ^ i) = witt_lift_matrix_condition W (residue_coordinate_family_1 p (Finset.range j \ Finset.range i) E) :=
      valuation_matrix_eq_of_same_fibers (observable_residue_family fun _ _ e => (local_bounds_eq_on_interval hi).2 fun l h h' => e l (by simp; omega))
    (local_ray_eq_of_agree.2 fun _ _ e l hl => by
      simp at hl; exact (local_bounds_eq_on_interval hi).1 e l (by omega) (by omega))
theorem valuation_matrix_residue_family (hE : siegel_uniformization_1 E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    witt_lift_matrix_condition W (residue_coordinate_family_1 p (insert a s) E) = witt_lift_matrix_condition W (admissible_ray_of_local_bounds p a ∘ E) ⊞₂ witt_lift_matrix_condition W (residue_coordinate_family_1 p s E) := by
  have ind : Indep (admissible_ray_of_local_bounds p a ∘ E) (residue_coordinate_family_1 p s E) :=
    (independent_disjoint_residue_coordinates hE (s := {a}) (Finset.singleton_subset_iff.2 (hs (Finset.mem_insert_self a s)))
      ((Finset.subset_insert a s).trans hs) (Finset.disjoint_singleton_left.2 ha)).mono
      (observable_residue_coordinate (Finset.mem_singleton_self a)) (fun _ _ e => e)
  rw [← (independent_sum_and_orthogonality ind).1]
  exact valuation_matrix_eq_of_same_fibers (local_ray_eq_of_agree.2 fun _ _ e => Finset.forall_mem_insert _ _ _ |>.2
    ⟨congrArg Prod.fst e, fun l hl => congrFun (congrArg Prod.snd e) ⟨l, hl⟩⟩) fun _ _ e =>
    Prod.ext (observable_residue_coordinate (Finset.mem_insert_self a s) _ _ e)
      (observable_relation_of_subset (Finset.subset_insert a s) _ _ e)
omit [Fact p.Prime] in
theorem empty_coordinate_matrix_zero : witt_lift_matrix_condition W (residue_coordinate_family_1 p ∅ E) = 0 := by
  rw [show residue_coordinate_family_1 p ∅ E = fun _ => residue_coordinate_family_1 p ∅ E 0 from funext fun _ => Subsingleton.elim _ _, valuation_matrix_const]
theorem coordinate_matrix_mem (hE : siegel_uniformization_1 E) {𝒦 : Set W.M.F} (h : BoxCone 𝒦)
    (hd : ∀ i < j, witt_lift_matrix_condition W (admissible_ray_of_local_bounds p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : witt_lift_matrix_condition W (residue_coordinate_family_1 p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact empty_coordinate_matrix_zero (W := W) ▸ h.zero
  | insert a s ha ih =>
    rw [valuation_matrix_residue_family hE ha hs]
    exact h.box _ (hd a (Finset.mem_range.1 (hs (Finset.mem_insert_self a s))))
      _ (ih ((Finset.subset_insert a s).trans hs))
theorem valuation_character_eq_sum (hE : siegel_uniformization_1 E) {𝒦 : Set W.M.F} (h : AdditivePairingCone 𝒦)
    (hd : ∀ i < j, witt_lift_matrix_condition W (admissible_ray_of_local_bounds p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : witt_lift_matrix_condition W (residue_coordinate_family_1 p s E) = prime_power_fiber_scaling_finset_sum s fun i => witt_lift_matrix_condition W (admissible_ray_of_local_bounds p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => rw [empty_coordinate_matrix_zero]; simp [prime_power_fiber_scaling_finset_sum]
  | insert a s ha ih =>
    have mem : ∀ l ∈ insert a s, witt_lift_matrix_condition W (admissible_ray_of_local_bounds p l ∘ E) ∈ 𝒦 := fun l hl =>
      hd l (Finset.mem_range.1 (hs hl))
    rw [valuation_matrix_residue_family hE ha hs, uniformized_polar_family_bound h ha mem, ih ((Finset.subset_insert a s).trans hs)]
theorem valuation_condition_residue_invariant : witt_lift_matrix_condition W E = witt_lift_matrix_condition W (residue_coordinate_family_1 p (Finset.range j) E) :=
  valuation_matrix_eq_of_same_fibers (observable_residue_family fun _ _ e => eq_of_digits_eq_2 fun l hl => e l (Finset.mem_range.2 hl))
    (local_ray_eq_of_agree.2 fun _ _ e _ _ => congrArg _ e)
theorem residue_coordinate_partition (hE : siegel_uniformization_1 E) {B : FilteredNilpotentGenerators} (hB : B.Is E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.MatrixSplittingConditions B₁ B₂ ∧ B₁.Is (residue_coordinate_family_1 p s E) ∧ B₂.Is (residue_coordinate_family_1 p (Finset.range j \ s) E) := by
  refine FilteredNilpotentGenerators.exists_uniform_indep_residue_pair ((Setoid.ext fun ω ω' => ?_).trans hB) (residue_coordinate_trace_bound hE hs)
  exact ⟨fun e => eq_of_local_rays_eq (fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩)
    fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩,
    fun e => Prod.ext (funext fun i => congrArg (admissible_ray_of_local_bounds p (i : ℕ)) e)
    (funext fun i => congrArg (admissible_ray_of_local_bounds p (i : ℕ)) e)⟩
variable [W.IsDense]
theorem exists_cone_of_valuation_matrices (hE : siegel_uniformization_1 E) :
    ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧ ∀ i < j, witt_lift_matrix_condition W (admissible_ray_of_local_bounds p i ∘ E) ∈ 𝒦 := by
  obtain ⟨𝒦, h_loc_5357, hx, -⟩ := exists_pairing_cone_subset_polar (W := W) (joint_iff_marginals_and_independence.1 (siegel_uniformization_digits hE)).2
    fun _ => ⟨mem_polar_cone_of_local (hE.1.comp _), bounded_parameter_set_of_loc (hE.1.comp _)⟩
  exact ⟨𝒦, h_loc_5357, fun i hi => hx ⟨i, hi⟩⟩
theorem binary_sum_eq_zero_of_polar_condition (hE : siegel_uniformization_1 E) {B : FilteredNilpotentGenerators} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = witt_lift_matrix_condition W (residue_coordinate_family_1 p s E)) (hn' : n' = witt_lift_matrix_condition W (residue_coordinate_family_1 p (Finset.range j \ s) E) ⊞₂ B.exi_106 W) :
    n ⊞₂ n' = 0 ∧ (mem_polar_cone_1 n ∧ is_admissible_point n) ∧ (mem_polar_cone_1 n' ∧ is_admissible_point n') ∧
      (∀ i < j, ∀ y, bou_100 (admissible_ray_of_local_bounds p i ∘ E) y → HomogeneousEliminationData n n' y) ∧
      HomogeneousEliminationData n n' (B.exi_106 W) ∧ ∀ y, B.uniform_polynomial_criterion W y → HomogeneousEliminationData n n' y := by
  obtain ⟨B₁, B₂, sp, h₁, h₂⟩ := residue_coordinate_partition hE hB hs
  obtain ⟨-, h_arg_7567, h_arg_1000⟩ := sp.level_seven_fiber_relations (W := W)
  subst hn hn'
  rw [← h₁.top, ← h₂.top, ← h_arg_1000]
  have par : ∀ y, B₁.power_series_evaluation_condition y ∨ B₁.uniform_polynomial_criterion W y → HomogeneousEliminationData (B₁.top W) (B₁.exi_106 W) y := fun y hy =>
    (B₁.adj_100.filtration_split_iff y).1 (hy.elim FilteredNilpotentGenerators.weighted_condition_of_power_series FilteredNilpotentGenerators.local_affine_relation)
  refine ⟨B₁.adj_100, ⟨B₁.preserved_under_nonneg_shift.1, B₁.power_series_evaluation_conditions.1.parameter_condition_of_loc⟩, ⟨B₁.preserved_under_nonneg_shift.2, B₁.power_series_evaluation_conditions.2.parameter_condition_of_loc⟩,
    fun i hi y hy => par y ?_, ?_,
    fun y hy => par y (.inr (sp.exists_common_exceptional_integer hy))⟩
  · by_cases h : i ∈ s
    · exact .inl ((hy.mono (observable_residue_coordinate h)).on h₁.ge)
    · exact .inr (sp.uniform_criterion_of_series_eval ((hy.mono (observable_residue_coordinate (by simp [h, hi]))).on h₂.ge))
  · rw [h_arg_7567]
    exact HomogeneousEliminationData.box B₁.adj_100 (par _ (.inl B₁.power_series_evaluation_conditions.2)) (par _ (.inr (sp.uniform_criterion_of_series_eval B₂.power_series_evaluation_conditions.2)))

section Order
variable {Γ Δ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ]
  {x y x' y' : (characteristic_locus → Γ) → W.M.F}
omit [W.IsDense] in
theorem le_congr_on_uniformizations_1 (h : Le x y) (hx : ∀ E, siegel_uniformization_1 E → x E = x' E) (hy : ∀ E, siegel_uniformization_1 E → y E = y' E) :
    Le x' y' :=
  fun E E' hu => by
  rw [← hx _ (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (uniformization_add_left hu)), ← hy _ (FiniteMeasureModels.uniformization_right hu),
    ← hx _ (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hu)]
  exact h E E' hu
omit [W.IsDense] in
theorem le_comp_add (h : Le x y) {f : Δ → Γ} (hf : padic_coefficient_condition f) (add : ∀ a b, f (a + b) = f a + f b) :
    Le (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun _ _ hu => by
  simpa only [Function.comp_def, add] using h _ _ (uniformization_comp hu hf hf)
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
theorem equivariant_precomposition (h : EquivariantFiltrationAssignment x) {f : Δ → Γ} (hf : padic_coefficient_condition f) : EquivariantFiltrationAssignment fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.preserved_under_nonneg_shift _ (hE.comp hf)⟩
omit [W.IsDense] in
theorem finite_approximation_zero (h : Le x y) {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) : finite_group_approximation_condition 0 x E id (y E) :=
  fun E' hle_121 hi => (dist_eq_zero.2 (h E' E (uniform_pair_iff.2 ⟨hle_121, hE, hi⟩))).le
theorem le_exp_neg_pos_log (hx : EquivariantFiltrationAssignment x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y) : Le x fun E => y E ⊞₂ y' E :=
  valuation_le_iff_inv_mul_mem_comap.2 (comparison_iff_forall_uniformizations.2 fun E' hle_121 =>
    (comparison_iff_forall_uniformizations.1 (valuation_le_iff_inv_mul_mem_comap.1 h) E' hle_121).box hx (hy.exists_base_coordinates_of_galois_stable_line hle_121) (hy'.exists_base_coordinates_of_galois_stable_line hle_121))
theorem matrix_invariant_under_shift (hx : Eqv x) (h : Le x (witt_lift_matrix_condition W)) {E : characteristic_locus → Γ} {Z : characteristic_locus → Θ} (hE : siegel_uniformization_1 E)
    (hi : Indep E Z) (κ : Θ → Γ) :
    witt_lift_matrix_condition W Z ⊞₂ x (fun ω => E ω + κ (Z ω)) = witt_lift_matrix_condition W Z ⊞₂ x E := by
  have loc := hi.2.1
  have h_loc_12652 : finite_group_approximation_condition 0 (witt_lift_matrix_condition W) Z κ (witt_lift_matrix_condition W Z) := fun E' hle_121 hi' => by
    have ind : Indep (fun ω => E' ω + κ (Z ω)) Z :=
      (Indep.finite_polynomial_system_estimate hle_121 hi' fun z => Equiv.addRight (κ z)).2
    refine (dist_eq_zero.2 ?_).le
    rw [← (independent_sum_and_orthogonality ind).1, ← (independent_sum_and_orthogonality hi').1]
    refine valuation_matrix_eq_of_same_fibers (observable_relation_comp_1 (fun v => (v.1 + κ v.2, v.2)) (exi_114 E' Z)) fun _ _ e => ?_
    simp only [Prod.mk.injEq] at e ⊢
    simpa [e.2] using e
  have := dist_le_zero.1 (PeriodUniformization hx equivariant_valuation_assignment h loc (bounded_parameter_set_of_loc loc) h_loc_12652 E hE hi)
  rw [binary_sum_comm, this, binary_sum_comm]
end Order

end Ari_102.PrimeLocalAnalysis.PrimeAverages
