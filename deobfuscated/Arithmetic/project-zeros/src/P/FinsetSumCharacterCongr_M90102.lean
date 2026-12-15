module

public import P.DistLeOfObservableFamilyClose_M80661

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

namespace PrimeMeasureTheory_1

section Flat

variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ τ : Type} {s t : Finset σ}
  {u v : σ → X}

def finite_family_measure_condition (s : Finset σ) (u : σ → X) : Prop := ∃ 𝒦 : Set X, AdditivePairingCone 𝒦 ∧ ∀ i ∈ s, u i ∈ 𝒦

theorem sum_character_empty (u : σ → X) : prime_power_fiber_scaling_finset_sum ∅ u = 0 := by
  simp [prime_power_fiber_scaling_finset_sum]

theorem finset_sum_character_singleton (a : σ) (u : σ → X) : prime_power_fiber_scaling_finset_sum {a} u = u a := by
  simp [prime_power_fiber_scaling_finset_sum, box_zero_eq_top]

theorem finset_sum_character_congr_1 (h : ∀ i ∈ s, u i = v i) : prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s v := by
  exact congrArg (List.foldr box 0) (List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi))

theorem finite_family_measure_condition.mono (h : finite_family_measure_condition s u) (ht : t ⊆ s) : finite_family_measure_condition t u := by
  obtain ⟨K, hK, hu⟩ := h; exact ⟨K, hK, fun i hi => hu i (ht hi)⟩

theorem finite_family_measure_condition.insert_least_update [DecidableEq σ] {a : σ} (h : finite_family_measure_condition (insert a s) u) (ha : a ∉ s) :
    prime_power_fiber_scaling_finset_sum (insert a s) u = u a ⊞₂ prime_power_fiber_scaling_finset_sum s u := by
  obtain ⟨_, hK, hu⟩ := h; exact uniformized_polar_family_bound hK ha hu

theorem finite_family_measure_condition.erase [DecidableEq σ] {a : σ} (h : finite_family_measure_condition s u) (ha : a ∈ s) :
    prime_power_fiber_scaling_finset_sum s u = u a ⊞₂ prime_power_fiber_scaling_finset_sum (s.erase a) u := by
  have hs := Finset.insert_erase ha
  rw [← finite_family_measure_condition.insert_least_update (hs.symm ▸ h) (Finset.notMem_erase a s), hs]

theorem finite_family_measure_condition.sum_character_erase_pair [DecidableEq σ] {a b : σ} (h : finite_family_measure_condition s u) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : prime_power_fiber_scaling_finset_sum s u = (u a ⊞₂ u b) ⊞₂ prime_power_fiber_scaling_finset_sum ((s.erase a).erase b) u := by
  rw [h.erase ha, (h.mono (s.erase_subset a)).erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
  obtain ⟨K, hK, hu⟩ := h
  exact (hK.indep_pair_reassoc (hu a ha) (hu b hb) (BoxCone.prime_power_fiber_scaling_finset_sum ⟨hK.zero, hK.smul, hK.box⟩ fun i hi =>
    hu i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))).symm

theorem finite_family_measure_condition.map {s : Finset τ} (e : τ ↪ σ) (h : finite_family_measure_condition (s.map e) u) :
    prime_power_fiber_scaling_finset_sum (s.map e) u = prime_power_fiber_scaling_finset_sum s (u ∘ e) := by
  classical
  obtain ⟨K, hK, hu⟩ := h
  induction s using Finset.induction_on with
  | empty => simp [prime_power_fiber_scaling_finset_sum]
  | insert a s ha ih =>
    simp only [Finset.map_insert, Finset.mem_insert, forall_eq_or_imp] at hu ⊢
    rw [uniformized_polar_family_bound hK (by simpa using ha) (by simpa using hu), ih hu.2,
      uniformized_polar_family_bound hK ha (by simpa using hu)]; rfl

theorem finite_family_measure_condition.coe (h : finite_family_measure_condition s u) : prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum Finset.univ fun i : s => u i := by
  have e : (Finset.univ : Finset s).map (.subtype (· ∈ s)) = s := by ext; simp
  have := finite_family_measure_condition.map (.subtype (· ∈ s)) (s := Finset.univ) (u := u) (by rwa [e])
  rwa [e] at this

theorem sum_character_eq_single [DecidableEq σ] {a : σ} (ha : a ∈ s) (y : X) :
    prime_power_fiber_scaling_finset_sum s (fun i => if i = a then y else 0) = y := by
  suffices ∀ l : List σ, l.Nodup →
      (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = if a ∈ l then y else 0 by
    simp [prime_power_fiber_scaling_finset_sum, this _ s.nodup_toList, ha]
  intro l hl
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, ih (List.nodup_cons.mp hl).2]
    by_cases hi : i = a <;> simp_all [box_zero_eq_top, zero_box_add_1, eq_comm]

end Flat

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {σ Γ : Type} {Z : σ → characteristic_locus → Γ} {s : Finset σ}
  {x x' : σ → W.M.F}

theorem zero_mem_polar_cone : mem_polar_cone_1 (0 : W.M.F) := fun p _ => by rw [bilinear_form_zero_left]

structure AdmissiblePolarPair (E : characteristic_locus → Γ) (x x' : W.M.F) : Prop where
  preserved_under_nonneg_shift : mem_polar_cone_1 x
  mem_polar_cone : mem_polar_cone_1 x'
  box : mem_polar_cone_1 (x ⊞₂ x')
  fix : bou_100 E x
  fix' : bou_100 E x'

theorem AdmissiblePolarPair.symm {E : characteristic_locus → Γ} {x x' : W.M.F} (h : AdmissiblePolarPair E x x') : AdmissiblePolarPair E x' x :=
  ⟨h.mem_polar_cone, h.preserved_under_nonneg_shift, binary_sum_comm x x' ▸ h.box, h.fix', h.fix⟩

theorem admissible_polar_pair_zero {E : characteristic_locus → Γ} {x : W.M.F} (h : mem_polar_cone_1 x) (hx : bou_100 E x) : AdmissiblePolarPair E x 0 :=
  ⟨h, zero_mem_polar_cone, by rwa [box_zero_eq_top], hx, fun g _ => pri_109 g⟩

theorem admissible_polar_pair_self {E : characteristic_locus → Γ} {x : W.M.F} (h : mem_polar_cone_1 x) (hx : bou_100 E x) : AdmissiblePolarPair E x x := by
  refine ⟨h, h, fun p hp => ?_, hx, hx⟩
  rw [← one_smul NNReal x, smul_add_smul_same, one_add_one_eq_two, bilinear_form_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h p hp)

variable [W.IsDense]

theorem polar_family_of_bounded_parameters (int_109 : joint_observable_condition fun i : s => Z i)
    (hx : ∀ i ∈ s, mem_polar_cone_1 (x i) ∧ bou_100 (Z i) (x i)) : finite_family_measure_condition s x := by
  obtain ⟨C, hC, hmem, -⟩ := exists_pairing_cone_subset_polar int_109 (x := fun i : s => x i) fun i => hx i i.2
  exact ⟨C, hC, fun i hi => hmem ⟨i, hi⟩⟩

private theorem indep_of_not_mem [DecidableEq σ] {Z : σ → characteristic_locus → Γ} {s t : Finset σ} {a : σ}
    (int_109 : joint_observable_condition fun i : s => Z i) (polynomial_criterion_of_level_bounds : t ⊆ s) (ha : a ∈ s) (hat : a ∉ t) :
    Indep (Z a) (fun ω (i : t) => Z i ω) := by
  obtain ⟨g, I, hI, h_linIndep_45⟩ := int_109.exists_reindex_disjoint_dependencies
  have e : ∀ {Δ : Type} (Y : characteristic_locus → Δ), prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex g Y) = Y := fun Y => by
    simpa using FiniteMeasureModels.reindex_inv_cancel g⁻¹ Y
  have h := (indep_of_disjoint_supports (h_linIndep_45 ⟨a, ha⟩) (Z' := prime_power_lift_condition_reindex g fun ω (i : t) => Z i ω)
    (I' := t.attach.biUnion fun i => I ⟨i, polynomial_criterion_of_level_bounds i.2⟩) (fun x y hxy => funext fun i =>
      h_linIndep_45 ⟨i, polynomial_criterion_of_level_bounds i.2⟩ fun n hn => hxy n (by
        simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨i, by simp, hn⟩))
    ((Finset.disjoint_biUnion_right _ _ _).2 fun i _ => hI fun h => hat (by
      have := congrArg Subtype.val h; simp only at this; exact this ▸ i.2))).prime_power_lift_condition_reindex g⁻¹
  rwa [e, e] at h

omit [W.IsDense] in
private theorem bounded_parameter_set_family {t : Finset σ} {x : σ → W.M.F} (hx : ∀ i ∈ t, bou_100 (Z i) (x i)) :
    bou_100 (fun ω (i : t) => Z i ω) (prime_power_fiber_scaling_finset_sum t x) := fun g hg => by
  rw [smul_finset_sum_character_1]
  exact finset_sum_character_congr_1 fun i hi => hx i hi g (funext fun ω => congrFun (congrFun hg ω) ⟨i, hi⟩)

theorem finset_sum_pairing_identities (int_109 : joint_observable_condition fun i : s => Z i) (hx : ∀ i ∈ s, AdmissiblePolarPair (Z i) (x i) (x' i)) :
    mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s x) ∧ matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum s x) (prime_power_fiber_scaling_finset_sum s x') = ∑ i ∈ s, matrix_family_bilinear_form (x i) (x' i) ∧
      prime_power_fiber_scaling_finset_sum s x ⊞₂ prime_power_fiber_scaling_finset_sum s x' = prime_power_fiber_scaling_finset_sum s fun i => x i ⊞₂ x' i := by
  classical
  have F := fun (y : σ → W.M.F) (hy : ∀ i ∈ s, mem_polar_cone_1 (y i) ∧ bou_100 (Z i) (y i)) =>
    polar_family_of_bounded_parameters int_109 hy
  have F₁ := F x fun i hi => ⟨(hx i hi).preserved_under_nonneg_shift, (hx i hi).fix⟩
  have F₂ := F x' fun i hi => ⟨(hx i hi).mem_polar_cone, (hx i hi).fix'⟩
  have F₃ := F (fun i => x i ⊞₂ x' i) fun i hi => ⟨(hx i hi).box, fun g hg => by
    rw [smul_box_add, (hx i hi).fix g hg, (hx i hi).fix' g hg]⟩
  suffices h : ∀ t ⊆ s, mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum t x) ∧ matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum t x) (prime_power_fiber_scaling_finset_sum t x') = ∑ i ∈ t, matrix_family_bilinear_form (x i) (x' i) ∧
      prime_power_fiber_scaling_finset_sum t x ⊞₂ prime_power_fiber_scaling_finset_sum t x' = prime_power_fiber_scaling_finset_sum t fun i => x i ⊞₂ x' i from h s subset_rfl
  intro t
  induction t using Finset.induction_on with
  | empty => simpa [sum_character_empty, bilinear_form_zero_right, box_zero_eq_top] using zero_mem_polar_cone (W := W)
  | insert a t hat ih =>
    intro hsub
    have polynomial_criterion_of_level_bounds := (Finset.subset_insert a t).trans hsub
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hx a (hsub (Finset.mem_insert_self a t))
    obtain ⟨combine_arithmetic_bounds, hip, height_bound_scaled_monomial⟩ := ih polynomial_criterion_of_level_bounds
    have hind := indep_of_not_mem int_109 polynomial_criterion_of_level_bounds (hsub (Finset.mem_insert_self a t)) hat
    have hfix := bounded_parameter_set_family (Z := Z) fun i hi => (hx i (polynomial_criterion_of_level_bounds hi)).fix
    obtain ⟨-, h_loc_21862, h_arg_1890⟩ := polar_cone_of_indep hind h₁ h₂ h₃ h₄ h₅ hfix
      (bounded_parameter_set_family (Z := Z) fun i hi => (hx i (polynomial_criterion_of_level_bounds hi)).fix')
    rw [(F₁.mono hsub).insert_least_update hat, (F₂.mono hsub).insert_least_update hat, (F₃.mono hsub).insert_least_update hat,
      Finset.sum_insert hat, h_loc_21862, h_arg_1890, hip, height_bound_scaled_monomial]
    exact ⟨(indep_sum_polar_properties hind h₁ h₄ hfix).2 combine_arithmetic_bounds, rfl, rfl⟩

theorem pairing_sum_character [DecidableEq σ] (int_109 : joint_observable_condition fun i : s => Z i)
    (hx : ∀ i ∈ s, mem_polar_cone_1 (x i) ∧ bou_100 (Z i) (x i)) {a : σ} (ha : a ∈ s) {y : W.M.F}
    (hy : AdmissiblePolarPair (Z a) (x a) y) : matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum s x) y = matrix_family_bilinear_form (x a) y ∧
      prime_power_fiber_scaling_finset_sum s x ⊞₂ y = prime_power_fiber_scaling_finset_sum s fun i => if i = a then x a ⊞₂ y else x i := by
  obtain ⟨-, hip, height_bound_scaled_monomial⟩ := finset_sum_pairing_identities int_109 (x' := fun i => if i = a then y else 0) fun i hi => by
    by_cases h : i = a
    · subst h; simpa using hy
    · simpa [h] using admissible_polar_pair_zero (E := Z i) (hx i hi).1 (hx i hi).2
  rw [sum_character_eq_single ha y] at hip height_bound_scaled_monomial
  refine ⟨hip.trans ?_, height_bound_scaled_monomial.trans ?_⟩
  · simp [apply_ite, bilinear_form_zero_right, ha]
  · congr 1
    funext i
    by_cases h : i = a <;> simp [h, box_zero_eq_top]

end PrimeMeasureTheory_1

end Ari_102.PrimeLocalAnalysis
