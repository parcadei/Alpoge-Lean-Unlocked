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
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ τ : Type} {s t : Finset σ} {u v : σ → X}

def finite_family_measure_condition (s : Finset σ) (u : σ → X) : Prop := ∃ 𝒦 : Set X, AdditivePairingCone 𝒦 ∧ ∀ i ∈ s, u i ∈ 𝒦

theorem sum_character_empty (u : σ → X) : prime_power_fiber_scaling_finset_sum ∅ u = 0 := by simp [prime_power_fiber_scaling_finset_sum]
theorem finset_sum_character_singleton (a : σ) (u : σ → X) : prime_power_fiber_scaling_finset_sum {a} u = u a := by simp [prime_power_fiber_scaling_finset_sum]
theorem finset_sum_character_congr_1 (h : ∀ i ∈ s, u i = v i) : prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s v := by
  rw [prime_power_fiber_scaling_finset_sum, prime_power_fiber_scaling_finset_sum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem finite_family_measure_condition.mono (h : finite_family_measure_condition s u) (ht : t ⊆ s) : finite_family_measure_condition t u := h.imp fun _ h => ⟨h.1, fun i hi => h.2 i (ht hi)⟩
theorem finite_family_measure_condition.insert_least_update [DecidableEq σ] {a : σ} (h : finite_family_measure_condition (insert a s) u) (ha : a ∉ s) :
    prime_power_fiber_scaling_finset_sum (insert a s) u = u a ⊞₂ prime_power_fiber_scaling_finset_sum s u := h.elim fun _ h => uniformized_polar_family_bound h.1 ha h.2
theorem finite_family_measure_condition.erase [DecidableEq σ] {a : σ} (h : finite_family_measure_condition s u) (ha : a ∈ s) :
    prime_power_fiber_scaling_finset_sum s u = u a ⊞₂ prime_power_fiber_scaling_finset_sum (s.erase a) u := by
  rw [← finite_family_measure_condition.insert_least_update (by rwa [Finset.insert_erase ha]) (Finset.notMem_erase a s), Finset.insert_erase ha]
theorem finite_family_measure_condition.sum_character_erase_pair [DecidableEq σ] {a b : σ} (h : finite_family_measure_condition s u) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    prime_power_fiber_scaling_finset_sum s u = (u a ⊞₂ u b) ⊞₂ prime_power_fiber_scaling_finset_sum ((s.erase a).erase b) u := by
  rw [h.erase ha, (h.mono (Finset.erase_subset a s)).erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
  obtain ⟨𝒦, flat, mem⟩ := h
  exact (flat.indep_pair_reassoc (mem a ha) (mem b hb) (BoxCone.prime_power_fiber_scaling_finset_sum ⟨flat.zero, flat.smul, flat.box⟩ fun i hi =>
    mem i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))).symm
theorem finite_family_measure_condition.map {s : Finset τ} (e : τ ↪ σ) (h : finite_family_measure_condition (s.map e) u) : prime_power_fiber_scaling_finset_sum (s.map e) u = prime_power_fiber_scaling_finset_sum s (u ∘ e) := by
  classical
  obtain ⟨𝒦, flat, mem⟩ := h
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty, sum_character_empty, sum_character_empty]
  | insert a s ha ih =>
    rw [Finset.map_insert] at mem ⊢
    rw [uniformized_polar_family_bound flat (by simpa using ha) mem, ih fun i hi => mem i (Finset.mem_insert_of_mem hi),
      uniformized_polar_family_bound (u := u ∘ e) flat ha fun i hi => mem (e i) (by simpa using hi), Function.comp_apply]
theorem finite_family_measure_condition.coe (h : finite_family_measure_condition s u) : prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum Finset.univ fun i : s => u i := by
  have e : (Finset.univ : Finset s).map (Function.Embedding.subtype _) = s := Finset.attach_map_val
  conv_lhs => rw [← e]
  exact finite_family_measure_condition.map _ (e.symm ▸ h)
theorem sum_character_eq_single [DecidableEq σ] {a : σ} (ha : a ∈ s) (y : X) : prime_power_fiber_scaling_finset_sum s (fun i => if i = a then y else 0) = y := by
  have zero : ∀ l : List σ, a ∉ l → (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = 0 := fun l hl => by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.map_cons, List.foldr_cons, ite_eq_right fun e : b = a => hl (e ▸ List.mem_cons_self), zero_box_add_1,
        ih fun h => hl (List.mem_cons_of_mem b h)]
  have one : ∀ l : List σ, l.Nodup → a ∈ l → (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = y := by
    intro l hl ha
    induction l with
    | nil => simp at ha
    | cons b l ih =>
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      rcases eq_or_ne b a with rfl | eva_108
      · rw [List.map_cons, List.foldr_cons, zero l hb, box_zero_eq_top, ite_eq_left rfl]
      · rw [List.map_cons, List.foldr_cons, ite_eq_right eva_108, zero_box_add_1, ih hl (by simpa [eva_108.symm] using ha)]
  exact one _ s.nodup_toList (Finset.mem_toList.2 ha)
end Flat

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {σ Γ : Type} {Z : σ → characteristic_locus → Γ} {s : Finset σ} {x x' : σ → W.M.F}

theorem zero_mem_polar_cone : mem_polar_cone_1 (0 : W.M.F) := fun p _ => (bilinear_form_zero_left p).le
structure AdmissiblePolarPair (E : characteristic_locus → Γ) (x x' : W.M.F) : Prop where
  preserved_under_nonneg_shift : mem_polar_cone_1 x
  mem_polar_cone : mem_polar_cone_1 x'
  box : mem_polar_cone_1 (x ⊞₂ x')
  fix : bou_100 E x
  fix' : bou_100 E x'
theorem AdmissiblePolarPair.symm {E : characteristic_locus → Γ} {x x' : W.M.F} (h : AdmissiblePolarPair E x x') : AdmissiblePolarPair E x' x :=
  ⟨h.mem_polar_cone, h.preserved_under_nonneg_shift, binary_sum_comm x x' ▸ h.box, h.fix', h.fix⟩
theorem admissible_polar_pair_zero {E : characteristic_locus → Γ} {x : W.M.F} (h : mem_polar_cone_1 x) (hx : bou_100 E x) : AdmissiblePolarPair E x 0 :=
  ⟨h, zero_mem_polar_cone, by rwa [box_zero_eq_top], hx, (box_cone_and_is_closed_of_bounded_parameters E).1.zero⟩
theorem admissible_polar_pair_self {E : characteristic_locus → Γ} {x : W.M.F} (h : mem_polar_cone_1 x) (hx : bou_100 E x) : AdmissiblePolarPair E x x :=
  ⟨h, h, by simpa [← smul_add_smul_same] using h.smul (1 + 1), hx, hx⟩

variable [W.IsDense]
theorem polar_family_of_bounded_parameters (int_109 : joint_observable_condition fun i : s => Z i) (hx : ∀ i ∈ s, mem_polar_cone_1 (x i) ∧ bou_100 (Z i) (x i)) : finite_family_measure_condition s x :=
  let ⟨𝒦, flat, mem, _⟩ := exists_pairing_cone_subset_polar int_109 (x := fun i : s => x i) fun i => hx i i.2
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩

theorem finset_sum_pairing_identities (int_109 : joint_observable_condition fun i : s => Z i) (hx : ∀ i ∈ s, AdmissiblePolarPair (Z i) (x i) (x' i)) :
    mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s x) ∧ matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum s x) (prime_power_fiber_scaling_finset_sum s x') = ∑ i ∈ s, matrix_family_bilinear_form (x i) (x' i) ∧
      prime_power_fiber_scaling_finset_sum s x ⊞₂ prime_power_fiber_scaling_finset_sum s x' = prime_power_fiber_scaling_finset_sum s fun i => x i ⊞₂ x' i := by
  have loc : Loc fun ω (i : s) => Z i ω := Loc.wei_100 int_109.1
  obtain ⟨E, -, ind⟩ := exists_independent_subset_rank_bound Unit loc
  have flat := fun i : s => additive_pairing_cone_pair (x i) (x' i)
  have mem : ∀ i : s, ∀ y ∈ {y | ∃ a b : ℝ≥0, y = a • x i ⊞₂ b • x' i}, mem_polar_cone_1 y ∧ bou_100 (Z i) y := by
    rintro i _ ⟨a, b, rfl⟩
    obtain ⟨n, n', n'', f, f'⟩ := hx i i.2
    exact ⟨polar_cone_smul_add n n' n'' (fun p hp => ⟨n.bilinear_form_eq_zero_of_polar (f.parameter_condition_of_loc (int_109.1 i)) hp, n'.bilinear_form_eq_zero_of_polar (f'.parameter_condition_of_loc (int_109.1 i)) hp⟩) a b,
      (box_cone_and_is_closed_of_bounded_parameters _).1.box _ ((box_cone_and_is_closed_of_bounded_parameters _).1.smul a _ f) _ ((box_cone_and_is_closed_of_bounded_parameters _).1.smul b _ f')⟩
  obtain ⟨h₁, -, h₂, h₃⟩ := independent_box_cone_estimate int_109 ind.symm (fun i => ⟨(flat i).zero, (flat i).smul, (flat i).box⟩) mem
    (x := fun i => x i) (x' := fun i => x' i) (fun i => ⟨1, 0, by simp⟩) (fun i => ⟨0, 1, by simp⟩)
    (box_cone_and_is_closed_of_bounded_parameters E).1.zero (box_cone_and_is_closed_of_bounded_parameters E).1.zero
  rw [(polar_family_of_bounded_parameters int_109 fun i hi => ⟨(hx i hi).preserved_under_nonneg_shift, (hx i hi).fix⟩).coe,
    (polar_family_of_bounded_parameters int_109 fun i hi => ⟨(hx i hi).mem_polar_cone, (hx i hi).fix'⟩).coe,
    (polar_family_of_bounded_parameters int_109 (x := fun i => x i ⊞₂ x' i) fun i hi =>
      ⟨(hx i hi).box, (box_cone_and_is_closed_of_bounded_parameters _).1.box _ (hx i hi).fix _ (hx i hi).fix'⟩).coe, ← Finset.sum_coe_sort]
  exact ⟨h₁, by simpa using h₂, h₃⟩

theorem pairing_sum_character [DecidableEq σ] (int_109 : joint_observable_condition fun i : s => Z i) (hx : ∀ i ∈ s, mem_polar_cone_1 (x i) ∧ bou_100 (Z i) (x i))
    {a : σ} (ha : a ∈ s) {y : W.M.F} (hy : AdmissiblePolarPair (Z a) (x a) y) : matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum s x) y = matrix_family_bilinear_form (x a) y ∧
      prime_power_fiber_scaling_finset_sum s x ⊞₂ y = prime_power_fiber_scaling_finset_sum s fun i => if i = a then x a ⊞₂ y else x i := by
  obtain ⟨-, h₁, h₂⟩ := finset_sum_pairing_identities int_109 (x := x) (x' := fun i => if i = a then y else 0) fun i hi => by
    split_ifs with e
    exacts [e ▸ hy, admissible_polar_pair_zero (hx i hi).1 (hx i hi).2]
  rw [sum_character_eq_single ha] at h₁ h₂
  refine ⟨h₁.trans ?_, h₂.trans (finset_sum_character_congr_1 fun i _ => ?_)⟩
  · rw [Finset.sum_eq_single_of_mem a ha fun i _ hi => by rw [ite_eq_right hi, bilinear_form_zero_right], ite_eq_left rfl]
  · split_ifs with e
    exacts [by rw [e], box_zero_eq_top _]

end PrimeMeasureTheory_1
end Ari_102.PrimeLocalAnalysis
