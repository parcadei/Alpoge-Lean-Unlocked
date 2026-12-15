module

public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeAverages
open MetricCone Had_100

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} {𝒦 : Set X} {s : Finset σ} {u v : σ → X}

theorem box_cone_generated (h : AdditivePairingCone 𝒦) : BoxCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
@[simp] theorem sum_character_empty (u : σ → X) : prime_power_fiber_scaling_finset_sum ∅ u = 0 := by simp [prime_power_fiber_scaling_finset_sum]
theorem finset_sum_character_congr_1 (h : ∀ i ∈ s, u i = v i) : prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s v := by
  rw [prime_power_fiber_scaling_finset_sum, prime_power_fiber_scaling_finset_sum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem smul_finset_sum_character (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s fun i => c • u i := by
  rw [prime_power_fiber_scaling_finset_sum, prime_power_fiber_scaling_finset_sum]
  induction s.toList with
  | nil => exact MetricCone.smul_zero_1 c
  | cons a l ih => exact (smul_metric_cone_box c _ _).trans (congrArg _ ih)

theorem cone_sum_compatibility (h : AdditivePairingCone 𝒦) {x y z w : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) (hw : w ∈ 𝒦) :
    (x ⊞₂ y) ⊞₂ (z ⊞₂ w) = (x ⊞₂ z) ⊞₂ (y ⊞₂ w) := by
  rw [h.indep_pair_reassoc hx hy (h.box _ hz _ hw), ← h.indep_pair_reassoc hy hz hw, binary_sum_comm y z, h.indep_pair_reassoc hz hy hw,
    ← h.indep_pair_reassoc hx hz (h.box _ hy _ hw)]

theorem pair_finset_sum (h : AdditivePairingCone 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) (wed_100 : ∀ i ∈ s, v i ∈ 𝒦) :
    (prime_power_fiber_scaling_finset_sum s fun i => u i ⊞₂ v i) = prime_power_fiber_scaling_finset_sum s u ⊞₂ prime_power_fiber_scaling_finset_sum s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => wed_100 i (Finset.mem_insert_of_mem hi)
    rw [uniformized_polar_family_bound h ha fun i hi => h.box _ (hu i hi) _ (wed_100 i hi), uniformized_polar_family_bound h ha hu, uniformized_polar_family_bound h ha wed_100,
      ih hu' hv', cone_sum_compatibility h (hu a (by simp)) (wed_100 a (by simp)) ((box_cone_generated h).prime_power_fiber_scaling_finset_sum hu') ((box_cone_generated h).prime_power_fiber_scaling_finset_sum hv')]

theorem sum_character_const (h : AdditivePairingCone 𝒦) {x : X} (hx : x ∈ 𝒦) (s : Finset σ) :
    (prime_power_fiber_scaling_finset_sum s fun _ => x) = (s.card : ℝ≥0) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [uniformized_polar_family_bound h ha fun _ _ => hx, ih, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_comm,
      ← smul_add_smul_same, one_smul]

theorem polar_family_comparison_1 (h : AdditivePairingCone 𝒦) {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum s u) = ∑ i ∈ s, matrix_family_bilinear_form z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [uniformized_polar_family_bound h ha hu, h.add _ (hu a (by simp)) _ ((box_cone_generated h).prime_power_fiber_scaling_finset_sum hu') _ hz, ih hu', Finset.sum_insert ha]

theorem sum_character_map (h : AdditivePairingCone 𝒦) {τ : Type} (f : τ ↪ σ) {t : Finset τ} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum (t.map f) u = prime_power_fiber_scaling_finset_sum t fun i => u (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.map_insert, uniformized_polar_family_bound h (by simpa using ha) (by simpa using hu), uniformized_polar_family_bound h ha hu,
      ih fun i hi => hu i (Finset.mem_insert_of_mem hi)]

variable {u : ℕ → X} {n : ℕ}
theorem character_sum_range_succ (h : AdditivePairingCone 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) u = prime_power_fiber_scaling_finset_sum (Finset.range n) u ⊞₂ u n := by
  rw [Finset.range_add_one, uniformized_polar_family_bound h Finset.notMem_range_self (by simpa [← Finset.range_add_one] using hu),
    binary_sum_comm]
theorem sum_character_range_succ (h : AdditivePairingCone 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) u = u 0 ⊞₂ prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => u (i + 1) := by
  rw [Finset.range_add_one', uniformized_polar_family_bound h (by simp) (by simpa [← Finset.range_add_one'] using hu),
    sum_character_map h _ fun i hi => hu (i + 1) (by simpa using hi)]
  rfl
theorem sum_character_range_eq_univ (h : AdditivePairingCone 𝒦) (hu : ∀ i < n, u i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum (Finset.range n) u = prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin n => u i := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, sum_character_map h _ fun i _ => hu _ i.2]
  rfl
theorem sum_range_eq_of_tail_zero (h : AdditivePairingCone 𝒦) {j : ℕ} (hj : j ≤ n) (hu : ∀ i < j, u i ∈ 𝒦)
    (h0 : ∀ i, j ≤ i → i < n → u i = 0) : prime_power_fiber_scaling_finset_sum (Finset.range n) u = prime_power_fiber_scaling_finset_sum (Finset.range j) u := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ n hj ih =>
    have mem : ∀ i < n + 1, u i ∈ 𝒦 := fun i hi =>
      (lt_or_ge i j).elim (hu i) fun hji => (h0 i hji hi).symm ▸ h.zero
    rw [character_sum_range_succ h mem, h0 n hj n.lt_succ_self, box_zero_eq_top, ih fun i hi hi' => h0 i hi (hi'.trans n.lt_succ_self)]

theorem box_cone_of_sum_eq_zero {n n' : X} (h : n ⊞₂ n' = 0) : BoxCone {z | HomogeneousEliminationData n n' z} :=
  ⟨vanishes_iff_of_homogeneous_elimination n n', fun c _ hx => HomogeneousEliminationData.smul hx c, fun _ hx _ hy => HomogeneousEliminationData.box h hx hy⟩
end Cone

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense]
theorem admissible_polar_cone_estimate {σ : Type} (s : Finset σ) {n n' : σ → W.M.F} (adj_100 : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, HomogeneousEliminationData (n i) (n' i) (n l) ∧ HomogeneousEliminationData (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, mem_polar_cone_1 (n i) ∧ is_admissible_point (n i)) (hn' : ∀ i ∈ s, mem_polar_cone_1 (n' i) ∧ is_admissible_point (n' i)) :
    prime_power_fiber_scaling_finset_sum s n ⊞₂ prime_power_fiber_scaling_finset_sum s n' = 0 ∧ mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s n) ∧ mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s n') ∧
      ∀ z, (∀ i ∈ s, HomogeneousEliminationData (n i) (n' i) z) → HomogeneousEliminationData (prime_power_fiber_scaling_finset_sum s n) (prime_power_fiber_scaling_finset_sum s n') z := by
  simp only [← Finset.mem_toList] at adj_100 comm hn hn' ⊢
  unfold prime_power_fiber_scaling_finset_sum
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s.toList) →
      (∀ i ∈ s.toList, HomogeneousEliminationData (n i) (n' i) ((l.map n).foldr (· ⊞₂ ·) 0) ∧
        HomogeneousEliminationData (n i) (n' i) ((l.map n').foldr (· ⊞₂ ·) 0)) ∧
      (l.map n).foldr (· ⊞₂ ·) 0 ⊞₂ (l.map n').foldr (· ⊞₂ ·) 0 = 0 ∧ mem_polar_cone_1 ((l.map n).foldr (· ⊞₂ ·) 0) ∧
      mem_polar_cone_1 ((l.map n').foldr (· ⊞₂ ·) 0) ∧ ∀ z, (∀ i ∈ s.toList, HomogeneousEliminationData (n i) (n' i) z) →
        HomogeneousEliminationData ((l.map n).foldr (· ⊞₂ ·) 0) ((l.map n').foldr (· ⊞₂ ·) 0) z from (this _ fun _ hi => hi).2
  intro l hl
  induction l with
  | nil => exact ⟨fun _ _ => ⟨vanishes_iff_of_homogeneous_elimination _ _, vanishes_iff_of_homogeneous_elimination _ _⟩, box_zero_eq_top _, fun q _ => (bilinear_form_zero_left q).le,
      fun q _ => (bilinear_form_zero_left q).le, fun z _ => by simp [HomogeneousEliminationData]⟩
  | cons a l ih =>
    obtain ⟨local_derivation_defect_le, compatible_pair_of_eval_ne_zero, preserved_under_nonneg_shift, mem_polar_cone, the_104⟩ := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    have ha := hl a List.mem_cons_self
    obtain ⟨sum, both⟩ := orthogonal_sum_compatibility (adj_100 a ha) compatible_pair_of_eval_ne_zero (local_derivation_defect_le a ha).1 (local_derivation_defect_le a ha).2
    have shift := fun {x : W.M.F} (hx : mem_polar_cone_1 x) (k : HomogeneousEliminationData (n a) (n' a) x) =>
      polar_cone_add_smul_pair (adj_100 a ha) (hn a ha) (hn' a ha) hx ((Mri_100.compatible_ring_filtrations.filtration_split_iff (adj_100 a ha) x).2 k) 1
    simp only [one_smul] at shift
    simp only [List.map_cons, List.foldr_cons]
    refine ⟨fun i hi => ⟨HomogeneousEliminationData.box (adj_100 i hi) (comm i hi a ha).1 (local_derivation_defect_le i hi).1,
      HomogeneousEliminationData.box (adj_100 i hi) (comm i hi a ha).2 (local_derivation_defect_le i hi).2⟩, ?_⟩
    rw [binary_sum_comm (n a), binary_sum_comm (n' a)]
    exact ⟨sum, (shift preserved_under_nonneg_shift (local_derivation_defect_le a ha).1).1, (shift mem_polar_cone (local_derivation_defect_le a ha).2).2, fun z hz => both z (hz a ha) (the_104 z hz)⟩

variable {Γ Δ : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ}
omit [W.IsDense] in
theorem zero_mem_polar_cone : mem_polar_cone_1 (0 : W.M.F) := fun q _ => (bilinear_form_zero_left q).le
theorem pairing_add_of_indep (h : Indep Z Z') {x y u : W.M.F} (hN : mem_polar_cone_1 x) (hx : bou_100 Z x) (hy : bou_100 Z' y) (hu : bou_100 Z' u) :
    matrix_family_bilinear_form (x ⊞₂ y) u = matrix_family_bilinear_form y u := by
  simpa using (polar_cone_of_indep h hN zero_mem_polar_cone (by simpa using hN) hx (box_cone_and_is_closed_of_bounded_parameters Z).1.zero hy hu).2.1
theorem orthogonal_dist_sq_add (h : Indep Z Z') {x y y' : W.M.F} (hN : mem_polar_cone_1 x) (hx : bou_100 Z x) (hy : bou_100 Z' y) (hy' : bou_100 Z' y')
    (a b : ℝ≥0) : matrix_family_bilinear_form (a • x ⊞₂ y) (b • x ⊞₂ y') = a * b * isi_100 x ^ 2 + matrix_family_bilinear_form y y' ∧
      (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a + b) • x ⊞₂ (y ⊞₂ y') := by
  have := (polar_cone_of_indep h (hN.smul a) (hN.smul b) (smul_add_smul_same a b x ▸ hN.smul _) ((box_cone_and_is_closed_of_bounded_parameters Z).1.smul a _ hx)
    ((box_cone_and_is_closed_of_bounded_parameters Z).1.smul b _ hx) hy hy').2
  rwa [bilinear_form_smul_invariant, pairing_self_eq_norm_sq, smul_add_smul_same] at this
theorem square_bounds_translate (h : Indep Z Z') {F Ξ x y : W.M.F} (hN : mem_polar_cone_1 F) (hF : bou_100 Z F) (h_loc_23822 : bou_100 Z' Ξ) (hx : bou_100 Z' x)
    (hy : bou_100 Z' y) (c : ℝ≥0) (hn : SquareCornerBounds Ξ x y) : SquareCornerBounds (c • F ⊞₂ Ξ) (F ⊞₂ x) (F ⊞₂ y) := by
  have cone := (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z').1
  have split : ∀ (t : ℝ≥0) {z : W.M.F}, bou_100 Z' z →
      (F ⊞₂ z) ⊞₂ t • (c • F ⊞₂ Ξ) = (1 + t * c) • F ⊞₂ (z ⊞₂ t • Ξ) := fun t z hz => by
    rw [smul_metric_cone_box, ← mul_smul, ← (orthogonal_dist_sq_add h hN hF hz (cone.smul t _ h_loc_23822) 1 (t * c)).2, one_smul]
  rw [SquareCornerBounds, weighted_pairing, ← hn, weighted_pairing]
  refine congrArg iInf (funext fun t => ?_)
  rw [split t hx, split t hy]
  exact (indep_dist_and_assoc h (hN.smul _) ((box_cone_and_is_closed_of_bounded_parameters Z).1.smul _ _ hF) (cone.box _ hx _ (cone.smul t _ h_loc_23822))
    (cone.box _ hy _ (cone.smul t _ h_loc_23822))).1

end Ari_102.PrimeLocalAnalysis.PrimeAverages
