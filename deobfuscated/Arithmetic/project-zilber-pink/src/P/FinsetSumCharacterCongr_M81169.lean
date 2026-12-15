module

public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeAverages
open MetricCone Had_100
section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} {𝒦 : Set X} {s : Finset σ}
  {u v : σ → X}
theorem box_cone_generated (h : AdditivePairingCone 𝒦) : BoxCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
@[simp] theorem sum_character_empty (u : σ → X) : prime_power_fiber_scaling_finset_sum ∅ u = 0 := by simp [prime_power_fiber_scaling_finset_sum]
theorem finset_sum_character_congr_1 (h : ∀ i ∈ s, u i = v i) : prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s v := by
  rw [prime_power_fiber_scaling_finset_sum, prime_power_fiber_scaling_finset_sum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem smul_finset_sum_character (c : ℝ≥0) (s : Finset σ) (u : σ → X) :
    c • prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s fun i => c • u i := by
  simp only [prime_power_fiber_scaling_finset_sum]
  induction s.toList with
  | nil => simp
  | cons a l ih => simp [smul_metric_cone_box, ih]
theorem cone_sum_compatibility (h : AdditivePairingCone 𝒦) {x y z w : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦)
    (hw : w ∈ 𝒦) :
    (x ⊞₂ y) ⊞₂ (z ⊞₂ w) = (x ⊞₂ z) ⊞₂ (y ⊞₂ w) := by
  rw [← h.indep_pair_reassoc (h.box _ hx _ hy) hz hw, h.indep_pair_reassoc hx hy hz, binary_sum_comm y z, ← h.indep_pair_reassoc hx hz hy,
    h.indep_pair_reassoc (h.box _ hx _ hz) hy hw]
theorem pair_finset_sum (h : AdditivePairingCone 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) (wed_100 : ∀ i ∈ s, v i ∈ 𝒦) :
    (prime_power_fiber_scaling_finset_sum s fun i => u i ⊞₂ v i) = prime_power_fiber_scaling_finset_sum s u ⊞₂ prime_power_fiber_scaling_finset_sum s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨transform_germ_index, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    obtain ⟨va, abs_sum_le_of_forall_le⟩ := (Finset.forall_mem_insert _ _ _).1 wed_100
    rw [uniformized_polar_family_bound h ha fun i hi => h.box _ (hu i hi) _ (wed_100 i hi), uniformized_polar_family_bound h ha hu,
      uniformized_polar_family_bound h ha wed_100, ih us abs_sum_le_of_forall_le, cone_sum_compatibility h transform_germ_index va ((box_cone_generated h).prime_power_fiber_scaling_finset_sum us) ((box_cone_generated h).prime_power_fiber_scaling_finset_sum abs_sum_le_of_forall_le)]
theorem sum_character_const (h : AdditivePairingCone 𝒦) {x : X} (hx : x ∈ 𝒦) (s : Finset σ) :
    (prime_power_fiber_scaling_finset_sum s fun _ => x) = (s.card : ℝ≥0) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [uniformized_polar_family_bound h ha fun _ _ => hx, ih, Finset.card_insert_of_notMem ha, Nat.cast_succ,
      add_comm, ← smul_add_smul_same, one_smul]
theorem polar_family_comparison_1 (h : AdditivePairingCone 𝒦) {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum s u) = ∑ i ∈ s, matrix_family_bilinear_form z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨transform_germ_index, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    rw [uniformized_polar_family_bound h ha hu, h.add _ transform_germ_index _ ((box_cone_generated h).prime_power_fiber_scaling_finset_sum us) _ hz, ih us, Finset.sum_insert ha]
theorem sum_character_map (h : AdditivePairingCone 𝒦) {τ : Type} (f : τ ↪ σ) {t : Finset τ}
    (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) : prime_power_fiber_scaling_finset_sum (t.map f) u = prime_power_fiber_scaling_finset_sum t fun i => u (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    obtain ⟨transform_germ_index, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    rw [Finset.map_insert, uniformized_polar_family_bound h (by simpa using ha), uniformized_polar_family_bound h ha hu, ih us]
    simpa using ⟨transform_germ_index, us⟩
variable {u : ℕ → X} {n : ℕ}
theorem character_sum_range_succ (h : AdditivePairingCone 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) u = prime_power_fiber_scaling_finset_sum (Finset.range n) u ⊞₂ u n := by
  have hu' : ∀ i ∈ Finset.range (n + 1), u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_range.1 hi)
  rw [Finset.range_add_one] at hu' ⊢
  rw [uniformized_polar_family_bound h Finset.notMem_range_self hu', binary_sum_comm]
theorem sum_character_range_succ (h : AdditivePairingCone 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) u = u 0 ⊞₂ prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => u (i + 1) := by
  have hu' : ∀ i ∈ Finset.range (n + 1), u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_range.1 hi)
  rw [Finset.range_add_one'] at hu' ⊢
  rw [uniformized_polar_family_bound h (by simp) hu']
  exact congrArg (u 0 ⊞₂ ·) (sum_character_map h _ fun i hi => hu (i + 1) (by simp at hi; omega))
theorem sum_character_range_eq_univ (h : AdditivePairingCone 𝒦) (hu : ∀ i < n, u i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum (Finset.range n) u = prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin n => u i := by
  rw [show Finset.range n = (Finset.univ : Finset (Fin n)).map Fin.valEmbedding by ext; simp]
  exact sum_character_map h _ fun i _ => hu i i.isLt
theorem sum_range_eq_of_tail_zero (h : AdditivePairingCone 𝒦) {j : ℕ} (hj : j ≤ n) (hu : ∀ i < j, u i ∈ 𝒦)
    (h0 : ∀ i, j ≤ i → i < n → u i = 0) : prime_power_fiber_scaling_finset_sum (Finset.range n) u = prime_power_fiber_scaling_finset_sum (Finset.range j) u := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ m hjm ih =>
    have hK : ∀ i < m + 1, u i ∈ 𝒦 := fun i hi => (lt_or_ge i j).elim (hu i) fun hji => by
      rw [h0 i hji hi]; exact h.zero
    rw [character_sum_range_succ h hK, h0 m hjm (by omega), box_zero_eq_top, ih fun i hi hi' => h0 i hi (by omega)]
theorem box_cone_of_sum_eq_zero {n n' : X} (h : n ⊞₂ n' = 0) : BoxCone {z | HomogeneousEliminationData n n' z} :=
  ⟨vanishes_iff_of_homogeneous_elimination n n', fun c _ hz => hz.smul c, fun _ hx _ hy => hx.box h hy⟩
end Cone
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense]
omit [W.IsDense] in
theorem zero_mem_polar_cone : mem_polar_cone_1 (0 : W.M.F) := fun p _ => (bilinear_form_zero_left p).le
theorem admissible_polar_cone_estimate {σ : Type} (s : Finset σ) {n n' : σ → W.M.F}
    (adj_100 : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, HomogeneousEliminationData (n i) (n' i) (n l) ∧ HomogeneousEliminationData (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, mem_polar_cone_1 (n i) ∧ is_admissible_point (n i)) (hn' : ∀ i ∈ s, mem_polar_cone_1 (n' i) ∧ is_admissible_point (n' i)) :
    prime_power_fiber_scaling_finset_sum s n ⊞₂ prime_power_fiber_scaling_finset_sum s n' = 0 ∧ mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s n) ∧ mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s n') ∧
      ∀ z, (∀ i ∈ s, HomogeneousEliminationData (n i) (n' i) z) → HomogeneousEliminationData (prime_power_fiber_scaling_finset_sum s n) (prime_power_fiber_scaling_finset_sum s n') z := by
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s) → let x := (l.map n).foldr (· ⊞₂ ·) 0
      let x' := (l.map n').foldr (· ⊞₂ ·) 0
      x ⊞₂ x' = 0 ∧ mem_polar_cone_1 x ∧ mem_polar_cone_1 x' ∧ (∀ b ∈ s, HomogeneousEliminationData (n b) (n' b) x ∧ HomogeneousEliminationData (n b) (n' b) x') ∧
        ∀ z, (∀ i ∈ s, HomogeneousEliminationData (n i) (n' i) z) → HomogeneousEliminationData x x' z by
    obtain ⟨h1, h2, h3, -, h5⟩ := this s.toList fun i => Finset.mem_toList.1
    exact ⟨h1, h2, h3, h5⟩
  intro l hl
  induction l with
  | nil => exact ⟨box_zero_eq_top 0, zero_mem_polar_cone, zero_mem_polar_cone, fun _ _ => ⟨vanishes_iff_of_homogeneous_elimination _ _, vanishes_iff_of_homogeneous_elimination _ _⟩,
      fun z _ => by simp [HomogeneousEliminationData]⟩
  | cons a l ih =>
    obtain ⟨o, hN, hN', hp, hz⟩ := ih fun i hi => hl i (.tail _ hi)
    have ha := hl a (.head _)
    obtain ⟨e, specialize_integer_variables⟩ := orthogonal_sum_compatibility (adj_100 a ha) o (hp a ha).1 (hp a ha).2
    have sh := fun {x} (hx : mem_polar_cone_1 x) (k : HomogeneousEliminationData (n a) (n' a) x) =>
      polar_cone_add_smul_pair (adj_100 a ha) (hn a ha) (hn' a ha) hx ((Mri_100.compatible_ring_filtrations.weighted_condition_iff_elimination (adj_100 a ha)).2 k) 1
    simp only [List.map_cons, List.foldr_cons, binary_sum_comm (n a), binary_sum_comm (n' a)]
    exact ⟨e, by simpa using (sh hN (hp a ha).1).1, by simpa using (sh hN' (hp a ha).2).2,
      fun b hb => ⟨(hp b hb).1.box (adj_100 b hb) (comm b hb a ha).1,
        (hp b hb).2.box (adj_100 b hb) (comm b hb a ha).2⟩, fun z hz' => specialize_integer_variables z (hz' a ha) (hz z hz')⟩
variable {Γ Δ : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ}
theorem pairing_add_of_indep (h : Indep Z Z') {x y u : W.M.F} (hN : mem_polar_cone_1 x) (hx : bou_100 Z x) (hy : bou_100 Z' y)
    (hu : bou_100 Z' u) : matrix_family_bilinear_form (x ⊞₂ y) u = matrix_family_bilinear_form y u := by
  have := (polar_cone_of_indep h hN zero_mem_polar_cone (by rwa [box_zero_eq_top]) hx (box_cone_and_is_closed_of_bounded_parameters Z).1.zero hy hu).2.1
  rwa [zero_box_add_1, bilinear_form_zero_right, zero_add] at this
theorem orthogonal_dist_sq_add (h : Indep Z Z') {x y y' : W.M.F} (hN : mem_polar_cone_1 x) (hx : bou_100 Z x) (hy : bou_100 Z' y)
    (hy' : bou_100 Z' y') (a b : ℝ≥0) : matrix_family_bilinear_form (a • x ⊞₂ y) (b • x ⊞₂ y') = a * b * isi_100 x ^ 2 + matrix_family_bilinear_form y y' ∧
      (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a + b) • x ⊞₂ (y ⊞₂ y') := by
  have := polar_cone_of_indep h (hN.smul a) (hN.smul b) (by rw [smul_add_smul_same]; exact hN.smul _)
    ((box_cone_and_is_closed_of_bounded_parameters Z).1.smul a x hx) ((box_cone_and_is_closed_of_bounded_parameters Z).1.smul b x hx) hy hy'
  rw [bilinear_form_smul_invariant, pairing_self_eq_norm_sq, smul_add_smul_same] at this
  exact this.2
theorem square_bounds_translate (h : Indep Z Z') {F Ξ x y : W.M.F} (hN : mem_polar_cone_1 F) (hF : bou_100 Z F) (h_loc_23822 : bou_100 Z' Ξ)
    (hx : bou_100 Z' x) (hy : bou_100 Z' y) (c : ℝ≥0) (hn : SquareCornerBounds Ξ x y) :
    SquareCornerBounds (c • F ⊞₂ Ξ) (F ⊞₂ x) (F ⊞₂ y) := by
  have ht := fun t : ℝ≥0 => (box_cone_and_is_closed_of_bounded_parameters Z').1.smul t Ξ h_loc_23822
  have key : ∀ (t : ℝ≥0) {w}, bou_100 Z' w →
      (F ⊞₂ w) ⊞₂ t • (c • F ⊞₂ Ξ) = (1 + t * c) • F ⊞₂ (w ⊞₂ t • Ξ) := fun t w hw => by
    rw [smul_metric_cone_box, smul_smul, ← (orthogonal_dist_sq_add h hN hF hw (ht t) 1 (t * c)).2, one_smul]
  unfold SquareCornerBounds weighted_pairing at hn ⊢
  simp only [key _ hx, key _ hy, (indep_dist_and_assoc h (hN.smul _) ((box_cone_and_is_closed_of_bounded_parameters Z).1.smul _ F hF)
    ((box_cone_and_is_closed_of_bounded_parameters Z').1.box _ hx _ (ht _)) ((box_cone_and_is_closed_of_bounded_parameters Z').1.box _ hy _ (ht _))).1]
  exact hn
end Ari_102.PrimeLocalAnalysis.PrimeAverages
