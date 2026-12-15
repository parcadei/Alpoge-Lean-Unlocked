module

public import P.WeightedSequenceElement_M13559

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1.FiniteEnumeration
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100

variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {𝒦 : Set X}

theorem restricted_add_left_comm (h : AdditivePairingCone 𝒦) {x y z : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  rw [← h.indep_pair_reassoc hx hy hz, binary_sum_comm x y, h.indep_pair_reassoc hy hx hz]

theorem fold_box_mem (h : AdditivePairingCone 𝒦) : ∀ {l : List X}, (∀ x ∈ l, x ∈ 𝒦) → l.foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | x :: _, hl => h.box _ (hl x List.mem_cons_self) _ (fold_box_mem h fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem permutation_invariant_fold (h : AdditivePairingCone 𝒦) {l₁ l₂ : List X} (hp : l₁.Perm l₂) :
    (∀ x ∈ l₁, x ∈ 𝒦) → l₁.foldr (· ⊞₂ ·) 0 = l₂.foldr (· ⊞₂ ·) 0 := by
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  | swap x y _ =>
    intro hl
    simp only [List.foldr_cons]
    exact restricted_add_left_comm h (hl y (by simp)) (hl x (by simp)) (fold_box_mem h fun z hz => hl z (by simp [hz]))
  | trans p₁ _ ih₁ ih₂ =>
    intro hl
    exact (ih₁ hl).trans (ih₂ fun z hz => hl z (p₁.symm.subset hz))

theorem finset_sum_mem_cone {σ : Type} (h : AdditivePairingCone 𝒦) {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum s u ∈ 𝒦 := by
  unfold prime_power_fiber_scaling_finset_sum
  refine fold_box_mem h fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem uniformized_polar_family_bound {σ : Type} [DecidableEq σ] (h : AdditivePairingCone 𝒦) {s : Finset σ} {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : prime_power_fiber_scaling_finset_sum (insert a s) u = u a ⊞₂ prime_power_fiber_scaling_finset_sum s u := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [permutation_invariant_fold h ((Finset.toList_insert ha).map u) fun x hx => ?_]
  · rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)

def polynomial_expression_bound_map_of_monomials {ι : Type} [Fintype ι] (b : ι → X) (c : ι → ℝ≥0) : X := prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • b α

variable {ι : Type} [Fintype ι] {b : ι → X}

theorem linear_mem_lifts_of_bounded (h : AdditivePairingCone 𝒦) (hb : ∀ α, b α ∈ 𝒦) (c : ι → ℝ≥0) : polynomial_expression_bound_map_of_monomials b c ∈ 𝒦 :=
  finset_sum_mem_cone h fun α _ => h.smul _ _ (hb α)

theorem generators_add_eq_box (h : AdditivePairingCone 𝒦) (hb : ∀ α, b α ∈ 𝒦) (c c' : ι → ℝ≥0) :
    polynomial_expression_bound_map_of_monomials b c ⊞₂ polynomial_expression_bound_map_of_monomials b c' = polynomial_expression_bound_map_of_monomials b (c + c') := by
  unfold polynomial_expression_bound_map_of_monomials
  rw [← PrimeAverages.pair_finset_sum h (fun α _ => h.smul _ _ (hb α)) (fun α _ => h.smul _ _ (hb α))]
  exact PrimeAverages.finset_sum_character_congr_1 fun α _ => by rw [smul_add_smul_same]; rfl

theorem smul_linear_fraction_generators (a : ℝ≥0) (c : ι → ℝ≥0) : a • polynomial_expression_bound_map_of_monomials b c = polynomial_expression_bound_map_of_monomials b (a • c) := by
  unfold polynomial_expression_bound_map_of_monomials
  rw [PrimeAverages.smul_finset_sum_character]
  exact PrimeAverages.finset_sum_character_congr_1 fun α _ => by rw [smul_smul]; rfl

theorem linear_map_of_spanning_kernel (h : AdditivePairingCone 𝒦) : polynomial_expression_bound_map_of_monomials b (0 : ι → ℝ≥0) = 0 := by
  unfold polynomial_expression_bound_map_of_monomials
  rw [PrimeAverages.finset_sum_character_congr_1 (v := fun _ => (0 : X)) fun α _ => by simp,
    PrimeAverages.sum_character_const h h.zero, MetricCone.smul_zero_1]

theorem sum_character_generators_eq {σ : Type} [DecidableEq σ] (h : AdditivePairingCone 𝒦) (hb : ∀ α, b α ∈ 𝒦) (s : Finset σ)
    (c : σ → ι → ℝ≥0) : prime_power_fiber_scaling_finset_sum s (fun j => polynomial_expression_bound_map_of_monomials b (c j)) = polynomial_expression_bound_map_of_monomials b (∑ j ∈ s, c j) := by
  induction s using Finset.induction_on with
  | empty => rw [PrimeAverages.sum_character_empty, Finset.sum_empty, linear_map_of_spanning_kernel h]
  | insert a s ha ih =>
    rw [uniformized_polar_family_bound h ha fun i _ => linear_mem_lifts_of_bounded h hb _, ih, generators_add_eq_box h hb, Finset.sum_insert ha]

theorem linear_map_matrix_eq_basis_sum [DecidableEq ι] (h : AdditivePairingCone 𝒦) (hb : ∀ α, b α ∈ 𝒦) (α : ι) : polynomial_expression_bound_map_of_monomials b (Pi.single α 1) = b α := by
  unfold polynomial_expression_bound_map_of_monomials
  rw [← Finset.insert_erase (Finset.mem_univ α),
    uniformized_polar_family_bound h (Finset.notMem_erase α _) fun i _ => h.smul _ _ (hb i),
    PrimeAverages.finset_sum_character_congr_1 (v := fun _ => (0 : X)) fun i hi => by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), MetricCone.nnreal_zero_smul],
    PrimeAverages.sum_character_const h h.zero, MetricCone.smul_zero_1, box_zero_eq_top, Pi.single_eq_same, one_smul]

theorem bounded_filtration_square_formula (σ : ℕ → ℝ) (hσ : Antitone σ) {r : ℕ} (h0 : ∀ j, r ≤ j → σ j = 0) {i : ℕ} (hi : i ≤ r) :
    ∑ j ∈ Finset.Ico i r, (σ j - σ (j + 1)).toNNReal = (σ i).toNNReal := by
  rw [← Real.toNNReal_sum_of_nonneg fun j _ => sub_nonneg.2 (hσ (Nat.le_succ j)),
    Finset.sum_Ico_eq_sum_range]
  have e := Finset.sum_range_sub' (fun k => σ (i + k)) (r - i)
  simp only [Nat.add_sub_cancel' hi, h0 r le_rfl, sub_zero, add_zero] at e
  rw [← e]
  rfl

theorem abel (h : AdditivePairingCone 𝒦) {d : ℕ → X} (hd : ∀ i, d i ∈ 𝒦) (a : ℕ → ℝ≥0) (n : ℕ) :
    prime_power_fiber_scaling_finset_sum (Finset.range n) (fun j => a j • prime_power_fiber_scaling_finset_sum (Finset.range (j + 1)) d) =
      prime_power_fiber_scaling_finset_sum (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i n, a j) • d i) := by
  have hD : ∀ m, prime_power_fiber_scaling_finset_sum (Finset.range m) d ∈ 𝒦 := fun m => finset_sum_mem_cone h fun i _ => hd i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [PrimeAverages.character_sum_range_succ h (fun i _ => h.smul _ _ (hD _)), ih,
      PrimeAverages.character_sum_range_succ h (fun i _ => h.smul _ _ (hd i))]
    have e1 : prime_power_fiber_scaling_finset_sum (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i (n + 1), a j) • d i) =
        prime_power_fiber_scaling_finset_sum (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i n, a j) • d i) ⊞₂
          prime_power_fiber_scaling_finset_sum (Finset.range n) (fun i => a n • d i) := by
      rw [← PrimeAverages.pair_finset_sum h (fun i _ => h.smul _ _ (hd i)) (fun i _ => h.smul _ _ (hd i))]
      refine PrimeAverages.finset_sum_character_congr_1 fun i hi => ?_
      rw [smul_add_smul_same, Finset.sum_Ico_succ_top (Nat.le_of_lt (Finset.mem_range.1 hi))]
    have e2 : a n • prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) d = prime_power_fiber_scaling_finset_sum (Finset.range n) (fun i => a n • d i) ⊞₂ a n • d n := by
      rw [PrimeAverages.character_sum_range_succ h (fun i _ => hd i), smul_metric_cone_box, PrimeAverages.smul_finset_sum_character]
    rw [e1, e2, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
    exact (h.indep_pair_reassoc (finset_sum_mem_cone h fun i _ => h.smul _ _ (hd i)) (finset_sum_mem_cone h fun i _ => h.smul _ _ (hd i))
      (h.smul _ _ (hd n))).symm

theorem sum_smul_eq_sum_smul_const {σ : Type} [DecidableEq σ] (h : AdditivePairingCone 𝒦) {y : X} (hy : y ∈ 𝒦) (a : σ → ℝ≥0)
    (s : Finset σ) : prime_power_fiber_scaling_finset_sum s (fun j => a j • y) = (∑ j ∈ s, a j) • y := by
  induction s using Finset.induction_on with
  | empty => rw [PrimeAverages.sum_character_empty, Finset.sum_empty, MetricCone.nnreal_zero_smul]
  | insert b s hb ih =>
    rw [uniformized_polar_family_bound h hb fun i _ => h.smul _ _ hy, ih, smul_add_smul_same, Finset.sum_insert hb]

theorem finset_sum_character_smul_add (h : AdditivePairingCone 𝒦) {d e : ℕ → X} (hd : ∀ i, d i ∈ 𝒦) (he : ∀ i, e i ∈ 𝒦) {c : X} (hc : c ∈ 𝒦)
    (σ : ℕ → ℝ) (hσ : Antitone σ) {r : ℕ} (h0 : ∀ j, r ≤ j → σ j = 0) :
    (prime_power_fiber_scaling_finset_sum (Finset.range r) fun j => (σ j).toNNReal • (d j ⊞₂ e j)) ⊞₂
        ((prime_power_fiber_scaling_finset_sum (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) ⊞₂ (σ 0).toNNReal • c) =
      prime_power_fiber_scaling_finset_sum (Finset.range r) fun j =>
        (σ j - σ (j + 1)).toNNReal • (prime_power_fiber_scaling_finset_sum (Finset.range (j + 1)) d ⊞₂ (prime_power_fiber_scaling_finset_sum (Finset.range r) e ⊞₂ c)) := by
  have hE : prime_power_fiber_scaling_finset_sum (Finset.range r) e ∈ 𝒦 := finset_sum_mem_cone h fun i _ => he i
  have hY : prime_power_fiber_scaling_finset_sum (Finset.range r) e ⊞₂ c ∈ 𝒦 := h.box _ hE _ hc
  have hD : ∀ m, prime_power_fiber_scaling_finset_sum (Finset.range m) d ∈ 𝒦 := fun m => finset_sum_mem_cone h fun i _ => hd i
  have hpos : ∀ j, 0 ≤ σ j := fun j => by
    rcases le_total r j with hj | hj
    · rw [h0 j hj]
    · exact (h0 r le_rfl).symm.le.trans (hσ hj)
  have projection_relations_vanish : (prime_power_fiber_scaling_finset_sum (Finset.range r) fun j =>
        (σ j - σ (j + 1)).toNNReal • (prime_power_fiber_scaling_finset_sum (Finset.range (j + 1)) d ⊞₂ (prime_power_fiber_scaling_finset_sum (Finset.range r) e ⊞₂ c))) =
      (prime_power_fiber_scaling_finset_sum (Finset.range r) fun i => (σ i).toNNReal • d i) ⊞₂
        (σ 0).toNNReal • (prime_power_fiber_scaling_finset_sum (Finset.range r) e ⊞₂ c) := by
    rw [PrimeAverages.finset_sum_character_congr_1 (v := fun j => (σ j - σ (j + 1)).toNNReal • prime_power_fiber_scaling_finset_sum (Finset.range (j + 1)) d ⊞₂
        (σ j - σ (j + 1)).toNNReal • (prime_power_fiber_scaling_finset_sum (Finset.range r) e ⊞₂ c)) fun j _ => smul_metric_cone_box _ _ _,
      PrimeAverages.pair_finset_sum h (fun j _ => h.smul _ _ (hD _)) (fun j _ => h.smul _ _ hY), abel h hd,
      sum_smul_eq_sum_smul_const h hY, Finset.range_eq_Ico, bounded_filtration_square_formula σ hσ h0 (Nat.zero_le r), ← Finset.range_eq_Ico]
    congr 1
    exact PrimeAverages.finset_sum_character_congr_1 fun i hi =>
      by rw [bounded_filtration_square_formula σ hσ h0 (Nat.le_of_lt (Finset.mem_range.1 hi))]
  rw [projection_relations_vanish, smul_metric_cone_box, PrimeAverages.smul_finset_sum_character]
  rw [PrimeAverages.finset_sum_character_congr_1 (v := fun j => (σ j).toNNReal • d j ⊞₂ (σ j).toNNReal • e j) fun j _ => smul_metric_cone_box _ _ _,
    PrimeAverages.pair_finset_sum h (fun j _ => h.smul _ _ (hd j)) (fun j _ => h.smul _ _ (he j))]
  have scaled_pairing_coeff_square_bound : (prime_power_fiber_scaling_finset_sum (Finset.range r) fun j => (σ j).toNNReal • e j) ⊞₂
      (prime_power_fiber_scaling_finset_sum (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) =
      prime_power_fiber_scaling_finset_sum (Finset.range r) fun j => (σ 0).toNNReal • e j := by
    rw [← PrimeAverages.pair_finset_sum h (fun j _ => h.smul _ _ (he j)) (fun j _ => h.smul _ _ (he j))]
    refine PrimeAverages.finset_sum_character_congr_1 fun j _ => ?_
    rw [smul_add_smul_same, ← Real.toNNReal_add (hpos j) (sub_nonneg.2 (hσ (Nat.zero_le j))), add_sub_cancel]
  have hA : (prime_power_fiber_scaling_finset_sum (Finset.range r) fun j => (σ j).toNNReal • d j) ∈ 𝒦 := finset_sum_mem_cone h fun j _ => h.smul _ _ (hd j)
  have hB : (prime_power_fiber_scaling_finset_sum (Finset.range r) fun j => (σ j).toNNReal • e j) ∈ 𝒦 := finset_sum_mem_cone h fun j _ => h.smul _ _ (he j)
  have hC : (prime_power_fiber_scaling_finset_sum (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) ∈ 𝒦 :=
    finset_sum_mem_cone h fun j _ => h.smul _ _ (he j)
  rw [h.indep_pair_reassoc hA hB (h.box _ hC _ (h.smul _ _ hc)), ← h.indep_pair_reassoc hB hC (h.smul _ _ hc), scaled_pairing_coeff_square_bound]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1.FiniteEnumeration

end
