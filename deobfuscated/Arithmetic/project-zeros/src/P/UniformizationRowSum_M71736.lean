module

public import P.UniformizationRowSum_M01645
public import P.ConeOfNonnegativeFamily_M90789
public import P.HomogeneousFormBound_M62594
public import P.TraceObservableEquivalence_M90421
public import P.InnerProductBoundAdd_M21425

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PrimeModulus_3
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone com_125

def optional_place_transition {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) (C : Finset κ) (τ : T) : ℕ → ℝ → ℝ≥0 := ∑ l ∈ C, a (l, τ)

theorem optional_place_transition_eq_sum {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) (C : Finset κ) (τ : T) (m : ℕ) (μ : ℝ) :
    optional_place_transition a C τ m μ = ∑ l ∈ C, a (l, τ) m μ := by
  simp [optional_place_transition, Finset.sum_apply]

theorem optional_place_transition_mono {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) {C C' : Finset κ} (h : C ⊆ C') (τ : T) (m : ℕ)
    (μ : ℝ) : optional_place_transition a C τ m μ ≤ optional_place_transition a C' τ m μ := by
  rw [optional_place_transition_eq_sum, optional_place_transition_eq_sum]
  exact Finset.sum_le_sum_of_subset h

theorem optional_transition_disjoint_union {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0) {C C' : Finset κ} (h : Disjoint C C')
    (τ : T) : optional_place_transition a (C ∪ C') τ = optional_place_transition a C τ + optional_place_transition a C' τ := by
  simp only [optional_place_transition]
  exact Finset.sum_union h

theorem measurable_rescaling_bound {n : ℕ} {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, nonnegative_function_family_bound n (a i))
    (C : Finset κ) (τ : T) : nonnegative_function_family_bound n (optional_place_transition a C τ) := by
  unfold optional_place_transition
  induction C using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    obtain ⟨h1, ⟨A, hA⟩, h3, h4⟩ := ha (k, τ)
    obtain ⟨g1, ⟨B, hB⟩, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := ih
    refine ⟨fun m => (h1 m).add (g1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
      fun m μ => add_le_add (h3 m μ) (lift_compatibility_of_intertwining m μ), fun m hm => ?_⟩
    rw [Pi.add_apply, h4 m hm, level_subgroup_of_matrix_and_polynomial m hm, add_zero]

theorem uniformization_row_sum {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {Y : characteristic_locus → σ → ZMod m}
    (h : siegel_uniformization_1 Y) (α : σ) : siegel_uniformization_1 fun ω => Y ω α :=
  ((joint_iff_marginals_and_independence (E := fun α ω => Y ω α)).1 h).1 α

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}

include S in
theorem cone_inner_zero_left [NeZero (p ^ n)] {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) {c : ℕ → ℝ → ℝ≥0}
    (hc : nonnegative_function_family_bound n c) : com_125.Cone.sum_100 p n 0 c = 0 := by
  have h0 : nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rw [← com_125.Cone.bilinear_sum_filtration_increments S h0 hc hE, com_125.Cone.sum_filtration_increments_zero_1 S hE, bilinear_form_zero_left]

include S in
theorem cone_of_nonnegative_family_1 [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, nonnegative_function_family_bound n (a i)) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) (C : Finset κ) (τ : T)
    {c : ℕ → ℝ → ℝ≥0} (hc : nonnegative_function_family_bound n c) :
    com_125.Cone.sum_100 p n (optional_place_transition a C τ) c = ∑ l ∈ C, com_125.Cone.sum_100 p n (a (l, τ)) c := by
  induction C using Finset.induction_on with
  | empty => simpa [optional_place_transition] using cone_inner_zero_left S hE hc
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih]
    have h := com_125.inner_product_bound_add (p := p) (ha (k, τ)) (measurable_rescaling_bound a ha s τ) hc
    have he : optional_place_transition a (insert k s) τ = fun i μ => a (k, τ) i μ + optional_place_transition a s τ i μ := by
      funext i μ
      simp [optional_place_transition, Finset.sum_insert hk, Finset.sum_apply]
    rw [he]
    exact h

include S in
theorem orthogonal_family_uniform_estimate [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, nonnegative_function_family_bound n (a i)) (h_loc_2977 : ∀ k l τ, k ≠ l → com_125.Cone.sum_100 p n (a (k, τ)) (a (l, τ)) = 0)
    {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) (C C' : Finset κ) (τ : T) :
    com_125.Cone.sum_100 p n (optional_place_transition a C τ) (optional_place_transition a C' τ) = ∑ l ∈ C ∩ C', com_125.Cone.sum_100 p n (a (l, τ)) (a (l, τ)) := by
  rw [cone_of_nonnegative_family_1 S a ha hE C τ (measurable_rescaling_bound a ha C' τ), ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [com_125.inner_product_bound_comm, cone_of_nonnegative_family_1 S a ha hE C' τ (ha (l, τ))]
  split_ifs with h
  · exact Finset.sum_eq_single_of_mem l h fun l' _ eva_108 => h_loc_2977 l' l τ eva_108
  · exact Finset.sum_eq_zero fun l' hl' => h_loc_2977 l' l τ fun e => h (e ▸ hl')

theorem residue_vectors_orthogonal [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, nonnegative_function_family_bound n (a i))
    (h_loc_2977 : ∀ k l τ, k ≠ l → com_125.Cone.sum_100 p n (a (k, τ)) (a (l, τ)) = 0)
    {E : T → characteristic_locus → ZMod (p ^ n)} (hE : ∀ τ, siegel_uniformization_1 (E τ)) {Y : characteristic_locus → κ × T → ZMod (p ^ n)} (hY : siegel_uniformization_1 Y)
    (C C' : κ × T → Finset κ) :
    matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (C α) α.2) Y) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (C' α) α.2) Y) =
      ∑ α : κ × T, ∑ l ∈ C α ∩ C' α, com_125.Cone.sum_100 p n (a (l, α.2)) (a (l, α.2)) := by
  rw [com_125.Cone.bilinear_form_eq_sum S (fun α => measurable_rescaling_bound a ha _ _) (fun α => measurable_rescaling_bound a ha _ _) hY]
  exact Finset.sum_congr rfl fun α _ => orthogonal_family_uniform_estimate S a ha h_loc_2977 (hE α.2) _ _ _

include S in
theorem optional_transition_diagonal_sum [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, nonnegative_function_family_bound n (a i)) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) (C : Finset κ) (τ : T) :
    com_125.Cone.paired_integrals_eq_diagonal p n (optional_place_transition a C τ) = ∑ l ∈ C, com_125.Cone.paired_integrals_eq_diagonal p n (a (l, τ)) := by
  induction C using Finset.induction_on with
  | empty =>
    have h0 : optional_place_transition a (∅ : Finset κ) τ = 0 := by simp [optional_place_transition]
    rw [Finset.sum_empty, ← com_125.Cone.filtration_pairing_eq_diagonal_1 S (measurable_rescaling_bound a ha ∅ τ) hE, h0, com_125.Cone.sum_filtration_increments_zero_1 S hE, bilinear_form_zero_right]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih]
    have hx := com_125.Cone.equivariant_sum_filtration_increments S (ha (k, τ))
    have hy := com_125.Cone.equivariant_sum_filtration_increments S (measurable_rescaling_bound a ha s τ)
    have he : optional_place_transition a (insert k s) τ = a (k, τ) + optional_place_transition a s τ := by simp [optional_place_transition, Finset.sum_insert hk]
    rw [← com_125.Cone.filtration_pairing_eq_diagonal_1 S (measurable_rescaling_bound a ha _ τ) hE, he, com_125.Cone.add_head_shift S (ha _) (measurable_rescaling_bound a ha s τ) hE,
      ← com_125.Cone.filtration_pairing_eq_diagonal_1 S (ha (k, τ)) hE, ← com_125.Cone.filtration_pairing_eq_diagonal_1 S (measurable_rescaling_bound a ha s τ) hE]
    have h2 := (com_125.Cone.bilinear_form_list_fold hE id [sum_filtration_increments S n (a (k, τ)) E, sum_filtration_increments S n (optional_place_transition a s τ) E] (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      exacts [hx.eqv.exists_base_coordinates_of_galois_stable_line hE, hy.eqv.exists_base_coordinates_of_galois_stable_line hE])).2
    simpa using h2

theorem valuation_increment_pairing [NeZero (p ^ n)] {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ} (int_109 : siegel_uniformization_1 Z)
    {c : ℕ → ℝ → ℝ≥0} (hc : nonnegative_function_family_bound n c) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) (h_subset_72 : observable_relation E Z) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W Z) (sum_filtration_increments S n c E) = com_125.Cone.paired_integrals_eq_diagonal p n c := by
  obtain ⟨m, Y, h_loc_17103, h1, h2⟩ := com_125.Cone.trace_observable_equivalence int_109 hE h_subset_72
  rw [valuation_matrix_eq_of_same_fibers h2 h1]
  exact com_125.Cone.filtration_pairing_eq_diagonal S hc hE h_loc_17103

theorem uniform_pair_nonneg [NeZero (p ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, nonnegative_function_family_bound n (A α)) (hB : ∀ α, nonnegative_function_family_bound n (B α)) {Y Y' : characteristic_locus → σ → ZMod (p ^ n)} (hY : siegel_uniformization_1 Y)
    (hY' : siegel_uniformization_1 Y') : 0 ≤ matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n A Y) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n B Y') := by
  have hP : admissible_parameter (com_125.Cone.homogeneous_mem_span_of_degree_gt S n A Y) := (com_125.Cone.bounded_parameter_of_uniform S hA hY).parameter_condition_of_local hY.1
  show 0 ≤ matrix_family_bilinear_form _ (prime_power_fiber_scaling_finset_sum Finset.univ fun α => sum_filtration_increments S n (B α) fun ω => Y' ω α)
  refine le_trans (Finset.sum_nonneg fun α _ => ?_) (Ari_102.PrimeLocalAnalysis.sum_bilinear_form_le (com_125.Cone.homogeneous_mem_span_of_degree_gt S n A Y) Finset.univ
    fun α => sum_filtration_increments S n (B α) fun ω => Y' ω α)
  rw [matrix_family_pairing_comm]
  exact com_125.Cone.pairing_increments_nonneg S (hB α) (uniformization_row_sum hY' α) hP

theorem sum_except_fiber_add {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] (k : κ) (f : T → ℝ) :
    ∑ α : κ × T, (if α.1 = k then 0 else f α.2) + ∑ τ, f τ = (Fintype.card κ : ℝ) * ∑ τ, f τ := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ i : κ, ∑ τ, (if i = k then (0 : ℝ) else f τ) = (∑ τ, f τ) - if i = k then ∑ τ, f τ else 0 := by
    intro i
    split_ifs <;> simp
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PrimeModulus_3
