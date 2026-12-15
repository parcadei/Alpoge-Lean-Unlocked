module
public import P.ComapTrivialOrDiscrete_M78747

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteIndexData.IsometricOrbits
open Ari_102 Ari_102.PrimeLocalAnalysis

section Metric

variable {X : Type} [MetricSpace X] [MulAction residue_coordinate_space X] [IsIsometricSMul residue_coordinate_space X]

theorem dist_inv_smul_self (c : residue_coordinate_space) (u : X) : dist (c⁻¹ • u) u = dist (c • u) u := by
  calc dist (c⁻¹ • u) u = dist (c • c⁻¹ • u) (c • u) := (dist_smul c (c⁻¹ • u) u).symm
    _ = dist u (c • u) := by rw [smul_inv_smul]
    _ = dist (c • u) u := dist_comm _ _

theorem dist_conjugate_smul_le (ς b : residue_coordinate_space) {u : X} (hb : b • u = u) : dist ((ς * b * ς⁻¹) • u) u ≤ 2 * dist (ς • u) u := by
  have e1 : dist ((ς * b * ς⁻¹) • u) (ς • u) = dist (ς⁻¹ • u) u := by
    rw [mul_smul, mul_smul, dist_smul]
    calc dist (b • ς⁻¹ • u) u = dist (b • ς⁻¹ • u) (b • u) := by rw [hb]
      _ = dist (ς⁻¹ • u) u := dist_smul b (ς⁻¹ • u) u
  calc dist ((ς * b * ς⁻¹) • u) u ≤ dist ((ς * b * ς⁻¹) • u) (ς • u) + dist (ς • u) u := dist_triangle _ _ _
    _ = 2 * dist (ς • u) u := by rw [e1, dist_inv_smul_self]; ring

theorem dist_commutator_smul_le (π c : residue_coordinate_space) {u : X} (hπ : π • u = u) :
    dist ((π⁻¹ * c⁻¹ * π * c) • u) u ≤ 2 * dist (c • u) u := by
  have hπ' : π⁻¹ • u = u := by rw [inv_smul_eq_iff, hπ]
  simp only [mul_smul]
  have e1 : dist (π⁻¹ • c⁻¹ • π • c • u) u = dist (c⁻¹ • π • c • u) u := by
    have e := dist_smul π⁻¹ (c⁻¹ • π • c • u) u
    rwa [hπ'] at e
  have e2 : dist (c⁻¹ • π • c • u) (c⁻¹ • u) = dist (c • u) u := by
    rw [dist_smul]
    have e := dist_smul π (c • u) u
    rwa [hπ] at e
  rw [e1]
  calc dist (c⁻¹ • π • c • u) u ≤ dist (c⁻¹ • π • c • u) (c⁻¹ • u) + dist (c⁻¹ • u) u := dist_triangle _ _ _
    _ = 2 * dist (c • u) u := by rw [e2, dist_inv_smul_self]; ring

end Metric

section DisjointConjugateSupports

def top (F : Finset prime_measure_index) : ℕ := F.sup (fun m : prime_measure_index => m.2) + 1

theorem not_mem_of_top_le {F : Finset prime_measure_index} {n : prime_measure_index} (h : top F ≤ n.2) : n ∉ F := fun hn => by
  have := Finset.le_sup (f := fun m : prime_measure_index => m.2) hn
  unfold top at h
  exact Nat.not_succ_le_self _ (h.trans this)

variable {G : Type} [AddCommGroup G] [Fintype G]

def norm_lt_one_of_trace_bounds (F : Finset prime_measure_index) (s : ℕ) (α : G) : prime_measure_index := (s, top F + (Fintype.equivFin G α : ℕ))

def enlarge_prime_indices (G : Type) [Fintype G] (F : Finset prime_measure_index) (s : ℕ) : Finset prime_measure_index :=
  Finset.univ.image fun α : G => ((s, top F + (Fintype.equivFin G α : ℕ)) : prime_measure_index)

def scaled_pair_sum (F : Finset prime_measure_index) (n : prime_measure_index) : G :=
  (Fintype.equivFin G).symm ⟨(n.2 - top F) % Fintype.card G, Nat.mod_lt _ Fintype.card_pos⟩

theorem scaled_pair_sum_section (F : Finset prime_measure_index) (s : ℕ) (α : G) : scaled_pair_sum F (norm_lt_one_of_trace_bounds F s α) = α := by
  unfold scaled_pair_sum norm_lt_one_of_trace_bounds
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Fintype.equivFin G α).2])

omit [AddCommGroup G] in
theorem trace_index_mem (F : Finset prime_measure_index) (s : ℕ) (α : G) : norm_lt_one_of_trace_bounds F s α ∈ enlarge_prime_indices G F s :=
  Finset.mem_image_of_mem _ (Finset.mem_univ α)

omit [AddCommGroup G] in
theorem section_not_mem (F : Finset prime_measure_index) (s : ℕ) (α : G) : norm_lt_one_of_trace_bounds F s α ∉ F :=
  not_mem_of_top_le (by simp [norm_lt_one_of_trace_bounds])

omit [AddCommGroup G] in
theorem exists_trace_index_of_mem {F : Finset prime_measure_index} {s : ℕ} {n : prime_measure_index} (h : n ∈ enlarge_prime_indices G F s) : ∃ α : G, norm_lt_one_of_trace_bounds F s α = n := by
  obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 h
  exact ⟨α, rfl⟩

omit [AddCommGroup G] in
theorem fresh_index_not_mem {F : Finset prime_measure_index} {s : ℕ} {n : prime_measure_index} (h : n ∈ enlarge_prime_indices G F s) : n ∉ F := by
  obtain ⟨α, rfl⟩ := exists_trace_index_of_mem h
  exact section_not_mem F s α

omit [AddCommGroup G] in
theorem size_eq_add_two_of_mem {F : Finset prime_measure_index} {s : ℕ} {n : prime_measure_index} (h : n ∈ enlarge_prime_indices G F s) : SizedAtLeastTwo.size n = s + 2 := by
  obtain ⟨α, rfl⟩ := exists_trace_index_of_mem h
  rfl

end DisjointConjugateSupports

section valuation_tower_compatibility_4

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : Type} [Group Q] [Fintype Q]
  (F : Finset prime_measure_index) (s : ℕ) (hs : s + 2 = Fintype.card Q) (hf : G → Q)

def size_index_equiv (n : prime_measure_index) (hn : SizedAtLeastTwo.size n = s + 2) : Fin (SizedAtLeastTwo.size n) ≃ Q :=
  (finCongr (hn.trans hs)).trans (Fintype.equivFin Q).symm

def weight_sequence_coordinate (ω : characteristic_locus) (α : G) : Q := size_index_equiv s hs (norm_lt_one_of_trace_bounds F s α) rfl (ω (norm_lt_one_of_trace_bounds F s α))

def index_permutation (x : G) (n : prime_measure_index) : Equiv.Perm (Fin (SizedAtLeastTwo.size n)) :=
  if h : n ∈ enlarge_prime_indices G F s then (size_index_equiv s hs n (size_eq_add_two_of_mem h)).symm.permCongr (Equiv.mulRight (hf (x - scaled_pair_sum F n)))
  else 1

theorem coordinate_eq_one_off_image (x : G) {n : prime_measure_index} (h : n ∉ enlarge_prime_indices G F s) : index_permutation F s hs hf x n = 1 := dif_neg h

def finite_polynomial_system_estimate (a : characteristic_locus → G) (ha : ∀ ω ω', (∀ n ∉ enlarge_prime_indices G F s, ω n = ω' n) → a ω = a ω') : Equiv.Perm characteristic_locus :=
  bounded_weighted_family_estimate (enlarge_prime_indices G F s) (fun ω => index_permutation F s hs hf (a ω)) (fun _ _ hn => coordinate_eq_one_off_image F s hs hf _ hn)
    (fun ω ω' h => congrArg (index_permutation F s hs hf) (ha ω ω' h))

variable {a : characteristic_locus → G} {ha : ∀ ω ω', (∀ n ∉ enlarge_prime_indices G F s, ω n = ω' n) → a ω = a ω'}

theorem paired_transvection_apply (ω : characteristic_locus) (n : prime_measure_index) : finite_polynomial_system_estimate F s hs hf a ha ω n = index_permutation F s hs hf (a ω) n (ω n) := rfl

theorem coordinate_equiv_symm_apply (ω : characteristic_locus) (n : prime_measure_index) :
    (finite_polynomial_system_estimate F s hs hf a ha).symm ω n = (index_permutation F s hs hf (a ω) n).symm (ω n) := rfl

theorem update_apply_of_not_mem_1 (ω : characteristic_locus) {n : prime_measure_index} (h : n ∉ enlarge_prime_indices G F s) : finite_polynomial_system_estimate F s hs hf a ha ω n = ω n :=
  family_eq_self_off_set ω h

theorem weight_sequence_shift_apply (ω : characteristic_locus) (α : G) :
    weight_sequence_coordinate F s hs (finite_polynomial_system_estimate F s hs hf a ha ω) α = weight_sequence_coordinate F s hs ω α * hf (a ω - α) := by
  simp only [weight_sequence_coordinate, paired_transvection_apply, index_permutation, dif_pos (trace_index_mem F s α), Equiv.permCongr_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, Equiv.coe_mulRight, scaled_pair_sum_section]

theorem weight_coordinate_congr {ω ω' : characteristic_locus} (h : ∀ n ∈ enlarge_prime_indices G F s, ω n = ω' n) : weight_sequence_coordinate (G := G) F s hs ω = weight_sequence_coordinate F s hs ω' := by
  funext α
  unfold weight_sequence_coordinate
  rw [h _ (trace_index_mem F s α)]

end valuation_tower_compatibility_4

section Core

variable {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem exists_periodic_model {I J I' : Finset prime_measure_index} (hIJ : Disjoint I J) (h_le_57 : Disjoint I I') (h_arg_13703 : Disjoint J I')
    {T : characteristic_locus → Γ} (hT : (FilteredNilpotentGenerators.extract_weighted_indices I).Is T) {A : characteristic_locus → G} (h_loc_16765 : DependsOn A (J : Set prime_measure_index)) {ι : Γ → G}
    (hι : Function.Injective ι) {ς : residue_coordinate_space} (h_arg_11528 : Renaming ς.1 (I ∪ J))
    (h_loc_19272 : prime_power_lift_condition_reindex ς A = fun ω => A ω + ι (T ω)) {g : residue_coordinate_space} (hg : PartialRenaming g I I') :
    ∃ π b : residue_coordinate_space, (∃ S : Finset prime_measure_index, Renaming π.1 S ∧ Disjoint I S) ∧
      (∃ S : Finset prime_measure_index, Renaming b.1 S ∧ Disjoint I S) ∧ g = π⁻¹ * (ς * b * ς⁻¹)⁻¹ * π * (ς * b * ς⁻¹) := by
  classical
  by_cases hQ : Fintype.card (Equiv.Perm (prime_measure_product I')) ≤ 1
  · have hsub : Subsingleton (Equiv.Perm (prime_measure_product I')) := Fintype.card_le_one_iff_subsingleton.1 hQ
    have hg1 : g = 1 := by
      refine Subtype.ext (Equiv.ext fun ω => ?_)
      rw [hg.coordinate_projection_reconstruction, Subsingleton.elim (com_108 hg ω) 1]
      exact flat_bound_coordinate_projection I' ω
    refine ⟨1, 1, ⟨∅, Renaming.tendsto_of_flat_valuation_transfer _, Finset.disjoint_empty_right _⟩,
      ⟨∅, Renaming.tendsto_of_flat_valuation_transfer _, Finset.disjoint_empty_right _⟩, ?_⟩
    rw [hg1]
    group
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s + 2 = Fintype.card (Equiv.Perm (prime_measure_product I')) :=
    ⟨Fintype.card (Equiv.Perm (prime_measure_product I')) - 2, by omega⟩
  set F : Finset prime_measure_index := I ∪ J ∪ I'
  set K : Finset prime_measure_index := enlarge_prime_indices G F s
  have hKI : ∀ n ∈ K, n ∉ I := fun n hn h => fresh_index_not_mem hn (by simp [F, h])
  have h_loc_11169 : ∀ n ∈ K, n ∉ J := fun n hn h => fresh_index_not_mem hn (by simp [F, h])
  have h_mem_863 : ∀ n ∈ K, n ∉ I' := fun n hn h => fresh_index_not_mem hn (by simp [F, h])
  have h_loc_20356 : DependsOn T (I : Set prime_measure_index) := FiniteMeasureModels.depends_on_of_finite_support hT
  have exists_det_difference_representation : Setoid.ker T = exists_integral_tuple_of_valuation_bound I := FiniteMeasureModels.is_iff_ker_eq.1 hT
  let hf : G → Equiv.Perm (prime_measure_product I') := fun x => if h : ∃ ω, ι (T ω) = x then com_108 hg h.choose else 1
  have product_bound_eq_shifted_sum : ∀ ω, hf (ι (T ω)) = com_108 hg ω := by
    intro ω
    have hex : ∃ ω', ι (T ω') = ι (T ω) := ⟨ω, rfl⟩
    simp only [hf, dif_pos hex]
    apply hg.comap_congr
    have e : T hex.choose = T ω := hι hex.choose_spec
    have pairing_neg_left : (exists_integral_tuple_of_valuation_bound I) hex.choose ω := by
      rw [← exists_det_difference_representation]
      exact e
    exact invariant_pair_approximation_iff.1 pairing_neg_left
  have h_ne_zero_861 : ∀ ω ω', (∀ n ∉ K, ω n = ω' n) → A ω = A ω' := fun ω ω' h =>
    h_loc_16765 fun i hi => h i fun hk => h_loc_11169 i hk hi
  let a₁ : characteristic_locus → G := fun ω => A ω + ι (T ω)
  have hA1 : ∀ ω ω', (∀ n ∉ K, ω n = ω' n) → a₁ ω = a₁ ω' := fun ω ω' h => by
    simp only [a₁]
    rw [h_ne_zero_861 ω ω' h, h_loc_20356 fun i hi => h i fun hk => hKI i hk hi]
  let β := finite_polynomial_system_estimate F s hs hf A h_ne_zero_861
  let β' := finite_polynomial_system_estimate F s hs hf a₁ hA1
  let Φ : characteristic_locus → Equiv.Perm (prime_measure_product I') := fun ω => weight_sequence_coordinate F s hs ω (A ω)
  have hΦ : ∀ ω ω', (∀ n ∉ I', ω n = ω' n) → Φ ω = Φ ω' := fun ω ω' h => by
    simp only [Φ]
    rw [weight_coordinate_congr F s hs fun n hn => h n (h_mem_863 n hn), h_loc_16765 fun i hi => h i fun hk => Finset.disjoint_left.1 h_arg_13703 hi hk]
  let π := semilinear_degree_transfer I' Φ hΦ
  have h_mem_1689 : Renaming β (J ∪ K) :=
    renaming_of_bounded_family Finset.subset_union_right fun ω ω' h =>
      congrArg (index_permutation F s hs hf) (h_loc_16765 fun i hi => h i (Finset.mem_union_left _ hi))
  have h_mem_2443 : Renaming π (J ∪ K ∪ I') := by
    refine renaming_of_degree_transfer Finset.subset_union_right fun ω ω' h => ?_
    simp only [Φ]
    rw [weight_coordinate_congr F s hs fun n hn => h n (Finset.mem_union_left _ (Finset.mem_union_right _ hn)),
      h_loc_16765 fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_left _ hi))]
  let b : residue_coordinate_space := ⟨β, J ∪ K, h_mem_1689⟩
  let h_loc_22981 : residue_coordinate_space := ⟨π, J ∪ K ∪ I', h_mem_2443⟩
  have h_loc_15503 : Disjoint I (J ∪ K) := Finset.disjoint_union_right.2 ⟨hIJ, Finset.disjoint_left.2 fun n hn hk => hKI n hk hn⟩
  have hconj : (ς * b * ς⁻¹).1 = β' := by
    refine Equiv.ext fun ω => funext fun n => ?_
    show ς.1 (β (ς.1.symm ω)) n = β' ω n
    have hoff : ∀ (x : characteristic_locus) (k : prime_measure_index), k ∉ I ∪ J → ς.1 x k = x k := fun x k hk => uniform_criterion_iff_congruent.1 (h_arg_11528.1 x) k hk
    have h_loc_8203 : ∀ (x : characteristic_locus) (k : prime_measure_index), k ∉ I ∪ J → ς.1.symm x k = x k := fun x k hk =>
      uniform_criterion_iff_congruent.1 (h_arg_11528.exi_104.1 x) k hk
    by_cases hn : n ∈ I ∪ J
    · have hlo_169 : n ∉ K := fun hk => by
        rcases Finset.mem_union.1 hn with h | h
        · exact hKI n hk h
        · exact h_loc_11169 n hk h
      have e1 : ∀ k ∈ I ∪ J, β (ς.1.symm ω) k = ς.1.symm ω k := fun k hk => by
        apply update_apply_of_not_mem_1
        intro hk'
        rcases Finset.mem_union.1 hk with h | h
        · exact hKI k hk' h
        · exact h_loc_11169 k hk' h
      rw [invariant_pair_approximation_iff.1 (h_arg_11528.2 _ _ (invariant_pair_approximation_iff.2 e1)) n hn, Equiv.apply_symm_apply, update_apply_of_not_mem_1 _ _ _ _ _ hlo_169]
    · have hA' : A (ς.1.symm ω) = a₁ ω := congrFun h_loc_19272 ω
      rw [hoff _ n hn, paired_transvection_apply, paired_transvection_apply, hA', h_loc_8203 ω n hn]
  have h_loc_15247 : ∀ ω, π.symm (β'.symm (π (β' ω))) = g.1 ω := by
    intro ω
    have h1 : ∀ n ∉ K, β' ω n = ω n := fun n hn => update_apply_of_not_mem_1 _ _ _ _ ω hn
    have h_loc_22436 : A (β' ω) = A ω := h_ne_zero_861 _ _ h1
    have pol_110 : T (β' ω) = T ω := h_loc_20356 fun i hi => h1 i fun hk => hKI i hk hi
    have hx1 : fin_110 I' (β' ω) = fin_110 I' ω := funext fun m => h1 m.1 fun hk => h_mem_863 m.1 hk m.2
    have dedekind_valuation : weight_sequence_coordinate F s hs (β' ω) (A ω) = weight_sequence_coordinate F s hs ω (A ω) * com_108 hg ω := by
      rw [weight_sequence_shift_apply]
      simp only [a₁, add_sub_cancel_left, product_bound_eq_shifted_sum]
    have h2 : π (β' ω) = flat_bound_of_surjective_tests I' (β' ω) ((weight_sequence_coordinate F s hs ω (A ω) * com_108 hg ω) (fin_110 I' ω)) := by
      show flat_bound_of_surjective_tests I' (β' ω) (weight_sequence_coordinate F s hs (β' ω) (A (β' ω)) (fin_110 I' (β' ω))) = _
      rw [h_loc_22436, dedekind_valuation, hx1]
    have h3 : β'.symm (π (β' ω)) = flat_bound_of_surjective_tests I' ω ((weight_sequence_coordinate F s hs ω (A ω) * com_108 hg ω) (fin_110 I' ω)) := by
      have ha : a₁ (π (β' ω)) = a₁ ω := by
        rw [← hA1 _ _ h1]
        simp only [a₁]
        rw [h2, h_loc_16765 fun i hi => update_apply_of_not_mem _ _ fun h => Finset.disjoint_left.1 h_arg_13703 hi h,
          h_loc_20356 fun i hi => update_apply_of_not_mem _ _ fun h => Finset.disjoint_left.1 h_le_57 hi h]
      funext n
      rw [coordinate_equiv_symm_apply, ha]
      by_cases h_loc_22487 : n ∈ I'
      · have hlo_169 : n ∉ K := fun hk => h_mem_863 n hk h_loc_22487
        rw [coordinate_eq_one_off_image F s hs hf _ hlo_169, h2, extend_apply_of_mem _ _ h_loc_22487, extend_apply_of_mem _ _ h_loc_22487]
        rfl
      · rw [h2, update_apply_of_not_mem _ _ h_loc_22487, update_apply_of_not_mem _ _ h_loc_22487, paired_transvection_apply, Equiv.symm_apply_apply]
    rw [h3, hg.coordinate_projection_reconstruction]
    show flat_bound_of_surjective_tests I' (flat_bound_of_surjective_tests I' ω _) ((weight_sequence_coordinate F s hs (flat_bound_of_surjective_tests I' ω _) (A (flat_bound_of_surjective_tests I' ω _))).symm (fin_110 I' (flat_bound_of_surjective_tests I' ω _))) = _
    rw [weight_coordinate_congr F s hs (fun n hn => update_apply_of_not_mem _ _ fun h => h_mem_863 n hn h),
      h_loc_16765 fun i hi => update_apply_of_not_mem _ _ fun h => Finset.disjoint_left.1 h_arg_13703 hi h, projection_update, update_update,
      Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
  refine ⟨h_loc_22981, b, ⟨J ∪ K ∪ I', h_mem_2443, Finset.disjoint_union_right.2 ⟨h_loc_15503, h_le_57⟩⟩, ⟨J ∪ K, h_mem_1689, h_loc_15503⟩, ?_⟩
  generalize hc : ς * b * ς⁻¹ = c at hconj
  refine Subtype.ext (Equiv.ext fun ω => ?_)
  show g.1 ω = π.symm (c.1.symm (π (c.1 ω)))
  rw [hconj]
  exact (h_loc_15247 ω).symm

theorem isometric_weighted_index_estimate {X : Type} [MetricSpace X] [MulAction residue_coordinate_space X] [IsIsometricSMul residue_coordinate_space X]
    {I J I' : Finset prime_measure_index} (hIJ : Disjoint I J) (h_le_57 : Disjoint I I') (h_arg_13703 : Disjoint J I')
    {T : characteristic_locus → Γ} (hT : (FilteredNilpotentGenerators.extract_weighted_indices I).Is T) {A : characteristic_locus → G} (h_loc_16765 : DependsOn A (J : Set prime_measure_index)) {ι : Γ → G}
    (hι : Function.Injective ι) {ς : residue_coordinate_space} (h_arg_11528 : Renaming ς.1 (I ∪ J))
    (h_loc_19272 : prime_power_lift_condition_reindex ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : supported_on_variables I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ)
    {g : residue_coordinate_space} (hg : PartialRenaming g I I') : dist (g • u) u ≤ 4 * δ := by
  obtain ⟨π, b, ⟨S, hS, hIS⟩, ⟨S', hS', h_arg_102⟩, rfl⟩ := exists_periodic_model hIJ h_le_57 h_arg_13703 hT h_loc_16765 hι h_arg_11528 h_loc_19272 hg
  have hπ : π • u = u := hu π S hS hIS
  have hb : b • u = u := hu b S' hS' h_arg_102
  calc dist ((π⁻¹ * (ς * b * ς⁻¹)⁻¹ * π * (ς * b * ς⁻¹)) • u) u ≤ 2 * dist ((ς * b * ς⁻¹) • u) u :=
        dist_commutator_smul_le π _ hπ
    _ ≤ 2 * (2 * dist (ς • u) u) := by gcongr; exact dist_conjugate_smul_le ς b hb
    _ ≤ 4 * δ := by linarith

end Core

end ExtendedRiemannHypothesis_1.FiniteIndexData.IsometricOrbits
