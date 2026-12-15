module

public import P.Core_M98568

import P.MulVolumeBallLeLintegralOfCircleAverag_M97326

import P.SmulFixesTranslatedPoint_M98928

import P.FrameMatrixCongr_M64917

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

noncomputable section

namespace Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

section Cone

variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X]

structure BoxCone (𝒦 : Set X) : Prop where
  zero : (0 : X) ∈ 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦

def large_parameter_bound_add (u : ℕ → X) : ℕ → X
  | 0 => 0
  | i + 1 => large_parameter_bound_add u i ⊞₂ u i

def finite_sequence_average (u : ℕ → X) (N : ℕ) : X := (N : ℝ≥0)⁻¹ • large_parameter_bound_add u N

def prime_power_fiber_scaling_finset_sum {σ : Type} (s : Finset σ) (u : σ → X) : X := (s.toList.map u).foldr (· ⊞₂ ·) 0

def disjoint_average_norm_dist_bounds (u : ℕ → X) (N : ℕ) : X := weighted_barycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u

def norm_kronecker_eq_mul (n n' : X) (α : ℝ) : X := α.toNNReal • n ⊞₂ (-α).toNNReal • n'

theorem BoxCone.clo_100 {𝒦 : Set X} (h : BoxCone 𝒦) (hc : IsClosed 𝒦) : NonemptyClosedConvexSet 𝒦 :=
  ⟨hc, MetricCone.admissible_of_smul_and_midpoint h.smul h.box, ⟨0, h.zero⟩⟩

theorem BoxCone.exists_seq_lift_with_algebraic_extension {𝒦 : Set X} (h : BoxCone 𝒦) : BoxCone (closure 𝒦) where
  zero := subset_closure h.zero
  smul c x hx := map_mem_closure (MetricCone.continuous_smul_apply.comp (continuous_const.prodMk
    continuous_id)) hx fun y hy => h.smul c y hy
  box x hx y hy := map_mem_closure₂ (f := fun a b : X => MetricCone.box a b)
    (MetricCone.continuous_pair_add.comp (continuous_fst.prodMk continuous_snd)) hx hy h.box

theorem nonneg_bilinear_cone_closed (u : X) : BoxCone {x | 0 ≤ matrix_family_bilinear_form u x} ∧ IsClosed {x | 0 ≤ matrix_family_bilinear_form u x} := by
  refine ⟨⟨by simp, fun c x hx => ?_, fun x hx y hy => ?_⟩, isClosed_le
    continuous_const (MetricCone.continuous_bilinear_form_1.comp (continuous_const.prodMk continuous_id))⟩
  · simp only [Set.mem_ofPred_eq, MetricCone.matrix_family_bilinear_form_smul_right] at hx ⊢; exact mul_nonneg c.2 hx
  · simp only [Set.mem_ofPred_eq] at hx hy ⊢; linarith [MetricCone.pairing_box_add_of_opposite u x y]

theorem closed_cone_projection_spec {𝒦 : Set X} (h : BoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    proj 𝒦 z ∈ 𝒦 ∧ matrix_family_bilinear_form z (proj 𝒦 z) = isi_100 (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, matrix_family_bilinear_form z u ≤ matrix_family_bilinear_form (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦, matrix_family_bilinear_form z u - isi_100 u ^ 2 / 2 ≤ isi_100 (proj 𝒦 z) ^ 2 / 2) ∧
    ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ isi_100 (proj 𝒦 z) ^ 2 - (2 * matrix_family_bilinear_form z u - isi_100 u ^ 2) := by
  obtain ⟨h₁, h₂⟩ := MetricCone.projection_pairing_bounds (BoxCone.clo_100 h hc) h.smul z
  have hd : ∀ u ∈ 𝒦, dist u (Had_100.proj 𝒦 z) ^ 2 ≤
      MetricCone.isi_100 (Had_100.proj 𝒦 z) ^ 2 - (2 * MetricCone.matrix_family_bilinear_form z u - MetricCone.isi_100 u ^ 2) := fun u hu => by
    rw [MetricCone.dist_sq_eq_symm_integral, MetricCone.matrix_family_pairing_comm]; linarith [h₂ u hu]
  exact ⟨Had_100.proj_mem (BoxCone.clo_100 h hc) z, h₁, h₂,
    fun u hu => by nlinarith [hd u hu, sq_nonneg (dist u (Had_100.proj 𝒦 z))], hd⟩

private theorem cone_induction_bound (u u' : ℕ → X) {δ : ℝ} :
    ∀ N : ℕ, (∀ i < N, dist (u i) (u' i) ≤ δ) → dist (large_parameter_bound_add u N) (large_parameter_bound_add u' N) ≤ N * δ
  | 0, _ => by simp [show large_parameter_bound_add u 0 = 0 from rfl, show large_parameter_bound_add u' 0 = 0 from rfl]
  | N + 1, h => (MetricCone.dist_translate_scaled_sum (large_parameter_bound_add u N) (u N) (large_parameter_bound_add u' N) (u' N)).trans <| by
      push_cast
      linarith [cone_induction_bound u u' N fun i hi => h i (Nat.lt_succ_of_lt hi), h N N.lt_succ_self]

private theorem distance_sum_bound {σ : Type} (u u' : σ → X) : ∀ l : List σ,
    dist ((l.map u).foldr MetricCone.box 0) ((l.map u').foldr MetricCone.box 0) ≤
      (l.map fun i => dist (u i) (u' i)).sum
  | [] => by simp
  | i :: l => (MetricCone.dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl (distance_sum_bound u u' l))

private theorem FiniteWeights_9.projection_eq_of_optimality {𝒦 : Set X} (hK : BoxCone 𝒦) (hc : IsClosed 𝒦)
    {z u : X} (hu : u ∈ 𝒦)
    (hle : ∀ v ∈ 𝒦, matrix_family_bilinear_form z v ≤ matrix_family_bilinear_form u v) (hn : isi_100 u ^ 2 ≤ matrix_family_bilinear_form z u) : proj 𝒦 z = u := by
  obtain ⟨hp, h₁, h₂, -⟩ := closed_cone_projection_spec hK hc z
  have hsq : dist (proj 𝒦 z) u ^ 2 ≤ 0 := by
    rw [MetricCone.dist_sq_eq_symm_integral]; linarith [hle _ hp, h₂ u hu, MetricCone.matrix_family_pairing_comm (proj 𝒦 z) u]
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := proj 𝒦 z) (y := u)])

private theorem FiniteWeights_9.projection_pythagoras {𝒦 : Set X} (hK : BoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    isi_100 z ^ 2 = isi_100 (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [MetricCone.dist_sq_eq_symm_integral]; linarith [(closed_cone_projection_spec hK hc z).2.1]

theorem projection_eq_of_pairings_eq {𝒦 : Set X} (h : BoxCone 𝒦) (hc : IsClosed 𝒦) {z z' : X}
    (e : ∀ u ∈ 𝒦, matrix_family_bilinear_form z u = matrix_family_bilinear_form z' u) :
    proj 𝒦 z = proj 𝒦 z' := by
  obtain ⟨hp, h₁, h₂, -⟩ := closed_cone_projection_spec h hc z'
  exact FiniteWeights_9.projection_eq_of_optimality h hc hp (fun v wed_100 => (e v wed_100).trans_le (h₂ v wed_100))
    (h₁.symm.trans (e _ hp).symm).le

open Finset in
theorem average_pairing_and_variance (u : ℕ → X) (N : ℕ) :
    (∀ z, (∑ i ∈ Finset.range (N + 1), matrix_family_bilinear_form (u i) z) / (N + 1) ≤ matrix_family_bilinear_form (disjoint_average_norm_dist_bounds u N) z) ∧
    (∑ i ∈ Finset.range (N + 1), dist (disjoint_average_norm_dist_bounds u N) (u i) ^ 2) / (N + 1) =
      (∑ i ∈ Finset.range (N + 1), isi_100 (u i) ^ 2) / (N + 1) - isi_100 (disjoint_average_norm_dist_bounds u N) ^ 2 ∧
    (∀ u' : ℕ → X, dist (disjoint_average_norm_dist_bounds u N) (disjoint_average_norm_dist_bounds u' N) ≤
        (∑ i ∈ Finset.range (N + 1), dist (u i) (u' i)) / (N + 1)) ∧
    ∀ 𝒦 : Set X, NonemptyClosedConvexSet 𝒦 → (∀ i ≤ N, u i ∈ 𝒦) → disjoint_average_norm_dist_bounds u N ∈ 𝒦 := by
  have h0 : ∀ i ∈ range (N + 1), (0 : ℝ) ≤ 1 / (N + 1) := fun _ _ => by positivity
  have h1 : ∑ _i ∈ range (N + 1), (1 / (N + 1 : ℝ)) = 1 := by simp; field_simp
  have hip := weighted_barycenter_pairing (range (N + 1)) _ u h0 h1
  refine ⟨fun z => ?_, ?_, fun u' => ?_, fun 𝒦 h_loc_5357 hu => Had_100.weighted_barycenter_mem _ _ u h0 h1 h_loc_5357
    fun i hi => hu i (Nat.lt_succ_iff.mp (mem_range.mp hi))⟩
  · simpa [← mul_sum, div_eq_inv_mul, PrimeLocalAnalysis.disjoint_average_norm_dist_bounds] using hip.1 z
  · unfold PrimeLocalAnalysis.disjoint_average_norm_dist_bounds
    set b := Had_100.weighted_barycenter (range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u
    have hS : ∑ i ∈ range (N + 1), matrix_family_bilinear_form b (u i) = (N + 1) * isi_100 b ^ 2 := by
      simp_rw [matrix_family_pairing_comm b]; rw [← mul_sum] at hip; rw [← hip.2]; field_simp
    simp_rw [dist_sq_eq_symm_integral, sum_sub_distrib, sum_add_distrib, ← mul_sum, hS]
    simp; field_simp; ring
  · have := Had_100.dist_weighted_barycenter_le _ _ u h0 h1 u'
    simpa [← mul_sum, div_eq_inv_mul, PrimeLocalAnalysis.disjoint_average_norm_dist_bounds] using this

theorem sum_pairing_le_pairing_sum (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, matrix_family_bilinear_form z (u i) ≤ matrix_family_bilinear_form z
    (large_parameter_bound_add u N) := by
  convert MetricCone.sum_pairing_le_pairing_sum z u N using 2
  induction N with
  | zero => rfl
  | succ n ih => simp only [PrimeLocalAnalysis.large_parameter_bound_add, MetricCone.large_parameter_bound_add, ih]

theorem sum_bilinear_form_le {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, matrix_family_bilinear_form z (u i) ≤ matrix_family_bilinear_form z
    (prime_power_fiber_scaling_finset_sum s u) := by
  suffices ∀ l : List X, (l.map (matrix_family_bilinear_form z)).sum ≤ matrix_family_bilinear_form z (l.foldr (· ⊞₂ ·) 0) by
    have h := this (s.toList.map u); rwa [List.map_map, Finset.sum_map_toList] at h
  intro l
  induction l with
  | nil => simp [bilinear_form_zero_right]
  | cons a l ih => simpa using by linarith [pairing_box_add_of_opposite z a (l.foldr (· ⊞₂ ·) 0)]

theorem dist_average_le (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (finite_sequence_average u N) (finite_sequence_average u' N) ≤ δ := by
  rw [finite_sequence_average, finite_sequence_average, Ari_102.MetricCone.dist_smul_smul_1]
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa using h0
  · simpa using (inv_mul_le_iff₀ (by exact_mod_cast hN)).2 (cone_induction_bound u u' N h)

theorem BoxCone.prime_power_fiber_scaling_finset_sum {𝒦 : Set X} (h : BoxCone 𝒦) {σ : Type} {s : Finset σ} {u : σ → X}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum s u ∈ 𝒦 :=
  FiniteSetMeasure.fold_box_mem h.zero h.box
    (by simpa only [List.forall_mem_map, Finset.mem_toList] using hu)

theorem dist_finset_sum_le_sum_dist_1 {σ : Type} (s : Finset σ) (u u' : σ → X) :
    dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  rw [← Finset.sum_map_toList]
  exact distance_sum_bound u u' s.toList

theorem uniformized_polar_family_bound {𝒦 : Set X} (h : AdditivePairingCone 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ}
    {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : prime_power_fiber_scaling_finset_sum (insert a s) u = u a ⊞₂ prime_power_fiber_scaling_finset_sum s u :=
  FiniteSetMeasure.permutation_invariant_fold h (l' := (a :: s.toList).map u)
    (((Finset.cons_eq_insert a s ha) ▸ Finset.toList_cons ha).map u)
    (by simpa only [List.forall_mem_map, Finset.mem_toList] using hu)

theorem exists_rescaled_parameter_bounds {h_arg_13431 h_arg_14634 h_arg_10305 : Set X} (h₀ : BoxCone h_arg_13431) (c₀ : IsClosed h_arg_13431) (h₁ : BoxCone h_arg_14634)
    (c₁ : IsClosed h_arg_14634)
    (h₂ : BoxCone h_arg_10305) (c₂ : IsClosed h_arg_10305) (h : ∀ y ∈ h_arg_10305, proj h_arg_14634 y ∈ h_arg_13431) (u : X) :
    isi_100 (proj h_arg_14634 u) ^ 2 + isi_100 (proj h_arg_10305 u) ^ 2 ≤ isi_100 u ^ 2 + isi_100 (proj h_arg_13431 u) ^ 2 := by
  have : dist u (proj h_arg_13431 u) ^ 2 ≤ dist u (proj h_arg_14634 (proj h_arg_10305 u)) ^ 2 := by
    gcongr; exact dist_proj_le (BoxCone.clo_100 h₀ c₀) u (h _ (proj_mem (BoxCone.clo_100 h₂ c₂) u))
  linarith [dist_proj_sq_le_1 (BoxCone.clo_100 h₁ c₁) u (proj h_arg_10305 u), FiniteWeights_9.projection_pythagoras h₀ c₀ u,
    FiniteWeights_9.projection_pythagoras h₁ c₁ u, FiniteWeights_9.projection_pythagoras h₂ c₂ u]

end Cone

section G

variable {X : Type} [MulAction residue_coordinate_space X] {Γ Δ Θ : Type}

def bou_100 (Z : characteristic_locus → Γ) (y : X) : Prop := ∀ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Z → g • y = y

def admissible_point (y : X) : Prop := ∀ g : residue_coordinate_space, g • y = y

def supported_on_variables (I : Finset prime_measure_index) (y : X) : Prop :=
  ∀ (g : residue_coordinate_space) (I' : Finset prime_measure_index), Renaming g.1 I' → Disjoint I I' → g • y = y

def FilteredNilpotentGenerators.power_series_evaluation_condition (B : FilteredNilpotentGenerators) (y : X) : Prop := supported_on_variables B.I (B.g⁻¹ • y)

def is_admissible_point (y : X) : Prop := ∃ I, supported_on_variables I y

def admissible_parameter (y : X) : Prop := ∃ I, bou_100 (fin_110 I) y

def Eqv [Fintype Γ] (x : (characteristic_locus → Γ) → X) : Prop := ∀ (g : residue_coordinate_space)
    (E : characteristic_locus → Γ), siegel_uniformization_1 E → g • x E = x (prime_power_lift_condition_reindex g E)

open Classical in
def transport_along_observable (E₀ : characteristic_locus → Γ) (y : X) (E : characteristic_locus → Γ) : X := if h : ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g E₀ = E then
    h.choose • y else y

theorem bou_100.mono {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {y : X} (h : bou_100 Z y) (int_109 : observable_relation Z Z') : bou_100 Z' y :=
  fun g hg => h g (funext fun ω => int_109 _ _ (congrFun hg ω))

theorem bou_100.smul {Z : characteristic_locus → Γ} {y : X} (h : bou_100 Z y) (g : residue_coordinate_space) : bou_100 (prime_power_lift_condition_reindex g Z)
    (g • y) := fun k hh => by
  have hk := h (g⁻¹ * k * g) (funext fun ω => by
    have := congrFun hh (g.1 ω)
    simp only [prime_power_lift_condition_reindex, Function.comp_apply, Equiv.symm_apply_apply] at this
    exact this)
  nth_rw 2 [← hk]
  simp [smul_smul, mul_assoc]

theorem admissible_point.exists_base_coordinates_of_galois_stable_line {y : X} (h : admissible_point y) (Z : characteristic_locus → Γ) : bou_100 Z y :=
  fun g _ => h g

theorem bou_100.parameter_condition_of_local {Z : characteristic_locus → Γ} {y : X} (h : bou_100 Z y) (int_109 : Loc Z) : admissible_parameter y :=
  int_109.imp fun _ hI => bou_100.mono h fun _ _ h => hI fun n hn => congrFun h ⟨n, hn⟩

theorem bou_100.supported_on_of_depends_on {Z : characteristic_locus → Γ} {y : X} (h : bou_100 Z y) {I : Finset prime_measure_index}
    (int_109 : DependsOn Z (I : Set prime_measure_index)) :
    supported_on_variables I y :=
  fun g _ hg hd => h g (Renaming.reindex_eq_self_of_depends_on hg hd.symm int_109)

theorem bou_100.on {Z : characteristic_locus → Γ} {y : X} (h : bou_100 Z y) {B : FilteredNilpotentGenerators} (int_109 : B.filtered_generator_condition_1 Z) : B.power_series_evaluation_condition y := by
  refine bou_100.supported_on_of_depends_on (h.smul B.g⁻¹) ?_
  rw [depends_on_iff_kernel_condition, ker_reindex_eq_move, Ari_102.RelationTerm.power_series_evaluation_condition, Setoid.le_def]
  exact fun hab => int_109 (show Ari_102.exists_integral_tuple_of_valuation_bound B.I _ _ by simpa [Equiv.Perm.inv_def] using hab)

theorem supported_on_variables.mono {I J : Finset prime_measure_index} {y : X} (h : supported_on_variables I y) (blo_104 : I ⊆ J) : supported_on_variables J y :=
  fun g I' hg hd => h g I' hg (Disjoint.mono_left blo_104 hd)

theorem supported_on_variables.exists_coordinate_basis_extension {I I₁ I₂ : Finset prime_measure_index} {y : X} (h : supported_on_variables (I ∪ I₁) y) {g : residue_coordinate_space}
    (hg : residue_index_sets_compatible g I₁ I₂)
    (hd : Disjoint I (I₁ ∪ I₂)) : supported_on_variables (I ∪ I₂) (g • y) := by
  intro k I' hh hd'
  rw [Finset.disjoint_union_left] at hd'
  obtain ⟨I'', h_le_7078, h₁, h₂⟩ := FiniteSetMeasure.exists_conjugate_renaming hg hh
  simpa [smul_smul, mul_assoc] using congrArg (g • ·) (h _ I'' h_le_7078
    (Finset.disjoint_union_left.2 ⟨h₂ I hd hd'.1, (h₁ hd'.2.symm).symm⟩))

private theorem uniform_criterion_iff_congruent {I : Finset prime_measure_index} {a b : characteristic_locus} : exists_common_exceptional_integer I a b ↔ ∀ n, n ∉ I → a n = b n := by
  unfold exists_common_exceptional_integer; rw [Setoid.ker_def, funext_iff]; simp

private theorem invariant_pair_approximation_iff {I : Finset prime_measure_index} {a b : characteristic_locus} : exists_integral_tuple_of_valuation_bound I a b ↔ ∀ n ∈ I, a n = b n := by
  unfold exists_integral_tuple_of_valuation_bound; rw [Setoid.ker_def, funext_iff]; simp

private theorem move_rel_iff {Y Y' : RelationTerm prime_measure_index} {q : Equiv.Perm characteristic_locus}
    (h : Y.move q = Y') (a b : characteristic_locus) :
    Y a b ↔ Y' (q a) (q b) := by
  subst h; show _ ↔ Y (q.symm (q a)) (q.symm (q b)); simp

private theorem prime_events_inter_eq_inf (A I : Finset prime_measure_index) : exists_common_exceptional_integer (A \ I) = exists_integral_tuple_of_valuation_bound I ⊓ exists_common_exceptional_integer A :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, invariant_pair_approximation_iff, uniform_criterion_iff_congruent, Finset.mem_sdiff]; grind

private theorem valuation_bound_of_renaming {g : Equiv.Perm characteristic_locus} {I' : Finset prime_measure_index} (hg : Renaming g I')
    {u v : characteristic_locus} (h : exists_integral_tuple_of_valuation_bound I' (g u) (g v)) : exists_integral_tuple_of_valuation_bound I' u v := by
  let w : characteristic_locus := fun n => if n ∈ I' then u n else v n
  have hw := invariant_pair_approximation_iff.1 (hg.2 u w (invariant_pair_approximation_iff.2 fun n hn => by simp [w, hn]))
  have := invariant_pair_approximation_iff.1 h; have := uniform_criterion_iff_congruent.1 (hg.1 w); have := uniform_criterion_iff_congruent.1 (hg.1 v)
  have hwv : w = v := g.injective (funext fun n => by grind)
  exact invariant_pair_approximation_iff.2 fun n hn => by simpa [w, hn] using congrFun hwv n

private theorem exceptional_integer_rename_iff {g : Equiv.Perm characteristic_locus} {I I' : Finset prime_measure_index}
    (hg : Renaming g I') (hd : Disjoint I I') (u v : characteristic_locus) : exists_common_exceptional_integer I u v ↔ exists_common_exceptional_integer I (g u) (g v) := by
  have := uniform_criterion_iff_congruent.1 (hg.1 u); have := uniform_criterion_iff_congruent.1 (hg.1 v); have hd' := Finset.disjoint_right.1 hd
  simp only [uniform_criterion_iff_congruent]; refine ⟨fun h => ?_, fun h => ?_⟩
  · have := invariant_pair_approximation_iff.1 (hg.2 u v (invariant_pair_approximation_iff.2 fun n hn => h n (hd' hn))); grind
  · have := invariant_pair_approximation_iff.1 (valuation_bound_of_renaming hg (invariant_pair_approximation_iff.2 fun n hn => h n (hd' hn))); grind

private theorem move_exceptional_integer_of_disjoint {g : residue_coordinate_space} {I I' : Finset prime_measure_index} (hg : Renaming (↑g) I')
    (hd : Disjoint I I') : RelationTerm.move (↑g) (exists_common_exceptional_integer I) = exists_common_exceptional_integer I :=
  Setoid.ext fun ω ω' => (exceptional_integer_rename_iff hg hd _ _).trans <| by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem renaming_sdiff {k : Equiv.Perm characteristic_locus} {J I : Finset prime_measure_index} (hk : Renaming k J)
    (hfix : ∀ a, exists_integral_tuple_of_valuation_bound I (k a) a) (hoff : ∀ a b, exists_common_exceptional_integer I a b → exists_common_exceptional_integer I (k a) (k b)) :
    Renaming k (J \ I) := by
  refine ⟨fun a => by rw [prime_events_inter_eq_inf]; exact ⟨hfix a, hk.1 a⟩,
    fun a b hab => invariant_pair_approximation_iff.2 fun n hn => ?_⟩
  let c : characteristic_locus := fun m => if m ∈ I then b m else a m
  refine (uniform_criterion_iff_congruent.1 (hoff a c (uniform_criterion_iff_congruent.2 fun m hm => by simp [c, hm])) n
    (Finset.mem_sdiff.1 hn).2).trans (invariant_pair_approximation_iff.1 (hk.2 c b (invariant_pair_approximation_iff.2 fun m hm => ?_)) n
    (Finset.mem_sdiff.1 hn).1)
  by_cases h_ne_zero_553 : m ∈ I
  · simp [c, h_ne_zero_553]
  · simpa [c, h_ne_zero_553] using invariant_pair_approximation_iff.1 hab m (Finset.mem_sdiff.2 ⟨hm, h_ne_zero_553⟩)

private theorem supported_on_variables_smul {I I' : Finset prime_measure_index} {z : X} (hz : supported_on_variables I z) {q : residue_coordinate_space}
    (h_cont_47 : (exists_integral_tuple_of_valuation_bound I).move (q : Equiv.Perm characteristic_locus) = exists_integral_tuple_of_valuation_bound I')
    (hoff : (exists_common_exceptional_integer I).move (q : Equiv.Perm characteristic_locus) = exists_common_exceptional_integer I') : supported_on_variables I' (q • z) := by
  intro h J hh hd
  set k : residue_coordinate_space := q⁻¹ * h * q
  have h_ne_zero_1187 : ∀ a, (q : Equiv.Perm characteristic_locus) ((k : Equiv.Perm characteristic_locus) a) =
      (h : Equiv.Perm characteristic_locus) ((q : Equiv.Perm characteristic_locus) a) := fun a => by simp [k]
  have hm := move_exceptional_integer_of_disjoint hh hd
  obtain ⟨J₀, hJ₀⟩ := (k.2 : admissible_permutation (k : Equiv.Perm characteristic_locus))
  have hk := renaming_sdiff (I := I) hJ₀ (fun a => (move_rel_iff h_cont_47 _ _).2 (by
      rw [h_ne_zero_1187, invariant_pair_approximation_iff]; exact fun m hm => uniform_criterion_iff_congruent.1 (hh.1 _) m (Finset.disjoint_left.1 hd hm)))
    fun a b hab => by
      rw [move_rel_iff hoff, h_ne_zero_1187, h_ne_zero_1187, ← move_rel_iff hm]
      exact (move_rel_iff hoff a b).1 hab
  exact inv_smul_eq_iff.1 (by simpa [k, mul_smul] using hz k _ hk Finset.disjoint_sdiff)

theorem supported_on_variables.renaming {I : Finset prime_measure_index} {y : X} (h : supported_on_variables I y) {g : residue_coordinate_space}
    (hg : Renaming g.1 I) :
    supported_on_variables I (g • y) :=
  supported_on_variables_smul h hg.move_prefix_image.1 hg.move_prefix_image.2

theorem FilteredNilpotentGenerators.power_series_evaluation_condition.parameter_condition_of_loc {B : FilteredNilpotentGenerators} {y : X} (h : B.power_series_evaluation_condition y) : is_admissible_point y := by
  obtain ⟨J, blo_104⟩ := (B.g.2 : admissible_permutation (B.g : Equiv.Perm characteristic_locus))
  exact ⟨B.I ∪ J, smul_inv_smul B.g y ▸ supported_on_variables.renaming (y := B.g⁻¹ • y)
    (fun g I' hg hd => h g I' hg (Disjoint.mono_left Finset.subset_union_left hd))
    (blo_104.mono Finset.subset_union_right)⟩

theorem bou_100.parameter_condition_of_loc {Z : characteristic_locus → Γ} {y : X} (h : bou_100 Z y) (int_109 : Loc Z) : is_admissible_point y :=
  ⟨_, bou_100.supported_on_of_depends_on h int_109.choose_spec⟩

private theorem evaluation_condition_mono {B B' : FilteredNilpotentGenerators} (wed_100 : B.exists_complex_lattice_realization = B'.exists_complex_lattice_realization) (hc : B.local_orbit_comparison = B'.local_orbit_comparison) {y : X}
    (hy : B.power_series_evaluation_condition y) : B'.power_series_evaluation_condition y := by
  have e : ∀ Y Y' : RelationTerm prime_measure_index, Y.move (B.g : Equiv.Perm characteristic_locus) = Y'.move (B'.g : Equiv.Perm characteristic_locus) →
      Y.move ((B'.g⁻¹ * B.g : residue_coordinate_space) : Equiv.Perm characteristic_locus) = Y' := fun Y Y' h => by
    rw [Subgroup.coe_mul, RelationTerm.move_mul, h, ← RelationTerm.move_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
  simpa [FilteredNilpotentGenerators.power_series_evaluation_condition, mul_smul] using supported_on_variables_smul hy (e _ _ wed_100) (e _ _ hc)

theorem FilteredNilpotentGenerators.relation_congr {B B' : FilteredNilpotentGenerators} (h : B.exists_complex_lattice_realization = B'.exists_complex_lattice_realization) (h' : B.local_orbit_comparison = B'.local_orbit_comparison)
    (y : X) : B.power_series_evaluation_condition y ↔ B'.power_series_evaluation_condition y :=
  ⟨evaluation_condition_mono h h', evaluation_condition_mono h.symm h'.symm⟩

theorem Eqv.exists_base_coordinates_of_galois_stable_line [Fintype Γ] {x : (characteristic_locus → Γ) → X} (h : Eqv x) {E : characteristic_locus → Γ}
    (hE : siegel_uniformization_1 E) : bou_100 E (x E) :=
  fun g hg => (h g E hE).trans (by rw [hg])

theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (characteristic_locus → Δ) → X} (h : Eqv x) {f : Γ → Δ}
    (hf : padic_coefficient_condition f) :
    Eqv fun E : characteristic_locus → Γ => x (f ∘ E) :=
  fun g E hE => h g (f ∘ E) (siegel_uniformization_1.comp hE hf)

theorem residue_reindex_eq_smul {E₀ : characteristic_locus → Γ} {y : X} (h : bou_100 E₀ y) (g : residue_coordinate_space) : transport_along_observable E₀ y
    (prime_power_lift_condition_reindex g E₀) = g • y := by
  have hex : ∃ g', prime_power_lift_condition_reindex g' E₀ = prime_power_lift_condition_reindex g E₀ := ⟨g, rfl⟩
  simp only [transport_along_observable, hex, dite_true]
  have hfix : prime_power_lift_condition_reindex (g⁻¹ * hex.choose) E₀ = E₀ := (congrArg (prime_power_lift_condition_reindex g⁻¹) hex.choose_spec).trans
    (show prime_power_lift_condition_reindex (g⁻¹ * g) E₀ = E₀ by rw [inv_mul_cancel]; rfl)
  calc hex.choose • y = g • (g⁻¹ * hex.choose) • y := by rw [smul_smul, mul_inv_cancel_left]
    _ = g • y := by rw [h _ hfix]

theorem equivariant_extension_spec [Fintype Γ] {E₀ : characteristic_locus → Γ} {y : X} (h₀ : siegel_uniformization_1 E₀) (h : bou_100 E₀ y) :
    Eqv (transport_along_observable E₀ y) ∧ transport_along_observable E₀ y E₀ = y := by
  refine ⟨fun g E hE => ?_, (residue_reindex_eq_smul h 1).trans (one_smul _ _)⟩
  obtain ⟨g', rfl⟩ := conj' h₀.1 hE.1
    (FiniteMeasureModels.uniformizations_equivalent h₀ hE)
  rw [residue_reindex_eq_smul h, show prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex g' E₀) = prime_power_lift_condition_reindex (g * g') E₀ from rfl, residue_reindex_eq_smul h,
    mul_smul]

variable [MetricSpace X] [MetricCone X] [Had_100 X]

def filtration_level_condition_bounded_filtration_map (Z : characteristic_locus → Γ) (u : X) : X := proj {y | bou_100 Z y} u

def exi_148 (u : X) : X := proj {y | admissible_point y} u

def prime_block_transform (I : Finset prime_measure_index) (u : X) : X := proj {y | supported_on_variables I y} u

def mem_polar_cone_1 (x : X) : Prop := ∀ p : X, admissible_point p → matrix_family_bilinear_form x p ≤ 0

variable [IsIsometricSMul residue_coordinate_space X] [SMulCommClass residue_coordinate_space ℝ≥0 X]

theorem pri_109 (g : residue_coordinate_space) : g • (0 : X) = 0 := by
  rw [← MetricCone.zero_smul' (0 : X), smul_comm, MetricCone.zero_smul', MetricCone.zero_smul']

theorem smul_box_add (g : residue_coordinate_space) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [box, mid]
  rw [smul_comm, stable_subset_smul g x y ⟨by norm_num, by norm_num⟩]

theorem bilinear_form_smul_invariant_1 (g : residue_coordinate_space) (x y : X) : matrix_family_bilinear_form (g • x) (g • y) = matrix_family_bilinear_form x y := by
  simp only [matrix_family_bilinear_form, isi_100]
  conv_lhs => rw [← pri_109 (X := X) g]
  simp only [_root_.dist_smul]

theorem smul_finset_sum_character_1 (g : residue_coordinate_space) {σ : Type} (s : Finset σ)
    (u : σ → X) : g • prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s fun i => g • u i := by
  change g • (s.toList.map u).foldr (· ⊞₂ ·) 0 = (s.toList.map fun i => g • u i).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact pri_109 g
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, smul_box_add, ih]

theorem smul_proj_eq_proj_image (g : residue_coordinate_space) {𝒦 : Set X} (h : NonemptyClosedConvexSet 𝒦) (u : X) : g • proj 𝒦 u = proj
    ((g • ·) '' 𝒦) (g • u) := by
  exact Had_100.isometry_proj (isometry_smul X g) h u

private theorem smul_midpoint (g : residue_coordinate_space) (x y : X) : g • Had_100.mid x y = Had_100.mid
    (g • x) (g • y) := by
  have hm := Had_100.dist_midpoint_sq_le (g • x) (g • y) (g • Had_100.mid x y)
  have hx := Had_100.dist_midpoint_sq_le x y x
  have hy := Had_100.dist_midpoint_sq_le x y y
  simp only [_root_.dist_smul, dist_self] at hm hx hy
  rw [dist_comm x, dist_comm y, dist_comm y x] at *
  exact dist_le_zero.mp (by
    nlinarith [@dist_nonneg X _ (g • Had_100.mid x y) (Had_100.mid (g • x) (g • y))])

private theorem bounded_parameters_reindex_eq (g : residue_coordinate_space) (Z : characteristic_locus → Γ) :
    (g • · : X → X) '' {y | bou_100 Z y} = {y | bou_100 (prime_power_lift_condition_reindex g Z) y} := by
  refine Set.ext fun y => ⟨?_, fun hy => ⟨g⁻¹ • y, ?_, smul_inv_smul g y⟩⟩
  · rintro ⟨x, hx, rfl⟩; exact bou_100.smul hx g
  · have h := bou_100.smul hy g⁻¹
    rwa [show prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex g Z) = Z from funext fun i => by simp [prime_power_lift_condition_reindex, Equiv.Perm.inv_def]] at h

theorem fixed_points_box_cone_is_closed (S : Set residue_coordinate_space) : BoxCone {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed
    {y : X | ∀ g ∈ S, g • y = y} := by
  refine ⟨⟨fun g _ => ?_, fun c x hx g hg => ?_, fun x hx y hy g hg => ?_⟩, ?_⟩
  · rw [← MetricCone.zero_smul' (0 : X), smul_comm, MetricCone.zero_smul', MetricCone.zero_smul']
  · rw [smul_comm, hx g hg]
  · rw [MetricCone.box, smul_comm, smul_midpoint, hx g hg, hy g hg]
  · simp only [Set.ofPred_forall]
    exact isClosed_biInter fun g _ => isClosed_eq (isometry_smul X g).continuous continuous_id

theorem box_cone_and_is_closed_of_bounded_parameters (Z : characteristic_locus → Γ) : BoxCone {y : X | bou_100 Z y} ∧ IsClosed {y : X | bou_100 Z y} :=
  fixed_points_box_cone_is_closed fun g => prime_power_lift_condition_reindex g Z = Z

theorem isc_100 : BoxCone {y : X | admissible_point y} ∧ IsClosed {y : X | admissible_point y} := by
  simpa only [admissible_point, Set.mem_univ, forall_const] using fixed_points_box_cone_is_closed (X := X) Set.univ

theorem supported_box_cone_and_closed (I : Finset prime_measure_index) : BoxCone {y : X | supported_on_variables I y} ∧ IsClosed
    {y : X | supported_on_variables I y} := by
  simpa only [supported_on_variables, Set.mem_ofPred_eq, forall_exists_index, and_imp] using
    fixed_points_box_cone_is_closed (X := X) {g | ∃ I', Renaming g.1 I' ∧ Disjoint I I'}

theorem box_cone_and_is_closed (B : FilteredNilpotentGenerators) : BoxCone {y : X | B.power_series_evaluation_condition y} ∧ IsClosed {y : X | B.power_series_evaluation_condition y} := by
  obtain ⟨hc, nonvanishing_on_closed_ball_of_frequently⟩ := supported_box_cone_and_closed (X := X) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩, nonvanishing_on_closed_ball_of_frequently.preimage (continuous_const_smul B.g⁻¹)⟩
  · exact (congrArg (supported_on_variables B.I) (pri_109 B.g⁻¹)).mpr hc.zero
  · exact (congrArg (supported_on_variables B.I) (smul_comm B.g⁻¹ c x)).mpr (hc.smul c _ hx)
  · exact (congrArg (supported_on_variables B.I) (smul_box_add B.g⁻¹ x y)).mpr (hc.box _ hx _ hy)

theorem smul_bounded_filtration_map (g : residue_coordinate_space) (Z : characteristic_locus → Γ) (u : X) : g • filtration_level_condition_bounded_filtration_map Z u = filtration_level_condition_bounded_filtration_map (prime_power_lift_condition_reindex g Z) (g • u) := by
  have hS : BoxCone {y : X | bou_100 Z y} ∧ IsClosed {y : X | bou_100 Z y} :=
    fixed_points_box_cone_is_closed {h | prime_power_lift_condition_reindex h Z = Z}
  have h := Had_100.isometry_proj (isometry_smul X g) (BoxCone.clo_100 hS.1 hS.2) u
  rwa [bounded_parameters_reindex_eq] at h

theorem kernel_projector_smul (g : residue_coordinate_space) (u : X) : exi_148 (g • u) = exi_148 u ∧ g • exi_148 u = exi_148 u := by
  obtain ⟨hc, nonvanishing_on_closed_ball_of_frequently⟩ := isc_100 (X := X)
  have hfix : g • exi_148 u = exi_148 u := (closed_cone_projection_spec hc nonvanishing_on_closed_ball_of_frequently u).1 g
  have h_loc_2541 : (fun x : X => g • x) '' {y | admissible_point y} = {y | admissible_point y} :=
    Set.ext fun y => ⟨by rintro ⟨x, hx, rfl⟩; exact show admissible_point (g • x) by rw [hx g]; exact hx,
      fun hy => ⟨y, hy, hy g⟩⟩
  have hg := smul_proj_eq_proj_image g (BoxCone.clo_100 hc nonvanishing_on_closed_ball_of_frequently) u
  rw [h_loc_2541] at hg
  exact ⟨hg.symm.trans hfix, hfix⟩

theorem filtration_map_eq_of_mutual_observability {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : observable_relation Z Z') (h' : observable_relation Z' Z)
    (u : X) : filtration_level_condition_bounded_filtration_map Z u = filtration_level_condition_bounded_filtration_map Z' u := by
  unfold filtration_level_condition_bounded_filtration_map
  congr 1
  exact Set.ext fun _ => ⟨fun hy => bou_100.mono hy h, fun hy => bou_100.mono hy h'⟩

theorem bounded_filtration_map_const (c : Γ) (u : X) : filtration_level_condition_bounded_filtration_map (fun _ => c) u = exi_148 u := by
  unfold filtration_level_condition_bounded_filtration_map exi_148
  congr 1
  exact Set.ext fun _ => ⟨fun hy g => hy g rfl, fun hy g _ => hy g⟩

theorem mem_polar_cone_iff_pairing_eq_zero (x : X) : mem_polar_cone_1 x ↔ exi_148 x = 0 := by
  obtain ⟨hc, nonvanishing_on_closed_ball_of_frequently⟩ := isc_100 (X := X)
  obtain ⟨hmem, homogeneous_component_eq_self_1, hle, -⟩ := closed_cone_projection_spec hc nonvanishing_on_closed_ball_of_frequently x
  refine ⟨fun hx => ?_, fun h0 p hp => (hle p hp).trans_eq (by
    rw [show proj {y : X | admissible_point y} x = 0 from h0, bilinear_form_zero_left])⟩
  have hsq : isi_100 (exi_148 x) ^ 2 = 0 := le_antisymm (homogeneous_component_eq_self_1 ▸ hx _ hmem) (sq_nonneg _)
  exact gauge_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)

theorem mem_polar_cone_1.g {x : X} (h : mem_polar_cone_1 x) (g : residue_coordinate_space) : mem_polar_cone_1 (g • x) := fun p hp =>
  (congrArg (matrix_family_bilinear_form (g • x)) (hp g)).symm.trans (bilinear_form_smul_invariant_1 g x p) ▸ h p hp

theorem mem_polar_cone_1.smul {x : X} (h : mem_polar_cone_1 x) (c : ℝ≥0) : mem_polar_cone_1 (c • x) := fun p hp => by
  rw [bilinear_form_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg (h p hp)

theorem is_closed_polar_cone : IsClosed {x : X | mem_polar_cone_1 x} := by
  have h_loc_4613 : {x : X | mem_polar_cone_1 x} = ⋂ p ∈ {p : X | admissible_point p}, {x | matrix_family_bilinear_form x p ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rfl
  rw [h_loc_4613]
  exact isClosed_biInter fun p _ => isClosed_le (by unfold MetricCone.matrix_family_bilinear_form MetricCone.isi_100; fun_prop)
    continuous_const

structure DisjointIndexBlocks (I I₁ : Finset prime_measure_index) (σ : ℕ → residue_coordinate_space) (J : ℕ → Finset prime_measure_index) : Prop where
  disjoint_left_1 : Disjoint I I₁
  exists_coordinate_basis_extension : ∀ i, residue_index_sets_compatible (σ i) I₁ (J i)
  scaled_box_comparison : ∀ i, Disjoint (J i) (I ∪ I₁)
  disjoint_span_image_1 : Pairwise fun i i' => Disjoint (J i) (J i')

theorem exists_flat_measure_of_even_prime_power {I I₁ : Finset prime_measure_index} (h : Disjoint I I₁) (I₀ : Finset prime_measure_index) :
    ∃ σ J, DisjointIndexBlocks I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  obtain ⟨σ, J, hex, blo_104, hlo_148⟩ := FiniteSetMeasure.exists_pairwise_disjoint_renamings I₁ (I ∪ I₀)
  exact ⟨σ, J, ⟨h, hex, fun i => (blo_104 i).mono_right (Finset.union_subset
    (Finset.subset_union_left.trans Finset.subset_union_right) Finset.subset_union_left), hlo_148⟩,
    fun i => (blo_104 i).mono_right (Finset.subset_union_right.trans Finset.subset_union_right)⟩

private def residue_coordinate_subgroup (Z : characteristic_locus → Γ) (I : Finset prime_measure_index) : Subgroup residue_coordinate_space where
  carrier := {g | prime_power_lift_condition_reindex g Z = Z ∧ ∃ I', Ari_102.Renaming (g : Equiv.Perm characteristic_locus) I' ∧ Disjoint I' I}
  mul_mem' := fun ⟨hg, I₁, hr₁, hd₁⟩ ⟨hh, I₂, hr₂, hd₂⟩ =>
    ⟨show prime_power_lift_condition_reindex _ (prime_power_lift_condition_reindex _ Z) = Z by rw [hh, hg], I₁ ∪ I₂,
      Renaming.mul (hr₁.mono Finset.subset_union_left) (hr₂.mono Finset.subset_union_right),
      Finset.disjoint_union_left.2 ⟨hd₁, hd₂⟩⟩
  one_mem' := ⟨rfl, ∅, Renaming.tendsto_of_flat_valuation_transfer ∅, Finset.disjoint_empty_left I⟩
  inv_mem' := fun {g} ⟨hg, I', hr, hd⟩ =>
    ⟨by simpa [hg] using FiniteSetMeasure.reindex_inv_reindex_1 g Z, I', by simpa using hr.exi_104, hd⟩

private theorem fixed_points_closed_convex (S : Set residue_coordinate_space) : NonemptyClosedConvexSet {y : X | ∀ g ∈ S, g • y = y} :=
  BoxCone.clo_100 (fixed_points_box_cone_is_closed S).1 (fixed_points_box_cone_is_closed S).2

private theorem fixed_projection_mem_of_orbit (H : Subgroup residue_coordinate_space) {C : Set X} (hC : NonemptyClosedConvexSet C) {u : X}
    (hu : ∀ h ∈ H, h • u ∈ C) : proj {y : X | ∀ g ∈ H, g • y = y} u ∈ C := by
  set C₀ := ⋂ h : H, {x : X | (h : residue_coordinate_space)⁻¹ • x ∈ C}
  have hmem : ∀ {x}, x ∈ C₀ ↔ ∀ h ∈ H, h⁻¹ • x ∈ C := by simp [C₀]
  have h_mem_1062 : u ∈ C₀ := hmem.2 fun h hh => hu _ (H.inv_mem hh)
  have hC₀ : NonemptyClosedConvexSet C₀ := by
    refine NonemptyClosedConvexSet.nonempty_closed_convex_intersection (fun h => ⟨hC.closed.preimage (continuous_const_smul _), fun x hx y
        hy t ht => ?_,
      ⟨(h : residue_coordinate_space) • u, by simpa using hu 1 H.one_mem⟩⟩) ⟨u, h_mem_1062⟩
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    convert hC.convex _ hx _ hy t ht using 1
    exact stable_subset_smul _ x y ht
  set y := proj {y : X | ∀ g ∈ H, g • y = y} u
  have definable_irreducible_chart_criterion : ∀ g ∈ H, g • y = y := proj_mem (fixed_points_closed_convex H) u
  have hy' : ∀ g ∈ H, g • proj C₀ y = proj C₀ y := fun g hg => by
    refine eq_proj_of_dist_le hC₀ (hmem.2 fun h hh => ?_) (le_of_eq ?_)
    · rw [smul_smul]
      simpa [mul_inv_rev] using hmem.1 (proj_mem hC₀ y) (g⁻¹ * h) (H.mul_mem (H.inv_mem hg) hh)
    rw [← _root_.dist_smul g y (proj C₀ y), definable_irreducible_chart_criterion g hg]
  have hle : dist u (proj C₀ y) ≤ dist u y := by
    simpa [pro_108 hC₀ h_mem_1062] using (lipschitz_with_proj hC₀).dist_le_mul u y
  have hy₀ : y ∈ C₀ := (show proj C₀ y = y from eq_proj_of_dist_le (fixed_points_closed_convex H) hy' hle) ▸
      proj_mem hC₀ y
  simpa using hmem.1 hy₀ 1 H.one_mem

private theorem monotone_convex_projection_bound (Z : characteristic_locus → Γ) (H : Subgroup residue_coordinate_space) {F : Set X}
    (hF : ∀ y, y ∈ F ↔ ∀ g ∈ H, g • y = y) (hH : ∀ g ∈ H, prime_power_lift_condition_reindex g Z = Z) {K : Finset prime_measure_index → Set X}
    (hK : ∀ A, NonemptyClosedConvexSet (K A)) (hmono : Monotone K) (u : X) (hu : ∀ h ∈ H, ∃ A, h • u ∈ K A)
    (hk : ∀ k : residue_coordinate_space, prime_power_lift_condition_reindex k Z = Z → ∀ A, ∀ z ∈ K A, ∀ y : X, (∀ g ∈ H, g • y = y) →
      dist (k • y) y ≤ 4 * dist y z) :
    proj F u = filtration_level_condition_bounded_filtration_map Z u := by
  obtain rfl : F = {y | ∀ g ∈ (H : Set residue_coordinate_space), g • y = y} := Set.ext hF
  set F := {y : X | ∀ g ∈ (H : Set residue_coordinate_space), g • y = y}
  obtain ⟨nonvanishing_on_closed_ball_of_frequently, -⟩ := tendsto_projection_of_monotone hK hmono u
  have hy : proj F u ∈ _ := fixed_projection_mem_of_orbit H nonvanishing_on_closed_ball_of_frequently fun h hh => subset_closure
      (Set.mem_iUnion.2 (hu h hh))
  refine (projection_eq_of_subset (fixed_points_closed_convex {g | prime_power_lift_condition_reindex g Z = Z}) (fixed_points_closed_convex H)
      (fun _ hy g hg => hy g (hH g hg))
    fun k h_loc_19227 => dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)).symm
  obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.1 hy (ε / 4) (by positivity)
  obtain ⟨A, hz⟩ := Set.mem_iUnion.1 hz
  linarith [hk k h_loc_19227 A z hz (proj F u) (proj_mem (fixed_points_closed_convex H) u)]

private theorem joint_projection_comparison (Z : characteristic_locus → Γ) {W : characteristic_locus → Δ} {I B : Finset prime_measure_index}
    (hW : DependsOn W (I : Set prime_measure_index)) (hIB : I ⊆ B) : observable_relation (exi_114 Z W) (exi_114 Z (fin_110 B)) :=
  fun _ _ h => Prod.ext (Prod.ext_iff.1 h).1
    (hW fun n hn => congrFun (Prod.ext_iff.1 h).2 ⟨n, hIB hn⟩)

theorem prime_block_transform_compatibility {I I₁ : Finset prime_measure_index} (hd : Disjoint I I₁) {Z : characteristic_locus → Γ} {Z₁ : characteristic_locus → Δ}
    (int_109 : DependsOn Z (I : Set prime_measure_index)) (h_loc_16244 : DependsOn Z₁ (I₁ : Set prime_measure_index)) {u : X}
             (hu : bou_100 (exi_114 Z Z₁) u) :
    prime_block_transform I u = filtration_level_condition_bounded_filtration_map Z u := by
  have h_loc_6588 := hd
  refine monotone_convex_projection_bound Z (residue_coordinate_subgroup Z I)
    (by exact fun y => ⟨fun h g ⟨_, I', hr, hd⟩ => h g I' hr hd.symm,
    fun h g I' hr hd => h g ⟨Renaming.reindex_eq_self_of_depends_on hr hd.symm int_109, I', hr, hd.symm⟩⟩)
    (fun g hg => hg.1) (K := fun A => {z | bou_100 (exi_114 Z (fin_110 (A \ I))) z})
        (fun A => fixed_points_closed_convex {g | prime_power_lift_condition_reindex g (exi_114 Z (fin_110 (A \ I))) = _})
    (fun A A' hA z hz => bou_100.mono hz (joint_projection_comparison Z
      (FiniteMeasureModels.finite_coordinate_projection_depends_on _) (Finset.sdiff_subset_sdiff hA le_rfl))) u
    (fun h ⟨h_le_8398, I', hr, hd⟩ => ⟨I₁ ∪ I', ?_⟩) fun k hk A z hz y hy => ?_
  · have hfix := bou_100.smul hu h
    rw [FiniteSetMeasure.even_coordinate_pair_identity, h_le_8398] at hfix
    show bou_100 _ _
    rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_union_left.2 ⟨h_loc_6588.symm, hd⟩)]
    exact bou_100.mono hfix (joint_projection_comparison Z (FiniteMeasureModels.depends_on_reindexed_set
      (hr.mono Finset.subset_union_right) (h_loc_16244.mono (by simp))) le_rfl)
  obtain ⟨J, blo_104⟩ := k.2
  obtain ⟨π, A', hA', hex⟩ := exists_disjoint_translate (A \ I) (I ∪ J)
  have h_loc_23130 := (residue_index_sets_compatible.renaming hex).1
  have h_loc_7964 : Disjoint (A \ I ∪ A') I := Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint,
    hA'.mono_right (Finset.subset_union_left.trans Finset.subset_union_right)⟩
  have h_mem_1164 := Renaming.reindex_eq_self_of_depends_on h_loc_23130 h_loc_7964 int_109
  have h_linIndep_45 : DependsOn (prime_power_lift_condition_reindex π (fin_110 (A \ I))) (A' : Set prime_measure_index) := by
    simpa using residue_index_sets_compatible.depends_on_residue_reindex hex (J := ∅) (by simp)
      (by simpa using FiniteMeasureModels.finite_coordinate_projection_depends_on (A \ I))
  have h_loc_22265 : k • π • z = π • z := by
    have hfz := bou_100.smul hz π
    rw [FiniteSetMeasure.even_coordinate_pair_identity, h_mem_1164] at hfz
    refine hfz k ?_
    rw [FiniteSetMeasure.even_coordinate_pair_identity, hk, Renaming.reindex_eq_self_of_depends_on blo_104
      (hA'.mono_right (Finset.subset_union_right.trans Finset.subset_union_right)).symm h_linIndep_45]
  calc dist (k • y) y ≤ dist (k • y) (k • π • z) + dist (k • π • z) y := dist_triangle _ _ _
    _ = 2 * dist (π • y) (π • z) := by
      rw [hy π ⟨h_mem_1164, _, h_loc_23130, h_loc_7964⟩, _root_.dist_smul, h_loc_22265, dist_comm (π • z)]; ring
    _ ≤ 4 * dist y z := by rw [_root_.dist_smul]; linarith [dist_nonneg (x := y) (y := z)]

theorem prime_block_empty {I₁ : Finset prime_measure_index} {u : X} (hu : supported_on_variables I₁ u) : prime_block_transform ∅ u = exi_148 u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun h g => h g _ g.2.choose_spec
    (Finset.disjoint_empty_left _), fun h g _ _ _ => h g⟩)

theorem adjoint_commutator_estimate {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {E : characteristic_locus → Θ} (h : characteristic_locus_compatibility_1 Z Z' E) (hE : observable_relation E Z) {u : X}
    (hu : bou_100 Z' u) : filtration_level_condition_bounded_filtration_map Z u = filtration_level_condition_bounded_filtration_map E u := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨g, I₁, h_loc_6588, h_lt_599, h_loc_24996⟩ := characteristic_locus_compatibility_1.exists_disjoint_reindexing h hE hI
  have hT := FiniteMeasureModels.finite_coordinate_projection_depends_on I₁
  have h_loc_14287 : bou_100 (exi_114 E (fin_110 I₁)) (g • u) := bou_100.mono (bou_100.smul hu g) h_loc_24996
  refine MulAction.injective g ?_
  show g • filtration_level_condition_bounded_filtration_map Z u = g • filtration_level_condition_bounded_filtration_map E u
  rw [smul_bounded_filtration_map, smul_bounded_filtration_map, h_lt_599, FiniteSetMeasure.reindex_fixed_of_fixed hE h_lt_599,
    ← prime_block_transform_compatibility h_loc_6588 hI hT (bou_100.mono h_loc_14287 fun ω ω' h => Prod.ext (hE ω ω' (Prod.ext_iff.1 h).1)
      (Prod.ext_iff.1 h).2), prime_block_transform_compatibility h_loc_6588 (FiniteMeasureModels.depends_on_of_observable hI hE) hT h_loc_14287]

theorem bounded_filtration_map_projection {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {u : X}
    (hu : bou_100 Z' u) : filtration_level_condition_bounded_filtration_map Z u = exi_148 u := by
  rw [adjoint_commutator_estimate (FiniteSetMeasure.independent_given_unit h) (fun _ _ _ => rfl) hu]
  exact congrArg (proj · u) (Set.ext fun _ => ⟨fun h g => h g rfl, fun h g _ => h g⟩)

private theorem range_eq_supported_vectors (I : Finset prime_measure_index) : NonemptyClosedConvexSet {y : X | supported_on_variables I y} :=
  BoxCone.clo_100 (supported_box_cone_and_closed I).1 (supported_box_cone_and_closed I).2

theorem renaming_of_reindex_eq {I I₀ : Finset prime_measure_index} (hd : Disjoint I I₀) {Z : characteristic_locus → Γ}
    (int_109 : DependsOn Z (I : Set prime_measure_index)) {u : X}
    (hu : supported_on_variables I u) :
    proj {y : X | ∀ (g : residue_coordinate_space) (I' : Finset prime_measure_index), prime_power_lift_condition_reindex g Z = Z → Renaming g.1 I' → Disjoint I' I₀ →
        g • y = y} u =
      filtration_level_condition_bounded_filtration_map Z u := by
  have hQ : FiniteSetMeasure.stable_under_disjoint_renaming (fun g _ => prime_power_lift_condition_reindex g Z = Z) I := fun σ g S _ _ hσ hS _ hg => by
    have h1 := Renaming.reindex_eq_self_of_depends_on hσ hS.symm int_109
    have h2 : prime_power_lift_condition_reindex σ⁻¹ Z = Z := by simpa [h1] using FiniteSetMeasure.reindex_inv_reindex_1 σ Z
    show prime_power_lift_condition_reindex σ⁻¹ (prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex σ Z)) = Z
    rw [h1, hg, h2]
  refine (FiniteSetMeasure.fixed_by_disjoint_renaming pri_109 hQ hu hd.symm).trans
    (congrArg (proj · u) (Set.ext fun y => ⟨fun h g hg => ?_, fun h g _ hg _ _ => h g hg⟩))
  obtain ⟨J, blo_104⟩ := g.2
  exact h g J hg blo_104 (Finset.disjoint_empty_right J)

theorem bounded_filtration_map_supported {I : Finset prime_measure_index} {Z : characteristic_locus → Γ} (int_109 : DependsOn Z (I : Set prime_measure_index)) (u : X) :
    supported_on_variables I (filtration_level_condition_bounded_filtration_map Z u) := fun g _ hr hd =>
  proj_mem (fixed_points_closed_convex {g | prime_power_lift_condition_reindex g Z = Z}) u g (Renaming.reindex_eq_self_of_depends_on hr hd.symm int_109)

private theorem finite_average_succ_eq_inductive_mean {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (u : ℕ → X) (n : ℕ) :
    finite_sequence_average u (n + 1) = Had_100.inductive_mean u n := by
  have h : ∀ n, PrimeLocalAnalysis.large_parameter_bound_add u n = MetricCone.large_parameter_bound_add u n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => show MetricCone.box _ _ = MetricCone.box _ _; rw [ih]
  rw [MetricCone.inductive_mean_eq_scaled_sum, finite_sequence_average, h]
  push_cast
  rfl

private theorem prime_block_transform_smul_1 {σ : residue_coordinate_space} {I B : Finset prime_measure_index} (hσ : Renaming (↑σ) B) (hB : Disjoint I B)
    (u : X) : prime_block_transform I (σ • u) = prime_block_transform I u := by
  have hL := range_eq_supported_vectors (X := X) I
  have hK : (σ • ·) '' {y : X | supported_on_variables I y} = {y | supported_on_variables I y} := Set.ext fun y =>
    ⟨fun ⟨z, hz, e⟩ => by subst e; show σ • z ∈ _; rw [hz σ B hσ hB]; exact hz,
      fun hy => ⟨y, hy, hy σ B hσ hB⟩⟩
  rw [prime_block_transform, ← hK, ← smul_proj_eq_proj_image σ hL]
  exact Had_100.proj_mem hL u σ B hσ hB

private theorem projection_union_eq_prime_block {I A F : Finset prime_measure_index} (hF : Disjoint F (I ∪ A)) {v : X}
    (wed_100 : supported_on_variables (I ∪ F) v) : Had_100.proj {y : X | supported_on_variables (I ∪ A) y} v = prime_block_transform I v := by
  have e : ∀ J, {y : X | supported_on_variables (I ∪ J) y} = FiniteSetMeasure.action_constraint_set X (fun _ I' => Disjoint I I') J :=
    fun J => Set.ext fun y => ⟨fun h g I' hI hr blo_104 => h g I' hr
        (Finset.disjoint_union_left.2 ⟨hI, blo_104.symm⟩),
      fun h g I' hr hd => h g I' (Finset.disjoint_union_left.1 hd).1 hr
          (Finset.disjoint_union_left.1 hd).2.symm⟩
  have blo_104 : Disjoint (A \ I) (I ∪ F) := Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint,
    (Finset.disjoint_union_right.1 hF).2.symm.mono_left Finset.sdiff_subset⟩
  rw [prime_block_transform, ← Finset.union_sdiff_self_eq_union, e, FiniteSetMeasure.fixed_by_disjoint_renaming pri_109
    (fun _ _ _ _ _ _ _ hB h => hB I Finset.subset_union_left h) wed_100 blo_104, ← e, Finset.union_empty]

private theorem orbit_quadruple_pair_condition {I I₁ : Finset prime_measure_index} {σ : ℕ → residue_coordinate_space} {J : ℕ → Finset prime_measure_index}
    (hC : DisjointIndexBlocks I I₁ σ J) {u : X} (hu : supported_on_variables (I ∪ I₁) u) :
    FiniteSetMeasure.quadruple_pair_condition (fun i => σ i • u) (prime_block_transform I u) := by
  have hdisj : ∀ i, Disjoint I (I₁ ∪ J i) := fun i => Finset.disjoint_union_right.2
    ⟨hC.disjoint_left_1, (Finset.disjoint_union_right.1 (hC.scaled_box_comparison i)).1.symm⟩
  have h_loc_9472 : ∀ i, supported_on_variables (I ∪ J i) (σ i • u) := fun i => hu.exists_coordinate_basis_extension (hC.exists_coordinate_basis_extension i) (hdisj i)
  intro M i
  refine ⟨{y | supported_on_variables (I ∪ ((Finset.range (M + 1)).erase i).biUnion J) y}, range_eq_supported_vectors _,
    fun a y hy => (supported_box_cone_and_closed _).1.smul a y hy, fun j hj hji => ?_, ?_⟩
  · exact (h_loc_9472 j).mono (Finset.union_subset_union_right (Finset.subset_biUnion_of_mem J
      (Finset.mem_erase.2 ⟨hji, Finset.mem_range.2 (by omega)⟩)))
  · rw [projection_union_eq_prime_block ?_ (h_loc_9472 i),
      prime_block_transform_smul_1 (residue_index_sets_compatible.renaming (hC.exists_coordinate_basis_extension i)).1 (hdisj i)]
    exact Finset.disjoint_union_right.2 ⟨(Finset.disjoint_union_right.1 (hC.scaled_box_comparison i)).1,
      (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => hC.disjoint_span_image_1 (Finset.ne_of_mem_erase hj).symm⟩

private theorem gauss_valuation_smul (g : residue_coordinate_space) (u : X) : isi_100 (g • u) = isi_100 u := by
  rw [MetricCone.isi_100, MetricCone.isi_100, ← _root_.dist_smul g u 0, pri_109]

private theorem average_dist_sq_le {x : ℕ → X} {p u : X} (hA : FiniteSetMeasure.quadruple_pair_condition x p)
    (hr : ∀ i, isi_100 (x i) ≤ isi_100 u) {N : ℕ} (hN : 0 < N) : dist (finite_sequence_average x N) p ^ 2 ≤ isi_100 u ^ 2 / N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [finite_average_succ_eq_inductive_mean]
  push_cast
  exact FiniteSetMeasure.quadruple_pair_condition.mul_volume_ball_le_lintegral_of_circle_average hA hr n

theorem prime_block_error_sq_le {I I₁ σ J} (h : DisjointIndexBlocks I I₁ σ J) {u : X} (hu : supported_on_variables (I ∪ I₁) u) {N : ℕ}
    (hN : 0 < N) :
    dist (finite_sequence_average (fun i => σ i • u) N) (prime_block_transform I u) ^ 2 ≤ isi_100 u ^ 2 / N :=
  average_dist_sq_le (orbit_quadruple_pair_condition h hu) (fun i => (gauss_valuation_smul _ u).le) hN

structure ResidueStabilizerSequence (Z : characteristic_locus → Γ) (matrix_pair_compatible_1 : ℕ → characteristic_locus → Δ) (g : ℕ → residue_coordinate_space) : Prop where
  keep : ∀ i, prime_power_lift_condition_reindex (g i) Z = Z
  move : ∀ i, prime_power_lift_condition_reindex (g i) (matrix_pair_compatible_1 0) = matrix_pair_compatible_1 i
  ind : ∀ i, Indep (matrix_pair_compatible_1 i) (exi_114 Z fun ω (l : Fin i) => matrix_pair_compatible_1 l ω)

theorem orbit_average_sq_dist_le {Z : characteristic_locus → Γ} {matrix_pair_compatible_1 : ℕ → characteristic_locus → Δ} {g} (h : ResidueStabilizerSequence Z matrix_pair_compatible_1 g) {u : X}
    (hu : bou_100 (exi_114 Z (matrix_pair_compatible_1 0)) u) :
    (∀ N : ℕ, 0 < N → dist (finite_sequence_average (fun i => g i • u) N) (filtration_level_condition_bounded_filtration_map Z u) ^ 2 ≤ isi_100 u ^ 2 / N) ∧
    Tendsto (disjoint_average_norm_dist_bounds fun i => g i • u) atTop (𝓝 (filtration_level_condition_bounded_filtration_map Z u)) := by
  have hx : ∀ j, bou_100 (exi_114 Z (matrix_pair_compatible_1 j)) (g j • u) := fun j => by
    have := bou_100.smul hu (g j)
    rwa [FiniteSetMeasure.even_coordinate_pair_identity, h.keep j, h.move j] at this
  have int_109 := box_cone_and_is_closed_of_bounded_parameters (X := X) Z
  have hp : ∀ i, g i • filtration_level_condition_bounded_filtration_map Z u = filtration_level_condition_bounded_filtration_map Z u := fun i =>
    proj_mem (BoxCone.clo_100 int_109.1 int_109.2) u (g i) (h.keep i)
  have hA : FiniteSetMeasure.quadruple_pair_condition (fun i => g i • u) (filtration_level_condition_bounded_filtration_map Z u) := fun N i => by
    have hV := box_cone_and_is_closed_of_bounded_parameters (X := X) (FiniteSetMeasure.omit_coordinate Z matrix_pair_compatible_1 i (N + 1))
    refine ⟨_, BoxCone.clo_100 hV.1 hV.2, hV.1.smul, fun j hj hji =>
      bou_100.mono (hx j) (FiniteSetMeasure.observable_of_ne_omitted (by omega) hji), ?_⟩
    have hF : observable_relation Z (FiniteSetMeasure.omit_coordinate Z matrix_pair_compatible_1 i (N + 1)) := fun _ _ e => (Prod.ext_iff.1 e).1
    have := adjoint_commutator_estimate (FiniteSetMeasure.conditional_independence_of_observable
        (FiniteSetMeasure.indep_residue_coordinate_family h.ind i (N + 1)) hF) hF (hx i)
    refine this.trans ?_
    have := smul_bounded_filtration_map (g i) Z u
    rw [h.keep i, hp i] at this
    exact this.symm
  have hr : ∀ i, isi_100 (g i • u) ≤ isi_100 u := fun i => (gauss_valuation_smul _ u).le
  have : Nonempty X := ⟨0⟩
  exact ⟨fun N hN => average_dist_sq_le hA hr hN, FiniteSetMeasure.quadruple_pair_condition.tendsto_uniform_barycenter hA hr⟩

theorem mean_sq_dist_projection_bound (S : Subgroup residue_coordinate_space) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) :
    (∑ g : Fin N → S, dist (finite_sequence_average (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N)
      (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ isi_100 u ^ 2 / N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have : IsIsometricSMul S X := ⟨fun g => isometry_smul X (g : residue_coordinate_space)⟩
  have hfix : {y : X | ∀ s ∈ S, s • y = y} = MulAction.fixedPoints S X := by
    ext y
    simp [MulAction.mem_fixedPoints, Subgroup.smul_def]
  have hK := fixed_points_box_cone_is_closed (X := X) (S : Set residue_coordinate_space)
  have hn := FiniteWeights_9.projection_pythagoras hK.1 hK.2 u
  simp only [finite_average_succ_eq_inductive_mean, hfix]
  refine (Had_100.dist_mean_fixed_projection (G := S) u n).trans ?_
  rw [← hfix]
  push_cast
  exact div_le_div_of_nonneg_right (by rw [hn]; exact le_add_of_nonneg_left (sq_nonneg _))
    (by positivity)

theorem dist_projection_filtration_le {Z : characteristic_locus → Γ} (int_109 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε)
    (I₀ : Finset prime_measure_index) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Z → Renaming g.1 I' → g • y = y} u)
        (filtration_level_condition_bounded_filtration_map Z u) ≤ ε := by
  set K : Finset prime_measure_index → Set X := fun I => {y | ∀ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Z → Renaming g.1 I → g • y = y}
  have hK I : BoxCone (K I) ∧ IsClosed (K I) := by
    simpa [K, and_imp] using fixed_points_box_cone_is_closed (X := X) {g | prime_power_lift_condition_reindex g Z = Z ∧ Renaming g.1 I}
  have hI : ⋂ I, K I = {y | bou_100 Z y} := by
    ext y
    simp only [K, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h g hg => let ⟨I, hI⟩ := g.2; h I g hg hI, fun h _ g hg _ => h g hg⟩
  have ht := tendsto_proj_antitone (fun I => BoxCone.clo_100 (hK I).1 (hK I).2)
    (fun _ _ h _ hy g hg hI => hy g hg (hI.mono h)) ⟨0, Set.mem_iInter.2 fun I => (hK I).1.zero⟩ u
  rw [hI] at ht
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht ε hε
  exact ⟨N ∪ I₀, Finset.subset_union_right, fun I' hI' => (hN I' (Finset.union_subset_left hI')).le⟩

end G

end Ari_102.PrimeLocalAnalysis
