module

public import P.DistLeOfObservableFamilyClose_M80661

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures

open MetricCone Had_100

section Cone

variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type}

private theorem single_index_action_apply [DecidableEq σ] {a : σ} {l : List σ} (hl : l.Nodup) {u : σ → X}
    (hu : ∀ i ∈ l, i ≠ a → u i = 0) :
    (l.map u).foldr (· ⊞₂ ·) 0 = if a ∈ l then u a else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.foldr_cons, List.mem_cons]
    rw [ih hl.2 fun i hi => hu i (List.mem_cons_of_mem b hi)]
    by_cases hb : b = a
    · subst hb; simp [hl.1]
    · rw [hu b (List.mem_cons_self) hb, zero_box_add_1]
      simp [Ne.symm hb]

theorem finset_sum_character_congr_1 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) :
    prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s v := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

theorem sum_pair_eq_binary_sum [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → X) :
    prime_power_fiber_scaling_finset_sum {a, b} u = u a ⊞₂ u b := by
  have hlen : ({a, b} : Finset σ).toList.length = 2 := by simp [Finset.card_pair h]
  have hnd := ({a, b} : Finset σ).nodup_toList
  have hmem : ∀ x, x ∈ ({a, b} : Finset σ).toList ↔ x = a ∨ x = b := by simp
  unfold prime_power_fiber_scaling_finset_sum
  match ({a, b} : Finset σ).toList, hlen, hnd, hmem with
  | [x, y], _, hnd, hmem =>
    have hxy : x ≠ y := by simpa using hnd
    have hx := (hmem x).1 (by simp)
    have hy := (hmem y).1 (by simp)
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, box_zero_eq_top]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [binary_sum_comm]

theorem sum_eq_pair_add_sum_erase (u : Fin 2 → X) : prime_power_fiber_scaling_finset_sum Finset.univ u = u 0 ⊞₂ u 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  exact sum_pair_eq_binary_sum (by decide) u

theorem finset_sum_character_zero {s : Finset σ} {u : σ → X} (h : ∀ i ∈ s, u i = 0) : prime_power_fiber_scaling_finset_sum s u = 0 := by
  rw [finset_sum_character_congr_1 (v := fun _ => 0) h, prime_power_fiber_scaling_finset_sum]
  induction s.toList <;> simp_all [box_zero_eq_top]

theorem sum_character_eq_single {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X}
    (hu : ∀ i ∈ s, i ≠ a → u i = 0) : prime_power_fiber_scaling_finset_sum s u = u a := by
  classical
  rw [prime_power_fiber_scaling_finset_sum, single_index_action_apply s.nodup_toList fun i hi => hu i (Finset.mem_toList.1 hi),
    if_pos (Finset.mem_toList.2 ha)]

theorem AdditivePairingCone.cone_add_add_swap {𝒦 : Set X} (h : AdditivePairingCone 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦)
    (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.indep_pair_reassoc ha hb (h.box c hc d hd), ← h.indep_pair_reassoc hb hc hd, binary_sum_comm b c,
    h.indep_pair_reassoc hc hb hd, ← h.indep_pair_reassoc ha hc (h.box b hb d hd)]

theorem pair_finset_sum {𝒦 : Set X} (h : AdditivePairingCone 𝒦) {s : Finset σ} {u v : σ → X}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) (wed_100 : ∀ i ∈ s, v i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum s u ⊞₂ prime_power_fiber_scaling_finset_sum s v = prime_power_fiber_scaling_finset_sum s fun i => u i ⊞₂ v i := by
  classical
  have hc : BoxCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
  induction s using Finset.induction_on with
  | empty => simp [prime_power_fiber_scaling_finset_sum, box_zero_eq_top]
  | insert a s ha ih =>
    have hs := fun {w : σ → X} (hw : ∀ i ∈ insert a s, w i ∈ 𝒦) i (hi : i ∈ s) =>
      hw i (Finset.mem_insert_of_mem hi)
    have ha' := Finset.mem_insert_self a s
    rw [uniformized_polar_family_bound h ha hu, uniformized_polar_family_bound h ha wed_100,
      uniformized_polar_family_bound h ha fun i hi => h.box _ (hu i hi) _ (wed_100 i hi),
      AdditivePairingCone.cone_add_add_swap h (hu a ha') (hc.prime_power_fiber_scaling_finset_sum (hs hu)) (wed_100 a ha') (hc.prime_power_fiber_scaling_finset_sum (hs wed_100)),
      ih (hs hu) (hs wed_100)]

theorem pairing_add_self (ξ x : X) : matrix_family_bilinear_form ξ (x ⊞₂ ξ) = matrix_family_bilinear_form ξ x + isi_100 ξ ^ 2 := by
  rw [binary_sum_comm, matrix_family_bilinear_form, norm_add_sq_1, dist_add_right_1]
  ring

theorem bilinear_form_add_eq_zero {n n' x y : X} (h : n ⊞₂ n' = 0) (hx : matrix_family_bilinear_form x n = 0 ∧ matrix_family_bilinear_form x n' = 0)
    (hy : matrix_family_bilinear_form y n = 0 ∧ matrix_family_bilinear_form y n' = 0) : matrix_family_bilinear_form (x ⊞₂ y) n = 0 ∧ matrix_family_bilinear_form (x ⊞₂ y) n' = 0 := by
  have e1 := pairing_box_add_of_opposite n x y; have e2 := pairing_box_add_of_opposite n' x y; have spe_100 := pairing_box_add_of_opposite (x ⊞₂ y) n n'
  rw [h, bilinear_form_zero_right] at spe_100
  simp only [matrix_family_pairing_comm n, matrix_family_pairing_comm n'] at e1 e2
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem integral_bound_succ (u : ℕ → X) (N : ℕ) : (N + 1) * isi_100 (disjoint_average_norm_dist_bounds u N) ≤ isi_100 (large_parameter_bound_add u (N + 1)) := by
  have self := (weighted_barycenter_pairing _ _ u
    (fun _ _ => by positivity : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1))
    (by simp; field_simp : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1)).2
  change ∑ i ∈ _, 1 / (N + 1 : ℝ) * matrix_family_bilinear_form (u i) (disjoint_average_norm_dist_bounds u N) = isi_100 (disjoint_average_norm_dist_bounds u N) ^ 2 at self
  have up := (sum_pairing_le_pairing_sum (disjoint_average_norm_dist_bounds u N) u (N + 1)).trans ((le_abs_self _).trans (abs_bilinear_form_le_1 _ _))
  rw [← Finset.mul_sum, one_div, inv_mul_eq_iff_eq_mul₀ (by positivity)] at self
  simp only [matrix_family_pairing_comm (disjoint_average_norm_dist_bounds u N), self] at up
  rcases (matrix_norm_nonneg (disjoint_average_norm_dist_bounds u N)).eq_or_lt with z | z
  · rw [← z, mul_zero]; exact matrix_norm_nonneg _
  · nlinarith

theorem orthogonal_family_estimate {ξ : X} {P N : ℕ → X} (adj_100 : ∀ i, N i ⊞₂ P i = 0)
    (hξ : ∀ i, matrix_family_bilinear_form ξ (N i) = 0 ∧ matrix_family_bilinear_form ξ (P i) = 0)
    (hN : ∀ i i', i' ≠ i → matrix_family_bilinear_form (N i') (N i) = 0 ∧ matrix_family_bilinear_form (N i') (P i) = 0) {C : ℝ}
    (hC : ∀ i, isi_100 (N i) ^ 2 = C) (n : ℕ) :
    isi_100 (disjoint_average_norm_dist_bounds (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ isi_100 ξ ^ 2 + C / (n + 1) ∧
      dist (disjoint_average_norm_dist_bounds (fun i => ξ ⊞₂ N i) n) ξ ^ 2 ≤ C / (n + 1) := by
  set w : ℕ → X := fun i => ξ ⊞₂ N i with hw
  have par : ∀ {i x}, matrix_family_bilinear_form x (N i) = 0 ∧ matrix_family_bilinear_form x (P i) = 0 → MetricCone.HomogeneousEliminationData (N i) (P i) x := fun hx => by
    rw [MetricCone.HomogeneousEliminationData, hx.1, hx.2, add_zero]
  have step : ∀ m, (∀ i, m ≤ i → matrix_family_bilinear_form (large_parameter_bound_add w m) (N i) = 0 ∧ matrix_family_bilinear_form (large_parameter_bound_add w m) (P i) = 0) ∧
      matrix_family_bilinear_form ξ (large_parameter_bound_add w m) = m * isi_100 ξ ^ 2 ∧ isi_100 (large_parameter_bound_add w m) ^ 2 = m ^ 2 * isi_100 ξ ^ 2 + m * C := by
    intro m
    induction m with
    | zero => simp [large_parameter_bound_add]
    | succ m ih =>
      obtain ⟨o, a, b⟩ := ih
      have q := bilinear_form_add_eq_zero (adj_100 m) (o m le_rfl) (hξ m)
      have e : large_parameter_bound_add w (m + 1) = large_parameter_bound_add w m ⊞₂ ξ ⊞₂ N m := by
        rw [large_parameter_bound_add, hw, MetricCone.HomogeneousEliminationData.indep_pair_reassoc (adj_100 m) (par (o m le_rfl)) (par (hξ m))]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [e]
        exact bilinear_form_add_eq_zero (adj_100 i) (bilinear_form_add_eq_zero (adj_100 i) (o i (by omega)) (hξ i)) (hN i m (by omega))
      rw [e, MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite (adj_100 m) (par q) (par (hξ m)), pairing_add_self, (hξ m).1, norm_add_sq_1,
        norm_add_sq_1, q.1, hC, matrix_family_pairing_comm _ ξ, a, b]
      push_cast
      constructor <;> ring
  have pos : (0 : ℝ) < n + 1 := by positivity
  have h₁ : isi_100 (disjoint_average_norm_dist_bounds w n) ^ 2 ≤ isi_100 ξ ^ 2 + C / (n + 1) := by
    have sq := pow_le_pow_left₀ (mul_nonneg pos.le (matrix_norm_nonneg _)) (integral_bound_succ w n) 2
    rw [(step (n + 1)).2.2, mul_pow] at sq
    push_cast at sq
    rw [add_div' _ _ _ pos.ne', le_div_iff₀ pos]
    nlinarith
  have low := (average_pairing_and_variance w n).1 ξ
  have theta_addition_condition_of_plane_curve : ∀ i, matrix_family_bilinear_form (w i) ξ = isi_100 ξ ^ 2 := fun i => by
    show matrix_family_bilinear_form (ξ ⊞₂ N i) ξ = _
    rw [matrix_family_pairing_comm, binary_sum_comm, pairing_add_self, (hξ i).1, zero_add]
  simp only [theta_addition_condition_of_plane_curve, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at low
  push_cast at low
  rw [mul_div_cancel_left₀ _ pos.ne'] at low
  exact ⟨h₁, by rw [dist_sq_eq_symm_integral]; linarith⟩

theorem local_submodule_congr_eventually_eq {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : disjoint_average_norm_dist_bounds u N = disjoint_average_norm_dist_bounds v N := by
  have := (average_pairing_and_variance u N).2.2.1 v
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)),
    dist_self], zero_div] at this
  exact dist_le_zero.1 this

end Cone

section Ray

variable {K : Type} [Field K] {M M' : Fin_101.{0} K}

theorem elimination_data_of_compatible_pair {a a' x : M.F} (h : Mri_100.compatible_ring_filtrations a a') (hx : Mri_100.weighted_witt_matrix_condition a a' x) :
    MetricCone.HomogeneousEliminationData a a' x :=
  h.weighted_condition_iff_elimination.1 hx

theorem compatible_pair_symm {a a' : M.F} (h : Mri_100.compatible_ring_filtrations a a') : Mri_100.compatible_ring_filtrations a' a :=
  h.symm

theorem box_cone_of_compatible_pair {a a' : M.F} (h : Mri_100.compatible_ring_filtrations a a') : BoxCone {x | Mri_100.weighted_witt_matrix_condition a a' x} :=
  ⟨by simpa using h.weighted_matrix_condition_smul_2 h.weighted_matrix_condition_self 0, fun c x hx => h.weighted_matrix_condition_smul_2 hx c,
    fun x hx y hy => h.weighted_matrix_condition_add_2 hx hy⟩

theorem square_corner_refl (Ξ x : M.F) : SquareCornerBounds Ξ x x :=
  zero_corner_bounds_of_eq (t := 0) rfl

theorem square_corner_bounds_symm_1 {Ξ x y : M.F} (h : SquareCornerBounds Ξ x y) : SquareCornerBounds Ξ y x :=
  (weighted_pairing_comm Ξ y x).trans h

theorem valuation_sub_mul_lt_of_close {Ξ x y z : M.F} (h : SquareCornerBounds Ξ x y) (h' : SquareCornerBounds Ξ y z) : SquareCornerBounds Ξ x z := by
  have := weighted_dist_triangle Ξ x y z
  rw [show weighted_pairing Ξ x y = 0 from h, show weighted_pairing Ξ y z = 0 from h', add_zero] at this
  exact le_antisymm this (matrix_weight_nonneg Ξ x z)

theorem torsion_action_estimate {Ξ x y : M.F} (h : SquareCornerBounds Ξ x y) (c : ℝ≥0) : SquareCornerBounds Ξ (c • x) (c • y) := by
  show weighted_pairing Ξ (c • x) (c • y) = 0
  rw [weighted_pairing_smul, show weighted_pairing Ξ x y = 0 from h, mul_zero]

theorem weighted_pairing_mono {Ξ x y : M.F} {h_arg_3910 x' y' : M'.F}
    (h : ∀ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) ≤ dist (x' ⊞₂ t • h_arg_3910) (y' ⊞₂ t • h_arg_3910)) :
    weighted_pairing Ξ x y ≤ weighted_pairing h_arg_3910 x' y' := by
  unfold weighted_pairing
  exact le_ciInf fun t => (ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t).trans (h t)

end Ray

section Model

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ Θ : Type}

theorem eval_condition_iff_supported {I : Finset prime_measure_index} {y : W.M.F} : (FilteredNilpotentGenerators.extract_weighted_indices I).power_series_evaluation_condition y ↔ supported_on_variables I y := by
  simp [FilteredNilpotentGenerators.power_series_evaluation_condition, FilteredNilpotentGenerators.extract_weighted_indices]

theorem uniform_polynomial_criterion_iff {I : Finset prime_measure_index} {y : W.M.F} : (FilteredNilpotentGenerators.extract_weighted_indices I).uniform_polynomial_criterion W y ↔ finite_prime_integrable_all_steps W I y := by
  simp [FilteredNilpotentGenerators.uniform_polynomial_criterion, FilteredNilpotentGenerators.extract_weighted_indices]

theorem extract_coordinates_eq (I : Finset prime_measure_index) : (FilteredNilpotentGenerators.extract_weighted_indices I).exi_106 W = finite_coordinate_element W I := by
  simp [FilteredNilpotentGenerators.exi_106, FilteredNilpotentGenerators.extract_weighted_indices]

theorem adjoint_spectral_condition_of_disjoint (g : residue_coordinate_space) {I J : Finset prime_measure_index} (h : Disjoint I J) :
    (FilteredNilpotentGenerators.mk g (I ∪ J)).MatrixSplittingConditions ⟨g, I⟩ ⟨g, J⟩ :=
  ⟨g, I, J, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem orbit_preserving_action_fixed {X : Type} [MulAction residue_coordinate_space X] {B : FilteredNilpotentGenerators} {y : X} (hy : B.power_series_evaluation_condition y) {γ : residue_coordinate_space}
    (h₁ : ∀ ω, B.exists_complex_lattice_realization (γ.1 ω) ω) (h₂ : ∀ a b, B.local_orbit_comparison a b → B.local_orbit_comparison (γ.1 a) (γ.1 b)) :
    γ • y = y := by
  obtain ⟨J, blo_104⟩ := (B.g⁻¹ * γ * B.g).2
  have exists_polynomial_lift_with_support : Renaming (B.g⁻¹ * γ * B.g).1 (J \ B.I) := by
    refine ⟨fun ω => funext fun n => ?_, fun ω ω' e => funext fun n => ?_⟩
    · by_cases hn : n.1 ∈ B.I
      · simpa using congrFun (h₁ (B.g.1 ω)) ⟨n.1, hn⟩
      · exact congrFun (blo_104.1 ω) ⟨n.1, fun blo_104 => n.2 (Finset.mem_sdiff.2 ⟨blo_104, hn⟩)⟩
    · obtain ⟨h_mem_733, hnI⟩ := Finset.mem_sdiff.1 n.2
      let ω₁ : characteristic_locus := fun m => if m ∈ B.I then ω' m else ω m
      have e₁ := congrFun (h₂ (B.g.1 ω) (B.g.1 ω₁) (funext fun m => by simp [ω₁, m.2]))
        ⟨n.1, hnI⟩
      have e₂ := congrFun (blo_104.2 ω₁ ω' (funext fun m => by
        by_cases hm : m.1 ∈ B.I
        · simp [ω₁, hm]
        · simpa [ω₁, hm] using congrFun e ⟨m.1, Finset.mem_sdiff.2 ⟨m.2, hm⟩⟩)) ⟨n.1, h_mem_733⟩
      exact e₁.trans e₂
  have := hy _ _ exists_polynomial_lift_with_support Finset.disjoint_sdiff
  rw [mul_smul, mul_smul, smul_inv_smul] at this
  exact smul_left_cancel _ this

variable [W.IsDense]

theorem elimination_of_disjoint {B : FilteredNilpotentGenerators} {y : W.M.F} (h : B.power_series_evaluation_condition y) : MetricCone.HomogeneousEliminationData (B.top W) (B.exi_106 W) y :=
  (FilteredNilpotentGenerators.adj_100 B).weighted_condition_iff_elimination.1 (FilteredNilpotentGenerators.weighted_condition_of_power_series h)

omit [W.IsDense] in
theorem boundary_add_top_eq_zero (B : FilteredNilpotentGenerators) : B.exi_106 W ⊞₂ B.top W = 0 :=
  (binary_sum_comm _ _).trans (FilteredNilpotentGenerators.adj_100 B)

omit [W.IsDense] in
private theorem cone_nonnegative_ray (x : W.M.F) : BoxCone (Set.range fun c : ℝ≥0 => c • x) where
  zero := ⟨0, MetricCone.nnreal_zero_smul x⟩
  smul := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (smul_add_smul_same a b x).symm⟩

theorem bilinear_add_eq_right_of_indep {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : mem_polar_cone_1 x)
    (hx : bou_100 Z x) (hy : bou_100 Z' y) (hu : bou_100 Z' u) : matrix_family_bilinear_form (x ⊞₂ y) u = matrix_family_bilinear_form y u := by
  obtain ⟨B, hB, hB'⟩ := h.periodic_relation_of_coefficients
  have := (dist_add_le_on_compact (cone_nonnegative_ray x) (FilteredNilpotentGenerators.polynomial_criterion_closed_box_cone B).1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [bilinear_form_smul_left, bilinear_form_eq_zero_of_polar_1 hN (hx.on hB) hz, mul_zero]) ⟨1, rfl⟩
    ⟨0, rfl⟩ (hy.exists_common_exceptional_integer hB') (hu.exists_common_exceptional_integer hB')).2.1
  simpa using this

theorem weighted_pairing_disjoint_support {I J : Finset prime_measure_index} (hd : Disjoint J I) {Ξ h_arg_11958 x y : W.M.F} (hN : mem_polar_cone_1 h_arg_11958)
    (h₂ : supported_on_variables J h_arg_11958) (h_loc_23822 : supported_on_variables I Ξ) (hx : supported_on_variables I x) (hy : supported_on_variables I y) :
    weighted_pairing (Ξ ⊞₂ h_arg_11958) x y = weighted_pairing Ξ x y := by
  have c := fun (t : ℝ≥0) {z w : W.M.F} (hz : supported_on_variables I z) (hw : supported_on_variables I w) =>
    dist_translate_and_assoc (B := FilteredNilpotentGenerators.extract_weighted_indices J) (hN.smul t) (eval_condition_iff_supported.2 ((supported_box_cone_and_closed J).1.smul t _ h₂))
      (uniform_polynomial_criterion_iff.2 (hz.exists_common_exceptional_integer hd)) (uniform_polynomial_criterion_iff.2 (hw.exists_common_exceptional_integer hd))
  have hI : ∀ (t : ℝ≥0) {z}, supported_on_variables I z → supported_on_variables I (z ⊞₂ t • Ξ) := fun t _ hz =>
    (supported_box_cone_and_closed I).1.box _ hz _ ((supported_box_cone_and_closed I).1.smul t _ h_loc_23822)
  have key : ∀ (t : ℝ≥0) z, supported_on_variables I z → z ⊞₂ t • (Ξ ⊞₂ h_arg_11958) = t • h_arg_11958 ⊞₂ (z ⊞₂ t • Ξ) :=
    fun t z hz => by
      rw [smul_metric_cone_box, binary_sum_comm z, binary_sum_comm (t • Ξ), ← (c t ((supported_box_cone_and_closed I).1.smul t _ h_loc_23822) hz).2,
        binary_sum_comm z]
  unfold weighted_pairing
  exact iInf_congr fun t => by rw [key t x hx, key t y hy]; exact (c t (hI t hx) (hI t hy)).1

end Model

end Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
