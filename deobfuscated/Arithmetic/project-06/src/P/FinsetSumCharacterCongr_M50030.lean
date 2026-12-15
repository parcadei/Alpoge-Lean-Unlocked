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

theorem finset_sum_character_congr_1 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s v := by
  rw [prime_power_fiber_scaling_finset_sum, prime_power_fiber_scaling_finset_sum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

theorem sum_pair_eq_binary_sum [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → X) : prime_power_fiber_scaling_finset_sum {a, b} u = u a ⊞₂ u b := by
  have perm : ({a, b} : Finset σ).toList.Perm [a, b] := by
    simpa using Finset.toList_insert (s := {b}) (a := a) (by simpa using h)
  rcases List.perm_pair.1 perm with e | e <;> simp [prime_power_fiber_scaling_finset_sum, e, binary_sum_comm (u b)]

theorem sum_eq_pair_add_sum_erase (u : Fin 2 → X) : prime_power_fiber_scaling_finset_sum Finset.univ u = u 0 ⊞₂ u 1 :=
  sum_pair_eq_binary_sum (a := (0 : Fin 2)) (b := 1) (by simp) u

theorem finset_sum_character_zero {s : Finset σ} {u : σ → X} (h : ∀ i ∈ s, u i = 0) : prime_power_fiber_scaling_finset_sum s u = 0 :=
  BoxCone.prime_power_fiber_scaling_finset_sum (𝒦 := {0}) ⟨rfl, by simp, by simp⟩ h

theorem sum_character_eq_single {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X} (hu : ∀ i ∈ s, i ≠ a → u i = 0) :
    prime_power_fiber_scaling_finset_sum s u = u a := by
  classical
  have flat : AdditivePairingCone (Set.range fun c : ℝ≥0 => c • u a) := by
    refine ⟨⟨0, MetricCone.nnreal_zero_smul _⟩, ?_, ?_, ?_⟩
    · rintro c _ ⟨b, rfl⟩; exact ⟨c * b, mul_smul _ _ _⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩; exact ⟨b + c, (smul_add_smul_same _ _ _).symm⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ z -
      rw [smul_add_smul_same, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, NNReal.coe_add, add_mul]
  rw [← Finset.insert_erase ha, uniformized_polar_family_bound flat (Finset.notMem_erase a s),
    finset_sum_character_zero fun i hi => hu i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi), box_zero_eq_top]
  intro i hi
  rcases eq_or_ne i a with rfl | eva_108
  · exact ⟨1, one_smul _ _⟩
  · rw [hu i (by rwa [Finset.insert_erase ha] at hi) eva_108]; exact flat.zero

theorem AdditivePairingCone.cone_add_add_swap {𝒦 : Set X} (h : AdditivePairingCone 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦)
    (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.indep_pair_reassoc ha hb (h.box _ hc _ hd), ← h.indep_pair_reassoc hb hc hd, binary_sum_comm b c, h.indep_pair_reassoc hc hb hd,
    ← h.indep_pair_reassoc ha hc (h.box _ hb _ hd)]

theorem pair_finset_sum {𝒦 : Set X} (h : AdditivePairingCone 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (wed_100 : ∀ i ∈ s, v i ∈ 𝒦) : prime_power_fiber_scaling_finset_sum s u ⊞₂ prime_power_fiber_scaling_finset_sum s v = prime_power_fiber_scaling_finset_sum s fun i => u i ⊞₂ v i := by
  classical
  have cone : BoxCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
  induction s using Finset.induction_on with
  | empty => simp [prime_power_fiber_scaling_finset_sum]
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => wed_100 i (Finset.mem_insert_of_mem hi)
    rw [uniformized_polar_family_bound h ha hu, uniformized_polar_family_bound h ha wed_100, uniformized_polar_family_bound h ha fun i hi => h.box _ (hu i hi) _ (wed_100 i hi),
      ← ih hu' hv', AdditivePairingCone.cone_add_add_swap h (hu a (by simp)) (cone.prime_power_fiber_scaling_finset_sum hu') (wed_100 a (by simp)) (cone.prime_power_fiber_scaling_finset_sum hv')]

theorem pairing_add_self (ξ x : X) : matrix_family_bilinear_form ξ (x ⊞₂ ξ) = matrix_family_bilinear_form ξ x + isi_100 ξ ^ 2 := by
  have h₁ := dist_add_right_1 x ξ
  have h₂ := dist_add_right_1 ξ x
  rw [binary_sum_comm ξ x] at h₂
  rw [matrix_family_bilinear_form, h₂, norm_add_sq_1, matrix_family_pairing_comm x]
  ring

theorem bilinear_form_add_eq_zero {n n' x y : X} (h : n ⊞₂ n' = 0) (hx : matrix_family_bilinear_form x n = 0 ∧ matrix_family_bilinear_form x n' = 0) (hy : matrix_family_bilinear_form y n = 0 ∧ matrix_family_bilinear_form y n' = 0) :
    matrix_family_bilinear_form (x ⊞₂ y) n = 0 ∧ matrix_family_bilinear_form (x ⊞₂ y) n' = 0 := by
  have h₁ := pairing_box_add_of_opposite n x y
  have h₂ := pairing_box_add_of_opposite n' x y
  have h₃ := bilinear_add_nonpos_of_sum_zero h (x ⊞₂ y)
  simp only [matrix_family_pairing_comm n, matrix_family_pairing_comm n', hx.1, hx.2, hy.1, hy.2] at h₁ h₂
  constructor <;> linarith

theorem integral_bound_succ (u : ℕ → X) (N : ℕ) : (N + 1) * isi_100 (disjoint_average_norm_dist_bounds u N) ≤ isi_100 (large_parameter_bound_add u (N + 1)) := by
  have pos : (0 : ℝ) < N + 1 := by positivity
  have h₁ := (weighted_barycenter_pairing (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u (fun _ _ => by positivity)
    (by simp; field_simp)).2
  rw [← Finset.mul_sum] at h₁
  change _ * ∑ i ∈ _, matrix_family_bilinear_form (u i) (disjoint_average_norm_dist_bounds u N) = isi_100 (disjoint_average_norm_dist_bounds u N) ^ 2 at h₁
  simp only [matrix_family_pairing_comm _ (disjoint_average_norm_dist_bounds u N)] at h₁
  have h₂ := (sum_pairing_le_pairing_sum (disjoint_average_norm_dist_bounds u N) u (N + 1)).trans (le_abs_self _ |>.trans (abs_bilinear_form_le_1 _ _))
  rcases (matrix_norm_nonneg (disjoint_average_norm_dist_bounds u N)).eq_or_lt with e | lt
  · rw [← e, mul_zero]; exact matrix_norm_nonneg _
  · refine le_of_mul_le_mul_left ?_ lt
    have : ∑ i ∈ Finset.range (N + 1), matrix_family_bilinear_form (disjoint_average_norm_dist_bounds u N) (u i) = (N + 1) * isi_100 (disjoint_average_norm_dist_bounds u N) ^ 2 := by
      rw [← h₁]; field_simp
    nlinarith

theorem orthogonal_family_estimate {ξ : X} {P N : ℕ → X} (adj_100 : ∀ i, N i ⊞₂ P i = 0) (hξ : ∀ i, matrix_family_bilinear_form ξ (N i) = 0 ∧ matrix_family_bilinear_form ξ (P i) = 0)
    (hN : ∀ i i', i' ≠ i → matrix_family_bilinear_form (N i') (N i) = 0 ∧ matrix_family_bilinear_form (N i') (P i) = 0) {C : ℝ} (hC : ∀ i, isi_100 (N i) ^ 2 = C)
    (n : ℕ) : isi_100 (disjoint_average_norm_dist_bounds (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ isi_100 ξ ^ 2 + C / (n + 1) ∧
      dist (disjoint_average_norm_dist_bounds (fun i => ξ ⊞₂ N i) n) ξ ^ 2 ≤ C / (n + 1) := by
  have par : ∀ {i x}, matrix_family_bilinear_form x (N i) = 0 ∧ matrix_family_bilinear_form x (P i) = 0 → MetricCone.HomogeneousEliminationData (N i) (P i) x := fun hx => by
    rw [MetricCone.HomogeneousEliminationData, hx.1, hx.2, add_zero]
  have sum : ∀ m, (∀ i ≥ m, matrix_family_bilinear_form (large_parameter_bound_add (fun i => ξ ⊞₂ N i) m) (N i) = 0 ∧
      matrix_family_bilinear_form (large_parameter_bound_add (fun i => ξ ⊞₂ N i) m) (P i) = 0) ∧ matrix_family_bilinear_form ξ (large_parameter_bound_add (fun i => ξ ⊞₂ N i) m) = m * isi_100 ξ ^ 2 ∧
      isi_100 (large_parameter_bound_add (fun i => ξ ⊞₂ N i) m) ^ 2 = m ^ 2 * isi_100 ξ ^ 2 + m * C := by
    intro m
    induction m with
    | zero => simp [large_parameter_bound_add]
    | succ m ih =>
      obtain ⟨i₁, i₂, i₃⟩ := ih
      have p₁ := bilinear_form_add_eq_zero (adj_100 m) (i₁ m le_rfl) (hξ m)
      refine ⟨fun i hi => bilinear_form_add_eq_zero (adj_100 i) (i₁ i (by omega)) (bilinear_form_add_eq_zero (adj_100 i) (hξ i) (hN i m (by omega))), ?_⟩
      rw [large_parameter_bound_add, ← MetricCone.HomogeneousEliminationData.indep_pair_reassoc (adj_100 m) (par (i₁ m le_rfl)) (par (hξ m)),
        MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite (adj_100 m) (par p₁) (par (hξ m)), pairing_add_self, norm_add_sq_1, norm_add_sq_1, p₁.1, (hξ m).1,
        matrix_family_pairing_comm _ ξ, i₂, i₃, hC]
      push_cast
      constructor <;> ring
  have pos : (0 : ℝ) < n + 1 := by positivity
  have h₁ : isi_100 (disjoint_average_norm_dist_bounds (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ isi_100 ξ ^ 2 + C / (n + 1) := by
    have := pow_le_pow_left₀ (mul_nonneg pos.le (matrix_norm_nonneg _)) (integral_bound_succ (fun i => ξ ⊞₂ N i) n) 2
    rw [(sum _).2.2, mul_pow] at this
    push_cast at this
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (pow_pos pos 2)
    field_simp
  have h₂ := (average_pairing_and_variance (fun i => ξ ⊞₂ N i) n).1 ξ
  simp only [matrix_family_pairing_comm _ ξ, binary_sum_comm ξ, pairing_add_self, (hξ _).1, zero_add, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h₂
  simp only [binary_sum_comm _ ξ] at h₂
  push_cast at h₂
  rw [mul_div_cancel_left₀ _ pos.ne'] at h₂
  exact ⟨h₁, by rw [dist_sq_eq_symm_integral, matrix_family_pairing_comm]; linarith⟩

theorem local_submodule_congr_eventually_eq {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : disjoint_average_norm_dist_bounds u N = disjoint_average_norm_dist_bounds v N := by
  refine dist_le_zero.1 (((average_pairing_and_variance u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), dist_self], zero_div]
end Cone

section Ray
variable {K : Type} [Field K] {M M' : Fin_101.{0} K}

theorem elimination_data_of_compatible_pair {a a' x : M.F} (h : Mri_100.compatible_ring_filtrations a a') (hx : Mri_100.weighted_witt_matrix_condition a a' x) : MetricCone.HomogeneousEliminationData a a' x :=
  (h.filtration_split_iff x).1 hx
theorem compatible_pair_symm {a a' : M.F} (h : Mri_100.compatible_ring_filtrations a a') : Mri_100.compatible_ring_filtrations a' a := (binary_sum_comm a' a).trans h
theorem box_cone_of_compatible_pair {a a' : M.F} (h : Mri_100.compatible_ring_filtrations a a') : BoxCone {x | Mri_100.weighted_witt_matrix_condition a a' x} where
  zero := (h.filtration_split_iff _).2 (vanishes_iff_of_homogeneous_elimination a a')
  smul c _ hx := (h.filtration_split_iff _).2 ((elimination_data_of_compatible_pair h hx).smul c)
  box _ hx _ hy := (h.filtration_split_iff _).2 (MetricCone.HomogeneousEliminationData.box h (elimination_data_of_compatible_pair h hx) (elimination_data_of_compatible_pair h hy))

theorem square_corner_refl (Ξ x : M.F) : SquareCornerBounds Ξ x x := zero_corner_bounds_of_eq (t := 0) rfl
theorem square_corner_bounds_symm_1 {Ξ x y : M.F} (h : SquareCornerBounds Ξ x y) : SquareCornerBounds Ξ y x := (weighted_pairing_comm Ξ y x).trans h
theorem valuation_sub_mul_lt_of_close {Ξ x y z : M.F} (h : SquareCornerBounds Ξ x y) (h' : SquareCornerBounds Ξ y z) : SquareCornerBounds Ξ x z :=
  le_antisymm ((weighted_dist_triangle Ξ x y z).trans_eq (by rw [h, h', add_zero])) (matrix_weight_nonneg Ξ x z)
theorem torsion_action_estimate {Ξ x y : M.F} (h : SquareCornerBounds Ξ x y) (c : ℝ≥0) : SquareCornerBounds Ξ (c • x) (c • y) := by
  rw [SquareCornerBounds, weighted_pairing_smul, h, mul_zero]
theorem weighted_pairing_mono {Ξ x y : M.F} {h_arg_3910 x' y' : M'.F}
    (h : ∀ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) ≤ dist (x' ⊞₂ t • h_arg_3910) (y' ⊞₂ t • h_arg_3910)) :
    weighted_pairing Ξ x y ≤ weighted_pairing h_arg_3910 x' y' := ciInf_mono ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ h
end Ray

section Model
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ Θ : Type}

theorem eval_condition_iff_supported {I : Finset prime_measure_index} {y : W.M.F} : (FilteredNilpotentGenerators.extract_weighted_indices I).power_series_evaluation_condition y ↔ supported_on_variables I y := by
  rw [FilteredNilpotentGenerators.power_series_evaluation_condition, FilteredNilpotentGenerators.extract_weighted_indices, inv_one, one_smul]
theorem uniform_polynomial_criterion_iff {I : Finset prime_measure_index} {y : W.M.F} : (FilteredNilpotentGenerators.extract_weighted_indices I).uniform_polynomial_criterion W y ↔ finite_prime_integrable_all_steps W I y := by
  rw [FilteredNilpotentGenerators.uniform_polynomial_criterion, FilteredNilpotentGenerators.extract_weighted_indices, inv_one, one_smul]
theorem extract_coordinates_eq (I : Finset prime_measure_index) : (FilteredNilpotentGenerators.extract_weighted_indices I).exi_106 W = finite_coordinate_element W I := one_smul _ _
theorem adjoint_spectral_condition_of_disjoint (g : residue_coordinate_space) {I J : Finset prime_measure_index} (h : Disjoint I J) :
    (FilteredNilpotentGenerators.mk g (I ∪ J)).MatrixSplittingConditions ⟨g, I⟩ ⟨g, J⟩ := ⟨g, I, J, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem orbit_preserving_action_fixed {X : Type} [MulAction residue_coordinate_space X] {B : FilteredNilpotentGenerators} {y : X} (hy : B.power_series_evaluation_condition y) {γ : residue_coordinate_space}
    (h₁ : ∀ ω, B.exists_complex_lattice_realization (γ.1 ω) ω) (h₂ : ∀ a b, B.local_orbit_comparison a b → B.local_orbit_comparison (γ.1 a) (γ.1 b)) : γ • y = y := by
  obtain ⟨J, blo_104⟩ := (B.g⁻¹ * γ * B.g).2
  have exists_polynomial_lift_with_support : Renaming (B.g⁻¹ * γ * B.g).1 (J \ B.I) := by
    refine ⟨fun ω => funext fun n => ?_, fun ω ω' e => funext fun n => ?_⟩
    · by_cases hn : n.1 ∈ B.I
      · simpa using congrFun (h₁ (B.g.1 ω)) ⟨n.1, hn⟩
      · exact congrFun (blo_104.1 ω) ⟨n.1, fun blo_104 => n.2 (Finset.mem_sdiff.2 ⟨blo_104, hn⟩)⟩
    · obtain ⟨h_mem_733, hnI⟩ := Finset.mem_sdiff.1 n.2
      let ω₁ : characteristic_locus := fun m => if m ∈ B.I then ω' m else ω m
      have e₁ := congrFun (h₂ (B.g.1 ω) (B.g.1 ω₁) (funext fun m => by simp [ω₁, m.2])) ⟨n.1, hnI⟩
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
  elimination_data_of_compatible_pair B.adj_100 (FilteredNilpotentGenerators.weighted_condition_of_power_series h)
omit [W.IsDense] in
theorem boundary_add_top_eq_zero (B : FilteredNilpotentGenerators) : B.exi_106 W ⊞₂ B.top W = 0 := compatible_pair_symm B.adj_100

theorem bilinear_add_eq_right_of_indep {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : mem_polar_cone_1 x) (hx : bou_100 Z x)
    (hy : bou_100 Z' y) (hu : bou_100 Z' u) : matrix_family_bilinear_form (x ⊞₂ y) u = matrix_family_bilinear_form y u := by
  simpa using (polar_cone_of_indep h hN (x' := 0) (fun p _ => (bilinear_form_zero_left p).le) (by simpa using hN) hx
    (box_cone_and_is_closed_of_bounded_parameters Z).1.zero hy hu).2.1

theorem weighted_pairing_disjoint_support {I J : Finset prime_measure_index} (hd : Disjoint J I) {Ξ h_arg_11958 x y : W.M.F} (hN : mem_polar_cone_1 h_arg_11958) (h₂ : supported_on_variables J h_arg_11958)
    (h_loc_23822 : supported_on_variables I Ξ) (hx : supported_on_variables I x) (hy : supported_on_variables I y) : weighted_pairing (Ξ ⊞₂ h_arg_11958) x y = weighted_pairing Ξ x y := by
  refine iInf_congr fun t => ?_
  have on : (FilteredNilpotentGenerators.extract_weighted_indices J).power_series_evaluation_condition (t • h_arg_11958) := eval_condition_iff_supported.2 ((supported_box_cone_and_closed J).1.smul t _ h₂)
  have off : ∀ {z : W.M.F}, supported_on_variables I z → (FilteredNilpotentGenerators.extract_weighted_indices J).uniform_polynomial_criterion W z := fun hz => uniform_polynomial_criterion_iff.2 (hz.exists_common_exceptional_integer hd)
  have h_loc_5954 := (supported_box_cone_and_closed I).1.smul t _ h_loc_23822
  have e : ∀ {z : W.M.F}, supported_on_variables I z → z ⊞₂ t • (Ξ ⊞₂ h_arg_11958) = t • h_arg_11958 ⊞₂ (z ⊞₂ t • Ξ) := fun {z} hz => by
    rw [binary_sum_comm z (t • Ξ), (dist_translate_and_assoc (hN.smul t) on (off h_loc_5954) (off hz)).2, smul_metric_cone_box, binary_sum_comm (t • Ξ), binary_sum_comm z]
  rw [e hx, e hy]
  exact (dist_translate_and_assoc (hN.smul t) on (off ((supported_box_cone_and_closed I).1.box _ hx _ h_loc_5954))
    (off ((supported_box_cone_and_closed I).1.box _ hy _ h_loc_5954))).1
end Model

end Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
