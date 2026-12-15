module

public import P.FiniteFiberMapEqModification_M81457

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.weighted_order_bound
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
variable {M : Fin_101.{0} K}

theorem eq_of_sq_le_of_pairing_le {X : Type*} [MetricSpace X] [MetricCone X] {x y : X} (h : isi_100 x ^ 2 + isi_100 y ^ 2 ≤ 2 * matrix_family_bilinear_form x y) :
    x = y := by
  have h₁ := dist_sq_eq_symm_integral x y
  have h₂ : dist x y ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₂)

theorem twice_pairing_le_sum_norm_sq {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) : 2 * matrix_family_bilinear_form x y ≤ isi_100 x ^ 2 + isi_100 y ^ 2 := by
  have h₁ := dist_sq_eq_symm_integral x y
  nlinarith [sq_nonneg (dist x y)]

theorem one_point_weight_comparison [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {y : OnePoint K → BoundedLieFiltration M} (hn : Mri_100.compatible_ring_filtrations (y a) (y b)) (hz : Mri_100.weighted_witt_matrix_condition (y a) (y b) (y c)) (s : OnePoint K) :
    finite_point_modification p {a, b, c} y s = y c := by
  have to_homogeneous_elimination_data : HomogeneousEliminationData (y a) (y b) (y c) := (hn.filtration_split_iff _).1 hz
  have hn' : y b ⊞₂ y a = 0 := by rw [binary_sum_comm]; exact hn
  let y₀ : OnePoint K → BoundedLieFiltration M := fun v => if v = a then 0 else y v
  let α : OnePoint K → ℝ≥0 := fun v => if v = a then 1 else 0
  have hy : ∀ v, y v = y₀ v ⊞₂ α v • y a := fun v => by
    by_cases wed_100 : v = a <;> simp [y₀, α, wed_100]
  have hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), Mri_100.weighted_witt_matrix_condition (y a) (y b) (y₀ v) := fun v wed_100 => by
    rw [hn.filtration_split_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at wed_100
    rcases wed_100 with rfl | rfl | rfl
    · simp [y₀]
    · simpa [y₀, hab.symm, HomogeneousEliminationData] using (elimination_data_of_sum_eq_zero hn').symm
    · simpa [y₀, hac.symm, HomogeneousEliminationData] using to_homogeneous_elimination_data
  have hsum : ∑ v ∈ ({a, b, c} : Finset (OnePoint K)), α v = 1 := by simp [α]
  have hsub : finite_point_modification p {a, b, c} y₀ s = finite_point_modification p {b, c} y₀ s :=
    finite_point_modification_stable p y₀ s (Finset.subset_insert _ _) fun v wed_100 hv' => by
      rcases Finset.mem_insert.1 wed_100 with rfl | wed_100
      · simp [y₀]
      · exact absurd wed_100 hv'
  rw [finite_point_modification_congr p _ y _ s fun v _ => hy v, finite_modification_add_smul p _ y₀ s hn hk α, hsum, one_smul, hsub,
    finite_modification_pair p y₀ s hbc]
  simp only [y₀, hab.symm, hac.symm, ite_false]
  rw [binary_sum_comm (y b)]
  exact HomogeneousEliminationData.presentation_support_restriction hn' to_homogeneous_elimination_data.symm

theorem eventually_residue_bound_five [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x y z : BoundedLieFiltration M) : ∃ l : OnePoint K → BoundedLieFiltration M, l a = x ∧ l b = y ∧ l c = z ∧ ∀ ξ : scalar_extension_condition_1 p M,
      TranscendentalParameter.PolynomialGrowthFiltration {a, b, c} l ξ = TranscendentalParameter.estimate_of_single_depth_weight a x ξ + TranscendentalParameter.estimate_of_single_depth_weight b y ξ + TranscendentalParameter.estimate_of_single_depth_weight c z ξ - ξ.coefficient_bound_of_algebraic_independence := by
  let l : OnePoint K → BoundedLieFiltration M := fun v => if v = a then x else if v = b then y else z
  have la : l a = x := by simp [l]
  have lb : l b = y := by simp [l, hab.symm]
  have lc : l c = z := by simp [l, hac.symm, hbc.symm]
  refine ⟨l, la, lb, lc, fun ξ => ?_⟩
  rw [TranscendentalParameter.PolynomialGrowthFiltration, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, la, lb, lc, add_assoc]

theorem three_point_pairing_identity {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n n' z : BoundedLieFiltration M}
    (hn : Mri_100.compatible_ring_filtrations n n') (hz : HomogeneousEliminationData n n' z) {ξ : scalar_extension_condition_1 p M} (hξ : ξ.transcendental_parameter_condition) :
    TranscendentalParameter.estimate_of_single_depth_weight a n ξ + TranscendentalParameter.estimate_of_single_depth_weight b n' ξ + TranscendentalParameter.estimate_of_single_depth_weight c z ξ - ξ.coefficient_bound_of_algebraic_independence ≤ matrix_family_bilinear_form ξ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z) := by
  classical
  obtain ⟨l, la, lb, lc, hl⟩ := eventually_residue_bound_five (p := p) hab hac hbc n n' z
  have hh : linear_relation_space p {a, b, c} l = TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z := TranscendentalParameter.ext_of_fiber_eq _ _ fun s => by
    rw [finite_fiber_map_eq_modification, TranscendentalParameter.recover_lattice_coordinate, one_point_weight_comparison hab hac hbc (by rwa [la, lb]) (by rwa [la, lb, lc, hn.filtration_split_iff]), lc]
  have h := (transcendental_submodule_condition p {a, b, c} l).le ξ hξ
  rwa [hh, hl] at h

theorem frobenius_transcendence_condition (u : BoundedLieFiltration M) : (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) u).transcendental_parameter_condition := by simp [TranscendentalParameter.transcendental_parameter_condition, TranscendentalParameter.specialization_relation_vanishes]

theorem triple_estimate_identity {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : BoundedLieFiltration M) {ξ : scalar_extension_condition_1 p M}
    (hξ : ξ.transcendental_parameter_condition) : TranscendentalParameter.estimate_of_single_depth_weight a x ξ + TranscendentalParameter.estimate_of_single_depth_weight b y ξ + TranscendentalParameter.estimate_of_single_depth_weight c z ξ - ξ.coefficient_bound_of_algebraic_independence + (matrix_family_bilinear_form x u + matrix_family_bilinear_form y u + matrix_family_bilinear_form z u) ≤
      TranscendentalParameter.estimate_of_single_depth_weight a x (ξ ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) + TranscendentalParameter.estimate_of_single_depth_weight b y (ξ ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) + TranscendentalParameter.estimate_of_single_depth_weight c z (ξ ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) -
        TranscendentalParameter.coefficient_bound_of_algebraic_independence (ξ ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) := by
  classical
  obtain ⟨l, -, -, -, hl⟩ := eventually_residue_bound_five (p := p) hab hac hbc x y z
  have h := TranscendentalParameter.growth_superadditive_of_sum {a, b, c} l hξ (frobenius_transcendence_condition u)
  simpa only [hl, TranscendentalParameter.single_depth_eq_pairing, TranscendentalParameter.coefficient_bound_of_algebraic_independence, TranscendentalParameter.specialization_relation_vanishes, ENNReal.toReal_zero, sub_zero] using h

theorem two_point_depth_weight_le {a b : OnePoint K} (hab : a ≠ b) {n n' : BoundedLieFiltration M} (hn : Mri_100.compatible_ring_filtrations n n') {ξ : scalar_extension_condition_1 p M}
    (hξ : ξ.transcendental_parameter_condition) : TranscendentalParameter.estimate_of_single_depth_weight a n ξ + TranscendentalParameter.estimate_of_single_depth_weight b n' ξ ≤ ξ.coefficient_bound_of_algebraic_independence := by
  have h := marked_fiber_dichotomy_of_val_le_two p hab n n' hξ
  rw [show n ⊞₂ n' = 0 from hn, ← MetricCone.nnreal_zero_smul (0 : BoundedLieFiltration M), TranscendentalParameter.filtration_transform_smul, MetricCone.nnreal_zero_smul, bilinear_form_zero_right] at h
  linarith

theorem pairing_le_sum_sq (s : OnePoint K) (z : BoundedLieFiltration M) (ξ : scalar_extension_condition_1 p M) : 2 * TranscendentalParameter.estimate_of_single_depth_weight s z ξ ≤ isi_100 z ^ 2 + isi_100 ξ ^ 2 := by
  have h₁ := TranscendentalParameter.depth_weight_le_pairing ξ s z
  have h₂ := twice_pairing_le_sum_norm_sq z (ξ.exi_113 s)
  rw [TranscendentalParameter.integrality_invariant_under_modification_1] at h₂
  linarith

theorem recover_scaled_coordinate {s : OnePoint K} {z : BoundedLieFiltration M} {ξ : scalar_extension_condition_1 p M} (h : isi_100 z ^ 2 + isi_100 ξ ^ 2 ≤ 2 * TranscendentalParameter.estimate_of_single_depth_weight s z ξ) :
    ξ.exi_113 s = z := by
  have h₁ := TranscendentalParameter.depth_weight_le_pairing ξ s z
  exact (eq_of_sq_le_of_pairing_le (by rw [TranscendentalParameter.integrality_invariant_under_modification_1]; linarith)).symm

structure Frame (η : scalar_extension_condition_1 p M) (a b c : OnePoint K) (n n' y : BoundedLieFiltration M) : Prop where
  norm_bound_operator_action : a ≠ b
  ac : a ≠ c
  eval_eq_zero_of_aeval_eq_zero_of_indep : b ≠ c
  adj_100 : Mri_100.compatible_ring_filtrations n n'
  fin : η.transcendental_parameter_condition
  dg : η.coefficient_bound_of_algebraic_independence ≤ TranscendentalParameter.estimate_of_single_depth_weight a n η + TranscendentalParameter.estimate_of_single_depth_weight b n' η
  full : isi_100 y ^ 2 + isi_100 η ^ 2 ≤ 2 * TranscendentalParameter.estimate_of_single_depth_weight c y η

namespace Frame
variable {η : scalar_extension_condition_1 p M} {a b c : OnePoint K} {n n' y z : BoundedLieFiltration M}

theorem pairing_bound_of_norm_perturbation (h : Frame η a b c n n' y) (hz : HomogeneousEliminationData n n' z) {ε : ℝ≥0} (hε : 0 < ε) :
    matrix_family_bilinear_form y z ≤ matrix_family_bilinear_form η (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z) + ε * isi_100 z ^ 2 / 2 := by
  have h₁ := three_point_pairing_identity h.norm_bound_operator_action h.ac h.eval_eq_zero_of_aeval_eq_zero_of_indep h.adj_100 (hz.smul ε) h.fin
  rw [TranscendentalParameter.filtration_transform_smul, matrix_family_bilinear_form_smul_right] at h₁
  have h₂ := TranscendentalParameter.weight_sub_le_dist_mul_sqrt η c y (ε • z)
  have h₃ := dist_sq_eq_symm_integral y (ε • z)
  rw [matrix_family_bilinear_form_smul_right, gauss_valuation_smul] at h₃
  have h₄ : isi_100 y = isi_100 η := by rw [← recover_scaled_coordinate h.full, TranscendentalParameter.integrality_invariant_under_modification_1]
  have h₅ := sq_nonneg (dist y (ε • z) - isi_100 η)
  have hε' : (0 : ℝ) < ε := hε
  have h₆ : ε * matrix_family_bilinear_form y z ≤ ε * (matrix_family_bilinear_form η (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z) + ε * isi_100 z ^ 2 / 2) := by
    have h₇ := h.full
    rw [h₄] at h₃ h₇
    nlinarith [h.dg]
  exact le_of_mul_le_mul_left h₆ hε'

theorem bilinear_form_eq_of_frame (h : Frame η a b c n n' y) (hz : HomogeneousEliminationData n n' z) : matrix_family_bilinear_form η (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z) = matrix_family_bilinear_form y z := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun δ hδ => ?_)
  · simpa only [TranscendentalParameter.recover_lattice_coordinate, recover_scaled_coordinate h.full] using TranscendentalParameter.bilinear_form_le_specialization η (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z) c
  · have hpos : 0 < δ / (isi_100 z ^ 2 + 1) := by positivity
    have h₁ : matrix_family_bilinear_form y z ≤ matrix_family_bilinear_form η (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z) + δ / (isi_100 z ^ 2 + 1) * isi_100 z ^ 2 / 2 :=
      h.pairing_bound_of_norm_perturbation hz (ε := ⟨_, hpos.le⟩) hpos
    have h₂ : δ / (isi_100 z ^ 2 + 1) * isi_100 z ^ 2 ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

theorem local_weight_eq_mul_of_rank_eq (h : Frame η a b c n n' y) (hz : HomogeneousEliminationData n n' z) :
    TranscendentalParameter.estimate_of_single_depth_weight a z η = TranscendentalParameter.estimate_of_single_depth_weight a n η + matrix_family_bilinear_form y (z ⊞₂ n') := by
  have hn' : n' ⊞₂ n = 0 := by rw [binary_sum_comm]; exact h.adj_100
  have hk : HomogeneousEliminationData n n' (z ⊞₂ n') := hz.box h.adj_100 (elimination_data_of_sum_eq_zero hn').symm
  have h₁ := TranscendentalParameter.estimate_add_limit_le_translate η a n (z ⊞₂ n')
  rw [binary_sum_comm n, HomogeneousEliminationData.presentation_support_restriction hn' hz.symm, matrix_family_pairing_comm, h.bilinear_form_eq_of_frame hk] at h₁
  have h₂ := marked_fiber_dichotomy_of_val_le_two p h.norm_bound_operator_action z n' h.fin
  rw [h.bilinear_form_eq_of_frame hk] at h₂
  linarith [h.dg]
end Frame

end Ari_102.PrimeLocalAnalysis.weighted_order_bound
