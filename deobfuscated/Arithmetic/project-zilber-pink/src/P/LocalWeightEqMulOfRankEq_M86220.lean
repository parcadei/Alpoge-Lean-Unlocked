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

theorem eq_of_sq_le_of_pairing_le {X : Type*} [MetricSpace X] [MetricCone X] {x y : X}
    (h : isi_100 x ^ 2 + isi_100 y ^ 2 ≤ 2 * matrix_family_bilinear_form x y) : x = y :=
  dist_le_zero.1 (by nlinarith [dist_sq_eq_symm_integral x y])

theorem twice_pairing_le_sum_norm_sq {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) :
    2 * matrix_family_bilinear_form x y ≤ isi_100 x ^ 2 + isi_100 y ^ 2 := by
  nlinarith [dist_sq_eq_symm_integral x y]

theorem frobenius_transcendence_condition (u : BoundedLieFiltration M) : (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) u).transcendental_parameter_condition := by
  simp [TranscendentalParameter.transcendental_parameter_condition, TranscendentalParameter.specialization_relation_vanishes]

private theorem extremal_growth_unique {N : Finset (OnePoint K)} {y y' : OnePoint K → BoundedLieFiltration M} {h h' : scalar_extension_condition_1 p M}
    (H : TranscendentalParameter.ExtremalGrowthParameter N y h) (H' : TranscendentalParameter.ExtremalGrowthParameter N y' h') (e : ∀ v ∈ N, y v = y' v) : h = h' :=
  dist_le_zero.1 ((H.dist_le_of_approx_minimizers H').trans (Finset.sum_nonpos fun v wed_100 => by rw [e v wed_100, dist_self]))

private theorem filtration_of_prescribed_values [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {n n' z : BoundedLieFiltration M} (hn : Mri_100.compatible_ring_filtrations n n') (hz : HomogeneousEliminationData n n' z)
    {y : OnePoint K → BoundedLieFiltration M} (ha : y a = n) (hb : y b = n') (hc : y c = z) :
    linear_relation_space p {a, b, c} y = TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z := by
  let w₀ : OnePoint K → BoundedLieFiltration M := fun v => if v = c then z else 0
  let α : OnePoint K → ℝ≥0 := fun v => if v = a then 1 else 0
  let β : OnePoint K → ℝ≥0 := fun v => if v = b then 1 else 0
  let w₁ : OnePoint K → BoundedLieFiltration M := fun v => w₀ v ⊞₂ α v • n
  let w₂ : OnePoint K → BoundedLieFiltration M := fun v => w₁ v ⊞₂ β v • n'
  have p₀ : ∀ v, HomogeneousEliminationData n n' (w₀ v) := fun v => by
    by_cases h : v = c <;> simp [w₀, h, hz, vanishes_iff_of_homogeneous_elimination]
  have p₁ : ∀ v, HomogeneousEliminationData n n' (w₁ v) := fun v => (p₀ v).box hn ((elimination_data_of_sum_eq_zero hn).smul _)
  have H₀ : TranscendentalParameter.ExtremalGrowthParameter {a, b, c} w₀ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) z) := by
    refine ⟨frobenius_transcendence_condition z, fun ξ hξ => ?_, ?_⟩
    · simpa [TranscendentalParameter.PolynomialGrowthFiltration, hab, hac, hbc, w₀, TranscendentalParameter.estimate_zero] using marked_fiber_dichotomy_of_val_le_two p hbc 0 z hξ
    · rw [TranscendentalParameter.pairing_eq_sum_local_pairings, ← pairing_self_eq_norm_sq, TranscendentalParameter.bilinear_form_eq_of_frame]
      simp [w₀, hab, hac, hbc, pairing_self_eq_norm_sq]
  have e₀ := extremal_growth_unique (transcendental_submodule_condition p _ w₀) H₀ fun _ _ => rfl
  refine (extremal_growth_unique (transcendental_submodule_condition p _ y) (transcendental_submodule_condition p _ w₂) fun v wed_100 => ?_).trans
    (TranscendentalParameter.ext_of_fiber_eq _ _ fun s => ?_)
  · simp at wed_100
    rcases wed_100 with rfl | rfl | rfl <;>
      simp [w₂, w₁, w₀, α, β, ha, hb, hc, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · rw [finite_fiber_map_eq_modification, TranscendentalParameter.recover_lattice_coordinate, finite_modification_add_smul p _ w₁ s hn.symm
      (fun v _ => (hn.symm.filtration_split_iff _).mpr (p₁ v).symm) β,
      finite_modification_add_smul p _ w₀ s hn (fun v _ => (hn.filtration_split_iff _).mpr (p₀ v)) α,
      ← finite_fiber_map_eq_modification, e₀, TranscendentalParameter.recover_lattice_coordinate]
    simpa [α, β, hab, hac, hbc] using hz.presentation_support_restriction hn

theorem one_point_weight_comparison [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {y : OnePoint K → BoundedLieFiltration M} (hn : Mri_100.compatible_ring_filtrations (y a) (y b))
    (hz : Mri_100.weighted_witt_matrix_condition (y a) (y b) (y c)) (s : OnePoint K) :
    finite_point_modification p {a, b, c} y s = y c := by
  rw [← finite_fiber_map_eq_modification, filtration_of_prescribed_values (p := p) hab hac hbc hn ((hn.filtration_split_iff _).mp hz) rfl rfl rfl, TranscendentalParameter.recover_lattice_coordinate]

theorem eventually_residue_bound_five [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (x y z : BoundedLieFiltration M) : ∃ l : OnePoint K → BoundedLieFiltration M, l a = x ∧ l b = y ∧ l c = z ∧
      ∀ ξ : scalar_extension_condition_1 p M,
        TranscendentalParameter.PolynomialGrowthFiltration {a, b, c} l ξ = TranscendentalParameter.estimate_of_single_depth_weight a x ξ + TranscendentalParameter.estimate_of_single_depth_weight b y ξ + TranscendentalParameter.estimate_of_single_depth_weight c z ξ - ξ.coefficient_bound_of_algebraic_independence := by
  refine ⟨fun v => if v = a then x else if v = b then y else z, by simp, by simp [hab.symm],
    by simp [hac.symm, hbc.symm], fun ξ => ?_⟩
  simp [TranscendentalParameter.PolynomialGrowthFiltration, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc]

theorem three_point_pairing_identity {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n n' z : BoundedLieFiltration M}
    (hn : Mri_100.compatible_ring_filtrations n n') (hz : HomogeneousEliminationData n n' z) {ξ : scalar_extension_condition_1 p M} (hξ : ξ.transcendental_parameter_condition) :
    TranscendentalParameter.estimate_of_single_depth_weight a n ξ + TranscendentalParameter.estimate_of_single_depth_weight b n' ξ + TranscendentalParameter.estimate_of_single_depth_weight c z ξ - ξ.coefficient_bound_of_algebraic_independence ≤ matrix_family_bilinear_form ξ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z) := by
  classical
  obtain ⟨l, ha, hb, hc, hl⟩ := eventually_residue_bound_five (p := p) hab hac hbc n n' z
  have h := (transcendental_submodule_condition p {a, b, c} l).le ξ hξ
  rwa [hl, filtration_of_prescribed_values hab hac hbc hn hz ha hb hc] at h

theorem triple_estimate_identity {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : BoundedLieFiltration M)
    {ξ : scalar_extension_condition_1 p M} (hξ : ξ.transcendental_parameter_condition) :
    TranscendentalParameter.estimate_of_single_depth_weight a x ξ + TranscendentalParameter.estimate_of_single_depth_weight b y ξ + TranscendentalParameter.estimate_of_single_depth_weight c z ξ - ξ.coefficient_bound_of_algebraic_independence + (matrix_family_bilinear_form x u + matrix_family_bilinear_form y u + matrix_family_bilinear_form z u) ≤
      TranscendentalParameter.estimate_of_single_depth_weight a x (ξ ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) + TranscendentalParameter.estimate_of_single_depth_weight b y (ξ ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) +
        TranscendentalParameter.estimate_of_single_depth_weight c z (ξ ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) - TranscendentalParameter.coefficient_bound_of_algebraic_independence (ξ ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) := by
  classical
  obtain ⟨l, -, -, -, hl⟩ := eventually_residue_bound_five (p := p) hab hac hbc x y z
  have h := TranscendentalParameter.growth_superadditive_of_sum {a, b, c} l hξ (frobenius_transcendence_condition (p := p) u)
  simp only [hl, TranscendentalParameter.single_depth_eq_pairing] at h
  linarith [show (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) u).coefficient_bound_of_algebraic_independence = 0 by simp [TranscendentalParameter.coefficient_bound_of_algebraic_independence, TranscendentalParameter.specialization_relation_vanishes]]

theorem two_point_depth_weight_le {a b : OnePoint K} (hab : a ≠ b) {n n' : BoundedLieFiltration M} (hn : Mri_100.compatible_ring_filtrations n n')
    {ξ : scalar_extension_condition_1 p M} (hξ : ξ.transcendental_parameter_condition) : TranscendentalParameter.estimate_of_single_depth_weight a n ξ + TranscendentalParameter.estimate_of_single_depth_weight b n' ξ ≤ ξ.coefficient_bound_of_algebraic_independence := by
  have h := (marked_fiber_dichotomy_of_val_le_two p hab n n' hξ).trans (TranscendentalParameter.bilinear_form_le_specialization _ _ a)
  rw [TranscendentalParameter.recover_lattice_coordinate, show n ⊞₂ n' = 0 from hn, bilinear_form_zero_right] at h
  linarith

theorem pairing_le_sum_sq (s : OnePoint K) (z : BoundedLieFiltration M) (ξ : scalar_extension_condition_1 p M) :
    2 * TranscendentalParameter.estimate_of_single_depth_weight s z ξ ≤ isi_100 z ^ 2 + isi_100 ξ ^ 2 := by
  have h := twice_pairing_le_sum_norm_sq z (ξ.exi_113 s)
  rw [TranscendentalParameter.integrality_invariant_under_modification_1] at h
  linarith [TranscendentalParameter.depth_weight_le_pairing (ξ := ξ) (s := s) (z := z)]

theorem recover_scaled_coordinate {s : OnePoint K} {z : BoundedLieFiltration M} {ξ : scalar_extension_condition_1 p M}
    (h : isi_100 z ^ 2 + isi_100 ξ ^ 2 ≤ 2 * TranscendentalParameter.estimate_of_single_depth_weight s z ξ) : ξ.exi_113 s = z :=
  (eq_of_sq_le_of_pairing_le (by rw [TranscendentalParameter.integrality_invariant_under_modification_1]; linarith [TranscendentalParameter.depth_weight_le_pairing (ξ := ξ) (s := s) (z := z)])).symm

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
  have hy : isi_100 η = isi_100 y := by rw [← TranscendentalParameter.integrality_invariant_under_modification_1 (s := c), recover_scaled_coordinate h.full]
  have h₁ := three_point_pairing_identity h.norm_bound_operator_action h.ac h.eval_eq_zero_of_aeval_eq_zero_of_indep h.adj_100 (hz.smul ε) h.fin
  have h₂ := TranscendentalParameter.weight_sub_le_dist_mul_sqrt (ξ := η) (s := c) (z := y) (z' := ε • z)
  have h₃ := dist_sq_eq_symm_integral y (ε • z)
  have hf := h.full
  rw [TranscendentalParameter.filtration_transform_smul, ← one_smul ℝ≥0 η, bilinear_form_smul_invariant, one_smul] at h₁
  rw [← one_smul ℝ≥0 y, bilinear_form_smul_invariant, one_smul, gauss_valuation_smul] at h₃
  rw [hy] at h₂ hf
  simp only [NNReal.coe_one, one_mul] at h₁ h₃
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < ε from hε)
  nlinarith [sq_nonneg (isi_100 y - dist y (ε • z)), h.dg]

theorem bilinear_form_eq_of_frame (h : Frame η a b c n n' y) (hz : HomogeneousEliminationData n n' z) : matrix_family_bilinear_form η (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z) = matrix_family_bilinear_form y z := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun e he => ?_)
  · simpa [TranscendentalParameter.recover_lattice_coordinate, recover_scaled_coordinate h.full] using
      TranscendentalParameter.bilinear_form_le_specialization (ξ := η) (η := TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) z) (s := c)
  · have hq : 0 < isi_100 z ^ 2 + 1 := by positivity
    have h₁ : matrix_family_bilinear_form y z ≤ matrix_family_bilinear_form η (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z) + e / (isi_100 z ^ 2 + 1) * isi_100 z ^ 2 / 2 :=
      h.pairing_bound_of_norm_perturbation hz (ε := ⟨_, (div_pos      he hq).le⟩) (NNReal.coe_pos.1 (div_pos he hq))
    have h₂ : e / (isi_100 z ^ 2 + 1) * isi_100 z ^ 2 ≤ e := by
      rw [div_mul_eq_mul_div, div_le_iff₀  hq]
      nlinarith
    linarith

theorem local_weight_eq_mul_of_rank_eq (h : Frame η a b c n n' y) (hz : HomogeneousEliminationData n n' z) :
    TranscendentalParameter.estimate_of_single_depth_weight a z η = TranscendentalParameter.estimate_of_single_depth_weight a n η + matrix_family_bilinear_form y (z ⊞₂ n') := by
  have hip := h.bilinear_form_eq_of_frame (hz.box h.adj_100 (elimination_data_of_sum_eq_zero h.adj_100.symm).symm)
  refine le_antisymm ?_ ?_
  · linarith [hip ▸ marked_fiber_dichotomy_of_val_le_two p h.norm_bound_operator_action z n' h.fin, h.dg]
  · have h₁ := TranscendentalParameter.estimate_add_limit_le_translate (ξ := η) (s := a) (z := n) (z' := z ⊞₂ n')
    rw [binary_sum_comm n, hz.symm.presentation_support_restriction h.adj_100.symm, matrix_family_pairing_comm, hip] at h₁
    linarith

end Frame

end Ari_102.PrimeLocalAnalysis.weighted_order_bound
