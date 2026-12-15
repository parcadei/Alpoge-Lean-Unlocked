module

public import P.MatrixBoundsOfEntrywiseApprox_M31952

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasures
export _root_.Ari_102.PrimeLocalAnalysis.ModularMeasures (bounded_filtration_map_eq)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasures
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (equivariant_filtration_integral_bound equivariant_filtration_local_estimate)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasures
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.ModularMeasures
open MetricCone ModularMeasure_3

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {Γ Δ : Type} {n : ℕ}

omit [NeZero p] in
theorem equivariant_approximation_bound_1 [Fintype Γ] [AddCommGroup Γ] {x : (characteristic_locus → Γ) → W.M.F} (hx : EquivariantFiltrationAssignment x)
    {ϱ : ℝ≥0} (h : Le x fun E => ϱ • witt_lift_matrix_condition W E) {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) {y : W.M.F} (hy : bou_100 E y)
    {β γ Q : ℝ} (low : finite_group_approximation_condition β x E id y) (high : observable_family_close β (transport_along_observable E y) x)
    (hγ : isi_100 (exi_148 y) + β ≤ γ) (hQ : isi_100 (x E) ≤ Q) :
    dist y (x E) ≤ √(γ * (4 * Q + γ)) := by
  obtain ⟨eqv, base⟩ := equivariant_extension_spec hE hy
  have hb := equivariant_filtration_integral_bound eqv hx high hE
  rw [base] at hb
  have ha := equivariant_filtration_local_estimate hx h hE.1 (f := id) hE hy low
  rw [Function.id_comp, matrix_family_pairing_comm] at ha
  obtain ⟨E', hle_121, i'⟩ := exists_independent_subset_rank_bound Γ hE.1
  have hβ : 0 ≤ β := dist_nonneg.trans (low E' hle_121 i')
  have hd := dist_sq_eq_symm_integral y (x E)
  have h₀ := matrix_norm_nonneg (x E)
  have h₁ := matrix_norm_nonneg (exi_148 y)
  have sq := pow_le_pow_left₀ (matrix_norm_nonneg y) (hb.trans (by linarith : _ ≤ isi_100 (x E) + γ)) 2
  rw [← Real.sqrt_sq dist_nonneg]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hQ (by linarith : (0 : ℝ) ≤ γ)])

section AdmissibleSequenceBounds
variable {lam η τ κ ℓ δ π : ℝ} {T : Tow_100 W n lam η} (ok : AffineRelationSystem (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p)
  {j : ℕ} (hj : j < n) {yh : (characteristic_locus → ZMod (p ^ n)) → W.M.F} (mid : AdjointInvariantProjector T j δ yh)
  {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {distinguished_filtration : W.M.F}
  (uniform_points_of_torsion_orbit_sum : distinguished_filtration = weighted_triple_value (nonnegative_scale_1 η lam) fun v => yh (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : isi_100 (exi_148 distinguished_filtration) ≤ π)
include mid hE
omit [W.IsDense] in
theorem bounded_parameter_gluing (v : ℤ) : bou_100 (exi_114 E₁ E₂) (yh (homogeneous_gluing_base_change E₁ E₂ v)) :=
  (mid.eqv.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 (uniformization_shear_3 hE v)).1).mono
    (observable_relation_glue (observable_relation_prime_power_zero_one _ _) (coordinate_pair_relation _ _) v)

include ok hp hj uniform_points_of_torsion_orbit_sum hπ
theorem gluing_finite_approximation (hτ : 0 ≤ τ) :
    finite_group_approximation_condition (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) (homogeneous_gluing_base_change E₁ E₂ 6) id
      (filtration_level_condition_bounded_filtration_map (homogeneous_gluing_base_change E₁ E₂ 6) distinguished_filtration) := by
  refine observable_triple_relation ok hp hj (.inr rfl) hE.1 (uniform_pair_iff.1 hE).2.1 (coordinate_pair_relation _ _) (observable_relation_prime_power_zero_one _ _)
    (c := fun v => yh (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v))) (fun v => bounded_parameter_gluing mid hE _) (fun v L hL iL => ?_) uniform_points_of_torsion_orbit_sum hπ
    (observable_relation_glue (observable_relation_prime_power_zero_one _ _) (coordinate_pair_relation _ _) 6) ((measure_eq_zero_of_forall_not_1 fun _ h => h rfl).trans_le hτ)
  have lv := observable_relation_glue (observable_relation_prime_power_zero_one E₁ E₂) (coordinate_pair_relation E₁ E₂) (polynomial_bound_by_sixth_power v)
  exact mid.low L _ (uniformization_of_pair_transform hL (uniform_pair_iff.1 (uniformization_shear_3 hE (polynomial_bound_by_sixth_power v))).1 (indep_of_observable_relation iL lv))

theorem transported_observable_close :
    observable_family_close (3 * δ + 2 * √(20 * lam * ℓ * π)) (transport_along_observable (homogeneous_gluing_base_change E₁ E₂ 6) (filtration_level_condition_bounded_filtration_map (homogeneous_gluing_base_change E₁ E₂ 6) distinguished_filtration))
      (T.q j) := by
  have hG := T.equivariant_filtration_of_le j hj.le
  have hq := T.transfer_eq j hj
  obtain ⟨A, hA, hi⟩ := exists_independent_subset_rank_bound (ZMod (p ^ n) × ZMod (p ^ n)) hE.1
  set A₁ : characteristic_locus → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : characteristic_locus → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : siegel_uniformization_1 (exi_114 A₁ A₂) := hA
  replace hi : Indep (exi_114 E₁ E₂) (exi_114 A₁ A₂) := hi.symm
  obtain ⟨σ, σ₁, σ₂, σA⟩ := exists_common_residue_reindex hE hi (observable_relation_prime_power_zero_one A₁ A₂) (coordinate_pair_relation A₁ A₂)
  have lE := observable_relation_glue (observable_relation_prime_power_zero_one E₁ E₂) (coordinate_pair_relation E₁ E₂)
  have legendre_parameter := observable_relation_glue (observable_relation_prime_power_zero_one A₁ A₂) (coordinate_pair_relation A₁ A₂)
  have successor_subspace := fun s => (uniform_pair_iff.1 (uniformization_shear_3 hE s)).1
  have eval_det_mul_det_mem := fun s => (uniform_pair_iff.1 (uniformization_shear_3 hA s)).1
  have h_loc_6064 := fun s => uniformization_of_pair_transform (successor_subspace s) (eval_det_mul_det_mem s) (indep_of_observable_relation (indep_of_observable_left hi (lE s)) (legendre_parameter s))
  have h_loc_22076 := (uniform_pair_iff.1 hA).2.1
  have h_loc_20767 := (uniform_pair_iff.1 hE).2.1
  have h_loc_5533 : ∀ s, prime_power_lift_condition_reindex σ (homogeneous_gluing_base_change E₁ E₂ s) = fun ω => homogeneous_gluing_base_change E₁ E₂ s ω + homogeneous_gluing_base_change A₁ A₂ s ω := fun s => by
    rw [gluing_reindex_base_change, σ₁, σ₂, gluing_base_change_add]
  have h_loc_16526 : ∀ s, prime_power_lift_condition_reindex σ (homogeneous_gluing_base_change A₁ A₂ s) = homogeneous_gluing_base_change A₁ A₂ s := fun s => reindex_eq_of_observable σA (legendre_parameter s)
  have main := independence_of_uniformization ok hp hj (.inl rfl) hA hi.symm h_loc_20767 (coordinate_pair_relation _ _)
    (c := fun v => yh (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v))) (fun v => bounded_parameter_gluing mid hE _) σ (δ := δ) ?_ (fun v => ?_)
    uniform_points_of_torsion_orbit_sum hπ
  rotate_left
  · rw [smul_box_add, hG.eqv σ _ h_loc_22076, hG.eqv σ _ h_loc_20767, reindex_eq_of_observable σA (coordinate_pair_relation _ _), σ₂, binary_sum_comm,
      T.le_refl_1 j hj.le _ _ (uniformization_of_pair_transform h_loc_20767 h_loc_22076 (indep_of_observable_relation (indep_of_observable_left hi (coordinate_pair_relation _ _))
        (coordinate_pair_relation _ _))), binary_sum_comm]
  · rw [smul_box_add, smul_comm σ, (T.filtration_assignment_equivariant j hj).eqv σ _ (eval_det_mul_det_mem _), h_loc_16526, mid.eqv σ _ (successor_subspace _), h_loc_5533]
    simpa only [binary_sum_comm] using mid.high _ _ (h_loc_6064 (polynomial_bound_by_sixth_power v))
  have h_loc_19872 : bou_100 (exi_114 E₁ E₂) distinguished_filtration := uniform_points_of_torsion_orbit_sum ▸ bounded_parameter_combination hp hE.1
    (fun v => exists_uniform_witt_bound_1 (bounded_parameter_gluing mid hE _) (bounded_and_zero_smul ((hG.eqv.exists_base_coordinates_of_galois_stable_line h_loc_20767).mono (coordinate_pair_relation _ _)) _)) _
  have projective_realization_bound : σ • T.q j (homogeneous_gluing_base_change A₁ A₂ 6) = T.q j (homogeneous_gluing_base_change A₁ A₂ 6) := by rw [hq.eqv σ _ (eval_det_mul_det_mem 6), h_loc_16526]
  have part : prime_power_lift_condition_reindex σ (exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (homogeneous_gluing_base_change E₁ E₂ 6)) =
      exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (prime_power_lift_condition_reindex σ (homogeneous_gluing_base_change E₁ E₂ 6)) := funext fun ω => Prod.ext (congrFun (h_loc_16526 6) ω) rfl
  have key : filtration_level_condition_bounded_filtration_map (homogeneous_gluing_base_change E₁ E₂ 6) distinguished_filtration ⊞₂ T.q j (homogeneous_gluing_base_change A₁ A₂ 6) = filtration_level_condition_bounded_filtration_map (exi_114 (homogeneous_gluing_base_change A₁ A₂ 6) (homogeneous_gluing_base_change E₁ E₂ 6))
      ((T.q j (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ nonnegative_scale_3 η lam • T.G j A₂) ⊞₂ distinguished_filtration) := by
    rw [binary_sum_comm, bounded_polar_pair_condition (uniform_pair_iff.1 (uniformization_shear_3 hA 6)).2.2 (indep_shift_pair hi.symm 6)
      (lE 6) (hq.preserved_under_nonneg_shift _ (eval_det_mul_det_mem 6)) (hq.eqv.exists_base_coordinates_of_galois_stable_line (eval_det_mul_det_mem 6)) ((hG.preserved_under_nonneg_shift _ h_loc_22076).smul _)
      (bounded_and_zero_smul (hG.eqv.exists_base_coordinates_of_galois_stable_line h_loc_22076) _) h_loc_19872]
  obtain ⟨eqv, base⟩ := equivariant_extension_spec (successor_subspace 6) (bounded_filtration_map_mem (homogeneous_gluing_base_change E₁ E₂ 6) distinguished_filtration)
  refine equivariant_bound_of_indep eqv hq.eqv (h_loc_6064 6) ?_
  rw [← h_loc_5533, residue_reindex_eq_smul (bounded_filtration_map_mem _ distinguished_filtration), base, ← projective_realization_bound, ← smul_box_add, projective_realization_bound, key]
  refine (dist_smul_filtration_le (part ▸ fun ω ω' e => ?_) (part ▸ fun ω ω' e => ?_) _).trans main
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (by rw [h_loc_5533]; simp only [e₁, e₂])
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [h_loc_5533] at e₂
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (by rw [e₁])))

end AdmissibleSequenceBounds

variable {s : Sc} {T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy} {κ ℓ δ : ℝ}
  (ok : AffineRelationSystem (p ^ n) s.lam s.weight_pairing_of_twisted_conjugacy (2 * s.J⁻¹ ^ 4) κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ}
  [NeZero q] [NeZero q'] (B : Box q q') (sz : CommonModulusApproximation_1 s (p ^ n) q q')
  {yh : (characteristic_locus → ZMod (p ^ n)) → W.M.F} (mid : AdjointInvariantProjector T j δ yh)
include ok hj mid
omit hp in
theorem paired_transform_comparison {E₁ E₂ E₁' E₂' : characteristic_locus → ZMod (p ^ n)} {V₁ V₂ : characteristic_locus → ℤ} (h₁ : prime_power_residue_family_condition s E₁ V₁)
    (h₂ : prime_power_residue_family_condition s E₂ V₂) (h₁' : prime_power_residue_family_condition s E₁' V₁) (h₂' : prime_power_residue_family_condition s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.height_one_prime_weight • T.G j E₂) (yh E₁' ⊞₂ s.height_one_prime_weight • T.G j E₂') ≤
      2 * δ + 2 * (s.lam * κ) := by
  have a := ok.exists_uniform_approximation_exponent.mab_100 mid.eqv mid.up h₁.1 h₁'.1 (residue_disagreement_le_div h₁ h₁')
  have b := scaled_distance_le (T := T) ok hj h₂ h₂'
  rw [ok.coe_lambda_to_nnreal] at a
  linarith [dist_translate_scaled_sum (yh E₁) (s.height_one_prime_weight • T.G j E₂) (yh E₁') (s.height_one_prime_weight • T.G j E₂')]

include sz in
omit hp in
theorem residue_distance_bound_2 {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (h₁ : prime_power_residue_family_condition s E₁ (exists_uniform_adjoint_residual_bound B.X))
    (h₂ : prime_power_residue_family_condition s E₂ (exists_uniform_adjoint_residual_bound B.Y)) :
    ∃ z : W.M.F, bou_100 (exi_114 B.X B.Y) z ∧ ∀ E₁' E₂', prime_power_residue_family_condition s E₁' (exists_uniform_adjoint_residual_bound B.X) → prime_power_residue_family_condition s E₂' (exists_uniform_adjoint_residual_bound B.Y) →
      dist z (yh E₁' ⊞₂ s.height_one_prime_weight • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have loc : Loc (exi_114 B.X B.Y) := (B.eventually_norm_sub_fderiv_le_second_variable sz.two sz.neg_eq_of_pairing_le_neg_two).1
  set u := yh E₁ ⊞₂ s.height_one_prime_weight • T.G j E₂
  refine ⟨filtration_level_condition_bounded_filtration_map (exi_114 B.X B.Y) u, bounded_filtration_map_mem _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have mab_100 : dist u (filtration_level_condition_bounded_filtration_map (exi_114 B.X B.Y) u) ≤ 2 * δ + 2 * (s.lam * κ) :=
    dist_filtration_map_le _ u fun g hg => by
      rw [smul_box_add, smul_comm g, mid.eqv g _ h₁.1, (T.equivariant_filtration_of_le j hj.le).eqv g _ h₂.1]
      exact paired_transform_comparison ok hj mid (prime_power_condition_reindex h₁ loc (by analytic_polynomial_condition_holds_2) hg) (prime_power_condition_reindex h₂ loc (by analytic_polynomial_condition_holds_2) hg)
        h₁ h₂
  linarith [paired_transform_comparison ok hj mid h₁ h₂ h₁' h₂', dist_triangle_left (filtration_level_condition_bounded_filtration_map (exi_114 B.X B.Y) u)
    (yh E₁' ⊞₂ s.height_one_prime_weight • T.G j E₂') u]

include hp sz
theorem uniform_approximation_error_bound : ∃ z : W.M.F, bou_100 (exi_114 B.X B.Y) z ∧
    (∀ E₁ E₂, prime_power_residue_family_condition s E₁ (exists_uniform_adjoint_residual_bound B.X) → prime_power_residue_family_condition s E₂ (exists_uniform_adjoint_residual_bound B.Y) →
      dist z (yh E₁ ⊞₂ s.height_one_prime_weight • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → isi_100 (exi_148 (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z)) ≤ π →
      isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ →
      2 * s.lam * √(n + 1) ≤ Q → ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.box_residue) →
        dist (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z)) (T.q j E) ≤
          3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.eventually_norm_sub_fderiv_le_second_variable sz.two sz.neg_eq_of_pairing_le_neg_two
  obtain ⟨h_loc_7277, h_loc_7414, h_arg_9034⟩ := uniform_pair_iff.1 (sz.uniformization_of_vector_action B 6)
  have J₀ := sz.exception_bound_nonneg
  have J₁ := sz.share
  obtain ⟨F₀, h_arg_4259, h_arg_4979⟩ := sz.lie_representation_subquotient _ h_loc_7277
  obtain ⟨F, mat_105, h_loc_19442, graded_generator_bound⟩ := exists_independent_uniform_coupling (V := derivation_residue_set _ (exists_uniform_adjoint_residual_bound (complex_vector_action B 6))) h_arg_9034
    (fun ω ω' e => by simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound, e]) h_arg_4259
  obtain ⟨G₀, h_arg_9866, h_arg_3849⟩ := sz.exists_invariant_lift_mod_submodule _ h_loc_7414
  obtain ⟨E₂, h_loc_20767, h_loc_12332, h_arg_13930⟩ := exists_independent_uniform_coupling (V := derivation_residue_set _ (exists_uniform_adjoint_residual_bound B.Y)) h_loc_19442.symm (by analytic_polynomial_condition_holds_2) h_arg_9866
  replace graded_generator_bound := graded_generator_bound.trans h_arg_4979
  replace h_arg_13930 := h_arg_13930.trans h_arg_3849
  have h_loc_6407 : Indep E₂ (exi_114 F B.box_residue) := indep_of_observable_left h_loc_12332 (observable_relation_prime_power_zero_one _ _)
  set E₁ := homogeneous_gluing_base_change F E₂ (-6)
  have hE : siegel_uniformization_1 (exi_114 E₁ E₂) :=
    uniformization_shear_3 (uniformization_of_pair_transform mat_105 h_loc_20767 (indep_of_observable_relation h_loc_6407 (observable_relation_prime_power_zero_one _ _)).symm) _
  have L₆ : homogeneous_gluing_base_change E₁ E₂ 6 = F := funext fun ω => by simp only [E₁, homogeneous_gluing_base_change]; push_cast; ring
  have p₁ : thi_100 (fun ω => E₁ ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound B.X) ω) ≤ 5 * s.J⁻¹ ^ 5 :=
    (sz.gluing_exception_measure B graded_generator_bound h_arg_13930).trans_eq (by ring)
  have h_loc_1805 : prime_power_residue_family_condition s E₁ (exists_uniform_adjoint_residual_bound B.X) := ⟨(uniform_pair_iff.1 hE).1, by linarith⟩
  have h_loc_2218 : prime_power_residue_family_condition s E₂ (exists_uniform_adjoint_residual_bound B.Y) := ⟨h_loc_20767, by linarith⟩
  have h_loc_22388 : ∀ v : Fin 3, prime_power_residue_family_condition s (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) (exists_uniform_adjoint_residual_bound (complex_vector_action B (polynomial_bound_by_sixth_power v))) := fun v =>
    ⟨(uniform_pair_iff.1 (uniformization_shear_3 hE _)).1, by linarith [sz.gluing_exception_measure_bound B p₁ h_arg_13930 (polynomial_bound_le_six v)]⟩
  obtain ⟨z, finite_of_separating_valuations, mab_100⟩ := residue_distance_bound_2 ok hj B sz mid h_loc_1805 h_loc_2218
  refine ⟨z, finite_of_separating_valuations, mab_100, fun π e γ Q he hπ h_arg_14272 hγ hQ E hat => ?_⟩
  set u := differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z
  set distinguished_filtration := weighted_triple_value (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) fun v => yh (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) ⊞₂ s.height_one_prime_weight • T.G j E₂ with uniform_points_of_torsion_orbit_sum
  have fl : ∀ v : Fin 3, bou_100 (exi_114 E₁ E₂) (yh (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) ⊞₂ s.height_one_prime_weight • T.G j E₂) := fun v =>
    exists_uniform_witt_bound_1 (bounded_parameter_gluing mid hE _) (bounded_and_zero_smul (((T.equivariant_filtration_of_le j hj.le).eqv.exists_base_coordinates_of_galois_stable_line h_loc_20767).mono (coordinate_pair_relation _ _)) _)
  have theta_addition_condition_of_plane_curve : ∀ v : Fin 3, dist (yh (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) ⊞₂ s.height_one_prime_weight • T.G j E₂) (B.g (polynomial_bound_by_sixth_power v) • z) ≤ e :=
    fun v => by
      have d := (mab_100 _ _ (sz.residual_bound_reindex B (h_loc_22388 v)) (sz.residue_condition_reindex B h_loc_2218 (polynomial_bound_by_sixth_power v))).trans he
      rw [← _root_.dist_smul (B.g (polynomial_bound_by_sixth_power v)), smul_box_add, smul_comm (B.g _), mid.eqv _ _ ((h_loc_22388 v).1.prime_power_lift_condition_reindex _),
        (T.equivariant_filtration_of_le j hj.le).eqv _ _ (h_loc_20767.prime_power_lift_condition_reindex _), reindex_inv_cancel_1, reindex_inv_cancel_1, dist_comm] at d
      exact d
  have close : dist distinguished_filtration u ≤ 3 * e := (dist_weighted_triple_le_sum hp hE.1 uXY.1 fl (fun v => parameter_set_smul B finite_of_separating_valuations _) _).trans
    ((Finset.sum_le_sum fun v _ => theta_addition_condition_of_plane_curve v).trans_eq (by simp))
  have proj := (dist_filtration_map_le_1 (exi_114 F B.box_residue) distinguished_filtration u).trans close
  rw [bounded_filtration_map_eq h_loc_6407 (observable_relation_prime_power_zero_one _ _) ((bounded_parameter_combination hp hE.1 fl _).mono
      (observable_relation_pair_1 (observable_relation_glue (coordinate_pair_relation _ _) (observable_relation_prime_power_zero_one _ _) _) (observable_relation_prime_power_zero_one _ _))),
    bounded_filtration_map_eq (Z := exi_114 F B.box_residue) (E := B.box_residue) (u := u) h_loc_19442.symm (coordinate_pair_relation _ _)
      ((bounded_parameter_combination hp uXY.1 (fun v => parameter_set_smul B finite_of_separating_valuations _) _).mono (trace_bound_composition B 6))] at proj
  have h_surj_33 : isi_100 (exi_148 distinguished_filtration) ≤ π + 3 * e := (projector_value_le_add_dist _ _).trans (add_le_add hπ close)
  have low := gluing_finite_approximation ok hp hj mid hE uniform_points_of_torsion_orbit_sum h_surj_33 (by positivity)
  have high := transported_observable_close ok hp hj mid hE uniform_points_of_torsion_orbit_sum h_surj_33
  rw [L₆] at low high
  have submodule_dimension_bound_of_span : 0 ≤ 2 * s.lam * κ := mul_nonneg (mul_nonneg zero_le_two ok.node_value_nonneg) ok.kappa_nonneg
  have main := equivariant_approximation_bound_1 (γ := γ) (Q := Q) (T.transfer_eq j hj) (T.conjugate_diagonal_quadratic_le j hj) mat_105 (bounded_filtration_map_mem F distinguished_filtration)
    low (fun X X' h => (high X X' h).trans (le_add_of_nonneg_right submodule_dimension_bound_of_span))
    (by linarith [projector_value_le_add_dist (filtration_level_condition_bounded_filtration_map F distinguished_filtration) (filtration_level_condition_bounded_filtration_map B.box_residue u)]) ((T.prime_measure_identity j hj F mat_105).trans hQ)
  have last := (ok.exists_uniform_approximation_exponent.uniformized_family_estimate (T.transfer_eq j hj).eqv (T.conjugate_diagonal_quadratic_le j hj) mat_105 hat.1
    (residue_disagreement_le_div ⟨mat_105, graded_generator_bound.trans (by linarith)⟩ hat)).trans
      (mul_le_mul_of_nonneg_right ok.exp_factor_le_scale_sq ok.kappa_nonneg)
  linarith [dist_triangle4 (filtration_level_condition_bounded_filtration_map B.box_residue u) (filtration_level_condition_bounded_filtration_map F distinguished_filtration) (T.q j F) (T.q j E),
    dist_comm (filtration_level_condition_bounded_filtration_map F distinguished_filtration) (filtration_level_condition_bounded_filtration_map B.box_residue u)]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasures
