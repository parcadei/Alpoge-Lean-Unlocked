module

public import P.ExistsIntermediateFieldWithIndepGenera_M67832
import P.PowMulMemOfSpanMulLe_M05663

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform PolynomialMeasure
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K}
theorem interpolation_data_estimate {k : ℕ} (D : Data_1 M k) (N : Finset (OnePoint K)) (z : OnePoint K → BoundedLieFiltration M) (R : ℕ)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) (hR : ∀ v, D.R v ≤ R) (s : OnePoint K) : filtered_interpolant N z R s = D.exi_107.exi_113 (field_range_le_of_ratios_generate s) := by
  rw [node_set_condition.interpolation_data_estimate (nd := ⟨nd, injective_of_coordinate_vanishing D hg⟩) hN]
  exact (fiber_eq_interpolate_filtration _ _ _ _ D hg fun v =>
    ((D.int v).mono (hR v)).filtration_eq_self_of_bounded.symm.trans (congrArg (filtration_eq_self_of_bounded R) (hz v))).symm
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → BoundedLieFiltration M) (s : OnePoint K)
omit [Infinite K] in
theorem specialization_independent [Algebra (ZMod p) K] (e : ℕ) (v : OnePoint (ZMod p)) :
    coordinate_derivative_of_simple_root p e (exists_intermediate_field_with_indep_generators (K := K) p v) = exists_intermediate_field_with_indep_generators p v ∧ (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up e (exists_intermediate_field_with_indep_generators (K := K) p v) = exists_intermediate_field_with_indep_generators p v := by
  have up : (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up e (exists_intermediate_field_with_indep_generators (K := K) p v) = exists_intermediate_field_with_indep_generators p v := by
    cases v with
    | infty => rfl
    | coe a => exact (frobenius_up_coe p e _).trans (congrArg _ (by rw [← map_pow, ZMod.pow_card_pow]))
  exact ⟨by rw [← up, coordinate_derivative_of_simple_root, ThresholdIndexedPath.specialization_up, up], up⟩
theorem tendsto_finite_point_modification_1 : Tendsto (backward_orbit_weight (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) N z s) atTop (𝓝 (finite_point_modification p N z s)) := by
  rw [(finite_selection_spec N).backward_orbit_weight_eq_interpolation, (finite_selection_spec N).weighted_filtration_transfer]
  exact tendsto_finite_approximation ..
theorem modification_eq_interpolant {R : ℕ} (hz : ∀ v ∈ N, is_bounded_integral_filtration (z v) R) : finite_point_modification p N z s = filtered_interpolant N z R s := by
  rw [(finite_selection_spec N).weighted_filtration_transfer, (finite_selection_spec N).interpolation_data_estimate]
  exact canonical_filtration_eq_interpolate _ _ _ _ fun v => hz _ ((finite_selection_spec N).pow_mul_mem_of_span_mul_le v)
theorem finite_point_modification_eq_data {k : ℕ} (D : Data_1 M k) (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd)
    (hg : ∀ v, D.polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate (nd v)) = 0) (hz : ∀ v, D.z v = z (nd v)) : finite_point_modification p N z s = D.exi_107.exi_113 (field_range_le_of_ratios_generate s) := by
  have hR : ∀ v, D.R v ≤ D.arithmetic_compatibility_of_three_comparisons := fun v =>
    Finset.single_le_sum (f := D.R) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  rw [modification_eq_interpolant p N z s (R := D.arithmetic_compatibility_of_three_comparisons) fun v wed_100 => ?_, interpolation_data_estimate D N z _ nd hN hg hz hR]
  obtain ⟨i, rfl⟩ := (hN v).1 wed_100
  exact hz i ▸ (D.int i).mono (hR i)
theorem finite_point_modification_congr (h : ∀ v ∈ N, z v = z' v) : finite_point_modification p N z s = finite_point_modification p N z' s := by
  rw [(finite_selection_spec N).weighted_filtration_transfer, (finite_selection_spec N).weighted_filtration_transfer]
  exact congrArg (canonical_lie_filtration p _ · s) (funext fun v => h _ ((finite_selection_spec N).pow_mul_mem_of_span_mul_le v))
theorem finite_point_modification_stable {N N' : Finset (OnePoint K)} (h : N ⊆ N') (h0 : ∀ v ∈ N', v ∉ N → z v = 0) :
    finite_point_modification p N' z s = finite_point_modification p N z s := by
  obtain ⟨e, he, off⟩ := (finite_selection_spec N).exists_embedding_of_subset (finite_selection_spec N') h
  rw [(finite_selection_spec N).weighted_filtration_transfer, (finite_selection_spec N').weighted_filtration_transfer]
  exact canonical_filtration_congr _ _ _ _ e he (fun v => by rw [he]) fun w hw => h0 _ ((finite_selection_spec N').pow_mul_mem_of_span_mul_le w) (off w hw)
theorem dist_finite_modification_le : dist (finite_point_modification p N z s) (finite_point_modification p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  rw [(finite_selection_spec N).weighted_filtration_transfer, (finite_selection_spec N).weighted_filtration_transfer, (finite_selection_spec N).trace_dual_embedding_orthogonality]
  exact dist_lie_filtration_le ..
theorem finite_point_modification_zero : finite_point_modification p N (fun _ => (0 : BoundedLieFiltration M)) s = 0 := by
  rw [(finite_selection_spec N).weighted_filtration_transfer, canonical_filtration_congr p .ofIsEmpty Fin.elim0 s .ofIsEmpty (fun v => v.elim0) (fun v => v.elim0)
    fun _ _ => rfl, filtration_eq_zero]
theorem finite_modification_le_sum : isi_100 (finite_point_modification p N z s) ≤ ∑ v ∈ N, isi_100 (z v) := by
  simpa only [finite_point_modification_zero, isi_100] using dist_finite_modification_le p N z (fun _ => 0) s
theorem sum_pairing_le_modified_pairing (u : BoundedLieFiltration M) : ∑ v ∈ N, matrix_family_bilinear_form (z v) u ≤ matrix_family_bilinear_form (finite_point_modification p N z s) u := by
  rw [(finite_selection_spec N).weighted_filtration_transfer, (finite_selection_spec N).trace_dual_embedding_orthogonality]
  exact sum_pairing_le_filtration ..
theorem projection_finite_modification : (finite_point_modification p N z s).mul_volume_ball_le_lintegral_of_circle_average = ∑ v ∈ N, (z v).mul_volume_ball_le_lintegral_of_circle_average := by
  rw [(finite_selection_spec N).weighted_filtration_transfer, (finite_selection_spec N).trace_dual_embedding_orthogonality, filtration_projection_eq_sum]
theorem modification_level_independent (s' : OnePoint K) : (finite_point_modification p N z s).exists_computable_theta_level = (finite_point_modification p N z s').exists_computable_theta_level := by
  rw [(finite_selection_spec N).weighted_filtration_transfer, (finite_selection_spec N).weighted_filtration_transfer]
  exact filtration_level_independent ..
theorem finite_modification_basepoint_independent (s' : OnePoint K) : isi_100 (finite_point_modification p N z s) = isi_100 (finite_point_modification p N z s') :=
  (sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 (by rw [Mri_100.norm_sq_eq_integral_sq, Mri_100.norm_sq_eq_integral_sq, modification_level_independent p N z s s'])
theorem finite_point_step_mono (h : ∀ v ∈ N, ∀ a, (z v).step a ≤ (z' v).step a) (a : ℝ) :
    (finite_point_modification p N z s).step a ≤ (finite_point_modification p N z' s).step a := by
  rw [(finite_selection_spec N).weighted_filtration_transfer, (finite_selection_spec N).weighted_filtration_transfer]
  exact filtration_mono_1 _ _ _ _ _ (fun v => h _ ((finite_selection_spec N).pow_mul_mem_of_span_mul_le v)) a
theorem finite_modification_translate_sum (c : OnePoint K → ℝ) :
    finite_point_modification p N (fun v => (z v).represents_ultralimit_scalar_action (c v)) s = (finite_point_modification p N z s).represents_ultralimit_scalar_action (∑ v ∈ N, c v) := by
  rw [(finite_selection_spec N).weighted_filtration_transfer, (finite_selection_spec N).weighted_filtration_transfer, (finite_selection_spec N).trace_dual_embedding_orthogonality, filtration_scalar_action]
theorem finite_modification_pair [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) : finite_point_modification p {a, b} z s = z a ⊞₂ z b := by
  have inj : Function.Injective ![a, b] := fun i j e => by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [node_set_condition.weighted_filtration_transfer (nd := ⟨_, inj⟩) fun v => by simp [eq_comm, or_comm], filtration_pair]
  rfl
theorem filtration_modification_singleton (a : OnePoint K) : finite_point_modification p {a} z s = z a := by
  rw [node_set_condition.weighted_filtration_transfer (nd := ⟨fun _ : Fin 1 => a, Function.injective_of_subsingleton _⟩) fun v => by simp [eq_comm],
    filtration_singleton]
  rfl
theorem finite_modification_prime_power_smul [DecidableEq (OnePoint K)] (e : ℕ) :
    finite_point_modification p (N.image (coordinate_derivative_of_simple_root p e)) (fun v => (p : ℝ≥0) ^ e • z ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up e v)) (coordinate_derivative_of_simple_root p e s) =
      (p : ℝ≥0) ^ e • finite_point_modification p N z s := by
  rw [(finite_selection_spec N).weighted_filtration_transfer, node_set_condition.weighted_filtration_transfer (N := N.image (coordinate_derivative_of_simple_root p e)) ((finite_selection_spec N).rational_functions_take_values_comp_spec (one_point_embedding _ e)),
    ← residue_size_eq_prime_pow (K := K), ← filtration_embedding_smul]
  simp only [Function.Embedding.trans_apply, one_point_embedding, Function.Embedding.coeFn_mk, ThresholdIndexedPath.up_specialization]
theorem rectification_map [Algebra (ZMod p) K] (C : Finset (OnePoint (ZMod p))) (e : ℕ) :
    finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => (p : ℝ≥0) ^ e • z v) (coordinate_derivative_of_simple_root p e s) =
      (p : ℝ≥0) ^ e • finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) z s := by
  classical
  have fixed : (C.map (exists_intermediate_field_with_indep_generators p)).image (coordinate_derivative_of_simple_root p e) = C.map (exists_intermediate_field_with_indep_generators (K := K) p) := by
    rw [Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (specialization_independent p e v).1
  rw [← finite_modification_prime_power_smul, fixed]
  refine finite_point_modification_congr _ _ _ _ _ fun v wed_100 => ?_
  obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 wed_100
  rw [(specialization_independent p e c).2]
theorem finite_point_modification_smul [DecidableEq K] [DecidableEq (OnePoint K)] (γ : GL (Fin 2) K) :
    finite_point_modification p (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s) = finite_point_modification p N z s := by
  rw [(finite_selection_spec N).weighted_filtration_transfer,
    node_set_condition.weighted_filtration_transfer (N := N.image (γ • ·)) ((finite_selection_spec N).rational_functions_take_values_comp_spec (MulAction.toPerm γ).toEmbedding),
    filtration_action_invariant_1 p (exists_weighted_enumeration N) _ s γ fun _ => rfl]
  simp
theorem measure_hom_of_singleton_bounds {M' : Fin_101.{0} K} (φ : M.toint_102.Hom M'.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M') (φ.app Unit A) = Fin_101.eta_100 A) :
    finite_point_modification p N (fun v => Fin_101.map_mem_cone_of_maps_generators φ hφ (z v)) s = Fin_101.map_mem_cone_of_maps_generators φ hφ (finite_point_modification p N z s) := by
  rw [(finite_selection_spec N).weighted_filtration_transfer, (finite_selection_spec N).weighted_filtration_transfer, exists_bounded_ratio_submodule]
end Ari_102.PrimeLocalAnalysis
