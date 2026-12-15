module

public import P.BoundedAevalOfCommonDenominator_M77634
public import P.DataReindexShift_M26028
import P.PowUnit_M60539

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
open weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ}

def scaled_pair_sum (D : Data_1 M k) (v : Fin k) (a : ℤ) : Submodule K M.W := bounded_aeval_of_common_denominator ((D.z v).step a)

variable {D : Data_1 M k} {b : Fin k → K}
theorem antitone_scaled_pair_sum (v : Fin k) : Antitone (scaled_pair_sum D v) := fun _ _ h => complexity_bound_mono ((D.z v).anti (Int.cast_le.2 h))
theorem scaled_pair_sum_eq_bot (v : Fin k) (a : ℤ) (ha : (D.R v : ℤ) < a) : scaled_pair_sum D v a = ⊥ := by
  have h : (D.z v).step a ≤ ⊥ := (D.int v).2.2 ▸ (D.z v).anti (by exact_mod_cast ha)
  exact bot_unique fun x hx => congrFun (show (fun _ : Unit => x) = 0 from h hx) ()

variable (hg : ∀ v, D.g v = projective_point_matrix (b v : OnePoint K))
include hg
theorem injective_of_projective_separation : Function.Injective b := fun v w h => by_contra fun eva_108 => by
  simpa [hg, projective_point_matrix, h] using D.exists_uniform_weight_relation eva_108
theorem composite_factor_eq_double_auxiliary : D.composite_factor_eq_mul = univariate_auxiliary_polynomial b fun v => 2 * D.R v :=
  Finset.prod_congr rfl fun v _ => by simp [hg, matrix_row_polynomial, projective_point_matrix, sub_eq_add_neg]
theorem mem_product_filtration_iff {e : ℕ} {x : Fin e → M.W} : x ∈ (D.map_111 e).1 ↔ ∀ v, ∃ u : Fin e → M.W,
    (∀ j : Fin e, u j ∈ scaled_pair_sum D v (D.R v - (j : ℕ))) ∧ arithmeticAction_1 M.W (symmetric_power_matrix (projective_point_matrix (b v : OnePoint K)) e) u = x := by
  rw [Data_1.map_111, ← Finset.inf_univ_eq_iInf, int_102.Sub.mem_finset_inf_iff]
  simp only [Finset.mem_univ, forall_const, int_102.Sub.variable_pow_eq_sum_iff_map, mem_coordinate_product_iff, hg, scaled_pair_sum, mem_unit_submodule_iff, Int.cast_sub, Int.cast_natCast]

theorem filtered_section_of_degree_mem {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.map_111 e).1) {c : ℤ} (hc : c + e ≤ D.arithmetic_compatibility_of_three_comparisons + 1) :
    FilteredRationalSection b (scaled_pair_sum D) c ((cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b D.R))⁻¹ • exists_map_of_aeval_eq_zero_iff K e x) := by
  refine ⟨fun v => ?_, fun s hs => place_subalgebra_closed_under_scaling (inv_mem_of_residue_ne_zero (auxiliary_eval_ne_zero _ hs)) (mem_place_subalgebra_of_specializes_to (binary_monomial_action_initial_term s e x)),
    ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (mem_product_filtration_iff hg).1 hx v
    obtain ⟨q, hq, e⟩ := exists_factorization_exact_multiplicity D.R (injective_of_projective_separation hg) v
    rw [shifted_tensor_expansion, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    convert scaled_tensor_mem_lie_embedding _ (inv_mem_of_residue_ne_zero hq) (hu j) using 1
    rw [smul_tmul', smul_tmul', e, map_mul, map_pow, map_pow, transform_linear_factor, neg_sub, zpow_sub₀ (universal_support_ne_zero _),
      zpow_natCast, zpow_natCast, smul_eq_mul, smul_eq_mul]
    congr 1; ring
  · rw [initial_term_apply, smul_smul, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv]
    refine tensor_mem_place_subalgebra (linear_generators_mem_chart_at_infinity c (auxiliary_polynomial_ne_zero_1 _ _) ?_) trivial
    rw [natDegree_X_pow, nat_degree_auxiliary_polynomial]
    have := j.2
    rw [Data_1.arithmetic_compatibility_of_three_comparisons] at hc
    omega

theorem initial_term_mem_gen {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.map_111 e).1) {c : ℤ} (hc : c + e ≤ D.arithmetic_compatibility_of_three_comparisons + 1) :
    exists_map_of_aeval_eq_zero_iff K e x ∈ gen b (scaled_pair_sum D) c :=
  (Submodule.smul_mem_iff _ (inv_ne_zero (ne_zero_of_norm_le_mul (auxiliary_polynomial_ne_zero_1 b D.R)))).1
    (Submodule.subset_span (filtered_section_of_degree_mem hg hx hc))

theorem initial_term_mem_gen_of_le {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W} (hx : x ∈ (D.map_product_le_add_degree e e').1) {c : ℤ}
    (hc : c + e ≤ D.arithmetic_compatibility_of_three_comparisons + 1) : exists_map_of_aeval_eq_zero_iff K e' x ∈ gen b (scaled_pair_sum D) c := by
  have blo_104 : (D.map_product_le_add_degree e e').1 ≤ ((gen b (scaled_pair_sum D) c).restrictScalars K).comap (exists_map_of_aeval_eq_zero_iff K e') := by
    rw [Data_1.map_product_le_add_degree, ← Finset.sup_univ_eq_iSup, int_102.Sub.finset_sup_val]
    refine Finset.sup_le fun i _ => ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have hi : e + (X ^ (i : ℕ) : K[X]).natDegree ≤ e' := by
      have := i.2
      rw [natDegree_X_pow]; omega
    rw [Submodule.mem_comap, initial_term_smul hi]
    exact Submodule.smul_mem (gen b (scaled_pair_sum D) c) _ (initial_term_mem_gen hg hγ hc)
  exact blo_104 hx

theorem initial_term_mem_gen_diagonal {e : ℕ} {y : Fin e → M.W} (hy : y ∈ (D.map_product_le_add_degree_1 e e).1) {c : ℤ} (hc : c + e ≤ D.arithmetic_compatibility_of_three_comparisons + 1) :
    exists_map_of_aeval_eq_zero_iff K e y ∈ gen b (scaled_pair_sum D) c := by
  have h := initial_term_mem_gen_of_le hg (c := c) (by omega) (int_102.Sub.mem_matrix_preimage_iff.1 hy) (by omega)
  rw [composite_factor_eq_double_auxiliary hg, initial_term_smul (by simp [nat_degree_auxiliary_polynomial, Data_1.arithmetic_compatibility_of_three_comparisons, Finset.mul_sum])] at h
  exact (Submodule.smul_mem_iff _ (ne_zero_of_norm_le_mul (auxiliary_polynomial_ne_zero_1 _ _))).1 h

theorem local_coeff_mem_filtration {e : ℕ} (v : Fin k) {u : Fin e → M.W} {w} (hw : w ∈ CompatibleLieEmbedding (b v) (scaled_pair_sum D v))
    (h : ∑ j : Fin e, cont_diff_and_polynomial_of_linear_generators ((X - C (b v)) ^ (j : ℕ)) ⊗ₜ[K] u j = cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b D.R) • w) (j : Fin e) :
    u j ∈ scaled_pair_sum D v (D.R v - (j : ℕ)) := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
  obtain ⟨q, -, e⟩ := exists_factorization_exact_multiplicity D.R (injective_of_projective_separation hg) v
  have hr := scaled_coordinate_regular (antitone_scaled_pair_sum v) ((Submodule.mem_dualAnnihilator φ).1 hφ) hw
  refine coeff_zero_of_higher_divisibility (c := b v) (fun j => φ (u j)) j
    (polynomial_dvd_of_rational_factor (mul_mem (polynomial_mem_finite_point_atlas (b v) q) hr) ?_)
  have hu : exists_universal_support_polynomial (b v) ^ D.R v = exists_universal_support_polynomial (b v) ^ ((j : ℕ) + 1) * exists_universal_support_polynomial (b v) ^ ((D.R v : ℤ) - (j : ℕ) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (universal_support_ne_zero _)]
    congr 1; push_cast; ring
  rw [← fourier_coeff_sum_smul, h, map_smul, e, map_mul, map_pow, transform_linear_factor, hu, smul_eq_mul]
  ring

variable [IsAlgClosed K]
theorem exists_initial_term_of_filtered_section {c : ℤ} {w} (hw : FilteredRationalSection b (scaled_pair_sum D) c w) {e : ℕ} (he : (D.arithmetic_compatibility_of_three_comparisons : ℤ) < c + e) :
    ∃ x ∈ (D.map_111 e).1, exists_map_of_aeval_eq_zero_iff K e x = cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b D.R) • w := by
  have hP := ne_zero_of_norm_le_mul (auxiliary_polynomial_ne_zero_1 b D.R)
  obtain ⟨e', y, hy⟩ := exists_embedding_of_subset (w := cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b D.R) • w) fun s => by
    by_cases hs : ∀ v, s ≠ b v
    · exact place_subalgebra_closed_under_scaling (polynomial_mem_finite_point_atlas s _) (hw.off s hs)
    · obtain ⟨v, rfl⟩ : ∃ v, s = b v := by simpa using hs
      obtain ⟨q, -, e⟩ := exists_factorization_exact_multiplicity D.R (injective_of_projective_separation hg) v
      rw [e, mul_comm, map_mul, mul_smul, map_pow, transform_linear_factor]
      exact place_subalgebra_closed_under_scaling (polynomial_mem_finite_point_atlas _ q) (exists_power_smul_mem_place_subalgebra  (scaled_pair_sum_eq_bot v) (hw.node v))
  obtain ⟨x, hx⟩ := denominator_degree_constraint y (auxiliary_polynomial_ne_zero_1 b D.R) (c := c) (e := e) (by rwa [nat_degree_auxiliary_polynomial])
    (by rw [← hy, mul_smul, inv_smul_smul₀ hP]; exact hw.infty)
  refine ⟨x, (mem_product_filtration_iff hg).2 fun v => ?_, hx.trans hy.symm⟩
  have hd : IsUnit (symmetric_power_matrix (projective_point_matrix (b v : OnePoint K)) e).det :=
    (det_symmetric_power_ne_zero (by rw [det_projective_point_matrix]; exact one_ne_zero) e).isUnit
  have hu : arithmeticAction_1 M.W (symmetric_power_matrix (projective_point_matrix (b v : OnePoint K)) e)
      (arithmeticAction_1 M.W (symmetric_power_matrix (projective_point_matrix (b v : OnePoint K)) e)⁻¹ x) = x := by
    rw [matrix_action_comp_1, Matrix.mul_nonsing_inv _ hd, one_matrix_action]
  exact ⟨_, local_coeff_mem_filtration hg v (hw.node v) (by rw [← shifted_tensor_expansion, hu, hx, hy]), hu⟩

theorem specialization_mem_bounded_eval {c : ℤ} {w} (hw : w ∈ gen b (scaled_pair_sum D) c) {s : K} {x : M.W} (hx : specializes_to s w x) :
    x ∈ bounded_aeval_of_common_denominator ((D.exi_107.exi_113 (s, 1)).step c) := by
  refine specializes_mem_fiber (D.model_at_level (D.exists_common_coordinate_indexing c)) ((Submodule.span_le (p := clear _)).2 (fun w hw => ?_) hw) hx
  obtain ⟨y, hy, e⟩ := exists_initial_term_of_filtered_section hg hw (e := D.exists_common_coordinate_indexing c) (by rw [Data_1.exists_common_coordinate_indexing, Int.ceil_intCast]; omega)
  exact ⟨_, auxiliary_polynomial_ne_zero_1 b D.R, _, y, D.degree_piece_le_of_le le_rfl hy, e.symm⟩

theorem exists_witt_coefficients_of_support_bound {c : ℤ} {s : K} {x : M.W} (hx : x ∈ bounded_aeval_of_common_denominator ((D.exi_107.exi_113 (s, 1)).step c)) :
    ∃ w ∈ gen b (scaled_pair_sum D) c, specializes_to s w x := by
  rw [D.binary_monomial_pushforward, D.fiber_eq_map_binary_monomial_1 _ (by simp)] at hx
  obtain ⟨y, hy, e⟩ := hx
  refine ⟨_, ?_, (show _ = x from congrFun e ()) ▸ binary_monomial_action_initial_term s _ y⟩
  rcases le_or_gt (c + D.exists_common_coordinate_indexing c) (D.arithmetic_compatibility_of_three_comparisons + 1) with hc | hc
  · exact initial_term_mem_gen_diagonal hg hy hc
  · have h₀ : D.exists_common_coordinate_indexing c = 0 := by rw [Data_1.exists_common_coordinate_indexing, Int.ceil_intCast] at hc ⊢; omega
    have : IsEmpty (Fin (D.exists_common_coordinate_indexing c)) := h₀ ▸ Fin.isEmpty
    simp [initial_term_apply]

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
