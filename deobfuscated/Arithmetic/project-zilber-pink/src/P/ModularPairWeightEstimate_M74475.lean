module

public import P.FiniteResidueFamilyBound_M07498
public import P.ExistsParityApproximation_M92177
public import P.FinitePointModificationZero_M91008
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.ExistsWeightApproximation_M67128
public import P.CastIntegralShear_M32195

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

variable (w : FlatUltrafilterModel) {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T pair_indexed_matrix lo hi h_le_7469 τ h_arg_6757 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → characteristic_locus → ℤ) (c : Fin k → ℤ) (D : weighted_atlas_transform.Data_1 w.A.M k)

theorem modular_pair_weight_estimate (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, nonnegative_function_family_bound n (b α))
    (hundred_le_matrix_index : 100 ≤ pair_indexed_matrix) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix) (he₁ : e₁ ≤ pair_indexed_matrix)
    (quadratic_scale_le_radius : pair_indexed_matrix ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_le_7469)
    (prime_lower_bound : ∀ P ∈ ω.S, h_le_7469 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (weight_difference_bound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ pair_indexed_matrix) (hV : ∀ α, Loc (V α))
    (exists_residue_coordinates : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V)
    (hτ : 0 ≤ τ) (tau_le : τ ≤ h_arg_6757) (galois_error_le_half : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * h_arg_6757 ≤ 1 / 2)
    (hc : Function.Injective c) (exh_100 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (residue_injective_outside_exception : ω.hol_101 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = gal_200 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (outside_exceptional_primes : ∀ v, ω.hol_101 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V →
      dist (w.A.map_105 P (D.z v)) (w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    {N : ℕ} [NeZero N] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [Fintype h_arg_10458] (X : characteristic_locus → ZMod N) (T₀ : characteristic_locus → h_arg_11094) (T₁ : characteristic_locus → h_arg_10458)
    (h_loc_732 : siegel_uniformization_1 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (h_mem_2028 : (Fintype.card h_arg_11094 : ℝ) ≤ Real.exp T) (h_loc_22292 : (Fintype.card h_arg_10458 : ℝ) ≤ Real.exp T) (h_le_6203 : V none = exists_uniform_adjoint_residual_bound X)
    (h_ne_zero_1096 : ∀ a, observable_relation (V (some (.inl a))) T₀) (hV₁ : ∀ b', observable_relation (V (some (.inr b'))) T₁) :
    ∃ y : w.A.M.F, w.A.type_a_weight_parity_condition y ∧ is_bounded_integral_filtration y (ceil_sq_mul_sq pair_indexed_matrix T) ∧
      dist y (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction T₁) ≤ 3 ∧
      isi_100 y ^ 2 ≤ residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ∧
      ∀ h_loc_3007 : weighted_atlas_transform.Data_1 w.A.M (k + 1), (∀ v : Fin k, h_loc_3007.g v.castSucc = D.g v) →
        (∀ v : Fin k, h_loc_3007.z v.castSucc = D.z v) → (∀ v : Fin k, h_loc_3007.R v.castSucc = D.R v) →
        h_loc_3007.g (Fin.last k) = projective_point_matrix OnePoint.infty → h_loc_3007.z (Fin.last k) = y →
        h_loc_3007.R (Fin.last k) = ceil_sq_mul_sq pair_indexed_matrix T →
        2 * k * (hi * sum_weight_family_integrals n (fun b' : σ₁ => b (some (.inr b'))) +
            profile_comparison_1 n (b none) (b (some (.inr j)))) - residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
          isi_100 (h_loc_3007.exi_107.exi_113 (0, 1)) ^ 2 - isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 := by
  classical
  have pol_110 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have val_151 : 1 ≤ k := by omega
  have hgi : cast_int_matrix ℚ !![(0 : ℤ), 1; -1, 0] = projective_point_matrix (OnePoint.infty : OnePoint ℚ) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [cast_int_matrix, projective_point_matrix, Matrix.map_apply]
  have hdi : (!![(0 : ℤ), 1; -1, 0]).det = 1 := by simp [Matrix.det_fin_two]
  have hsi : (valued_linear_size !![(0 : ℤ), 1; -1, 0] : ℝ) ≤ Real.exp (T ^ 2) := by
    have h1 : valued_linear_size !![(0 : ℤ), 1; -1, 0] ≤ 1 := by
      unfold valued_linear_size
      refine Finset.sup_le fun q _ => ?_
      obtain ⟨a, b⟩ := q
      fin_cases a <;> fin_cases b <;> simp
    exact (by exact_mod_cast h1 : (valued_linear_size !![(0 : ℤ), 1; -1, 0] : ℝ) ≤ 1).trans (Real.one_le_exp (sq_nonneg T))
  have hri : ∀ P : Nat.Primes, homogeneous_polynomial_of_coeffs !![(0 : ℤ), 1; -1, 0] (weighted_atlas_transform.field_range_le_of_ratios_generate (OnePoint.infty : OnePoint (prime_field_alg_closure P))) = 0 := by
    intro P; simp [homogeneous_polynomial_of_coeffs, weighted_atlas_transform.field_range_le_of_ratios_generate]
  have h_loc_23337 : ω.hol_101 ε fun P => Function.Injective
      (Fin.snoc (α := fun _ => OnePoint (prime_field_alg_closure P)) (PrimeResidues_8.projective_residue_tuple P c) OnePoint.infty) := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω residue_injective_outside_exception le_rfl fun P _ hP => ?_
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    intro u v huv
    induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last => rfl
      | cast v => simp [PrimeResidues_8.projective_residue_tuple] at huv
    | cast u =>
      induction v using Fin.lastCases with
      | last => simp [PrimeResidues_8.projective_residue_tuple] at huv
      | cast v =>
        simp only [Fin.snoc_castSucc, PrimeResidues_8.projective_residue_tuple] at huv
        have h1 : (c u : prime_field_alg_closure P) = (c v : prime_field_alg_closure P) := OnePoint.coe_injective huv
        congr 1
        apply hP
        have hu : (c u : prime_field_alg_closure P) = algebraMap (ZMod P) (prime_field_alg_closure P) (c u : ZMod P) := by simp
        have wed_100 : (c v : prime_field_alg_closure P) = algebraMap (ZMod P) (prime_field_alg_closure P) (c v : ZMod P) := by simp
        rw [hu, wed_100] at h1
        exact (algebraMap (ZMod P) (prime_field_alg_closure P)).injective h1
  have h_loc_24367 := prime_le_weierstrass_height_bound w b V none (some (.inr j)) c D pol_110 val_151 exh_100 hg hR hfin hD exists_residue_coordinates outside_exceptional_primes _ hdi hsi
    (fun _ => OnePoint.infty) hri h_loc_23337 hε hΛ
  clear hΛ
  have h_loc_23798 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have matrix_comparison_of_local_data : 0 < k := by omega
  have congruent_one_pow : ε < 1 := by
    by_contra h
    push_neg at h
    have : (5 : ℝ) ≤ k + 2 := by linarith
    nlinarith
  have h_le_3985 : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists ω (outside_exceptional_primes ⟨0, matrix_comparison_of_local_data⟩) congruent_one_pow
    obtain ⟨E, hE⟩ := exists_residue_coordinates P hP
    exact dist_nonneg.trans (hQ E hE)
  have hB0 : 0 ≤ B := (w.d.degree_nonneg_of_rank_zero (hfin ⟨0, matrix_comparison_of_local_data⟩)).trans (hD ⟨0, matrix_comparison_of_local_data⟩)
  have h3 := h_loc_732.1
  have hT₁ : Loc T₁ := Loc.smooth_curve_pair_function h3 fun ω ω' h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h_le_553 : H T₁ ≤ 3 * T := by
    have h1 : H T₁ ≤ H (fun ω => (X ω, T₀ ω, T₁ ω)) :=
      entropy_le_of_observable h3 fun ω ω' h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
    rw [siegel_uniformization_1.H h_loc_732] at h1
    refine h1.trans ?_
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card h_arg_11094 * Fintype.card h_arg_10458)).eq_or_lt with h0 | h0
    · have : ((N : ℝ) * ((Fintype.card h_arg_11094 : ℝ) * Fintype.card h_arg_10458)) = 0 := by
        push_cast at h0; rw [← h0]; ring
      rw [this, Real.log_zero]; linarith
    · push_cast at h0
      have hpos : (0 : ℝ) < N * ((Fintype.card h_arg_11094 : ℝ) * Fintype.card h_arg_10458) := mul_pos h_le_1119 h0
      rw [Real.log_le_iff_le_exp hpos]
      have spe_100 : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [spe_100]
      have h_loc_23187 : (0 : ℝ) ≤ Fintype.card h_arg_11094 := Nat.cast_nonneg _
      have h_loc_21736 : (0 : ℝ) ≤ Fintype.card h_arg_10458 := Nat.cast_nonneg _
      exact mul_le_mul hN (mul_le_mul h_mem_2028 h_loc_22292 h_loc_21736 (Real.exp_pos T).le) (mul_nonneg h_loc_23187 h_loc_21736) (Real.exp_pos T).le
  obtain ⟨y, hfy, h_lt_331, hlo_117, hdy, h_loc_15097, hny⟩ :=
    exists_parity_approximation w hT hundred_le_matrix_index (hlo.trans hlh) hhi hT₁ (by linarith)
  have h_le_3592 : 0 ≤ residue_error_bound pair_indexed_matrix T h_arg_6757 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold residue_error_bound exists_uniform_approximation_exponent; positivity
  refine ⟨y, hfy, h_lt_331, hdy, ?_, ?_⟩
  · unfold residue_count_bound
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * pair_indexed_matrix * T := by positivity
    linarith
  intro h_loc_3007 h_mem_12 h_loc_5154 h_loc_13804 hgl h_le_1280 h_loc_10868
  have h_loc_22025 : (h_loc_3007.R (Fin.last k) : ℝ) ≤ R := by
    rw [h_loc_10868]; unfold ceil_sq_mul_sq
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ pair_indexed_matrix ^ 2 * T ^ 2 by positivity)
    linarith only [h1, quadratic_scale_le_radius]
  have h_loc_19869 : w.d.D (h_loc_3007.z (Fin.last k)) ≤ B + R := by
    rw [h_le_1280]
    have h_le_5528 : 10000 ≤ pair_indexed_matrix * T := by nlinarith only [hundred_le_matrix_index, hT]
    have h1 : hi * T ≤ pair_indexed_matrix * T := mul_le_mul_of_nonneg_right hhi (by linarith only [hT])
    have h2 : pair_indexed_matrix ≤ pair_indexed_matrix * T := by nlinarith only [hundred_le_matrix_index, hT]
    have h3 : 10000 * (pair_indexed_matrix * T) ≤ (pair_indexed_matrix * T) * (pair_indexed_matrix * T) :=
      mul_le_mul_of_nonneg_right h_le_5528 (by linarith only [h_le_5528])
    have h4 : (pair_indexed_matrix * T) * (pair_indexed_matrix * T) = pair_indexed_matrix ^ 2 * T ^ 2 := by ring
    linarith only [hlo_117, h1, h2, h3, h4, h_le_5528, hhi, quadratic_scale_le_radius, hB0]
  obtain ⟨P, h_loc_14536, h_inj_110, h_arg_10002, h_arg_8653, height_linear_forms_le, hei_109⟩ :=
    h_loc_24367 h_loc_3007 h_mem_12 h_loc_5154 h_loc_13804 (hgl.trans hgi.symm) h_loc_22025 (by rw [h_le_1280]; exact hfy) h_loc_19869
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hinj : Function.Injective fun v => (c v : ZMod P) := by
    intro u v huv
    have h1 : (c u : prime_field_alg_closure P) = (c v : prime_field_alg_closure P) := by
      have hu : (c u : prime_field_alg_closure P) = algebraMap (ZMod P) (prime_field_alg_closure P) (c u : ZMod P) := by simp
      have wed_100 : (c v : prime_field_alg_closure P) = algebraMap (ZMod P) (prime_field_alg_closure P) (c v : ZMod P) := by simp
      rw [hu, wed_100]; exact congrArg _ huv
    have h2 := h_inj_110 (a₁ := u.castSucc) (a₂ := v.castSucc) (by simp [PrimeResidues_8.projective_residue_tuple, projective_residue_vector, h1])
    exact Fin.castSucc_injective _ h2
  have hnd : PrimeResidues_8.projective_coefficient_points P c =
      Fin.snoc (α := fun _ => OnePoint (prime_field_alg_closure P)) (PrimeResidues_8.projective_residue_tuple P c) OnePoint.infty := by
    funext v
    induction v using Fin.lastCases with
    | last => simp [PrimeResidues_8.projective_coefficient_points]
    | cast v => simp [PrimeResidues_8.projective_coefficient_points]
  exact PrimeResidues_8.galois_scale_residue_estimate w j b V c D P h_loc_14536 hT (hn P h_loc_14536) hcard hb hundred_le_matrix_index weight_le he₁ hsupp prime_lower_bound hint hk
    weight_difference_bound hlo hlh hhi hV h_arg_10002 hτ tau_le galois_error_le_half h_le_3985 hinj h_arg_8653 X T₀ T₁ h_loc_732 hN h_mem_2028 h_loc_22292 h_le_6203 h_ne_zero_1096 hV₁ y (h_loc_15097 P) h_loc_3007 h_loc_5154 h_le_1280
    (fun z hz => by rw [hnd] at hz ⊢; exact hei_109 z hz _) (fun z hz => height_linear_forms_le z hz _)

end com_125
