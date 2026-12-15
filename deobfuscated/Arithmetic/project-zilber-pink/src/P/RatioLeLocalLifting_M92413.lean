module
public import P.PrimeFamilyEstimate_M49943
public import P.PairedIntegralsEqDiagonal_M44762
import P.ScaledEntropyErrorLeInvPow_M44968
import P.BoundedProfileInterpolation_M37267
import P.MapFinsetSum_M10057
import P.UniformizationRowSum_M01645
import P.DistLeOfObservableFamilyClose_M80661
import P.PrimePowerLiftConditionReindex_M74183
import P.ExistsUniformTraceBound_M17797
import P.EventFunctionalMono_M01722
import P.MatrixFamilyPairingComm_M10674

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem FlatUltrafilterModel.homogeneous_span_certificate (w : FlatUltrafilterModel) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) :
    w.homogeneous_mem_span_of_degree_gt P n a E = (w.core P).exi_102 (Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n a fun o α => E α o) := by
  unfold FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt Cone.homogeneous_mem_span_of_degree_gt
  rw [map_finset_sum_2]
  simp only [FlatUltrafilterModel.con_100, dif_pos h7]

theorem uniformization_indep_components {m : ℕ} [NeZero m] {E : σ → characteristic_locus → ZMod m} {E' : σ' → characteristic_locus → ZMod m}
    (h : siegel_uniformization_1 fun o α => Sum.elim E E' α o) :
    siegel_uniformization_1 (fun o α => E α o) ∧ siegel_uniformization_1 (fun o α => E' α o) ∧ Indep (fun o α => E α o) (fun o α => E' α o) :=
  uniform_pair_iff.1 (FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)))

section Core
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (OrthogonalMatrixSplitting : Ari_102.Pri_101.DerivationEmbeddingInvariance D) {n : ℕ}

theorem uniform_sum_family_relation {A : σ → ℕ → ℝ → ℝ≥0} {A' : σ' → ℕ → ℝ → ℝ≥0} (hA : ∀ α, nonnegative_function_family_bound n (A α))
    (hA' : ∀ α, nonnegative_function_family_bound n (A' α)) {E : σ → characteristic_locus → ZMod (p ^ n)} {E' : σ' → characteristic_locus → ZMod (p ^ n)}
    (hU : siegel_uniformization_1 fun o α => Sum.elim E E' α o) {Γ : Type} {V : characteristic_locus → Γ}
    (hi : Indep (fun o α => E' α o) (exi_114 V fun o α => E α o)) :
    filtration_level_condition_bounded_filtration_map V (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n (Sum.elim A A') fun o α => Sum.elim E E' α o) =
      filtration_level_condition_bounded_filtration_map V (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A fun o α => E α o) := by
  obtain ⟨hE, hle_121, -⟩ := uniformization_indep_components hU
  have h_loc_18478 : ∀ α, nonnegative_function_family_bound n (Sum.elim A A' α) := by
    rintro (α | α)
    · exact hA α
    · exact hA' α
  rw [Cone.sum_type_family_decomposition OrthogonalMatrixSplitting h_loc_18478 hU, MetricCone.binary_sum_comm]
  exact filtration_add_independent hi (fun ω ω' h => congrArg Prod.fst h) ((Cone.equivariant_of_nonnegative_bounds OrthogonalMatrixSplitting hA').preserved_under_nonneg_shift _ hle_121)
    (Cone.bounded_parameter_of_uniform OrthogonalMatrixSplitting hA' hle_121) ((Cone.bounded_parameter_of_uniform OrthogonalMatrixSplitting hA hE).mono fun ω ω' h => congrArg Prod.snd h)

theorem local_family_approximation {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, nonnegative_function_family_bound n (A α)) {ϱ : ℝ≥0}
    (h_loc_1054 : ∀ α i μ, A α i μ ≤ ϱ) {E : σ → characteristic_locus → ZMod (p ^ n)} {V : σ → characteristic_locus → ℤ} (hV : ∀ α, Loc (V α)) {τ' : ℝ}
    (h_loc_6163 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4) (hE : prime_power_residue_condition_1 τ' E V) :
    dist (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A fun o α => E α o) (filtration_level_condition_bounded_filtration_map (fun o α => V α o) (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A fun o α => E α o)) ≤
      4 * ϱ * Fintype.card σ * int_to_lex_product (2 * τ') (n * Real.log p) :=
  bounded_profile_interpolation OrthogonalMatrixSplitting hA h_loc_1054 hE.1 (Loc.wei_100 hV) (f := fun α z => (z α : ZMod (p ^ n))) h_loc_6163 hτ₁ fun α => hE.2 α

end Core

theorem inverse_scale_error_le {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) {k : ℝ} (hk : k ≤ S⁻¹ ^ 4) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) + k ≤ S⁻¹ ^ 2 := by
  have hS0 : 0 < S := by linarith
  have hlo_102 : 4 * S ^ 5 ≤ Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by
    rw [show 4 * S ^ 5 = Real.sqrt ((4 * S ^ 5) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : S ^ 20 * (S⁻¹ ^ 9 / 2) ≤ (N : ℝ) * (S⁻¹ ^ 9 / 2) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h2 : S ^ 20 * (S⁻¹ ^ 9 / 2) = S ^ 10 * S / 2 := by
      field_simp
    have h3 : (4 * S ^ 5) ^ 2 ≤ S ^ 10 * S / 2 := by
      have hlo_156 : 0 < S ^ 10 := by positivity
      nlinarith
    linarith
  have hsq : 0 < Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := lt_of_lt_of_le (by positivity) hlo_102
  have h3 : 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) ≤ S⁻¹ ^ 2 / 2 := by
    rw [div_le_iff₀ hsq]
    calc 2 * S ^ 3 = S⁻¹ ^ 2 / 2 * (4 * S ^ 5) := by field_simp; ring
      _ ≤ S⁻¹ ^ 2 / 2 * Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by gcongr
  have exc_101 : 0 < S⁻¹ := inv_pos.2 hS0
  have mem_base_of_mem_dvr_localizations : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have h4 : S⁻¹ ^ 9 / 2 + S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 / 2 := by
    have h7 : S⁻¹ ^ 7 ≤ 1 / 100 := le_trans (pow_le_of_le_one exc_101.le (by linarith) (by norm_num)) mem_base_of_mem_dvr_localizations
    have h2 : S⁻¹ ^ 2 ≤ 1 / 100 := le_trans (pow_le_of_le_one exc_101.le (by linarith) (by norm_num)) mem_base_of_mem_dvr_localizations
    have field_condition_of_matrix_valuation : S⁻¹ ^ 9 = S⁻¹ ^ 2 * S⁻¹ ^ 7 := by ring
    have finite_prime_condition_of_max_valuation_diff : S⁻¹ ^ 4 = S⁻¹ ^ 2 * S⁻¹ ^ 2 := by ring
    have hp : 0 ≤ S⁻¹ ^ 2 := by positivity
    have a1 : S⁻¹ ^ 2 * S⁻¹ ^ 7 ≤ S⁻¹ ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left h7 hp
    have a2 : S⁻¹ ^ 2 * S⁻¹ ^ 2 ≤ S⁻¹ ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left h2 hp
    rw [field_condition_of_matrix_valuation, finite_prime_condition_of_max_valuation_diff]
    linarith
  linarith

theorem log_encoding_cost_le {S G : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (exh_100 : Real.log G ≤ S) {N : ℕ}
    (hN : (N : ℝ) ≤ 2 * S ^ 20) : 4 * 10 ^ 5 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) ≤ S ^ 30 := by
  have hS0 : 0 < S := by linarith
  have hlo_200 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hl : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have exc_100 : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
  have h3 : S ^ 3 + 1 ≤ 2 * S ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ S by linarith) 3]
  calc 4 * 10 ^ 5 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)
      ≤ 4 * 10 ^ 5 * (2 * S ^ 20) * (2 * S ^ 3) * (2 * S) := by gcongr
    _ = 3200000 * S ^ 24 := by ring
    _ ≤ S ^ 6 * S ^ 24 := by
        gcongr
        calc (3200000 : ℝ) ≤ 100 ^ 6 := by norm_num
          _ ≤ S ^ 6 := by gcongr
    _ = S ^ 30 := by ring

theorem ultrafilter_scale_power_bounds {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (h : UltrafilterScale ω S G) :
    0 < S ∧ 1 ≤ G ∧ 100 ≤ G ^ 2 ∧ 1 / G ^ 2 ≤ S⁻¹ ^ 9 / 2 ∧ S ^ 3 ≤ G ^ 2 ∧ 4 * G ≤ G ^ 2 ∧
      2 * S ^ 20 ≤ G ^ 2 ∧ (G ^ 2) ^ 140 ≤ ω.Λ := by
  obtain ⟨hS, h_loc_22808, -, hΛ⟩ := h
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_le_4474 : ∀ k ≤ 50, S ^ k ≤ G := fun k hk => le_trans (pow_le_pow_right₀ hS1 hk) h_loc_22808
  have h_le_8184 : S ≤ G := by simpa using h_le_4474 1 (by norm_num)
  have continuous_matrix_eq : 1 ≤ G := by linarith
  have h_le_5658 : G ≤ G ^ 2 := by nlinarith
  have h_le_950 : 2 * S ^ 20 ≤ S ^ 21 := by
    rw [pow_succ]; nlinarith [pow_pos hS0 20]
  have h_le_6784 : 2 * S ^ 9 ≤ S ^ 10 := by
    rw [pow_succ]; nlinarith [pow_pos hS0 9]
  refine ⟨hS0, continuous_matrix_eq, by nlinarith, ?_, le_trans (h_le_4474 3 (by norm_num)) h_le_5658, by nlinarith,
    le_trans h_le_950 (le_trans (h_le_4474 21 (by norm_num)) h_le_5658), ?_⟩
  · have h_loc_102 : 2 * S ^ 9 ≤ G ^ 2 := le_trans h_le_6784 (le_trans (h_le_4474 10 (by norm_num)) h_le_5658)
    have hp : 0 < 2 * S ^ 9 := by positivity
    calc 1 / G ^ 2 ≤ 1 / (2 * S ^ 9) := one_div_le_one_div_of_le hp h_loc_102
      _ = S⁻¹ ^ 9 / 2 := by field_simp
  · calc (G ^ 2) ^ 140 = G ^ 280 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
      _ ≤ ω.Λ := hΛ

theorem inverse_scale_error_le_reciprocal {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt N ≤ 1 / S := by
  have hS0 : 0 < S := by linarith
  have hlo_102 : S ^ 10 ≤ Real.sqrt N := by
    rw [show S ^ 10 = Real.sqrt ((S ^ 10) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hN)
  have hsq : 0 < Real.sqrt N := lt_of_lt_of_le (by positivity) hlo_102
  have h1 : 2 * S ^ 3 / Real.sqrt N ≤ 1 / (2 * S) := by
    rw [div_le_div_iff₀ hsq (by positivity)]
    have abv_100 : 4 ≤ S ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS 6)
    calc 2 * S ^ 3 * (2 * S) = 4 * S ^ 4 := by ring
      _ ≤ S ^ 6 * S ^ 4 := by gcongr
      _ = 1 * S ^ 10 := by ring
      _ ≤ 1 * Real.sqrt N := by gcongr
  have h2 : S⁻¹ ^ 9 / 2 ≤ 1 / (2 * S) := by
    have exc_101 : 0 < S⁻¹ := inv_pos.2 hS0
    have : S⁻¹ ^ 9 ≤ S⁻¹ := pow_le_of_le_one exc_101.le (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
    have e : 1 / (2 * S) = S⁻¹ / 2 := by field_simp
    rw [e]; linarith
  have e : 1 / S = 1 / (2 * S) + 1 / (2 * S) := by field_simp; ring
  linarith

theorem weighted_sum_exception_le (ω : indexed_polynomial_family_parameter_condition) {f : Nat.Primes → ℝ} {Q : Nat.Primes → Prop} [DecidablePred Q]
    {C ε c : ℝ} (hC : 0 ≤ C) (hQ : ω.hol_101 ε Q) :
    ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) ≤ ∑ P ∈ ω.S, ω.w P * f P + c + C * ε := by
  have hQ' : ∑ P ∈ ω.S, (if ¬ Q P then ω.w P else 0) ≤ ε := by
    unfold indexed_polynomial_family_parameter_condition.hol_101 at hQ
    rw [Finset.sum_filter] at hQ
    convert hQ
  have hsum : ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) =
      ∑ P ∈ ω.S, ω.w P * f P + c * ∑ P ∈ ω.S, ω.w P + ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  have h_loc_9509 : ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) ≤ C * ε := by
    calc ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C)
        ≤ ∑ P ∈ ω.S, C * (if ¬ Q P then ω.w P else 0) := by
          refine Finset.sum_le_sum fun P _ => ?_
          by_cases hq : Q P
          · simp [hq]
          · simp [hq, mul_comm]
      _ = C * ∑ P ∈ ω.S, (if ¬ Q P then ω.w P else 0) := by rw [Finset.mul_sum]
      _ ≤ C * ε := mul_le_mul_of_nonneg_left hQ' hC
  rw [hsum, ω.sum_fiber_eq_sum_sigma, mul_one]
  linarith

theorem siegel_uniformization_fst_of_prod {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)] {E : (α : σ) → characteristic_locus → Γ α}
    {Q : (α : σ) → characteristic_locus → Δ α} (h : siegel_uniformization_1 fun o α => (E α o, Q α o)) : siegel_uniformization_1 fun o α => E α o :=
  FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun o α => E α o) (E' := fun o α => Q α o)
    (FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.arrowProdEquivProdArrow σ Γ Δ))

theorem siegel_uniformization_sum_elim {m : ℕ} [NeZero m] {E : σ → characteristic_locus → ZMod m} {E' : σ' → characteristic_locus → ZMod m}
    (h : siegel_uniformization_1 fun o α => E α o) (h' : siegel_uniformization_1 fun o α => E' α o)
    (hi : Indep (fun o α => E α o) (fun o α => E' α o)) : siegel_uniformization_1 fun o α => Sum.elim E E' α o := by
  have := FiniteMeasureModels.siegel_uniformization_comp_equiv (uniform_pair_iff.2 ⟨h, h', hi⟩) (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)).symm
  convert this using 1
  funext o β
  cases β <;> rfl

theorem exceptional_residue_disagreement {m q : ℕ} [NeZero m] {X : characteristic_locus → ZMod q} {E : characteristic_locus → ZMod m} {Q : characteristic_locus → ℕ} {t : ℝ}
    (h : thi_100 (fun o => exists_uniform_adjoint_residual_bound X o ≠ exists_uniform_adjoint_residual_bound E o + (m : ℤ) * (Q o : ℤ)) ≤ t) : thi_100 (fun o => E o ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound X) o) ≤ t := by
  refine le_trans (ResidueSums.event_functional_mono (B := fun o => exists_uniform_adjoint_residual_bound X o ≠ exists_uniform_adjoint_residual_bound E o + (m : ℤ) * (Q o : ℤ)) fun o ho heq => ho ?_) h
  show E o = ((exists_uniform_adjoint_residual_bound X o : ℤ) : ZMod m)
  rw [heq]
  simp [exists_uniform_adjoint_residual_bound, ZMod.natCast_self, ZMod.natCast_zmod_val]

theorem ratio_le_local_lifting_1 {S : ℝ} (hS : 100 ≤ S) {m q : ℕ} (hq : 4 * (m : ℝ) * S ^ 20 ≤ q) :
    (m : ℝ) / q ≤ local_component_lifting S := by
  unfold local_component_lifting
  have hS0 : 0 < S := by linarith
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp only [Nat.cast_zero, zero_div]; positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have tan_101 : 0 < (q : ℝ) := lt_of_lt_of_le (by positivity) hq
  rw [div_le_iff₀ tan_101, inv_pow]
  have h1 : (m : ℝ) * S ^ 20 ≤ q := by nlinarith [pow_pos hS0 20]
  calc (m : ℝ) = (S ^ 20)⁻¹ * (m * S ^ 20) := by field_simp
    _ ≤ (S ^ 20)⁻¹ * q := by gcongr

end com_125
