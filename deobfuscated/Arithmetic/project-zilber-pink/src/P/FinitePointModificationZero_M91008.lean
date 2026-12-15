module

public import P.FiniteResidueFamilyBound_M07498
public import P.SiegelUniformizationUnitShear_M54430
public import P.ProjectiveDirectionInfty_M96755
public import P.PrimePowerBoundsEq_M87313
public import P.HomogeneousSpanEqCoreRelation_M00286
public import P.UniformizationRowSum_M01645
public import P.EntropyLeLogCardOfLoc_M03106

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
namespace PrimeResidues_8
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

theorem finite_point_modification_zero_1 {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (N : Finset (OnePoint (ZMod p)))
    (s : OnePoint (padic_matrix_set_transform p)) :
    finite_point_modification p (N.map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators p)) (fun _ => (0 : M.F)) s = 0 := by
  have h1 := rectification_map (M := M) (p := p) (z := fun _ => (0 : M.F)) (s := s) N 1
  have h2 := finite_modification_basepoint_independent (M := M) p (N.map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators p)) (fun _ => (0 : M.F)) (coordinate_derivative_of_simple_root p 1 s) s
  simp only [MetricCone.smul_zero_1] at h1
  rw [h1, gauss_valuation_smul] at h2
  have hp : (1 : ℝ) < ((p : ℝ≥0) ^ 1 : ℝ≥0) := by
    have := (Fact.out : p.Prime).one_lt
    simp only [pow_one, NNReal.coe_natCast]
    exact_mod_cast this
  have h0 : isi_100 (finite_point_modification p (N.map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators p)) (fun _ => (0 : M.F)) s) = 0 := by
    have hn := matrix_norm_nonneg (finite_point_modification p (N.map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators p)) (fun _ => (0 : M.F)) s)
    nlinarith
  exact dist_eq_zero.mp h0

theorem real_place_factor_le_sum {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) : isi_100 (real_place_factor p N z s) ≤ ∑ v ∈ N, isi_100 (z v) := by
  unfold real_place_factor
  have hl := dist_finite_modification_le (M := M) p (N.map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators p)) (fun v => z (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators p) v))
    (fun _ => 0) (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators p s)
  rw [finite_point_modification_zero_1] at hl
  refine hl.trans (le_of_eq ?_)
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Function.leftInverse_invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators p).injective v]
  rfl

theorem sq_sub_twice_error_le_sq_1 {A A' δ M : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') (hδ : 0 ≤ δ) (h_loc_18478 : A' - δ ≤ A)
    (hM : A' ≤ M) : A' ^ 2 - 2 * M * δ ≤ A ^ 2 := by
  rcases le_or_gt δ A' with h | h
  · nlinarith
  · nlinarith

theorem sq_le_sq_add_error {B B' δ M : ℝ} (hB : 0 ≤ B) (h_loc_20404 : B ≤ B' + δ) (hM : B' ≤ M) (hδ : 0 ≤ δ) :
    B ^ 2 ≤ B' ^ 2 + 2 * M * δ + δ ^ 2 := by
  nlinarith

variable (w : FlatUltrafilterModel) {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T pair_indexed_matrix lo hi h_le_7469 τ h_arg_6757 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → characteristic_locus → ℤ) (c : Fin k → ℤ) (D : weighted_atlas_transform.Data_1 w.A.M k)

def projective_residue_tuple (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) : Fin k → OnePoint (prime_field_alg_closure P) :=
  fun v => ((c v : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))

def projective_coefficient_points (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) : Fin (k + 1) → OnePoint (prime_field_alg_closure P) :=
  fun v => Fin.lastCases OnePoint.infty (projective_residue_tuple P c) v

theorem local_tests_modify_point (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    isi_100 (real_place_factor (P : ℕ) C Z r) = isi_100 (finite_point_modification (P : ℕ) (C.map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)))
      (fun s => (w.core P).exi_102 (Z (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) s))) (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) r)) := by
  rw [← ((w.core P).preserves_pairing_and_invariant (real_place_factor (P : ℕ) C Z r) 0).2]
  unfold real_place_factor Core.exi_102
  rw [measure_hom_of_singleton_bounds]

theorem exists_prime_frame_representative (P : Nat.Primes) [Fact (P : ℕ).Prime] (u : ℤ) :
    Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) (K := prime_field_alg_closure P) ((u : ZMod P) : OnePoint (ZMod P)) = ((u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) := by
  simp [Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators]

open Classical in
theorem galois_scale_residue_estimate (P : Nat.Primes) (h_loc_14536 : P ∈ ω.S) (hT : 100 ≤ T) (hn : n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, nonnegative_function_family_bound n (b α))
    (hundred_le_matrix_index : 100 ≤ pair_indexed_matrix) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix) (he₁ : e₁ ≤ pair_indexed_matrix)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_le_7469)
    (prime_lower_bound : ∀ P ∈ ω.S, h_le_7469 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (weight_difference_bound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ pair_indexed_matrix) (hV : ∀ α, Loc (V α))
    (exists_residue_coordinates : ∃ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V)
    (hτ : 0 ≤ τ) (tau_le : τ ≤ h_arg_6757) (galois_error_le_half : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * h_arg_6757 ≤ 1 / 2)
    (he₀ : 0 ≤ e₁) (hinj : Function.Injective fun v => (c v : ZMod P))
    (outside_exceptional_primes : ∀ v, ∀ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V →
      dist (w.A.map_105 P (D.z v)) (w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {N : ℕ} [NeZero N] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [Fintype h_arg_10458] (X : characteristic_locus → ZMod N) (T₀ : characteristic_locus → h_arg_11094) (T₁ : characteristic_locus → h_arg_10458)
    (h_loc_732 : siegel_uniformization_1 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (h_mem_2028 : (Fintype.card h_arg_11094 : ℝ) ≤ Real.exp T) (h_loc_22292 : (Fintype.card h_arg_10458 : ℝ) ≤ Real.exp T) (h_le_6203 : V none = exists_uniform_adjoint_residual_bound X)
    (h_ne_zero_1096 : ∀ a, observable_relation (V (some (.inl a))) T₀) (hV₁ : ∀ b', observable_relation (V (some (.inr b'))) T₁)
    (y : w.A.M.F) (hy : dist (w.A.map_105 P y) (hi.toNNReal • witt_lift_matrix_condition (w.A.res P) T₁) ≤ 3)
    (h_loc_3007 : weighted_atlas_transform.Data_1 w.A.M (k + 1)) (h2 : ∀ v : Fin k, h_loc_3007.z v.castSucc = D.z v) (h5 : h_loc_3007.z (Fin.last k) = y)
    (hei_109 : ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F, (∀ v, z (projective_coefficient_points P c v) = w.A.map_105 P (h_loc_3007.z v)) →
      isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (projective_coefficient_points P c)) z OnePoint.infty) ^ 2 ≤ isi_100 (h_loc_3007.exi_107.exi_113 (0, 1)) ^ 2 + 1)
    (height_linear_forms_le : ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F, (∀ v, z (projective_residue_tuple P c v) = w.A.map_105 P (D.z v)) →
      isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 ≤ isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P c)) z OnePoint.infty) ^ 2) :
    2 * k * (hi * sum_weight_family_integrals n (fun b' : σ₁ => b (some (.inr b'))) +
        profile_comparison_1 n (b none) (b (some (.inr j)))) - residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      isi_100 (h_loc_3007.exi_107.exi_113 (0, 1)) ^ 2 - isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := ω.seven_le_mem P h_loc_14536
  obtain ⟨E, hE⟩ := exists_residue_coordinates
  have h_loc_14366 : prime_power_residue_condition_1 h_arg_6757 E V := ⟨hE.1, fun α => (hE.2 α).trans tau_le⟩
  set S := w.sys P h7 with hS
  set x := residue_pair_measure_1 S n b E none (some (.inr j)) with hx
  set Non_101 : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with h_loc_1758
  have h_inj_67 : Function.Injective fun v => ((c v : ZMod P) : OnePoint (ZMod P)) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hNcard : Non_101.card = k := by
    rw [h_loc_1758, Finset.card_image_of_injective _ h_inj_67]; simp
  have h_loc_20540 : (OnePoint.infty : OnePoint (ZMod P)) ∉ Non_101 := by simp [h_loc_1758]
  have hk' : 3 ≤ Non_101.card := hNcard ▸ hk
  have h_exists_44 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := fun α m μ h =>
    ⟨(hsupp α m μ h).1, (hsupp α m μ h).2.trans_le (prime_lower_bound P h_loc_14536)⟩
  have h_loc_6187 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / Non_101.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    rw [hNcard]; exact weight_difference_bound
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have exists_diagonalizing_matrix := support_interval S j b Non_101 w.exists_int_of_linear_tests pol_110 hn hcard hb weight_le h_exists_44 hint h_loc_20540 hk' h_loc_6187 (by linarith) hlh hhi
    E hE.1
  have wi := bounded_support_weight_comparison S j b Non_101 w.exists_int_of_linear_tests pol_110 hn hcard hb weight_le h_exists_44 hint h_loc_20540 hk' h_loc_6187 (by linarith) hlh hhi
    (le_trans hτ tau_le) galois_error_le_half X T₀ T₁ h_loc_732 hN h_mem_2028 h_loc_22292 V h_le_6203 (fun a => ⟨hV _, h_ne_zero_1096 a⟩) (fun b' => ⟨hV _, hV₁ b'⟩) E h_loc_14366
  have hcong : ∀ v, x (((c v : ZMod P)).val : ℤ) = x (c v) := fun v =>
    exists_diagonalizing_matrix.1 _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp))
  have h_loc_1470 : ∀ v, (w.core P).exi_102 (x (c v)) =
      w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := fun v => by
    rw [w.homogeneous_span_eq_core_relation P h7]; rfl
  have hx0 : ∀ s, isi_100 (x s) ≤ pair_indexed_matrix * T := by
    intro s
    have h1 := exists_diagonalizing_matrix.2.1 s
    have h2 := exists_diagonalizing_matrix.2.1 0
    have h_loc_24277 : x 0 = Cone.homogeneous_mem_span_of_degree_gt S n b fun o α => E α o := by
      simp [hx, residue_pair_measure_1, row_transvection]
    have h3 : isi_100 (x 0) ≤ pair_indexed_matrix.toNNReal * √(Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log (P : ℕ)) := by
      rw [h_loc_24277]
      refine Cone.uniform_family_integral_bound S hb (fun α μ _ => ?_) hE.1
      exact (Real.le_toNNReal_iff_coe_le (by linarith)).mpr (weight_le α 0 μ)
    have hsq : √(Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log (P : ℕ)) ≤ T := by
      rw [Real.sqrt_le_left (by linarith)]
      have hl : 0 ≤ (n : ℝ) * Real.log (P : ℕ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : (P : ℕ).Prime).one_le))
      calc (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log (P : ℕ)
          = (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * (n * Real.log (P : ℕ)) := by ring
        _ ≤ T * T := mul_le_mul hcard hn hl (by linarith)
        _ = T ^ 2 := by ring
    have heq : isi_100 (x s) = isi_100 (x 0) := by
      have := matrix_norm_nonneg (x s); have := matrix_norm_nonneg (x 0)
      nlinarith [h1, h2]
    rw [heq]
    refine h3.trans ?_
    rw [Real.coe_toNNReal _ (by linarith)]
    exact mul_le_mul_of_nonneg_left hsq (by linarith)
  have h_loc_15903 : Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) (K := prime_field_alg_closure P) (OnePoint.infty : OnePoint (ZMod P)) = OnePoint.infty := by
    simp [Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators]
  have h_loc_13290 : ∀ v, projective_residue_tuple P c v = Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) ((c v : ZMod P) : OnePoint (ZMod P)) := fun v =>
    (exists_prime_frame_representative P (c v)).symm
  have h_inj_161 : Function.Injective (projective_residue_tuple P c) := fun a a' h => by
    rw [h_loc_13290, h_loc_13290] at h
    exact h_inj_67 ((Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)).injective h)
  have h_mem_1599 : ∀ v, Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) (K := prime_field_alg_closure P)) (projective_residue_tuple P c v) =
      ((c v : ZMod P) : OnePoint (ZMod P)) := fun v => by
    rw [h_loc_13290]; exact Function.leftInverse_invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)).injective _
  have h_loc_6419 : Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) (K := prime_field_alg_closure P)) OnePoint.infty = OnePoint.infty := by
    rw [← h_loc_15903]; exact Function.leftInverse_invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)).injective _
  have h_loc_895 : Non_101.map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) = Finset.univ.image (projective_residue_tuple P c) := by
    rw [h_loc_1758, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (h_loc_13290 v).symm
  have h_loc_4056 : (insert OnePoint.infty Non_101).map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) = Finset.univ.image (projective_coefficient_points P c) := by
    rw [Finset.map_insert, h_loc_895]
    ext s
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', projective_coefficient_points,
      Fin.lastCases_castSucc, Fin.lastCases_last, h_loc_15903]
    tauto
  set z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := Function.extend (projective_residue_tuple P c) (fun v => w.A.map_105 P (D.z v)) 0
    with h_arg_1171
  have hz : ∀ v, z (projective_residue_tuple P c v) = w.A.map_105 P (D.z v) := fun v => h_inj_161.extend_apply _ _ v
  set zero_mem_ideal := Function.update z OnePoint.infty (w.A.map_105 P y) with h_arg_6296
  have h_ne_233 : ∀ v, projective_residue_tuple P c v ≠ OnePoint.infty := fun v => OnePoint.coe_ne_infty _
  have hzI : ∀ v, zero_mem_ideal (projective_coefficient_points P c v) = w.A.map_105 P (h_loc_3007.z v) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [h_arg_6296, projective_coefficient_points, h5]
    | cast u => simp [h_arg_6296, projective_coefficient_points, Function.update_of_ne (h_ne_233 u), hz, h2]
  set F₁ := hi.toNNReal • witt_lift_matrix_condition (w.core P).W' T₁ with h_arg_8554
  set witt_linear_map : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := fun s =>
    (w.core P).exi_102 (projective_weighted_value x (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) s)) with hfw
  set h_loc_11111 : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := fun s =>
    (w.core P).exi_102 (Function.update (projective_weighted_value x) OnePoint.infty F₁ (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) s))
    with h_arg_9582
  have h_loc_9800 : ∀ v, witt_linear_map (projective_residue_tuple P c v) = w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    simp only [hfw, h_mem_1599]
    rw [← h_loc_1470, ← hcong]
    rfl
  have h_loc_23308 : ∀ v, h_loc_11111 (projective_coefficient_points P c v.castSucc) = witt_linear_map (projective_residue_tuple P c v) := by
    intro v
    simp only [h_arg_9582, hfw, projective_coefficient_points, Fin.lastCases_castSucc, h_mem_1599]
    rw [Function.update_of_ne (OnePoint.coe_ne_infty _)]
  have h_loc_13093 : Loc T₁ := h_loc_732.1.comp (fun t => t.2.2)
  have h_inj_114 : Function.Injective (projective_coefficient_points P c) := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp [projective_coefficient_points] at h; exact absurd h.symm (h_ne_233 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp [projective_coefficient_points] at h; exact absurd h (h_ne_233 u)
      | cast u' => simp only [projective_coefficient_points, Fin.lastCases_castSucc] at h; rw [h_inj_161 h]
  have h_loc_15222 : dist (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P c)) z OnePoint.infty)
      (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P c)) witt_linear_map OnePoint.infty) ≤ k * e₁ := by
    refine (dist_finite_modification_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_inj_161 h]
    calc ∑ v, dist (z (projective_residue_tuple P c v)) (witt_linear_map (projective_residue_tuple P c v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hz, h_loc_9800]; exact outside_exceptional_primes v E hE
      _ = k * e₁ := by simp
  have hF₁ : (w.core P).exi_102 F₁ = hi.toNNReal • witt_lift_matrix_condition (w.A.res P) T₁ := by
    rw [h_arg_8554, Core.map_nnreal_smul, Core.map_valuation_matrix_of_loc _ h_loc_13093]
  have h_le_1245 : dist (finite_point_modification (P : ℕ) (Finset.univ.image (projective_coefficient_points P c)) zero_mem_ideal OnePoint.infty)
      (finite_point_modification (P : ℕ) (Finset.univ.image (projective_coefficient_points P c)) h_loc_11111 OnePoint.infty) ≤ k * e₁ + 3 := by
    refine (dist_finite_modification_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_inj_114 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (zero_mem_ideal (projective_coefficient_points P c v.castSucc)) (h_loc_11111 (projective_coefficient_points P c v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hzI, h_loc_23308, h2, h_loc_9800]; exact outside_exceptional_primes v E hE
        _ = k * e₁ := by simp
    · rw [hzI, h5]
      simp only [h_arg_9582, projective_coefficient_points, Fin.lastCases_last, h_loc_6419, Function.update_self]
      rw [hF₁]; exact hy
  have h_le_4219 : ∀ u, isi_100 (projective_weighted_value x u) ≤ pair_indexed_matrix * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [projective_weighted_value, OnePoint.elim_infty]; rw [isi_100, dist_self]; positivity
    | coe a => exact hx0 _
  have hHT : Ari_102.PrimeLocalAnalysis.H T₁ ≤ T := by
    refine (entropy_le_log_card_of_loc h_loc_13093).trans ?_
    rcases eq_or_ne (Fintype.card h_arg_10458 : ℝ) 0 with h0 | h0
    · rw [h0, Real.log_zero]; linarith
    · exact (Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm) h_loc_22292).trans (by rw [Real.log_exp])
  have h_le_7317 : isi_100 F₁ ≤ hi * √T := by
    rw [h_arg_8554, gauss_valuation_smul, Real.coe_toNNReal _ (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc isi_100 (witt_lift_matrix_condition (w.core P).W' T₁) = √(isi_100 (witt_lift_matrix_condition (w.core P).W' T₁) ^ 2) := (Real.sqrt_sq (matrix_norm_nonneg _)).symm
      _ = √(Ari_102.PrimeLocalAnalysis.H T₁) := by rw [local_value_sq_eq h_loc_13093]
      _ ≤ √T := Real.sqrt_le_sqrt hHT
  have h_le_5894 : isi_100 (real_place_factor (P : ℕ) Non_101 (projective_weighted_value x) OnePoint.infty) ≤ k * (pair_indexed_matrix * T) := by
    refine (real_place_factor_le_sum _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => h_le_4219 u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have h_le_5743 : isi_100 (real_place_factor (P : ℕ) (insert OnePoint.infty Non_101) (Function.update (projective_weighted_value x) OnePoint.infty F₁)
      OnePoint.infty) ≤ k * (pair_indexed_matrix * T) + hi * √T := by
    refine (real_place_factor_le_sum _ _ _).trans ?_
    rw [Finset.sum_insert h_loc_20540, Function.update_self, add_comm]
    refine add_le_add ?_ h_le_7317
    refine (Finset.sum_le_card_nsmul Non_101 _ (pair_indexed_matrix * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact h_loc_20540 hu)]; exact h_le_4219 u
    · rw [hNcard, nsmul_eq_mul]
  have h_loc_24726 : isi_100 (real_place_factor (P : ℕ) Non_101 (projective_weighted_value x) OnePoint.infty) =
      isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P c)) witt_linear_map OnePoint.infty) := by
    rw [local_tests_modify_point, h_loc_895, h_loc_15903]
  have h_loc_12833 : isi_100 (real_place_factor (P : ℕ) (insert OnePoint.infty Non_101) (Function.update (projective_weighted_value x) OnePoint.infty F₁)
      OnePoint.infty) = isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (projective_coefficient_points P c)) h_loc_11111 OnePoint.infty) := by
    rw [local_tests_modify_point, h_loc_4056, h_loc_15903]
  have h_loc_18941 := (prime_power_bounds_eq w.exists_int_of_linear_tests (σ := σ₁) (fun b' => b (some (.inr b'))) (fun _ => hb _)
    (fun _ => h_exists_44 _)).2
  have h_loc_2164 := projective_pairing_eq_of_support w.exists_int_of_linear_tests (b none) (b (some (.inr j))) (hb _) (hb _) (h_exists_44 _) (h_exists_44 _)
  have wi' := wi OnePoint.infty
  rw [h_loc_18941, h_loc_2164, hNcard, h_loc_24726, h_loc_12833] at wi'
  rw [h_loc_24726] at h_le_5894
  rw [h_loc_12833] at h_le_5743
  have h_loc_4908 := hei_109 zero_mem_ideal hzI
  have h_le_5932 := height_linear_forms_le z hz
  set A := isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (projective_coefficient_points P c)) zero_mem_ideal OnePoint.infty) with hA
  set A' := isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (projective_coefficient_points P c)) h_loc_11111 OnePoint.infty) with hA'
  set B₀ := isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P c)) z OnePoint.infty) with hB₀
  set B' := isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P c)) witt_linear_map OnePoint.infty) with hB'
  have h_loc_18478 : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (finite_point_modification (P : ℕ) (Finset.univ.image (projective_coefficient_points P c)) h_loc_11111 OnePoint.infty)
      (finite_point_modification (P : ℕ) (Finset.univ.image (projective_coefficient_points P c)) zero_mem_ideal OnePoint.infty) 0
    rw [dist_comm] at h_le_1245
    simp only [hA, hA', isi_100] at this ⊢
    linarith
  have h_loc_20404 : B₀ ≤ B' + k * e₁ := by
    have := dist_triangle (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P c)) z OnePoint.infty)
      (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P c)) witt_linear_map OnePoint.infty) 0
    simp only [hB₀, hB', isi_100] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hQ : 0 ≤ pair_indexed_matrix * T := by positivity
  have h_loc_23778 : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [hT]
  have h_mem_252 : (k : ℝ) * (pair_indexed_matrix * T) + hi * √T ≤ 2 * k * (pair_indexed_matrix * T) := by
    have : hi * √T ≤ pair_indexed_matrix * T := mul_le_mul hhi h_loc_23778 (Real.sqrt_nonneg _) (by linarith)
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have h_loc_10437 := sq_sub_twice_error_le_sq_1 (matrix_norm_nonneg _) (matrix_norm_nonneg _) (by positivity) h_loc_18478 h_le_5743
  have h_loc_10221 := sq_le_sq_add_error (matrix_norm_nonneg _) h_loc_20404 h_le_5894 (by positivity)
  have h1 : 2 * ((k : ℝ) * (pair_indexed_matrix * T) + hi * √T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (pair_indexed_matrix * T) := by
    have := mul_le_mul h_mem_252 hδ (by positivity) (by positivity)
    nlinarith only [this]
  have h2' : ((k : ℝ) * e₁) ^ 2 ≤ k ^ 2 * (e₁ + 3) * (pair_indexed_matrix * T) := by
    have h_le_5528 : pair_indexed_matrix ≤ pair_indexed_matrix * T := by nlinarith only [hT, hundred_le_matrix_index]
    have : e₁ * e₁ ≤ (e₁ + 3) * (pair_indexed_matrix * T) := mul_le_mul (by linarith) (he₁.trans h_le_5528) he₀ (by linarith)
    have valuation_condition_of_analytic_hypotheses : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this valuation_condition_of_analytic_hypotheses]
  have h3 : 2 * ((k : ℝ) * (pair_indexed_matrix * T)) * (k * e₁) ≤ 2 * k ^ 2 * (e₁ + 3) * (pair_indexed_matrix * T) := by
    have : (k : ℝ) ^ 2 * e₁ * (pair_indexed_matrix * T) ≤ k ^ 2 * (e₁ + 3) * (pair_indexed_matrix * T) := by
      have := mul_le_mul_of_nonneg_left (by linarith : e₁ ≤ e₁ + 3) (by positivity : (0 : ℝ) ≤ k ^ 2 * (pair_indexed_matrix * T))
      linarith only [this]
    linarith only [this]
  have h_le_6426 : 0 ≤ 10 * pair_indexed_matrix ^ 2 * T := by positivity
  have h_loc_9734 : 0 ≤ (k : ℝ) ^ 2 * (e₁ + 3) * (pair_indexed_matrix * T) := by positivity
  unfold residue_count_bound
  linarith only [h_loc_4908, h_le_5932, h_loc_10437, h_loc_10221, wi', h1, h2', h3, h_le_6426, h_loc_9734]


end PrimeResidues_8
end com_125
