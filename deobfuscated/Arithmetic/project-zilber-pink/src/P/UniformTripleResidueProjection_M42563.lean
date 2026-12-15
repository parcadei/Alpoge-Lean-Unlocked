module

public import P.FinitePointModificationZero_M91008
public import P.LogCardEquivariantMapsLe_M93668

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
namespace PrimeResidueField_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform PrimeResidues_8

variable (w : FlatUltrafilterModel) {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T pair_indexed_matrix lo hi h_le_7469 τ h_arg_6757 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → characteristic_locus → ℤ) (c : Fin k → ℤ) (D : weighted_atlas_transform.Data_1 w.A.M k)

def extend_residue_tuple (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) (v' : ℤ) : Fin (k + 1) → OnePoint (prime_field_alg_closure P) :=
  fun v => Fin.lastCases ((v' : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) (projective_residue_tuple P c) v

theorem uniform_triple_residue_projection {N : ℕ} [NeZero N] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [Fintype h_arg_10458] {T : ℝ} (hT : 0 ≤ T)
    (X : characteristic_locus → ZMod N) (T₀ : characteristic_locus → h_arg_11094) (T₁ : characteristic_locus → h_arg_10458) (h_loc_732 : siegel_uniformization_1 fun ω => (X ω, T₀ ω, T₁ ω))
    (U : characteristic_locus → ℤ) (hU : Loc U) (hN : (N : ℝ) ≤ Real.exp T) (h_mem_2028 : (Fintype.card h_arg_11094 : ℝ) ≤ Real.exp T) :
    Loc (fun ω => (valuation_of_directional_difference X U ω, T₀ ω)) ∧ Ari_102.PrimeLocalAnalysis.H (fun ω => (valuation_of_directional_difference X U ω, T₀ ω)) ≤ 2 * T := by
  have hL : Loc (fun ω => (valuation_of_directional_difference X U ω, T₀ ω)) := by
    refine Loc.smooth_curve_pair_function (h_loc_732.1.exi_114 hU) fun ω ω' h => ?_
    simp only [exi_114, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2, -⟩, h3⟩ := h
    simp only [valuation_of_directional_difference, h1, h2, h3]
  refine ⟨hL, (entropy_le_log_card_of_loc hL).trans ?_⟩
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  rcases eq_or_ne (Fintype.card h_arg_11094 : ℝ) 0 with h0 | h0
  · rw [h0, mul_zero, Real.log_zero]; linarith
  · have lie_103 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hc0 : (0 : ℝ) < Fintype.card h_arg_11094 := lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm
    rw [Real.log_mul lie_103.ne' hc0.ne']
    have h1 := (Real.log_le_log lie_103 hN).trans (by rw [Real.log_exp])
    have h2 := (Real.log_le_log hc0   h_mem_2028).trans (by rw [Real.log_exp])
    linarith

open Classical in
theorem prime_residue_weight_estimate (P : Nat.Primes) (h_loc_14536 : P ∈ ω.S) (v' : ℤ) (hT : 100 ≤ T) (hn : n * Real.log P ≤ T)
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
    (hv' : ∀ v, (c v : ZMod P) ≠ (v' : ZMod P))
    (outside_exceptional_primes : ∀ v, ∀ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V →
      dist (w.A.map_105 P (D.z v)) (w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {N : ℕ} [NeZero N] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [Fintype h_arg_10458] (X : characteristic_locus → ZMod N) (T₀ : characteristic_locus → h_arg_11094) (T₁ : characteristic_locus → h_arg_10458)
    (h_loc_732 : siegel_uniformization_1 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (h_mem_2028 : (Fintype.card h_arg_11094 : ℝ) ≤ Real.exp T) (h_loc_22292 : (Fintype.card h_arg_10458 : ℝ) ≤ Real.exp T) (h_le_6203 : V none = exists_uniform_adjoint_residual_bound X)
    (h_ne_zero_1096 : ∀ a, observable_relation (V (some (.inl a))) T₀) (hV₁ : ∀ b', observable_relation (V (some (.inr b'))) T₁)
    (h_loc_1740 : thi_100 (fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ exists_uniform_adjoint_residual_bound X ω + v' * V (some (.inr j)) ω) ≤ h_arg_6757)
    (y : w.A.M.F) (hy : dist (w.A.map_105 P y) (lo.toNNReal • witt_lift_matrix_condition (w.A.res P)
      (fun ω => (valuation_of_directional_difference X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) ≤ 3)
    (h_loc_3007 : weighted_atlas_transform.Data_1 w.A.M (k + 1)) (h2 : ∀ v : Fin k, h_loc_3007.z v.castSucc = D.z v) (h5 : h_loc_3007.z (Fin.last k) = y)
    (hei_109 : ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F, (∀ v, z (extend_residue_tuple P c v' v) = w.A.map_105 P (h_loc_3007.z v)) →
      isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (extend_residue_tuple P c v')) z OnePoint.infty) ^ 2 ≤ isi_100 (h_loc_3007.exi_107.exi_113 (0, 1)) ^ 2 + 1)
    (height_linear_forms_le : ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F, (∀ v, z (projective_residue_tuple P c v) = w.A.map_105 P (D.z v)) →
      isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 ≤ isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P c)) z OnePoint.infty) ^ 2) :
    2 * k * lo * (weight_family_integral n (b none) + sum_weight_family_integrals n (fun a : σ₀ => b (some (.inl a)))) -
        residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      isi_100 (h_loc_3007.exi_107.exi_113 (0, 1)) ^ 2 - isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := ω.seven_le_mem P h_loc_14536
  obtain ⟨E, hE⟩ := exists_residue_coordinates
  have h_loc_14366 : prime_power_residue_condition_1 h_arg_6757 E V := ⟨hE.1, fun α => (hE.2 α).trans tau_le⟩
  set S := w.sys P h7 with hS
  set x := residue_pair_measure_1 S n b E none (some (.inr j)) with hx
  set Non_101 : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with h_loc_1758
  set relation_term_family : OnePoint (ZMod P) := ((v' : ZMod P) : OnePoint (ZMod P)) with coordinate_pair_polynomial_1
  have h_inj_67 : Function.Injective fun v => ((c v : ZMod P) : OnePoint (ZMod P)) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hNcard : Non_101.card = k := by
    rw [h_loc_1758, Finset.card_image_of_injective _ h_inj_67]; simp
  have h_loc_20540 : (OnePoint.infty : OnePoint (ZMod P)) ∉ Non_101 := by simp [h_loc_1758]
  have h_le_1258 : ∀ v, ((c v : ZMod P) : OnePoint (ZMod P)) ≠ relation_term_family := fun v h => hv' v (OnePoint.coe_injective h)
  have h_le_8635 : relation_term_family ∉ Non_101 := by
    rw [h_loc_1758, Finset.mem_image]
    rintro ⟨v, -, h⟩
    exact h_le_1258 v h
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
  have wp := prime_profile_bound_of_support_1 S j b Non_101 w.exists_int_of_linear_tests pol_110 hn hcard hb weight_le h_exists_44 hint h_loc_20540 hk' h_loc_6187 (by linarith) hlh hhi
    (le_trans hτ tau_le) galois_error_le_half X T₀ T₁ h_loc_732 hN h_mem_2028 h_loc_22292 V h_le_6203 (fun a => ⟨hV _, h_ne_zero_1096 a⟩) (fun b' => ⟨hV _, hV₁ b'⟩) E h_loc_14366
    v' h_le_8635 h_loc_1740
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
  have h_loc_22561 : Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) (K := prime_field_alg_closure P) relation_term_family = ((v' : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) := exists_prime_frame_representative P v'
  have h_mem_1742 : Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) (K := prime_field_alg_closure P)) ((v' : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = relation_term_family := by
    rw [← h_loc_22561]; exact Function.leftInverse_invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)).injective _
  have h_loc_895 : Non_101.map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) = Finset.univ.image (projective_residue_tuple P c) := by
    rw [h_loc_1758, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (h_loc_13290 v).symm
  have h_loc_1848 : (insert relation_term_family Non_101).map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) = Finset.univ.image (extend_residue_tuple P c v') := by
    rw [Finset.map_insert, h_loc_895]
    ext s
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', extend_residue_tuple,
      Fin.lastCases_castSucc, Fin.lastCases_last, h_loc_22561]
    tauto
  set z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := Function.extend (projective_residue_tuple P c) (fun v => w.A.map_105 P (D.z v)) 0
    with h_arg_1171
  have hz : ∀ v, z (projective_residue_tuple P c v) = w.A.map_105 P (D.z v) := fun v => h_inj_161.extend_apply _ _ v
  set h_mem_446 := Function.update z ((v' : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) (w.A.map_105 P y) with h_arg_12209
  have h_ne_19 : ∀ v, projective_residue_tuple P c v ≠ ((v' : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) := fun v h => by
    rw [h_loc_13290, ← h_loc_22561] at h
    exact h_le_1258 v ((Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)).injective h)
  have hzV : ∀ v, h_mem_446 (extend_residue_tuple P c v' v) = w.A.map_105 P (h_loc_3007.z v) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [h_arg_12209, extend_residue_tuple, h5]
    | cast u => simp [h_arg_12209, extend_residue_tuple, Function.update_of_ne (h_ne_19 u), hz, h2]
  set Y : characteristic_locus → ZMod N × h_arg_11094 := fun ω => (valuation_of_directional_difference X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω) with h_loc_21456
  obtain ⟨h_loc_7266, h_loc_2757⟩ := uniform_triple_residue_projection (by linarith) X T₀ T₁ h_loc_732 (fun ω => v' * V (some (.inr j)) ω)
    ((hV _).comp fun t => v' * t) hN h_mem_2028
  set F₁ := lo.toNNReal • witt_lift_matrix_condition (w.core P).W' Y with h_arg_8554
  set witt_linear_map : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := fun s =>
    (w.core P).exi_102 (projective_weighted_value x (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) s)) with hfw
  set h_loc_16450 : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := fun s =>
    (w.core P).exi_102 (Function.update (projective_weighted_value x) relation_term_family F₁ (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) s))
    with h_loc_25178
  have h_loc_9800 : ∀ v, witt_linear_map (projective_residue_tuple P c v) = w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    simp only [hfw, h_mem_1599]
    rw [← h_loc_1470, ← hcong]
    rfl
  have h_loc_2209 : ∀ v, h_loc_16450 (extend_residue_tuple P c v' v.castSucc) = witt_linear_map (projective_residue_tuple P c v) := by
    intro v
    simp only [h_loc_25178, hfw, extend_residue_tuple, Fin.lastCases_castSucc, h_mem_1599]
    rw [Function.update_of_ne (h_le_1258 v)]
  have h_inj_172 : Function.Injective (extend_residue_tuple P c v') := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp only [extend_residue_tuple, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (h_ne_19 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp only [extend_residue_tuple, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (h_ne_19 u)
      | cast u' => simp only [extend_residue_tuple, Fin.lastCases_castSucc] at h; rw [h_inj_161 h]
  have h_loc_15222 : dist (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P c)) z OnePoint.infty)
      (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P c)) witt_linear_map OnePoint.infty) ≤ k * e₁ := by
    refine (dist_finite_modification_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_inj_161 h]
    calc ∑ v, dist (z (projective_residue_tuple P c v)) (witt_linear_map (projective_residue_tuple P c v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hz, h_loc_9800]; exact outside_exceptional_primes v E hE
      _ = k * e₁ := by simp
  have hF₁ : (w.core P).exi_102 F₁ = lo.toNNReal • witt_lift_matrix_condition (w.A.res P) Y := by
    rw [h_arg_8554, Core.map_nnreal_smul, Core.map_valuation_matrix_of_loc _ h_loc_7266]
  have h_le_1245 : dist (finite_point_modification (P : ℕ) (Finset.univ.image (extend_residue_tuple P c v')) h_mem_446 OnePoint.infty)
      (finite_point_modification (P : ℕ) (Finset.univ.image (extend_residue_tuple P c v')) h_loc_16450 OnePoint.infty) ≤ k * e₁ + 3 := by
    refine (dist_finite_modification_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_inj_172 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (h_mem_446 (extend_residue_tuple P c v' v.castSucc)) (h_loc_16450 (extend_residue_tuple P c v' v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hzV, h_loc_2209, h2, h_loc_9800]; exact outside_exceptional_primes v E hE
        _ = k * e₁ := by simp
    · rw [hzV, h5]
      simp only [h_loc_25178, extend_residue_tuple, Fin.lastCases_last, h_mem_1742, Function.update_self]
      rw [hF₁]; exact hy
  have h_le_4219 : ∀ u, isi_100 (projective_weighted_value x u) ≤ pair_indexed_matrix * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [projective_weighted_value, OnePoint.elim_infty]; rw [isi_100, dist_self]; positivity
    | coe a => exact hx0 _
  have h_loc_23778 : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [hT]
  have h_le_7317 : isi_100 F₁ ≤ lo * T := by
    rw [h_arg_8554, gauss_valuation_smul, Real.coe_toNNReal _ (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc isi_100 (witt_lift_matrix_condition (w.core P).W' Y) = √(isi_100 (witt_lift_matrix_condition (w.core P).W' Y) ^ 2) := (Real.sqrt_sq (matrix_norm_nonneg _)).symm
      _ = √(Ari_102.PrimeLocalAnalysis.H Y) := by rw [local_value_sq_eq h_loc_7266]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt h_loc_2757
      _ ≤ T := h_loc_23778
  have h_le_5894 : isi_100 (real_place_factor (P : ℕ) Non_101 (projective_weighted_value x) OnePoint.infty) ≤ k * (pair_indexed_matrix * T) := by
    refine (real_place_factor_le_sum _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => h_le_4219 u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have h_le_5743 : isi_100 (real_place_factor (P : ℕ) (insert relation_term_family Non_101) (Function.update (projective_weighted_value x) relation_term_family F₁)
      OnePoint.infty) ≤ k * (pair_indexed_matrix * T) + lo * T := by
    refine (real_place_factor_le_sum _ _ _).trans ?_
    rw [Finset.sum_insert h_le_8635, Function.update_self, add_comm]
    refine add_le_add ?_ h_le_7317
    refine (Finset.sum_le_card_nsmul Non_101 _ (pair_indexed_matrix * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact h_le_8635 hu)]; exact h_le_4219 u
    · rw [hNcard, nsmul_eq_mul]
  have h_loc_24726 : isi_100 (real_place_factor (P : ℕ) Non_101 (projective_weighted_value x) OnePoint.infty) =
      isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P c)) witt_linear_map OnePoint.infty) := by
    rw [local_tests_modify_point, h_loc_895, h_loc_15903]
  have h_loc_12833 : isi_100 (real_place_factor (P : ℕ) (insert relation_term_family Non_101) (Function.update (projective_weighted_value x) relation_term_family F₁)
      OnePoint.infty) = isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (extend_residue_tuple P c v')) h_loc_16450 OnePoint.infty) := by
    rw [local_tests_modify_point, h_loc_1848, h_loc_15903]
  have h_loc_12866 := (prime_power_bounds_eq w.exists_int_of_linear_tests (σ := σ₀) (fun a => b (some (.inl a))) (fun _ => hb _)
    (fun _ => h_exists_44 _)).2
  have h_loc_21982 : Cone.paired_integrals_eq_diagonal (P : ℕ) n (b none) = weight_family_integral n (b none) := by
    have := (prime_power_bounds_eq w.exists_int_of_linear_tests (σ := Unit) (fun _ => b none) (fun _ => hb _) (fun _ => h_exists_44 _)).2
    simpa [prime_family_estimate_2, sum_weight_family_integrals] using this
  have exists_monomial_mod_prime := wp OnePoint.infty
  rw [h_loc_21982, h_loc_12866, hNcard, h_loc_24726, h_loc_12833] at exists_monomial_mod_prime
  rw [h_loc_24726] at h_le_5894
  rw [h_loc_12833] at h_le_5743
  have h_loc_4908 := hei_109 h_mem_446 hzV
  have h_le_5932 := height_linear_forms_le z hz
  set A := isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (extend_residue_tuple P c v')) h_mem_446 OnePoint.infty) with hA
  set A' := isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (extend_residue_tuple P c v')) h_loc_16450 OnePoint.infty) with hA'
  set B₀ := isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P c)) z OnePoint.infty) with hB₀
  set B' := isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P c)) witt_linear_map OnePoint.infty) with hB'
  have h_loc_18478 : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (finite_point_modification (P : ℕ) (Finset.univ.image (extend_residue_tuple P c v')) h_loc_16450 OnePoint.infty)
      (finite_point_modification (P : ℕ) (Finset.univ.image (extend_residue_tuple P c v')) h_mem_446 OnePoint.infty) 0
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
  have h_mem_252 : (k : ℝ) * (pair_indexed_matrix * T) + lo * T ≤ 2 * k * (pair_indexed_matrix * T) := by
    have : lo * T ≤ pair_indexed_matrix * T := mul_le_mul_of_nonneg_right (hlh.trans hhi) (by linarith)
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have h_loc_10437 := sq_sub_twice_error_le_sq_1 (matrix_norm_nonneg _) (matrix_norm_nonneg _) (by positivity) h_loc_18478 h_le_5743
  have h_loc_10221 := sq_le_sq_add_error (matrix_norm_nonneg _) h_loc_20404 h_le_5894 (by positivity)
  have h1 : 2 * ((k : ℝ) * (pair_indexed_matrix * T) + lo * T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (pair_indexed_matrix * T) := by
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
  have h_loc_4271 : 2 * (k : ℝ) * lo * (weight_family_integral n (b none) + sum_weight_family_integrals n (fun a : σ₀ => b (some (.inl a)))) =
      2 * k * lo * weight_family_integral n (b none) + 2 * k * lo * sum_weight_family_integrals n (fun a : σ₀ => b (some (.inl a))) := by ring
  linarith only [h_loc_4908, h_le_5932, h_loc_10437, h_loc_10221, exists_monomial_mod_prime, h1, h2', h3, h_le_6426, h_loc_9734, h_loc_4271]

end PrimeResidueField_2
end com_125
