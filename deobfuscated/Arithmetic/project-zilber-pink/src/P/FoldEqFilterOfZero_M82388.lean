module
public import P.InvariantPairApproximation_M30483
public import P.DistLeOfApproxMinimizers_M43750
public import P.ProjectionSumEqZero_M98436
public import P.WeightedFiberComparison_M05796
public import P.DistFoldLeSumError_M16212
public import P.UniformResidueFamilyBound_M39256
public import P.EvalWeightedHomogeneousScale_M57568
public import P.WeightedFiberEstimateSmul_M47365
public import P.ExistsMaximalIdealOfValuation_M27479
public import P.FiniteUnionLeSum_M19182

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

private theorem weighted_fiber_estimate_zero {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.WeightedFiberEstimate (0 : w.W.M.F) R B e := by
  have hr : filtration_level_condition (0 : w.W.M.F) 0 := ⟨(filtration_at_zero one_pos).2.1, (filtration_at_zero one_pos).2.2⟩
  refine ⟨(0 : w.W.M.F).exists_maximal_ideal_of_valuation, (Ext.IsRat.exists_maximal_ideal_of_valuation (ArithmeticMeasure_6.exists_gluing_root _) hr).mono ?_ ?_, ?_⟩
  · simp [Mri_100.projection_eq_zero_of_galois]; linarith
  · rw [ArithmeticMeasure_6.number_field_height_zero_1]; linarith
  · have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (w.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact w.W.mass
    rw [polynomial_point_condition.dist_normalized_eq_abs_shift h_loc_18941, Mri_100.projection_eq_zero_of_galois, abs_zero];   exact he

private theorem cone_sum_empty {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} (u : σ → X) :
    prime_power_fiber_scaling_finset_sum (∅ : Finset σ) u = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  simp

private theorem cone_sum_zero_weights {σ : Type} [Fintype σ] [DecidableEq σ] (P : Nat.Primes) (n : ℕ)
    (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, nonnegative_function_family_bound n (a α)) (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (hE : siegel_uniformization_1 fun ω α => E α ω) (ha0 : ∀ α, a α = 0) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.exists_derivation_over_algebraic_extension.con_100 P n (a α) (E α)) = 0 := by
  rw [← w.uniformization_of_coordinate_family P n a ha E hE (∅ : Finset σ) id (fun i hi => absurd hi (Finset.notMem_empty i))
    fun α _ => ha0 α]
  exact cone_sum_empty _

private theorem galois_approximation_zero {ν : Type} [Fintype ν] [DecidableEq ν] {sc : RationalUltrascale}
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hs : ∀ i, nonnegative_function_family_bound sc.n (a i)) (ha : ∀ i, a i = 0)
    (V : ν → characteristic_locus → 𝓞 L) : w.galois_approximation_condition sc a V 0 := by
  classical
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  refine ⟨Mri_100.projection_eq_zero_of_galois, weighted_fiber_estimate_zero w (by linarith) (by linarith) sc.ramification_index_pos.le, ?_⟩
  refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := sc.ω) (indexed_polynomial_family_parameter_condition.holds_outside_small_exception_of_forall (ω := sc.ω) fun P _ => ?_) (by norm_num)
    fun P _ h => h
  intro E hE
  have hb := cone_sum_zero_weights w P sc.n a hs E (by convert hE.1) ha
  rw [w.ad_mul_vec_eq_zero_map]
  calc dist (0 : (w.A.res P).M.F) _ = dist (0 : (w.A.res P).M.F) 0 := by congr 1
    _ = 0 := dist_self _
    _ ≤ sc.e := sc.ramification_index_pos.le

private theorem fold_eq_filter_of_zero {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} (l : List σ)
    (u : σ → X) (q : σ → Bool) (hu : ∀ i ∈ l, q i = false → u i = 0) :
    (l.map u).foldr (· ⊞₂ ·) 0 = ((l.filter q).map u).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have ih' := ih fun j hj => hu j (List.mem_cons_of_mem _ hj)
    cases hq : q i
    · simp [List.filter_cons, hq, hu i List.mem_cons_self hq, ih']
    · simp [List.filter_cons, hq, ih']

private theorem dist_fold_le_sum_dist {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} (l : List σ)
    (u v : σ → X) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (Ari_102.MetricCone.dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

private theorem sum_filter_eq_sum_ite {σ : Type} (l : List σ) (q : σ → Bool) (g : σ → ℝ) :
    ((l.filter q).map g).sum = (l.map fun i => if q i then g i else 0).sum := by
  induction l with
  | nil => simp
  | cons i l ih => cases hq : q i <;> simp [List.filter_cons, hq, ih]

private theorem length_filter_to_list {σ : Type} [DecidableEq σ] (s : Finset σ) (q : σ → Bool) :
    (s.toList.filter q).length = (s.filter fun i => q i).card := by
  have hnd := (Finset.nodup_toList s).filter q
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

private theorem sum_map_affine {σ : Type} (l : List σ) (g : σ → ℝ) (c d : ℝ) :
    (l.map fun i => g i * c + d).sum = (l.map g).sum * c + l.length * d := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring


open Classical in
def invariant_pair_sum {sc' : RationalUltrascale} {ν : Type} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (reindex_coefficients : Finset (ν × (L ≃ₐ[ℚ] L)))
    (J : ∀ i : reindex_coefficients, w.InvariantPairApproximation sc' i.1.2 (Alg_100 i.1.1) (a i.1)) (γ : ν) (X : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) : w.W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => if h : (γ, τ') ∈ reindex_coefficients then (J ⟨(γ, τ'), h⟩).Y X else 0

set_option maxHeartbeats 800000 in
theorem reindex_weights_change_scale {sc sc' : RationalUltrascale} (hω : w.GeneratedFunctionAlgebra sc.ω) {ν : Type} [Fintype ν] [DecidableEq ν]
    {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (reindex_coefficients : Finset (ν × (L ≃ₐ[ℚ] L)))
    (ha0 : ∀ i ∉ reindex_coefficients, a i = 0) (hs : ∀ i, nonnegative_function_family_bound sc.n (a i))
    (J : ∀ i : reindex_coefficients, w.InvariantPairApproximation sc' i.1.2 (Alg_100 i.1.1) (a i.1)) (h_loc_21728 : sc'.ω = sc.ω) (hn : sc'.n = sc.n)
    (hτ : sc'.τ = sc.τ) (hY : sc'.Y = sc.Y) (hε : reindex_coefficients.card * sc'.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * reindex_coefficients.card * sc'.e ≤ sc.e) (h_loc_10555 : Real.log (sc'.G / sc'.e) ≤ sc.T)
    (hN : (reindex_coefficients.card : ℝ) ≤ Real.exp sc.T) (hG : (50 * w.extension_set_of_finset * (reindex_coefficients.card : ℝ) ^ 2 * sc.T) ^ 2 * sc'.G ≤ sc.G)
    (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (hX : ∀ γ, siegel_uniformization_1 (X γ)) :
    w.galois_approximation_condition sc a (fun γ => w.conjugate_integer_family 1 (X γ)) (prime_power_fiber_scaling_finset_sum Finset.univ fun γ => w.invariant_pair_sum reindex_coefficients J γ (X γ))  := by
  classical
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h_arg_9122, h_loc_6540, h_arg_9829, hT', h_le_20, he'0, h_le_734, h_le_6719, h_loc_7225, h_loc_20888⟩ := sc'
  simp only at h_loc_21728 hn hτ hε he h_loc_10555 hG
  subst h_loc_21728 hn hτ
  obtain ⟨N, h_loc_22791⟩ : ∃ N, N = reindex_coefficients.card := ⟨_, rfl⟩
  rw [← h_loc_22791] at hε he hN hG
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have hep := sc.ramification_index_pos
  have he1 := sc.linear_count_le_log_cube
  have hΛ := sc.bound_trans_eq
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have h_le_6531 : (1 : ℝ) ≤ G' := by linarith
  have h_le_2830 : e' ≤ 1 := h_le_734.trans (by rw [div_le_one (by linarith)]; linarith)
  let y : ν → (L ≃ₐ[ℚ] L) → w.W.M.F := fun γ τ' =>
    if h : (γ, τ') ∈ reindex_coefficients then (J ⟨(γ, τ'), h⟩).Y (X γ) else 0
  let scaled_pair_sum : ν → List (L ≃ₐ[ℚ] L) := fun γ =>
    (Finset.univ : Finset (L ≃ₐ[ℚ] L)).toList.filter fun τ' => decide ((γ, τ') ∈ reindex_coefficients)
  let nm : List ν := (Finset.univ : Finset ν).toList.filter fun γ => decide (∃ τ', (γ, τ') ∈ reindex_coefficients)
  let h_loc_3478 : ν → w.W.M.F := fun γ => w.invariant_pair_sum reindex_coefficients J γ (X γ)
  have h_mem_2175 : ∀ γ τ', τ' ∈ scaled_pair_sum γ → (γ, τ') ∈ reindex_coefficients := fun γ τ' h => by simpa [scaled_pair_sum] using h
  have h_exists_129 : ∀ γ, (¬ ∃ τ', (γ, τ') ∈ reindex_coefficients) → scaled_pair_sum γ = [] := fun γ hγ =>
    List.filter_eq_nil_iff.2 fun τ' _ h => hγ ⟨τ', by simpa using h⟩
  have hxy : ∀ γ, h_loc_3478 γ = prime_power_fiber_scaling_finset_sum Finset.univ (y γ) := by
    intro γ
    show w.invariant_pair_sum reindex_coefficients J γ (X γ) = _
    unfold FlatUltrafilterModel.invariant_pair_sum
    congr 1
    funext τ'
    simp only [y]
  have combine_arithmetic_bounds : ∀ γ, h_loc_3478 γ = ((scaled_pair_sum γ).map (y γ)).foldr (· ⊞₂ ·) 0 := by
    intro γ
    rw [hxy γ]
    show ((Finset.univ.toList.map (y γ)).foldr (· ⊞₂ ·) 0) = _
    exact fold_eq_filter_of_zero _ _ _ fun τ' _ h => dif_neg (by simpa using h)
  have hout : (prime_power_fiber_scaling_finset_sum Finset.univ fun γ => w.invariant_pair_sum reindex_coefficients J γ (X γ)) = (nm.map h_loc_3478).foldr (· ⊞₂ ·) 0 := by
    show ((Finset.univ.toList.map h_loc_3478).foldr (· ⊞₂ ·) 0) = _
    exact fold_eq_filter_of_zero _ _ _ fun γ _ hγ => by
      rw [combine_arithmetic_bounds γ, h_exists_129 γ (by simpa using hγ)]; rfl
  have h_loc_21451 : ∀ γ, (h_loc_3478 γ).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun γ => by
    rw [hxy γ]
    refine w.projection_sum_eq_zero_1 _ _ fun τ' _ => ?_
    by_cases h : (γ, τ') ∈ reindex_coefficients
    · simp only [y, dif_pos h]; exact ((J _).preserved_under_nonneg_shift _ (hX γ)).mul_volume_ball_le_lintegral_of_circle_average
    · simp only [y, dif_neg h]; exact Mri_100.projection_eq_zero_of_galois
  have h_loc_14577 : (prime_power_fiber_scaling_finset_sum Finset.univ fun γ => w.invariant_pair_sum reindex_coefficients J γ (X γ)).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
    w.projection_sum_eq_zero_1 _ _ fun γ _ => h_loc_21451 γ
  rcases Nat.eq_zero_or_pos N with lie_103 | hN1
  · have h_loc_9472 : reindex_coefficients = ∅ := Finset.card_eq_zero.1 (h_loc_22791 ▸ lie_103)
    have hnm : nm = [] := List.filter_eq_nil_iff.2 fun γ _ h => by
      obtain ⟨τ', hτ'⟩ := of_decide_eq_true h
      simp [h_loc_9472] at hτ'
    rw [hout, hnm]
    exact galois_approximation_zero w a hs (fun α => ha0 α (by simp [h_loc_9472])) _
  have log_size_le : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h_loc_10936 : (0 : ℝ) < N := by linarith
  obtain ⟨h_arg_11511, h_arg_2056, h_loc_3064, h_arg_13264, h_arg_8675⟩ :=
    ShrinkingBallSystem.power_ratio_scale_bound exists_normalized_moment_derivative hdc log_size_le hT hle_120 hep he1 hΛ h_le_6531 he'0 h_le_2830 h_loc_10555 hN hG
  have outside_exceptional_primes : ∀ γ, (scaled_pair_sum γ).length ≤ N := by
    intro γ
    rw [length_filter_to_list, h_loc_22791]
    refine Finset.card_le_card_of_injOn (fun τ' => (γ, τ')) ?_ ?_
    · intro τ' hτ'; simpa using hτ'
    · intro a _ b _ h; exact (Prod.mk.inj h).2
  have hnm : nm.length ≤ N := by
    rw [length_filter_to_list, h_loc_22791]
    calc _ ≤ (reindex_coefficients.image Prod.fst).card := Finset.card_le_card (by
          intro γ hγ
          obtain ⟨τ', h⟩ := of_decide_eq_true (Finset.mem_filter.1 hγ).2
          exact Finset.mem_image.2 ⟨(γ, τ'), h, rfl⟩)
      _ ≤ reindex_coefficients.card := Finset.card_image_le
  have hsum : (nm.map fun γ => ((scaled_pair_sum γ).length : ℝ)).sum ≤ N := by
    rw [sum_filter_eq_sum_ite, Finset.sum_map_toList]
    calc _ ≤ ∑ γ, ((scaled_pair_sum γ).length : ℝ) := Finset.sum_le_sum fun γ _ => by
          split_ifs <;> first | exact le_rfl | positivity
      _ = ∑ γ, ∑ τ' : L ≃ₐ[ℚ] L, (if (γ, τ') ∈ reindex_coefficients then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [length_filter_to_list, Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl fun τ' _ => ?_
          by_cases h : (γ, τ') ∈ reindex_coefficients <;> simp [h]
      _ = ∑ i : ν × (L ≃ₐ[ℚ] L), (if i ∈ reindex_coefficients then (1 : ℝ) else 0) := by
          rw [Fintype.sum_prod_type]
      _ = N := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, h_loc_22791]
  have h_loc_21196 : (nm.length : ℝ) ≤ N := by exact_mod_cast hnm
  have hinner : ∀ γ, w.WeightedFiberEstimate (h_loc_3478 γ) (2 * (N * (G' + 2)))
      (N * G' + w.extension_set_of_finset * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))
      ((scaled_pair_sum γ).length * e' + 20 * N * (e' / N)) ∧
      sc.ω.hol_101 (sc.e / (4 * N)) fun P => dist (w.dist_le_of_rare_residue_error P (h_loc_3478 γ))
        (((scaled_pair_sum γ).map fun τ' => w.dist_le_of_rare_residue_error P (y γ τ')).foldr (· ⊞₂ ·) 0) ≤
          2 * ((scaled_pair_sum γ).length * e') + 20 * N * (e' / N) + sc.e / (4 * N) := by
    intro γ
    obtain ⟨h1, h2⟩ := ShrinkingBallSystem.weighted_fiber_estimate_list w (scaled_pair_sum γ) (outside_exceptional_primes γ) hN1 (y γ) (fun _ => e') sc.ω hω
      (R₀ := G') (B₀ := G') (e₀ := e' / N) (e₁ := sc.e / (4 * N)) (S := N * (G' + 2))
      (fun τ' h => by simp only [y, dif_pos (h_mem_2175 γ τ' h)]; exact ((J _).preserved_under_nonneg_shift _ (hX γ)).mul_volume_ball_le_lintegral_of_circle_average)
      (fun τ' h => by simp only [y, dif_pos (h_mem_2175 γ τ' h)]; exact (J _).approx _ (hX γ))
      h_le_6531 (by linarith) (div_pos he'0 h_loc_10936) (by rw [div_le_one h_loc_10936]; linarith) (by positivity) rfl h_arg_2056
    have hs : ((scaled_pair_sum γ).map fun _ => e').sum = (scaled_pair_sum γ).length * e' := by simp
    rw [hs] at h1 h2
    rw [combine_arithmetic_bounds γ]
    exact ⟨h1, h2⟩
  let f : ν → ℝ := fun γ => ((scaled_pair_sum γ).length : ℝ) * e' + 20 * N * (e' / N)
  obtain ⟨h_loc_19119, h_loc_189⟩ := ShrinkingBallSystem.weighted_fiber_estimate_list w nm hnm hN1 h_loc_3478 f sc.ω hω
    (R₀ := 2 * (N * (G' + 2)))
    (B₀ := N * G' + w.extension_set_of_finset * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))
    (e₀ := e') (e₁ := sc.e / 4) (S := N * (2 * (N * (G' + 2)) + 2))
    (fun γ _ => h_loc_21451 γ) (fun γ _ => (hinner γ).1) (by nlinarith) h_arg_11511 he'0 h_le_2830 (by positivity) rfl h_loc_3064
  have h_le_6587 : 20 * (N : ℝ) * (e' / N) = 20 * e' := by field_simp
  have h_loc_16559 : (nm.map f).sum =
      (nm.map fun γ => ((scaled_pair_sum γ).length : ℝ)).sum * e' + nm.length * (20 * N * (e' / N)) :=
    sum_map_affine nm _ e' _
  have h_loc_4851 : (nm.map fun γ => ((scaled_pair_sum γ).length : ℝ)).sum * e' ≤ N * e' :=
    mul_le_mul_of_nonneg_right hsum he'0.le
  have h_loc_1208 : (nm.length : ℝ) * e' ≤ N * e' := mul_le_mul_of_nonneg_right h_loc_21196 he'0.le
  have hNe : 0 ≤ (N : ℝ) * e' := by positivity
  have hq : (nm.length : ℝ) * (sc.e / (4 * N)) ≤ sc.e / 4 := by
    calc _ ≤ (N : ℝ) * (sc.e / (4 * N)) := mul_le_mul_of_nonneg_right h_loc_21196 (by positivity)
      _ = sc.e / 4 := by field_simp
  refine ⟨h_loc_14577, ?_, ?_⟩
  · rw [hout]
    refine FlatUltrafilterModel.WeightedFiberEstimate.mono w h_loc_19119 (by linarith) h_arg_8675 ?_
    rw [h_loc_16559, h_le_6587]
    nlinarith
  have h_loc_15201 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset (ω := sc.ω) (Finset.univ : Finset reindex_coefficients) (fun _ => e')
    (fun i P => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      w.prime_power_lift_condition_1 P sc.n sc.τ E (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim i.1.2) (X i.1.1 o)) →
        dist (w.dist_le_of_rare_residue_error P ((J i).Y (X i.1.1))) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i.1) E) ≤ e')
    fun i _ => (J i).names (X i.1.1) (hX _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← h_loc_22791] at h_loc_15201
  have h_loc_10609 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset (ω := sc.ω) nm.toFinset (fun _ => sc.e / (4 * N))
    (fun γ P => dist (w.dist_le_of_rare_residue_error P (h_loc_3478 γ)) (((scaled_pair_sum γ).map fun τ' => w.dist_le_of_rare_residue_error P (y γ τ')).foldr (· ⊞₂ ·) 0) ≤
      2 * ((scaled_pair_sum γ).length * e') + 20 * N * (e' / N) + sc.e / (4 * N))
    fun γ _ => (hinner γ).2
  simp only [Finset.sum_const, nsmul_eq_mul] at h_loc_10609
  have h_le_2608 : (nm.toFinset.card : ℝ) * (sc.e / (4 * N)) ≤ sc.e / 4 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast List.toFinset_card_le nm) (by positivity)) hq
  refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := sc.ω)
    (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := sc.ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := sc.ω) h_loc_15201 h_loc_10609) h_loc_189) (by linarith) ?_
  rintro P _ ⟨⟨hn, hi⟩, hm⟩ E hE
  have h_loc_10509 : ∀ i, siegel_uniformization_1 (E i) := fun i => com_125.uniformization_coord (by convert hE.1) i
  let c : ν → (L ≃ₐ[ℚ] L) → (w.A.res P).M.F := fun γ τ' =>
    if (γ, τ') ∈ reindex_coefficients then w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (γ, τ')) (E (γ, τ')) else 0
  have hcin : ∀ γ, (prime_power_fiber_scaling_finset_sum Finset.univ (c γ)) = ((scaled_pair_sum γ).map (c γ)).foldr (· ⊞₂ ·) 0 := by
    intro γ
    show ((Finset.univ.toList.map (c γ)).foldr (· ⊞₂ ·) 0) = _
    exact fold_eq_filter_of_zero _ _ _ fun τ' _ h => if_neg (by simpa using h)
  have h_loc_19376 : (prime_power_fiber_scaling_finset_sum Finset.univ fun γ => ((scaled_pair_sum γ).map (c γ)).foldr (· ⊞₂ ·) 0) =
      (nm.map fun γ => ((scaled_pair_sum γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0 := by
    show ((Finset.univ.toList.map _).foldr (· ⊞₂ ·) 0) = _
    exact fold_eq_filter_of_zero _ _ _ fun γ _ hγ => by rw [h_exists_129 γ (by simpa using hγ)]; rfl
  have uniform_point_valuation_bound := ShrinkingBallSystem.uniform_residue_family_bound w P sc.n a hs E (by convert hE.1) reindex_coefficients ha0
  have hcone : (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E i)) =
      (nm.map fun γ => ((scaled_pair_sum γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0 := by
    rw [← h_loc_19376, ← uniform_point_valuation_bound]
    congr 1
    funext γ
    rw [← hcin γ]
    rfl
  rw [hout]
  suffices h_arg_8626 : dist (w.dist_le_of_rare_residue_error P ((nm.map h_loc_3478).foldr (· ⊞₂ ·) 0))
      ((nm.map fun γ => ((scaled_pair_sum γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤ sc.e by
    calc _ = dist (w.dist_le_of_rare_residue_error P ((nm.map h_loc_3478).foldr (· ⊞₂ ·) 0))
          ((nm.map fun γ => ((scaled_pair_sum γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) := by
          congr 1
      _ ≤ sc.e := h_arg_8626
  have h_loc_13981 : ∀ γ τ', ∀ hl : (γ, τ') ∈ reindex_coefficients,
      dist (w.dist_le_of_rare_residue_error P ((J ⟨(γ, τ'), hl⟩).Y (X γ))) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (γ, τ')) (E (γ, τ'))) ≤ e' := by
    intro γ τ' hl
    refine hn ⟨(γ, τ'), hl⟩ (Finset.mem_univ _) (E (γ, τ')) ⟨h_loc_10509 (γ, τ'), ?_⟩
    have h1 := hE.2 γ τ'
    convert h1 using 4 with o
    exact congrArg (w.pow_100 P sc.n) (w.conjugate_integer_family_eq_smul τ' (X γ) o)
  have h_loc_5629 : ∀ γ ∈ nm, ∀ τ' ∈ scaled_pair_sum γ, dist (w.dist_le_of_rare_residue_error P (y γ τ')) (c γ τ') ≤ e' := by
    intro γ _ τ' hτ'
    have hl := h_mem_2175 γ τ' hτ'
    have hy : y γ τ' = (J ⟨(γ, τ'), hl⟩).Y (X γ) := dif_pos hl
    have hc : c γ τ' = w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (γ, τ')) (E (γ, τ')) := if_pos hl
    rw [hy, hc]
    exact h_loc_13981 γ τ' hl
  have hB : dist ((nm.map fun γ => ((scaled_pair_sum γ).map fun τ' => w.dist_le_of_rare_residue_error P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0)
      ((nm.map fun γ => ((scaled_pair_sum γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤
      (nm.map fun γ => ((scaled_pair_sum γ).length : ℝ)).sum * e' + nm.length * 0 := by
    rw [← sum_map_affine]
    refine (dist_fold_le_sum_dist _ _ _).trans (List.sum_le_sum fun γ hγ => ?_)
    refine (dist_fold_le_sum_dist _ _ _).trans ?_
    calc ((scaled_pair_sum γ).map fun τ' => dist (w.dist_le_of_rare_residue_error P (y γ τ')) (c γ τ')).sum ≤ ((scaled_pair_sum γ).map fun _ => e').sum :=
          List.sum_le_sum fun τ' hτ' => h_loc_5629 γ hγ τ' hτ'
      _ = ((scaled_pair_sum γ).length : ℝ) * e' + 0 := by simp
  have hA : dist ((nm.map fun γ => w.dist_le_of_rare_residue_error P (h_loc_3478 γ)).foldr (· ⊞₂ ·) 0)
      ((nm.map fun γ => ((scaled_pair_sum γ).map fun τ' => w.dist_le_of_rare_residue_error P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤
      (nm.map fun γ => ((scaled_pair_sum γ).length : ℝ)).sum * (2 * e') + nm.length * (20 * e' + sc.e / (4 * N)) := by
    rw [← sum_map_affine]
    refine (dist_fold_le_sum_dist _ _ _).trans (List.sum_le_sum fun γ hγ => ?_)
    have := hi γ (List.mem_toFinset.2 hγ)
    rw [h_le_6587] at this
    linarith
  calc _ ≤ _ := dist_triangle4 _ ((nm.map fun γ => w.dist_le_of_rare_residue_error P (h_loc_3478 γ)).foldr (· ⊞₂ ·) 0)
        ((nm.map fun γ => ((scaled_pair_sum γ).map fun τ' => w.dist_le_of_rare_residue_error P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) _
    _ ≤ (2 * (nm.map f).sum + 20 * N * e' + sc.e / 4) +
        ((nm.map fun γ => ((scaled_pair_sum γ).length : ℝ)).sum * (2 * e') + nm.length * (20 * e' + sc.e / (4 * N))) +
        ((nm.map fun γ => ((scaled_pair_sum γ).length : ℝ)).sum * e' + nm.length * 0) := add_le_add (add_le_add hm hA) hB
    _ ≤ sc.e := by
        rw [h_loc_16559, h_le_6587]
        nlinarith

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
