module

public import P.MarkedResidueTransform_M22682
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.MapFinsetSum_M10057
public import P.ExistsBoundedIndexSpanningFamily_M22129
public import P.ConeOfNonnegativeFamily_M90789

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Pair

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.complex_period_condition.PrimeMeasure_17

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem is_unit_scalar_step_matrix {R : Type*} [CommRing R] (r : ℕ) (s : R) : IsUnit (scalar_step_matrix r s) := by
  have hU : (scalar_step_matrix r s).IsUpperTriangular := by
    intro i l hli
    simp only [scalar_step_matrix]
    rw [Nat.choose_eq_zero_of_lt (by exact_mod_cast hli), Nat.cast_zero, zero_mul]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hU]
  simp [scalar_step_matrix]

theorem uniformization_int_smul {m : ℕ} [NeZero m] (s : ZMod m) {Z : characteristic_locus → Fin (r + 1) → ZMod m} (int_109 : siegel_uniformization_1 Z) :
    siegel_uniformization_1 fun o => exists_unique_power_series_lift s (Z o) := by
  have hs : Function.Surjective (scalar_step_matrix r s).mulVec := Matrix.mulVec_surjective_iff_isUnit.2 (is_unit_scalar_step_matrix r s)
  exact int_109.comp (prime_condition_of_surjective (Matrix.mulVecLin (scalar_step_matrix r s)).toAddMonoidHom hs)


theorem uniformization_slice {m : ℕ} [NeZero m] {E : characteristic_locus → Φ × Fin (r + 1) → ZMod m} (hE : siegel_uniformization_1 E) (φ : Φ) :
    siegel_uniformization_1 fun o (l : Fin (r + 1)) => E o (φ, l) := by
  let f : (Φ × Fin (r + 1) → ZMod m) →+ (Fin (r + 1) → ZMod m) :=
    { toFun := fun e l => e (φ, l), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun z => ⟨fun p => if p.1 = φ then z p.2 else 0, by
    funext l; simp [f]⟩
  exact hE.comp (prime_condition_of_surjective f hf)

theorem siegel_uniformization_rev_1 {m : ℕ} [NeZero m] {E : characteristic_locus → Φ × Fin (r + 1) → ZMod m} (hE : siegel_uniformization_1 E) (φ : Φ) :
    siegel_uniformization_1 fun o (l : Fin (r + 1)) => E o (φ, Fin.rev l) := by
  let f : (Fin (r + 1) → ZMod m) →+ (Fin (r + 1) → ZMod m) :=
    { toFun := fun e l => e (Fin.rev l), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun z => ⟨fun l => z (Fin.rev l), by funext l; simp [f]⟩
  exact (uniformization_slice hE φ).comp (prime_condition_of_surjective f hf)

theorem residue_weight_some (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (b : SignOrderData r)
    (Z : characteristic_locus → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (u : ℤ) :
    (w.core P).exi_102 (optional_residue_weight (w.sys P h) n b Z (some u)) =
      w.homogeneous_mem_span_of_degree_gt P n b (fun i o => exists_unique_power_series_lift (u : ZMod ((P : ℕ) ^ n)) (Z o) i) := by
  simp only [optional_residue_weight, theta_signed_value, Cone.homogeneous_mem_span_of_degree_gt, FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt, FlatUltrafilterModel.con_100, h, ↓reduceDIte]
  exact com_125.map_finset_sum_2 (w.core P) _ _

theorem residue_weight_none (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (b : SignOrderData r)
    (Z : characteristic_locus → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    (w.core P).exi_102 (optional_residue_weight (w.sys P h) n b Z none) = w.homogeneous_mem_span_of_degree_gt P n (b ∘ Fin.rev) (fun i o => Z o i) := by
  simp only [optional_residue_weight, signed_theta_value, Cone.homogeneous_mem_span_of_degree_gt, FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt, FlatUltrafilterModel.con_100, h, ↓reduceDIte]
  exact com_125.map_finset_sum_2 (w.core P) _ _

theorem uniform_sign_order_estimate (P : Nat.Primes) (n : ℕ) (v : marked_geometric_fiber) (a : Φ → SignOrderData r)
    (ha : ∀ φ i, nonnegative_function_family_bound n (a φ i)) {ϱ : ℝ} (h_loc_1054 : ∀ φ i m μ, (a φ i m μ : ℝ) ≤ ϱ)
    (E E' : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (hE : siegel_uniformization_1 E) (hle_121 : siegel_uniformization_1 E') {t : ℝ} (exc_101 : 0 ≤ t)
    (mem_base_of_mem_dvr_localizations : (r + 1) * t ≤ 1) (ht : ∀ α, thi_100 (fun o => E o α ≠ E' o α) ≤ t) :
    dist ((w.core P).exi_102 (fiber_residue_weight (w := w) P n a E v)) ((w.core P).exi_102 (fiber_residue_weight (w := w) P n a E' v)) ≤
      Fintype.card Φ * (4 * ϱ * (r + 1) * int_to_lex_product ((r + 1) * t) (n * Real.log P)) := by
  have hκ : ∀ s h, 0 ≤ int_to_lex_product s h := fun _ _ => Real.sqrt_nonneg _
  have h_loc_13981 : ∀ φ : Φ, 0 ≤ 4 * ϱ * (r + 1) * int_to_lex_product ((r + 1) * t) (n * Real.log P) := fun φ => by
    have : (0 : ℝ) ≤ ϱ := le_trans (by positivity) (h_loc_1054 φ 0 0 0)
    have := hκ ((r + 1) * t) (n * Real.log P)
    positivity
  rw [show (Fintype.card Φ : ℝ) * (4 * ϱ * (r + 1) * int_to_lex_product ((r + 1) * t) (n * Real.log P)) =
      ∑ _φ : Φ, 4 * ϱ * (r + 1) * int_to_lex_product ((r + 1) * t) (n * Real.log P) by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]]
  by_cases h : 7 ≤ (P : ℕ)
  swap
  · simp only [fiber_residue_weight, h, ↓reduceDIte, dist_self]
    exact Finset.sum_nonneg fun φ _ => h_loc_13981 φ
  simp only [fiber_residue_weight, h, ↓reduceDIte, com_125.map_finset_sum_2 (w.core P)]
  refine (dist_finset_sum_le_sum_dist_1 _ _ _).trans (Finset.sum_le_sum fun φ _ => ?_)
  have hpr : ∀ l : Fin (r + 1), thi_100 (fun o => E o (φ, l) ≠ E' o (φ, l)) ≤ t := fun l => ht (φ, l)
  have szp_100 : ∀ (G : (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (i : Fin (r + 1)),
      thi_100 (fun o => G (fun l => E o (φ, l)) i ≠ G (fun l => E' o (φ, l)) i) ≤ (r + 1) * t := by
    intro G i
    refine le_trans (ResidueSums.event_functional_mono (B := fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E o (φ, l) ≠ E' o (φ, l)) fun o ho => ?_) ((measure_finset_union_le_sum _ _).trans ?_)
    · by_contra eva_108
      exact ho (congrArg (fun z => G z i) (funext fun l => by
        by_contra hl
        exact eva_108 ⟨l, Finset.mem_univ l, hl⟩))
    · calc ∑ l ∈ (Finset.univ : Finset (Fin (r + 1))), thi_100 (fun o => E o (φ, l) ≠ E' o (φ, l))
          ≤ ∑ _l ∈ (Finset.univ : Finset (Fin (r + 1))), t := Finset.sum_le_sum fun l _ => hpr l
        _ = (r + 1) * t := by simp
  have h_ne_zero_1091 : 0 ≤ (r + 1) * t := by positivity
  cases v with
  | none =>
    rw [residue_weight_none P h, residue_weight_none P h]
    have := w.weighted_residue_comparison P (a := a φ ∘ Fin.rev) (fun i => ha φ _) (ϱ := ϱ) (fun i m μ => h_loc_1054 φ _ m μ)
      (E := fun i o => E o (φ, i)) (E' := fun i o => E' o (φ, i)) (uniformization_slice hE φ) (uniformization_slice hle_121 φ) h_ne_zero_1091 mem_base_of_mem_dvr_localizations
      (fun i => szp_100 (fun z => z) i)
    simpa using this
  | some u =>
    rw [residue_weight_some P h, residue_weight_some P h]
    have := w.weighted_residue_comparison P (a := a φ) (fun i => ha φ i) (ϱ := ϱ) (fun i m μ => h_loc_1054 φ i m μ)
      (E := fun i o => exists_unique_power_series_lift (u : ZMod ((P : ℕ) ^ n)) (fun l => E o (φ, l)) i)
      (E' := fun i o => exists_unique_power_series_lift (u : ZMod ((P : ℕ) ^ n)) (fun l => E' o (φ, l)) i)
      (uniformization_int_smul _ (uniformization_slice hE φ)) (uniformization_int_smul _ (uniformization_slice hle_121 φ)) h_ne_zero_1091 mem_base_of_mem_dvr_localizations
      (fun i => szp_100 (fun z => exists_unique_power_series_lift (u : ZMod ((P : ℕ) ^ n)) z) i)
    simpa using this


theorem constant_le_large_rpow {T x c : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hx : 1 / 1000 ≤ x) (hc : c ≤ 10 ^ 5) :
    c ≤ T ^ x := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 1000 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : T ^ (1 / 1000 : ℝ) ≤ T ^ x := Real.rpow_le_rpow_of_exponent_le pol_110 hx
  linarith

theorem absorb_constant_into_power {T u v c : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (huv : 1 / 1000 ≤ v - u) (hc : c ≤ 10 ^ 5) :
    c * T ^ u ≤ T ^ v := by
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 := constant_le_large_rpow hT huv hc
  have h2 : T ^ v = T ^ (v - u) * T ^ u := by rw [← Real.rpow_add adj_101]; ring_nf
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg adj_101.le _)

theorem sum_error_le_scale_power {T a τ e s W : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e) (hτ : τ ≤ (e / T) ^ 4) (hs : s ≤ 2 * a * (a * (τ / T)))
    (hW : W ≤ a * T ^ (-10 : ℝ)) : s + W ≤ 3 * (T ^ 4)⁻¹ := by
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h4 : (T ^ 4)⁻¹ = T ^ (-(4 : ℝ)) := by
    rw [Real.rpow_neg adj_101.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h4]
  have hτ' : τ ≤ T ^ (-(84 : ℝ)) := by
    have h1 : e / T ≤ T ^ (-(21 : ℝ)) := by
      rw [div_le_iff₀ adj_101, ← Real.rpow_add_one adj_101.ne']
      convert he using 2
      norm_num
    have h2 := pow_le_pow_left₀ (div_nonneg he0.le adj_101.le) h1 4
    rw [← Real.rpow_natCast (T ^ _), ← Real.rpow_mul adj_101.le,
      show (-(21 : ℝ)) * ((4 : ℕ) : ℝ) = -(84 : ℝ) by norm_num] at h2
    linarith
  have hs' : s ≤ 2 * T ^ (2 / 1000 + (-(84 : ℝ)) - 1) := by
    have e1 : 2 * a * (a * (τ / T)) = 2 * (a * a) * τ / T := by ring
    rw [e1] at hs
    have e2 : a * a = T ^ (2 / 1000 : ℝ) := by rw [ha, ← Real.rpow_add adj_101]; norm_num
    rw [e2] at hs
    have spe_100 : T ^ (2 / 1000 + (-(84 : ℝ)) - 1) = T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := by
      rw [Real.rpow_sub adj_101, Real.rpow_add adj_101, Real.rpow_one]
    have : 2 * T ^ (2 / 1000 : ℝ) * τ / T ≤ 2 * T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := by
      gcongr
    calc s ≤ 2 * T ^ (2 / 1000 : ℝ) * τ / T := hs
      _ ≤ 2 * T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := this
      _ = 2 * T ^ (2 / 1000 + (-(84 : ℝ)) - 1) := by rw [spe_100]; ring
  have hW' : W ≤ T ^ (1 / 1000 + (-(10 : ℝ))) := by
    rw [Real.rpow_add adj_101, ← ha]; exact hW
  have evr_100 := absorb_constant_into_power (c := 2) hT (u := 2 / 1000 + (-(84 : ℝ)) - 1) (v := -(4 : ℝ)) (by norm_num) (by norm_num)
  have blm_100 := absorb_constant_into_power (c := 1) hT (u := 1 / 1000 + (-(10 : ℝ))) (v := -(4 : ℝ)) (by norm_num) (by norm_num)
  have := Real.rpow_nonneg adj_101.le (-(4 : ℝ))
  linarith

theorem weierstrass_bound_of_root_heights {T τ e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e)
    (hτ : τ ≤ (e / T) ^ 4) : τ ≤ T ^ (-(84 : ℝ)) := by
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 : e / T ≤ T ^ (-(21 : ℝ)) := by
    rw [div_le_iff₀ adj_101, ← Real.rpow_add_one adj_101.ne']
    convert he using 2
    norm_num
  have h2 := pow_le_pow_left₀ (div_nonneg he0.le adj_101.le) h1 4
  rw [← Real.rpow_natCast (T ^ _), ← Real.rpow_mul adj_101.le,
    show (-(21 : ℝ)) * ((4 : ℕ) : ℝ) = -(84 : ℝ) by norm_num] at h2
  linarith

theorem scaled_error_le_negative_power {T a τ e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e) (hτ : τ ≤ (e / T) ^ 4) (h_le_4907 : 0 < τ) :
    2 * a * (2 * a * (τ / T)) ≤ T ^ (-(84 : ℝ)) := by
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 := weierstrass_bound_of_root_heights hT he he0 hτ
  have e1 : 2 * a * (2 * a * (τ / T)) = (4 * T ^ (2 / 1000 - 1 : ℝ)) * τ := by
    rw [ha, Real.rpow_sub adj_101, Real.rpow_one, show (2 / 1000 : ℝ) = 1 / 1000 + 1 / 1000 by norm_num,
      Real.rpow_add adj_101]
    field_simp
    ring
  have b := absorb_constant_into_power (c := 4) hT (u := 2 / 1000 - 1) (v := 0) (by norm_num) (by norm_num)
  rw [Real.rpow_zero] at b
  rw [e1]
  calc 4 * T ^ (2 / 1000 - 1 : ℝ) * τ ≤ 1 * T ^ (-(84 : ℝ)) := mul_le_mul b h1 h_le_4907.le (by norm_num)
    _ = T ^ (-(84 : ℝ)) := one_mul _

theorem family_bound_smul_of_le {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) : nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hd m μ) bot_le
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem two_inv_sqrt_le_rpow {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (-(1 / 2 : ℝ)) + T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 4 := by
  have integral_polynomial_hypothesis_of_aux_conditions : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [integral_polynomial_hypothesis_of_aux_conditions]
  have evr_100 := absorb_constant_into_power (c := 8) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  linarith

theorem lex_error_le_negative_power {T a t h : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ)) (exc_101 : 0 ≤ t)
    (ht : t ≤ T ^ (-(84 : ℝ))) (log_height_linear_family : 0 ≤ h) (hh : h ≤ a) : int_to_lex_product t h ≤ 2 * T ^ (-(21 : ℝ)) := by
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  unfold int_to_lex_product
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq : (2 * T ^ (-(21 : ℝ))) ^ 2 = 4 * T ^ (-(42 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul adj_101.le]
    norm_num
  rw [hsq]
  have h1 : t ^ ((3 : ℝ) / 4) ≤ T ^ (-(63 : ℝ)) := by
    have := Real.rpow_le_rpow exc_101 ht (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul adj_101.le] at this
    norm_num at this ⊢
    exact this
  have h2 : t * h ≤ T ^ (-(84 : ℝ)) * a := mul_le_mul ht hh log_height_linear_family (Real.rpow_nonneg adj_101.le _)
  have h3 : T ^ (-(84 : ℝ)) * a = T ^ (-(84 : ℝ) + 1 / 1000) := by rw [ha, ← Real.rpow_add adj_101]
  have evr_100 := absorb_constant_into_power (c := 3) hT (u := -(63 : ℝ)) (v := -(42 : ℝ)) (by norm_num) (by norm_num)
  have blm_100 := absorb_constant_into_power (c := 1) hT (u := -(84 : ℝ) + 1 / 1000) (v := -(42 : ℝ)) (by norm_num) (by norm_num)
  rw [h3] at h2
  have := Real.rpow_nonneg adj_101.le (-(42 : ℝ))
  linarith

theorem three_errors_le_rpow_1 {T a x y z : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (hx : x ≤ T ^ (-(1 / 2 : ℝ))) (hy : y ≤ a * a * 3 / T) (hz : z ≤ 16 * a ^ 3 * T ^ (-(21 : ℝ))) :
    x + y + z ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 4 := by
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have integral_polynomial_hypothesis_of_aux_conditions : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [integral_polynomial_hypothesis_of_aux_conditions]
  have hy' : a * a * 3 / T = 3 * T ^ (2 / 1000 - 1 : ℝ) := by
    rw [ha, ← Real.rpow_add adj_101, Real.rpow_sub adj_101, Real.rpow_one]
    ring_nf
  have hz' : 16 * a ^ 3 * T ^ (-(21 : ℝ)) = 16 * T ^ (3 / 1000 - 21 : ℝ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le, mul_assoc, ← Real.rpow_add adj_101]
    norm_num
  have evr_100 := absorb_constant_into_power (c := 12) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  have blm_100 := absorb_constant_into_power (c := 36) hT (u := 2 / 1000 - 1) (v := -(1 / 243)) (by norm_num) (by norm_num)
  have def_100 := absorb_constant_into_power (c := 192) hT (u := 3 / 1000 - 21) (v := -(1 / 243)) (by norm_num) (by norm_num)
  rw [hy'] at hy
  rw [hz'] at hz
  linarith

end ExtendedRiemannHypothesis_1.Pair
