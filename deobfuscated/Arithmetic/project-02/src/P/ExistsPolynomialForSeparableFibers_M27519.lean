import P.IntegralFrameRootEstimate_M87253

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {k d : ℕ} {u : GaloisEquivariantPlaneData k d} {Δ : MvPolynomial (Fin 1) ℂ}

theorem dvd_of_local_norm_le_mul {Q D : ℂ[X]} (hD : D ≠ 0)
    (h : ∀ β : ℂ, ∃ M : ℝ, ∀ᶠ T in 𝓝[≠] β, ‖Q.eval T‖ ≤ M * ‖D.eval T‖) : D ∣ Q := by
  induction hn : D.natDegree generalizing D Q with
  | zero => exact (isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree hD, hn]; rfl)).dvd
  | succ n ih =>
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root D (by rw [degree_eq_natDegree hD, hn]; exact_mod_cast n.succ_ne_zero)
    have hQ : Q.IsRoot β := by
      obtain ⟨M, hM⟩ := h β
      have hle := le_of_tendsto_of_tendsto ((Q.continuous.norm.tendsto β).mono_left nhdsWithin_le_nhds)
        (((continuous_const.mul D.continuous.norm).tendsto β).mono_left nhdsWithin_le_nhds) hM
      rw [Pi.mul_apply, hβ.eq_zero, norm_zero, mul_zero] at hle
      exact norm_le_zero_iff.1 hle
    obtain ⟨D', rfl⟩ := dvd_iff_isRoot.2 hβ
    obtain ⟨Q', rfl⟩ := dvd_iff_isRoot.2 hQ
    have hD' := right_ne_zero_of_mul hD
    refine mul_dvd_mul_left _ (ih hD' (fun β' => ?_) ?_)
    · obtain ⟨M, hM⟩ := h β'
      refine ⟨M, ?_⟩
      filter_upwards [hM, nhdsNE_le_cofinite β' (eventually_cofinite_ne β)] with T h1 h2
      rw [eval_mul, eval_mul, norm_mul, norm_mul, mul_left_comm] at h1
      exact le_of_mul_le_mul_left h1 (norm_pos_iff.2 (by simpa [sub_eq_zero] using h2))
    · rw [natDegree_mul (X_sub_C_ne_zero β) hD', natDegree_X_sub_C] at hn
      omega

theorem plane_parametrization_condition.mul (hM : meromorphic_differential_condition) (hS : (exists_bounded_integer_arrays u Δ).radial_contraction_condition) {g h : ℂ × ℂ → ℂ} (hg : plane_parametrization_condition u Δ g)
    (hh : plane_parametrization_condition u Δ h) : plane_parametrization_condition u Δ (g * h) := by
  refine ⟨((hM 1 _ _ hS).2.1 g h hg.1 hh.1).2, fun β => ?_⟩
  obtain ⟨r, hr, M, h_le_8841⟩ := hg.2 β
  obtain ⟨r', hr', M', h_le_2099⟩ := hh.2 β
  refine ⟨min r r', lt_min hr hr', max M 0 * M', fun z hz => ?_⟩
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul ((h_le_8841 z ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩).trans (le_max_left _ _))
    (h_le_2099 z ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩) (norm_nonneg _) (le_max_right _ _)

theorem plane_parametrization_condition.pow (hM : meromorphic_differential_condition) (hS : (exists_bounded_integer_arrays u Δ).radial_contraction_condition) {h : ℂ × ℂ → ℂ} (hh : plane_parametrization_condition u Δ h)
    (n : ℕ) : plane_parametrization_condition u Δ (h ^ n) := by
  induction n with
  | zero =>
    exact ⟨(hM 1 _ _ hS).2.2.1 _ _ ((hM 1 _ _ hS).1 1) fun z _ => by simp,
      fun β => ⟨1, one_pos, 1, fun z _ => by simp⟩⟩
  | succ n ih => exact pow_succ h n ▸ ih.mul hM hS hh

theorem plane_parametrization_condition.exists_polynomial_for_separable_fibers (hM : meromorphic_differential_condition) (hS : (exists_bounded_integer_arrays u Δ).radial_contraction_condition) (hL : plane_polynomial_condition u Δ) (hk : 0 < k)
    (hn : ∀ T, (u.F T).Separable → (u.has_100 {T}).ncard = k) {h : ℂ × ℂ → ℂ} (hh : plane_parametrization_condition u Δ h) :
    ∃ q : ℂ[X], ∀ T, (u.F T).Separable → ∑ᶠ z ∈ u.has_100 {T}, h z = q.eval T := by
  obtain ⟨a, P, hP⟩ := (hM 1 _ _ hS).2.2.2.1 h hh.1
  let π : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] ℂ[X] := MvPolynomial.aeval fun _ => X
  have hπ : ∀ Q T, (π Q).eval T = MvPolynomial.eval (fun _ => T) Q := fun Q T => by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [π]
    | add p q hp hq => rw [map_add, eval_add, hp, hq, map_add]
    | mul_X p i hp => rw [map_mul, eval_mul, hp, map_mul]; simp [π]
  have hsep : ∀ T, (π Δ).eval T ≠ 0 ↔ (u.F T).Separable := fun T => by rw [hπ]; exact hL fun _ => T
  have hΔ : π Δ ≠ 0 := fun h0 => hS.1 (MvPolynomial.funext fun ξ => by
    rw [show ξ = fun _ => ξ 0 from funext fun i => by rw [Subsingleton.elim i 0], map_zero]
    exact (hπ Δ _).symm.trans (by rw [h0, eval_zero]))
  have hfin : ∀ T, (u.has_100 {T}).Finite := fun T => zero_locus_eq_singleton_fiber u Δ (fun _ => T) ▸ hS.2.2.2 fun _ => T
  have hcard : ∀ T, (u.F T).Separable → (hfin T).toFinset.card = k := fun T hT =>
    (ncard_eq_toFinset_card _ (hfin T)).symm.trans (hn T hT)
  have hsum : ∀ T, (u.F T).Separable →
      (π (-P.coeff (k - 1))).eval T = (π Δ ^ a).eval T * ∑ z ∈ (hfin T).toFinset, h z := fun T hT => by
    have is_unit_of_matrix_base_change : P.map (MvPolynomial.eval fun _ => T) =
        ∏ z ∈ (hfin T).toFinset, (X - C ((π Δ ^ a).eval T * h z)) := Polynomial.funext fun s => by
      rw [eval_map, hP _ ((hL fun _ => T).2 hT), zero_locus_eq_singleton_fiber, finprod_mem_eq_finite_toFinset_prod _ (hfin T),
        eval_prod, eval_pow, hπ]
      exact Finset.prod_congr rfl fun z _ => by rw [eval_sub, eval_X, eval_C]; rfl
    rw [hπ, map_neg, ← coeff_map, is_unit_of_matrix_base_change, Finset.mul_sum, ← congrArg (· - 1) (hcard T hT),
      prod_X_sub_C_coeff_card_pred _ _ (hk.trans_eq (hcard T hT).symm), neg_neg]
  obtain ⟨q, hq⟩ : π Δ ^ a ∣ π (-P.coeff (k - 1)) := dvd_of_local_norm_le_mul (pow_ne_zero a hΔ) fun β => by
    obtain ⟨r, hr, M, hb⟩ := hh.2 β
    refine ⟨k * M, ?_⟩
    filter_upwards [nhdsNE_le_cofinite β (eventually_eval_ne_zero_cofinite hΔ),
      nhdsWithin_le_nhds (ball_mem_nhds β hr)] with T h1 h2
    have hT := (hsep T).1 h1
    rw [hsum T hT, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
    rw [← Nat.cast_inj.2 (hcard T hT), ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun z hz => ?_
    have hz' := (hfin T).mem_toFinset.1 hz
    exact hb z ⟨(show z.1 = T from hz'.1) ▸ h2, hz'.2⟩
  refine ⟨q, fun T hT => ?_⟩
  have hT' := hsum T hT
  rw [hq, eval_mul] at hT'
  rw [finsum_mem_eq_finite_toFinset_sum _ (hfin T)]
  exact (mul_left_cancel₀ (by rw [eval_pow]; exact pow_ne_zero a ((hsep T).2 hT)) hT').symm

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
