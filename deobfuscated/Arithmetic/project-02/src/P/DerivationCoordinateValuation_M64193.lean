import P.LaurentSeriesSmulEqMul_M45309
import P.AevalPderivPolynomialAeval_M24923

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace real_differential_condition_holds

def exists_bounded_integral_polynomial (R : ℝ) : Set ℂ := ball (0 : ℂ) (R + 1) \ closedBall 0 R

lemma measurable_integration_region (R : ℝ) : MeasurableSet (exists_bounded_integral_polynomial R) :=
  measurableSet_ball.diff measurableSet_closedBall

lemma volume_bounded_polynomials_lt_top (R : ℝ) : volume (exists_bounded_integral_polynomial R) < ⊤ :=
  (measure_mono sdiff_subset).trans_lt measure_ball_lt_top

lemma volume_region_pos (R : ℝ) (hR : 0 ≤ R) : 0 < volume (exists_bounded_integral_polynomial R) := by
  refine (isOpen_ball.sdiff isClosed_closedBall).measure_pos (μ := volume) ?_
  refine ⟨((R + 1 / 2 : ℝ) : ℂ), ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

lemma integral_positive_power_eq_zero (R : ℝ) (i : ℕ) (hi : 0 < i) : ∫ T in exists_bounded_integral_polynomial R, T ^ i = 0 := by
  set L : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp (Real.pi / i)) with h_loc_21268
  have h_loc_17558 : ((Circle.exp (Real.pi / i) : Circle) : ℂ) ^ i = -1 := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    have : (i : ℂ) * (↑(Real.pi / i) * Complex.I) = Real.pi * Complex.I := by
      have : (i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
      push_cast; field_simp
    rw [this, Complex.exp_pi_mul_I]
  have hL : MeasurePreserving L volume volume := L.measurePreserving
  have hpre : L ⁻¹' exists_bounded_integral_polynomial R = exists_bounded_integral_polynomial R := by
    ext T
    simp only [exists_bounded_integral_polynomial, mem_preimage, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
      L.norm_map]
  have := hL.setIntegral_preimage_emb L.toHomeomorph.measurableEmbedding (fun T => T ^ i) (exists_bounded_integral_polynomial R)
  rw [hpre] at this
  simp only [h_loc_21268, rotation_apply, mul_pow, h_loc_17558] at this
  rw [integral_const_mul] at this
  linear_combination (-1 / 2 : ℂ) * this

lemma integral_eval_eq_volume_mul_constant (R : ℝ) (Q : ℂ[X]) :
    ∫ T in exists_bounded_integral_polynomial R, Q.eval T = (volume (exists_bounded_integral_polynomial R)).toReal * Q.coeff 0 := by
  have hint : ∀ i, IntegrableOn (fun T : ℂ => Q.coeff i * T ^ i) (exists_bounded_integral_polynomial R) := fun i =>
    (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 (R + 1))
      (by fun_prop)).mono_set (sdiff_subset.trans ball_subset_closedBall)
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  rw [Finset.sum_eq_single 0]
  · simp [measureReal_def]
  · intro i _ hi; rw [integral_const_mul, integral_positive_power_eq_zero R i (Nat.pos_of_ne_zero hi), mul_zero]
  · intro h; simp at h

lemma leading_minor_det_eq_one {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : H.PosDef) (K : ℝ) (hK : 0 < K)
    (h : ∀ c : Fin g → ℂ, ∑ b, ‖c b‖ ^ 2 ≤ K * (star c ⬝ᵥ H.mulVec c).re) :
    K⁻¹ ^ g ≤ H.det.re := by
  have hh := hH.1
  have twisted_real_part_cosine_bound : H.det.re = ∏ i, hh.eigenvalues i := by
    rw [hh.det_eq_prod_eigenvalues]
    rw [← RCLike.ofReal_prod]; rfl
  rw [twisted_real_part_cosine_bound]
  calc K⁻¹ ^ g = ∏ _i : Fin g, K⁻¹ := by simp
    _ ≤ ∏ i, hh.eigenvalues i := ?_
  gcongr with i
  have wed_100 := h (hh.eigenvectorBasis i)
  have he := hh.eigenvalues_eq i
  have hn : ∑ b, ‖(hh.eigenvectorBasis i) b‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hh.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [hn] at wed_100
  simp only [RCLike.re_to_complex] at he
  rw [← he] at wed_100
  rw [inv_le_iff_one_le_mul₀' hK]; linarith

end real_differential_condition_holds

namespace real_differential_condition_holds

lemma order_and_leading_coeff_of_coeffs {k : ℕ} {y : ℂ⸨X⸩} (h : laurent_series_condition k y) : y.order = -(k : ℤ) := by
  have hy : y ≠ 0 := by
    intro h0; have := h.1; rw [h0] at this; simp at this
  apply le_antisymm
  · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [h.1]; exact one_ne_zero)
  · by_contra hlt
    push Not at hlt
    have h1 := h.2 _ hlt
    rw [← HahnSeries.leadingCoeff_eq] at h1
    exact HahnSeries.leadingCoeff_ne_zero.mpr hy h1

lemma order_nonneg_of_mem_adjoin {z : ℂ⸨X⸩} (hz : z ≠ 0) (h : ∀ n < 0, z.coeff n = 0) : 0 ≤ z.order := by
  by_contra hlt
  push Not at hlt
  have h1 := h _ hlt
  rw [← HahnSeries.leadingCoeff_eq] at h1
  exact HahnSeries.leadingCoeff_ne_zero.mpr hz h1

lemma coeff_neg_eq_zero_of_product {k : ℕ} {φ z : ℂ⸨X⸩} (hφ : laurent_series_condition k φ)
    (h : ∀ n < -(k : ℤ), (z * φ).coeff n = 0) : ∀ n < 0, z.coeff n = 0 := by
  intro n hn
  by_contra hz
  have h_loc_8439 : z ≠ 0 := by rintro rfl; simp at hz
  have ho : z.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hz
  have hm := HahnSeries.coeff_mul_order_add_order z φ
  rw [order_and_leading_coeff_of_coeffs hφ] at hm
  rw [h _ (by omega)] at hm
  have hφ1 : φ.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, order_and_leading_coeff_of_coeffs hφ, hφ.1]
  rw [hφ1, mul_one] at hm
  exact HahnSeries.leadingCoeff_ne_zero.mpr h_loc_8439 hm.symm

lemma residue_mul_eq_zero {u ω : ℂ⸨X⸩} (hu : ∀ n < 0, u.coeff n = 0) (hω : ∀ n < 0, ω.coeff n = 0) :
    (u * ω).coeff (-1) = 0 := by
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases h_loc_968 : ω = 0
  · simp [h_loc_968]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hu0 h_loc_968]
  have := order_nonneg_of_mem_adjoin hu0 hu
  have := order_nonneg_of_mem_adjoin h_loc_968 hω
  omega

lemma residue_div_eq_shifted_coeff {k : ℕ} (n : ℤ) {φ y ω : ℂ⸨X⸩} (hφ : laurent_series_condition k φ) (hω : ∀ m < 0, ω.coeff m = 0)
    (hy : ∀ m < -(k : ℤ), (y - φ * HahnSeries.single (-n) 1).coeff m = 0) :
    (y * ω / φ).coeff (-1) = ω.coeff (n - 1) := by
  have h_le_170 : φ ≠ 0 := by
    intro h0; have := hφ.1; rw [h0] at this; simp at this
  set δ := y - φ * HahnSeries.single (-n) 1 with hδ
  have hsplit : y * ω / φ = HahnSeries.single (-n) 1 * ω + (δ / φ) * ω := by
    rw [hδ]; field_simp; ring
  have hq : ∀ m < 0, (δ / φ).coeff m = 0 := by
    apply coeff_neg_eq_zero_of_product hφ
    rw [div_mul_cancel₀ _ h_le_170]; exact hy
  rw [hsplit, HahnSeries.coeff_add, residue_mul_eq_zero hq hω, add_zero]
  have := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := ω) (a := n - 1) (b := -n)
  rw [show n - 1 + -n = -1 by ring, one_mul] at this
  exact this

def map_cell_measure {R : Type} [CommRing R] (ρ : R →+* ℂ) : R⸨X⸩ →+* ℂ⸨X⸩ where
  toFun y := y.map ρ
  map_one' := by
    ext n
    simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (ρ : R →ₙ+* ℂ)
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

lemma map_laurent_series_eq {R : Type} [CommRing R] (ρ : R →+* ℂ) (y : R⸨X⸩) : map_cell_measure ρ y = y.map ρ := rfl

lemma map_bivariate_aeval {R : Type} [CommRing R] (ρ : R →+* ℂ) (P : R[X]) (φ : R⸨X⸩) :
    map_cell_measure ρ (aeval φ P) = aeval (map_cell_measure ρ φ) (P.map ρ) := by
  rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
  congr 1
  ext a n
  simp only [RingHom.comp_apply, algebra_map_eq_single_zero_3, map_laurent_series_eq]
  show ρ ((HahnSeries.single (0 : ℤ) a).coeff n) = _
  rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

def derivation_coordinate_valuation (P : Type) : Subalgebra ℂ (P → ℂ) where
  carrier := {h | ∃ M, ∀ p, ‖h p‖ ≤ M}
  mul_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M * N, fun p => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hM p) (hN p) (norm_nonneg _) ((norm_nonneg _).trans (hM p))
  add_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, fun p => (norm_add_le _ _).trans (add_le_add (hM p) (hN p))⟩
  algebraMap_mem' c := ⟨‖c‖, fun p => le_of_eq (by simp)⟩

abbrev ev {P : Type} (p : P) : derivation_coordinate_valuation P →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) p).comp (derivation_coordinate_valuation P).val.toRingHom

lemma ev_apply_eq_ev_proj {P : Type} (p : P) (h : derivation_coordinate_valuation P) : ev p h = (h : P → ℂ) p := rfl

lemma modular_discriminant_norm_bound_1 {P : Type} (Q : (derivation_coordinate_valuation P)[X]) (R : ℝ) :
    ∃ M, ∀ p (T : ℂ), ‖T‖ ≤ R → ‖Q.eval₂ (ev p) T‖ ≤ M := by
  have hc : ∀ i, ∃ M, ∀ p, ‖((Q.coeff i : derivation_coordinate_valuation P) : P → ℂ) p‖ ≤ M := fun i => (Q.coeff i).2
  choose M hM using hc
  refine ⟨∑ i ∈ Finset.range (Q.natDegree + 1), |M i| * |R| ^ i, fun p T hT => ?_⟩
  rw [eval₂_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow, ev_apply_eq_ev_proj]
  exact mul_le_mul ((hM i p).trans (le_abs_self _))
    (pow_le_pow_left₀ (norm_nonneg _) (hT.trans (le_abs_self _)) i) (by positivity) (abs_nonneg _)

lemma exists_uniform_monic_lower_bound {P : Type} (χ : (derivation_coordinate_valuation P)[X]) (hχ : χ.Monic) :
    ∃ R ≥ (1 : ℝ), ∀ p (T : ℂ), R ≤ ‖T‖ → 1 ≤ ‖χ.eval₂ (ev p) T‖ := by
  have hc : ∀ i, ∃ M, ∀ p, ‖((χ.coeff i : derivation_coordinate_valuation P) : P → ℂ) p‖ ≤ M := fun i => (χ.coeff i).2
  choose M hM using hc
  set n := χ.natDegree
  set M' := ∑ i ∈ Finset.range n, |M i|
  have hM' : 0 ≤ M' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M' + 1, by linarith, fun p T hT => ?_⟩
  have pol_110 : 1 ≤ ‖T‖ := by linarith
  have hsum : ‖∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ ≤ M' * ‖T‖ ^ (n - 1) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, norm_pow, ev_apply_eq_ev_proj]
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
    exact mul_le_mul ((hM i p).trans (le_abs_self _)) (pow_le_pow_right₀ pol_110 hi')
      (by positivity) (abs_nonneg _)
  have heval : χ.eval₂ (ev p) T = T ^ n + ∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i := by
    conv_lhs => rw [hχ.as_sum]
    simp [eval₂_finsetSum, n]
  rw [heval]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  have ten_101 : ‖T‖ ^ n = ‖T‖ * ‖T‖ ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h1 : 1 ≤ ‖T‖ ^ (n - 1) := one_le_pow₀ pol_110
  have h2 : ‖T ^ n‖ - ‖∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ ≤
      ‖T ^ n + ∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ := by
    have := norm_sub_norm_le (T ^ n) (-(∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i))
    rwa [norm_neg, sub_neg_eq_add] at this
  rw [norm_pow, ten_101] at h2
  nlinarith

end real_differential_condition_holds

namespace real_differential_condition_holds

lemma young_mul_le (u h ε : ℝ) (hε : 0 < ε) : u * h ≤ u ^ 2 * ε / 2 + h ^ 2 / (2 * ε) := by
  have h0 : 0 ≤ (u * ε - h) ^ 2 / (2 * ε) := by positivity
  have e : (u * ε - h) ^ 2 / (2 * ε) = u ^ 2 * ε / 2 + h ^ 2 / (2 * ε) - u * h := by
    field_simp; ring
  linarith

lemma sq_le_of_forall_epsilon {q α β : ℝ} (hq : 0 ≤ q) (hα : 0 < α) (hβ : 0 ≤ β)
    (h : ∀ ε > 0, q ≤ α * ε + β / ε) : q ^ 2 ≤ 4 * α * β := by
  rcases hq.eq_or_lt with h0 | hpos
  · rw [← h0]; nlinarith
  have h1 := h (q / (2 * α)) (by positivity)
  have e1 : β / (q / (2 * α)) = 2 * α * β / q := by field_simp
  have e2 : α * (q / (2 * α)) = q / 2 := by field_simp
  rw [e1, e2] at h1
  have h3 : q / 2 ≤ 2 * α * β / q := by linarith
  rw [le_div_iff₀ hpos] at h3
  nlinarith

lemma polynomial_fiber_growth_bound {A : Subalgebra ℂ ℂ⸨X⸩} (φ a y : A) (D Q : ℂ[X]) (k : ℕ) (B R : ℝ)
    (hR : 0 ≤ R) (hD : D ≠ 0) (hB0 : 0 < B) (hk : 0 < k)
    (hQ : ∀ᶠ T in cofinite, ∑ᶠ x ∈ homogeneous_system_of_integral_extension φ T, x y * x a = D.eval T * Q.eval T)
    (hfin : ∀ᶠ T in cofinite, (homogeneous_system_of_integral_extension φ T).Finite ∧ (homogeneous_system_of_integral_extension φ T).ncard ≤ k)
    (hB : ∀ T ∈ exists_bounded_integral_polynomial R, ∀ x ∈ homogeneous_system_of_integral_extension φ T, ‖x y‖ ≤ B) (hE : lattice_weight_sum φ a D ≠ ⊤) :
    ‖Q.coeff 0‖ ^ 2 * (volume (exists_bounded_integral_polynomial R)).toReal ≤ k * B ^ 2 * (lattice_weight_sum φ a D).toReal := by
  set V := (volume (exists_bounded_integral_polynomial R)).toReal with hV
  have h_lt_887 : 0 < V := ENNReal.toReal_pos (volume_region_pos R hR).ne' (volume_bounded_polynomials_lt_top R).ne
  set E := (lattice_weight_sum φ a D).toReal with h_loc_18443
  have h_loc_1940 : 0 ≤ E := ENNReal.toReal_nonneg
  set G : ℂ → ℝ≥0∞ := fun T => ∑' x : homogeneous_system_of_integral_extension φ T, ‖x.1 a / D.eval T‖ₑ ^ 2 with hG
  have h_loc_17643 : lattice_weight_sum φ a D = ∫⁻ T, G T := rfl
  have hD' : ∀ᶠ T in cofinite, D.eval T ≠ 0 := by
    rw [Filter.eventually_cofinite]
    exact (Polynomial.finite_setOfPred_isRoot hD).subset (fun T hT => by simpa using hT)
  have hlo_168 := hD'.and (hQ.and hfin)
  rw [Filter.eventually_cofinite] at hlo_168
  have hae : ∀ᵐ T ∂volume, D.eval T ≠ 0 ∧
      (∑ᶠ x ∈ homogeneous_system_of_integral_extension φ T, x y * x a = D.eval T * Q.eval T) ∧
      ((homogeneous_system_of_integral_extension φ T).Finite ∧ (homogeneous_system_of_integral_extension φ T).ncard ≤ k) := by
    rw [ae_iff]; exact hlo_168.measure_zero _
  have hlo_102 : ∀ ε > 0, ‖Q.coeff 0‖ ≤ (k * B ^ 2 / 2) * ε + (E / (2 * V)) / ε := by
    intro ε hε
    set c1 := k * B ^ 2 * ε / 2 with hc1
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ᵐ T ∂(volume.restrict (exists_bounded_integral_polynomial R)), ENNReal.ofReal ‖Q.eval T‖ ≤
        ENNReal.ofReal c1 + ENNReal.ofReal (1 / (2 * ε)) * G T := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem (measurable_integration_region R)] with
        T ⟨h_loc_10976, h_loc_21966, hf, hk'⟩ h_arg_10618
      set Fs := hf.toFinset with hFs
      have h_loc_5913 : G T = ∑ x ∈ Fs, ‖x a / D.eval T‖ₑ ^ 2 := by
        simp only [hG]
        rw [tsum_subtype (homogeneous_system_of_integral_extension φ T) (fun x => ‖x a / D.eval T‖ₑ ^ 2)]
        rw [tsum_eq_sum (s := Fs) (fun x hx => Set.indicator_of_notMem (by simpa [hFs] using hx) _)]
        exact Finset.sum_congr rfl (fun x hx => Set.indicator_of_mem (by simpa [hFs] using hx) _)
      have hQe : Q.eval T = ∑ x ∈ Fs, x y * (x a / D.eval T) := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hf] at h_loc_21966
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, h_loc_21966]
        field_simp
      have hcard : (Fs.card : ℝ) ≤ k := by
        rw [hFs, ← Set.ncard_eq_toFinset_card _ hf]; exact_mod_cast hk'
      have h_loc_17422 : ‖Q.eval T‖ ≤ c1 + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
        rw [hQe]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ x ∈ Fs, ‖x y * (x a / D.eval T)‖
            ≤ ∑ x ∈ Fs, (B ^ 2 * ε / 2 + ‖x a / D.eval T‖ ^ 2 / (2 * ε)) := by
              refine Finset.sum_le_sum fun x hx => ?_
              rw [norm_mul]
              have hxp : x ∈ homogeneous_system_of_integral_extension φ T := by simpa [hFs] using hx
              calc ‖x y‖ * ‖x a / D.eval T‖ ≤ B * ‖x a / D.eval T‖ :=
                    mul_le_mul_of_nonneg_right (hB T h_arg_10618 x hxp) (norm_nonneg _)
                _ ≤ _ := young_mul_le _ _ _ hε
          _ = Fs.card * (B ^ 2 * ε / 2) + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun x _ => ?_
              ring
          _ ≤ c1 + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
              rw [hc1]
              have : (Fs.card : ℝ) * (B ^ 2 * ε / 2) ≤ k * (B ^ 2 * ε / 2) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
              linarith
      rw [h_loc_5913]
      refine (ENNReal.ofReal_le_ofReal h_loc_17422).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hint : ∫⁻ T in exists_bounded_integral_polynomial R, ENNReal.ofReal ‖Q.eval T‖ ≤
        ENNReal.ofReal c1 * volume (exists_bounded_integral_polynomial R) + ENNReal.ofReal (1 / (2 * ε)) * lattice_weight_sum φ a D := by
      calc _ ≤ ∫⁻ T in exists_bounded_integral_polynomial R, (ENNReal.ofReal c1 + ENNReal.ofReal (1 / (2 * ε)) * G T) :=
            lintegral_mono_ae exists_ad_nilpotent_eigenvector_of_row_pairings
        _ = ENNReal.ofReal c1 * volume (exists_bounded_integral_polynomial R) +
              ENNReal.ofReal (1 / (2 * ε)) * ∫⁻ T in exists_bounded_integral_polynomial R, G T := by
            rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := by
            rw [h_loc_17643]
            exact add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le)
    have hfinite : ENNReal.ofReal c1 * volume (exists_bounded_integral_polynomial R) + ENNReal.ofReal (1 / (2 * ε)) * lattice_weight_sum φ a D
        ≠ ⊤ := by
      apply ENNReal.add_ne_top.mpr
      exact ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_bounded_polynomials_lt_top R).ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE⟩
    have h3 := ENNReal.toReal_mono hfinite hint
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_bounded_polynomials_lt_top R).ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h3
    have h1 : ‖Q.coeff 0‖ * V = ‖∫ T in exists_bounded_integral_polynomial R, Q.eval T‖ := by
      rw [integral_eval_eq_volume_mul_constant, norm_mul, Complex.norm_real, Real.norm_of_nonneg h_lt_887.le]; ring
    have h2 := norm_integral_le_lintegral_norm (μ := volume.restrict (exists_bounded_integral_polynomial R)) (fun T => Q.eval T)
    rw [← h1] at h2
    have h4 : ‖Q.coeff 0‖ * V ≤ c1 * V + 1 / (2 * ε) * E := by
      rw [← hV, ← h_loc_18443] at h3; linarith
    have h5 : ‖Q.coeff 0‖ ≤ c1 + (1 / (2 * ε) * E) / V := by
      rw [← sub_nonneg]
      have : c1 + (1 / (2 * ε) * E) / V - ‖Q.coeff 0‖ =
          (c1 * V + 1 / (2 * ε) * E - ‖Q.coeff 0‖ * V) / V := by field_simp
      rw [this]; apply div_nonneg (by linarith) h_lt_887.le
    have e : c1 + (1 / (2 * ε) * E) / V = (k * B ^ 2 / 2) * ε + (E / (2 * V)) / ε := by
      rw [hc1]; field_simp
    linarith
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  have := sq_le_of_forall_epsilon (norm_nonneg _) (by positivity) (by positivity) hlo_102
  have e : 4 * (k * B ^ 2 / 2) * (E / (2 * V)) = k * B ^ 2 * E / V := by field_simp; ring
  rw [e, le_div_iff₀ h_lt_887] at this
  linarith

end real_differential_condition_holds

namespace real_differential_condition_holds

lemma laurent_condition_of_two_genus_le (intermediate_field_matrix_2 : ArithmeticProducts.Bou_101) {R : Type} [CommRing R] {g : ℕ} (C : FixedPairDecomposition R g)
    (hC : C.theta_value_entry_nonvanishing) (j : ℕ) (hj : 2 * g ≤ j) : laurent_series_condition j (C.f j) := by
  have weight_difference_bound : j ∉ C.card_mul_error_le := fun h => by have := (hC.range j h).2; omega
  refine ⟨?_, fun n hn => (intermediate_field_matrix_2 g R C hC).2.2.1 j n hn (by push_cast; omega)⟩
  simpa using hC.exists_optimal_coeff_minor j weight_difference_bound j weight_difference_bound

lemma basis_mem_ring {R : Type} [CommRing R] {g : ℕ} (C : FixedPairDecomposition R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

def lift {g : ℕ} (C : FixedPairDecomposition ℂ g) (n : ℕ) : C.ring :=
  ∑ i ∈ Finset.range (n + 1),
    algebraMap ℂ C.ring (C.c (2 * g) ((n - i : ℕ) : ℤ)) * ⟨C.f (2 * g + i), basis_mem_ring C _⟩

lemma lift_fst_eq_sum {g : ℕ} (C : FixedPairDecomposition ℂ g) (n : ℕ) : (lift C n).1 =
    ∑ i ∈ Finset.range (n + 1), C.c (2 * g) ((n - i : ℕ) : ℤ) • C.f (2 * g + i) := by
  unfold lift
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [laurent_series_smul_eq_mul]

lemma lift_principal_part (intermediate_field_matrix_2 : ArithmeticProducts.Bou_101) {g : ℕ} (C : FixedPairDecomposition ℂ g) (hC : C.theta_value_entry_nonvanishing) (n : ℕ) :
    ∀ m < -((2 * g : ℕ) : ℤ),
      ((lift C n).1 - C.f (2 * g) * HahnSeries.single (-(n : ℤ)) 1).coeff m = 0 := by
  intro m hm
  have h3 := (intermediate_field_matrix_2 g ℂ C hC).2.2.1
  have h_monic_17 := laurent_condition_of_two_genus_le intermediate_field_matrix_2 C hC (2 * g) le_rfl
  have hng : ∀ j, 2 * g ≤ j → j ∉ C.card_mul_error_le := fun j hj h => by have := (hC.range j h).2; omega
  rw [lift_fst_eq_sum, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  have hmul : (C.f (2 * g) * HahnSeries.single (-(n : ℤ)) 1).coeff m =
      (C.f (2 * g)).coeff (m + n) := by
    have := HahnSeries.coeff_mul_single_add (x := C.f (2 * g)) (r := (1 : ℂ)) (a := m + n)
      (b := -(n : ℤ))
    rw [show m + n + -(n : ℤ) = m by ring, mul_one] at this
    exact this
  rw [hmul]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases hei_109 : m < -((2 * g + n : ℕ) : ℤ)
  · rw [Finset.sum_eq_zero, h_monic_17.2 _ (by push_cast at hei_109 ⊢; omega)]
    · simp
    intro i hi
    have := Finset.mem_range.mp hi
    rw [h3 (2 * g + i) m (by push_cast at hei_109 ⊢; omega) (by push_cast at hm ⊢; omega), mul_zero]
  · push Not at hei_109
    set i0 := (-m - 2 * g).toNat with mul_vec_mem_kernel
    have h_loc_20685 : m = -((2 * g + i0 : ℕ) : ℤ) := by push_cast at hm hei_109 ⊢; omega
    have h_le_5119 : i0 ≤ n := by push_cast at hm hei_109 ⊢; omega
    rw [Finset.sum_eq_single i0]
    · rw [h_loc_20685, hC.exists_optimal_coeff_minor _ (hng _ (by omega)) _ (hng _ (by omega)),
        ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one,
        FixedPairDecomposition.c]
      rw [sub_eq_zero]
      congr 1
      push_cast [Nat.cast_sub h_le_5119]
      ring
    · intro i _ eva_108
      rw [h_loc_20685, hC.exists_optimal_coeff_minor _ (hng _ (by omega)) _ (hng _ (by omega)), if_neg (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end real_differential_condition_holds

namespace real_differential_condition_holds

lemma hermitian_form_re_nonneg {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : H.PosDef) (c : Fin g → ℂ) :
    0 ≤ (star c ⬝ᵥ H.mulVec c).re := by
  have := hH.posSemidef.dotProduct_mulVec_nonneg c
  exact (by simpa using (Complex.le_def.mp this).1)

set_option maxHeartbeats 800000 in
theorem prime_specialization_of_uniformizer : det_re_bound_of_differential_exactness := by
  intro _hL hE hF h_loc_14607 g C hg extended_function_family
  obtain ⟨r, hr, hdiff, com_102⟩ := extended_function_family
  have matrix_comparison_of_local_data : 0 < 2 * g := by omega
  have : Nonempty (Fin (2 * g)) := ⟨⟨0, matrix_comparison_of_local_data⟩⟩
  have intermediate_field_matrix_2 := hE.bounded_height_interpolation
  set P : Set ℂ := closedBall (0 : ℂ) (r / 2) with h_loc_20177
  have h_loc_25066 : ∀ p : P, (p : ℂ) ∈ ball (0 : ℂ) r :=
    fun p => closedBall_subset_ball (by linarith) p.2
  have : Nonempty P := ⟨⟨0, mem_closedBall_self (by linarith)⟩⟩
  have hcb : ∀ j (w : ℤ), (fun p : P => (C p).c j w) ∈ real_differential_condition_holds.derivation_coordinate_valuation P := by
    intro j w
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn
      ((hdiff j w).continuousOn.mono (closedBall_subset_ball (by linarith)))
    exact ⟨M, fun p => hM p p.2⟩
  have coordinate_pair_polynomial_1 : ∀ p : P, (C p).theta_value_entry_nonvanishing ∧ (C p).card_mul_error_le = (C 0).card_mul_error_le :=
    fun p => ⟨(com_102 p (h_loc_25066 p)).2, (com_102 p (h_loc_25066 p)).1⟩
  obtain ⟨C₀, h_loc_21256, hC₀⟩ := hE.family g P (real_differential_condition_holds.derivation_coordinate_valuation P) (C 0).card_mul_error_le (fun p => C p) coordinate_pair_polynomial_1 hcb
  have hf : ∀ (p : P) j, (C p).f j = real_differential_condition_holds.map_cell_measure (real_differential_condition_holds.ev p) (C₀.f j) :=
    fun p j => by rw [← hC₀ p]; rfl
  obtain ⟨χ, hχ, hq, -⟩ := hE.lattice g (2 * g) _ C₀ (C₀.f (2 * g)) h_loc_21256 matrix_comparison_of_local_data
    (real_differential_condition_holds.basis_mem_ring C₀ _) (real_differential_condition_holds.laurent_condition_of_two_genus_le intermediate_field_matrix_2 C₀ h_loc_21256 _ le_rfl)
  have rat_norm_inv_two_le_one : ∀ a0 a1 : Fin (2 * g), ∃ q : Fin (2 * g) → (real_differential_condition_holds.derivation_coordinate_valuation P)[X],
      aeval (C₀.f (2 * g)) χ * (C₀.f (2 * g + a0) * C₀.f (2 * g + a1)) =
        ∑ a, aeval (C₀.f (2 * g)) (q a) * C₀.f (2 * g + a) :=
    fun a0 a1 => hq _ (Subalgebra.mul_mem _ (real_differential_condition_holds.basis_mem_ring C₀ _)
      (real_differential_condition_holds.basis_mem_ring C₀ _))
  choose q rat_norm_inv_two_le_one using rat_norm_inv_two_le_one
  obtain ⟨R, hR1, h_arg_3095⟩ := real_differential_condition_holds.exists_uniform_monic_lower_bound χ hχ
  have hqb : ∀ a0 a1 a, ∃ M, ∀ (p : P) (T : ℂ), ‖T‖ ≤ R + 1 →
      ‖(q a0 a1 a).eval₂ (real_differential_condition_holds.ev p) T‖ ≤ M :=
    fun a0 a1 a => real_differential_condition_holds.modular_discriminant_norm_bound_1 _ _
  choose Mq hMq using hqb
  set scalar_extension_property := ∑ a0, ∑ a1, ∑ a, |Mq a0 a1 a| with h_loc_2104
  have h_le_6603 : 0 ≤ scalar_extension_property := by positivity
  have hsub : ∀ a0 a1, ∑ a, |Mq a0 a1 a| ≤ scalar_extension_property := by
    intro a0 a1
    calc ∑ a, |Mq a0 a1 a| ≤ ∑ h_le_2793, ∑ a, |Mq a0 h_le_2793 a| :=
          Finset.single_le_sum (f := fun h_le_2793 => ∑ a, |Mq a0 h_le_2793 a|)
            (fun _ _ => by positivity) (Finset.mem_univ a1)
      _ ≤ scalar_extension_property := Finset.single_le_sum (f := fun h_ne_zero_369 => ∑ h_le_2793, ∑ a, |Mq h_ne_zero_369 h_le_2793 a|)
            (fun _ _ => by positivity) (Finset.mem_univ a0)
  have exists_root_action_scalar : ∀ (p : P) (x : (C p).ring →ₐ[ℂ] ℂ) (T : ℂ), T ∈ real_differential_condition_holds.exists_bounded_integral_polynomial R →
      x ⟨(C p).f (2 * g), real_differential_condition_holds.basis_mem_ring _ _⟩ = T → ∀ a : Fin (2 * g),
        ‖x ⟨(C p).f (2 * g + a), real_differential_condition_holds.basis_mem_ring _ _⟩‖ ≤ scalar_extension_property := by
    intro p x T hT h_loc_6446
    set v : Fin (2 * g) → ℂ := fun a => x ⟨(C p).f (2 * g + a), real_differential_condition_holds.basis_mem_ring _ _⟩
      with wed_100
    have hrel : ∀ a0 a1, χ.eval₂ (real_differential_condition_holds.ev p) T * (v a0 * v a1) =
        ∑ a, (q a0 a1 a).eval₂ (real_differential_condition_holds.ev p) T * v a := by
      intro a0 a1
      have h := congrArg (real_differential_condition_holds.map_cell_measure (real_differential_condition_holds.ev p)) (rat_norm_inv_two_le_one a0 a1)
      simp only [map_mul, map_sum, real_differential_condition_holds.map_bivariate_aeval, ← hf] at h
      have hA : aeval (⟨(C p).f (2 * g), real_differential_condition_holds.basis_mem_ring _ _⟩ : (C p).ring)
            (χ.map (real_differential_condition_holds.ev p)) *
          ((⟨(C p).f (2 * g + a0), real_differential_condition_holds.basis_mem_ring _ _⟩ : (C p).ring) *
            ⟨(C p).f (2 * g + a1), real_differential_condition_holds.basis_mem_ring _ _⟩) =
          ∑ a, aeval (⟨(C p).f (2 * g), real_differential_condition_holds.basis_mem_ring _ _⟩ : (C p).ring)
            ((q a0 a1 a).map (real_differential_condition_holds.ev p)) *
            ⟨(C p).f (2 * g + a), real_differential_condition_holds.basis_mem_ring _ _⟩ := by
        apply Subtype.ext
        push_cast [aeval_subalgebra_coe]
        exact h
      have hx := congrArg x hA
      simp only [map_mul, map_sum, ← aeval_algHom_apply, h_loc_6446] at hx
      simpa [coe_aeval_eq_eval, eval_map, wed_100] using hx
    obtain ⟨am, ham⟩ := Finite.exists_max (fun a => ‖v a‖)
    have height_cons_one_le_sum : v ⟨0, matrix_comparison_of_local_data⟩ = T := by simp [wed_100, h_loc_6446]
    have hle_123 : R < ‖T‖ ∧ ‖T‖ < R + 1 := by
      simp only [real_differential_condition_holds.exists_bounded_integral_polynomial, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
        not_le] at hT
      exact ⟨hT.2, hT.1⟩
    have hvm : 0 < ‖v am‖ := lt_of_lt_of_le (by rw [height_cons_one_le_sum]; linarith) (ham ⟨0, matrix_comparison_of_local_data⟩)
    intro a0
    have h1 : 1 ≤ ‖χ.eval₂ (real_differential_condition_holds.ev p) T‖ := h_arg_3095 p T hle_123.1.le
    have h2 : ‖χ.eval₂ (real_differential_condition_holds.ev p) T‖ * ‖v a0‖ * ‖v am‖ ≤ scalar_extension_property * ‖v am‖ := by
      have := congrArg norm (hrel a0 am)
      rw [norm_mul, norm_mul, ← mul_assoc] at this
      rw [this]
      calc ‖∑ a, (q a0 am a).eval₂ (real_differential_condition_holds.ev p) T * v a‖
          ≤ ∑ a, ‖(q a0 am a).eval₂ (real_differential_condition_holds.ev p) T‖ * ‖v a‖ := by
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            simp only [norm_mul]
        _ ≤ ∑ a, |Mq a0 am a| * ‖v am‖ := Finset.sum_le_sum fun a _ =>
            mul_le_mul ((hMq a0 am a p T hle_123.2.le).trans (le_abs_self _)) (ham a) (norm_nonneg _)
              (abs_nonneg _)
        _ = (∑ a, |Mq a0 am a|) * ‖v am‖ := by rw [Finset.sum_mul]
        _ ≤ scalar_extension_property * ‖v am‖ := mul_le_mul_of_nonneg_right (hsub a0 am) (norm_nonneg _)
    have h3 : ‖χ.eval₂ (real_differential_condition_holds.ev p) T‖ * ‖v a0‖ ≤ scalar_extension_property := le_of_mul_le_mul_right h2 hvm
    calc ‖v a0‖ ≤ ‖χ.eval₂ (real_differential_condition_holds.ev p) T‖ * ‖v a0‖ :=
          le_mul_of_one_le_left (norm_nonneg _) h1
      _ ≤ scalar_extension_property := h3
  have h_loc_8932 : ∀ w : ℕ, ∃ M, ∀ p : P, ‖(C p).c (2 * g) (w : ℤ)‖ ≤ M := fun w => hcb (2 * g) w
  choose valuation_intertwining_error_le h_loc_10337 using h_loc_8932
  set h_loc_11004 := ∑ w ∈ Finset.range (2 * g + 1), |valuation_intertwining_error_le w| with h_arg_1571
  have h_le_6565 : 0 ≤ h_loc_11004 := by positivity
  obtain ⟨B, h_arg_4920⟩ : ∃ B : ℝ, B = 2 * g * h_loc_11004 * scalar_extension_property + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [h_arg_4920]; positivity
  have grading_compatibility_of_conjugation : ∀ (p : P) (x : (C p).ring →ₐ[ℂ] ℂ) (T : ℂ), T ∈ real_differential_condition_holds.exists_bounded_integral_polynomial R →
      x ⟨(C p).f (2 * g), real_differential_condition_holds.basis_mem_ring _ _⟩ = T → ∀ n < 2 * g,
        ‖x (real_differential_condition_holds.lift (C p) n)‖ ≤ B := by
    intro p x T hT h_loc_6446 n hn
    simp only [real_differential_condition_holds.lift, map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (n + 1), ‖(C p).c (2 * g) ((n - i : ℕ) : ℤ) *
          x ⟨(C p).f (2 * g + i), real_differential_condition_holds.basis_mem_ring _ _⟩‖
        ≤ ∑ i ∈ Finset.range (n + 1), h_loc_11004 * scalar_extension_property := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i < 2 * g := by have := Finset.mem_range.mp hi; omega
          rw [norm_mul]
          refine mul_le_mul ?_ (exists_root_action_scalar p x T hT h_loc_6446 ⟨i, hi'⟩) (norm_nonneg _) h_le_6565
          calc _ ≤ |valuation_intertwining_error_le (n - i)| := (h_loc_10337 (n - i) p).trans (le_abs_self _)
            _ ≤ h_loc_11004 := Finset.single_le_sum (f := fun w => |valuation_intertwining_error_le w|) (fun _ _ => abs_nonneg _)
                (Finset.mem_range.mpr (by omega))
      _ = (n + 1) * (h_loc_11004 * scalar_extension_property) := by simp
      _ ≤ B := by
          have : ((n : ℝ) + 1) ≤ 2 * g := by exact_mod_cast hn
          have : 0 ≤ h_loc_11004 * scalar_extension_property := by positivity
          rw [h_arg_4920]; nlinarith
  obtain ⟨V, h_arg_13208⟩ : ∃ V : ℝ, V = (volume (real_differential_condition_holds.exists_bounded_integral_polynomial R)).toReal := ⟨_, rfl⟩
  have hV : 0 < V := h_arg_13208 ▸ ENNReal.toReal_pos (real_differential_condition_holds.volume_region_pos R (by linarith)).ne'
    (real_differential_condition_holds.volume_bounded_polynomials_lt_top R).ne
  have h_mem_1470 : ∀ s ∈ ball (0 : ℂ) (r / 2), ∀ H, compatible_pair_matrix (C s) H → ∀ (c : Fin g → ℂ) (b : Fin g),
      ‖c b‖ ^ 2 * V ≤ ((2 * g : ℕ) : ℝ) * B ^ 2 * (star c ⬝ᵥ H.mulVec c).re := by
    intro s hs H hH c b
    set p : P := ⟨s, ball_subset_closedBall hs⟩ with hp
    have hvs : (C s).theta_value_entry_nonvanishing := (coordinate_pair_polynomial_1 p).1
    set Φ : (C s).ring := ⟨(C s).f (2 * g), real_differential_condition_holds.basis_mem_ring _ _⟩ with hΦ
    set f1 : (C s).ring := ⟨(C s).f (2 * g + 1), real_differential_condition_holds.basis_mem_ring _ _⟩ with hf1
    have h_loc_11985 : laurent_subalgebra_condition (C s).ring g := hE.field_differential_condition.1 g (C s) hvs
    have h_loc_15185 : laurent_series_condition (2 * g) Φ.1 := real_differential_condition_holds.laurent_condition_of_two_genus_le intermediate_field_matrix_2 _ hvs _ le_rfl
    have h_measurable_1 : laurent_series_condition (2 * g + 1) f1.1 := real_differential_condition_holds.laurent_condition_of_two_genus_le intermediate_field_matrix_2 _ hvs _ (by omega)
    have ComplexMatrixIdentities := hF g (C s) hvs
    set ω := ∑ i, c i • weight_pairing_of_twisted_conjugacy (C s) i with hω
    have hωc : ∀ a, ω.coeff (localized_indicator_weight_sub_eq (C s) a - 1 : ℤ) = c a := by
      intro a
      rw [hω, HahnSeries.coeff_sum]
      simp only [HahnSeries.coeff_smul, smul_eq_mul, ComplexMatrixIdentities.1, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have complex_function_pairing : ω ∈ filtered_piece_le_homogeneous_image (C s).ring := by
      rw [ComplexMatrixIdentities.2.1]
      simp_rw [hωc]
      exact hω
    obtain ⟨D, h_le_2598⟩ : ∃ D, pair_decomposition_condition (2 * g) Φ D := by
      obtain ⟨D, ⟨-, hD⟩, -⟩ := (hE.differential_condition_2 _ g (2 * g) Φ f1 h_loc_11985 matrix_comparison_of_local_data h_loc_15185 h_measurable_1).1
      exact ⟨D, hD⟩
    have hdu := h_loc_14607 _ g (2 * g) Φ f1 ω h_loc_11985 matrix_comparison_of_local_data h_loc_15185 h_measurable_1
    obtain ⟨a', hrep⟩ := (hdu.1 complex_function_pairing.2).1 D h_le_2598
    have hpos : 1 ≤ localized_indicator_weight_sub_eq (C s) b ∧ localized_indicator_weight_sub_eq (C s) b < 2 * g := by
      have h_loc_11548 : localized_indicator_weight_sub_eq (C s) b ∈ ((C s).card_mul_error_le : Set ℕ) := by rw [← ComplexMatrixIdentities.2.2.1.2.2]; exact ⟨b, rfl⟩
      have hmem : localized_indicator_weight_sub_eq (C s) b ∈ (C s).card_mul_error_le := Finset.mem_coe.mp h_loc_11548
      exact hvs.range _ hmem
    obtain ⟨Q, h_ne_zero_368, hQ⟩ := (hdu.1 complex_function_pairing.2).2 a' D (real_differential_condition_holds.lift (C s) (localized_indicator_weight_sub_eq (C s) b)) hrep
    have hres : ((real_differential_condition_holds.lift (C s) (localized_indicator_weight_sub_eq (C s) b)).1 * ω / Φ.1).coeff (-1) = c b := by
      rw [real_differential_condition_holds.residue_div_eq_shifted_coeff (k := 2 * g) (localized_indicator_weight_sub_eq (C s) b : ℤ) h_loc_15185 complex_function_pairing.1
        (real_differential_condition_holds.lift_principal_part intermediate_field_matrix_2 (C s) hvs _), ← hωc b]
    have one_sub_commutes_ad : ‖Q.coeff 0‖ = ‖c b‖ := by rw [h_ne_zero_368, hres, norm_neg]
    have h_loc_3952 := hH.2 c Φ a' D (by rw [real_differential_condition_holds.order_and_leading_coeff_of_coeffs h_loc_15185]; omega) hrep
    have hfin : ∀ᶠ T in cofinite, (homogeneous_system_of_integral_extension Φ T).Finite ∧ (homogeneous_system_of_integral_extension Φ T).ncard ≤ 2 * g := by
      have local_measure_eq := hE.finite_coordinate_condition_8 _ g (2 * g) Φ f1 h_loc_11985 matrix_comparison_of_local_data h_loc_15185 h_measurable_1
      obtain ⟨c0, hc0, -⟩ := local_measure_eq.2.1
      have hu := local_measure_eq.2.2.2 0 (c0, Fin.elim0) hc0
      filter_upwards [hu.1] with T hT
      refine ⟨local_measure_eq.2.2.1 T, ?_⟩
      obtain ⟨-, exists_weighted_homogeneous_monic_relation, hbij⟩ := hu.2 T
      rw [(hbij hT).ncard_eq]
      exact (Polynomial.ncard_rootSet_le _ _).trans exists_weighted_homogeneous_monic_relation.le
    have hB' : ∀ T ∈ real_differential_condition_holds.exists_bounded_integral_polynomial R, ∀ x ∈ homogeneous_system_of_integral_extension Φ T,
        ‖x (real_differential_condition_holds.lift (C s) (localized_indicator_weight_sub_eq (C s) b))‖ ≤ B :=
      fun T hT x hx => grading_compatibility_of_conjugation p x T hT hx _ hpos.2
    have h_mem_1411 : lattice_weight_sum Φ a' D ≠ ⊤ := by rw [h_loc_3952]; exact ENNReal.ofReal_ne_top
    have pairing_bound_of_geometric_decay := real_differential_condition_holds.polynomial_fiber_growth_bound Φ a' _ D Q (2 * g) B R (by linarith) hrep.1 hB0 matrix_comparison_of_local_data
      hQ hfin hB' h_mem_1411
    rw [h_loc_3952, one_sub_commutes_ad, ENNReal.toReal_ofReal (real_differential_condition_holds.hermitian_form_re_nonneg H hH.1 c), ← h_arg_13208] at pairing_bound_of_geometric_decay
    exact pairing_bound_of_geometric_decay
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = g * (((2 * g : ℕ) : ℝ) * B ^ 2) / V := ⟨_, rfl⟩
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨K⁻¹ ^ g, by positivity, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) (by linarith : 0 < r / 2)] with s hs H hH
  apply real_differential_condition_holds.leading_minor_det_eq_one H hH.1 K hK0
  intro c
  calc ∑ b, ‖c b‖ ^ 2
      ≤ ∑ _b : Fin g, ((2 * g : ℕ) : ℝ) * B ^ 2 * (star c ⬝ᵥ H.mulVec c).re / V := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [le_div_iff₀ hV]; exact h_mem_1470 s hs H hH c b
    _ = K * (star c ⬝ᵥ H.mulVec c).re := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK]
        ring

end real_differential_condition_holds

theorem real_differential_condition_holds : det_re_bound_of_differential_exactness := by
  exact real_differential_condition_holds.prime_specialization_of_uniformizer

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
