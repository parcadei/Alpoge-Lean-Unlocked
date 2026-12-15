module
public import P.ExistsNormalizedGenericPoint_M71067

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial NumberField Height Module

lemma log_height_le_of_embeddings {K : Type} [Field K] [NumberField K] {z : K}
    (hz : IsIntegral ℤ z) {B : ℝ} (hB : 0 ≤ B) (h : ∀ φ : K →+* ℂ, ‖φ z‖ ≤ Real.exp B) :
    logHeight₁ z ≤ finrank ℚ K * B := by
  have hR : (1 : ℝ) ≤ Real.exp B := Real.one_le_exp hB
  have h2 : ∀ w : FinitePlace K, max (w z) 1 = 1 := fun w => by
    refine max_eq_right ?_
    rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
    exact FinitePlace.norm_le_one K w.maximalIdeal ⟨z, hz⟩
  have wed_100 : ∀ v : InfinitePlace K, v z ≤ Real.exp B := fun v => by
    rw [← InfinitePlace.norm_embedding_eq]
    exact h _
  have hm : mulHeight₁ z ≤ Real.exp B ^ finrank ℚ K := by
    rw [NumberField.mulHeight₁_eq]
    simp only [h2, finprod_one, mul_one]
    calc ∏ v : InfinitePlace K, max (v z) 1 ^ v.mult
        ≤ ∏ v : InfinitePlace K, Real.exp B ^ v.mult := by
          gcongr with v _
          exact max_le (wed_100 v) hR
      _ = Real.exp B ^ finrank ℚ K := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  calc logHeight₁ z = Real.log (mulHeight₁ z) := rfl
    _ ≤ Real.log (Real.exp B ^ finrank ℚ K) :=
        Real.log_le_log (zero_lt_one.trans_le (one_le_mulHeight₁ z)) hm
    _ = finrank ℚ K * B := by rw [Real.log_pow, Real.log_exp]

lemma log_height_le_finrank_mul_1 {K : Type} [Field K] [NumberField K] {ι : Type}
    [Finite ι] (x : ι → K) (hx : ∀ i, IsIntegral ℤ (x i)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (φ : K →+* ℂ) i, ‖φ (x i)‖ ≤ Real.exp B) : logHeight x ≤ finrank ℚ K * B := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [logHeight_zero]
    positivity
  have hfin : ∀ w : FinitePlace K, (⨆ i, w (x i)) ≤ 1 := fun w => by
    refine Real.iSup_le (fun i => ?_) zero_le_one
    rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
    exact FinitePlace.norm_le_one K w.maximalIdeal ⟨x i, hx i⟩
  have h_loc_12523 : ∀ w : FinitePlace K, 0 ≤ (⨆ i, w (x i)) := fun w =>
    Real.iSup_nonneg fun i => apply_nonneg _ _
  have height_bound_prod : (∏ᶠ w : FinitePlace K, ⨆ i, w (x i)) ≤ 1 := by
    by_cases hs : (Function.mulSupport fun w : FinitePlace K => ⨆ i, w (x i)).Finite
    · rw [finprod_eq_prod _ hs]
      exact Finset.prod_le_one₀ (fun w _ => h_loc_12523 w) (fun w _ => hfin w)
    · rw [finprod_of_infinite_mulSupport hs]
  have wed_100 : ∀ v : InfinitePlace K, (⨆ i, v (x i)) ≤ Real.exp B := fun v =>
    Real.iSup_le (fun i => by rw [← InfinitePlace.norm_embedding_eq]; exact h _ i)
      (Real.exp_pos B).le
  have h_loc_1904 : (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ≤ Real.exp B ^ finrank ℚ K := by
    calc ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult
        ≤ ∏ v : InfinitePlace K, Real.exp B ^ v.mult := by
          refine Finset.prod_le_prod₀ (fun v _ => ?_) (fun v _ => ?_)
          · exact pow_nonneg (Real.iSup_nonneg fun i => apply_nonneg _ _) _
          · exact pow_le_pow_left₀ (Real.iSup_nonneg fun i => apply_nonneg _ _) (wed_100 v) _
      _ = Real.exp B ^ finrank ℚ K := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hm : mulHeight x ≤ Real.exp B ^ finrank ℚ K := by
    rw [NumberField.mulHeight_eq hx0]
    calc (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) * ∏ᶠ w : FinitePlace K, ⨆ i, w (x i)
        ≤ (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) * 1 := by
          gcongr
          exact Finset.prod_nonneg fun v _ =>
            pow_nonneg (Real.iSup_nonneg fun i => apply_nonneg _ _) _
      _ ≤ Real.exp B ^ finrank ℚ K := by rw [mul_one]; exact h_loc_1904
  calc logHeight x = Real.log (mulHeight x) := rfl
    _ ≤ Real.log (Real.exp B ^ finrank ℚ K) :=
        Real.log_le_log (zero_lt_one.trans_le (one_le_mulHeight x)) hm
    _ = finrank ℚ K * B := by rw [Real.log_pow, Real.log_exp]

lemma log_height_nat_cast_le_finrank_mul_log_2 {K : Type} [Field K] [NumberField K] (n : ℕ) (hn : n ≠ 0) :
    logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ w : FinitePlace K, Real.posLog (w (n : K)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    exact IsNonarchimedean.apply_natCast_le_one (f := ⇑w) (by simp) (map_one w)
      (fun x y => map_add_le_max w x y)
  have hinf : ∀ w : InfinitePlace K, Real.posLog (w (n : K)) = Real.log n := fun w => by
    rw [InfinitePlace.map_natCast, Real.posLog_eq_log (by rwa [abs_of_nonneg (Nat.cast_nonneg n)])]
  simp only [hinf, hfin, add_zero, ← Finset.sum_mul]
  rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]

lemma weighted_homogeneous_eval_smul {σ K : Type} [Field K] (w : σ → ℕ) {m : ℕ}
    {P : MvPolynomial σ ℤ} (hP : P.IsWeightedHomogeneous w m) (c : K) (z : σ → K) :
    aeval (fun v => c ^ w v * z v) P = c ^ m * aeval z P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hw : Finsupp.weight w e = m := hP (mem_support_iff.mp he)
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  congr 2
  rw [← hw, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

lemma eval_scaled_coordinates (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) :
    aeval (𝒞.cone_coordinates s t y) (𝒞.W f) =
      algebraMap L L' s ^ 𝒞.k₁ * aeval (𝒞.extend_coordinates t y) (𝒞.W f) := by
  have h : 𝒞.cone_coordinates s t y = fun v => algebraMap L L' s ^ (Sum.elim (fun _ => 1) 𝒞.wt v) *
      𝒞.extend_coordinates t y v := by
    funext v
    rcases v with a | j <;> simp [Cone.cone_coordinates, Cone.extend_coordinates, map_mul]
  rw [h]
  exact weighted_homogeneous_eval_smul _ (𝒞.weighted_homogeneous_2 f) _ _

lemma is_integral_aeval_of_is_integral {σ K : Type} [Field K] (P : MvPolynomial σ ℤ) (x : σ → K)
    (hx : ∀ v, IsIntegral ℤ (x v)) : IsIntegral ℤ (aeval x P) := by
  have hmem : aeval x P ∈ Algebra.adjoin ℤ (Set.range x) := by
    rw [← MvPolynomial.aeval_range]
    exact ⟨P, rfl⟩
  have hle : Algebra.adjoin ℤ (Set.range x) ≤ integralClosure ℤ K :=
    Algebra.adjoin_le (by rintro _ ⟨v, rfl⟩; exact hx v)
  exact hle hmem

lemma embedding_bound_of_bounded_values {σ K : Type} [Fintype σ] [Field K] (φ : K →+* ℂ)
    (P : MvPolynomial σ ℤ) (x : σ → K) {M : ℝ} (hM : 1 ≤ M) (hx : ∀ v, ‖φ (x v)‖ ≤ M) :
    ‖φ (aeval x P)‖ ≤ (∑ e ∈ P.support, |(P.coeff e : ℝ)|) * M ^ P.totalDegree := by
  classical
  rw [aeval_def, MvPolynomial.eval₂_eq', map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  rw [map_mul, map_prod, norm_mul, norm_prod]
  have hc : ‖φ (algebraMap ℤ K (P.coeff e))‖ = |(P.coeff e : ℝ)| := by simp
  rw [hc]
  gcongr
  have exists_weighted_homogeneous_monic_relation : ∑ v, e v ≤ P.totalDegree := by
    have := le_totalDegree he
    rwa [Finsupp.sum_fintype _ _ (by simp)] at this
  calc ∏ v, ‖φ (x v ^ e v)‖ ≤ ∏ v, M ^ e v := by
        gcongr with v
        rw [map_pow, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hx v) _
    _ = M ^ (∑ v, e v) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ M ^ P.totalDegree := pow_le_pow_right₀ hM exists_weighted_homogeneous_monic_relation

lemma exists_nat_between_exp {H : ℝ} (hH : 0 ≤ H) :
    ∃ N : ℕ, 0 < N ∧ Real.exp H ≤ N ∧ (N : ℝ) ≤ Real.exp (H + 1) := by
  refine ⟨⌈Real.exp H⌉₊, Nat.ceil_pos.mpr (Real.exp_pos H), Nat.le_ceil _, ?_⟩
  have h1 := Nat.ceil_lt_add_one (Real.exp_pos H).le
  have h2 : 1 ≤ Real.exp H := Real.one_le_exp hH
  have h3 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  rw [Real.exp_add]
  nlinarith

lemma adjoin_div_nat_eq_top {K : Type} [Field K] [CharZero K] {θ : K}
    (h : IntermediateField.adjoin ℚ {θ} = ⊤) {N : ℕ} (hN : N ≠ 0) :
    IntermediateField.adjoin ℚ {θ / N} = ⊤ := by
  rw [eq_top_iff, ← h, IntermediateField.adjoin_simple_le_iff]
  have hN' : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hθ : θ = (N : K) * (θ / N) := by field_simp
  have hmem : (N : K) * (θ / N) ∈ IntermediateField.adjoin ℚ {θ / (N : K)} :=
    mul_mem (natCast_mem _ N) (IntermediateField.mem_adjoin_simple_self ℚ _)
  rwa [← hθ] at hmem

lemma norm_le_exp_of_log_le {z : ℂ} {a : ℝ} (h : Real.log ‖z‖ ≤ a) : ‖z‖ ≤ Real.exp a := by
  rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
  · rw [← h0]; exact (Real.exp_pos a).le
  · calc ‖z‖ = Real.exp (Real.log ‖z‖) := (Real.exp_log hpos).symm
      _ ≤ Real.exp a := Real.exp_le_exp.mpr h

lemma exp_le_norm_of_le_log {z : ℂ} {a : ℝ} (ha : 0 < a) (h : a ≤ Real.log ‖z‖) :
    Real.exp a ≤ ‖z‖ := by
  rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
  · rw [← h0, Real.log_zero] at h; linarith
  · calc Real.exp a ≤ Real.exp (Real.log ‖z‖) := Real.exp_le_exp.mpr h
      _ = ‖z‖ := Real.exp_log hpos

lemma embedding_separation_bound {K : Type} [Field K] [NumberField K] (θ : 𝓞 K)
    (hgen : IntermediateField.adjoin ℚ {(θ : K)} = ⊤) {H c : ℝ} (hc : c < H)
    (h1 : ∀ φ : K →+* ℂ, Real.log ‖φ θ‖ ≤ H + c)
    (h2 : ∀ φ ψ : K →+* ℂ, φ ≠ ψ → H - c ≤ Real.log ‖φ θ - ψ θ‖)
    (h3 : logHeight ![(1 : K), θ] ≤ finrank ℚ K * (H + c)) {N : ℕ} (lie_103 : 0 < N)
    (hN1 : Real.exp H ≤ N) (hN2 : (N : ℝ) ≤ Real.exp (H + 1)) :
    IntermediateField.adjoin ℚ {(θ : K) / N} = ⊤ ∧ (∀ φ : K →+* ℂ, ‖φ ((θ : K) / N)‖ ≤ Real.exp c) ∧
      (∀ φ ψ : K →+* ℂ, φ ≠ ψ → Real.exp (-(c + 1)) ≤ ‖φ ((θ : K) / N) - ψ ((θ : K) / N)‖) ∧
      logHeight ![(1 : K), (θ : K) / N] ≤ finrank ℚ K * (2 * H + c + 1) := by
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast lie_103
  have h_loc_1298 : N ≠ 0 := lie_103.ne'
  have hnorm : ∀ φ : K →+* ℂ, ∀ z : K, ‖φ (z / N)‖ = ‖φ z‖ / N := by
    intro φ z
    rw [map_div₀, map_natCast, norm_div, Complex.norm_natCast]
  refine ⟨adjoin_div_nat_eq_top hgen h_loc_1298, ?_, ?_, ?_⟩
  · intro φ
    rw [hnorm, div_le_iff₀ h_le_1119]
    calc ‖φ θ‖ ≤ Real.exp (H + c) := norm_le_exp_of_log_le (h1 φ)
      _ = Real.exp c * Real.exp H := by rw [Real.exp_add]; ring
      _ ≤ Real.exp c * N := by gcongr
  · intro φ ψ hφψ
    have hsub : φ ((θ : K) / N) - ψ ((θ : K) / N) = (φ θ - ψ θ) / N := by
      rw [map_div₀, map_div₀, map_natCast, map_natCast, sub_div]
    rw [hsub, norm_div, Complex.norm_natCast, le_div_iff₀ h_le_1119]
    have hei_109 : Real.exp (H - c) ≤ ‖φ θ - ψ θ‖ :=
      exp_le_norm_of_le_log (by linarith) (h2 φ ψ hφψ)
    calc Real.exp (-(c + 1)) * N ≤ Real.exp (-(c + 1)) * Real.exp (H + 1) := by gcongr
      _ = Real.exp (H - c) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := hei_109
  · have h_le_5243 : Real.log N ≤ H + 1 := by
      rw [Real.log_le_iff_le_exp h_le_1119]; exact hN2
    have hlo_119 : ∀ x : K, logHeight ![(1 : K), x] = logHeight₁ x := by
      intro x; rw [logHeight_swap, logHeight₁_eq_logHeight]
    rw [hlo_119] at h3 ⊢
    rw [div_eq_mul_inv]
    have hinv : logHeight₁ ((N : K)⁻¹) ≤ finrank ℚ K * Real.log N := by
      rw [logHeight₁_inv]; exact log_height_nat_cast_le_finrank_mul_log_2 N h_loc_1298
    have hd : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
    calc logHeight₁ ((θ : K) * (N : K)⁻¹) ≤ logHeight₁ (θ : K) + logHeight₁ ((N : K)⁻¹) :=
          logHeight₁_mul_le _ _
      _ ≤ finrank ℚ K * (H + c) + finrank ℚ K * (H + 1) := by
          gcongr
          exact hinv.trans (by gcongr)
      _ = finrank ℚ K * (2 * H + c + 1) := by ring

lemma norm_aeval_cone_le (𝒞 : Cone) {L' : Type} [Field L'] (φ : L' →+* ℂ)
    (x : 𝒞.θ ⊕ 𝒞.η → L') {BoundedCoefficientFamily : ℝ} (h_loc_16694 : 0 ≤ BoundedCoefficientFamily) (hx : ∀ v, ‖φ (x v)‖ ≤ Real.exp BoundedCoefficientFamily)
    (f : 𝒞.Φ) :
    ‖φ (aeval x (𝒞.W f))‖ ≤ Real.exp (Real.log
      ((∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)|) + 1) +
        BoundedCoefficientFamily * ((∑ f, (𝒞.W f).totalDegree : ℕ) : ℝ)) := by
  have h_le_6375 : 0 ≤ ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 := embedding_bound_of_bounded_values φ (𝒞.W f) x (Real.one_le_exp h_loc_16694) hx
  have hs : ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤
      ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    Finset.single_le_sum (f := fun f => ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ f)
  have con_105 : ((𝒞.W f).totalDegree : ℝ) ≤ ((∑ f, (𝒞.W f).totalDegree : ℕ) : ℝ) := by
    have := Finset.single_le_sum (f := fun f => (𝒞.W f).totalDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)
    exact_mod_cast this
  have hp : Real.exp BoundedCoefficientFamily ^ (𝒞.W f).totalDegree ≤
      Real.exp (BoundedCoefficientFamily * ((∑ f, (𝒞.W f).totalDegree : ℕ) : ℝ)) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left con_105 h_loc_16694)
  rw [Real.exp_add, Real.exp_log (by linarith)]
  exact h1.trans (mul_le_mul (by linarith) hp (by positivity) (by linarith))

lemma auxiliary_polynomial_integral_bound (𝒞 : Cone) {L' : Type} [Field L'] [NumberField L']
    (x matrix_lattice_of_coprime_level : 𝒞.θ ⊕ 𝒞.η → L') {N : ℕ} (lie_103 : 0 < N) {H ExtendedAuxiliaryPolynomialBounds : ℝ} (hH : 0 ≤ H) (h_loc_13343 : 0 ≤ ExtendedAuxiliaryPolynomialBounds)
    (hN2 : (N : ℝ) ≤ Real.exp (H + 1)) (hxt : ∀ v, IsIntegral ℤ (matrix_lattice_of_coprime_level v))
    (hW : ∀ f, aeval matrix_lattice_of_coprime_level (𝒞.W f) = (N : L') ^ 𝒞.k₁ * aeval x (𝒞.W f))
    (hb : ∀ (φ : L' →+* ℂ) f, ‖φ (aeval x (𝒞.W f))‖ ≤ Real.exp ExtendedAuxiliaryPolynomialBounds) :
    (∀ f, logHeight₁ (aeval x (𝒞.W f)) ≤ finrank ℚ L' * (2 * 𝒞.k₁ * (H + 1) + ExtendedAuxiliaryPolynomialBounds)) ∧
      logHeight (fun f => aeval x (𝒞.W f)) ≤ finrank ℚ L' * (𝒞.k₁ * (H + 1) + ExtendedAuxiliaryPolynomialBounds) := by
  have h_loc_1298 : (N : L') ≠ 0 := Nat.cast_ne_zero.mpr lie_103.ne'
  have h_loc_20506 : (0 : ℝ) < N := by exact_mod_cast lie_103
  have h_le_5243 : Real.log N ≤ H + 1 := by rw [Real.log_le_iff_le_exp h_loc_20506]; exact hN2
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ 𝒞.k₁ := Nat.cast_nonneg _
  have h_loc_121 : ∀ f, IsIntegral ℤ (aeval matrix_lattice_of_coprime_level (𝒞.W f)) := fun f => is_integral_aeval_of_is_integral _ _ hxt
  have h_loc_14309 : ∀ (φ : L' →+* ℂ) f, ‖φ (aeval matrix_lattice_of_coprime_level (𝒞.W f))‖ ≤ Real.exp (𝒞.k₁ * (H + 1) + ExtendedAuxiliaryPolynomialBounds) := by
    intro φ f
    rw [hW, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast,
      Real.exp_add]
    have : (N : ℝ) ^ 𝒞.k₁ ≤ Real.exp (𝒞.k₁ * (H + 1)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ h_loc_20506.le hN2 _
    exact mul_le_mul this (hb φ f) (norm_nonneg _) (Real.exp_pos _).le
  have h_le_573 : 0 ≤ (𝒞.k₁ : ℝ) * (H + 1) + ExtendedAuxiliaryPolynomialBounds := by positivity
  refine ⟨fun f => ?_, ?_⟩
  · have e : aeval x (𝒞.W f) = aeval matrix_lattice_of_coprime_level (𝒞.W f) * ((N : L') ^ 𝒞.k₁)⁻¹ := by
      rw [hW]; field_simp
    rw [e]
    have h1 := log_height_le_of_embeddings (h_loc_121 f) h_le_573 (fun φ => h_loc_14309 φ f)
    have h2 : logHeight₁ (((N : L') ^ 𝒞.k₁)⁻¹) ≤ finrank ℚ L' * (𝒞.k₁ * (H + 1)) := by
      rw [logHeight₁_inv, logHeight₁_pow]
      have h3 := log_height_nat_cast_le_finrank_mul_log_2 (K := L') N lie_103.ne'
      calc (𝒞.k₁ : ℝ) * logHeight₁ (N : L') ≤ 𝒞.k₁ * (finrank ℚ L' * Real.log N) :=
            mul_le_mul_of_nonneg_left h3 matrix_comparison_of_local_data
        _ ≤ 𝒞.k₁ * (finrank ℚ L' * (H + 1)) := by gcongr
        _ = finrank ℚ L' * (𝒞.k₁ * (H + 1)) := by ring
    calc logHeight₁ (aeval matrix_lattice_of_coprime_level (𝒞.W f) * ((N : L') ^ 𝒞.k₁)⁻¹)
        ≤ logHeight₁ (aeval matrix_lattice_of_coprime_level (𝒞.W f)) + logHeight₁ (((N : L') ^ 𝒞.k₁)⁻¹) :=
          logHeight₁_mul_le _ _
      _ ≤ finrank ℚ L' * (𝒞.k₁ * (H + 1) + ExtendedAuxiliaryPolynomialBounds) + finrank ℚ L' * (𝒞.k₁ * (H + 1)) :=
          add_le_add h1 h2
      _ = finrank ℚ L' * (2 * 𝒞.k₁ * (H + 1) + ExtendedAuxiliaryPolynomialBounds) := by ring
  · have e : (fun f => aeval x (𝒞.W f)) = ((N : L') ^ 𝒞.k₁)⁻¹ • fun f => aeval matrix_lattice_of_coprime_level (𝒞.W f) := by
      funext f; rw [Pi.smul_apply, hW, smul_eq_mul]; field_simp
    rw [e, logHeight_smul_eq_logHeight _ (inv_ne_zero (pow_ne_zero _ h_loc_1298))]
    exact log_height_le_finrank_mul_1 _ h_loc_121 h_le_573 h_loc_14309

lemma discriminant_height_estimate {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {d : ℕ} (exists_weighted_homogeneous_monic_relation : finrank ℚ L' ≤ d) {K lie_filtration_condition T ht : ℝ} (hT : 1 ≤ T)
    (h_loc_19600 : ht + finrank ℚ L = finrank ℚ L * T)
    (hdisc : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ K * T)
    (hCD : Real.log |(discr L' : ℝ)| ≤
      finrank L L' * Real.log |(discr L : ℝ)| + lie_filtration_condition * (ht + finrank ℚ L)) :
    finrank ℚ L ≤ d ∧ Real.log |(discr L : ℝ)| ≤ d * (|K| + |lie_filtration_condition|) * T ∧
      Real.log |(discr L' : ℝ)| ≤ d * (|K| + |lie_filtration_condition|) * T := by
  have four_mul_sq_le_size : 0 < finrank ℚ L := Module.finrank_pos
  have h_loc_24709 : 0 < finrank ℚ L' := Module.finrank_pos
  have h_le_893 : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have h_lt_1324 : 0 < finrank L L' := by
    rcases Nat.eq_zero_or_pos (finrank L L') with h | h
    · rw [h, mul_zero] at h_le_893; omega
    · exact h
  have h_mem_1872 : finrank ℚ L ≤ finrank ℚ L' := by
    rw [← h_le_893]; exact Nat.le_mul_of_pos_right _ h_lt_1324
  have h_le_2137 : finrank ℚ L ≤ d := h_mem_1872.trans exists_weighted_homogeneous_monic_relation
  have h_loc_705 : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast h_le_2137
  have h_loc_22502 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast exists_weighted_homogeneous_monic_relation
  have h_loc_3657 : (finrank ℚ L : ℝ) * (finrank L L' : ℝ) = finrank ℚ L' := by exact_mod_cast h_le_893
  have h_loc_6802 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast four_mul_sq_le_size
  have adj_101 : 0 ≤ T := by linarith
  have h_loc_16216 : Real.log |(discr L : ℝ)| ≤ finrank ℚ L * (K * T) := by
    rw [div_le_iff₀ h_loc_6802] at hdisc
    linarith
  have h_le_363 : K * T ≤ |K| * T := mul_le_mul_of_nonneg_right (le_abs_self K) adj_101
  have h_loc_6247 : (finrank ℚ L : ℝ) * (|K| * T) ≤ d * (|K| * T) :=
    mul_le_mul_of_nonneg_right h_loc_705 (by positivity)
  have h_le_8642 : 0 ≤ (d : ℝ) * (|lie_filtration_condition| * T) := by positivity
  have h_loc_5352 : (d : ℝ) * (|K| + |lie_filtration_condition|) * T = d * (|K| * T) + d * (|lie_filtration_condition| * T) := by ring
  refine ⟨h_le_2137, ?_, ?_⟩
  · have : (finrank ℚ L : ℝ) * (K * T) ≤ finrank ℚ L * (|K| * T) :=
      mul_le_mul_of_nonneg_left h_le_363 (by positivity)
    linarith
  · have h1 : (finrank L L' : ℝ) * Real.log |(discr L : ℝ)| ≤ finrank ℚ L' * (|K| * T) := by
      calc (finrank L L' : ℝ) * Real.log |(discr L : ℝ)|
          ≤ finrank L L' * (finrank ℚ L * (|K| * T)) := by
            gcongr
            exact h_loc_16216.trans (mul_le_mul_of_nonneg_left h_le_363 (by positivity))
        _ = finrank ℚ L' * (|K| * T) := by rw [← h_loc_3657]; ring
    have h2 : (finrank ℚ L' : ℝ) * (|K| * T) ≤ d * (|K| * T) :=
      mul_le_mul_of_nonneg_right h_loc_22502 (by positivity)
    have h3 : lie_filtration_condition * (ht + finrank ℚ L) ≤ d * (|lie_filtration_condition| * T) := by
      rw [h_loc_19600]
      calc lie_filtration_condition * (finrank ℚ L * T) ≤ |lie_filtration_condition| * (finrank ℚ L * T) :=
            mul_le_mul_of_nonneg_right (le_abs_self lie_filtration_condition) (by positivity)
        _ ≤ |lie_filtration_condition| * (d * T) := by gcongr
        _ = d * (|lie_filtration_condition| * T) := by ring
    linarith

lemma weighted_norm_le_one_add_sum (𝒞 : Cone) (v : 𝒞.θ ⊕ 𝒞.η) :
    (𝒞.weighted_norm_mul_le v : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) := by
  rcases v with a | j
  · simp only [Cone.weighted_norm_mul_le, Sum.elim_inl, Nat.cast_one, le_add_iff_nonneg_right]
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  · simp only [Cone.weighted_norm_mul_le, Sum.elim_inr]
    have := Finset.single_le_sum (f := fun j => (𝒞.wt j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ j)
    linarith

end w_arith.AbelianHeights_1
