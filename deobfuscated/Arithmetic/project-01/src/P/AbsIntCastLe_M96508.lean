module
public import P.ExistsNormalizedGenericPoint_M71067
import P.LogHeightBaseChange_M06849

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial NumberField Height Module

private lemma log_height_pair_eq {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight]

private lemma normalized_log_height_algebra_map_2 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : L) :
    logHeight ![(1 : L'), algebraMap L L' x] / finrank ℚ L' =
      logHeight ![(1 : L), x] / finrank ℚ L := by
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have wed_100 : algebraMap L L' ∘ ![(1 : L), x] = ![(1 : L'), algebraMap L L' x] := by
    funext i
    fin_cases i <;> simp
  have h := w_arith.AnalyticHypotheses.log_height_base_change_1 (L' := L') ![(1 : L), x]
  rw [wed_100] at h
  have h_le_6417 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have he : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  rw [h, ← Module.finrank_mul_finrank ℚ L L']
  push_cast
  field_simp

private lemma log_height_mul_le {K : Type} [Field K] [NumberField K] (x y : K) :
    logHeight ![(1 : K), x * y] ≤ logHeight ![(1 : K), x] + logHeight ![(1 : K), y] := by
  simp only [log_height_pair_eq]
  exact logHeight₁_mul_le x y

private lemma log_height_pair_pow {K : Type} [Field K] [NumberField K] (x : K) (m : ℕ) :
    logHeight ![(1 : K), x ^ m] = m * logHeight ![(1 : K), x] := by
  simp only [log_height_pair_eq]
  exact logHeight₁_pow x m

private lemma log_height_pair_inv {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x⁻¹] = logHeight ![(1 : K), x] := by
  simp only [log_height_pair_eq]
  exact logHeight₁_inv x

section Local

variable {K : Type*} [Field K] {σ : Type*}

private lemma abs_int_cast_le (v : AbsoluteValue K ℝ) (c : ℤ) : v (c : K) ≤ |(c : ℝ)| := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using v.apply_nat_le_self m

private lemma absolute_value_monomial_le [Fintype σ] (v : AbsoluteValue K ℝ) {x : σ → K} {ρ : σ → ℝ}
    (hρ : ∀ i, v (x i) ≤ ρ i) (d : σ →₀ ℕ) :
    v (∏ i ∈ d.support, x i ^ d i) ≤ ∏ i, ρ i ^ d i := by
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ i ∈ d.support, v (x i) ^ d i ≤ ∏ i ∈ d.support, ρ i ^ d i := by
        gcongr with i hi
        exact hρ i
    _ = ∏ i, ρ i ^ d i := Finset.prod_subset (Finset.subset_univ _)
          (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])

private lemma archimedean_aeval_le_coeff_sum_mul (v : AbsoluteValue K ℝ) (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ}
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) :
    v (aeval x G) ≤ (∑ d ∈ G.support, |(G.coeff d : ℝ)|) * β := by
  rw [aeval_def, eval₂_eq, Finset.sum_mul]
  refine (AbsoluteValue.sum_le v _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  exact mul_le_mul (abs_int_cast_le v _) (h d hd) (v.nonneg _) (abs_nonneg _)

private lemma nonarchimedean_aeval_le {v : AbsoluteValue K ℝ} (wed_100 : IsNonarchimedean v)
    (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) : v (aeval x G) ≤ β := by
  rw [aeval_def, eval₂_eq]
  refine wed_100.apply_sum_le.trans (Real.iSup_le (fun d => ?_) hβ)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  have h1 : v ((G.coeff d : ℤ) : K) ≤ 1 :=
    wed_100.apply_intCast_le_one (by simp) (by simp) (fun a => v.map_neg a)
  exact (mul_le_mul h1 (h d d.prop) (v.nonneg _) zero_le_one).trans_eq (one_mul β)

end Local

section absolute_value_sum_dedekind_condition

open AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

private lemma finite_nonarch_support_of_ne_zero {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| Function.ne_iff.mp hx
  suffices (fun v : nonarchAbsVal (K := K) ↦
      ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert this using 2 with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_)
      (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  exact Function.HasFiniteMulSupport.iSup fun j => hasFiniteMulSupport j.prop

private lemma archimedean_power_bound {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι → K}
    (hx : x ≠ 0) (z : ι' → K) (k : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (h_loc_1904 : ∀ v ∈ archAbsVal (K := K), ∀ j, v (z j) ≤ B * (⨆ i, v (x i)) ^ k)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ j, v (z j) ≤ (⨆ i, v (x i)) ^ k) :
    mulHeight z ≤ B ^ totalWeight K * mulHeight x ^ k := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ (one_le_mulHeight x))
  have := (Function.ne_iff.mp hz).nonempty
  have ThetaLevelHypotheses := finite_nonarch_support_of_ne_zero hx
  have complex_line_coefficient := finite_nonarch_support_of_ne_zero hz
  rw [Height.mulHeight_eq hz, Height.mulHeight_eq hx, mul_pow, ← mul_assoc]
  have e1 : B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k =
      ((archAbsVal (K := K)).map fun v => B * (⨆ i, v (x i)) ^ k).prod := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.map_const', Multiset.prod_replicate]
    rfl
  have hA : ((archAbsVal (K := K)).map fun v => ⨆ j, v (z j)).prod ≤
      B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k := by
    rw [e1]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v wed_100 => Real.iSup_le (h_loc_1904 v wed_100) (mul_nonneg (zero_le_one.trans hB)
        (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v _) _))
  have hN : ∏ᶠ v : nonarchAbsVal (K := K), ⨆ j, v.val (z j) ≤
      (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)) ^ k := by
    rw [finprod_pow ThetaLevelHypotheses]
    exact finprod_le_finprod₀ complex_line_coefficient (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (ThetaLevelHypotheses.pow k)
      fun v => Real.iSup_le (hnon v.val v.prop) (pow_nonneg
        (Real.iSup_nonneg_of_nonnegHomClass v.val _) _)
  exact mul_le_mul hA hN (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) (pow_nonneg
      (Multiset.prod_map_nonneg fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) _))

end absolute_value_sum_dedekind_condition

private lemma log_height_le_sum_coordinate_heights {K : Type} [Field K] [NumberField K] {σ : Type} [Fintype σ]
    (x : σ → K) :
    logHeight (fun o : Option σ => o.elim 1 x) ≤ ∑ i, logHeight ![(1 : K), x i] := by
  classical
  let f : Option σ → σ → Fin 2 := fun o a => o.elim 0 fun i => if a = i then 1 else 0
  have hY : (fun o : Option σ => o.elim 1 x) =
      (fun I : σ → Fin 2 => ∏ a, ![(1 : K), x a] (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [f]
    | some i =>
      simp only [Function.comp_apply, Option.elim_some, f]
      rw [Finset.prod_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
  rw [hY]
  refine (logHeight_comp_le _ _).trans (le_of_eq ?_)
  exact logHeight_fun_prod_eq (x := fun a => ![(1 : K), x a]) fun a h => by
    simpa using congr_fun h 0

private lemma log_height_aeval_le_4 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : Type) [Field K] [NumberField K] (x : σ → K),
      logHeight ![(1 : K), aeval x P] ≤
        finrank ℚ K * B + P.totalDegree * ∑ i, logHeight ![(1 : K), x i] := by
  classical
  set A : ℝ := ∑ d ∈ P.support, |(P.coeff d : ℝ)| with hA
  have h_ne_zero_861 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set B : ℝ := 1 + A with hB
  have hB1 : 1 ≤ B := by linarith
  refine ⟨Real.log B, Real.log_nonneg hB1, fun K _ _ x => ?_⟩
  set X : Option σ → K := fun o => o.elim 1 x with hX
  have h_loc_24386 : X ≠ 0 := fun h => one_ne_zero (congr_fun h none)
  set N := P.totalDegree
  have hM : ∀ v : AbsoluteValue K ℝ, 1 ≤ ⨆ o, v (X o) := fun v =>
    le_trans (by simp [X]) (Finite.le_ciSup (fun o => v (X o)) none)
  have hmono : ∀ v : AbsoluteValue K ℝ, ∀ d ∈ P.support,
      v (∏ i ∈ d.support, x i ^ d i) ≤ (⨆ o, v (X o)) ^ N := by
    intro v d hd
    have hM1 := hM v
    have hρ : ∀ i, v (x i) ≤ ⨆ o, v (X o) := fun i =>
      Finite.le_ciSup (fun o => v (X o)) (some i)
    refine (absolute_value_monomial_le v hρ d).trans ?_
    rw [Finset.prod_pow_eq_pow_sum]
    refine pow_le_pow_right₀ hM1 ?_
    have := MvPolynomial.le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  have h_loc_1904 : ∀ v ∈ AdmissibleAbsValues.archAbsVal (K := K), ∀ j,
      v (![(1 : K), aeval x P] j) ≤ B * (⨆ o, v (X o)) ^ N := by
    intro v _ j
    have hM1 := hM v
    have ten_101 : 1 ≤ (⨆ o, v (X o)) ^ N := one_le_pow₀ hM1
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_one]
      nlinarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine (archimedean_aeval_le_coeff_sum_mul v P x (hmono v)).trans ?_
      gcongr
      linarith
  have hnon : ∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := K), ∀ j,
      v (![(1 : K), aeval x P] j) ≤ (⨆ o, v (X o)) ^ N := by
    intro v wed_100 j
    have hM1 := hM v
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_one]
      exact one_le_pow₀ hM1
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact nonarchimedean_aeval_le (AdmissibleAbsValues.isNonarchimedean v wed_100) P x
        (pow_nonneg (zero_le_one.trans hM1) _) (hmono v)
  have h := archimedean_power_bound h_loc_24386 ![(1 : K), aeval x P] N hB1 h_loc_1904 hnon
  rw [totalWeight_eq_finrank] at h
  have hl : logHeight ![(1 : K), aeval x P] ≤ finrank ℚ K * Real.log B + N * logHeight X := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
    calc _ ≤ Real.log (B ^ finrank ℚ K * mulHeight X ^ N) := Real.log_le_log (mulHeight_pos _) h
      _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hX' := log_height_le_sum_coordinate_heights x
  exact hl.trans (by gcongr)

private lemma valuation_le_one_of_is_integral_of_bounded {K : Type} [Field K] [NumberField K]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x : K} (hx : IsIntegral ℤ x) :
    w.valuation K x ≤ 1 :=
  w.valuation_le_one (K := K) (⟨x, hx⟩ : 𝓞 K)

private lemma primitive_integral_coordinates_extension {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {ι : Type} {q : ℕ} (hq : q.Prime) (u : ι → L)
    (hint : ∀ a, IsIntegral ℤ (u a))
    (hprim : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal →
      ∃ a, w.valuation L (u a) = 1)
    (w' : IsDedekindDomain.HeightOneSpectrum (𝓞 L')) (hw' : (q : 𝓞 L') ∈ w'.asIdeal) :
    ∃ a, w'.valuation L' (algebraMap L L' (u a)) = 1 := by
  let φ : 𝓞 L →+* 𝓞 L' := algebraMap (𝓞 L) (𝓞 L')
  have hcoe : ∀ r : 𝓞 L, algebraMap (𝓞 L') L' (φ r) = algebraMap L L' (algebraMap (𝓞 L) L r) :=
    fun r => rfl
  have tan_101 : (q : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hmem : (q : 𝓞 L) ∈ w'.asIdeal.comap φ := by
    rw [Ideal.mem_comap, map_natCast]
    exact hw'
  have := w'.isPrime
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
    ⟨w'.asIdeal.comap φ, inferInstance, fun h => tan_101 (by rw [h] at hmem; simpa using hmem)⟩
  obtain ⟨a, ha⟩ := hprim w hmem
  refine ⟨a, ?_⟩
  let r : 𝓞 L := ⟨u a, (mem_integralClosure_iff ℤ L).mpr (hint a)⟩
  have hr : u a = algebraMap (𝓞 L) L r := rfl
  rw [hr, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem] at ha
  rw [hr, ← hcoe, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact ha

private lemma log_abs_number_field_discr_nonneg_1 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

private lemma sum_log_primes_eq (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∑ q ∈ (S.subtype Nat.Prime : Finset Nat.Primes), Real.log ((q : ℕ) : ℝ) =
      ∑ q ∈ S, Real.log (q : ℝ) := by
  rw [Finset.sum_subtype_eq_sum_filter (f := fun q : ℕ => Real.log (q : ℝ)),
    Finset.filter_true_of_mem hS]

private lemma eval_weighted_homogeneous_scale_3 {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {w : σ → ℕ} {n : ℕ} {φ : MvPolynomial σ R} (hφ : φ.IsWeightedHomogeneous w n) (c : A)
    (x : σ → A) : aeval (fun i => c ^ w i * x i) φ = c ^ n * aeval x φ := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = n := hφ (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← hw, Finsupp.weight_apply, Finsupp.sum]
  have he : ∑ i ∈ d.support, w i * d i = ∑ i ∈ d.support, d i • w i :=
    Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Nat.mul_comm]
  rw [he]
  ring

private lemma eval_scaled_coordinates (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) :
    aeval (𝒞.cone_coordinates s t y) (𝒞.W f) =
      algebraMap L L' s ^ 𝒞.k₁ * aeval (𝒞.extend_coordinates t y) (𝒞.W f) := by
  have h : 𝒞.cone_coordinates s t y =
      fun v => algebraMap L L' s ^ 𝒞.weighted_norm_mul_le v * 𝒞.extend_coordinates t y v := by
    funext v
    rcases v with a | j
    · simp [Cone.cone_coordinates, Cone.extend_coordinates, Cone.weighted_norm_mul_le, map_mul]
    · simp [Cone.cone_coordinates, Cone.extend_coordinates, Cone.weighted_norm_mul_le]
  rw [h]
  exact eval_weighted_homogeneous_scale_3 (𝒞.weighted_homogeneous_2 f) _ _

private lemma div_le_scaled_bound {h C X Y Z d a E Λ : ℝ} (hd : 0 < d) (h_loc_24386 : 0 ≤ X)
    (h_mem_1528 : 0 ≤ Y) (h_diff : 0 ≤ Z) (hh : h ≤ C * (X + Y + d * Z)) (hX : X / d ≤ a * Λ)
    (hY : Y / d ≤ E * Λ) (int_109 : Z ≤ E * Λ) : h / d ≤ |C| * (a + 2 * E) * Λ := by
  have h1 : h ≤ |C| * (X + Y + d * Z) :=
    hh.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have e : X + Y + d * Z = d * (X / d + Y / d + Z) := by field_simp
  rw [e] at h1
  have h2 : h / d ≤ |C| * (X / d + Y / d + Z) := by
    rw [div_le_iff₀ hd]
    linarith
  calc h / d ≤ |C| * (X / d + Y / d + Z) := h2
    _ ≤ |C| * (a * Λ + E * Λ + E * Λ) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    _ = |C| * (a + 2 * E) * Λ := by ring

private lemma sum_div_le_card_mul {ι : Type} [Fintype ι] {h : ι → ℝ} {d M : ℝ}
    (hb : ∀ i, h i / d ≤ M) : (∑ i, h i) / d ≤ Fintype.card ι * M := by
  rw [Finset.sum_div]
  calc ∑ i, h i / d ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i _ => hb i
    _ = Fintype.card ι * M := by simp

theorem dedekind_arithmetic_bound : number_field_ideal_condition_61 := by
  intro h_arg_12521 h_arg_8129 h_arg_10175 h_arg_7332 h_arg_366 𝒞 g d K C₀ a₀ α
  obtain ⟨c₀, complex_matrix_function_condition, hc₀, h_arg_12521⟩ := h_arg_12521 d
  obtain ⟨h_arg_847, h_loc_736⟩ := h_arg_8129 d 𝒞.θ
  obtain ⟨h_arg_6552, h_loc_23987⟩ := h_arg_8129 d 𝒞.Φ
  obtain ⟨finite_size_condition_1, hB⟩ := h_arg_10175 d g 𝒞.Φ
  obtain ⟨_, h_loc_3728⟩ := h_arg_7332 𝒞
  obtain ⟨lie_filtration_condition, hD⟩ := h_arg_366 𝒞 d
  choose analytic_continuity_principle_1 h_le_1305 h_mem_1894 using fun f => log_height_aeval_le_4 (𝒞.W f)
  obtain ⟨E, h_loc_1940, h_loc_3842, h_loc_9028⟩ : ∃ E : ℝ, 0 ≤ E ∧ K + |lie_filtration_condition| ≤ E ∧ C₀ + 1 ≤ E :=
    ⟨|K| + |lie_filtration_condition| + |C₀| + 1, by positivity, by linarith [le_abs_self K, abs_nonneg C₀],
      by linarith [le_abs_self C₀, abs_nonneg K, abs_nonneg lie_filtration_condition]⟩
  have h_loc_8656 : ∀ j, (𝒞.wt j : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) := fun j =>
    (Finset.single_le_sum (f := fun j => (𝒞.wt j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have h_loc_2980 : (1 : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hN : ∀ f, ((𝒞.W f).totalDegree : ℝ) ≤ ∑ f, ((𝒞.W f).totalDegree : ℝ) := fun f =>
    Finset.single_le_sum (f := fun f => ((𝒞.W f).totalDegree : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ f)
  have lie_103 : 0 ≤ ∑ f, ((𝒞.W f).totalDegree : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h_le_6666 : ∀ f, analytic_continuity_principle_1 f ≤ ∑ f, analytic_continuity_principle_1 f := fun f =>
    Finset.single_le_sum (f := analytic_continuity_principle_1) (fun f _ => h_le_1305 f) (Finset.mem_univ f)
  have h_le_5159 : 0 ≤ ∑ f, analytic_continuity_principle_1 f := Finset.sum_nonneg fun f _ => h_le_1305 f
  obtain ⟨h_loc_14391, h_loc_1433, h_le_217⟩ : ∃ h_loc_14391 : ℝ, h_loc_14391 = |complex_matrix_function_condition| * (0 + 2 * E) ∧ 0 ≤ h_loc_14391 :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (by linarith)⟩
  obtain ⟨SubspaceDivisorData, h_le_1259, h_le_3627⟩ : ∃ SubspaceDivisorData : ℝ, SubspaceDivisorData = |h_arg_847| * (Fintype.card 𝒞.θ * |C₀| + 2 * E) ∧ 0 ≤ SubspaceDivisorData :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (by positivity) (by linarith))⟩
  obtain ⟨val_166, h_loc_5678, h_le_2314⟩ : ∃ val_166 : ℝ, val_166 = (1 + ∑ j, (𝒞.wt j : ℝ)) * SubspaceDivisorData + |C₀| ∧ 0 ≤ val_166 :=
    ⟨_, rfl, add_nonneg (mul_nonneg (by linarith) h_le_3627) (abs_nonneg _)⟩
  obtain ⟨ExtendedAuxiliaryPolynomialBounds, h_loc_13343, h_le_7265⟩ : ∃ ExtendedAuxiliaryPolynomialBounds : ℝ, ExtendedAuxiliaryPolynomialBounds = ∑ f, analytic_continuity_principle_1 f +
      (∑ f, ((𝒞.W f).totalDegree : ℝ)) * (Fintype.card (𝒞.θ ⊕ 𝒞.η) * val_166) ∧ 0 ≤ ExtendedAuxiliaryPolynomialBounds :=
    ⟨_, rfl, add_nonneg h_le_5159 (mul_nonneg lie_103 (mul_nonneg (Nat.cast_nonneg _) h_le_2314))⟩
  obtain ⟨BoundedProjectionData, hCs, h_le_5865⟩ : ∃ BoundedProjectionData : ℝ, BoundedProjectionData = |h_arg_6552| * (Fintype.card 𝒞.Φ * ExtendedAuxiliaryPolynomialBounds + 2 * E) ∧ 0 ≤ BoundedProjectionData :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) h_le_7265)
      (by linarith))⟩
  obtain ⟨CA, hCA, h_le_8277⟩ : ∃ CA : ℝ, CA = |finite_size_condition_1| * (Fintype.card 𝒞.Φ * (BoundedProjectionData + ExtendedAuxiliaryPolynomialBounds) + 2 * E) ∧
      0 ≤ CA :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg h_le_5865 h_le_7265)) (by linarith))⟩
  refine ⟨c₀, h_loc_14391 + SubspaceDivisorData + val_166 + BoundedProjectionData + CA, hc₀, ?_⟩
  intro L L' _ _ _ _ _ t y D n S hlo_168 hvalid _ exists_ad_nilpotent_eigenvector_of_row_pairings hSp _ h_mem_2436
  obtain ⟨exists_weighted_homogeneous_monic_relation, hgen, hrel, -, exc_101, ⟨f₀, hf₀⟩, hdisc⟩ := hlo_168
  obtain ⟨-, -, hDs, -, -⟩ := hvalid
  have blo_104 : 0 ≤ number_field_family_height t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, number_field_family_height t + 1 = Λ := ⟨_, rfl⟩
  rw [hΛ] at exists_ad_nilpotent_eigenvector_of_row_pairings h_mem_2436 hdisc ⊢
  have h_le_4055 : 1 ≤ Λ := by linarith
  have h_le_3902 : 0 ≤ Λ := by linarith
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hfin : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have he : 1 ≤ finrank L L' := Module.finrank_pos
  have h_le_2137 : finrank ℚ L ≤ d :=
    le_trans (by rw [← hfin]; exact Nat.le_mul_of_pos_right _ he) exists_weighted_homogeneous_monic_relation
  have h_le_6417 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_le_7428 : (0 : ℝ) < finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have h_le_1308 := log_abs_number_field_discr_nonneg_1 L
  have h_le_5432 := log_abs_number_field_discr_nonneg_1 L'
  have h_loc_24591 : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ E * Λ :=
    hdisc.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg lie_filtration_condition]) h_le_3902)
  have h_mem_1776 : ∑ q ∈ S, Real.log (q : ℝ) + 1 ≤ E * Λ := by
    have h2 := mul_le_mul_of_nonneg_right h_loc_9028 h_le_3902
    nlinarith
  have h_loc_4693 : Real.log |(discr L' : ℝ)| / finrank ℚ L' ≤ E * Λ := by
    have h := hD L L' exists_weighted_homogeneous_monic_relation t y hgen hrel
    have hlt : logHeight t + finrank ℚ L = finrank ℚ L * Λ := by
      rw [← hΛ]
      unfold number_field_family_height
      field_simp
    have h_loc_13710 : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by exact_mod_cast hfin.symm
    have lie_bracket_eq_zero_of_ne : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast he
    have P : 0 ≤ finrank ℚ L * Λ := mul_nonneg h_le_6417.le h_le_3902
    have he0 : (0 : ℝ) ≤ finrank L L' := by linarith
    have A1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ h_le_6417).mp hdisc) he0
    have A2 := mul_le_mul_of_nonneg_right (le_abs_self lie_filtration_condition) P
    have root_pairing_trichotomy_2 := le_mul_of_one_le_right (mul_nonneg (abs_nonneg lie_filtration_condition) P) lie_bracket_eq_zero_of_ne
    have derivative_independence := mul_le_mul_of_nonneg_right h_loc_3842 (mul_nonneg P he0)
    rw [hlt] at h
    rw [div_le_iff₀ h_le_7428, h_loc_13710]
    linarith
  obtain ⟨S', hS'⟩ : ∃ S' : Finset Nat.Primes, S' = S.subtype Nat.Prime := ⟨_, rfl⟩
  have h_mem_1024 : ∑ q ∈ S', Real.log ((q : ℕ) : ℝ) = ∑ q ∈ S, Real.log (q : ℝ) := by
    subst hS'
    exact sum_log_primes_eq S hSp
  have h_loc_3907 : ∀ q (hq : q ∈ S), (⟨q, hSp q hq⟩ : Nat.Primes) ∈ S' := fun q hq => by
    subst hS'
    exact Finset.mem_subtype.mpr hq
  have h_diff : 0 ≤ ∑ q ∈ S, Real.log (q : ℝ) + 1 :=
    add_nonneg (Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg q) zero_le_one
  obtain ⟨θ, h_loc_10461, -, h_arg_6017, h_loc_5006⟩ := h_arg_12521 L h_le_2137 S'
  obtain ⟨θ', h_arg_12024, -, h_arg_10494, h_arg_8022⟩ := h_arg_12521 L' exists_weighted_homogeneous_monic_relation S'
  rw [h_mem_1024] at h_loc_5006 h_arg_8022
  have hu : (fun a => D.s * t a) ≠ 0 := fun h => (mul_ne_zero hDs exc_101) (congr_fun h a₀)
  obtain ⟨l, hlo_200, h_loc_24751, h_arg_9397, hlh⟩ := h_loc_736 L h_le_2137 (fun a => D.s * t a) hu S'
  rw [h_mem_1024] at hlh
  have hsS : ∀ a, IsIntegral ℤ (l * D.s * t a) := fun a => by
    simpa only [mul_assoc] using h_loc_24751 a
  set x := 𝒞.cone_coordinates (l * D.s) t y with hx
  have hWx : (fun f => aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hf₀
    have := congr_fun h f₀
    simp only [hx, eval_scaled_coordinates, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left
      (pow_ne_zero _ ((map_ne_zero _).mpr (mul_ne_zero hlo_200 hDs)))
  obtain ⟨σ, h_le_6533, h_loc_25045, h_arg_8448, h_le_7544⟩ := h_loc_23987 L' exists_weighted_homogeneous_monic_relation _ hWx S'
  rw [h_mem_1024] at h_le_7544
  have hω : (fun f => σ * aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hWx
    funext f
    have := congr_fun h f
    simpa [h_le_6533] using this
  obtain ⟨A, h_loc_16862, hAint, h_loc_8034⟩ := hB L' exists_weighted_homogeneous_monic_relation _ S' hω h_loc_25045 h_arg_8448
  rw [h_mem_1024] at h_loc_8034
  have h_mem_1551 : logHeight ![(1 : L), l] / finrank ℚ L ≤ SubspaceDivisorData * Λ := by
    have hb : ∀ a, logHeight ![(1 : L), D.s * t a] / finrank ℚ L ≤ |C₀| * Λ := fun a => by
      rw [← normalized_log_height_algebra_map_2 (L' := L')]
      exact (exists_ad_nilpotent_eigenvector_of_row_pairings (Sum.inl a)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) h_le_3902)
    have hX := sum_div_le_card_mul hb
    have h := div_le_scaled_bound h_le_6417 (Finset.sum_nonneg fun a _ => logHeight_nonneg _) h_le_1308
      h_diff hlh (a := Fintype.card 𝒞.θ * |C₀|) (by linarith) h_loc_24591 h_mem_1776
    rw [h_le_1259]
    exact h
  have h_loc_785 : logHeight ![(1 : L'), algebraMap L L' l] / finrank ℚ L' ≤ SubspaceDivisorData * Λ := by
    rw [normalized_log_height_algebra_map_2]
    exact h_mem_1551
  have h_loc_136 : ∀ v, logHeight ![(1 : L'), x v] / finrank ℚ L' ≤ val_166 * Λ := fun v => by
    have e : x v = algebraMap L L' l ^ 𝒞.weighted_norm_mul_le v * D.exi_109 t y v := by
      rcases v with a | j <;>
        simp [hx, Cone.cone_coordinates, WeightedCoefficientTable.exi_109, Cone.weighted_norm_mul_le, mul_pow, mul_assoc]
    have hw : (𝒞.weighted_norm_mul_le v : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) := by
      rcases v with a | j
      · simpa [Cone.weighted_norm_mul_le] using h_loc_2980
      · simpa [Cone.weighted_norm_mul_le] using h_loc_8656 j
    have h1 := log_height_mul_le (algebraMap L L' l ^ 𝒞.weighted_norm_mul_le v) (D.exi_109 t y v)
    rw [log_height_pair_pow] at h1
    have h2 := (div_le_iff₀ h_le_7428).mp (exists_ad_nilpotent_eigenvector_of_row_pairings v)
    have constraint_indicator_product := mul_le_mul_of_nonneg_left ((div_le_iff₀ h_le_7428).mp h_loc_785)
      (Nat.cast_nonneg (𝒞.weighted_norm_mul_le v))
    have joint_observable_filtration := mul_le_mul_of_nonneg_right hw (mul_nonneg (mul_nonneg h_le_3627 h_le_3902) h_le_7428.le)
    have binary_cubic_value_1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₀) h_le_3902)
      h_le_7428.le
    rw [e, div_le_iff₀ h_le_7428, h_loc_5678]
    linarith
  have hW : ∀ f, logHeight ![(1 : L'), aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ ExtendedAuxiliaryPolynomialBounds * Λ := fun f => by
    have h := h_mem_1894 f L' x
    have hs : (∑ v, logHeight ![(1 : L'), x v]) ≤
        Fintype.card (𝒞.θ ⊕ 𝒞.η) * (val_166 * Λ) * finrank ℚ L' := by
      have := sum_div_le_card_mul (d := (finrank ℚ L' : ℝ)) h_loc_136
      rwa [div_le_iff₀ h_le_7428] at this
    have extend_with_witnesses : ((𝒞.W f).totalDegree : ℝ) * (∑ v, logHeight ![(1 : L'), x v]) ≤
        (∑ f, ((𝒞.W f).totalDegree : ℝ)) * (Fintype.card (𝒞.θ ⊕ 𝒞.η) * (val_166 * Λ) * finrank ℚ L') :=
      mul_le_mul (hN f) hs (Finset.sum_nonneg fun v _ => logHeight_nonneg _) lie_103
    have G2 : (finrank ℚ L' : ℝ) * analytic_continuity_principle_1 f ≤ finrank ℚ L' * ((∑ f, analytic_continuity_principle_1 f) * Λ) :=
      mul_le_mul_of_nonneg_left ((h_le_6666 f).trans (le_mul_of_one_le_right h_le_5159 h_le_4055)) h_le_7428.le
    rw [div_le_iff₀ h_le_7428, h_loc_13343]
    linarith
  have h_loc_10511 : logHeight ![(1 : L'), σ] / finrank ℚ L' ≤ BoundedProjectionData * Λ := by
    have hX := sum_div_le_card_mul hW
    have h := div_le_scaled_bound h_le_7428 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) h_le_5432
      h_diff h_le_7544 (a := Fintype.card 𝒞.Φ * ExtendedAuxiliaryPolynomialBounds) (by linarith) h_loc_4693 h_mem_1776
    rw [hCs]
    exact h
  have h_loc_854 : ∀ f, logHeight ![(1 : L'), σ * aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ (BoundedProjectionData + ExtendedAuxiliaryPolynomialBounds) * Λ := fun f => by
    have h1 := log_height_mul_le σ (aeval x (𝒞.W f))
    have h2 := h_loc_10511
    have h3 := hW f
    rw [div_le_iff₀ h_le_7428] at h2 h3 ⊢
    linarith
  have h_le_13 : ∀ f, logHeight ![(1 : L'), A f] / finrank ℚ L' ≤ CA * Λ := fun f => by
    have hX := sum_div_le_card_mul h_loc_854
    have h := div_le_scaled_bound h_le_7428 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) h_le_5432
      h_diff (h_loc_8034 f) (a := Fintype.card 𝒞.Φ * (BoundedProjectionData + ExtendedAuxiliaryPolynomialBounds)) (by linarith) h_loc_4693 h_mem_1776
    rw [hCA]
    exact h
  have hle : ∀ {c : ℝ}, c ≤ h_loc_14391 + SubspaceDivisorData + val_166 + BoundedProjectionData + CA → c * Λ ≤ (h_loc_14391 + SubspaceDivisorData + val_166 + BoundedProjectionData + CA) * Λ :=
    fun hc => mul_le_mul_of_nonneg_right hc h_le_3902
  refine ⟨⟨θ', θ, l * D.s, σ⁻¹, A⟩, ⟨h_arg_12024, h_loc_10461, mul_ne_zero hlo_200 hDs, inv_ne_zero h_le_6533, ?_⟩,
    ⟨⟨θ, rfl, fun q hq => h_arg_6017 _ (h_loc_3907 q hq)⟩, ⟨θ', rfl, fun q hq => h_arg_10494 _ (h_loc_3907 q hq)⟩,
      fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ∑ f, A f * aeval x (𝒞.W f) ^ g = σ⁻¹ ^ g
    rw [inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← h_loc_16862, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by simp only [mul_pow]; ring
  · intro w hw
    refine ⟨fun a => valuation_le_one_of_is_integral_of_bounded w ((hsS a).algebraMap), ?_⟩
    exact primitive_integral_coordinates_extension (hSp q hq) (fun a => l * D.s * t a) hsS
      (fun w hw => (h_arg_9397 _ (h_loc_3907 q hq) w hw).imp fun a ha => by simpa only [mul_assoc] using ha)
      w hw
  · intro j w _
    exact valuation_le_one_of_is_integral_of_bounded w ((h_loc_3728 L L' t y hrel).1 (l * D.s) hsS j)
  · intro f w hw
    exact hAint f _ (h_loc_3907 q hq) w hw
  · intro w hw
    have h_loc_5205 : ∀ f, (⟨θ', θ, l * D.s, σ⁻¹, A⟩ : WeightedCoefficientTable 𝒞 L L').omega t y f =
        σ * aeval x (𝒞.W f) := fun f => by
      simp only [hx, WeightedCoefficientTable.omega, WeightedCoefficientTable.exi_109, div_inv_eq_mul, mul_comm]
    simp only [h_loc_5205]
    exact ⟨fun f => valuation_le_one_of_is_integral_of_bounded w (h_loc_25045 f), h_arg_8448 _ (h_loc_3907 q hq) w hw⟩
  · have h := div_le_scaled_bound h_le_7428 le_rfl h_le_5432 h_diff (X := 0) (C := complex_matrix_function_condition) (a := 0)
      (show logHeight ![(1 : L'), (θ' : L')] ≤ complex_matrix_function_condition * (0 + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact h_arg_8022)
      (by simp) h_loc_4693 h_mem_1776
    rw [← h_loc_1433] at h
    exact h.trans (hle (by linarith))
  · have h := div_le_scaled_bound h_le_6417 le_rfl h_le_1308 h_diff (X := 0) (C := complex_matrix_function_condition) (a := 0)
      (show logHeight ![(1 : L), (θ : L)] ≤ complex_matrix_function_condition * (0 + Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact h_loc_5006)
      (by simp) h_loc_24591 h_mem_1776
    rw [← h_loc_1433] at h
    exact h.trans (hle (by linarith))
  · show logHeight ![(1 : L), l * D.s / D.s] / finrank ℚ L ≤ _
    rw [mul_div_cancel_right₀ _ hDs]
    exact h_mem_1551.trans (hle (by linarith))
  · exact fun v => (h_loc_136 v).trans (hle (by linarith))
  · show logHeight ![(1 : L'), σ⁻¹] / finrank ℚ L' ≤ _
    rw [log_height_pair_inv]
    exact h_loc_10511.trans (hle (by linarith))
  · exact fun f => (h_le_13 f).trans (hle (by linarith))

end w_arith.AbelianHeights_1
