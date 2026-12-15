module
public import P.NumberFieldEstimate_M11679
public import P.DedekindArithmeticEstimateHolds_M54912
import P.ValuationEqExpNegCount_M31468
import P.DedekindNormConditionHolds_M50559

@[expose] public section

namespace IntegralModel

open AbcStatement_1 Corollaries_1 Polynomial
open NumberField IsDedekindDomain Module

def triple_step_prime_bound (c : ℕ → ℕ) (d : ℕ) : ℕ :=
  let step : (ℕ → ℕ) → ℕ → ℕ := fun b n => (b n + b (2 * n)) * (3 + 16 * n * (n + 1))
  37 * step (step (step c)) d + 1

private def iterated_degree_bound_4 (b : ℕ → ℕ) (n : ℕ) : ℕ := (b n + b (2 * n)) * (3 + 16 * n * (n + 1))

private lemma dedekind_bound_eq_mul (c : ℕ → ℕ) (d : ℕ) :
    triple_step_prime_bound c d = 37 * iterated_degree_bound_4 (iterated_degree_bound_4 (iterated_degree_bound_4 c)) d + 1 := rfl

private lemma arithmetic_bound_mono_3 {b b' : ℕ → ℕ} (h : ∀ n, b n ≤ b' n) (n : ℕ) :
    iterated_degree_bound_4 b n ≤ iterated_degree_bound_4 b' n :=
  Nat.mul_le_mul_right _ (Nat.add_le_add (h n) (h (2 * n)))

theorem dedekind_degree_bound_mono {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d : ℕ) :
    triple_step_prime_bound c d ≤ triple_step_prime_bound c' d := by
  rw [dedekind_bound_eq_mul, dedekind_bound_eq_mul]
  have h3 := arithmetic_bound_mono_3 (arithmetic_bound_mono_3 (arithmetic_bound_mono_3 h)) d
  omega

private lemma computable_iterated_degree_bound_3 {b : ℕ → ℕ} (hb : Computable b) :
    Computable (iterated_degree_bound_4 b) := by
  have log_height_add_le_of_finrank_le : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have h2 : Computable fun n : ℕ => 2 * n := hmul.comp (Computable.const 2) Computable.id
  exact hmul.comp (log_height_add_le_of_finrank_le.comp hb (hb.comp h2))
    (log_height_add_le_of_finrank_le.comp (Computable.const 3)
      (hmul.comp (hmul.comp (Computable.const 16) Computable.id)
        (log_height_add_le_of_finrank_le.comp Computable.id (Computable.const 1))))

theorem computable_prime_bound_transfer {c : ℕ → ℕ} (hc : Computable c) :
    Computable (triple_step_prime_bound c) := by
  have h := computable_iterated_degree_bound_3 (computable_iterated_degree_bound_3 (computable_iterated_degree_bound_3 hc))
  have e : triple_step_prime_bound c = fun d => 37 * iterated_degree_bound_4 (iterated_degree_bound_4 (iterated_degree_bound_4 c)) d + 1 :=
    funext (dedekind_bound_eq_mul c)
  rw [e]
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 37) h) (Computable.const 1)

section Helpers

variable {F : Type} [Field F] [NumberField F]

private lemma valuation_le_one_of_is_integral_of_bounded (v : HeightOneSpectrum (𝓞 F)) {e : F}
    (he : IsIntegral ℤ e) : v.valuation F e ≤ 1 :=
  v.valuation_le_one (K := F) (⟨e, he⟩ : 𝓞 F)

private lemma integral_outside_sub_integral {S : Finset (HeightOneSpectrum (𝓞 F))} {x e : F}
    (hx : is_integral_outside S x) (he : IsIntegral ℤ e) : is_integral_outside S (x - e) := fun v wed_100 =>
  ((v.valuation F).map_sub x e).trans (max_le (hx v wed_100) (valuation_le_one_of_is_integral_of_bounded v he))

private lemma log_abs_number_field_discr_nonneg_1 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

private lemma one_le_valuation_sub_of_separated {v : HeightOneSpectrum (𝓞 F)} {x e e' : F}
    (h : v.valuation F (e - e') = 1) (h1 : v.valuation F (x - e) < 1) :
    1 ≤ v.valuation F (x - e') := by
  by_contra h2
  have hle := (v.valuation F).map_sub (x - e') (x - e)
  rw [show x - e' - (x - e) = e - e' by ring, h] at hle
  exact absurd hle (not_le.mpr (max_lt (not_le.mp h2) h1))

private lemma exists_normalized_local_coordinates {T : Finset (HeightOneSpectrum (𝓞 F))}
    {a y z₁ z₂ z₃ : F} (hy : y ≠ 0) (heq : y ^ 2 = a * (z₁ * z₂ * z₃))
    (h : ∀ v ∉ T, v.valuation F a = 1 ∧ v.valuation F z₁ ≤ 1 ∧ v.valuation F z₂ ≤ 1 ∧
      v.valuation F z₃ ≤ 1 ∧
        (v.valuation F z₁ < 1 → 1 ≤ v.valuation F z₂ ∧ 1 ≤ v.valuation F z₃)) :
    height_one_prime_support_condition T 2 z₁ := by
  intro v wed_100
  obtain ⟨ha, h1, h2, h3, hc⟩ := h v wed_100
  by_cases hz : v.valuation F z₁ < 1
  · obtain ⟨h2', h_loc_24669⟩ := hc hz
    refine ⟨y, hy, ?_⟩
    have hyv : v.valuation F (y ^ 2) = v.valuation F z₁ := by
      rw [heq, map_mul, map_mul, map_mul, ha, le_antisymm h2 h2', le_antisymm h3 h_loc_24669]
      simp
    have hy0 : v.valuation F (y ^ 2) ≠ 0 := by simp [hy]
    rw [map_div₀, ← hyv, div_self hy0]
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [one_pow, div_one]
    exact le_antisymm h1 (not_lt.mp hz)

end Helpers

private def uniform_ideal_estimate_1 (j n : ℕ) (c : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = n →
    ∀ (T : Finset (HeightOneSpectrum (𝓞 K))) (x : K) (e k β : Fin 3 → K),
      (∀ i, IsIntegral ℤ (e i)) → Function.Injective e → is_integral_outside T x →
      (∀ i, x - e i = k i * β i ^ 2) → {i | k i ≠ 1}.ncard ≤ j →
      ht x ≤ c * (1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + finite_prime_weight T + ∑ i, ht (k i))

private lemma exists_nonneg_height_constant {c : ℕ → ℕ} (hS : prime_polynomial_bound_spec c) (n : ℕ) :
    uniform_ideal_estimate_1 0 n (c n) := by
  intro K _ _ hn T x e k β he hinj hx hk hj
  have val_151 : ∀ i, k i = 1 := by
    intro i
    by_contra h
    have h0 : {i | k i ≠ 1}.ncard = 0 := by omega
    rw [Set.ncard_eq_zero] at h0
    exact (Set.eq_empty_iff_forall_notMem.mp h0 i) h
  have hβ : ∀ i, β i ^ 2 = x - e i := fun i => by rw [hk i, val_151 i, one_mul]
  have h_mem_2083 : ∀ i, is_integral_outside T (β i) := fun i =>
    is_integral_outside.integral_outside_of_pow two_pos (by rw [hβ i]; exact integral_outside_sub_integral hx (he i))
  have h := hS n K hn T (e 0) (e 1) (e 2) x (β 0) (β 1) (β 2) (he 0) (he 1) (he 2)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (h_mem_2083 0) (h_mem_2083 1) (h_mem_2083 2)
    (hβ 0) (hβ 1) (hβ 2)
  have hD := log_abs_number_field_discr_nonneg_1 K
  have hT := finite_place_sum_nonneg T
  have lie_bracket_eq_zero_of_ne : ∀ i, 0 ≤ ht (e i) := fun i => ht_nonneg_of_number_field _
  have hk' : 0 ≤ ∑ i, ht (k i) := Finset.sum_nonneg fun i _ => ht_nonneg_of_number_field _
  simp only [Fin.sum_univ_three] at hk' ⊢
  calc ht x ≤ c n * (1 + ht (e 0) + ht (e 1) + ht (e 2) + Real.log |(discr K : ℝ)| +
        finite_prime_weight T) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

private lemma exists_height_bound_succ {j : ℕ} {b : ℕ → ℕ} (hj : ∀ n, uniform_ideal_estimate_1 j n (b n)) (n : ℕ) :
    uniform_ideal_estimate_1 (j + 1) n (iterated_degree_bound_4 b n) := by
  have hD := dedekind_norm_condition_holds_1
  have hcast : (iterated_degree_bound_4 b n : ℝ) = ((b n : ℝ) + b (2 * n)) * (3 + 16 * n * (n + 1)) := by
    simp only [iterated_degree_bound_4]
    push_cast
    ring
  rw [hcast]
  have h₁ := hj n
  have h₂ := hj (2 * n)
  have hc₁ : (0 : ℝ) ≤ b n := Nat.cast_nonneg _
  have hc₂ : (0 : ℝ) ≤ b (2 * n) := Nat.cast_nonneg _
  set c₁ : ℝ := (b n : ℝ)
  set c₂ : ℝ := (b (2 * n) : ℝ)
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := n.cast_nonneg
  have hM : (1 : ℝ) ≤ 3 + 16 * n * (n + 1) := by nlinarith
  intro K _ _ hn T x e k β he hinj hx hk hcard
  have h_loc_18421 := log_abs_number_field_discr_nonneg_1 K
  have hT := finite_place_sum_nonneg T
  have hE : 0 ≤ ∑ i, ht (e i) := Finset.sum_nonneg fun i _ => ht_nonneg_of_number_field _
  have hKs : 0 ≤ ∑ i, ht (k i) := Finset.sum_nonneg fun i _ => ht_nonneg_of_number_field _
  by_cases szp_100 : ∀ i, k i = 1
  · have hc0 : {i | k i ≠ 1}.ncard ≤ j := by
      have h0 : {i | k i ≠ 1} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i hi => hi (szp_100 i)
      simp [h0]
    calc ht x ≤ c₁ * (1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + finite_prime_weight T +
          ∑ i, ht (k i)) := h₁ K hn T x e k β he hinj hx hk hc0
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        nlinarith
  push Not at szp_100
  obtain ⟨i₀, hi₀⟩ := szp_100
  obtain ⟨L, _, _, _, ρ, hρ, hadj, exists_weighted_homogeneous_monic_relation⟩ :=
    exists_simple_root_extension (f := X ^ 2 - C (k i₀)) (by rw [natDegree_X_pow_sub_C]; norm_num)
  rw [natDegree_X_pow_sub_C] at exists_weighted_homogeneous_monic_relation
  have h_le_2977 : ρ ^ 2 = algebraMap K L (k i₀) := by
    simpa [sub_eq_zero] using hρ
  have : Module.Finite K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hm1 : 1 ≤ finrank K L := Module.finrank_pos
  have four_mul_sq_le_size : finrank ℚ L = n * finrank K L := by rw [← Module.finrank_mul_finrank ℚ K L, hn]
  let k' : Fin 3 → L := Function.update (fun i => algebraMap K L (k i)) i₀ 1
  let β' : Fin 3 → L :=
    Function.update (fun i => algebraMap K L (β i)) i₀ (ρ * algebraMap K L (β i₀))
  have hk' : ∀ i, algebraMap K L x - algebraMap K L (e i) = k' i * β' i ^ 2 := by
    intro i
    by_cases hi : i = i₀
    · rw [hi]
      simp only [k', β', Function.update_self]
      rw [← map_sub, hk i₀, map_mul, map_pow, mul_pow, h_le_2977]
      ring
    · simp only [k', β', Function.update_of_ne hi]
      rw [← map_sub, hk i, map_mul, map_pow]
  have h_loc_11165 : {i | k' i ≠ 1}.ncard ≤ j := by
    have hsub : {i | k' i ≠ 1} ⊆ {i | k i ≠ 1} \ {i₀} := by
      intro i hi
      by_cases h : i = i₀
      · rw [h] at hi
        simp [k'] at hi
      · simp only [k', Function.update_of_ne h, ne_eq, Set.mem_ofPred_eq] at hi
        refine ⟨fun h' => hi (by rw [h', map_one]), h⟩
    calc _ ≤ ({i | k i ≠ 1} \ {i₀}).ncard := Set.ncard_le_ncard hsub
      _ = _ := Set.ncard_sdiff_singleton_of_mem hi₀
      _ ≤ j := by omega
  have hfe : ∀ i, IsIntegral ℤ (algebraMap K L (e i)) := fun i =>
    (he i).map (algebraMap K L).toIntAlgHom
  have h_inj_67 : Function.Injective (fun i => algebraMap K L (e i)) :=
    (algebraMap K L).injective.comp hinj
  have hx' : is_integral_outside (primes_above L T) (algebraMap K L x) := hx.prime_support_algebra_map
  have h_mem_1944 := finite_place_sum_nonneg (primes_above L T)
  have hDL := log_abs_number_field_discr_nonneg_1 L
  have hle_121 : ∑ i, ht (algebraMap K L (e i)) = ∑ i, ht (e i) := by simp only [height_algebra_map]
  have h_le_3789 : ∑ i, ht (k' i) ≤ ∑ i, ht (k i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i = i₀
    · rw [hi]
      simp only [k', Function.update_self, height_singleton_le]
      exact ht_nonneg_of_number_field _
    · simp only [k', Function.update_of_ne hi, height_algebra_map, le_refl]
  have h_le_3996 : 0 ≤ ∑ i, ht (k' i) := Finset.sum_nonneg fun i _ => ht_nonneg_of_number_field _
  have hL : ht (algebraMap K L x) ≤ (c₁ + c₂) * (1 + ∑ i, ht (algebraMap K L (e i)) +
      Real.log |(discr L : ℝ)| + finite_prime_weight (primes_above L T) + ∑ i, ht (k' i)) := by
    have h_loc_12207 : 0 ≤ 1 + ∑ i, ht (algebraMap K L (e i)) + Real.log |(discr L : ℝ)| +
        finite_prime_weight (primes_above L T) + ∑ i, ht (k' i) := by linarith
    rcases (show finrank K L = 1 ∨ finrank K L = 2 by omega) with hm | hm
    · refine (h₁ L (by rw [four_mul_sq_le_size, hm, mul_one]) (primes_above L T) (algebraMap K L x)
        (fun i => algebraMap K L (e i)) k' β' hfe h_inj_67 hx' hk' h_loc_11165).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) h_loc_12207
    · refine (h₂ L (by rw [four_mul_sq_le_size, hm, mul_comm]) (primes_above L T) (algebraMap K L x)
        (fun i => algebraMap K L (e i)) k' β' hfe h_inj_67 hx' hk' h_loc_11165).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) h_loc_12207
  have h_le_1549 : ht ρ ≤ ∑ i, ht (k i) := by
    have h2 := ht_pow ρ 2
    rw [h_le_2977, height_algebra_map] at h2
    have := ht_nonneg_of_number_field ρ
    have := Finset.single_le_sum (f := fun i => ht (k i)) (fun i _ => ht_nonneg_of_number_field _)
      (Finset.mem_univ i₀)
    push_cast at h2
    linarith
  have h_lt_505 := ht_nonneg_of_number_field ρ
  have hdisc : Real.log |(discr L : ℝ)| ≤
      2 * Real.log |(discr K : ℝ)| + 8 * n * ((2 * n + 1) * ht ρ + 1) := by
    have h := hD K L ρ hadj
    rw [hn] at h
    rcases (show finrank K L = 1 ∨ finrank K L = 2 by omega) with hm | hm
    · rw [hm] at h
      push_cast at h
      nlinarith [mul_nonneg form_nonneg_of_mem h_lt_505, mul_nonneg (mul_nonneg form_nonneg_of_mem form_nonneg_of_mem) h_lt_505]
    · rw [hm] at h
      push_cast at h
      nlinarith
  rw [height_algebra_map, hle_121] at hL
  have h_loc_12667 := prime_weight_above_le (L := L) T
  set B := 1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + finite_prime_weight T + ∑ i, ht (k i) with hB
  have hB1 : 1 ≤ B := by linarith
  have h_loc_9582 : 8 * n * ((2 * n + 1) * ht ρ) ≤ 8 * n * ((2 * n + 1) * B) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)
  have h_loc_20698 : 8 * (n : ℝ) ≤ 8 * n * B := by nlinarith
  have h_loc_12207 : 1 + ∑ i, ht (e i) + Real.log |(discr L : ℝ)| + finite_prime_weight (primes_above L T) +
      ∑ i, ht (k' i) ≤ (3 + 16 * n * (n + 1)) * B := by nlinarith
  calc ht x ≤ _ := hL
    _ ≤ (c₁ + c₂) * ((3 + 16 * n * (n + 1)) * B) :=
      mul_le_mul_of_nonneg_left h_loc_12207 (by linarith)
    _ = _ := by ring


theorem prime_bound_transfer {c : ℕ → ℕ} (hc : prime_polynomial_bound_spec c) :
    polynomial_bound_condition_10 (triple_step_prime_bound c) := by
  intro d
  have hR := height_one_discriminant_estimate
  have h_loc_21546 : uniform_ideal_estimate_1 3 d (iterated_degree_bound_4 (iterated_degree_bound_4 (iterated_degree_bound_4 c)) d) :=
    exists_height_bound_succ (exists_height_bound_succ (exists_height_bound_succ (exists_nonneg_height_constant hc))) d
  obtain ⟨c, hc, hQ, hcs⟩ : ∃ c' : ℝ, 0 ≤ c' ∧ uniform_ideal_estimate_1 3 d c' ∧
      ((triple_step_prime_bound c d : ℕ) : ℝ) = 37 * c' + 1 :=
    ⟨_, Nat.cast_nonneg _, h_loc_21546, by rw [dedekind_bound_eq_mul]; push_cast; ring⟩
  rw [hcs]
  intro F _ _ hd S a e₁ e₂ e₃ x y ha he₁ he₂ h_le_5059 h12 h13 h23 hx hy heq
  have hD0 := log_abs_number_field_discr_nonneg_1 F
  have hS0 := finite_place_sum_nonneg S
  have ha0 := ht_nonneg_of_number_field a
  have h_le_3985 := ht_nonneg_of_number_field e₁
  have h_loc_9398 := ht_nonneg_of_number_field e₂
  have h_loc_21131 := ht_nonneg_of_number_field e₃
  set B := 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + finite_prime_weight S with hB
  have hB1 : 1 ≤ B := by linarith
  have h_loc_13642 : 0 ≤ c * B := mul_nonneg hc (by linarith)
  by_cases hx1 : x = e₁
  · rw [hx1]; nlinarith
  by_cases hx2 : x = e₂
  · rw [hx2]; nlinarith
  by_cases hx3 : x = e₃
  · rw [hx3]; nlinarith
  classical
  set T := S ∪ prime_support a ∪ prime_support (e₁ - e₂) ∪ prime_support (e₁ - e₃) ∪
    prime_support (e₂ - e₃) with h_arg_14208
  have hy0 : y ≠ 0 := by
    have eva_108 : a * ((x - e₁) * (x - e₂) * (x - e₃)) ≠ 0 := by
      simp [ha, sub_ne_zero, hx1, hx2, hx3]
    rintro rfl
    exact eva_108 (by rw [← heq]; ring)
  have hloc : ∀ v ∉ T, v.valuation F a = 1 ∧ v.valuation F (x - e₁) ≤ 1 ∧
      v.valuation F (x - e₂) ≤ 1 ∧ v.valuation F (x - e₃) ≤ 1 ∧
      v.valuation F (e₁ - e₂) = 1 ∧ v.valuation F (e₁ - e₃) = 1 ∧
      v.valuation F (e₂ - e₃) = 1 := by
    intro v wed_100
    simp only [h_arg_14208, Finset.mem_union, not_or] at wed_100
    obtain ⟨⟨⟨⟨h_mem_1658, hva⟩, h_loc_13680⟩, h_loc_20928⟩, h_loc_9600⟩ := wed_100
    exact ⟨not_not.mp ((mem_valuation_support_iff ha).not.mp hva), integral_outside_sub_integral hx he₁ v h_mem_1658,
      integral_outside_sub_integral hx he₂ v h_mem_1658, integral_outside_sub_integral hx h_le_5059 v h_mem_1658,
      not_not.mp ((mem_valuation_support_iff (sub_ne_zero.mpr h12)).not.mp h_loc_13680),
      not_not.mp ((mem_valuation_support_iff (sub_ne_zero.mpr h13)).not.mp h_loc_20928),
      not_not.mp ((mem_valuation_support_iff (sub_ne_zero.mpr h23)).not.mp h_loc_9600)⟩
  have h_loc_19456 : height_one_prime_support_condition T 2 (x - e₁) := exists_normalized_local_coordinates hy0 heq fun v wed_100 => by
    obtain ⟨hva, h1, h2, h3, hypersurface_presentation_fst_snd, h_loc_2434, -⟩ := hloc v wed_100
    exact ⟨hva, h1, h2, h3, fun hl => ⟨one_le_valuation_sub_of_separated hypersurface_presentation_fst_snd hl, one_le_valuation_sub_of_separated h_loc_2434 hl⟩⟩
  have h_loc_18837 : height_one_prime_support_condition T 2 (x - e₂) :=
    exists_normalized_local_coordinates (z₂ := x - e₁) (z₃ := x - e₃) hy0 (by rw [heq]; ring)
      fun v wed_100 => by
        obtain ⟨hva, h1, h2, h3, hypersurface_presentation_fst_snd, -, h_loc_10939⟩ := hloc v wed_100
        rw [Valuation.map_sub_swap] at hypersurface_presentation_fst_snd
        exact ⟨hva, h2, h1, h3, fun hl =>
          ⟨one_le_valuation_sub_of_separated hypersurface_presentation_fst_snd hl, one_le_valuation_sub_of_separated h_loc_10939 hl⟩⟩
  have h_loc_4165 : height_one_prime_support_condition T 2 (x - e₃) :=
    exists_normalized_local_coordinates (z₂ := x - e₁) (z₃ := x - e₂) hy0 (by rw [heq]; ring)
      fun v wed_100 => by
        obtain ⟨hva, h1, h2, h3, -, h_loc_2434, h_loc_10939⟩ := hloc v wed_100
        rw [Valuation.map_sub_swap] at h_loc_2434 h_loc_10939
        exact ⟨hva, h3, h1, h2, fun hl =>
          ⟨one_le_valuation_sub_of_separated h_loc_2434 hl, one_le_valuation_sub_of_separated h_loc_10939 hl⟩⟩
  obtain ⟨k₁, β₁, -, hk₁, -, h_arg_10314⟩ := hR F T 2 (x - e₁) (by norm_num) (sub_ne_zero.mpr hx1) h_loc_19456
  obtain ⟨k₂, β₂, -, hk₂, -, h_arg_7911⟩ := hR F T 2 (x - e₂) (by norm_num) (sub_ne_zero.mpr hx2) h_loc_18837
  obtain ⟨k₃, β₃, -, hk₃, -, h_arg_7458⟩ := hR F T 2 (x - e₃) (by norm_num) (sub_ne_zero.mpr hx3) h_loc_4165
  norm_num at h_arg_10314 h_arg_7911 h_arg_7458
  have h_loc_6446 : is_integral_outside T x := fun v wed_100 => hx v fun h => wed_100 (by simp [h_arg_14208, h])
  have hinj : Function.Injective ![e₁, e₂, e₃] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      first
      | exact h12 hij | exact h13 hij | exact h23 hij
      | exact h12 hij.symm | exact h13 hij.symm | exact h23 hij.symm
  have hcard : {i | ![k₁, k₂, k₃] i ≠ 1}.ncard ≤ 3 :=
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ])
  have h := hQ F hd T x ![e₁, e₂, e₃] ![k₁, k₂, k₃] ![β₁, β₂, β₃]
    (by intro i; fin_cases i <;> assumption) hinj h_loc_6446
    (by intro i; fin_cases i <;> simpa) hcard
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  have hT : finite_prime_weight T ≤ finite_prime_weight S + 2 * ht a + 2 * ht (e₁ - e₂) + 2 * ht (e₁ - e₃) +
      2 * ht (e₂ - e₃) := by
    have u1 := ideal_bound_union_le (S ∪ prime_support a ∪ prime_support (e₁ - e₂) ∪
      prime_support (e₁ - e₃)) (prime_support (e₂ - e₃))
    have mem_subfield_of_algebraic_sequence := ideal_bound_union_le (S ∪ prime_support a ∪ prime_support (e₁ - e₂))
      (prime_support (e₁ - e₃))
    have triple_sub_one_mul_eq_zero := ideal_bound_union_le (S ∪ prime_support a) (prime_support (e₁ - e₂))
    have u4 := ideal_bound_union_le S (prime_support a)
    have p1 := ideal_height_le_twice_height a
    have p2 := ideal_height_le_twice_height (e₁ - e₂)
    have projection_eq_of_bracket_eq_zero := ideal_height_le_twice_height (e₁ - e₃)
    have transpose_mul_form_eq_form_mul := ideal_height_le_twice_height (e₂ - e₃)
    linarith
  have h_loc_9940 := height_sub_le_1 e₁ e₂
  have h_loc_20328 := height_sub_le_1 e₁ e₃
  have h_loc_19026 := height_sub_le_1 e₂ e₃
  have h_loc_5194 := Real.log_two_lt_d9
  have h_loc_13357 : Real.log |(discr F : ℝ)| = Real.log (discr F : ℝ) := Real.log_abs _
  have adj_101 := finite_place_sum_nonneg T
  have h_loc_22689 : 1 + (ht e₁ + ht e₂ + ht e₃) + Real.log |(discr F : ℝ)| + finite_prime_weight T +
      (ht k₁ + ht k₂ + ht k₃) ≤ 37 * B := by linarith
  calc ht x ≤ _ := h
    _ ≤ c * (37 * B) := mul_le_mul_of_nonneg_left h_loc_22689 hc
    _ ≤ (37 * c + 1) * B := by nlinarith

end IntegralModel
