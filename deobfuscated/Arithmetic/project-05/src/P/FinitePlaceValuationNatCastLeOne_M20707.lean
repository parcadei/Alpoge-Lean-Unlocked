module
public import P.NumberFieldEstimate_M11679
public import P.FinitePlaceValuationNatCastLeOne_M50165
import P.DedekindNormConditionHolds_M50559

@[expose] public section

namespace IntegralModel

open NumberField IsDedekindDomain Module AbcStatement_1 Corollaries_1 Polynomial

def indexed_degree_growth_bound (c : ℕ → ℕ) (d k : ℕ) : ℕ :=
  (∑ j ∈ Finset.range (d * k ^ 2 + 1), c j) * (30 * (d * k ^ 2) ^ 6) + 1

theorem finite_set_bound_mono {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d k : ℕ) :
    indexed_degree_growth_bound c d k ≤ indexed_degree_growth_bound c' d k :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.sum_le_sum fun j _ => h j)) 1

private theorem sum_range_eq_rec (c : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, c j = Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]

theorem computable_binary_prime_bound {c : ℕ → ℕ} (hc : Computable c) :
    Computable₂ (indexed_degree_growth_bound c) := by
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have log_height_add_le_of_finrank_le : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hB : Computable fun p : ℕ × ℕ => p.1 * p.2 ^ 2 :=
    (hmul.comp Computable.fst (hmul.comp Computable.snd Computable.snd)).of_eq fun p => by ring
  have hS : Computable fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) (p.1 * p.2 ^ 2 + 1) :=
    Computable.nat_rec (log_height_add_le_of_finrank_le.comp hB (Computable.const 1)) (Computable.const 0)
      (log_height_add_le_of_finrank_le.comp (Computable.snd.comp Computable.snd)
        (hc.comp (Computable.fst.comp Computable.snd))).to₂
  have submodule_independence : Computable fun p : ℕ × ℕ => p.1 * p.2 ^ 2 * (p.1 * p.2 ^ 2) :=
    hmul.comp hB hB
  have h_loc_13110 : Computable fun p : ℕ × ℕ => 30 * (p.1 * p.2 ^ 2) ^ 6 :=
    (hmul.comp (Computable.const 30) (hmul.comp (hmul.comp submodule_independence submodule_independence) submodule_independence)).of_eq fun p => by ring
  refine (log_height_add_le_of_finrank_le.comp (hmul.comp hS h_loc_13110) (Computable.const 1)).of_eq fun p => ?_
  simp only [indexed_degree_growth_bound, sum_range_eq_rec]
section Local

variable {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))

private theorem valuation_le_one_of_is_integral_of_bounded {z : L} (hz : IsIntegral ℤ z) :
    v.valuation L z ≤ 1 :=
  v.valuation_le_one (K := L) (⟨z, hz⟩ : 𝓞 L)

private theorem finite_place_valuation_nat_cast_le_one (n : ℕ) : v.valuation L (n : L) ≤ 1 := by
  simpa using v.valuation_le_one (K := L) (n : 𝓞 L)

private theorem valuation_eval_le_one_of_coeff_le_one {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1)
    {z : L} (hz : v.valuation L z ≤ 1) : v.valuation L (p.eval z) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp i) (pow_le_one' hz _)

private theorem valuation_eval_near_simple_root {p : L[X]}
    (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1) {e x : L} (he : v.valuation L e ≤ 1)
    (hpe : p.eval e = 0) (hd : v.valuation L (p.derivative.eval e) = 1)
    (hxe : v.valuation L (x - e) < 1) : v.valuation L (p.eval x) = v.valuation L (x - e) := by
  set q := taylor e p
  set t := x - e
  have hq : ∀ i, v.valuation L (q.coeff i) ≤ 1 := fun i => by
    rw [taylor_coeff]
    refine valuation_eval_le_one_of_coeff_le_one v (fun n => ?_) he
    rw [hasseDeriv_coeff, map_mul]
    exact mul_le_one' (finite_place_valuation_nat_cast_le_one v _) (hp _)
  have h0 : q.coeff 0 = 0 := by rw [taylor_coeff_zero, hpe]
  have h1 : (divX q).coeff 0 = p.derivative.eval e := by rw [coeff_divX, taylor_coeff_one]
  have hx : p.eval x = q.eval t := by rw [taylor_eval, sub_add_cancel]
  have e1 : q.eval t = t * (divX q).eval t := by
    conv_lhs => rw [← X_mul_divX_add q]
    simp [h0]
  have e2 : (divX q).eval t = t * (divX (divX q)).eval t + p.derivative.eval e := by
    conv_lhs => rw [← X_mul_divX_add (divX q)]
    simp [h1]
  have hr : v.valuation L ((divX (divX q)).eval t) ≤ 1 :=
    valuation_eval_le_one_of_coeff_le_one v (fun i => by simpa [coeff_divX] using hq (i + 1 + 1)) hxe.le
  have hlt : v.valuation L (t * (divX (divX q)).eval t) < v.valuation L (p.derivative.eval e) := by
    rw [hd, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) hxe
  rw [hx, e1, e2, map_mul, Valuation.map_add_eq_of_lt_right _ hlt, hd, mul_one]


private theorem integral_outside_simple_root {T : Finset (HeightOneSpectrum (𝓞 L))} {p : L[X]}
    (hp : ∀ i, IsIntegral ℤ (p.coeff i)) {e x y : L} (he : IsIntegral ℤ e) (hpe : p.eval e = 0)
    (hd : ∀ v ∉ T, v.valuation L (p.derivative.eval e) = 1) (hx : is_integral_outside T x) {m : ℕ}
    (hy : y ≠ 0) (hxy : y ^ m = p.eval x) : height_one_prime_support_condition T m (x - e) := by
  intro v wed_100
  have hxe : x - e ≠ 0 := by
    rintro h
    rw [sub_eq_zero.mp h, hpe] at hxy
    exact hy (pow_eq_zero_iff'.mp hxy).1
  have hle : v.valuation L (x - e) ≤ 1 :=
    Valuation.map_sub_le _ (hx v wed_100) (valuation_le_one_of_is_integral_of_bounded v he)
  rcases hle.lt_or_eq with hlt | heq
  · refine ⟨y, hy, ?_⟩
    have key := valuation_eval_near_simple_root v
      (fun i => valuation_le_one_of_is_integral_of_bounded v (hp i)) (valuation_le_one_of_is_integral_of_bounded v he)
      hpe (hd v wed_100) hlt
    rw [← hxy] at key
    rw [map_div₀, key, div_self]
    exact (Valuation.ne_zero_iff _).mpr hxe
  · exact ⟨1, one_ne_zero, by simpa using heq⟩

end Local

section number_field_zeta_condition

private theorem hei_108 {L : Type} [Field L] [NumberField L] {ι : Type} (s : Finset ι)
    (g : ι → L) : ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [ht_add_le (g a) (∑ i ∈ s, g i)]

private theorem ht_nat_cast_le_log {L : Type} [Field L] [NumberField L] (n : ℕ) :
    ht (n : L) ≤ n := by
  have h := height_int_cast_1 (F := L) (n : ℤ)
  push_cast at h
  rw [h]
  have : (0 : ℝ) < max (n : ℝ) 1 := lt_max_of_lt_right one_pos
  calc Real.log (max |(n : ℝ)| 1) = Real.log (max (n : ℝ) 1) := by rw [Nat.abs_cast]
    _ ≤ max (n : ℝ) 1 - 1 := Real.log_le_sub_one_of_pos this
    _ ≤ n := by
      have := (n.cast_nonneg : (0 : ℝ) ≤ n)
      rw [sub_le_iff_le_add]
      exact max_le (by linarith) (by linarith)

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private theorem polynomial_height_nonneg_2 (f : F[X]) : 0 ≤ polynomial_height f :=
  Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _

private theorem coeff_height_le_of_root_bound (f : F[X]) (i : ℕ) : ht (f.coeff i) ≤ polynomial_height f := by
  rcases le_or_gt i f.natDegree with h | h
  · exact Finset.single_le_sum (f := fun j => ht (f.coeff j)) (fun j _ => ht_nonneg_of_number_field _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  · rw [coeff_eq_zero_of_natDegree_lt h, height_zero]
    exact polynomial_height_nonneg_2 f

private theorem height_derivative_at_root_le {f : F[X]} (hf : f.Monic) {k : ℕ} (hk : f.natDegree = k)
    (val_151 : 1 ≤ k) {ρ : L} (hρ : aeval ρ f = 0) :
    ht (aeval ρ (derivative f)) ≤ 3 * k ^ 2 * (1 + polynomial_height f) := by
  set H := polynomial_height f
  have hH := polynomial_height_nonneg_2 f
  have h_le_1549 : ht ρ ≤ H + 1 := by
    linarith [height_le_of_monic_root hf hρ, Real.log_two_lt_d9]
  have hlt : (derivative f).natDegree < k := hk ▸ natDegree_derivative_lt (by omega)
  rw [aeval_eq_sum_range' hlt]
  refine (hei_108 _ _).trans ?_
  have h_loc_5629 : ∀ i ∈ Finset.range k,
      ht ((derivative f).coeff i • ρ ^ i) + Real.log 2 ≤ H + k + k * (H + 1) + 1 := by
    intro i hi
    have hi' : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hi).le
    rw [Algebra.smul_def, coeff_derivative]
    have h1 := height_mul_le_2 (algebraMap F L (f.coeff (i + 1) * (i + 1))) (ρ ^ i)
    rw [height_algebra_map, ht_pow] at h1
    have h2 := height_mul_le_2 (f.coeff (i + 1)) ((i : F) + 1)
    have h3 : ht ((i : F) + 1) ≤ k := by
      have := ht_nat_cast_le_log (L := F) (i + 1)
      push_cast at this
      have : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Finset.mem_range.mp hi
      push_cast at this
      linarith
    have h4 := coeff_height_le_of_root_bound f (i + 1)
    have h5 : (i : ℝ) * ht ρ ≤ k * (H + 1) :=
      mul_le_mul hi' h_le_1549 (ht_nonneg_of_number_field ρ) (by positivity)
    linarith [Real.log_two_lt_d9]
  refine (Finset.sum_le_sum h_loc_5629).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast val_151
  have h_le_515 : (k : ℝ) ≤ k ^ 2 := by nlinarith
  have h_loc_3057 : (k : ℝ) * H ≤ k ^ 2 * H := mul_le_mul_of_nonneg_right h_le_515 hH
  nlinarith

end number_field_zeta_condition

section analytic_image_condition_3

variable {F : Type} [Field F] [NumberField F]

private theorem log_abs_number_field_discr_nonneg_1 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast this

omit [NumberField F] in
private theorem is_integral_of_monic_root_1 {L : Type} [Field L] [NumberField L] [Algebra F L]
    {f : F[X]} (h_monic_17 : f.Monic) (exists_weighted_homogeneous_monic_relation : f.natDegree ≠ 0) (hint : ∀ i, IsIntegral ℤ (f.coeff i))
    {ρ : L} (hρ : aeval ρ f = 0) : IsIntegral ℤ ρ :=
  IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := f.map (algebraMap F L)) (h_monic_17.map _)
    (by rwa [natDegree_map]) (by rw [eval_map_algebraMap, hρ]; exact isIntegral_zero)
    (fun i => by rw [coeff_map]; exact (hint i).algebraMap)

private theorem transform_degree_parameter_estimate {lL h_loc_24946 h H₁ : ℝ} {n transform_generated_degree B : ℕ} (hn : n ≤ B) (hd : transform_generated_degree ≤ B)
    (hB : 1 ≤ B) (h_loc_4966 : 0 ≤ h_loc_24946) (log_height_linear_family : 0 ≤ h) (hh : h ≤ H₁) (hH₁ : 1 ≤ H₁)
    (exists_square_parameter_configuration : lL ≤ n * h_loc_24946 + 2 * transform_generated_degree * (n : ℝ) ^ 2 * ((transform_generated_degree * n + 1) * h + 1)) :
    lL ≤ B * h_loc_24946 + 6 * (B : ℝ) ^ 5 * H₁ := by
  have hn' : (n : ℝ) ≤ B := by exact_mod_cast hn
  have hd' : (transform_generated_degree : ℝ) ≤ B := by exact_mod_cast hd
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h1 : (n : ℝ) * h_loc_24946 ≤ B * h_loc_24946 := mul_le_mul_of_nonneg_right hn' h_loc_4966
  have h2 : 2 * transform_generated_degree * (n : ℝ) ^ 2 * ((transform_generated_degree * n + 1) * h + 1) ≤
      2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) := by
    gcongr
  have h3 : (B * B + 1 : ℝ) * H₁ + 1 ≤ 3 * (B : ℝ) ^ 2 * H₁ := by
    have h_loc_20404 : (1 : ℝ) ≤ (B : ℝ) ^ 2 := one_le_pow₀ hB'
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ H₁) h_loc_20404
    nlinarith
  have h4 : 2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) ≤ 2 * B * (B : ℝ) ^ 2 * (3 * B ^ 2 * H₁) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

private theorem squarefree_integral_polynomial_estimate (h_le_7493 : log_discr_bound_of_primitive_element) {c : ℕ → ℝ}
    (hc : ∀ D, uniform_degree_estimate D (c D)) {k : ℕ} (hk : 2 ≤ k) {f : F[X]} (h_monic_17 : f.Monic)
    (exists_weighted_homogeneous_monic_relation : f.natDegree = k) (hsq : Squarefree f) (hint : ∀ i, IsIntegral ℤ (f.coeff i))
    (S : Finset (HeightOneSpectrum (𝓞 F))) {m : ℕ} (hm : 3 ≤ m) {x y : F}
    (hx : is_integral_outside S x) (hy : y ≠ 0) (hxy : y ^ m = f.eval x) :
    ∃ D ≤ finrank ℚ F * k ^ 2, ht x ≤ |c D| * (30 * ((finrank ℚ F * k ^ 2 : ℕ) : ℝ) ^ 6 *
      (1 + polynomial_height f + Real.log |(discr F : ℝ)| + finite_prime_weight S)) := by
  classical
  set d := finrank ℚ F with hd
  set H := polynomial_height f with h_arg_11003
  set number_field_log_bound := Real.log |(discr F : ℝ)| with h_le_8600
  set B := d * k ^ 2 with h_arg_4920
  have hH : 0 ≤ H := polynomial_height_nonneg_2 f
  have h_le_6620 : 0 ≤ number_field_log_bound := log_abs_number_field_discr_nonneg_1 F
  have exists_normalized_moment_derivative : 1 ≤ d := Module.finrank_pos
  have h_le_515 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have matrix_comparison_of_local_data : f.natDegree ≠ 0 := by omega
  obtain ⟨L₁, _, _, _, e₁, he₁, h_loc_3529, hn₁⟩ := exists_simple_root_extension (f := f) (by omega)
  have h_loc_18376 : IsRoot (f.map (algebraMap F L₁)) e₁ := by
    simpa [IsRoot] using he₁
  set g := f.map (algebraMap F L₁) /ₘ (X - C e₁) with hg
  have hfg : (X - C e₁) * g = f.map (algebraMap F L₁) := mul_divByMonic_eq_iff_isRoot.mpr h_loc_18376
  have h_le_1675 : g.natDegree = k - 1 := by
    rw [hg, natDegree_divByMonic _ (monic_X_sub_C e₁), natDegree_map, exists_weighted_homogeneous_monic_relation, natDegree_X_sub_C]
  have has_independent_restrictions : g.eval e₁ ≠ 0 := by
    have h := hsep.aeval_derivative_ne_zero he₁
    rw [← eval_map_algebraMap, ← derivative_map, ← hfg] at h
    simpa [derivative_mul] using h
  obtain ⟨L, _, _, _, e₂, he₂, h_arg_12316, hn₂⟩ := exists_simple_root_extension (f := g) (by omega)
  let _ : Algebra F L := ((algebraMap L₁ L).comp (algebraMap F L₁)).toAlgebra
  have : IsScalarTower F L₁ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set E₁ := algebraMap L₁ L e₁ with h_arg_6232
  have h_loc_9427 : aeval E₁ f = 0 := by rw [aeval_algebraMap_apply, he₁, map_zero]
  have h_loc_11752 : aeval e₂ f = 0 := by
    rw [← aeval_map_algebraMap L₁, ← hfg, map_mul, he₂, mul_zero]
  have eva_108 : E₁ ≠ e₂ := by
    intro h
    apply has_independent_restrictions
    have h' : aeval E₁ g = 0 := h ▸ he₂
    rw [aeval_algebraMap_apply, coe_aeval_eq_eval] at h'
    exact (map_eq_zero _).mp h'
  have h_loc_13947 : IsIntegral ℤ E₁ := is_integral_of_monic_root_1 h_monic_17 matrix_comparison_of_local_data hint h_loc_9427
  have h_loc_3562 : IsIntegral ℤ e₂ := is_integral_of_monic_root_1 h_monic_17 matrix_comparison_of_local_data hint h_loc_11752
  have h_loc_3792 : finrank ℚ L₁ = d * finrank F L₁ := (Module.finrank_mul_finrank ℚ F L₁).symm
  have h_le_6417 : finrank ℚ L = finrank ℚ L₁ * finrank L₁ L :=
    (Module.finrank_mul_finrank ℚ L₁ L).symm
  have h_le_8330 : finrank F L₁ ≤ k := exists_weighted_homogeneous_monic_relation ▸ hn₁
  have h_le_3609 : finrank L₁ L ≤ k := by omega
  have h_le_8512 : finrank ℚ L₁ ≤ B := by
    rw [h_loc_3792, h_arg_4920]; exact Nat.mul_le_mul_left d (h_le_8330.trans h_le_515)
  have h_loc_16078 : finrank ℚ L ≤ B := by
    rw [h_le_6417, h_loc_3792, h_arg_4920, pow_two, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left d h_le_8330) h_le_3609
  have hH₁ : 1 ≤ H + 1 := by linarith
  have h_le_7564 : ht e₁ ≤ H + 1 := by
    linarith [height_le_of_monic_root h_monic_17 he₁, Real.log_two_lt_d9]
  have h_le_8799 : ht E₁ ≤ H + 1 := by
    linarith [height_le_of_monic_root h_monic_17 h_loc_9427, Real.log_two_lt_d9]
  have h_le_8836 : ht e₂ ≤ H + 1 := by
    linarith [height_le_of_monic_root h_monic_17 h_loc_11752, Real.log_two_lt_d9]
  have h_loc_9379 : Real.log |(discr L₁ : ℝ)| ≤ B * number_field_log_bound + 6 * (B : ℝ) ^ 5 * (H + 1) :=
    transform_degree_parameter_estimate (h_le_8330.trans (h_le_515.trans (Nat.le_mul_of_pos_left _ exists_normalized_moment_derivative)))
      (Nat.le_mul_of_pos_right d (by positivity)) hB1 h_le_6620 (ht_nonneg_of_number_field _) h_le_7564 hH₁
      (h_le_7493 F L₁ e₁ h_loc_3529)
  have hDL : Real.log |(discr L : ℝ)| ≤
      B * Real.log |(discr L₁ : ℝ)| + 6 * (B : ℝ) ^ 5 * (H + 1) :=
    transform_degree_parameter_estimate (h_le_3609.trans (h_le_515.trans (Nat.le_mul_of_pos_left _ exists_normalized_moment_derivative))) h_le_8512 hB1
      (log_abs_number_field_discr_nonneg_1 L₁) (ht_nonneg_of_number_field _) h_le_8836 hH₁ (h_le_7493 L₁ L e₂ h_arg_12316)
  set d₁ := aeval E₁ (derivative f)
  set d₂ := aeval e₂ (derivative f)
  have hd₁ : d₁ ≠ 0 := hsep.aeval_derivative_ne_zero h_loc_9427
  have hd₂ : d₂ ≠ 0 := hsep.aeval_derivative_ne_zero h_loc_11752
  set T := primes_above L S ∪ (prime_support d₁ ∪ prime_support d₂) with hT
  have h_loc_15221 : finite_prime_weight T ≤ finite_prime_weight S + 2 * ht d₁ + 2 * ht d₂ := by
    have := (ideal_bound_union_le (primes_above L S) (prime_support d₁ ∪ prime_support d₂)).trans
      (add_le_add (prime_weight_above_le S) ((ideal_bound_union_le _ _).trans
        (add_le_add (ideal_height_le_twice_height d₁) (ideal_height_le_twice_height d₂))))
    linarith
  have h_loc_23910 := height_derivative_at_root_le h_monic_17 exists_weighted_homogeneous_monic_relation (by omega) h_loc_9427
  have h_loc_9830 := height_derivative_at_root_le h_monic_17 exists_weighted_homogeneous_monic_relation (by omega) h_loc_11752
  set p := f.map (algebraMap F L)
  have h_loc_11633 : ∀ i, IsIntegral ℤ (p.coeff i) := fun i => by
    rw [coeff_map]; exact (hint i).algebraMap
  have hxL : is_integral_outside T (algebraMap F L x) := fun v wed_100 =>
    is_integral_outside.prime_support_algebra_map hx v fun h => wed_100 (Finset.mem_union_left _ h)
  have hyL : algebraMap F L y ≠ 0 := (_root_.map_ne_zero _).mpr hy
  have h_loc_3041 : algebraMap F L y ^ m = p.eval (algebraMap F L x) := by
    rw [← map_pow, hxy, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
  have hunit : ∀ {z : L} (hz : z ≠ 0), ∀ v ∉ prime_support z, v.valuation L z = 1 :=
    fun hz v wed_100 => not_not.mp fun h => wed_100 ((mem_valuation_support_iff hz).mpr h)
  have h_loc_19456 : height_one_prime_support_condition T m (algebraMap F L x - E₁) :=
    integral_outside_simple_root h_loc_11633 h_loc_13947 (by rw [eval_map_algebraMap, h_loc_9427])
      (fun v wed_100 => by
        rw [derivative_map, eval_map_algebraMap]
        exact hunit hd₁ v fun h => wed_100 (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
      hxL hyL h_loc_3041
  have h_loc_18837 : height_one_prime_support_condition T m (algebraMap F L x - e₂) :=
    integral_outside_simple_root h_loc_11633 h_loc_3562 (by rw [eval_map_algebraMap, h_loc_11752])
      (fun v wed_100 => by
        rw [derivative_map, eval_map_algebraMap]
        exact hunit hd₂ v fun h => wed_100 (Finset.mem_union_right _ (Finset.mem_union_right _ h)))
      hxL hyL h_loc_3041
  have h_loc_7303 : ∀ {e : L}, aeval e f = 0 → algebraMap F L x ≠ e := by
    intro e he h
    rw [h, eval_map_algebraMap, he] at h_loc_3041
    exact hyL (pow_eq_zero_iff'.mp h_loc_3041).1
  have htwo := hc (finrank ℚ L) L rfl T m E₁ e₂ (algebraMap F L x) hm h_loc_13947 h_loc_3562 eva_108 hxL
    (h_loc_7303 h_loc_9427) (h_loc_7303 h_loc_11752) h_loc_19456 h_loc_18837
  rw [height_algebra_map] at htwo
  refine ⟨finrank ℚ L, h_loc_16078, ?_⟩
  set Q := 1 + ht E₁ + ht e₂ + Real.log |(discr L : ℝ)| + finite_prime_weight T
  have h_ne_zero_368 : 0 ≤ Q := by
    have := finite_place_sum_nonneg T
    have := log_abs_number_field_discr_nonneg_1 L
    have := ht_nonneg_of_number_field E₁
    have := ht_nonneg_of_number_field e₂
    positivity
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have valuation_condition_of_analytic_hypotheses : ((k : ℝ)) ^ 2 ≤ B := by
    have : k ^ 2 ≤ B := Nat.le_mul_of_pos_left _ exists_normalized_moment_derivative
    exact_mod_cast this
  have submodule_independence : (B : ℝ) ≤ B ^ 6 := le_self_pow₀ hB' (by norm_num)
  have h_loc_15250 : (B : ℝ) ^ 2 ≤ B ^ 6 := pow_le_pow_right₀ hB' (by norm_num)
  have matrix_submodule_bound : (B : ℝ) ^ 5 ≤ B ^ 6 := pow_le_pow_right₀ hB' (by norm_num)
  have hN := finite_place_sum_nonneg S
  have hQ : Q ≤ 30 * (B : ℝ) ^ 6 * (1 + H + number_field_log_bound + finite_prime_weight S) := by
    have h1 : (B : ℝ) * Real.log |(discr L₁ : ℝ)| ≤ B * (B * number_field_log_bound + 6 * (B : ℝ) ^ 5 * (H + 1)) :=
      mul_le_mul_of_nonneg_left h_loc_9379 (by positivity)
    have h2 : (B : ℝ) ^ 2 * number_field_log_bound ≤ B ^ 6 * number_field_log_bound := mul_le_mul_of_nonneg_right h_loc_15250 h_le_6620
    have h3 : (B : ℝ) ^ 5 * (H + 1) ≤ B ^ 6 * (H + 1) := mul_le_mul_of_nonneg_right matrix_submodule_bound (by linarith)
    have h4 : (k : ℝ) ^ 2 * (1 + H) ≤ B ^ 6 * (1 + H) :=
      mul_le_mul_of_nonneg_right (valuation_condition_of_analytic_hypotheses.trans submodule_independence) (by linarith)
    have h5 : finite_prime_weight S ≤ B ^ 6 * finite_prime_weight S := le_mul_of_one_le_left hN (hB'.trans submodule_independence)
    have abv_100 : (1 : ℝ) ≤ B ^ 6 := hB'.trans submodule_independence
    nlinarith
  calc ht x ≤ c (finrank ℚ L) * Q := htwo
    _ ≤ |c (finrank ℚ L)| * Q := mul_le_mul_of_nonneg_right (le_abs_self _) h_ne_zero_368
    _ ≤ _ := by
      rw [show ((d * k ^ 2 : ℕ) : ℝ) = B from rfl]
      exact mul_le_mul_of_nonneg_left hQ (abs_nonneg _)

end analytic_image_condition_3

theorem binary_prime_bound_of_unary {c : ℕ → ℕ} (hc : prime_polynomial_bound_spec_1 c) :
    prime_polynomial_height_bound_spec (indexed_degree_growth_bound c) := by
  intro d k hk F _ _ hF f h_monic_17 exists_weighted_homogeneous_monic_relation hsq hint S m x y hm hx _ hxy
  subst hF
  have hc' : ∀ D, uniform_degree_estimate D ((c D : ℕ) : ℝ) := hc
  set B := finrank ℚ F * k ^ 2 with h_arg_4920
  set sc := ∑ j ∈ Finset.range (B + 1), ((c j : ℕ) : ℝ) with aev_102
  have hconst : ((indexed_degree_growth_bound c (finrank ℚ F) k : ℕ) : ℝ) =
      sc * (30 * ((B : ℕ) : ℝ) ^ 6) + 1 := by
    simp only [indexed_degree_growth_bound, aev_102, h_arg_4920]
    push_cast
    ring
  rw [hconst]
  set R := 1 + polynomial_height f + Real.log |(discr F : ℝ)| + finite_prime_weight S
  have hR : 1 ≤ R := by
    have := polynomial_height_nonneg_2 f
    have := log_abs_number_field_discr_nonneg_1 F
    have := finite_place_sum_nonneg S
    linarith
  have hC : 0 ≤ sc * (30 * ((B : ℕ) : ℝ) ^ 6) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  rcases eq_or_ne y 0 with rfl | hy
  · have scaled_root_bound : aeval x f = 0 := by
      have thr_100 : 3 ≤ m := hm
      rw [coe_aeval_eq_eval, ← hxy, zero_pow (by omega)]
    have h := height_le_of_monic_root (L := F) h_monic_17 scaled_root_bound
    have : ht x ≤ R := by linarith [Real.log_two_lt_d9, log_abs_number_field_discr_nonneg_1 F, finite_place_sum_nonneg S]
    nlinarith
  · obtain ⟨D, hD, hb⟩ := squarefree_integral_polynomial_estimate dedekind_norm_condition_holds_1 (c := fun j => ((c j : ℕ) : ℝ)) hc' hk h_monic_17
      exists_weighted_homogeneous_monic_relation hsq hint S hm hx hy hxy
    rw [Nat.abs_cast] at hb
    have h_ne_zero_817 : ((c D : ℕ) : ℝ) ≤ sc :=
      Finset.single_le_sum (f := fun j => ((c j : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hD))
    have h_le_6153 : 0 ≤ 30 * ((B : ℕ) : ℝ) ^ 6 * R := by
      have : (0 : ℝ) ≤ R := by linarith
      positivity
    calc ht x ≤ ((c D : ℕ) : ℝ) * (30 * ((B : ℕ) : ℝ) ^ 6 * R) := hb
      _ ≤ sc * (30 * ((B : ℕ) : ℝ) ^ 6 * R) := mul_le_mul_of_nonneg_right h_ne_zero_817 h_le_6153
      _ ≤ _ := by nlinarith

end IntegralModel
