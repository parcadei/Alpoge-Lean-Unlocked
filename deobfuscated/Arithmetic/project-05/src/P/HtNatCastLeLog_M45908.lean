module
public import P.DedekindConditionOfLocalHypotheses_M15260
public import P.HeightMulLe_M99787
public import P.HeightAlgebraMap_M65979
public import P.ExistsSimpleRootExtension_M33373

@[expose] public section

namespace Corollaries_1.uniform_hyperelliptic_point_bound

open NumberField IsDedekindDomain Module Polynomial AbcStatement_1

section Helpers

theorem log_abs_number_field_discr_nonneg_1 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

theorem valuation_le_one_of_is_integral_of_bounded {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) {z : L} (hz : IsIntegral ℤ z) : v.valuation L z ≤ 1 :=
  v.valuation_le_one (⟨z, hz⟩ : 𝓞 L)

theorem is_integral_of_monic_relation {L : Type} [Field L] [NumberField L] {p : L[X]} (hm : p.Monic)
    (hp : ∀ i, IsIntegral ℤ (p.coeff i)) {e : L} (he : p.eval e = 0) : IsIntegral ℤ e := by
  have hl : p ∈ lifts (algebraMap (𝓞 L) L) :=
    (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  obtain ⟨g, hg, -, hgm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  have : IsIntegral (𝓞 L) e := ⟨g, hgm, by rw [← eval_map, hg, he]⟩
  exact isIntegral_trans (R := ℤ) (A := 𝓞 L) e this

theorem is_integral_eval_of_coeff {L : Type} [Field L] {p : L[X]} (hp : ∀ i, IsIntegral ℤ (p.coeff i))
    {z : L} (hz : IsIntegral ℤ z) : IsIntegral ℤ (p.eval z) := by
  rw [eval_eq_sum_range]
  exact IsIntegral.sum _ fun i _ => (hp i).mul (hz.pow i)

theorem integral_outside_mono {K : Type} [Field K] [NumberField K]
    {S T : Finset (HeightOneSpectrum (𝓞 K))} {x : K} (h : is_integral_outside S x) (hST : S ⊆ T) :
    is_integral_outside T x :=
  fun v wed_100 => h v fun h' => wed_100 (hST h')

theorem right_eq_one_of_mul_eq_one {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 := by
  by_contra eva_108
  have hlt : a < 1 := lt_of_le_of_ne ha eva_108
  have : a * b < 1 := by
    calc a * b ≤ a * 1 := by gcongr
      _ = a := mul_one a
      _ < 1 := hlt
  exact absurd h this.ne

theorem valuation_eval_le_one_of_coeff_le_one {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1) {t : L}
    (ht : v.valuation L t ≤ 1) : v.valuation L (p.eval t) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp i) (pow_le_one' ht i)

end Helpers


section Taylor

variable {L : Type} [Field L] [NumberField L]

theorem valuation_eval_near_simple_root_1 (v : HeightOneSpectrum (𝓞 L)) {p : L[X]}
    (hp : ∀ i, IsIntegral ℤ (p.coeff i)) {e x : L} (he : IsIntegral ℤ e) (hr : p.eval e = 0)
    (hd : v.valuation L (p.derivative.eval e) = 1)
    (hlt : v.valuation L (x - e) < 1) : v.valuation L (p.eval x) = v.valuation L (x - e) := by
  set q := taylor e p with hq
  set R := divX (divX q)
  set t := x - e
  have tangent_size_one_of_height_axioms : divX q = R * X + C (q.coeff 1) := by
    rw [← divX_mul_X_add (divX q), coeff_divX]
  have h_loc_5649 : q = (R * X + C (q.coeff 1)) * X + C (q.coeff 0) := by
    rw [← tangent_size_one_of_height_axioms, divX_mul_X_add]
  have log_height_nat_cast_le_finrank_mul : ∀ m : ℕ, IsIntegral ℤ (m : L) := fun m => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := L) (x := (m : ℤ))
  have hcoeff : ∀ n, IsIntegral ℤ (q.coeff n) := fun n => by
    rw [hq, taylor_coeff]
    refine is_integral_eval_of_coeff (fun i => ?_) he
    rw [hasseDeriv_coeff]
    exact (log_height_nat_cast_le_finrank_mul _).mul (hp _)
  have hR : ∀ n, v.valuation L (R.coeff n) ≤ 1 := fun n => by
    simp only [R, coeff_divX]
    exact valuation_le_one_of_is_integral_of_bounded v (hcoeff _)
  have hx : p.eval x = (R.eval t * t + p.derivative.eval e) * t := by
    have h1 : q.eval t = p.eval x := by rw [hq, taylor_eval, sub_add_cancel]
    have h2 : q.eval t = (R.eval t * t + q.coeff 1) * t + q.coeff 0 := by
      conv_lhs => rw [h_loc_5649]
      simp
    rw [← h1, h2, hq, taylor_coeff_zero, taylor_coeff_one, hr, add_zero]
  have h_loc_7742 : v.valuation L (R.eval t * t) < v.valuation L (p.derivative.eval e) := by
    rw [hd, map_mul]
    calc v.valuation L (R.eval t) * v.valuation L t ≤ 1 * v.valuation L t := by
          gcongr
          exact valuation_eval_le_one_of_coeff_le_one v hR hlt.le
      _ < 1 := by rw [one_mul]; exact hlt
  rw [hx, map_mul, Valuation.map_add_eq_of_lt_right _ h_loc_7742, hd, one_mul]

end Taylor

section Tower

theorem simple_extension_estimate (hD : log_discr_bound_of_primitive_element) {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (ρ : L) (hgen : IntermediateField.adjoin K ({ρ} : Set L) = ⊤)
    {D k : ℕ} (hK : finrank ℚ K ≤ D) (hm : finrank K L ≤ k) {α Q : ℝ} (hQ : 1 ≤ Q)
    (hdisc : Real.log |(discr K : ℝ)| ≤ α * Q) (hρ : ht ρ ≤ Q) :
    Real.log |(discr L : ℝ)| ≤ (k * α + 2 * D * (k : ℝ) ^ 2 * (D * k + 2)) * Q := by
  have h := hD K L ρ hgen
  have hK' : (finrank ℚ K : ℝ) ≤ D := by exact_mod_cast hK
  have hm' : (finrank K L : ℝ) ≤ k := by exact_mod_cast hm
  have h0 := log_abs_number_field_discr_nonneg_1 K
  have h_lt_505 : 0 ≤ ht ρ := ht_nonneg_of_number_field ρ
  have h1 : (finrank K L : ℝ) * Real.log |(discr K : ℝ)| ≤ k * (α * Q) :=
    mul_le_mul hm' hdisc h0 (Nat.cast_nonneg k)
  have h2 : 2 * (finrank ℚ K : ℝ) * (finrank K L : ℝ) ^ 2 *
      ((finrank ℚ K * finrank K L + 1) * ht ρ + 1) ≤
      2 * (D : ℝ) * (k : ℝ) ^ 2 * ((D * k + 1) * Q + Q) := by
    gcongr
  nlinarith

noncomputable def towerConst_1 (D k : ℕ) : ℝ :=
  let α₁ : ℝ := k * 1 + 2 * D * (k : ℝ) ^ 2 * (D * k + 2)
  let α₂ : ℝ := k * α₁ + 2 * (D * k : ℕ) * (k : ℝ) ^ 2 * ((D * k : ℕ) * k + 2)
  k * α₂ + 2 * (D * k * k : ℕ) * (k : ℝ) ^ 2 * ((D * k * k : ℕ) * k + 2)

end Tower

section Tower

theorem exists_extension_of_height_bounds (hD : log_discr_bound_of_primitive_element) {F : Type} [Field F] [NumberField F] {f : F[X]}
    (hfm : f.Monic) (hk : 3 ≤ f.natDegree) {Q : ℝ} (hQ : 1 ≤ Q)
    (hDF : Real.log |(discr F : ℝ)| ≤ Q) (hH : polynomial_height f + Real.log 2 ≤ Q) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (e₁ e₂ e₃ : L) (g : L[X]),
      f.map (algebraMap F L) = (X - C e₁) * ((X - C e₂) * ((X - C e₃) * g)) ∧
      finrank ℚ L ≤ finrank ℚ F * f.natDegree * f.natDegree * f.natDegree ∧
      Real.log |(discr L : ℝ)| ≤ towerConst_1 (finrank ℚ F) f.natDegree * Q := by
  set k := f.natDegree with h_arg_1200
  set d := finrank ℚ F
  obtain ⟨L₁, _, _, _, e₁, he₁, h_le_961, h_loc_10892⟩ := exists_simple_root_extension (f := f) (by omega)
  set f₁ := f.map (algebraMap F L₁) with h_arg_3550
  have hr₁ : IsRoot f₁ e₁ := by
    rw [IsRoot, h_arg_3550, eval_map, ← aeval_def]; exact he₁
  set g₁ := f₁ /ₘ (X - C e₁)
  have hf₁ : f₁ = (X - C e₁) * g₁ := (mul_divByMonic_eq_iff_isRoot.2 hr₁).symm
  have hg₁ : g₁.natDegree = k - 1 := by
    rw [natDegree_divByMonic _ (monic_X_sub_C e₁), h_arg_3550, natDegree_map, natDegree_X_sub_C]
  obtain ⟨L₂, _, _, _, e₂, he₂, h_arg_2541, h_le_4438⟩ := exists_simple_root_extension (f := g₁) (by omega)
  let _ : Algebra F L₂ := ((algebraMap L₁ L₂).comp (algebraMap F L₁)).toAlgebra
  set f₂ := g₁.map (algebraMap L₁ L₂) with h_arg_1480
  have hr₂ : IsRoot f₂ e₂ := by
    rw [IsRoot, h_arg_1480, eval_map, ← aeval_def]; exact he₂
  set g₂ := f₂ /ₘ (X - C e₂)
  have hf₂ : f₂ = (X - C e₂) * g₂ := (mul_divByMonic_eq_iff_isRoot.2 hr₂).symm
  have hg₂ : g₂.natDegree = k - 2 := by
    rw [natDegree_divByMonic _ (monic_X_sub_C e₂), h_arg_1480, natDegree_map, natDegree_X_sub_C, hg₁]
    omega
  obtain ⟨L₃, _, _, _, e₃, h_le_5059, h_arg_10832, h_loc_2844⟩ := exists_simple_root_extension (f := g₂) (by omega)
  let _ : Algebra F L₃ := ((algebraMap L₂ L₃).comp (algebraMap F L₂)).toAlgebra
  set f₃ := g₂.map (algebraMap L₂ L₃) with h_arg_437
  have hr₃ : IsRoot f₃ e₃ := by
    rw [IsRoot, h_arg_437, eval_map, ← aeval_def]; exact h_le_5059
  set g₃ := f₃ /ₘ (X - C e₃)
  have hf₃ : f₃ = (X - C e₃) * g₃ := (mul_divByMonic_eq_iff_isRoot.2 hr₃).symm
  have hF₂ : f.map (algebraMap F L₂) = (X - C (algebraMap L₁ L₂ e₁)) * ((X - C e₂) * g₂) := by
    have : f.map (algebraMap F L₂) = f₁.map (algebraMap L₁ L₂) := by
      rw [h_arg_3550, map_map]; rfl
    rw [this, hf₁, Polynomial.map_mul, ← h_arg_1480, hf₂]
    simp
  have h_loc_4493 : f.map (algebraMap F L₃) = (X - C (algebraMap L₂ L₃ (algebraMap L₁ L₂ e₁))) *
      ((X - C (algebraMap L₂ L₃ e₂)) * ((X - C e₃) * g₃)) := by
    have : f.map (algebraMap F L₃) = (f.map (algebraMap F L₂)).map (algebraMap L₂ L₃) := by
      rw [map_map]; rfl
    rw [this, hF₂, Polynomial.map_mul, Polynomial.map_mul, ← h_arg_437, hf₃]
    simp
  have h_loc_19540 : aeval e₂ f = 0 := by
    rw [aeval_def, ← eval_map, hF₂]
    simp
  have h_loc_14021 : aeval e₃ f = 0 := by
    rw [aeval_def, ← eval_map, h_loc_4493]
    simp
  have hd₁ : finrank ℚ L₁ ≤ d * k := by
    rw [← Module.finrank_mul_finrank ℚ F L₁]
    exact Nat.mul_le_mul_left _ h_loc_10892
  have hd₂ : finrank ℚ L₂ ≤ d * k * k := by
    rw [← Module.finrank_mul_finrank ℚ L₁ L₂]
    exact Nat.mul_le_mul hd₁ (h_le_4438.trans (by omega))
  have hd₃ : finrank ℚ L₃ ≤ d * k * k * k := by
    rw [← Module.finrank_mul_finrank ℚ L₂ L₃]
    exact Nat.mul_le_mul hd₂ (h_loc_2844.trans (by omega))
  have hΔ₁ := simple_extension_estimate hD e₁ h_le_961 (D := d) (k := k) le_rfl h_loc_10892 hQ (α := 1)
    (by rw [one_mul]; exact hDF) ((height_le_of_monic_root hfm he₁).trans hH)
  have h_loc_5479 := simple_extension_estimate hD e₂ h_arg_2541 (D := d * k) (k := k) hd₁ (h_le_4438.trans (by omega)) hQ
    hΔ₁ ((height_le_of_monic_root hfm h_loc_19540).trans hH)
  have h_loc_13144 := simple_extension_estimate hD e₃ h_arg_10832 (D := d * k * k) (k := k) hd₂ (h_loc_2844.trans (by omega)) hQ
    h_loc_5479 ((height_le_of_monic_root hfm h_loc_14021).trans hH)
  exact ⟨L₃, inferInstance, inferInstance, inferInstance, _, _, _, g₃, h_loc_4493, hd₃, h_loc_13144⟩

end Tower

section Power

variable {L : Type} [Field L] [NumberField L]

theorem integral_roots_local_condition {p : L[X]} (hp : ∀ i, IsIntegral ℤ (p.coeff i))
    {T : Finset (HeightOneSpectrum (𝓞 L))} {e₁ e₂ e₃ x y : L} (h₁ : IsIntegral ℤ e₁)
    (h₂ : IsIntegral ℤ e₂) (h₃ : IsIntegral ℤ e₃) (hr₁ : p.eval e₁ = 0) (hr₂ : p.eval e₂ = 0)
    (hr₃ : p.eval e₃ = 0) (hx : is_integral_outside T x)
    (hδ : ∀ v ∉ T, v.valuation L (p.derivative.eval e₁ * p.derivative.eval e₂ *
      p.derivative.eval e₃ * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃))) = 1)
    (hy : y ^ 2 = p.eval x) (hy0 : p.eval x ≠ 0) :
    height_one_prime_support_condition T 2 ((x - e₁) * (x - e₂) * (x - e₃)) := by
  intro v wed_100
  set V := v.valuation L
  have hI : ∀ {z : L}, IsIntegral ℤ z → V z ≤ 1 := fun hz => valuation_le_one_of_is_integral_of_bounded v hz
  have hd : ∀ {e : L}, IsIntegral ℤ e → IsIntegral ℤ (p.derivative.eval e) := fun he =>
    is_integral_eval_of_coeff (fun i => by
      rw [coeff_derivative]
      exact (hp _).mul (by simpa using isIntegral_algebraMap (R := ℤ) (A := L) (x := ((i : ℤ) + 1))))
      he
  have h_le_4695 := hδ v wed_100
  have hA := hI ((h₁.sub h₂).mul (h₁.sub h₃) |>.mul (h₂.sub h₃))
  have hd₃ := hI (hd h₃)
  have hd₂ := hI (hd h₂)
  have hd₁ := hI (hd h₁)
  rw [map_mul, map_mul, map_mul] at h_le_4695
  have h_loc_20690 : V (p.derivative.eval e₁) * V (p.derivative.eval e₂) * V (p.derivative.eval e₃) = 1 :=
    right_eq_one_of_mul_eq_one (mul_le_one' (mul_le_one' hd₁ hd₂) hd₃) hA h_le_4695
  have eval_det_mul_det_mem : V ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) = 1 := by
    rw [mul_comm] at h_le_4695
    exact right_eq_one_of_mul_eq_one hA (mul_le_one' (mul_le_one' hd₁ hd₂) hd₃) h_le_4695
  have u₁₂ := right_eq_one_of_mul_eq_one (mul_le_one' hd₁ hd₂) hd₃ h_loc_20690
  have u₃ : V (p.derivative.eval e₃) = 1 := by
    rw [mul_comm] at h_loc_20690; exact right_eq_one_of_mul_eq_one hd₃ (mul_le_one' hd₁ hd₂) h_loc_20690
  have u₁ := right_eq_one_of_mul_eq_one hd₁ hd₂ u₁₂
  have finite_index_system_data : V (p.derivative.eval e₂) = 1 := by
    rw [mul_comm] at u₁₂; exact right_eq_one_of_mul_eq_one hd₂ hd₁ u₁₂
  rw [map_mul, map_mul] at eval_det_mul_det_mem
  have h12 := hI (h₁.sub h₂)
  have h13 := hI (h₁.sub h₃)
  have h23 := hI (h₂.sub h₃)
  have h_loc_7387 := right_eq_one_of_mul_eq_one (mul_le_one' h12 h13) h23 eval_det_mul_det_mem
  have v₂₃ : V (e₂ - e₃) = 1 := by
    rw [mul_comm] at eval_det_mul_det_mem; exact right_eq_one_of_mul_eq_one h23 (mul_le_one' h12 h13) eval_det_mul_det_mem
  have v₁₂ := right_eq_one_of_mul_eq_one h12 h13 h_loc_7387
  have v₁₃ : V (e₁ - e₃) = 1 := by
    rw [mul_comm] at h_loc_7387; exact right_eq_one_of_mul_eq_one h13 h12 h_loc_7387
  have hxv : V x ≤ 1 := hx v wed_100
  have hle : ∀ {e : L}, IsIntegral ℤ e → V (x - e) ≤ 1 := fun he =>
    (Valuation.map_sub _ _ _).trans (max_le hxv (hI he))
  have other : ∀ a b : L, V (a - b) = 1 → V (x - a) < 1 → V (x - b) = 1 := fun a b hab hxa => by
    rw [show x - b = (x - a) + (a - b) by ring, Valuation.map_add_eq_of_lt_right _ (hab ▸ hxa), hab]
  have hy2 : V (y ^ 2) = V (p.eval x) := by rw [hy]
  have eva_108 : ∀ {e : L}, p.eval e = 0 → V (x - e) ≠ 0 := fun he h0 => by
    rw [map_eq_zero, sub_eq_zero] at h0
    exact hy0 (h0 ▸ he)
  have h_loc_1219 : y ≠ 0 := by
    rintro rfl; exact hy0 (by rw [← hy]; ring)
  have close : ∀ {e : L}, p.eval e = 0 → V ((x - e₁) * (x - e₂) * (x - e₃)) = V (x - e) →
      V (p.eval x) = V (x - e) → ∃ w : L, w ≠ 0 ∧ V ((x - e₁) * (x - e₂) * (x - e₃) / w ^ 2) = 1 :=
    fun he hP hpx => ⟨y, h_loc_1219, by rw [map_div₀, hy2, hP, hpx, div_self (eva_108 he)]⟩
  by_cases c₁ : V (x - e₁) < 1
  · refine close hr₁ ?_ (valuation_eval_near_simple_root_1 v hp h₁ hr₁ u₁ c₁)
    rw [map_mul, map_mul, other _ _ v₁₂ c₁, other _ _ v₁₃ c₁, mul_one, mul_one]
  by_cases c₂ : V (x - e₂) < 1
  · have v₂₁ : V (e₂ - e₁) = 1 := by rw [Valuation.map_sub_swap]; exact v₁₂
    refine close hr₂ ?_ (valuation_eval_near_simple_root_1      v hp h₂ hr₂ finite_index_system_data c₂)
    rw [map_mul, map_mul, other _ _ v₂₁ c₂, other _ _ v₂₃ c₂, one_mul, mul_one]
  by_cases c₃ : V (x - e₃) < 1
  · have v₃₁ : V (e₃ - e₁) = 1 := by rw [Valuation.map_sub_swap]; exact v₁₃
    have h_loc_14224 : V (e₃ - e₂) = 1 := by rw [Valuation.map_sub_swap]; exact v₂₃
    refine close hr₃ ?_ (valuation_eval_near_simple_root_1      v hp h₃ hr₃ u₃ c₃)
    rw [map_mul, map_mul, other _ _ v₃₁ c₃, other _ _ h_loc_14224 c₃, one_mul, one_mul]
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_pow, div_one, map_mul, map_mul, (hle h₁).antisymm (not_lt.1 c₁),
    (hle h₂).antisymm (not_lt.1 c₂), (hle h₃).antisymm (not_lt.1 c₃), one_mul, one_mul]

end Power

section number_field_zeta_condition

variable {L : Type} [Field L] [NumberField L]

theorem hei_108 {ι : Type} (s : Finset ι) (g : ι → L) :
    ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [ht_add_le (g a) (∑ i ∈ s, g i)]

theorem ht_nat_cast_le_log (m : ℕ) : ht (m : L) ≤ m := by
  have h := height_int_cast_1 (F := L) (m : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((m : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg m)]
  rcases le_total (m : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

theorem hei_107 (p : L[X]) {n : ℕ} (hn : p.natDegree < n) (z : L) :
    ht (p.eval z) ≤ ∑ i ∈ Finset.range n, (ht (p.coeff i) + i * ht z + Real.log 2) := by
  rw [eval_eq_sum_range' hn]
  refine (hei_108 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have := height_mul_le_2 (p.coeff i) (z ^ i)
  rw [ht_pow] at this
  linarith

theorem height_eval_derivative_le {F : Type} [Field F] [NumberField F] [Algebra F L] {f : F[X]}
    {k : ℕ} (hk : f.natDegree = k) (val_151 : 1 ≤ k) {e : L} {B : ℝ} (he : ht e ≤ B) :
    ht ((f.map (algebraMap F L)).derivative.eval e) ≤ polynomial_height f + k * (k + k * B + 1) := by
  have exists_weighted_homogeneous_monic_relation : (f.map (algebraMap F L)).derivative.natDegree < k := by
    rw [← hk, ← natDegree_map (algebraMap F L) (p := f)]
    exact natDegree_derivative_lt (by rw [natDegree_map]; omega)
  refine (hei_107 _ exists_weighted_homogeneous_monic_relation e).trans ?_
  have exc_100 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos; linarith
  have he0 : 0 ≤ ht e := ht_nonneg_of_number_field e
  have h_loc_5629 : ∀ i ∈ Finset.range k, ht ((f.map (algebraMap F L)).derivative.coeff i) + i * ht e +
      Real.log 2 ≤ ht (f.coeff (i + 1)) + (k + k * B + 1) := fun i hi => by
    have hik : (i : ℝ) + 1 ≤ k := by
      have := Finset.mem_range.1 hi; exact_mod_cast this
    rw [coeff_derivative, coeff_map, ← height_algebra_map (L := L) (f.coeff (i + 1))]
    have h1 := height_mul_le_2 (algebraMap F L (f.coeff (i + 1))) ((i : L) + 1)
    have h2 := ht_nat_cast_le_log (L := L) (i + 1)
    push_cast at h2
    have h3 : (i : ℝ) * ht e ≤ k * B := by
      have : (i : ℝ) ≤ k := by linarith
      exact mul_le_mul this he he0 (Nat.cast_nonneg k)
    linarith
  refine (Finset.sum_le_sum h_loc_5629).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : ∑ i ∈ Finset.range k, ht (f.coeff (i + 1)) ≤ polynomial_height f := by
    rw [polynomial_height, hk, Finset.sum_range_succ']
    linarith [ht_nonneg_of_number_field (f.coeff 0)]
  linarith

end number_field_zeta_condition

end Corollaries_1.uniform_hyperelliptic_point_bound
