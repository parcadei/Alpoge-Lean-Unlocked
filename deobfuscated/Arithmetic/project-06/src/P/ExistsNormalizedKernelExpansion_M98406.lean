module
public import P.TendstoOfFlatValuationTransfer_M43743
public import P.ExistsUniformLocalFactorBound_M47726

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : residue_ring_mod_nat p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : residue_ring_mod_nat p}

private lemma subtype_pow_eq_std_add_char (b : ZMod p) :
    (prime_complex_subring p).subtype (prime_subring_element p ^ b.val) = ZMod.stdAddChar b := by
  rw [map_pow]
  change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ b.val = _
  rw [← AddChar.map_nsmul_eq_pow]
  simp

private lemma map_prime_root_pow (σ : prime_complex_subring p ≃+* prime_complex_subring p) {s : ZMod p}
    (hσ : σ (prime_subring_element p) = prime_subring_element p ^ s.val) (b : ZMod p) :
    σ.toRingHom (prime_subring_element p ^ b.val) = prime_subring_element p ^ (s * b).val := by
  apply (prime_complex_subring p).subtype_injective
  change (prime_complex_subring p).subtype (σ (prime_subring_element p ^ b.val)) = _
  rw [map_pow σ, hσ, map_pow, subtype_pow_eq_std_add_char, subtype_pow_eq_std_add_char,
    ← AddChar.map_nsmul_eq_pow]
  simp [mul_comm]

private noncomputable def residue_exponent_pair (x : ℕ × ZMod p × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (x.1 + 1) + Finsupp.single 1 (x.2.2 + 1)

omit [Fact p.Prime] in
private lemma monomial_value_succ_pair {M : Type*} [CommMonoid M] (y : Fin 2 → M)
    (x : ℕ × ZMod p × ℕ) :
    monomial_value_1 y (residue_exponent_pair x) = y 0 ^ (x.1 + 1) * y 1 ^ (x.2.2 + 1) := by
  simp [monomial_value_1, residue_exponent_pair]

omit [Fact p.Prime] in
private lemma residue_finsupp_ne_zero (x : ℕ × ZMod p × ℕ) : residue_exponent_pair x ≠ 0 := fun h => by
  simpa [residue_exponent_pair] using DFunLike.congr_fun h 0

private noncomputable def residue_bivariate_series (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p) (x : ℕ × ZMod p × ℕ) :
    MvPowerSeries (Fin 2) (prime_complex_subring p) :=
  indexed_monomial_series (prime_subring_element p ^ x.2.1.val) (residue_exponent_pair x)
    (24 * residue_character_sum c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)))

private lemma exists_normalized_residue_series (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p) :
    ∃ P, power_series_relation (residue_bivariate_series c ψ) P ∧ MvPowerSeries.constantCoeff P = 1 := by
  refine exists_series_constant_coeff_one residue_finsupp_ne_zero (fun e => ?_)
    fun x e h => monomial_factor_mem_submonoid _ _ h
  refine ((Set.finite_Iic (e 0)).prod
    ((Set.toFinite (Set.univ : Set (ZMod p))).prod (Set.finite_Iic (e 1)))).subset fun x hx => ?_
  have h₀ : residue_exponent_pair x 0 ≤ e 0 := hx 0
  have h₁ : residue_exponent_pair x 1 ≤ e 1 := hx 1
  simp [residue_exponent_pair] at h₀ h₁
  simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, true_and]
  omega

private lemma summable_bivariate_monomials {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable (monomial_value_1 fun _ : Fin 2 => ρ) := by
  have hg := summable_geometric_of_lt_one h0 h1
  refine (finTwoArrowEquiv' ℕ).symm.summable_iff.1 ?_
  convert hg.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity) using 2 with x
  simp [monomial_value_1]

private lemma has_prod_one_sub_zpow {ι : Type*} {y : ι → ℂ} {n : ι → ℤ} {r : ι → ℝ}
    (hy : ∀ i, ‖y i‖ ≤ r i) (hr : ∀ i, r i ≤ 1 / 2) (hs : Summable fun i => |(n i : ℝ)| * r i) :
    HasProd (fun i => (1 - y i) ^ n i) (Complex.exp (∑' i, n i * Complex.log (1 - y i))) := by
  have h : Summable fun i => (n i : ℂ) * Complex.log (1 - y i) := by
    refine Summable.of_norm_bounded (hs.mul_left (3 / 2)) fun i => ?_
    have := Complex.norm_log_one_add_half_le_self (z := -y i) (by simpa using (hy i).trans (hr i))
    rw [norm_neg, ← sub_eq_add_neg] at this
    rw [norm_mul, Complex.norm_intCast, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [hy i]) (abs_nonneg _)
  convert h.hasSum.cexp using 2 with i
  have h1 : 1 - y i ≠ 0 := fun h0 => by
    have := (hy i).trans (hr i)
    rw [← sub_eq_zero.1 h0, norm_one] at this
    norm_num at this
  rw [Function.comp_apply, Complex.exp_int_mul, Complex.exp_log h1]

private lemma modular_expansion_condition_1.summable_weighted_residue_monomials (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.det = t) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 2 ∧ Summable fun x : ℕ × ZMod p × ℕ =>
      |((24 * residue_character_sum c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℤ) : ℝ)| *
        monomial_value_1 (fun _ => R) (residue_exponent_pair x) := by
  obtain ⟨C, K, hC⟩ := H.coefficient_exponential_bound
  have hK : exp (-|K|) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg K))
  refine ⟨exp (-|K|) / 2, by positivity, by linarith, ?_⟩
  have hg := summable_geometric_two
  have h₁ : Summable fun x : ZMod p × ℕ => (1 : ℝ) * (1 / 2 : ℝ) ^ x.2 :=
    Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) .of_finite hg
      (fun _ => zero_le_one) fun _ => by positivity
  have h₂ := Summable.mul_of_nonneg hg h₁ (fun _ => by positivity) fun _ => by positivity
  refine (h₂.mul_left (24 * |C|)).of_nonneg_of_le
    (fun x => mul_nonneg (abs_nonneg _) (constant_monomial_value_nonneg (by positivity) _)) ?_
  rintro ⟨a, b, d⟩
  have h₃ := hC ψ hψ (-(((a + 1 : ℕ) : ℤ) * -((d + 1 : ℕ) : ℤ)))
    (prime_residue_element (a + 1 : ℕ) b (-((d + 1 : ℕ) : ℤ)))
  have h₄ : √((-(((a + 1 : ℕ) : ℤ) * -((d + 1 : ℕ) : ℤ)) : ℤ) : ℝ) ≤
      ((a + 1 + (d + 1) : ℕ) : ℝ) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    push_cast
    nlinarith [a.cast_nonneg (α := ℝ), d.cast_nonneg (α := ℝ)]
  have h₅ := h₃.trans (mul_le_mul (le_abs_self C) (exp_le_exp.2
    (mul_le_mul (le_abs_self K) h₄ (sqrt_nonneg _) (abs_nonneg K))) (exp_pos _).le (abs_nonneg C))
  rw [monomial_value_succ_pair, ← pow_add, Int.cast_mul, abs_mul, residue_character_sum]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅ (abs_nonneg _))
    (by positivity)).trans ?_
  have h₆ : exp (|K| * ((a + 1 + (d + 1) : ℕ) : ℝ)) * exp (-|K|) ^ (a + 1 + (d + 1)) = 1 := by
    rw [← exp_nat_mul, ← exp_add, ← exp_zero]
    congr 1
    ring
  have h₇ : (0 : ℝ) ≤ |C| * ((1 / 2) ^ a * (1 / 2) ^ d) := by positivity
  calc _ = 24 * |C| * (exp (|K| * ((a + 1 + (d + 1) : ℕ) : ℝ)) *
        exp (-|K|) ^ (a + 1 + (d + 1))) * (1 / 2) ^ (a + 1 + (d + 1)) := by
        rw [div_eq_mul_one_div, mul_pow]
        norm_num
        ring
    _ = 6 * (|C| * ((1 / 2) ^ a * (1 / 2) ^ d)) := by rw [h₆]; ring
    _ ≤ _ := by nlinarith

theorem modular_expansion_condition_1.exists_normalized_kernel_expansion (H : modular_expansion_condition_1 t N₀ m₀ c F) :
    ∃ P : residue_ring_mod_nat p → MvPowerSeries (Fin 2) (prime_complex_subring p),
      (∀ ψ : residue_ring_mod_nat p, ψ.det = t → MvPowerSeries.constantCoeff (P ψ) = 1 ∧
        ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
          HasSum (fun e : Fin 2 →₀ ℕ => ((MvPowerSeries.coeff e (P ψ) : prime_complex_subring p) : ℂ) *
            qParam p τ₁ ^ e 0 * qParam p τ₂ ^ e 1) (Complex.exp (24 * modular_pair_value c ψ τ₁ τ₂))) ∧
      ∀ (σ : prime_complex_subring p ≃+* prime_complex_subring p) (s : ZMod p), s ≠ 0 →
        σ (prime_subring_element p) = prime_subring_element p ^ s.val → ∀ ψ : residue_ring_mod_nat p, ψ.det = t →
          MvPowerSeries.map σ.toRingHom (P ψ) = P (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) := by
  choose P hP hP1 using exists_normalized_residue_series c
  refine ⟨P, fun ψ hψ => ⟨hP1 ψ, ?_⟩, fun σ s hs hσ ψ hψ => ?_⟩
  · obtain ⟨R, hlo_118, hR, hsum⟩ := H.summable_weighted_residue_monomials hψ
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    refine ⟨-(p * log (1 / 2 * R)) / (2 * π), fun τ₁ τ₂ h₁ h₂ => ?_⟩
    have hq : ∀ τ : ℍ, -(p * log (1 / 2 * R)) / (2 * π) < τ.im → ‖qParam p τ‖ ≤ 1 / 2 * R := by
      intro τ hτ
      refine ((norm_qParam_lt_iff hp _ _).2 hτ).le.trans_eq ?_
      rw [← exp_log (x := 1 / 2 * R) (by positivity), log_exp]
      congr 1
      field_simp
    have hx : ∀ j, ‖![qParam p τ₁, qParam p τ₂] j‖ ≤ 1 / 2 * R :=
      Fin.forall_fin_two.2 ⟨hq τ₁ h₁, hq τ₂ h₂⟩
    have hxR : ∀ j, ‖![qParam p τ₁, qParam p τ₂] j‖ ≤ R := fun j => (hx j).trans (by linarith)
    have ha : ∀ b : ZMod p, ‖(prime_complex_subring p).subtype (prime_subring_element p ^ b.val)‖ ≤ 1 := fun b => by
      rw [subtype_pow_eq_std_add_char, AddChar.norm_apply]
    have hV := has_prod_one_sub_zpow (y := fun x : ℕ × ZMod p × ℕ =>
        (prime_complex_subring p).subtype (prime_subring_element p ^ x.2.1.val) *
          monomial_value_1 ![qParam p τ₁, qParam p τ₂] (residue_exponent_pair x)) (fun x => by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans (norm_monomial_value_le hxR _))
      (fun x => (monomial_value_le_radius hlo_118.le (by linarith) (residue_finsupp_ne_zero x)).trans hR) hsum
    have h := (hP ψ).power_series_radius_estimate hlo_118 (by norm_num) (by norm_num)
      (summable_bivariate_monomials (by norm_num) (by norm_num)) hx
      (fun x => div_nonneg (mul_nonneg (abs_nonneg _) (constant_monomial_value_nonneg hlo_118.le _))
        (by linarith)) (hsum.div_const (1 - R))
      (fun x => monomial_factor_norm_bound hlo_118.le (by linarith) hxR (ha _) (residue_finsupp_ne_zero x) _) hV
    convert h using 2 with e
    · simp [monomial_value_1, mul_assoc]
    · rw [modular_pair_value, ← tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [subtype_pow_eq_std_add_char, monomial_value_succ_pair]
      simp [mul_assoc]
  · let u : ℕ × ZMod p × ℕ ≃ ℕ × ZMod p × ℕ :=
      (Equiv.refl ℕ).prodCongr ((Equiv.mulLeft₀ s hs).prodCongr (Equiv.refl ℕ))
    refine ((hP ψ).map σ.toRingHom).plane_interpolation_bound ?_
    convert (hP _).power_series_condition_reindex u using 2 with x
    obtain ⟨a, b, d⟩ := x
    let g : GL (Fin 2) (ZMod p) := ⟨!![1, 0; 0, s⁻¹], !![1, 0; 0, s],
      by simp [hs, ← Matrix.one_fin_two], by simp [hs, ← Matrix.one_fin_two]⟩
    have hc := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.2 g (-(((a + 1 : ℕ) : ℤ) * -((d + 1 : ℕ) : ℤ)))
      (prime_residue_element (a + 1 : ℕ) b (-((d + 1 : ℕ) : ℤ)))
    have hm : (!![1, 0; 0, s⁻¹] : residue_ring_mod_nat p) * prime_residue_element (a + 1 : ℕ) b (-((d + 1 : ℕ) : ℤ)) *
        !![1, 0; 0, s] = prime_residue_element (a + 1 : ℕ) (s * b) (-((d + 1 : ℕ) : ℤ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [prime_residue_element, mul_comm]
      field_simp
    change c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) _ (!![1, 0; 0, s⁻¹] * _ * !![1, 0; 0, s]) = _
      at hc
    rw [hm] at hc
    rw [residue_bivariate_series, map_monomial_factor, map_prime_root_pow σ hσ, residue_character_sum, ← hc]
    rfl

private noncomputable def prime_factor_series (a : prime_complex_subring p) (m n : ℕ) :
    PowerSeries (prime_complex_subring p) :=
  indexed_monomial_series (a ^ (n + 1)) (Finsupp.single () (m * (n + 1))) 24 *
    indexed_monomial_series 1 (Finsupp.single () (p * (n + 1))) (-24)

private lemma exists_power_series_constant_one (a : prime_complex_subring p) (m : ℕ) :
    ∃ P, power_series_relation (prime_factor_series a (m + 1)) P ∧ MvPowerSeries.constantCoeff P = 1 := by
  have hp := (Fact.out : p.Prime).pos
  refine exists_series_constant_coeff_one (k := fun n => Finsupp.single () (n + 1)) (fun n => by simp)
    (fun e => (Set.finite_Iic (e ())).subset fun n hn => ?_) fun n e h => mul_mem
      (monomial_factor_mem_submonoid _ _ fun h' => h ?_) (monomial_factor_mem_submonoid _ _ fun h' => h ?_)
  · have : n + 1 ≤ e () := by simpa using hn ()
    exact Nat.le_of_succ_le this
  · exact le_trans (Finsupp.single_mono (Nat.le_mul_of_pos_left _ m.succ_pos)) h'
  · exact le_trans (Finsupp.single_mono (Nat.le_mul_of_pos_left _ hp)) h'

private lemma discriminant_product_ratio {a : prime_complex_subring p} (ha : ‖(a : ℂ)‖ ≤ 1) {m : ℕ} (hm : 0 < m)
    {P : PowerSeries (prime_complex_subring p)} (hP : power_series_relation (prime_factor_series a m) P) {T V : ℂ}
    (hT : ‖T‖ < 1)
    (hV : HasProd (fun n => (1 - (a * T ^ m) ^ (n + 1)) ^ 24 / (1 - (T ^ p) ^ (n + 1)) ^ 24) V) :
    HasSum (fun n => ((PowerSeries.coeff n P : prime_complex_subring p) : ℂ) * T ^ n) V := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (‖T‖ + 1) / 2 := ⟨_, rfl⟩
  have adj_101 := norm_nonneg T
  have hlo_118 : 0 < R := by linarith
  have hR1 : R < 1 := by linarith
  have hTR : ‖T‖ ≤ R * R := by nlinarith [sq_nonneg (‖T‖ - 1)]
  have hxR : ∀ _ : Unit, ‖T‖ ≤ R := fun _ => by linarith
  have hg := summable_geometric_of_lt_one hlo_118.le hR1
  have hmono : ∀ {M : Type} [CommMonoid M] (y : M) (n : ℕ),
      monomial_value_1 (fun _ : Unit => y) (Finsupp.single () n) = y ^ n := fun y n => by simp [monomial_value_1]
  have hs : ∀ l : ℕ, 0 < l → Summable fun n : ℕ => 24 * R ^ (l * (n + 1)) / (1 - R) := fun l hl =>
    ((hg.comp_injective (i := fun n => l * (n + 1)) fun i j h => by
      simpa [hl.ne'] using h).mul_left 24).div_const _
  have h := hP.power_series_radius_estimate (φ := (prime_complex_subring p).subtype) (x := fun _ => T) hlo_118 hlo_118.le hR1.le
    ((Finsupp.uniqueEquiv (M := ℕ) ()).symm.summable_iff.1 (by
      convert hg using 2 with n
      exact hmono R n)) (fun _ => hTR)
    (m := fun n => 24 * R ^ (m * (n + 1)) / (1 - R) + 24 * R ^ (p * (n + 1)) / (1 - R))
    (fun n => by have := sub_pos.2 hR1; positivity) ((hs m hm).add (hs p hp)) (fun n => by
      have h := (monomial_factor_norm_bound (φ := (prime_complex_subring p).subtype) hlo_118.le hR1 hxR
        (a := a ^ (n + 1)) (k := Finsupp.single () (m * (n + 1)))
        (by simpa using pow_le_one₀ (norm_nonneg _) ha) 
        (Finsupp.single_ne_zero.2 (by positivity)) 24).mul hlo_118.le hxR
        (monomial_factor_norm_bound hlo_118.le hR1 hxR (a := 1) (k := Finsupp.single () (p * (n + 1)))
          (by simp) (Finsupp.single_ne_zero.2 (by positivity)) (-24))
      rw [← exp_add] at h
      simp only [hmono] at h
      convert h using 1
      · rfl
      · rw [mul_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv]
        simp [zpow_ofNat]
      · norm_num) hV
  convert (Finsupp.uniqueEquiv (M := ℕ) ()).symm.hasSum_iff.2 h using 2 with n
  exact congrArg₂ (· * ·) rfl (hmono T n).symm

private lemma has_prod_discriminant_div_q (z : ℍ) :
    HasProd (fun n => (1 - qParam 1 z ^ (n + 1)) ^ 24)
      (ModularForm.discriminant z / qParam 1 z) := by
  have h := (ModularForm.multipliable_one_sub_pow (norm_qParam_lt_one one_pos z.im_pos)).hasProd.pow
    24
  rw [ModularForm.discriminant_eq_q_prod, mul_div_cancel_left₀ _ (qParam_ne_zero _)]
  exact h.multipliable.hasProd

private noncomputable def residue_character_component (k : Fin 2) (ψ : residue_ring_mod_nat p) : prime_complex_subring p :=
  prime_subring_element p ^ (if ψ 1 0 = 0 then 0 else if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val

private lemma q_param_residue_factor (k : Fin 2) (ψ : residue_ring_mod_nat p) (τ : ℍ) :
    ∃ z : ℍ, residue_modular_function k ψ τ = ModularForm.discriminant z ∧
      qParam 1 z = residue_character_component k ψ * qParam p τ ^ prime_residue_index ψ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [residue_modular_function, residue_character_component, prime_residue_index]
  by_cases h : ψ 1 0 = 0
  · simp only [h, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rw [ofComplex_apply_of_im_pos (by simpa using mul_pos hp τ.im_pos)]
    simp only [qParam, ZMod.val_zero, pow_zero, OneMemClass.coe_one, one_mul,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  · simp only [h, ↓reduceIte]
    generalize (if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0) = b
    refine ⟨_, rfl, ?_⟩
    have hb : ((prime_subring_element p ^ b.val : prime_complex_subring p) : ℂ) =
        Complex.exp (2 * π * Complex.I * (b.val : ℤ) / p) := by
      rw [← ZMod.stdAddChar_coe, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact subtype_pow_eq_std_add_char b
    rw [ofComplex_apply_of_im_pos (by
      rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
      exact div_pos τ.im_pos hp), hb]
    simp only [qParam, pow_one, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring

theorem exists_unit_q_expansions :
    ∃ V : residue_ring_mod_nat p → Fin 2 → PowerSeries (prime_complex_subring p),
      (∀ ψ : residue_ring_mod_nat p, ψ.det ≠ 0 → ∀ k, IsUnit (PowerSeries.constantCoeff (V ψ k)) ∧ ∀ τ : ℍ,
        HasSum (fun n => ((PowerSeries.coeff n (V ψ k) : prime_complex_subring p) : ℂ) * qParam p τ ^ n)
          (qParam p τ ^ ((p : ℤ) - prime_residue_index ψ) * residue_modular_function k ψ τ / ModularForm.discriminant τ)) ∧
      ∀ (σ : prime_complex_subring p ≃+* prime_complex_subring p) (s : ZMod p), s ≠ 0 →
        σ (prime_subring_element p) = prime_subring_element p ^ s.val → ∀ (ψ : residue_ring_mod_nat p), ψ.det ≠ 0 → ∀ k,
          PowerSeries.map σ.toRingHom (V ψ k) = V (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) k := by
  choose W hW polynomial_condition_6 using exists_power_series_constant_one (p := p)
  have hp := (Fact.out : p.Prime).pos
  have h_loc_11950 : ∀ ψ : residue_ring_mod_nat p, prime_residue_index ψ - 1 + 1 = prime_residue_index ψ := fun ψ => by
    refine Nat.sub_add_cancel ?_
    rw [prime_residue_index]
    split_ifs
    exacts [Nat.one_le_pow _ _ hp, le_rfl]
  refine ⟨fun ψ k => PowerSeries.C (residue_character_component k ψ) * W (residue_character_component k ψ) (prime_residue_index ψ - 1),
    fun ψ _ k => ⟨?_, fun τ => ?_⟩, fun σ s hs hσ ψ _ k => ?_⟩
  · rw [map_mul, PowerSeries.constantCoeff_C]
    refine IsUnit.mul (IsUnit.pow _ (IsUnit.of_pow_eq_one (n := p) ?_ hp.ne')) ?_
    · apply Subtype.ext
      change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    · exact (polynomial_condition_6 _ _).symm ▸ isUnit_one
  · obtain ⟨z, hz, hq⟩ := q_param_residue_factor k ψ τ
    have hq' : qParam 1 (τ : ℂ) = qParam p τ ^ p := by
      have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [qParam, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    have ha : ‖((residue_character_component k ψ : prime_complex_subring p) : ℂ)‖ = 1 :=
      (congrArg norm (subtype_pow_eq_std_add_char _)).trans (AddChar.norm_apply _ _)
    have hΔ := ModularForm.discriminant_ne_zero τ
    have hV := (has_prod_discriminant_div_q z).div₀ (has_prod_discriminant_div_q τ)
      (div_ne_zero hΔ (qParam_ne_zero _))
    rw [hq, hq', ← hz] at hV
    have hP := hW (residue_character_component k ψ) (prime_residue_index ψ - 1)
    rw [h_loc_11950] at hP
    have h := (discriminant_product_ratio ha.le (h_loc_11950 ψ ▸ Nat.succ_pos _) hP
      (norm_qParam_lt_one (by exact_mod_cast hp) τ.im_pos) hV).mul_left (residue_character_component k ψ : ℂ)
    convert h using 1
    · funext n
      simp [mul_assoc]
    · have hT : qParam p (τ : ℂ) ≠ 0 := qParam_ne_zero _
      have ha0 : ((residue_character_component k ψ : prime_complex_subring p) : ℂ) ≠ 0 := by
        rw [← norm_ne_zero_iff, ha]
        exact one_ne_zero
      rw [zpow_sub₀ hT, zpow_natCast, zpow_natCast]
      field_simp
  · obtain ⟨ψ', hψ'⟩ : ∃ ψ' : residue_ring_mod_nat p, ψ' = !![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s] := ⟨_, rfl⟩
    have h_loc_13396 : ψ' = !![ψ 0 0, ψ 0 1 * s; s⁻¹ * ψ 1 0, s⁻¹ * ψ 1 1 * s] := by
      rw [hψ', Matrix.eta_fin_two ψ]
      simp
    have h_loc_19828 : ψ' 0 0 = ψ 0 0 := by simp [h_loc_13396]
    have hlo_156 : ψ' 1 0 = s⁻¹ * ψ 1 0 := by simp [h_loc_13396]
    have h_loc_5274 : ψ' 1 1 = ψ 1 1 := by simp [h_loc_13396, mul_right_comm, hs]
    have ho : prime_residue_index ψ' = prime_residue_index ψ := by simp [prime_residue_index, hlo_156, hs]
    have hr : σ.toRingHom (residue_character_component k ψ) = residue_character_component k ψ' := by
      rw [residue_character_component, residue_character_component, map_prime_root_pow σ hσ, h_loc_19828, hlo_156, h_loc_5274]
      congr 2
      by_cases h : ψ 1 0 = 0
      · simp [h]
      · simp only [h, hs, mul_eq_zero, inv_eq_zero, or_self, ↓reduceIte]
        split_ifs <;> field_simp
    rw [← hψ']
    simp only
    rw [map_mul, PowerSeries.map_C, hr, ho]
    congr 1
    refine ((hW _ _).map σ.toRingHom).plane_interpolation_bound ?_
    convert hW (residue_character_component k ψ') (prime_residue_index ψ - 1) using 2 with n
    rw [prime_factor_series, prime_factor_series, map_mul, map_monomial_factor, map_monomial_factor, map_pow, hr, map_one]

end Corollaries_1
