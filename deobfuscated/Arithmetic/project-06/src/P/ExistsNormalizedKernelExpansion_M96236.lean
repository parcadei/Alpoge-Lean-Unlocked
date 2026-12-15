module

public import P.TendstoOfFlatValuationTransfer_M43743
public import P.ExistsUniformLocalFactorBound_M93813

@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p}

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

private noncomputable def residue_bivariate_series (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (x : ℕ × ZMod p × ℕ) :
    MvPowerSeries (Fin 2) (prime_complex_subring p) :=
  indexed_monomial_series (prime_subring_element p ^ x.2.1.val) (residue_exponent_pair x)
    (24 * residue_character_sum c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)))

private lemma exists_normalized_residue_series (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) :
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

private lemma modular_expansion_condition_1.summable_weighted_residue_monomials (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) :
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
    ∃ P : PairedCoordinateIndices p → MvPowerSeries (Fin 2) (prime_complex_subring p),
      (∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → MvPowerSeries.constantCoeff (P ψ) = 1 ∧
        ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
          HasSum (fun e : Fin 2 →₀ ℕ => ((MvPowerSeries.coeff e (P ψ) : prime_complex_subring p) : ℂ) *
            qParam p τ₁ ^ e 0 * qParam p τ₂ ^ e 1) (Complex.exp (24 * modular_pair_value c ψ τ₁ τ₂))) ∧
      ∀ (σ : prime_complex_subring p ≃+* prime_complex_subring p) (s : ZMod p), s ≠ 0 →
        σ (prime_subring_element p) = prime_subring_element p ^ s.val → ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t →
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

end PrimeValuations.E
