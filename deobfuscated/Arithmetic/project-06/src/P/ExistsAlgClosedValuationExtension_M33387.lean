module

public import P.ExistsNormalizedKernelExpansion_M96236
public import P.ExistsBivariateQSum_M48946
public import P.ExtOfProjections_M90692

@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p}

section Sums

variable {R : Type*} [CommRing R] {φ : R →+* ℂ} {x y v w : ℂ} {S T : MvPowerSeries (Fin 2) R}

private def has_bivariate_series_value (φ : R →+* ℂ) (x y : ℂ) (S : MvPowerSeries (Fin 2) R) (v : ℂ) : Prop :=
  HasSum (fun e : Fin 2 →₀ ℕ => φ (MvPowerSeries.coeff e S) * x ^ e 0 * y ^ e 1) v

private lemma has_sum_antidiagonal_mul_1 {K : Type*} [RCLike K] {f g : (Fin 2 →₀ ℕ) → K} {a b : K}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun e => ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e, f z.1 * g z.2) (a * b) := by
  have hf' : Summable fun e => ‖f e‖ := summable_norm_iff.mpr hf.summable
  have hg' : Summable fun e => ‖g e‖ := summable_norm_iff.mpr hg.summable
  have h : Summable fun z : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => f z.1 * g z.2 :=
    summable_mul_of_summable_norm hf' hg'
  have h1 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := Fin 2 →₀ ℕ)).hasSum_iff.mpr
    (HasSum.mul hf hg h)
  exact h1.sigma fun e =>
    Finset.hasSum (Finset.HasAntidiagonal.antidiagonal e) (fun z => f z.1 * g z.2)

private lemma has_bivariate_series_value.graded_witt_substitution_bound (d : Fin 2 →₀ ℕ) (r : R) :
    has_bivariate_series_value φ x y (MvPowerSeries.monomial d r) (φ r * x ^ d 0 * y ^ d 1) := by
  have h := hasSum_single (f := fun e : Fin 2 →₀ ℕ =>
    φ (MvPowerSeries.coeff e (MvPowerSeries.monomial d r)) * x ^ e 0 * y ^ e 1) d
    (fun e he => by simp [MvPowerSeries.coeff_monomial_ne he])
  simpa [has_bivariate_series_value] using h

private lemma has_bivariate_series_value.const (r : R) : has_bivariate_series_value φ x y (MvPowerSeries.C r) (φ r) := by
  simpa using has_bivariate_series_value.graded_witt_substitution_bound (φ := φ) (x := x) (y := y) 0 r

private lemma has_bivariate_series_value.tendsto_of_flat_valuation_transfer : has_bivariate_series_value φ x y 1 1 := by
  simpa using has_bivariate_series_value.const (φ := φ) (x := x) (y := y) 1

private lemma has_bivariate_series_value.has_bivariate_series_value_left : has_bivariate_series_value φ x y (MvPowerSeries.X 0) x := by
  simpa [← MvPowerSeries.X_def] using
    has_bivariate_series_value.graded_witt_substitution_bound (φ := φ) (x := x) (y := y) (Finsupp.single 0 1) 1

private lemma has_bivariate_series_value.has_bivariate_series_value_right : has_bivariate_series_value φ x y (MvPowerSeries.X 1) y := by
  simpa [← MvPowerSeries.X_def] using
    has_bivariate_series_value.graded_witt_substitution_bound (φ := φ) (x := x) (y := y) (Finsupp.single 1 1) 1

private lemma has_bivariate_series_value.fg_adjoin_and_is_transcendence_basis (hS : has_bivariate_series_value φ x y S v) (hT : has_bivariate_series_value φ x y T w) :
    has_bivariate_series_value φ x y (S - T) (v - w) := by
  simpa [has_bivariate_series_value, sub_mul] using HasSum.sub hS hT

private lemma has_bivariate_series_value.pol_100 {ι : Type*} (s : Finset ι) {S : ι → MvPowerSeries (Fin 2) R} {v : ι → ℂ}
    (h : ∀ i ∈ s, has_bivariate_series_value φ x y (S i) (v i)) : has_bivariate_series_value φ x y (∑ i ∈ s, S i) (∑ i ∈ s, v i) := by
  simpa [has_bivariate_series_value, Finset.sum_mul] using hasSum_sum h

private lemma has_bivariate_series_value.mul (hS : has_bivariate_series_value φ x y S v) (hT : has_bivariate_series_value φ x y T w) :
    has_bivariate_series_value φ x y (S * T) (v * w) := by
  convert has_sum_antidiagonal_mul_1 hS hT using 1
  unfold has_bivariate_series_value
  congr! 2 with e
  rw [MvPowerSeries.coeff_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
  rw [← hz, map_mul]
  simp only [Finsupp.add_apply]
  ring

private lemma has_bivariate_series_value.pow (hS : has_bivariate_series_value φ x y S v) (n : ℕ) : has_bivariate_series_value φ x y (S ^ n) (v ^ n) := by
  induction n with
  | zero => simpa using has_bivariate_series_value.tendsto_of_flat_valuation_transfer
  | succ n ih => simpa only [pow_succ] using ih.mul hS

private lemma has_bivariate_series_value.witt_filtration_finset_prod {ι : Type*} (s : Finset ι) {S : ι → MvPowerSeries (Fin 2) R} {v : ι → ℂ}
    (h : ∀ i ∈ s, has_bivariate_series_value φ x y (S i) (v i)) : has_bivariate_series_value φ x y (∏ i ∈ s, S i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using has_bivariate_series_value.tendsto_of_flat_valuation_transfer
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma has_bivariate_series_value.power_series_condition_map {S : MvPowerSeries (Fin 2) ℤ}
    (h : has_bivariate_series_value (Int.castRingHom ℂ) x y S v) :
    has_bivariate_series_value φ x y (MvPowerSeries.map (Int.castRingHom R) S) v := by
  simpa [has_bivariate_series_value] using h

private noncomputable def indexed_bivariate_series {ι : Type*} (g : ι → (Fin 2 →₀ ℕ)) (a : ι → R) :
    MvPowerSeries (Fin 2) R :=
  Function.extend g a 0

private lemma has_bivariate_series_value.exists_alg_closed_valuation_extension {ι : Type*} {g : ι → (Fin 2 →₀ ℕ)} (hg : Function.Injective g)
    {a : ι → R} (h : HasSum (fun i => φ (a i) * x ^ g i 0 * y ^ g i 1) v) :
    has_bivariate_series_value φ x y (indexed_bivariate_series g a) v := by
  refine (hg.hasSum_iff fun e he => ?_).mp ?_
  · have h0 : MvPowerSeries.coeff e (indexed_bivariate_series g a) = 0 :=
      Function.extend_apply' _ _ _ fun h' => he h'
    simp [h0]
  · convert h using 2 with i
    have h0 : MvPowerSeries.coeff (g i) (indexed_bivariate_series g a) = a i := hg.extend_apply _ _ _
    simp [h0]

private lemma map_weighted_series {ι : Type*} {g : ι → (Fin 2 →₀ ℕ)} (hg : Function.Injective g)
    (a : ι → R) (σ : R →+* R) :
    MvPowerSeries.map σ (indexed_bivariate_series g a) = indexed_bivariate_series g fun i => σ (a i) := by
  ext e
  rw [MvPowerSeries.coeff_map]
  by_cases he : ∃ i, g i = e
  · obtain ⟨i, rfl⟩ := he
    exact (congrArg σ (hg.extend_apply _ _ _)).trans
      (hg.extend_apply (fun i => σ (a i)) (0 : (Fin 2 →₀ ℕ) → R) i).symm
  · exact ((congrArg σ (Function.extend_apply' _ _ _ he)).trans (map_zero σ)).trans
      (Function.extend_apply' (fun i => σ (a i)) (0 : (Fin 2 →₀ ℕ) → R) _ he).symm

private lemma summable_of_convolution_bound {f g : (Fin 2 →₀ ℕ) → ℝ} (hf : ∀ e, 0 ≤ f e)
    (hg : ∀ e, 0 ≤ g e) {M : ℝ} (hM : M ≤ 1 / 2) (hS : HasSum f M)
    (hrec : ∀ e, g e ≤ (if e = 0 then 1 else 0) +
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e, f z.1 * g z.2) : Summable g := by
  classical
  have height_bound_scaled_monomial : ∀ d : Fin 2 →₀ ℕ, ∑ e ∈ Finset.Iic d, g e ≤ 2 := by
    intro d
    obtain ⟨g', hg'⟩ : ∃ g' : (Fin 2 →₀ ℕ) → ℝ, ∀ e, g' e = if e ≤ d then g e else 0 :=
      ⟨_, fun _ => rfl⟩
    have hg0 : ∀ e, 0 ≤ g' e := fun e => by
      rw [hg']
      split_ifs
      exacts [hg e, le_rfl]
    have hs : HasSum g' (∑ e ∈ Finset.Iic d, g' e) :=
      hasSum_sum_of_ne_finset_zero fun e he => by simp [hg', Finset.mem_Iic.not.mp he]
    rw [Finset.sum_congr rfl fun e he => show g' e = g e by simp [hg', Finset.mem_Iic.mp he]] at hs
    have hc := sum_le_hasSum (Finset.Iic d) (fun e _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (hf z.1) (hg0 z.2)) (has_sum_antidiagonal_mul_1 hS hs)
    have hc' : ∑ e ∈ Finset.Iic d, ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e, f z.1 * g z.2 ≤
        M * ∑ e ∈ Finset.Iic d, g e := by
      refine le_of_eq_of_le (Finset.sum_congr rfl fun e he =>
        Finset.sum_congr rfl fun z hz => ?_) hc
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
      have hz2 : z.2 ≤ d := le_trans (hz ▸ le_add_self) (Finset.mem_Iic.mp he)
      simp [hg', hz2]
    have h2 := Finset.sum_le_sum fun e (_ : e ∈ Finset.Iic d) => hrec e
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h2
    simp only [Finset.mem_Iic, zero_le, ite_true] at h2
    have h3 : 0 ≤ ∑ e ∈ Finset.Iic d, g e := Finset.sum_nonneg fun e _ => hg e
    nlinarith
  refine summable_of_sum_le hg (c := 2) fun s => ?_
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_)
    fun e _ _ => hg e) (height_bound_scaled_monomial (s.sup id))
  exact Finset.mem_Iic.mpr (Finset.le_sup (f := id) he)

private lemma summable_bivariate_series (hST : S * T = 1) {M : ℝ} (hM : M ≤ 1 / 2)
    (hS : HasSum (fun e : Fin 2 →₀ ℕ =>
      ‖φ (MvPowerSeries.coeff e (1 - S)) * x ^ e 0 * y ^ e 1‖) M) :
    Summable fun e : Fin 2 →₀ ℕ => φ (MvPowerSeries.coeff e T) * x ^ e 0 * y ^ e 1 := by
  classical
  have hT : T = 1 + (1 - S) * T := by rw [sub_mul, hST]; ring
  refine Summable.of_norm (summable_of_convolution_bound (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) hM hS fun e => ?_)
  have he : φ (MvPowerSeries.coeff e T) * x ^ e 0 * y ^ e 1 = (if e = 0 then 1 else 0) +
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e,
        (φ (MvPowerSeries.coeff z.1 (1 - S)) * x ^ z.1 0 * y ^ z.1 1) *
          (φ (MvPowerSeries.coeff z.2 T) * x ^ z.2 0 * y ^ z.2 1) := by
    conv_lhs => rw [hT, map_add, map_add, add_mul, add_mul, MvPowerSeries.coeff_mul, map_sum,
      Finset.sum_mul, Finset.sum_mul]
    congr 1
    · rw [MvPowerSeries.coeff_one]
      split_ifs with h0 <;> simp [h0]
    · refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
      rw [← hz, map_mul]
      simp only [Finsupp.add_apply]
      ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (le_of_eq ?_)))
  · split_ifs <;> simp
  · exact Finset.sum_congr rfl fun z _ => norm_mul _ _

private lemma summable_bivariate_series_near_zero (hST : S * T = 1) (h1 : MvPowerSeries.constantCoeff S = 1)
    {z : ℂ} (hz : z ≠ 0) (hS : has_bivariate_series_value φ z z S v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℂ, ‖x‖ ≤ δ → ‖y‖ ≤ δ →
      Summable fun e : Fin 2 →₀ ℕ => φ (MvPowerSeries.coeff e T) * x ^ e 0 * y ^ e 1 := by
  have hρ : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hw := (summable_norm_iff.mpr (has_bivariate_series_value.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis hS).summable).hasSum
  set M := ∑' e : Fin 2 →₀ ℕ, ‖φ (MvPowerSeries.coeff e (1 - S)) * z ^ e 0 * z ^ e 1‖
  have hM : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  set ε : ℝ := 1 / (2 * (M + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have congruent_one_pow : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  refine ⟨ε * ‖z‖, by positivity, fun x y hx hy => ?_⟩
  have hle : ∀ e : Fin 2 →₀ ℕ, ‖φ (MvPowerSeries.coeff e (1 - S)) * x ^ e 0 * y ^ e 1‖ ≤
      ε * ‖φ (MvPowerSeries.coeff e (1 - S)) * z ^ e 0 * z ^ e 1‖ := by
    intro e
    by_cases he : e = 0
    · simp [he, h1]
    have hn : e 0 + e 1 ≠ 0 := fun h => he (by
      ext i
      fin_cases i <;> simp <;> omega)
    have ten_101 : ε ^ (e 0 + e 1) ≤ ε := pow_le_of_le_one hε0.le congruent_one_pow hn
    simp only [norm_mul, norm_pow]
    calc _ ≤ ‖φ (MvPowerSeries.coeff e (1 - S))‖ * (ε * ‖z‖) ^ e 0 * (ε * ‖z‖) ^ e 1 := by gcongr
      _ = ε ^ (e 0 + e 1) * (‖φ (MvPowerSeries.coeff e (1 - S))‖ * ‖z‖ ^ e 0 * ‖z‖ ^ e 1) := by
        ring
      _ ≤ _ := by gcongr
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (hw.mul_left ε).summable
  refine summable_bivariate_series hST ?_ hs.hasSum
  refine (hasSum_le hle hs.hasSum (hw.mul_left ε)).trans ?_
  rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end Sums

private lemma q_param_one_eq_pow_1 (z : ℂ) : qParam 1 z = qParam p z ^ p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma q_param_small_of_large_im {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → ‖qParam 1 (τ : ℂ)‖ ≤ δ := by
  refine ⟨-Real.log δ / (2 * π), fun τ hτ => ?_⟩
  rw [norm_qParam, ← Real.exp_log hδ, Real.exp_le_exp, div_one]
  rw [div_lt_iff₀ (by positivity)] at hτ
  simp only [UpperHalfPlane.coe_im]
  linarith

private lemma bivariate_difference_series_value (p : ℕ) [Fact p.Prime] :
    ∃ (B : ℕ → MvPowerSeries (Fin 2) ℤ) (Y : ℝ), ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      modular_discriminant τ₁ ≠ modular_discriminant τ₂ → ∀ a, p ∣ a → has_bivariate_series_value (Int.castRingHom ℂ) (qParam p τ₁) (qParam p τ₂) (B a)
        ((qParam p τ₂ ^ a - qParam p τ₁ ^ a) /
          ((qParam p τ₁ * qParam p τ₂) ^ p * (modular_discriminant τ₁ - modular_discriminant τ₂))) := by
  obtain ⟨u, hu1, hu⟩ := exists_bivariate_q_sum
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hinv : u * MvPowerSeries.invOfUnit u 1 = 1 := MvPowerSeries.mul_invOfUnit u 1 hu1
  obtain ⟨v₀, hv₀, -⟩ := hu I I
  obtain ⟨δ, hδ, hsum⟩ := summable_bivariate_series_near_zero (φ := Int.castRingHom ℂ) hinv hu1
    (Complex.exp_ne_zero _) hv₀
  obtain ⟨Y, hY⟩ := q_param_small_of_large_im hδ
  refine ⟨fun a => (∑ i ∈ Finset.range (a / p),
      (MvPowerSeries.X 1 ^ p) ^ i * (MvPowerSeries.X 0 ^ p) ^ (a / p - 1 - i)) *
    indexed_bivariate_series (fun e : Fin 2 →₀ ℕ => p • e)
      (fun e => MvPowerSeries.coeff e (MvPowerSeries.invOfUnit u 1)), Y,
    fun τ₁ τ₂ h₁ h₂ hj a ha => ?_⟩
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨v, wed_100, h_ne_41⟩ := hu τ₁ τ₂
  obtain ⟨w, hw⟩ := hsum _ _ (hY τ₁ h₁) (hY τ₂ h₂)
  have hvw : v * w = 1 := by
    have h := has_bivariate_series_value.mul (φ := Int.castRingHom ℂ) wed_100 hw
    rw [hinv] at h
    exact HasSum.unique h has_bivariate_series_value.tendsto_of_flat_valuation_transfer
  rw [q_param_one_eq_pow_1 (p := p), q_param_one_eq_pow_1 (p := p)] at hw h_ne_41
  have hT₁ : qParam p (τ₁ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hT₂ : qParam p (τ₂ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  generalize qParam p (τ₁ : ℂ) = x at *
  generalize qParam p (τ₂ : ℂ) = y at *
  have hW := has_bivariate_series_value.exists_alg_closed_valuation_extension (φ := Int.castRingHom ℂ) (x := x) (y := y) (v := w)
    (g := fun e : Fin 2 →₀ ℕ => p • e) (smul_right_injective _ hp)
    (a := fun e => MvPowerSeries.coeff e (MvPowerSeries.invOfUnit u 1))
    (by simpa [pow_mul] using hw)
  have hG := has_bivariate_series_value.pol_100 (φ := Int.castRingHom ℂ) (x := x) (y := y) (Finset.range k)
    fun i _ => ((has_bivariate_series_value.has_bivariate_series_value_right.pow p).pow i).mul ((has_bivariate_series_value.has_bivariate_series_value_left.pow p).pow (k - 1 - i))
  simp only [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hp)]
  convert hG.mul hW using 1
  have eva_108 : (x * y) ^ p * (modular_discriminant τ₁ - modular_discriminant τ₂) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero hT₁ hT₂)) (sub_ne_zero.mpr hj)
  rw [div_eq_iff eva_108, mul_pow, h_ne_41, pow_mul, pow_mul, ← geom_sum₂_mul]
  linear_combination
    -(∑ i ∈ Finset.range k, (y ^ p) ^ i * (x ^ p) ^ (k - 1 - i)) * (y ^ p - x ^ p) * hvw

private lemma modular_expansion_condition_1.residue_character_sum_nonneg (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t)
    {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ZMod p) : 0 ≤ residue_character_sum c ψ a b d := by
  obtain ⟨-, -, szp_100⟩ := H
  obtain ⟨-, -, -, hei_109, -, -, mem_adjoint_orbit_approximation_1, -⟩ := szp_100 ψ hψ
  unfold residue_character_sum
  rw [← Nat.cast_mul]
  rcases le_or_gt (a * d) m₀ with h | h
  · have h1 := (mem_adjoint_orbit_approximation_1 (a * d) (prime_residue_element a b d) (Nat.mul_pos ha hd) h
      (by simp [prime_residue_element, Matrix.det_fin_two])).1
    have h2 : 0 ≤ wt t.1 t.2 ψ (prime_residue_element a b d) (a * d : ℕ) := by
      unfold wt
      positivity
    have h3 : (0 : ℝ) ≤ c ψ (-((a * d : ℕ) : ℤ)) (prime_residue_element a b d) := le_trans (by positivity) h1
    exact_mod_cast h3
  · exact (hei_109 _ _ (by omega)).ge

private lemma modular_expansion_condition_1.residue_character_sum_diagonal (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) :
    residue_integer_value c ψ m₀ = ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
      if a = d ∧ p ∣ a ∧ b = 0 then 24 * residue_character_sum c ψ a b d else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨-, -, szp_100⟩ := H
  obtain ⟨-, -, -, hei_109, -⟩ := szp_100 ψ hψ
  have h1 : ∀ a ∈ Finset.Icc 1 m₀, (∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
      if a = d ∧ p ∣ a ∧ b = 0 then 24 * residue_character_sum c ψ a b d else 0) =
      if p ∣ a then 24 * c ψ (-(a : ℤ) ^ 2) 0 else 0 := by
    intro a ha
    rw [Finset.sum_eq_single_of_mem a ha fun d _ hd => by simp [hd.symm]]
    split_ifs with hpa
    · have h0 : prime_residue_element (a : ℤ) (0 : ZMod p) a = 0 := by
        have : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hpa
        ext i j
        fin_cases i <;> fin_cases j <;> simp [prime_residue_element, this]
      simp [hpa, residue_character_sum, h0, sq]
    · simp [hpa]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, residue_integer_value, Finset.mul_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun a _ _ => a / p) (fun a ha _ => ?_)
    (fun a ha _ a' ha' _ h => ?_) (fun k hk matrix_comparison_of_local_data => ?_) (fun a ha _ => ?_)
  · obtain ⟨ha, k, rfl⟩ := Finset.mem_filter.mp ha
    rw [Finset.mem_Icc] at ha ⊢
    rw [Nat.mul_div_cancel_left k hp]
    refine ⟨Nat.pos_of_mul_pos_left ha.1, le_trans (Nat.le_mul_of_pos_left k hp) ha.2⟩
  · rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2, h,
      Nat.mul_div_cancel' (Finset.mem_filter.mp ha').2]
  · rw [Finset.mem_Icc] at hk
    refine ⟨p * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp hk.1, ?_⟩,
      dvd_mul_right _ _⟩, matrix_comparison_of_local_data, Nat.mul_div_cancel_left k hp⟩
    by_contra hlt
    refine matrix_comparison_of_local_data ?_
    rw [hei_109 _ _ ?_, mul_zero]
    have h2 : (m₀ : ℤ) < (p * k : ℕ) := by exact_mod_cast not_le.mp hlt
    nlinarith [Int.natCast_nonneg m₀]
  · rw [Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2]

private lemma modular_expansion_condition_1.residue_character_sum_diagonal_conj (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t)
    {s : ZMod p} (hs : s ≠ 0) (a d : ℤ) (b : ZMod p) :
    residue_character_sum c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) a (b * s) d =
      residue_character_sum c ψ a b d := by
  obtain ⟨-, -, szp_100⟩ := H
  obtain ⟨-, -, -, -, -, -, -, -, -, hconj⟩ := szp_100 ψ hψ
  have h1 : (!![1, 0; 0, s⁻¹] : residue_ring_mod_nat p) * !![1, 0; 0, s] = 1 := by
    simp [hs, Matrix.one_fin_two]
  have h2 : (!![1, 0; 0, s] : residue_ring_mod_nat p) * !![1, 0; 0, s⁻¹] = 1 := by
    simp [hs, Matrix.one_fin_two]
  have h := hconj ⟨_, _, h1, h2⟩ (-(a * d)) (prime_residue_element a b d)
  have h3 : (!![1, 0; 0, s⁻¹] : residue_ring_mod_nat p) * prime_residue_element a b d * !![1, 0; 0, s] = prime_residue_element a (b * s) d := by
    simp [prime_residue_element, mul_comm (s⁻¹), hs]
  unfold residue_character_sum
  rw [← h, ← h3]
  rfl

private lemma modular_expansion_condition_1.truncated_relation_diagonal_conjugation (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) {s : ZMod p} (hs : s ≠ 0) (k l) :
    (algebraic_relation_of_cofinite_specializations k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) + ext k (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) N₀)
      (Option.map (· * s) l) = (algebraic_relation_of_cofinite_specializations k c ψ + ext k ψ N₀) l := congrArg₂ (· + ·) (H.specialization_relation_diagonal_conjugation hψ hs k l) (extension_diagonal_conjugation hs k l)

private lemma modular_expansion_condition_1.residue_pair_coeff_diagonal_conjugation (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t)
    {s : ZMod p} (hs : s ≠ 0) (k : Fin 2) :
    residue_pair_coefficient k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ N₀ = residue_pair_coefficient k c ψ m₀ N₀ := by
  have dif_105 := hψ.conj hs
  have h1 : residue_component_value k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ =
      residue_component_value k c ψ m₀ := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight₀ s hs)]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (H.residue_character_sum_diagonal_conj hψ hs a d b)
  have h2 : residue_integer_value c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ = residue_integer_value c ψ m₀ := by
    rw [H.residue_character_sum_diagonal dif_105, H.residue_character_sum_diagonal hψ]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight₀ s hs)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.mulRight₀_apply, H.residue_character_sum_diagonal_conj hψ hs, mul_eq_zero, hs, or_false]
  have h3 := residue_statistic_invariant_mul hs (H.truncated_relation_diagonal_conjugation hψ hs k)
  rw [residue_pair_coefficient, residue_pair_coefficient, h1, h2, h3]

private noncomputable def residue_kernel_series (B : ℕ → MvPowerSeries (Fin 2) ℤ) (c : prime_residue_space_2 p)
    (ψ : PairedCoordinateIndices p) (m₀ : ℕ) : MvPowerSeries (Fin 2) ℤ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then B a ^ (24 * residue_character_sum c ψ a b d).toNat else 1

private lemma modular_expansion_condition_1.residue_sum_diagonal_conjugation (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t)
    {s : ZMod p} (hs : s ≠ 0) (B : ℕ → MvPowerSeries (Fin 2) ℤ) :
    residue_kernel_series B c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ = residue_kernel_series B c ψ m₀ := by
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  rw [← Equiv.prod_comp (Equiv.mulRight₀ s hs)]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp only [Equiv.mulRight₀_apply, H.residue_character_sum_diagonal_conj hψ hs, mul_eq_zero, hs, or_false]

private lemma zpow_sum_eq_prod {ι : Type*} (s : Finset ι) {J : ℂ} (blo_104 : J ≠ 0) (n : ι → ℤ) :
    J ^ (∑ i ∈ s, n i) = ∏ i ∈ s, J ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ blo_104, ih]

private lemma modular_expansion_condition_1.modular_expansion_of_difference_series (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t)
    {B : ℕ → MvPowerSeries (Fin 2) ℤ} {τ₁ τ₂ : ℍ} {J : ℂ} (blo_104 : J ≠ 0)
    (hB : ∀ a, p ∣ a → has_bivariate_series_value (Int.castRingHom ℂ) (qParam p τ₁) (qParam p τ₂) (B a)
      ((qParam p τ₂ ^ a - qParam p τ₁ ^ a) / J)) :
    has_bivariate_series_value (prime_complex_subring p).subtype (qParam p τ₁) (qParam p τ₂)
      (local_bivariate_series c ψ m₀ * MvPowerSeries.map (Int.castRingHom _) (residue_kernel_series B c ψ m₀))
      (residue_kernel_1 c ψ m₀ τ₁ τ₂ ^ 24 / J ^ residue_integer_value c ψ m₀) := by
  rw [H.residue_character_sum_diagonal hψ, residue_kernel_1, local_bivariate_series, residue_kernel_series]
  simp only [zpow_sum_eq_prod _ blo_104, map_prod, ← Finset.prod_pow, ← Finset.prod_div_distrib,
    ← Finset.prod_mul_distrib]
  refine has_bivariate_series_value.witt_filtration_finset_prod _ fun a ha => has_bivariate_series_value.witt_filtration_finset_prod _ fun d hd => has_bivariate_series_value.witt_filtration_finset_prod _ fun b _ => ?_
  have h0 := H.residue_character_sum_nonneg hψ (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hd).1 b
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  have hn' : (24 * (n : ℤ)).toNat = n * 24 := by omega
  rw [hn, hn', zpow_natCast, ← pow_mul]
  split_ifs with h
  · obtain ⟨rfl, hpa, rfl⟩ := h
    have h1 : J ^ (24 * (n : ℤ)) = J ^ (n * 24) := by
      rw [← zpow_natCast]
      congr 1
      push_cast
      ring
    rw [one_mul, h1, ← div_pow, AddChar.map_zero_eq_one, one_mul]
    exact ((hB a hpa).pow _).power_series_condition_map
  · have h1 : (prime_complex_subring p).subtype (prime_subring_element p ^ b.val) = ZMod.stdAddChar b := by
      rw [map_pow]
      change ZMod.stdAddChar (1 : ZMod p) ^ b.val = _
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [map_one, mul_one, zpow_zero, div_one, ← h1]
    exact ((has_bivariate_series_value.has_bivariate_series_value_right.pow d).fg_adjoin_and_is_transcendence_basis ((has_bivariate_series_value.const _).mul (has_bivariate_series_value.has_bivariate_series_value_left.pow a))).pow _

omit [Fact p.Prime] in
private lemma combine_laurent_powers {T : ℂ} (hT : T ≠ 0) {A : ℕ} {α e o : ℤ}
    (h : 24 * α - o - p * e ≤ A) :
    T ^ (A - (24 * α - o - p * e)).toNat * T ^ (-o) =
      T ^ A * (T ^ (-α)) ^ 24 * (T ^ p) ^ e := by
  simp only [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hT]
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr h)]
  congr 1
  push_cast
  ring

private lemma scaled_kernel_eq_residue_quotient {A : ℕ} (hA : ∀ k, residue_pair_coefficient k c ψ m₀ N₀ ≤ A) (τ₁ τ₂ : ℍ) :
    (qParam p τ₁ * qParam p τ₂) ^ A * two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂ =
      residue_kernel_1 c ψ m₀ τ₁ τ₂ ^ 24 /
          ((qParam p τ₁ * qParam p τ₂) ^ p * (modular_discriminant τ₁ - modular_discriminant τ₂)) ^ residue_integer_value c ψ m₀ *
        ((p : ℂ) ^ (12 * algebraic_relation_of_cofinite_specializations 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none) *
          qParam p τ₁ ^ (A - residue_pair_coefficient 0 c ψ m₀ N₀).toNat *
          qParam p τ₂ ^ (A - residue_pair_coefficient 1 c ψ m₀ N₀).toNat) *
        Complex.exp (24 * modular_pair_value c ψ τ₁ τ₂) *
        (qParam p τ₁ ^ (-projective_residue_sum (algebraic_relation_of_cofinite_specializations 0 c ψ + ext 0 ψ N₀)) * projective_modular_product (algebraic_relation_of_cofinite_specializations 0 c ψ + ext 0 ψ N₀) τ₁ *
          (qParam p τ₂ ^ (-projective_residue_sum (algebraic_relation_of_cofinite_specializations 1 c ψ + ext 1 ψ N₀)) * projective_modular_product (algebraic_relation_of_cofinite_specializations 1 c ψ + ext 1 ψ N₀) τ₂)) := by
  have hT₁ : qParam p (τ₁ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hT₂ : qParam p (τ₂ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have k₁ := eq_div_of_mul_eq (zpow_ne_zero (residue_integer_value c ψ m₀) (pow_ne_zero p hT₁))
    (combine_laurent_powers hT₁ (hA 0)).symm
  have k₂ := eq_div_of_mul_eq (zpow_ne_zero (residue_integer_value c ψ m₀) (pow_ne_zero p hT₂))
    (combine_laurent_powers hT₂ (hA 1)).symm
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Complex.exp (24 * modular_pair_value c ψ τ₁ τ₂) = Complex.exp (modular_pair_value c ψ τ₁ τ₂) ^ 24 := by
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat]
  rw [two_variable_modular_kernel, residue_kernel, parabolic_lie_automorphism_exp_of_nilpotent_ad, residue_pair_coefficient, residue_pair_coefficient, mul_pow (qParam p (τ₁ : ℂ)) _ p, mul_zpow,
    mul_zpow, paired_modular_sum, paired_modular_sum]
  simp only [mul_div_assoc, mul_pow]
  generalize (qParam p (τ₁ : ℂ) ^ p) ^ residue_integer_value c ψ m₀ = a₁ at *
  generalize (qParam p (τ₂ : ℂ) ^ p) ^ residue_integer_value c ψ m₀ = a₂ at *
  generalize (modular_discriminant τ₁ - modular_discriminant τ₂) ^ residue_integer_value c ψ m₀ = a₃
  generalize projective_modular_product (algebraic_relation_of_cofinite_specializations 0 c ψ + ext 0 ψ N₀) τ₁ = b₁
  generalize projective_modular_product (algebraic_relation_of_cofinite_specializations 1 c ψ + ext 1 ψ N₀) τ₂ = b₂
  linear_combination ((p : ℂ) ^ (12 * algebraic_relation_of_cofinite_specializations 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none) *
    residue_kernel_1 c ψ m₀ τ₁ τ₂ ^ 24 * Complex.exp (modular_pair_value c ψ τ₁ τ₂) ^ 24 * b₁ * b₂ / a₃) *
    congr($k₁ * $k₂)

theorem modular_expansion_condition_1.modular_kernel_expansion_1 (H : modular_expansion_condition_1 t N₀ m₀ c F) (_ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ k, residue_pair_coefficient k c ψ m₀ N₀ ≤ A) :
    ∃ G : PairedCoordinateIndices p → MvPowerSeries (Fin 2) (prime_complex_subring p),
      (∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → represents_bivariate_expansion A (two_variable_modular_kernel c ψ m₀ N₀) (local_bivariate_series c ψ m₀ * G ψ)) ∧
      ∀ (σ : prime_complex_subring p ≃+* prime_complex_subring p) (s : ZMod p), s ≠ 0 →
        σ (prime_subring_element p) = prime_subring_element p ^ s.val → ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t →
          MvPowerSeries.map σ.toRingHom (G ψ) = G (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) := by
  obtain ⟨P, hP, h_loc_9292⟩ := H.exists_normalized_kernel_expansion
  obtain ⟨V, hV, h_arg_9107⟩ := has_sum_laurent_expansion (p := p)
  obtain ⟨B, Y, hB⟩ := bivariate_difference_series_value p
  refine ⟨fun ψ => MvPowerSeries.map (Int.castRingHom _) (residue_kernel_series B c ψ m₀) *
      MvPowerSeries.map (Int.castRingHom _)
        (MvPowerSeries.C ((p : ℤ) ^ (12 * algebraic_relation_of_cofinite_specializations 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none)) *
          MvPowerSeries.X 0 ^ (A - residue_pair_coefficient 0 c ψ m₀ N₀).toNat *
          MvPowerSeries.X 1 ^ (A - residue_pair_coefficient 1 c ψ m₀ N₀).toNat) * P ψ *
      (indexed_bivariate_series (Finsupp.single 0) (fun n => PowerSeries.coeff n (V (algebraic_relation_of_cofinite_specializations 0 c ψ + ext 0 ψ N₀))) *
        indexed_bivariate_series (Finsupp.single 1) (fun n => PowerSeries.coeff n (V (algebraic_relation_of_cofinite_specializations 1 c ψ + ext 1 ψ N₀)))),
    fun ψ hψ => ?_, fun σ s hs hσ ψ hψ => ?_⟩
  · obtain ⟨-, Y', hY'⟩ := hP ψ hψ
    refine ⟨max Y Y', fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
    rw [max_lt_iff] at h₁ h₂
    have hT₁ : qParam p (τ₁ : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hT₂ : qParam p (τ₂ : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hj' : modular_discriminant τ₁ - modular_discriminant τ₂ ≠ 0 := sub_ne_zero.mpr hj
    have e₁ := H.modular_expansion_of_difference_series hψ (mul_ne_zero (pow_ne_zero p (mul_ne_zero hT₁ hT₂)) hj')
      (hB τ₁ τ₂ h₁.1 h₂.1 hj)
    have e₂ := (((has_bivariate_series_value.const (x := qParam p τ₁) (y := qParam p τ₂)
      ((p : ℤ) ^ (12 * algebraic_relation_of_cofinite_specializations 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none))).mul
      (has_bivariate_series_value.has_bivariate_series_value_left.pow (A - residue_pair_coefficient 0 c ψ m₀ N₀).toNat)).mul
      (has_bivariate_series_value.has_bivariate_series_value_right.pow (A - residue_pair_coefficient 1 c ψ m₀ N₀).toNat)).power_series_condition_map
      (φ := (prime_complex_subring p).subtype)
    have e₃ : has_bivariate_series_value (prime_complex_subring p).subtype _ _ (P ψ) _ := hY' τ₁ τ₂ h₁.2 h₂.2
    have e₄ := has_bivariate_series_value.exists_alg_closed_valuation_extension (φ := (prime_complex_subring p).subtype) (x := qParam p τ₁)
      (y := qParam p τ₂) (Finsupp.single_injective (0 : Fin 2))
      (a := fun n => PowerSeries.coeff n (V (algebraic_relation_of_cofinite_specializations 0 c ψ + ext 0 ψ N₀)))
      (by simpa [-_root_.zpow_neg] using (hV _).2 τ₁)
    have e₅ := has_bivariate_series_value.exists_alg_closed_valuation_extension (φ := (prime_complex_subring p).subtype) (x := qParam p τ₁)
      (y := qParam p τ₂) (Finsupp.single_injective (1 : Fin 2))
      (a := fun n => PowerSeries.coeff n (V (algebraic_relation_of_cofinite_specializations 1 c ψ + ext 1 ψ N₀)))
      (by simpa [-_root_.zpow_neg] using (hV _).2 τ₂)
    have e := ((e₁.mul e₂).mul e₃).mul (e₄.mul e₅)
    simp only [mul_assoc (local_bivariate_series c ψ m₀)] at e
    rw [scaled_kernel_eq_residue_quotient (hA ψ hψ)]
    rw [map_pow (Int.castRingHom ℂ), map_natCast] at e
    exact e
  · have hint : ∀ S : MvPowerSeries (Fin 2) ℤ, MvPowerSeries.map σ.toRingHom
        (MvPowerSeries.map (Int.castRingHom (prime_complex_subring p)) S) =
        MvPowerSeries.map (Int.castRingHom (prime_complex_subring p)) S := fun S => by
      ext e
      simp
    have hVc : ∀ k, (fun n => σ.toRingHom (PowerSeries.coeff n (V (algebraic_relation_of_cofinite_specializations k c ψ + ext k ψ N₀)))) =
        fun n => PowerSeries.coeff n (V (algebraic_relation_of_cofinite_specializations k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) +
          ext k (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) N₀)) := fun k => by
      funext n
      rw [← h_arg_9107 σ s hs hσ _ _ (H.truncated_relation_diagonal_conjugation hψ hs k), PowerSeries.coeff_map]
    rw [map_mul, map_mul, map_mul, hint, hint, h_loc_9292 σ s hs hσ ψ hψ,
      map_mul (MvPowerSeries.map σ.toRingHom),
      map_weighted_series (Finsupp.single_injective _), map_weighted_series (Finsupp.single_injective _),
      hVc, hVc]
    simp only [H.residue_pair_coeff_diagonal_conjugation hψ hs, H.residue_sum_diagonal_conjugation hψ hs, show algebraic_relation_of_cofinite_specializations 0 c _ none = _ from H.specialization_relation_diagonal_conjugation hψ hs 0 none,
      fun k => show ext k _ N₀ none = _ from extension_diagonal_conjugation (ψ := ψ) hs k none]

end PrimeValuations.E
