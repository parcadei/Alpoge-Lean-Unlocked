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

namespace series_differentiation
open HahnSeries (single)

theorem derivative_coeff_eq (x : ℂ⸨X⸩) (n : ℤ) : (aev_100 x).coeff n = ((n : ℂ) + 1) * x.coeff (n + 1) := by
  simp [aev_100, LaurentSeries.hasseDeriv_coeff, zsmul_eq_mul]

theorem hahn_coeff_of_power_series (p : PowerSeries ℂ) (n : ℤ) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff n =
      if 0 ≤ n then PowerSeries.coeff n.toNat p else 0 := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp [HahnSeries.ofPowerSeries_apply_coeff]
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨m, hm⟩
    simp at hm
    omega

theorem deriv_of_power_series (p : PowerSeries ℂ) :
    aev_100 (HahnSeries.ofPowerSeries ℤ ℂ p) =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (R := ℂ) p) := by
  ext n
  rw [derivative_coeff_eq, hahn_coeff_of_power_series, hahn_coeff_of_power_series]
  by_cases h : 0 ≤ n
  · rw [ite_eq_left (by omega), ite_eq_left h, PowerSeries.coeff_derivative]
    have : (n + 1).toNat = n.toNat + 1 := by omega
    rw [this, mul_comm]
    congr 1
    have h2 : ((n.toNat : ℤ) : ℂ) = (n : ℂ) := by rw [Int.toNat_of_nonneg h]
    rw [← h2]
    push_cast
    ring
  · rw [ite_eq_right h]
    by_cases h' : n = -1
    · subst h'
      simp
    · rw [ite_eq_right (by omega), mul_zero]

theorem laurent_deriv_single_mul (a : ℤ) (x : ℂ⸨X⸩) :
    aev_100 (single a (1 : ℂ) * x) = single (a - 1) (a : ℂ) * x + single a (1 : ℂ) * aev_100 x := by
  ext n
  rw [HahnSeries.coeff_add, derivative_coeff_eq, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    HahnSeries.coeff_single_mul, derivative_coeff_eq]
  have h1 : n - (a - 1) = n + 1 - a := by ring
  have h2 : n - a + 1 = n + 1 - a := by ring
  rw [h1, h2, show n + 1 - a = n + 1 - a from rfl]
  push_cast
  ring

theorem single_eq_uniformizer_zpow (m : ℤ) : (single m (1 : ℂ) : ℂ⸨X⸩) = (single 1 (1 : ℂ) : ℂ⸨X⸩) ^ m := by
  rcases m with j | j
  · simp [HahnSeries.single_pow]
  · rw [zpow_negSucc, HahnSeries.single_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [HahnSeries.single_mul_single]
    simp only [one_pow, mul_one, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [Int.negSucc_eq]
    simp

theorem laurent_single_one_ne_zero : (single 1 (1 : ℂ) : ℂ⸨X⸩) ≠ 0 := by
  simp

theorem exists_sum_variables_mul (x : ℂ⸨X⸩) : x = single x.order (1 : ℂ) *
    HahnSeries.ofPowerSeries ℤ ℂ x.powerSeriesPart := by
  rw [LaurentSeries.ofPowerSeries_powerSeriesPart, ← mul_assoc, HahnSeries.single_mul_single]
  simp

theorem laurent_deriv_mul (x y : ℂ⸨X⸩) : aev_100 (x * y) = x * aev_100 y + y * aev_100 x := by
  obtain ⟨a, P, hx⟩ : ∃ a P, x = single a (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ P :=
    ⟨_, _, exists_sum_variables_mul x⟩
  obtain ⟨b, Q, hy⟩ : ∃ b Q, y = single b (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ Q :=
    ⟨_, _, exists_sum_variables_mul y⟩
  subst hx hy
  have hPQ : aev_100 (HahnSeries.ofPowerSeries ℤ ℂ (P * Q)) = HahnSeries.ofPowerSeries ℤ ℂ P *
      aev_100 (HahnSeries.ofPowerSeries ℤ ℂ Q) + HahnSeries.ofPowerSeries ℤ ℂ Q *
      aev_100 (HahnSeries.ofPowerSeries ℤ ℂ P) := by
    rw [deriv_of_power_series, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, deriv_of_power_series,
      deriv_of_power_series]
  have hs : (single (a + b) (1 : ℂ) : ℂ⸨X⸩) = single a 1 * single b 1 := by
    rw [HahnSeries.single_mul_single, mul_one]
  have hxy : single a (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ P *
      (single b (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ Q) =
      single (a + b) (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ (P * Q) := by
    rw [hs, map_mul]; ring
  rw [hxy, laurent_deriv_single_mul, hPQ, laurent_deriv_single_mul, laurent_deriv_single_mul]
  have e1 : ∀ (m : ℤ) (c : ℂ), (single m c : ℂ⸨X⸩) = HahnSeries.C c * single m (1 : ℂ) := by
    intro m c
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [e1 (a + b - 1), e1 (a - 1), e1 (b - 1)]
  rw [single_eq_uniformizer_zpow (a + b - 1), single_eq_uniformizer_zpow (a - 1), single_eq_uniformizer_zpow (b - 1),
    single_eq_uniformizer_zpow (a + b), single_eq_uniformizer_zpow a, single_eq_uniformizer_zpow b]
  set t : ℂ⸨X⸩ := single 1 (1 : ℂ)
  have ht : t ≠ 0 := laurent_single_one_ne_zero
  have complex_linear_part_basis : t ^ a = t * t ^ (a - 1) := by rw [← zpow_one_add₀ ht]; ring_nf
  have antilinear_part_eq : t ^ b = t * t ^ (b - 1) := by rw [← zpow_one_add₀ ht]; ring_nf
  have h_loc_9455 : t ^ (a + b - 1) = t * t ^ (a - 1) * t ^ (b - 1) := by
    rw [mul_assoc, ← zpow_add₀ ht, ← zpow_one_add₀ ht]; ring_nf
  have h_loc_21794 : t ^ (a + b) = t * t * t ^ (a - 1) * t ^ (b - 1) := by
    rw [mul_assoc, mul_assoc, ← zpow_add₀ ht, ← zpow_one_add₀ ht, ← zpow_one_add₀ ht]; ring_nf
  rw [h_loc_9455, h_loc_21794, complex_linear_part_basis, antilinear_part_eq]
  push_cast
  simp only [map_add]
  ring

def laurent_derivation : Derivation ℂ ℂ⸨X⸩ ℂ⸨X⸩ where
  toFun := aev_100
  map_add' x y := map_add (LaurentSeries.derivative ℂ) x y
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [Algebra.smul_def, Genus_1.laurent_series_smul_eq_mul c (aev_100 x), Genus_1.algebra_map_eq_single_zero_3]
    ext n
    rw [derivative_coeff_eq, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, derivative_coeff_eq]
    simp only [sub_zero]
    ring
  map_one_eq_zero' := by
    ext n
    show (aev_100 1).coeff n = (0 : ℂ⸨X⸩).coeff n
    rw [derivative_coeff_eq, HahnSeries.coeff_one, HahnSeries.coeff_zero]
    by_cases h : n = -1
    · subst h; simp
    · rw [ite_eq_right (by omega)]; simp
  leibniz' x y := by
    show aev_100 (x * y) = x • aev_100 y + y • aev_100 x
    rw [smul_eq_mul, smul_eq_mul]; exact laurent_deriv_mul x y

theorem laurent_derivation_eq (x : ℂ⸨X⸩) : laurent_derivation x = aev_100 x := rfl

end series_differentiation

namespace series_differentiation
open HahnSeries (single)

def coordinate_linear_map_2 (u : ℂ⸨X⸩) : Prop := ∀ m < 0, u.coeff m = 0

theorem order_nonneg_of_coordinate {u : ℂ⸨X⸩} (h : coordinate_linear_map_2 u) (hu : u ≠ 0) : 0 ≤ u.order := by
  by_contra h'
  have h2 := HahnSeries.leadingCoeff_ne_zero.mpr hu
  rw [HahnSeries.leadingCoeff_eq] at h2
  exact h2 (h _ (by omega))

theorem coordinate_condition_mul {u v : ℂ⸨X⸩} (hu : coordinate_linear_map_2 u) (wed_100 : coordinate_linear_map_2 v) : coordinate_linear_map_2 (u * v) := by
  intro m hm
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases height_cons_one_le_sum : v = 0
  · simp [height_cons_one_le_sum]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hu0 height_cons_one_le_sum]
  have := order_nonneg_of_coordinate hu hu0
  have := order_nonneg_of_coordinate wed_100 height_cons_one_le_sum
  omega

theorem coordinate_condition_one : coordinate_linear_map_2 1 := by
  intro m hm
  rw [HahnSeries.coeff_one, ite_eq_right (by omega)]

theorem coordinate_condition_pow_1 {u : ℂ⸨X⸩} (hu : coordinate_linear_map_2 u) (n : ℕ) : coordinate_linear_map_2 (u ^ n) := by
  induction n with
  | zero => simpa using coordinate_condition_one
  | succ n ih => rw [pow_succ]; exact coordinate_condition_mul ih hu

theorem coordinate_linear_map_derivative {u : ℂ⸨X⸩} (hu : coordinate_linear_map_2 u) : coordinate_linear_map_2 (aev_100 u) := by
  intro m hm
  rw [derivative_coeff_eq]
  by_cases h : m = -1
  · subst h; simp
  · rw [hu _ (by omega), mul_zero]

theorem residue_derivative_eq_zero_2 (u : ℂ⸨X⸩) : (aev_100 u).coeff (-1) = 0 := by
  rw [derivative_coeff_eq]; simp

theorem coeff_algebra_map_mul (c : ℂ) (u : ℂ⸨X⸩) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ c * u).coeff n = c * u.coeff n := by
  rw [Genus_1.algebra_map_eq_single_zero_3, HahnSeries.coeff_single_mul, sub_zero]

theorem residue_frobenius_iterate {τ : ℂ⸨X⸩} (h0 : ∀ n < 1, τ.coeff n = 0) (h1 : τ.coeff 1 = 1) (m : ℤ) :
    (τ ^ m * aev_100 τ).coeff (-1) = if m = -1 then 1 else 0 := by
  have hτ : τ ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
  split_ifs with hm
  · subst hm
    set w : ℂ⸨X⸩ := single (-1) (1 : ℂ) * τ with hw
    have h_lt_855 : τ = single 1 (1 : ℂ) * w := by
      rw [hw, ← mul_assoc, HahnSeries.single_mul_single]; simp
    have hwn : coordinate_linear_map_2 w := by
      intro m hm
      rw [hw, HahnSeries.coeff_single_mul]
      rw [one_mul]; exact h0 (m - -1) (by omega)
    have hw0 : w.coeff 0 = 1 := by
      rw [hw, HahnSeries.coeff_single_mul]; simpa using h1
    have h_loc_7145 : w ≠ 0 := by
      intro h; rw [h] at hw0; simp at hw0
    have hwo : w.order = 0 := by
      have := HahnSeries.order_le_of_coeff_ne_zero (x := w) (g := 0)
        (by rw [hw0]; exact one_ne_zero)
      have := order_nonneg_of_coordinate hwn h_loc_7145
      omega
    have hwi : coordinate_linear_map_2 w⁻¹ := by
      have h_loc_11356 : w⁻¹ ≠ 0 := inv_ne_zero h_loc_7145
      have ho := HahnSeries.order_mul h_loc_11356 h_loc_7145
      rw [inv_mul_cancel₀ h_loc_7145, HahnSeries.order_one, hwo] at ho
      intro m hm
      apply HahnSeries.coeff_eq_zero_of_lt_order
      omega
    have hd : aev_100 τ = w + single 1 (1 : ℂ) * aev_100 w := by
      rw [h_lt_855, laurent_deriv_single_mul]; simp
    have ht : (single 1 (1 : ℂ) : ℂ⸨X⸩) ≠ 0 := laurent_single_one_ne_zero
    have key : τ ^ (-1 : ℤ) * aev_100 τ = single (-1) (1 : ℂ) + w⁻¹ * aev_100 w := by
      rw [hd, zpow_neg_one, h_lt_855, mul_inv, mul_add]
      have e : (single (-1) (1 : ℂ) : ℂ⸨X⸩) = (single 1 (1 : ℂ))⁻¹ := by
        rw [single_eq_uniformizer_zpow (-1), zpow_neg_one]
      rw [e]
      field_simp
    rw [key, HahnSeries.coeff_add, coordinate_condition_mul hwi (coordinate_linear_map_derivative hwn) _ (by omega)]
    simp
  · have hD := Derivation.leibniz_zpow laurent_derivation τ (m + 1)
    rw [laurent_derivation_eq, laurent_derivation_eq, add_sub_cancel_right] at hD
    have e : aev_100 (τ ^ (m + 1)) = algebraMap ℂ ℂ⸨X⸩ ((m : ℂ) + 1) * (τ ^ m * aev_100 τ) := by
      rw [hD, zsmul_eq_mul, smul_eq_mul]
      have : ((m + 1 : ℤ) : ℂ⸨X⸩) = algebraMap ℂ ℂ⸨X⸩ ((m : ℂ) + 1) := by
        rw [map_add, map_one, map_intCast]; push_cast; ring
      rw [this]
    have := residue_derivative_eq_zero_2 (τ ^ (m + 1))
    rw [e, coeff_algebra_map_mul] at this
    have hm1 : (m : ℂ) + 1 ≠ 0 := by
      intro h
      apply hm
      have : ((m + 1 : ℤ) : ℂ) = 0 := by push_cast; exact h
      have := Int.cast_eq_zero.mp this
      omega
    exact (mul_eq_zero.mp this).resolve_left hm1

end series_differentiation

namespace series_differentiation
open HahnSeries (single)

theorem single_eq_const_mul_zpow (j : ℤ) (c : ℂ) :
    (single j c : ℂ⸨X⸩) = algebraMap ℂ ℂ⸨X⸩ c * (single 1 (1 : ℂ) : ℂ⸨X⸩) ^ j := by
  rw [← single_eq_uniformizer_zpow, Genus_1.algebra_map_eq_single_zero_3, HahnSeries.single_mul_single, zero_add, mul_one]

theorem residue_shifted_differential (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (hΨ : has_unit_multiplier 1 Ψ) (d : ℂ⸨X⸩) (e : ℤ) :
    (Ψ d * Ψ (single 1 (1 : ℂ)) ^ e * aev_100 (Ψ (single 1 (1 : ℂ)))).coeff (-1) =
      d.coeff (-1 - e) := by
  set τ := Ψ (single 1 (1 : ℂ)) with h_arg_5288
  have hs0 : ∀ m < (1 : ℤ), (single 1 (1 : ℂ) : ℂ⸨X⸩).coeff m = 0 := by
    intro m hm; rw [HahnSeries.coeff_single_of_ne (by omega)]
  have h_le_4907 : ∀ m < (1 : ℤ), τ.coeff m = 0 := (hΨ 1 _ hs0).1
  have hτ1 : τ.coeff 1 = 1 := by
    rw [(hΨ 1 _ hs0).2]; simp
  have hτ : τ ≠ 0 := by
    intro h; rw [h] at hτ1; simp at hτ1
  have h_ne_zero_165 : coordinate_linear_map_2 τ := fun m hm => h_le_4907 m (by omega)
  have h_loc_5081 : ∀ (j : ℤ) (c : ℂ), Ψ (single j c) = algebraMap ℂ ℂ⸨X⸩ c * τ ^ j := by
    intro j c
    rw [single_eq_const_mul_zpow, map_mul, AlgEquiv.commutes, map_zpow₀]
  set N : ℕ := (-e).toNat with hN
  set L : ℤ := min d.order (-1 - e) with hL
  set p : ℂ⸨X⸩ := ∑ j ∈ Finset.Ico L (N : ℤ), single j (d.coeff j) with hp
  have hpc : ∀ m, p.coeff m = if m ∈ Finset.Ico L (N : ℤ) then d.coeff m else 0 := by
    intro m
    rw [hp, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_single]
    by_cases combine_arithmetic_bounds : m ∈ Finset.Ico L (N : ℤ)
    · rw [if_pos combine_arithmetic_bounds, Finset.sum_eq_single m]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd combine_arithmetic_bounds h
    · rw [if_neg combine_arithmetic_bounds]
      apply Finset.sum_eq_zero
      intro j hj
      have : m ≠ j := fun h => combine_arithmetic_bounds (h ▸ hj)
      simp [this]
  set r : ℂ⸨X⸩ := single (-(N : ℤ)) (1 : ℂ) * (d - p) with hr
  have hdr : d = p + single (N : ℤ) (1 : ℂ) * r := by
    rw [hr, ← mul_assoc, HahnSeries.single_mul_single]
    simp
  have hrn : coordinate_linear_map_2 r := by
    intro m hm
    rw [hr, HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_sub, hpc]
    by_cases combine_arithmetic_bounds : m - -(N : ℤ) ∈ Finset.Ico L (N : ℤ)
    · rw [if_pos combine_arithmetic_bounds, sub_self]
    · rw [if_neg combine_arithmetic_bounds, sub_zero]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      simp only [Finset.mem_Ico, not_and, not_lt] at combine_arithmetic_bounds
      have : m - -(N : ℤ) < N := by omega
      by_contra hc
      push_neg at hc
      have h1 : L ≤ m - -(N : ℤ) := le_trans (min_le_left _ _) hc
      exact absurd (combine_arithmetic_bounds h1) (by omega)
  have h_loc_11112 : coordinate_linear_map_2 (Ψ r) := fun m hm => (hΨ 0 r (fun m hm => hrn m hm)).1 m hm
  have h_le_556 : Ψ d = ∑ j ∈ Finset.Ico L (N : ℤ), algebraMap ℂ ℂ⸨X⸩ (d.coeff j) * τ ^ j +
      τ ^ (N : ℤ) * Ψ r := by
    conv_lhs => rw [hdr]
    rw [map_add, map_mul, hp, map_sum, h_loc_5081, map_one, one_mul]
    simp only [h_loc_5081]
  have hNe : 0 ≤ (N : ℤ) + e := by omega
  have eq : Ψ d * τ ^ e * aev_100 τ = ∑ j ∈ Finset.Ico L (N : ℤ), algebraMap ℂ ℂ⸨X⸩ (d.coeff j) *
      (τ ^ (j + e) * aev_100 τ) + τ ^ (((N : ℤ) + e).toNat) * (Ψ r * aev_100 τ) := by
    rw [h_le_556, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [zpow_add₀ hτ]; ring
    · rw [← zpow_natCast, Int.toNat_of_nonneg hNe, zpow_add₀ hτ]; ring
  rw [eq, HahnSeries.coeff_add, coordinate_condition_mul (coordinate_condition_pow_1 h_ne_zero_165 _) (coordinate_condition_mul h_loc_11112 (coordinate_linear_map_derivative h_ne_zero_165)) _ (by omega),
    add_zero, HahnSeries.coeff_sum]
  simp only [coeff_algebra_map_mul, residue_frobenius_iterate h_le_4907 hτ1]
  have h_exists_120 : ∀ j : ℤ, (j + e = -1) ↔ (j = -1 - e) := fun j => by omega
  simp only [h_exists_120, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  rw [if_pos]
  simp only [Finset.mem_Ico]
  constructor
  · exact min_le_right _ _
  · omega

end series_differentiation

namespace series_differentiation

theorem trace_power_specialization {K : Type} [Field K] [Algebra ℂ K] {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} (φ : A)
    (b : Fin k → A) (hb : Dua_100 φ b) (M : Fin k → Fin k → ℂ[X]) (y : A)
    (hM : ∀ a, y * b a = ∑ a', aeval φ (M a a') * b a') (h : Fin k → (A →ₐ[ℂ] K))
    (hinj : Function.Injective h) (t : K) (ht : ∀ j, h j φ = t) :
    aeval t (∑ a, M a a) = ∑ j, h j y := by
  classical
  set V : Matrix (Fin k) (Fin k) K := Matrix.of fun a j => h j (b a) with hV
  have exi_115 : ∀ j (P : ℂ[X]), h j (aeval φ P) = aeval t P := by
    intro j P; rw [← Polynomial.aeval_algHom_apply, ht]
  have dif_105 : V.det ≠ 0 := by
    intro h0
    obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply height_cons_one_le_sum
    have hg : Function.Injective (fun j => (h j : A →* K)) := by
      intro i j hij
      apply hinj
      ext z
      exact congrArg (fun f : A →* K => f z) hij
    have hli := (linearIndependent_monoidHom A K).comp _ hg
    have hsum : ∑ j, v j • ((fun f : A →* K => (f : A → K)) ∘ (fun j => (h j : A →* K))) j
        = 0 := by
      funext z
      obtain ⟨q, hq, -⟩ := hb z
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
        Pi.zero_apply, MonoidHom.coe_coe]
      rw [hq]
      simp only [map_sum, map_mul, exi_115, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro a _
      have ha := congrFun wed_100 a
      simp only [Matrix.mulVec, dotProduct, hV, Matrix.of_apply, Pi.zero_apply] at ha
      calc ∑ j, v j * (aeval t (q a) * h j (b a))
          = aeval t (q a) * ∑ j, h j (b a) * v j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [ha, mul_zero]
    exact funext (Fintype.linearIndependent_iff.mp hli v hsum)
  set M' : Matrix (Fin k) (Fin k) K := Matrix.of fun a a' => aeval t (M a a') with hM'
  have h_loc_23753 : M' * V = V * Matrix.diagonal (fun j => h j y) := by
    ext a j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [hM', hV, Matrix.of_apply]
    have := congrArg (h j) (hM a)
    simp only [map_mul, map_sum, exi_115] at this
    rw [← this, mul_comm]
  have hinv : IsUnit V.det := isUnit_iff_ne_zero.mpr dif_105
  have h_loc_11489 : M' = V * Matrix.diagonal (fun j => h j y) * V⁻¹ := by
    rw [← h_loc_23753, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hinv, Matrix.mul_one]
  have trace_bound_of_entry_bounds : M'.trace = ∑ j, h j y := by
    rw [h_loc_11489, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hinv,
      Matrix.one_mul, Matrix.trace_diagonal]
  rw [map_sum, ← trace_bound_of_entry_bounds]
  simp [Matrix.trace, hM']

theorem finsum_homogeneous_system {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} (φ : A) (b : Fin k → A) (hb : Dua_100 φ b)
    (M : Fin k → Fin k → ℂ[X]) (y : A) (hM : ∀ a, y * b a = ∑ a', aeval φ (M a a') * b a')
    (T : ℂ) (hT : (homogeneous_system_of_integral_extension φ T).ncard = k) : ∑ᶠ x ∈ homogeneous_system_of_integral_extension φ T, x y = (∑ a, M a a).eval T := by
  classical
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exfalso
      obtain ⟨q, hq, -⟩ := hb 1
      simp at hq
    · exact hk
  have hfin : (homogeneous_system_of_integral_extension φ T).Finite := Set.finite_of_ncard_pos (by omega)
  set s := hfin.toFinset with hs
  have hcard : s.card = k := by rw [Set.ncard_eq_toFinset_card _ hfin] at hT; exact hT
  let e : Fin k ≃ s := (s.equivFin.trans (finCongr hcard)).symm
  have hmem : ∀ j, (e j).1 ∈ homogeneous_system_of_integral_extension φ T := fun j => hfin.mem_toFinset.mp (e j).2
  have hinj : Function.Injective (fun j => (e j).1) := fun i j hij =>
    e.injective (Subtype.ext hij)
  have := trace_power_specialization (K := ℂ) φ b hb M y hM (fun j => (e j).1) hinj T (fun j => hmem j)
  rw [Polynomial.coe_aeval_eq_eval] at this
  rw [this, finsum_mem_eq_finite_toFinset_sum _ hfin, ← hs, ← Finset.sum_coe_sort s]
  exact (Equiv.sum_comp e (fun x : s => x.1 y)).symm

end series_differentiation

namespace series_differentiation
open HahnSeries (single)

theorem cond_1 (k : ℕ) (hk : 0 < k) (n : ℤ) (j : ℕ) (h : (k : ℤ) * n = (j : ℤ) * k) :
    (j : ℤ) = n := by
  have h2 : (k : ℤ) * (n - j) = 0 := by rw [mul_sub, h]; ring
  rcases mul_eq_zero.mp h2 with h3 | h3 <;> omega

theorem coeff_aeval_inverse_pow (k : ℕ) (hk : 0 < k) (Q : ℂ[X]) (n : ℤ) :
    (aeval (single (-(k : ℤ)) (1 : ℂ) : ℂ⸨X⸩) Q).coeff (-((k : ℤ) * n)) =
      if 0 ≤ n then Q.coeff n.toNat else 0 := by
  rw [aeval_eq_sum_range, HahnSeries.coeff_sum]
  simp only [HahnSeries.single_pow, one_pow, Algebra.smul_def, coeff_algebra_map_mul,
    HahnSeries.coeff_single]
  have hc : ∀ i : ℕ, (-((k : ℤ) * n) = i • (-(k : ℤ))) ↔ (i : ℤ) = n := by
    intro i
    rw [nsmul_eq_mul]
    constructor
    · intro h
      have h2 : (k : ℤ) * (n - i) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · omega
      · omega
    · intro h; rw [← h]; ring
  simp only [hc, mul_ite, mul_one, mul_zero]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    simp only [Nat.cast_inj, Int.toNat_natCast]
    by_cases hm : m ∈ Finset.range (Q.natDegree + 1)
    · rw [Finset.sum_eq_single m]
      · simp [mul_comm]
      · intro j _ hj
        simp [hj]
        intro h
        exact absurd (by exact_mod_cast cond_1 k hk _ _ h) hj
      · intro h; exact absurd hm h
    · rw [Finset.sum_eq_zero]
      · rw [Finset.mem_range, not_lt] at hm
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · intro j hj
        have : j ≠ m := fun h => hm (h ▸ hj)
        simp [this]
        intro h
        exact absurd (by exact_mod_cast cond_1 k hk _ _ h) this
  · apply Finset.sum_eq_zero
    intro j _
    have : (j : ℤ) ≠ n := by omega
    simp [this]
    intro h
    exact absurd (cond_1 k hk n j h) this

theorem dual_tangent_relation (scaled_root_bound : Genus_1.LocalPeriodChart) (hch : Genus_1.mv_polynomial_absolute_value_condition_2) {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ}
    (hk : 0 < k) (φ f : A) (hφ : laurent_series_condition k φ.1) (hf : laurent_series_condition (k + 1) f.1) (b : Fin k → A)
    (hb : Dua_100 φ b) (M : Fin k → Fin k → ℂ[X]) (y : A)
    (hM : ∀ a, y * b a = ∑ a', aeval φ (M a a') * b a') (n : ℤ) :
    (y.1 * aev_100 φ.1 * φ.1 ^ (-n - 1)).coeff (-1) =
      if 0 ≤ n then -(∑ a, M a a).coeff n.toNat else 0 := by
  have hku : IsUnit (k : ℂ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hk.ne')
  obtain ⟨Φ, ⟨hΦ, h_arg_5996⟩, -⟩ := scaled_root_bound ℂ k φ.1 hk hku hφ
  have hΨ : has_unit_multiplier 1 Φ.symm := by
    have := (((hch ℂ).2 1).2 Φ hΦ).1
    rwa [inv_one] at this
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / k) with h_arg_2217
  have hω : IsPrimitiveRoot ω k := Complex.isPrimitiveRoot_exp k hk.ne'
  have h_loc_968 : ∀ j : ℕ, ω ^ j ≠ 0 := fun j => pow_ne_zero _ (hω.ne_zero hk.ne')
  have hR : ∀ j : Fin k, ∃ R : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩, ∀ z m,
      (R z).coeff m = (ω ^ (j : ℕ)) ^ m * z.coeff m := by
    intro j
    obtain ⟨R, -, hR⟩ := ((hch ℂ).2 (Units.mk0 (ω ^ (j : ℕ)) (h_loc_968 j))).1
    exact ⟨R, fun z m => by rw [hR, Units.val_zpow_eq_zpow_val, Units.val_mk0]⟩
  choose R hR using hR
  let h : Fin k → (A →ₐ[ℂ] ℂ⸨X⸩) := fun j =>
    ((R j : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩).comp (Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩)).comp A.val
  have hh : ∀ j z, h j z = R j (Φ z.1) := fun j z => rfl
  have h_loc_21469 : ∀ j : ℕ, (ω ^ j) ^ k = 1 := by
    intro j; rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have h_loc_24838 : ∀ (j : ℕ) (m : ℤ), (ω ^ j) ^ ((k : ℤ) * m) = 1 := by
    intro j m; rw [zpow_mul, zpow_natCast, h_loc_21469, one_zpow]
  have ht : ∀ j, h j φ = single (-(k : ℤ)) (1 : ℂ) := by
    intro j
    rw [hh, h_arg_5996]
    ext m
    rw [hR, HahnSeries.coeff_single]
    split_ifs with hm
    · subst hm; rw [show -(k : ℤ) = k * (-1) by ring, h_loc_24838, one_mul]
    · rw [mul_zero]
  have h_loc_7081 : (Φ f.1).coeff (-((k : ℤ) + 1)) = 1 := by
    have h1 := (hΦ (-((k : ℤ) + 1)) f.1 (fun m hm => hf.2 m (by push_cast; omega))).2
    rw [h1]
    have h2 := hf.1
    push_cast at h2
    rw [h2]
    simp
  have key : ∀ j : ℕ, (ω ^ j) ^ (-((k : ℤ) + 1)) = (ω ^ j)⁻¹ := by
    intro j
    rw [zpow_neg, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_succ, h_loc_21469, one_mul]
  have hinj : Function.Injective h := by
    intro i i' hii
    have e1 := congrArg (fun g : A →ₐ[ℂ] ℂ⸨X⸩ => (g f).coeff (-((k : ℤ) + 1))) hii
    simp only [hh, hR, h_loc_7081, mul_one, key, inv_inj] at e1
    exact Fin.ext (hω.pow_inj i.2 i'.2 e1)
  have trace_bound_of_entry_bounds := trace_power_specialization φ b hb M y hM h hinj _ ht
  set d := Φ y.1 with hd
  have h_loc_16179 : (k : ℂ) * d.coeff (-((k : ℤ) * n)) =
      if 0 ≤ n then (∑ a, M a a).coeff n.toNat else 0 := by
    have e2 := congrArg (fun z : ℂ⸨X⸩ => z.coeff (-((k : ℤ) * n))) trace_bound_of_entry_bounds
    rw [coeff_aeval_inverse_pow k hk, HahnSeries.coeff_sum] at e2
    rw [e2]
    have spe_100 : ∀ j : Fin k, (h j y).coeff (-((k : ℤ) * n)) = d.coeff (-((k : ℤ) * n)) := by
      intro j
      rw [hh, hR, show -((k : ℤ) * n) = (k : ℤ) * (-n) by ring, h_loc_24838, one_mul]
    rw [Finset.sum_congr rfl (fun j _ => spe_100 j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  set τ := Φ.symm (single 1 (1 : ℂ)) with h_arg_5288
  have hτ : τ ≠ 0 := fun h0 => laurent_single_one_ne_zero (Φ.symm.injective (h0.trans (map_zero _).symm))
  have h_loc_24441 : φ.1 = τ ^ (-(k : ℤ)) := by
    rw [h_arg_5288, ← map_zpow₀, ← single_eq_uniformizer_zpow, ← h_arg_5996, AlgEquiv.symm_apply_apply]
  have h_loc_14963 : y.1 = Φ.symm d := (AlgEquiv.symm_apply_apply Φ y.1).symm
  have has_deriv_at_radial_eval : aev_100 (τ ^ (-(k : ℤ))) =
      algebraMap ℂ ℂ⸨X⸩ (-(k : ℂ)) * (τ ^ (-(k : ℤ) - 1) * aev_100 τ) := by
    have finite_prime_condition_of_max_valuation_diff := Derivation.leibniz_zpow laurent_derivation τ (-(k : ℤ))
    rw [laurent_derivation_eq, laurent_derivation_eq] at finite_prime_condition_of_max_valuation_diff
    rw [finite_prime_condition_of_max_valuation_diff, zsmul_eq_mul, smul_eq_mul, map_neg, map_natCast]
    push_cast
    ring
  have hexpr : y.1 * aev_100 φ.1 * φ.1 ^ (-n - 1) =
      algebraMap ℂ ℂ⸨X⸩ (-(k : ℂ)) * (Φ.symm d * τ ^ ((k : ℤ) * n - 1) * aev_100 τ) := by
    rw [h_loc_24441, has_deriv_at_radial_eval, h_loc_14963, ← zpow_mul,
      show (k : ℤ) * n - 1 = (-(k : ℤ) - 1) + (-(k : ℤ) * (-n - 1)) by ring, zpow_add₀ hτ]
    ring
  rw [hexpr, coeff_algebra_map_mul, h_arg_5288, residue_shifted_differential _ hΨ,
    show -1 - ((k : ℤ) * n - 1) = -((k : ℤ) * n) by ring, neg_mul, h_loc_16179]
  split_ifs <;> simp

end series_differentiation

theorem series_differentiation : generator_analytic_differential_condition := by
  intro E A γ k φ f y hA hk hφ hf
  obtain ⟨⟨b, hb⟩, -⟩ := E.finite_coordinate_condition_8 A γ k φ f hA hk hφ hf
  have h_exists_205 : ∀ a, ∃ q : Fin k → ℂ[X], y * b a = ∑ a', aeval φ (q a') * b a' :=
    fun a => (hb (y * b a)).exists
  choose M hM using h_exists_205
  exact ⟨∑ a, M a a, fun T hT => series_differentiation.finsum_homogeneous_system φ b hb M y hM T hT,
    fun n => series_differentiation.dual_tangent_relation E.root E.submodule_eq_2 hk φ f hφ hf b hb M y hM n⟩

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
