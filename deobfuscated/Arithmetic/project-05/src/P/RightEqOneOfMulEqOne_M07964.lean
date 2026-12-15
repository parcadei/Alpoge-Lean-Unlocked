module
public import P.SpecializationComparison_M44924

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.derivation_vanishes
open scoped WithZero

variable {E K : Type} [Field E] [Field K] [Algebra E K]

private theorem discrete_value_le_exp_neg_one {a : ℤᵐ⁰} (ha : a < 1) : a ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le'
  rw [← WithZero.exp_log h0] at ha ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
  exact WithZero.exp_le_exp.mpr (by omega)

private theorem exists_exp_neg_of_le_one {a : ℤᵐ⁰} (h0 : a ≠ 0) (h : a ≤ 1) : ∃ n : ℕ, a = WithZero.exp (-(n : ℤ)) := by
  have : WithZero.log a ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log h0, WithZero.exp_zero]
    exact h
  refine ⟨(-WithZero.log a).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log h0]

private theorem exists_exp_pos_of_one_lt {a : ℤᵐ⁰} (h : 1 < a) : ∃ n : ℕ, 0 < n ∧ a = WithZero.exp (n : ℤ) := by
  have h0 : a ≠ 0 := (lt_trans zero_lt_one h).ne'
  have : 0 < WithZero.log a := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log h0, WithZero.exp_zero]
    exact h
  exact ⟨(WithZero.log a).toNat, by omega, by rw [Int.toNat_of_nonneg this.le, WithZero.exp_log h0]⟩

private theorem right_eq_one_of_mul_eq_one {a b : ℤᵐ⁰} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : b = 1 := by
  refine le_antisymm hb (not_lt.mp fun hlt => ?_)
  have : a * b < 1 := lt_of_le_of_lt (mul_le_of_le_one_left' ha) hlt
  exact (ne_of_lt this) h

private theorem valuation_map_eq_one_of_eq_one (v : Valuation K ℤᵐ⁰) (hE : ∀ e : E, v (algebraMap E K e) ≤ 1) {e : E}
    (he : e ≠ 0) : v (algebraMap E K e) = 1 := by
  refine le_antisymm (hE e) ?_
  have h := hE e⁻¹
  rw [map_inv₀, map_inv₀] at h
  exact (inv_le_one₀ (v.pos_iff.mpr ((map_ne_zero _).mpr he))).mp h

private theorem valuation_aeval_map_le_one (v : Valuation K ℤᵐ⁰) (hE : ∀ e : E, v (algebraMap E K e) ≤ 1) {x : K}
    (hx : v x ≤ 1) (p : Polynomial E) : v (Polynomial.aeval x p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (v.map_add _ _).trans (max_le hp hq)
  | monomial n a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow]
    exact mul_le_one' (hE a) (pow_le_one' hx n)

private theorem log_deriv_mul (δ : Derivation E K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    δ (x * y) / (x * y) = δ x / x + δ y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem log_deriv_pow (δ : Derivation E K K) {π : K} (hπ : π ≠ 0) (n : ℕ) :
    δ (π ^ n) / π ^ n = n * (δ π / π) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, log_deriv_mul δ (pow_ne_zero _ hπ) hπ, ih]
    push_cast
    ring

theorem derivation_bound_of_algebraic_residue [CharZero E] (v : Valuation K ℤᵐ⁰)
    {π : K} (hπ : v π = WithZero.exp (-1 : ℤ)) (hE : ∀ e : E, v (algebraMap E K e) ≤ 1)
    (hres : ∀ x, v x ≤ 1 → ∃ f : Polynomial E, f ≠ 0 ∧ v (Polynomial.aeval x f) < 1) {D : Derivation E K K}
    {c : K} (hD : D ≠ 0) (hc : c ≠ 0) (h_loc_1476 : ∀ x, v x ≤ 1 → v (c * D x) ≤ 1) :
    ∃ δ : Derivation E K K, (∀ x, v x ≤ 1 → v (δ x) ≤ 1) ∧ (∀ x, v x ≤ 1 → x ≠ 0 → v (δ x / x) ≤ 1) ∧
      ∀ s, 1 < v s → 1 < v (δ s) := by
  classical
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have h_le_4710 : v π ≤ 1 := by rw [hπ]; exact WithZero.exp_le_one_iff.mpr (by norm_num)
  have h_lt_814 : v π < 1 := by rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  obtain ⟨y, hy⟩ : ∃ y, D y ≠ 0 := by
    by_contra h
    push_neg at h
    exact hD (Derivation.ext h)
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy (map_zero D)
  obtain ⟨x₁, hx₁, h_arg_519⟩ : ∃ x, v x ≤ 1 ∧ D x ≠ 0 := by
    by_cases hy1 : v y ≤ 1
    · exact ⟨y, hy1, hy⟩
    · refine ⟨y⁻¹, ?_, ?_⟩
      · rw [map_inv₀]
        exact (inv_le_one₀ (v.pos_iff.mpr hy0)).mpr (le_of_lt (not_le.mp hy1))
      · rw [Derivation.leibniz_inv, smul_eq_mul]
        simp [hy0, hy]
  have hc0 : v c ≠ 0 := (map_ne_zero v).mpr hc
  obtain ⟨J, ⟨x₀, hx₀, h_arg_5472, hJ₀⟩, blo_104⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ x, v x ≤ 1 ∧ D x ≠ 0 ∧ WithZero.log (v (D x)) = n)
    ⟨-WithZero.log (v c), by
      rintro _ ⟨x, hx, hne_103, rfl⟩
      have h := h_loc_1476 x hx
      rw [map_mul, ← WithZero.exp_log hc0, ← WithZero.exp_log ((map_ne_zero v).mpr hne_103), ← WithZero.exp_add,
        WithZero.exp_le_one_iff] at h
      omega⟩
    ⟨_, x₁, hx₁, h_arg_519, rfl⟩
  have h_loc_11072 : v (π ^ J) = WithZero.exp (-J) := by
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    simp
  set pa : Derivation E K K := (π ^ J) • D with h_arg_11052
  have hpa : ∀ x, pa x = π ^ J * D x := fun x => rfl
  have hP1 : ∀ x, v x ≤ 1 → v (pa x) ≤ 1 := by
    intro x hx
    rw [hpa, map_mul]
    by_cases hne_103 : D x = 0
    · rw [hne_103, map_zero, mul_zero]
      exact zero_le'
    rw [h_loc_11072, ← WithZero.exp_log ((map_ne_zero v).mpr hne_103), ← WithZero.exp_add, WithZero.exp_le_one_iff]
    have := blo_104 _ ⟨x, hx, hne_103, rfl⟩
    omega
  have hP2 : v (pa x₀) = 1 := by
    rw [hpa, map_mul, h_loc_11072, ← WithZero.exp_log ((map_ne_zero v).mpr h_arg_5472), ← WithZero.exp_add, hJ₀]
    simp
  have hex : ∃ d, ∃ f : Polynomial E, f ≠ 0 ∧ f.natDegree = d ∧ v (Polynomial.aeval x₀ f) < 1 := by
    obtain ⟨f, hf, hfv⟩ := hres x₀ hx₀
    exact ⟨_, f, hf, rfl, hfv⟩
  obtain ⟨f, eq_zero_of_rat_mul_integral, hfd, hfv⟩ := Nat.find_spec hex
  have stable_subspace_of_commuting_span : ∀ g : Polynomial E, g ≠ 0 → g.natDegree < f.natDegree → 1 ≤ v (Polynomial.aeval x₀ g) := by
    intro g hg hlt
    rw [hfd] at hlt
    by_contra h
    exact Nat.find_min hex hlt ⟨g, hg, rfl, not_le.mp h⟩
  have exists_weighted_homogeneous_monic_relation : f.natDegree ≠ 0 := by
    intro h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at hfv eq_zero_of_rat_mul_integral
    rw [Polynomial.aeval_C, valuation_map_eq_one_of_eq_one v hE (fun h' => eq_zero_of_rat_mul_integral (by simp [h']))] at hfv
    exact lt_irrefl _ hfv
  have hf' : Polynomial.derivative f ≠ 0 := fun h => exists_weighted_homogeneous_monic_relation (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
  have h_loc_20998 : v (Polynomial.aeval x₀ (Polynomial.derivative f)) = 1 :=
    le_antisymm (valuation_aeval_map_le_one v hE hx₀ _) (stable_subspace_of_commuting_span _ hf' (Polynomial.natDegree_derivative_lt exists_weighted_homogeneous_monic_relation))
  set z := Polynomial.aeval x₀ f / π with h_arg_4264
  have hz : Polynomial.aeval x₀ f = π * z := by rw [h_arg_4264, mul_div_cancel₀ _ uniformizer_ne_zero_1]
  have bounded_specialize_integer_variables : v z ≤ 1 := by
    rw [h_arg_4264, map_div₀, hπ, div_le_one₀ WithZero.exp_pos]
    exact discrete_value_le_exp_neg_one hfv
  have h_loc_5926 : v (pa (π * z)) = 1 := by
    rw [← hz, Derivation.map_aeval, smul_eq_mul, map_mul, h_loc_20998, hP2, mul_one]
  have h_loc_18716 : v (π * pa z) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hP1 z bounded_specialize_integer_variables)) h_lt_814
  have h_loc_15676 : v (z * pa π) = 1 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h_loc_5926
    by_contra eva_108
    have hlt : v (z * pa π) < 1 :=
      lt_of_le_of_ne (by rw [map_mul]; exact mul_le_one' bounded_specialize_integer_variables (hP1 π h_le_4710)) eva_108
    have := (v.map_add _ _).trans_lt (max_lt h_loc_18716 hlt)
    rw [h_loc_5926] at this
    exact lt_irrefl _ this
  have h_loc_15092 : v (pa π) = 1 := by
    rw [map_mul] at h_loc_15676
    exact right_eq_one_of_mul_eq_one bounded_specialize_integer_variables (hP1 π h_le_4710) h_loc_15676
  set δ : Derivation E K K := π • pa with h_arg_4088
  have hδ : ∀ x, δ x = π * pa x := fun x => rfl
  have h_loc_3705 : ∀ x, v x ≤ 1 → v (δ x) ≤ WithZero.exp (-1 : ℤ) := by
    intro x hx
    rw [hδ, map_mul, hπ]
    exact mul_le_of_le_one_right' (hP1 x hx)
  have h_le_5400 : WithZero.exp (-1 : ℤ) ≤ 1 := WithZero.exp_le_one_iff.mpr (by norm_num)
  have h_loc_17900 : WithZero.exp (-1 : ℤ) < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have h_loc_10279 : v (δ π / π) = 1 := by
    rw [hδ, mul_div_cancel_left₀ _ uniformizer_ne_zero_1, h_loc_15092]
  have h_loc_17542 : ∀ n : ℕ, v (π ^ n) = WithZero.exp (-(n : ℤ)) := by
    intro n
    rw [map_pow, hπ, ← WithZero.exp_nsmul]
    simp
  have log_height_nat_cast_le_finrank_mul : ∀ n : ℕ, v (n : K) ≤ 1 := fun n => by
    rw [← map_natCast (algebraMap E K)]
    exact hE _
  refine ⟨δ, fun x hx => (h_loc_3705 x hx).trans h_le_5400, fun x hx hx0 => ?_, fun s hs => ?_⟩
  · obtain ⟨n, hn⟩ := exists_exp_neg_of_le_one ((map_ne_zero v).mpr hx0) hx
    set w := x / π ^ n with h_arg_482
    have hw0 : w ≠ 0 := div_ne_zero hx0 (pow_ne_zero _ uniformizer_ne_zero_1)
    have hwv : v w = 1 := by
      rw [h_arg_482, map_div₀, hn, h_loc_17542, div_self WithZero.exp_ne_zero]
    have hxw : x = π ^ n * w := by rw [h_arg_482, mul_div_cancel₀ _ (pow_ne_zero _ uniformizer_ne_zero_1)]
    rw [hxw, log_deriv_mul δ (pow_ne_zero _ uniformizer_ne_zero_1) hw0, log_deriv_pow δ uniformizer_ne_zero_1]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, h_loc_10279, mul_one]
      exact log_height_nat_cast_le_finrank_mul n
    · rw [map_div₀, hwv, div_one]
      exact (h_loc_3705 w (le_of_eq hwv)).trans h_le_5400
  · obtain ⟨n, form_nonneg_of_mem, hn⟩ := exists_exp_pos_of_one_lt hs
    have hs0 : s ≠ 0 := (map_ne_zero v).mp (lt_trans zero_lt_one hs).ne'
    set w := s * π ^ n with h_arg_482
    have hw0 : w ≠ 0 := mul_ne_zero hs0 (pow_ne_zero _ uniformizer_ne_zero_1)
    have hwv : v w = 1 := by
      rw [h_arg_482, map_mul, hn, h_loc_17542, ← WithZero.exp_add]
      simp
    have hL : δ s / s = δ w / w - n * (δ π / π) := by
      rw [h_arg_482, log_deriv_mul δ hs0 (pow_ne_zero _ uniformizer_ne_zero_1), log_deriv_pow δ uniformizer_ne_zero_1]
      ring
    have h_loc_21909 : v ((n : K) * (δ π / π)) = 1 := by
      rw [map_mul, h_loc_10279, mul_one, ← map_natCast (algebraMap E K)]
      exact valuation_map_eq_one_of_eq_one v hE (Nat.cast_ne_zero.mpr form_nonneg_of_mem.ne')
    have h_loc_15931 : v (δ w / w) < 1 := by
      rw [map_div₀, hwv, div_one]
      exact lt_of_le_of_lt (h_loc_3705 w (le_of_eq hwv)) h_loc_17900
    have h_le_610 : v (δ s / s) = 1 := by
      rw [hL, Valuation.map_sub_eq_of_lt_right _ (h_loc_21909 ▸ h_loc_15931), h_loc_21909]
    have : δ s = δ s / s * s := by rw [div_mul_cancel₀ _ hs0]
    rw [this, map_mul, h_le_610, one_mul]
    exact hs

end Corollaries_1.LogCotangent_1.derivation_vanishes
