module
public import P.ExistsPrescribedValuationValues_M35342
public import P.DerivationCharPowEqZero_M10417
public import P.PowPredAddDerivationNeZero_M02230
public import P.DerivationDimensionEq_M52652

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

variable (k) in
def local_approximation_condition_1 (p : ℕ) (x : F) (ε : PadicComplexValuation k F → F) : Prop :=
  ε ∈ valuation_algebra_map k F ∧ ∀ P : PadicComplexValuation k F,
    P.1 (x ^ (p - 1) + rat_func_derivation k x (ε P)) ≤ WithZero.exp ((1 - (p : ℤ)) * relative_derivation_at k x P)

theorem exists_decomposition_with_bounded_remainder {n p : ℕ} (hn : 1 ≤ n) (hp : n + 2 ≤ p) :
    ∃ m j : ℕ, n * (m + 1) + 2 ≤ p ∧ n * m + j = p + 1 ∧ n + 3 ≤ j ∧ j ≤ 2 * n + 2 := by
  have hdm := Nat.div_add_mod (p - 2) n
  have hr := Nat.mod_lt (p - 2) (by omega : 0 < n)
  have hq : 0 < (p - 2) / n := Nat.div_pos (by omega) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, (p - 2) / n = m + 1 := ⟨(p - 2) / n - 1, by omega⟩
  rw [hm] at hdm
  have h1 : n * (m + 1) = n * m + n := by ring
  refine ⟨m, p + 1 - n * m, ?_, ?_, ?_, ?_⟩ <;> omega

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F}

theorem local_approximation_condition_1.exists_mem_power_span (hx : valuation_tuple_condition k x) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k F)
    {ε : PadicComplexValuation k F → F} (hε : local_approximation_condition_1 k p x ε) {n m j : ℕ} (hp : n * (m + 1) + 2 ≤ p)
    (hj : n * m + j = p + 1) {e : F} (he : e ∈ power_span_1 k x n) (he0 : e ≠ 0) :
    ∃ η ∈ power_span_1 k x j, valuation_scalar_value k x ((e ^ m * η) • ε) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set W := relative_derivation_at k x with hW
  set Z : Isr_100 k F := exists_monic_division_degree_bound k e + (n : ℤ) • W with int_109
  have h_diff : 0 ≤ Z := (mem_divisor_space_iff_1 he0).1 he
  have h_le_1 : W.degree = 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2 := (derivation_dimension_eq hx).1
  have hα : e ^ m • ε ∈ valuation_algebra_map k F := (valuation_algebra_map k F).smul_mem _ hε.1
  have hsub : W - (1 - (j : ℤ)) • W = (j : ℤ) • W := by rw [sub_smul, one_smul]; abel
  obtain ⟨f, hf⟩ := exists_constant_of_pairing_vanishes hx ((1 - (j : ℤ)) • W) hα (by
    intro h hh
    rw [hsub] at hh
    rw [smul_smul, mul_comm]
    exact hcon h hh)
  have h_ne_zero_364 : e ^ m ≠ 0 := pow_ne_zero _ he0
  set hh := f / e ^ m with h_loc_12741
  have h_loc_20351 : ∀ P : PadicComplexValuation k F, P.1 e = WithZero.exp ((n : ℤ) * W P - Z P) := by
    intro P
    rw [PadicComplexValuation.valuation_eq_exp_neg_valuation_exponent P he0, int_109, Finsupp.add_apply, Finsupp.smul_apply, local_order_eq_valuation_exponent, smul_eq_mul]
    congr 1
    ring
  have h_loc_8553 : ∀ P : PadicComplexValuation k F,
      P.1 (ε P - hh) ≤ WithZero.exp (-(p : ℤ) * W P + (m : ℤ) * Z P) := by
    intro P
    have h1 : e ^ m * (ε P - hh) = e ^ m * ε P - f := by
      rw [h_loc_12741, mul_sub, mul_div_cancel₀ _ h_ne_zero_364]
    have h2 := hf P
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.smul_apply] at h2
    rw [← h1, map_mul, map_pow, h_loc_20351 P, ← WithZero.exp_nsmul] at h2
    have h3 : P.1 (ε P - hh) * WithZero.exp (m • ((n : ℤ) * W P - Z P)) *
        WithZero.exp (-(m • ((n : ℤ) * W P - Z P))) ≤
        WithZero.exp ((1 - (j : ℤ)) * W P) * WithZero.exp (-(m • ((n : ℤ) * W P - Z P))) := by
      gcongr
      rwa [mul_comm]
    rw [mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, mul_one,
      ← WithZero.exp_add] at h3
    refine h3.trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
    have hj' : (j : ℤ) = p + 1 - n * m := by omega
    rw [hj', nsmul_eq_mul]
    ring
  have has_deriv_at_radial_eval : ∀ P : PadicComplexValuation k F, P.1 (rat_func_derivation k x (ε P - hh)) ≤
      WithZero.exp ((1 - (p : ℤ)) * W P + ((m : ℤ) + 1) * Z P) := by
    intro P
    have h_loc_8148 : 0 ≤ Z P := h_diff P
    rcases h_loc_8148.eq_or_lt with h0 | h0
    · have h1 : P.1 (ε P - hh) ≤ WithZero.exp ((p : ℤ) * (-W P)) := by
        refine (h_loc_8553 P).trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
        rw [← h0]
        ring
      refine (derivation_valuation_le_of_char hx P p h1).trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
      rw [← hW, ← h0]
      ring
    · refine (valuation_derivation_le_exp hx P (h_loc_8553 P)).trans (WithZero.exp_le_exp.2 ?_)
      rw [← hW]
      nlinarith
  set θ := x ^ (p - 1) + rat_func_derivation k x hh with hθ
  have h_loc_6425 : θ ∈ galois_double_theta_translate (((m : ℤ) + 1) • Z + (1 - (p : ℤ)) • W) := by
    intro P
    have hsplit : θ = (x ^ (p - 1) + rat_func_derivation k x (ε P)) - rat_func_derivation k x (ε P - hh) := by
      rw [hθ, map_sub]
      ring
    simp only [LinearMap.pi_apply, LinearMap.id_apply, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul]
    rw [hsplit]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · refine (hε.2 P).trans (WithZero.exp_le_exp.2 ?_)
      have : (0 : ℤ) ≤ ((m : ℤ) + 1) * Z P := mul_nonneg (by positivity) (h_diff P)
      rw [← hW]
      linarith
    · refine (has_deriv_at_radial_eval P).trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
      ring
  have exists_weighted_homogeneous_monic_relation : (((m : ℤ) + 1) • Z + (1 - (p : ℤ)) • W).degree < 0 := by
    have h_loc_771 : Z.degree = (n : ℤ) * W.degree := by
      rw [int_109, map_add, total_degree_pderiv_le_4, zero_add, map_zsmul, smul_eq_mul]
    rw [map_add, map_zsmul, map_zsmul, h_loc_771, h_le_1, smul_eq_mul, smul_eq_mul]
    have hg' : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry k F := by exact_mod_cast hg
    have hp' : (n : ℤ) * (m + 1) + 2 ≤ p := by exact_mod_cast hp
    nlinarith
  rw [space_eq_bot_of_negative_degree exists_weighted_homogeneous_monic_relation, Submodule.mem_bot] at h_loc_6425
  exact pow_pred_add_derivation_ne_zero p hx hh h_loc_6425

theorem local_approximation_condition_1.power_span_family_bound (hx : valuation_tuple_condition k x) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k F)
    {ε : PadicComplexValuation k F → F} (hε : local_approximation_condition_1 k p x ε) {n m j : ℕ} (hp : n * (m + 1) + 2 ≤ p)
    (hj : n * m + j = p + 1) {e : F} (he : e ∈ power_span_1 k x n) (he0 : e ≠ 0) {κ : Type} {η : κ → F}
    (hη : power_span_1 k x j ≤ Submodule.span k (Set.range η)) :
    ∃ i, valuation_scalar_value k x ((e ^ m * η i) • ε) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, hφ⟩ := exists_valuation_linear_form hx ((valuation_algebra_map k F).smul_mem (e ^ m) hε.1)
  have hswap : ∀ h : F, (e ^ m * h) • ε = h • e ^ m • ε := fun h => by rw [smul_smul, mul_comm]
  have exists_det_difference_representation : Submodule.span k (Set.range η) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, ← hswap]
    exact hcon i
  obtain ⟨h, hh, eva_108⟩ := hε.exists_mem_power_span hx hg hp hj he he0
  exact eva_108 (by rw [hswap, ← hφ]; exact exists_det_difference_representation (hη hh))

end w_arith.scalar_extension_condition_1
