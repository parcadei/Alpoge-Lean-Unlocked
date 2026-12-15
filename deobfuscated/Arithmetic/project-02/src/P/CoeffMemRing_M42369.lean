import P.CoreHypotheses_M83913
import P.TorusApproximationOfLinearMaps_M81413
import P.LaurentConditionOfNotMem_M61021

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.PolynomialHomogenization_1

open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def pair_decomposition_series (C : FixedPairDecomposition R g) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) : R⸨X⸩ :=
  C.f (4 * g + 1) + ∑ j, ((t j : ℕ) : R) • C.f j

def homogeneous_polynomial_window_estimate (C : FixedPairDecomposition R g) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) : R⸨X⸩ :=
  C.f (4 * g) + ∑ j, ((u j : ℕ) : R) • C.f j

private theorem coeff_mem_ring (C : FixedPairDecomposition R g) (j : ℕ) : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩

theorem pair_series_mem {C : FixedPairDecomposition R g} {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) : pair_decomposition_series C t ∈ C.ring :=
  C.ring.add_mem (coeff_mem_ring C _) (C.ring.sum_mem fun _ _ => smul_mem_subalgebra _ _ (coeff_mem_ring C _))

theorem polynomial_window_mem_ring {C : FixedPairDecomposition R g} {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) : homogeneous_polynomial_window_estimate C u ∈ C.ring :=
  C.ring.add_mem (coeff_mem_ring C _) (C.ring.sum_mem fun _ _ => smul_mem_subalgebra _ _ (coeff_mem_ring C _))

private theorem laurent_condition_linear_combination {k : ℕ} {ι : Type} (s : Finset ι) (c : ι → R) (h : ι → R⸨X⸩) {x : R⸨X⸩}
    (hx : laurent_series_condition k x) (hh : ∀ i ∈ s, ∀ n ≤ -(k : ℤ), (h i).coeff n = 0) :
    laurent_series_condition k (x + ∑ i ∈ s, c i • h i) := by
  have key : ∀ n ≤ -(k : ℤ), (∑ i ∈ s, c i • h i).coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [HahnSeries.coeff_smul, hh i hi n hn, smul_zero]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_add, hx.1, key _ le_rfl, add_zero]
  · rw [HahnSeries.coeff_add, hx.2 n hn, key _ hn.le, add_zero]

private theorem gap_basis_coeff_eq_zero {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {j k : ℕ} (hk : 2 * g ≤ k) (hjk : j < k) :
    ∀ n ≤ -(k : ℤ), (C.f j).coeff n = 0 := by
  intro n hn
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [FinsuppSpan_2.coeff_neg_eq_kronecker_delta hC (FinsuppSpan_2.not_gap_of_two_genus_le hC (by omega))]
  split_ifs with h
  · omega
  · rfl

theorem pair_series_satisfies_laurent_condition {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) :
    laurent_series_condition (4 * g + 1) (pair_decomposition_series C t) :=
  laurent_condition_linear_combination _ _ (fun j : Fin (4 * g + 1) => C.f j) (FinsuppSpan_2.laurent_condition_of_not_mem hC (by omega))
    fun j _ => gap_basis_coeff_eq_zero hC (by omega) j.2

theorem homogeneous_window_laurent_condition {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) :
    laurent_series_condition (4 * g) (homogeneous_polynomial_window_estimate C u) :=
  laurent_condition_linear_combination _ _ (fun j : Fin (4 * g) => C.f j) (FinsuppSpan_2.laurent_condition_of_not_mem hC (by omega))
    fun j _ => gap_basis_coeff_eq_zero hC (by omega) j.2

theorem map_pair_decomposition_series {R' : Type} [CommRing R'] (ρ : R →+* R') (C : FixedPairDecomposition R g) {N : ℕ}
    (t : Fin (4 * g + 1) → Fin (N + 1)) : (pair_decomposition_series C t).map ρ = pair_decomposition_series (C.map ρ) t := by
  rw [← BaseChange.map_series_eq, pair_decomposition_series, pair_decomposition_series, map_add, map_sum]
  simp only [BaseChange.map_series_eq, BaseChange.submodule_map_smul, map_natCast]
  rfl

theorem map_homogeneous_window {R' : Type} [CommRing R'] (ρ : R →+* R') (C : FixedPairDecomposition R g) {N : ℕ}
    (u : Fin (4 * g) → Fin (N + 1)) : (homogeneous_polynomial_window_estimate C u).map ρ = homogeneous_polynomial_window_estimate (C.map ρ) u := by
  rw [← BaseChange.map_series_eq, homogeneous_polynomial_window_estimate, homogeneous_polynomial_window_estimate, map_add, map_sum]
  simp only [BaseChange.map_series_eq, BaseChange.submodule_map_smul, map_natCast]
  rfl

theorem map_aeval_bivariate {R' : Type} [CommRing R'] (ρ : R →+* R') (P : MvPolynomial (Fin 2) R) (y z : R⸨X⸩) :
    (MvPolynomial.aeval ![y, z] P).map ρ = MvPolynomial.aeval ![y.map ρ, z.map ρ] (MvPolynomial.map ρ P) := by
  have h : (BaseChange.laurent_scalar_extension ρ).comp (MvPolynomial.aeval ![y, z]).toRingHom =
      (MvPolynomial.aeval ![y.map ρ, z.map ρ]).toRingHom.comp (MvPolynomial.map ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [BaseChange.map_series_eq, algebra_map_eq_single_zero_3, BaseChange.map_single_1]
    · intro i
      fin_cases i <;> simp [BaseChange.map_series_eq]
  exact RingHom.congr_fun h P

theorem matrix_local_bound_map {R' : Type} [CommRing R'] (ρ : R →+* R') {a b : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (hF : matrix_local_bound a b y z F) :
    matrix_local_bound a b (y.map ρ) (z.map ρ) (MvPolynomial.map ρ F) := by
  refine ⟨?_, fun m hm => hF.2 m ?_⟩
  · rw [← map_aeval_bivariate, hF.1]
    ext n
    simp
  · have : MvPolynomial.map ρ F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b =
        MvPolynomial.map ρ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b) := by simp
    rw [this] at hm
    exact MvPolynomial.support_map_subset _ _ hm


private theorem laurent_series_condition_pow {a : ℕ} {y : R⸨X⸩} (hy : laurent_series_condition a y) (p : ℕ) : laurent_series_condition (p * a) (y ^ p) := by
  induction p with
  | zero =>
    refine ⟨by simp [HahnSeries.coeff_one], fun n hn => ?_⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs <;> first | rfl | omega
  | succ p ih =>
    rw [pow_succ, show (p + 1) * a = p * a + a by ring]
    exact FinsuppSpan_2.laurent_series_condition_mul ih hy

private theorem matrix_bound_congr_coeff {a b W : ℕ} {y z : R⸨X⸩} (hy : laurent_series_condition a y) (hz : laurent_series_condition b z)
    (Q : MvPolynomial (Fin 2) R) (hQ : ∀ m ∈ Q.support, m 0 * a + m 1 * b < W) :
    ∀ n ≤ -(W : ℤ), (MvPolynomial.aeval ![y, z] Q).coeff n = 0 := by
  intro n hn
  conv_lhs => rw [Q.as_sum, map_sum]
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hw := hQ m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [algebra_map_eq_single_zero_3, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul,
    (FinsuppSpan_2.laurent_series_condition_mul (laurent_series_condition_pow hy (m 0)) (laurent_series_condition_pow hz (m 1))).2 n (by push_cast; omega),
    smul_zero]

theorem laurent_bound_of_matrix_local_bound {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R} (ha : 0 < a)
    (hu : IsUnit (a : R)) (hy : laurent_series_condition a y) (hz : laurent_series_condition b z) (hF : matrix_local_bound a b y z F) :
    laurent_series_condition ((a - 1) * b) ((↑hu.unit⁻¹ : R) • MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F)) := by
  classical
  set G := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hG
  have hFG : F = G + MvPolynomial.X 1 ^ a - MvPolynomial.X 0 ^ b := by rw [hG]; ring
  have h_le_3399 : ∀ n ≤ -(((a - 1) * b : ℕ) : ℤ),
      (MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 G)).coeff n = 0 := by
    intro n hn
    conv_lhs => rw [G.as_sum, map_sum, map_sum]
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hw := hF.2 m hm
    rw [MvPolynomial.pderiv_monomial]
    by_cases h1 : m 1 = 0
    · simp [h1]
    refine matrix_bound_congr_coeff hy hz _ (fun m' hm' => ?_) n hn
    rw [MvPolynomial.support_monomial] at hm'
    split_ifs at hm'
    · simp at hm'
    rw [Finset.mem_singleton] at hm'
    subst hm'
    have h0 : (m - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = m 0 := by simp
    have h_loc_21736 : (m - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = m 1 - 1 := by simp
    rw [h0, h_loc_21736]
    have e1 : (m 1 - 1) * b + b = m 1 * b := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h1)]
    have e2 : (a - 1) * b + b = a * b := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha]
    have := hw
    generalize (m 1 - 1) * b = P at e1 ⊢
    generalize (a - 1) * b = Q at e2 ⊢
    generalize m 1 * b = P' at e1 this
    generalize a * b = Q' at e2 this
    omega
  have hpd : MvPolynomial.pderiv 1 F = MvPolynomial.pderiv 1 G + a • MvPolynomial.X 1 ^ (a - 1) := by
    rw [hFG, map_sub, map_add, Derivation.leibniz_pow, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp
  have hza := laurent_series_condition_pow hz (a - 1)
  have exi_115 : MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F) =
      MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 G) + a • z ^ (a - 1) := by
    rw [hpd, map_add, map_nsmul, map_pow, MvPolynomial.aeval_X]
    simp
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_smul, exi_115, HahnSeries.coeff_add, h_le_3399 _ le_rfl, HahnSeries.coeff_nsmul, Pi.smul_apply, hza.1,
      zero_add, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact hu.val_inv_mul
  · rw [HahnSeries.coeff_smul, exi_115, HahnSeries.coeff_add, h_le_3399 _ hn.le, HahnSeries.coeff_nsmul, Pi.smul_apply, hza.2 n hn]
    simp

end w_arith.PolynomialLinearAlgebra_1.Genus_1.PolynomialHomogenization_1
