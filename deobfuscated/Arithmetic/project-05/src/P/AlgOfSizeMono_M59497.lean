module
public import P.PolynomialRootSizeBound_M11227

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := hx
  exact ⟨H, h_ne_zero_173, local_field_condition.effective_form_bound_mono h h_loc_24104, h_loc_17913⟩

private theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  simpa using local_field_condition.bounded_int_const (σ := σ) (g := g) 1 (by simpa using Nat.one_le_two_pow)

private theorem int_aeval_injective_of_algebraic_independent {ν K : Type} [Field K] [CharZero K] {v : ν → K} (wed_100 : AlgebraicIndependent ℚ v) :
    Function.Injective (aeval v : MvPolynomial ν ℤ →ₐ[ℤ] K) := by
  intro p q hpq
  refine map_injective (algebraMap ℤ ℚ) (fun a b h => by simpa using h)
    (algebraicIndependent_iff_injective_aeval.1 wed_100 ?_)
  rw [aeval_map_algebraMap, aeval_map_algebraMap]
  exact hpq

theorem independent_family_span_bound {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) {K τ ν : Type} [Field K] [CharZero K] [Finite τ]
    (y : τ → K) (hy : AlgebraicIndependent ℚ y) (v : ν → K) (wed_100 : AlgebraicIndependent ℚ v) {g m : ℕ}
    (hgm : g ≤ m) (hvs : ∀ t, Alg_102 m y (v t)) (x : K)
    (hx : Alg_102 g v x) : Alg_102 (G^[4] m) y x := by
  classical
  have := Fintype.ofFinite τ
  have h_loc_22492 : Pol_100.is_adapted_family G := hT.1.2.1
  let E : FinitelyIndexedField := { K := K, τ := τ, y := y, indep := hy }
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := hx
  let φ : MvPolynomial ν ℤ →+* K := ((aeval v : MvPolynomial ν ℤ →ₐ[ℤ] K) : MvPolynomial ν ℤ →+* K)
  let Q := optionEquivLeft ℤ ν H
  have hQb : height_polynomial_bound g Q := local_field_condition.height_bound_option_equiv_left_1 h_loc_24104
  let R : Polynomial K := Q.map φ
  have hlo_118 : R ≠ 0 := by
    intro h
    refine h_ne_zero_173 ((optionEquivLeft ℤ ν).injective ?_)
    rw [map_zero]
    exact Polynomial.map_injective φ (int_aeval_injective_of_algebraic_independent wed_100) (h.trans (Polynomial.map_zero φ).symm)
  have exists_weighted_homogeneous_monic_relation : R.natDegree ≤ G m := Polynomial.natDegree_map_le.trans (hQb.1.trans (hgm.trans (hG.weight_lt_of_boundary_bound m).le))
  have exi_115 : R.eval x = 0 := by
    rw [Polynomial.eval_map, local_field_condition.eval_two_option_equiv_left_eq_aeval_1]
    exact h_loc_17913
  have h_loc_16179 : ∀ i, Alg_102 (G m) E.y (R.coeff i) := by
    intro i
    rw [Polynomial.coeff_map]
    refine (h_loc_22492 E m ν).1 v (φ (Q.coeff i)) hvs
      ⟨Q.coeff i, 1, local_field_condition.effective_form_bound_mono hgm (hQb.2 i), bounded_of_variable_or_constant m, ?_, ?_⟩
    · simp
    · simp [φ]
  have scaled_root_bound := polynomial_root_size_bound hT E (G m) R x hlo_118 exists_weighted_homogeneous_monic_relation h_loc_16179 exi_115
  refine alg_111 ?_ scaled_root_bound
  have h1 : 2 * G m + 2 ≤ G^[2] m := by
    have h := hG.pow_le_iterate_succ_of_prime_power_window (i := 1) (b := m) (x := G^[1] m + 2) (y := 2) le_rfl (by omega)
    rw [Function.iterate_one] at h
    nlinarith
  exact (hG.apply_le_iterate_succ h1).trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl)

end Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
