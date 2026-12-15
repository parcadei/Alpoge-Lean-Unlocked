import P.PolynomialHeightBoundsOfSizeConstraint_M35785

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField ConstantTuple_1

namespace frobenius_level_entries_and_common_zero

theorem pow_mul_prod_rescale {ι R : Type} [Fintype ι] [CommMonoid R] (q : R) (e d : ι → ℕ) (x : ι → R)
    (D : ℕ) (hD : ∑ i, e i * d i ≤ D) :
    q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]

theorem is_unit_nat_of_small {p : ℕ} [Fact p.Prime] {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) : IsUnit (q : witt_vector_ring p) := by
  have : CharP (PrimeLocalAnalysis.padic_matrix_set_transform p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p)).injective p
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (q : witt_vector_ring p).coeff 0 = (q : PrimeLocalAnalysis.padic_matrix_set_transform p) :=
    map_natCast (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)) q
  rw [h0, Ne, CharP.cast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p]
  exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out) hq).mp h)

theorem witt_frobenius_product_identity {p : ℕ} [Fact p.Prime] (q a m : ℕ) (x : witt_vector_ring p) :
    (q : witt_vector_ring p) ^ a * (⇑(WittVector.frobenius (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)))^[m] x =
      (⇑(WittVector.frobenius (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)))^[m] ((q : witt_vector_ring p) ^ a * x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_mul, map_pow, map_natCast]

theorem homogeneous_eval_map_eq_zero_iff {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* witt_vector_ring p) (q : ℕ) (hq : IsUnit (q : witt_vector_ring p)) (tan_101 : (q : F) ≠ 0) (y : ι → 𝓞 F) (e : ι → ℕ)
    (z : ι → witt_vector_ring p) (P : MvPolynomial ι (𝓞 F)) (hP : aeval (fun l => (y l : F) / (q : F) ^ e l) P = 0)
    (hz : ∀ l, (q : witt_vector_ring p) ^ e l * z l = σ (y l)) : eval z (MvPolynomial.map σ P) = 0 := by
  have hW : ∀ d ∈ P.support, ∑ i, e i * d i ≤ P.support.sup fun d => ∑ i, e i * d i :=
    fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i with h_arg_1973
  set N : 𝓞 F := ∑ d ∈ P.support, P.coeff d * ((q : 𝓞 F) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i) with h_loc_22791
  have hN : N = 0 := by
    have h1 : algebraMap (𝓞 F) F N = (q : F) ^ D * aeval (fun l => (y l : F) / (q : F) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, h_loc_22791, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [mul_left_comm ((q : F) ^ D), pow_mul_prod_rescale (q : F) e d _ D (hW d hd)]
      have hy : ∀ i, (q : F) ^ e i * ((y i : F) / (q : F) ^ e i) = y i :=
        fun i => mul_div_cancel₀ _ (pow_ne_zero _ tan_101)
      simp only [hy, map_mul, map_pow, map_natCast, map_prod, RingOfIntegers.coe_eq_algebraMap]
    have h2 : algebraMap (𝓞 F) F N = 0 := by rw [h1, hP, mul_zero]
    exact RingOfIntegers.coe_eq_zero_iff.mp h2
  have hσ : (q : witt_vector_ring p) ^ D * eval z (MvPolynomial.map σ P) = σ N := by
    rw [eval_map, eval₂_eq', Finset.mul_sum, h_loc_22791, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [mul_left_comm ((q : witt_vector_ring p) ^ D), pow_mul_prod_rescale (q : witt_vector_ring p) e d z D (hW d hd)]
    simp only [hz, map_mul, map_pow, map_natCast, map_prod]
  rw [hN, map_zero] at hσ
  exact ((hq.pow D).mul_right_eq_zero).mp hσ

theorem eval_cast_commutes_with_map {R S ι : Type} [CommRing R] [CommRing S] (σ : R →+* S) (g : ι → ℕ) (P : MvPolynomial ι R) :
    eval (fun m => (g m : S)) (MvPolynomial.map σ P) = σ (eval (fun m => (g m : R)) P) := by
  rw [eval_map]
  have h := eval₂_comp_left σ (RingHom.id R) (fun m => (g m : R)) P
  simp only [RingHom.comp_id, Function.comp_def, map_natCast] at h
  exact h.symm

end frobenius_level_entries_and_common_zero

open frobenius_level_entries_and_common_zero in
theorem integer_poly_relation : frobenius_level_entries_and_common_zero := by
  intro F _ _ ι κ _ _ n s k p _ σ q pl y e ρ z hq hpq hρ hz
  have tan_101 : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun v l => ?_, fun c => homogeneous_eval_map_eq_zero_iff σ q (is_unit_nat_of_small hq hpq) tan_101 y e z (ρ c) (hρ c) hz⟩
  rw [witt_operator_eval, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, witt_frobenius_product_identity]
  congr 1
  rcases v with _ | i | ⟨i, g⟩
  · simp [witt_level_entries, level_operator_entry_1, level_exponent]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [witt_level_entries, level_operator_entry_1, level_exponent]
    · exact hz _
    · simp only [witt_level_entries, level_operator_entry_1, level_exponent]
      split_ifs
      · exact hz m
      · simp
    · simp [witt_level_entries, level_operator_entry_1, level_exponent]
  · simp only [level_exponent, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;>
      simp [witt_level_entries, level_operator_entry_1, apply_ite σ, -eval_map, eval_cast_commutes_with_map]

end w_arith.AllDegreesForm_1.DifferentialHypotheses
