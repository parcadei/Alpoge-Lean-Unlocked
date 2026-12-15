import P.PeriodPairSmul_M49963
import P.SeparatingFormFamily_M76739

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace split_of_adjoint_spectral_condition

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
  [IsAlgClosed K]

theorem vanishing_bound_int_smul (a : ℤ) (D : is_metric_interpolant K) (V : ValuationSubring K) :
    hom_100 ((a : ℚ) • D) V = hom_100 D V ^ a := by
  cases a with
  | ofNat m => simpa using vanishing_bound_nsmul m D V
  | negSucc m =>
    have h := vanishing_bound_nsmul (m + 1) D V
    rw [Int.cast_negSucc, neg_smul, vanishing_bound_neg, zpow_negSucc, h]

theorem matrix_abs_value_int_smul {N : is_metric_interpolant K} (h : matrix_abs_value L Ω K N) (a : ℤ) : matrix_abs_value L Ω K ((a : ℚ) • N) := by
  cases a with
  | ofNat m => simpa using h.local_data_add_nsmul m
  | negSucc m =>
    have h' := (h.local_data_add_nsmul (m + 1)).exi_106
    rw [← neg_smul] at h'
    rwa [Int.cast_negSucc]

theorem integral_family_over_fraction_field (S : DerivationEmbeddingInvariance K) {n : ℕ} (hn : n ≠ 0) : ∃ R : Finset K, polynomial_family_relation R ∧
    ∀ V : ValuationSubring K, hom_100 (is_algebraic_of_mem_adjoin_1 K R) V ^ n = S.1.sup V.valuation := by
  choose r hr using fun s : K => IsAlgClosed.exists_pow_nat_eq s (Nat.pos_of_ne_zero hn)
  obtain ⟨s0, hs0, h0⟩ := S.2
  have hR : polynomial_family_relation (S.1.image r) :=
    ⟨r s0, Finset.mem_image_of_mem r hs0, fun e => h0 (by rw [← hr s0, e, zero_pow hn])⟩
  refine ⟨S.1.image r, hR, fun V => le_antisymm ?_ ?_⟩
  · obtain ⟨ρ, hρ, e⟩ := exists_valuation_maximizer (K := K) hR V
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hρ
    rw [← e, Algebra.algebraMap_self_apply, ← map_pow, hr]
    exact Finset.le_sup (f := V.valuation) hs
  · obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup S.1 ⟨s0, hs0⟩ V.valuation
    have h := matrix_lift_vanishing_bound (K := K) hR V (Finset.mem_image_of_mem r hs)
    rw [Algebra.algebraMap_self_apply] at h
    rw [e, ← hr s, map_pow]
    exact pow_le_pow_left' h n

theorem matrix_abs_value_single (S : DerivationEmbeddingInvariance K) (q : ℚ) : matrix_abs_value L Ω K (Finsupp.single S q) := by
  obtain ⟨R, hR, e⟩ := integral_family_over_fraction_field S q.den_nz
  refine (matrix_abs_value_int_smul (absval_matrix_of_finite_lift (L := L) (Ω := Ω) (K := K) hR) q.num).congr fun V _ => ?_
  apply eq_of_pow_eq_pow q.den_nz
  have h1 : (q.den : ℚ) • Finsupp.single S q =
      (q.num : ℚ) • Finsupp.single S (1 : ℚ) := by
    rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_comm,
      Rat.mul_den_eq_num]
  rw [← vanishing_bound_nsmul, h1, vanishing_bound_int_smul, valuation_bound_single, vanishing_bound_int_smul, ← e, ← zpow_natCast, ← zpow_natCast,
    ← zpow_mul, ← zpow_mul, mul_comm]

end split_of_adjoint_spectral_condition

theorem split_of_adjoint_spectral_condition : adjoint_spectral_of_integral_extension := by
  intro L Ω K _ _ _ _ _ t x _ hx D
  have := hx.closed
  exact Finsupp.induction D matrix_absolute_zero fun S q D _ _ ih => (split_of_adjoint_spectral_condition.matrix_abs_value_single S q).add ih

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
