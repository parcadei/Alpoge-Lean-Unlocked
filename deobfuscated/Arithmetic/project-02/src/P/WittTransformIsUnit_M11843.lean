import P.WeightedResidueSubobject_M74154

namespace w_arith.AllDegreesForm_1

open Ari_102

variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]

variable (p) in
private noncomputable abbrev witt_endomorphism : witt_vector_ring p →+* witt_vector_ring p :=
  (WittVector.frobeniusEquiv p (PrimeLocalAnalysis.padic_matrix_set_transform p)).symm

variable (p) in
noncomputable def witt_hom_iterate (n : ℕ) (τ : R →+* witt_vector_ring p) : R →+* witt_vector_ring p :=
  (((WittVector.frobeniusEquiv p (PrimeLocalAnalysis.padic_matrix_set_transform p)).symm : witt_vector_ring p →+* witt_vector_ring p) ^ (n - 1)).comp τ

theorem witt_transform_is_unit {n : ℕ} {τ : R →+* witt_vector_ring p} {x : R} (h : IsUnit (τ x)) :
    IsUnit (witt_hom_iterate p n τ x) :=
  h.map (witt_endomorphism p ^ (n - 1))

private theorem iterate_frobenius_inverse_pow (k : ℕ) (z : witt_vector_ring p) :
    WittVector.frobenius^[k] ((witt_endomorphism p ^ k) z) = z := by
  rw [RingHom.coe_pow]
  exact Function.LeftInverse.iterate
    (WittVector.frobeniusEquiv p (PrimeLocalAnalysis.padic_matrix_set_transform p)).apply_symm_apply k z

theorem frobenius_iteration_identity {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (τ : R →+* witt_vector_ring p) (q e : ℕ) (x : R) (y : witt_vector_ring p)
    (h : (q : witt_vector_ring p) ^ e * y = WittVector.frobenius^[n - d] (witt_hom_iterate p n τ x)) :
    (q : witt_vector_ring p) ^ e * WittVector.frobenius^[d - 1] y = τ x := by
  have h' := congrArg WittVector.frobenius^[d - 1] h
  rw [← Function.iterate_add_apply, show d - 1 + (n - d) = n - 1 by omega, witt_hom_iterate,
    RingHom.comp_apply, iterate_frobenius_inverse_pow] at h'
  rw [← h', ← RingHom.coe_pow, map_mul, map_pow, map_natCast]

end w_arith.AllDegreesForm_1
