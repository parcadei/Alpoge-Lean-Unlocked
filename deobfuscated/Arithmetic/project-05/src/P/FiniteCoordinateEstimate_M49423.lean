module
public import P.ExistsNonzeroIntegerSpecialization_M96274

@[expose] public section

namespace Corollaries_1

open MvPolynomial ProjectiveLineMap

theorem finite_coordinate_estimate_1 : eval_iterate_forms_eq_iterate_lift := by
  intro F _ d f i x
  induction i with
  | zero => ext e; simp [iterate_forms]
  | succ i ih =>
    ext e
    rw [Function.iterate_succ_apply', ih]
    exact (eval₂Hom_bind₁ (RingHom.id F) x (f.iterate_forms i) (f.form e)).symm

end Corollaries_1
