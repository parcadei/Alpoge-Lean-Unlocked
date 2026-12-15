module
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Derivation.MapCoeffs

@[expose] public section

namespace CoordinateRings

open MvPolynomial

section h_arg_2448

variable {k P σ : Type*} [CommRing k] [CommRing P] [Algebra k P]

private noncomputable def map_coefficients_additive (D : Derivation k P P) (f : MvPolynomial σ P) :
    MvPolynomial σ P :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange D D.map_zero f.coeff)

private theorem coeff_map_add_hom_1 (D : Derivation k P P) (f : MvPolynomial σ P) (m : σ →₀ ℕ) :
    (map_coefficients_additive D f).coeff m = D (f.coeff m) := rfl

private noncomputable def coefficient_derivation (D : Derivation k P P) :
    Derivation k (MvPolynomial σ P) (MvPolynomial σ P) :=
  Derivation.mk'
    { toFun := map_coefficients_additive D
      map_add' := fun f g => by ext m; simp [coeff_map_add_hom_1]
      map_smul' := fun c f => by ext m; simp [coeff_map_add_hom_1] }
    (fun f g => by
      classical
      ext m
      change (map_coefficients_additive D (f * g)).coeff m = (f * map_coefficients_additive D g + g * map_coefficients_additive D f).coeff m
      rw [mul_comm g, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_map_add_hom_1, coeff_mul, coeff_mul, coeff_mul, map_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [coeff_map_add_hom_1, smul_eq_mul, mul_comm])

private theorem coeff_derivation_apply (D : Derivation k P P) (f : MvPolynomial σ P)
    (m : σ →₀ ℕ) : (coefficient_derivation D f).coeff m = D (f.coeff m) := rfl

private theorem coefficient_derivation_constant (D : Derivation k P P) (p : P) :
    coefficient_derivation (σ := σ) D (C p) = C (D p) := by
  classical
  ext m
  rw [coeff_derivation_apply, coeff_C, coeff_C]
  split_ifs <;> simp

private theorem coefficient_derivation_variable (D : Derivation k P P) (i : σ) :
    coefficient_derivation D (X i : MvPolynomial σ P) = 0 := by
  classical
  ext m
  rw [coeff_derivation_apply, coeff_X]
  split_ifs <;> simp

end h_arg_2448

theorem lift_derivation_of_surjective {k P C σ : Type*} [CommRing k] [CommRing P]
    [CommRing C] [Algebra k P] [Algebra k C] [Algebra P C] [IsScalarTower k P C]
    (φ : MvPolynomial σ P →ₐ[P] C) (hφ : Function.Surjective φ)
    (D : Derivation k P P) (E : Derivation k C C)
    (hE : ∀ p, E (algebraMap P C p) = algebraMap P C (D p)) :
    ∃ E' : Derivation k (MvPolynomial σ P) (MvPolynomial σ P),
      (∀ p, E' (MvPolynomial.C p) = MvPolynomial.C (D p)) ∧ ∀ s, φ (E' s) = E (φ s) := by
  let y : σ → MvPolynomial σ P := fun j => Function.surjInv hφ (E (φ (X j)))
  have hy : ∀ j, φ (y j) = E (φ (X j)) := fun j => Function.surjInv_eq hφ _
  let E' : Derivation k (MvPolynomial σ P) (MvPolynomial σ P) :=
    coefficient_derivation D + (mkDerivation P y).restrictScalars k
  have h_le_6665 : ∀ p, E' (MvPolynomial.C p) = MvPolynomial.C (D p) := fun p => by
    simp [E', Derivation.restrictScalars_apply, coefficient_derivation_constant, derivation_C]
  have h_loc_10753 : ∀ j, E' (X j) = y j := fun j => by
    simp [E', Derivation.restrictScalars_apply, coefficient_derivation_variable, mkDerivation_X]
  have h_loc_18825 : ∀ p, φ (MvPolynomial.C p) = algebraMap P C p := fun p => by
    rw [← algebraMap_eq, AlgHom.commutes]
  refine ⟨E', h_le_6665, fun s => ?_⟩
  induction s using MvPolynomial.induction_on with
  | C p => rw [h_le_6665, h_loc_18825, h_loc_18825, hE]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f j hf =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h_loc_10753, hy, hf,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

end CoordinateRings
