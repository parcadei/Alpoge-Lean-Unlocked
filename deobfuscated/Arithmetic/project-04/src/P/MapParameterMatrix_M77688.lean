module
public import P.ModularFunctionCondition_M46447

@[expose] public section
namespace Corollaries_1



private theorem map_parameter_matrix {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l : ℕ)
    (t : R) : (parameter_matrix l t).map f = parameter_matrix l (f t) := by
  ext s i
  simp only [parameter_matrix, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

private theorem map_parameter_matrix_with_column {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l : ℕ)
    (t : R) (g : Fin l → R) : (parameter_matrix_1 l t g).map f = parameter_matrix_1 l (f t) (f ∘ g) := by
  change f.mapMatrix (parameter_matrix_1 l t g) = _
  simp only [parameter_matrix_1, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← map_parameter_matrix f l t, ← RingHom.mapMatrix_apply, ← map_pow]
  ext s i
  simp [Matrix.smul_apply]

theorem charpoly_cyclic_matrix {R : Type*} [CommRing R] {l : ℕ}
    {Q : Polynomial (MvPolynomial (Option (Fin l)) ℤ)}
    (hQ : (parameter_matrix_1 l (MvPolynomial.X none) fun r => MvPolynomial.X (some r)).charpoly =
        Polynomial.X ^ l - Polynomial.C (∑ r : Fin l,
          MvPolynomial.X none ^ (r : ℕ) * MvPolynomial.X (some r) ^ l) +
        (l : Polynomial (MvPolynomial (Option (Fin l)) ℤ)) * Q) (t : R) (g : Fin l → R) :
    (parameter_matrix_1 l t g).charpoly =
      Polynomial.X ^ l - Polynomial.C (∑ r : Fin l, t ^ (r : ℕ) * g r ^ l) +
        (l : Polynomial R) *
          Q.map (MvPolynomial.eval₂Hom (Int.castRingHom R) fun i => Option.elim i t g) := by
  set φ := MvPolynomial.eval₂Hom (Int.castRingHom R) fun i : Option (Fin l) => Option.elim i t g
  have hM : (parameter_matrix_1 l (MvPolynomial.X none) fun r => MvPolynomial.X (some r)).map φ =
      parameter_matrix_1 l t g := by
    rw [map_parameter_matrix_with_column]
    congr 1 <;> simp [φ, Function.comp_def]
  rw [← hM, Matrix.charpoly_map, hQ]
  simp only [map_sum, map_mul, map_pow, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_mul, Polynomial.map_natCast, add_left_inj, sub_right_inj]
  rw [← Polynomial.coe_mapRingHom, map_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [φ]

end Corollaries_1
