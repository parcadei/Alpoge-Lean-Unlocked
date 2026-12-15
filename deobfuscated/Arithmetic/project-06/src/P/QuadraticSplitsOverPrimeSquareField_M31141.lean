module

public import Mathlib

@[expose] public section

namespace Corollaries_1

variable {p : ℕ} [Fact p.Prime]

theorem quadratic_splits_over_prime_square_field (b c : ZMod p) :
    ∃ z : GaloisField p 2, z ^ 2 + algebraMap (ZMod p) (GaloisField p 2) b * z +
      algebraMap (ZMod p) (GaloisField p 2) c = 0 := by
  set f : Polynomial (ZMod p) := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
    with hf
  have exists_weighted_homogeneous_monic_relation : f.natDegree = 2 := by rw [hf]; compute_degree!
  obtain ⟨g, hirr, hgf⟩ : ∃ g : Polynomial (ZMod p), Irreducible g ∧ g ∣ f :=
    ⟨_, Polynomial.irreducible_factor f, Polynomial.factor_dvd_of_natDegree_ne_zero (by omega)⟩
  have : Fact (Irreducible g) := ⟨hirr⟩
  have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => by simp [h] at exists_weighted_homogeneous_monic_relation
  have hle : g.natDegree ≤ 2 := exists_weighted_homogeneous_monic_relation ▸ Polynomial.natDegree_le_of_dvd hgf eq_zero_of_rat_mul_integral
  have hpos : 0 < g.natDegree := hirr.natDegree_pos
  have hdvd : Module.finrank (ZMod p) (AdjoinRoot g) ∣
      Module.finrank (ZMod p) (GaloisField p 2) := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      GaloisField.finrank p two_ne_zero]
    rcases (by omega : g.natDegree = 1 ∨ g.natDegree = 2) with h | h <;> simp [h]
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  refine ⟨φ (AdjoinRoot.root g), ?_⟩
  have scaled_root_bound : Polynomial.aeval (φ (AdjoinRoot.root g)) f = 0 := by
    obtain ⟨h, hh⟩ := hgf
    rw [Polynomial.aeval_algHom_apply, hh, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self,
      zero_mul, map_zero]
  simpa [hf] using scaled_root_bound

end Corollaries_1
