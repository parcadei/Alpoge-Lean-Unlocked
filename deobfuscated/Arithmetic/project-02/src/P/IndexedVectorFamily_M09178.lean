module
public import P.Closed_M69270

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
open MvPolynomial

def indexed_vector_family_1 {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ} {h_arg_4678 : Type}
    {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousMatrixFamily ρ) (z : Fin (r + 1) → F)
    (o : Fin (r + 1)) {ι : Type} {T : Finset ι} (v : T → ι → F) (definable_exists_of_reindexing : Fin (r + 1) → ι) {n : ℕ}
    (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) : F :=
  (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * v (ν s) (definable_exists_of_reindexing l)).det

end Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
