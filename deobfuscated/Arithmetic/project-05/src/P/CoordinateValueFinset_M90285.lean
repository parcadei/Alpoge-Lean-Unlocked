module
public import P.MapInvOfMem_M70993

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1

namespace PointedFieldExtension
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PointedFieldExtension k r)

def coordinate_power_vector (t : Z.K) (e : ℕ) (b : Fin (r + 1)) : Fin Z.n → Z.K :=
  (t / Z.ξ b ^ e)⁻¹ • Z.prime_factors_at_chart (t / Z.ξ b ^ e)

def matrix_coordinate_term {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (v : Fin Z.n → Z.K) (J : Fin Z.n → Fin g)
    (i₀ : Fin Z.n) : Z.K :=
  (Matrix.updateRow (Matrix.of fun i => w (J i)) i₀ v).det

open Classical in
def coordinate_value_finset {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (t : Z.K) (e : ℕ) (b : Fin (r + 1)) :
    Finset Z.K :=
  Finset.univ.image (fun I => Z.row_100 w I) ∪
    Finset.univ.image
      (fun p : (Fin Z.n → Fin g) × Fin Z.n => Z.matrix_coordinate_term w (Z.coordinate_power_vector t e b) p.1 p.2)

end PointedFieldExtension

end Corollaries_1.GeneratedCotangent_1
