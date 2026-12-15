module
public import P.ScaleErrorLeFourthPow_M37522
public import P.CoordinateValueFinset_M90285

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace EffectiveForm_1
open w_arith.V.EffectiveForm_1

variable {r : ℕ} {B : Finset (Fin (r + 1))}

def extension_coordinates {k : Type} [Field k] [NumberField k] (Z : PointedFieldExtension k r) {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousMatrixFamily ρ) : Fin ω.g → Fin Z.n → Z.K :=
  fun a i => Z.gram_form_eq_quadratic_of_sum ω a (Z.D i)

def point_absolute_value_condition {k : Type} [Field k] [NumberField k] (Z : PointedFieldExtension k r) {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousMatrixFamily ρ) (t : Z.K) (e : ℕ) {F : Type} [Field F]
    (φ : w_arith.V.FieldValuedPoint Z.K F) (v : AbsoluteValue F ℝ) (b : Fin (r + 1)) : ℝ :=
  ⨆ f : Z.coordinate_value_finset (extension_coordinates Z ω) t e b, v (φ.val f)

def evaluate_indexed_coordinates {k : Type} [Field k] [NumberField k] (Z : PointedFieldExtension k r) (w : marked_index_space r B → Z.K)
    {F : Type} [Field F] (φ : w_arith.V.FieldValuedPoint Z.K F) (I : Fin Z.n → marked_index_space r B) : F :=
  (Matrix.of fun j t => φ.val (Z.D j (w (I t))) / φ.val (w (I t))).det

def absolute_value_growth_bound (G : ℕ → ℕ) (m : ℕ) : ℕ := G^[10] m

def absolute_value_degree_bound (G : ℕ → ℕ) (m d : ℕ) : ℕ := 2 * G (G^[12] m + d)

end EffectiveForm_1

end Corollaries_1.GeneratedCotangent_1
