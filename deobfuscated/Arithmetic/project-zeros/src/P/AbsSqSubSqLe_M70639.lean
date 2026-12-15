module
public import P.WittGaloisParameters_M21911

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.NumberFieldMeasure_4.PositiveDefiniteLatticeData
open Ari_102 MetricCone

variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem matrix_bilinear_form_symm (x y : X) : matrix_family_bilinear_form x y = matrix_family_bilinear_form y x := by
  unfold matrix_family_bilinear_form; rw [dist_comm]; ring

theorem abs_sq_sub_sq_le_2 {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ δ * (2 * a + δ) := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h
  have h1 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [h1, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have hb' : b ≤ a + δ := by linarith [(abs_le.mp h).1]
  calc |a - b| * (a + b) ≤ δ * (a + b) := mul_le_mul_of_nonneg_right h (add_nonneg ha hb)
    _ ≤ δ * (2 * a + δ) := mul_le_mul_of_nonneg_left (by linarith) hδ

theorem bilinear_form_lower_of_dist_le {x y y' : X} {δ : ℝ} (h : dist y y' ≤ δ) :
    matrix_family_bilinear_form x y - δ * (isi_100 x + 2 * isi_100 y + δ) ≤ matrix_family_bilinear_form x y' := by
  have hn : |isi_100 y - isi_100 y'| ≤ δ := by
    unfold isi_100; exact le_trans (abs_dist_sub_le y y' 0) h
  have hd : |dist x y - dist x y'| ≤ δ := by
    rw [dist_comm x y, dist_comm x y']; exact le_trans (abs_dist_sub_le y y' x) h
  have hx : 0 ≤ isi_100 x := dist_nonneg
  have hy : 0 ≤ isi_100 y := dist_nonneg
  have h1 := abs_sq_sub_sq_le_2 hy (dist_nonneg : (0 : ℝ) ≤ dist y' 0) hn
  have h2 := abs_sq_sub_sq_le_2 (dist_nonneg : (0 : ℝ) ≤ dist x y) dist_nonneg hd
  have hxy : dist x y ≤ isi_100 x + isi_100 y := by
    unfold isi_100; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
  have hδ : 0 ≤ δ := le_trans dist_nonneg h
  have h2' : |dist x y ^ 2 - dist x y' ^ 2| ≤ δ * (2 * (isi_100 x + isi_100 y) + δ) :=
    le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) hδ)
  unfold matrix_family_bilinear_form
  have e1 := (abs_le.mp h1).2
  have e2 := (abs_le.mp h2').1
  unfold isi_100 at e1 e2 ⊢
  nlinarith [e1, e2]

theorem bilinear_form_lower_bound_of_dist {x x' y : X} {δ : ℝ} (h : dist x x' ≤ δ) :
    matrix_family_bilinear_form x y - δ * (isi_100 y + 2 * isi_100 x + δ) ≤ matrix_family_bilinear_form x' y := by
  rw [matrix_bilinear_form_symm x y, matrix_bilinear_form_symm x' y]; exact bilinear_form_lower_of_dist_le h

theorem bilinear_form_perturbation_lower_bound {Φ Φ' y y' : X} {δ₁ δ₂ G ε : ℝ} (h₁ : dist Φ' Φ ≤ δ₁) (h₂ : dist y' y ≤ δ₂)
    (h : G - ε ≤ matrix_family_bilinear_form Φ' y') :
    G - ε - δ₂ * (isi_100 Φ' + 2 * isi_100 y' + δ₂) - δ₁ * (isi_100 y + 2 * isi_100 Φ' + δ₁) ≤ matrix_family_bilinear_form Φ y := by
  have a := bilinear_form_lower_of_dist_le (x := Φ') h₂
  have b := bilinear_form_lower_bound_of_dist (y := y) h₁
  linarith

end ExtendedRiemannHypothesis_1.NumberFieldMeasure_4.PositiveDefiniteLatticeData

end
