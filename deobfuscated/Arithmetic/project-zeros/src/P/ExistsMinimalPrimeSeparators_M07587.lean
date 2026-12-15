module
public import P.AnalyticCoordinateData_M38815

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
namespace PolynomialGluing
open MetricCone Had_100 weighted_atlas_transform int_102.Sub Fin_101
variable {K : Type} [Field K]

theorem residue_generators_normalized {H : Matrix (Fin 3) (Fin 3) K} (hH : H.det ≠ 0) :
    exists_glued_residue_data H (polynomial_expression_bound_map_of_monomials (H⁻¹ 0)) = X * C X ∧ exists_glued_residue_data H (polynomial_expression_bound_map_of_monomials (H⁻¹ 1)) = X ∧ exists_glued_residue_data H (polynomial_expression_bound_map_of_monomials (H⁻¹ 2)) = 1 := by
  have e : ∀ r, Matrix.vecMul (H⁻¹ r) H = (1 : Matrix (Fin 3) (Fin 3) K) r := fun r => by
    rw [← Matrix.mul_apply_eq_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hH)]
  refine ⟨?_, ?_, ?_⟩ <;> simp [transform_linear_form_eq, e]

theorem dvd_mul_sub_one {A : Type} [CommRing A] {t a b : A} (ha : t ∣ a - 1) (hb : t ∣ b - 1) : t ∣ a * b - 1 := by
  convert dvd_add (hb.mul_left a) ha using 1
  ring

private theorem coeff_eq_of_x_pow_dvd_sub {A : Type} [CommRing A] {G G' : A[X]} {q e : ℕ}
    (h : X ^ q ∣ G - G') (he : e < q) : G.coeff e = G'.coeff e := by
  simpa [sub_eq_zero] using X_pow_dvd_iff.1 h e he

theorem homogeneous_residue_congruences {H H' : Matrix (Fin 3) (Fin 3) K} (hH : H.det ≠ 0) {l : Fin 3 → K}
    (h₁ : Matrix.vecMul l H 2 = 1) (h₀ : Matrix.vecMul l H' 2 = 0) (q : ℕ) :
    ∃ u : polynomial_data_over_field K, u.IsHomogeneous q ∧ X ^ q ∣ exists_glued_residue_data H u - 1 ∧ X ∣ exists_glued_residue_data H' u := by
  set m := polynomial_expression_bound_map_of_monomials (H⁻¹ 2)
  refine ⟨m ^ q - (m - polynomial_expression_bound_map_of_monomials l) ^ q, ?_, ?_, ?_⟩
  · convert ((is_homogeneous_map_coeff_linear _).pow q).sub (((is_homogeneous_map_coeff_linear _).sub (is_homogeneous_map_coeff_linear _)).pow q) using 1
    simp
  · rw [map_sub, _root_.map_pow, _root_.map_pow, map_sub, (residue_generators_normalized hH).2.2, transform_linear_form_eq, h₁]
    refine ⟨-(-C (C (Matrix.vecMul l H 0) * X + C (Matrix.vecMul l H 1))) ^ q, ?_⟩
    simp only [_root_.map_one]
    ring
  · refine dvd_trans ?_ (map_dvd (exists_glued_residue_data H') (sub_dvd_pow_sub_pow m (m - polynomial_expression_bound_map_of_monomials l) q))
    simp [transform_linear_form_eq, h₀]

variable {P : Type} [Fintype P] [DecidableEq P] {H : P → Matrix (Fin 3) (Fin 3) K} (hH : ∀ x, (H x).det ≠ 0)
  (exists_uniform_weight_relation : ∀ x y, x ≠ y → ∃ l, Matrix.vecMul l (H x) 2 = 1 ∧ Matrix.vecMul l (H y) 2 = 0)
include hH exists_uniform_weight_relation

theorem exists_minimal_prime_separators (q : ℕ) (x : P) : ∃ u : polynomial_data_over_field K, u.IsHomogeneous ((Fintype.card P - 1) * (q * q)) ∧
    ∀ y, X ^ q ∣ exists_glued_residue_data (H y) u - if y = x then 1 else 0 := by
  have pair : ∀ y, y ≠ x → ∃ w : polynomial_data_over_field K, w.IsHomogeneous q ∧ X ^ q ∣ exists_glued_residue_data (H x) w - 1 ∧ X ∣ exists_glued_residue_data (H y) w :=
    fun y hy => (exists_uniform_weight_relation x y (Ne.symm hy)).elim fun _ h => homogeneous_residue_congruences (hH x) h.1 h.2 q
  choose! w hw using pair
  refine ⟨∏ y ∈ Finset.univ.erase x, w y ^ q, ?_, fun z => ?_⟩
  · simpa [Finset.card_erase_of_mem, Finset.card_univ] using
      MvPolynomial.IsHomogeneous.prod (Finset.univ.erase x) (fun y => w y ^ q)
        (fun _ => q * q) fun y hy => (hw y (Finset.ne_of_mem_erase hy)).1.pow q
  rw [map_prod]
  split_ifs with hz
  · subst hz
    refine Finset.prod_induction _ (fun a => X ^ q ∣ a - 1) (fun _ _ => dvd_mul_sub_one) (by simp) fun y hy => ?_
    rw [_root_.map_pow]
    exact dvd_trans (hw y (Finset.ne_of_mem_erase hy)).2.1 (by simpa using sub_dvd_pow_sub_pow _ (1 : K[X][X]) q)
  · rw [sub_zero, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hz, Finset.mem_univ z⟩), _root_.map_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hw z hz).2.2 q) _

theorem exists_dual_coordinate_matrices (q : ℕ) {n : ℕ} (hn : (Fintype.card P - 1) * (q * q) + q ≤ n) :
    ∃ S : P → Matrix (Mat_100 n) (AnalyticCoordinateData q) K, ∀ x y, induced_coordinate_matrix (H x) q n * S y = if x = y then 1 else 0 := by
  choose u hu h_loc_21321 using exists_minimal_prime_separators hH exists_uniform_weight_relation q
  generalize (Fintype.card P - 1) * (q * q) = D at hn hu
  let F : P → AnalyticCoordinateData q → polynomial_data_over_field K := fun y a =>
    u y * polynomial_expression_bound_map_of_monomials ((H y)⁻¹ 0) ^ (a.2 : ℕ) * polynomial_expression_bound_map_of_monomials ((H y)⁻¹ 1) ^ ((a.1 : ℕ) - a.2) * polynomial_expression_bound_map_of_monomials ((H y)⁻¹ 2) ^ (n - D - a.1)
  have hF : ∀ y a, (F y a).IsHomogeneous n := fun y a => by
    convert (((hu y).mul ((is_homogeneous_map_coeff_linear _).pow _)).mul ((is_homogeneous_map_coeff_linear _).pow _)).mul
      ((is_homogeneous_map_coeff_linear _).pow _) using 1
    omega
  refine ⟨fun y => polynomial_data_coefficient_matrix (F y) n, fun x y => ?_⟩
  rw [homogeneous_matrix_mul _ _ (hF y)]
  ext a b
  simp only [transformed_coefficient_matrix]
  rw [coeff_eq_of_x_pow_dvd_sub (G' := if x = y then C (X ^ (b.2 : ℕ)) * X ^ (b.1 : ℕ) else 0) ?_ a.1.2]
  · split_ifs with hxy
    · rw [coeff_C_mul_X_pow, Matrix.one_apply]
      obtain ⟨d, i⟩ := a
      obtain ⟨d', i'⟩ := b
      rcases eq_or_ne d d' with rfl | hd
      · simp [coeff_X_pow, Fin.ext_iff]
      · simp [hd, Fin.val_inj]
    · simp
  split_ifs with hxy
  · subst hxy
    obtain ⟨h0, h1, h2⟩ := residue_generators_normalized (hH x)
    have hb : (b.2 : ℕ) ≤ b.1 := by omega
    have hp : (X * C X : K[X][X]) ^ (b.2 : ℕ) * X ^ ((b.1 : ℕ) - b.2) = C (X ^ (b.2 : ℕ)) * X ^ (b.1 : ℕ) := by
      rw [mul_pow, C_pow, mul_comm (X ^ (b.2 : ℕ) : K[X][X]), mul_assoc, ← pow_add, Nat.add_sub_cancel' hb]
    simp only [F, map_mul, _root_.map_pow, h0, h1, h2, one_pow, mul_one, mul_assoc, hp, ← sub_one_mul]
    exact dvd_mul_of_dvd_left (by simpa using h_loc_21321 x x) _
  · simp only [sub_zero, F, map_mul, _root_.map_pow]
    apply_rules [dvd_mul_of_dvd_left]
    simpa [hxy] using h_loc_21321 y x

end PolynomialGluing
end Ari_102.PrimeLocalAnalysis
