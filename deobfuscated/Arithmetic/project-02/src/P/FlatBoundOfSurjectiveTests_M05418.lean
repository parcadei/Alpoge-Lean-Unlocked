module
public import P.AevalSmulOfIsHomogeneous_M11592
public import P.PairedBoundsOfIterateLe_M82058

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial TrivSqZeroExt prime_ring_polynomial_factorization_condition

namespace polynomial_derivation_rank_condition
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialGroupFunctor ρ)
  {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {e : Fin (r + 1) → k}
  {c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}

theorem dual_number_map_sub (h_loc_6271 : T.structure_polynomial_condition o e c) {P : T.WittCoordinateLift L} {b : Fin (r + 1)} {x : Fin (r + 1) → L}
    (hP : T.EtaleSolution P b x) (D : Derivation k L L) :
    T.EtaleSolution (T.map (derivation_to_dual_numbers_1 D) P - T.map (inlAlgHom k L L) P) o
      fun a => inl (algebraMap k L (e a)) + inr (∑ l, aeval x (c a b l) * D (x l)) :=
  h_loc_6271 L b x (fun l => D (x l)) _ _ (T.etale_solution_map_iff _ hP) (T.etale_solution_map_iff _ hP)

theorem etale_solution_composition (h0 : T.EtaleSolution (0 : T.WittCoordinateLift k) o e) (ht : T.etale_coordinate_condition_1 o e) (h_loc_6271 : T.structure_polynomial_condition o e c)
    {P Q : T.WittCoordinateLift L} {b₁ b₂ b₃ : Fin (r + 1)} {x y z : Fin (r + 1) → L} (hx : T.EtaleSolution P b₁ x) (hy : T.EtaleSolution Q b₂ y)
    (hz : T.EtaleSolution (P - Q) b₃ z) (a : Fin (r + 1)) (D : Derivation k L L) :
    ∑ l, aeval z (c a b₃ l) * D (z l) =
      ∑ l, aeval x (c a b₁ l) * D (x l) - ∑ l, aeval y (c a b₂ l) * D (y l) := by
  have h1 := etale_solution_dual_number T h0 ht (dual_number_map_sub T h_loc_6271 hx D) (dual_number_map_sub T h_loc_6271 hy D)
  have h2 := dual_number_map_sub T h_loc_6271 hz D
  have h3 : T.map (derivation_to_dual_numbers_1 D) (P - Q) - T.map (inlAlgHom k L L) (P - Q) =
      T.map (derivation_to_dual_numbers_1 D) P - T.map (inlAlgHom k L L) P - (T.map (derivation_to_dual_numbers_1 D) Q - T.map (inlAlgHom k L L) Q) := by
    rw [map_sub, map_sub]
    abel
  rw [h3] at h2
  simpa using congrArg TrivSqZeroExt.snd (congrFun (etale_solution_unique T h2 h1) a)

theorem derivation_constraint_of_etale (h0 : T.EtaleSolution (0 : T.WittCoordinateLift k) o e) (h_loc_6271 : T.structure_polynomial_condition o e c) {P : T.WittCoordinateLift L}
    {b : Fin (r + 1)} {x : Fin (r + 1) → L} (hP : T.EtaleSolution P b x) (D : Derivation k L L)
    (hD : ∀ a, ∑ l, aeval x (c a b l) * D (x l) = 0) (l : Fin (r + 1)) : D (x l) = 0 := by
  have h1 := dual_number_map_sub T h_loc_6271 hP D
  have h2 : T.map (derivation_to_dual_numbers_1 D) P - T.map (inlAlgHom k L L) P = 0 :=
    etale_solution_eq T h1 (zero_etale_solution T h0 (DualNumber L)) (by funext a; simp [hD, algebraMap_eq_inl'])
  rw [sub_eq_zero] at h2
  have h4 := T.etale_solution_map_iff (inlAlgHom k L L) hP
  rw [← h2] at h4
  have h3 := etale_solution_unique T (T.etale_solution_map_iff (derivation_to_dual_numbers_1 D) hP) h4
  simpa [derivation_to_dual_numbers_apply] using congrArg TrivSqZeroExt.snd (congrFun h3 l)

theorem flat_bound_of_surjective_tests (hρ : Homogeneous_1 ρ) (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) (h_loc_6271 : T.structure_polynomial_condition o e c)
    {x y : Fin (r + 1) → L} (hxy : w_arith.AmpleCotangent_1.Tangent_1 ρ x y) {b b' : Fin (r + 1)} (hb : x b ≠ 0)
    (hb' : x b' ≠ 0) (a : Fin (r + 1)) :
    ∑ l, aeval ((x b)⁻¹ • x) (c a b l) * ((y l * x b - x l * y b) / x b ^ 2) =
      ∑ l, aeval ((x b')⁻¹ • x) (c a b' l) * ((y l * x b' - x l * y b') / x b' ^ 2) := by
  obtain ⟨-, h_arg_7007⟩ := hxy
  let Z : Fin (r + 1) → DualNumber L := fun l => inl (x l) + inr (y l)
  have int_109 : ∀ i, aeval Z (ρ i) = 0 := fun i => by
    rw [aeval_dual_numbers, (h_arg_7007 i).1, (h_arg_7007 i).2]
    simp
  let s : Fin (r + 1) → DualNumber L := fun j => inl (x j)⁻¹ + inr (-y j / x j ^ 2)
  have hs : ∀ j, x j ≠ 0 → s j * Z j = 1 := fun j hj => by
    ext
    · simp [s, Z, hj]
    · simp only [s, Z, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, smul_eq_mul, op_smul_eq_mul,
        snd_one]
      field_simp
      ring
  have h_ne_zero_1119 : ∀ j, x j ≠ 0 →
      s j • Z = fun l => inl (((x j)⁻¹ • x) l) + inr ((y l * x j - x l * y j) / x j ^ 2) := fun j hj => by
    funext l
    ext
    · simp [s, Z]
    · simp only [s, Z, Pi.smul_apply, smul_eq_mul, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
        op_smul_eq_mul, snd_inl, snd_inr]
      field_simp
      ring
  have h_le_6177 : ∀ j i, aeval (s j • Z) (ρ i) = 0 := fun j i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [aeval_smul_of_is_homogeneous hd, int_109, mul_zero]
  obtain ⟨P, hP⟩ := T.exists_etale_solution (x := s b • Z) (hT b) (by simpa using hs b hb) (h_le_6177 b)
  have hw : (s b' * Z b) * (s b • Z) b' = 1 := by
    calc (s b' * Z b) * (s b • Z) b' = (s b * Z b) * (s b' * Z b') := by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = 1 := by rw [hs b hb, hs b' hb', one_mul]
  have hP' : T.EtaleSolution P b' (s b' • Z) := by
    have h := T.smul (hT b') hP hw
    have h_loc_21868 : (s b' * Z b) • s b • Z = s b' • Z := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (s b' * Z l) * hs b hb
    rwa [h_loc_21868] at h
  have hu : ∀ i, aeval ((x b)⁻¹ • x) (ρ i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [aeval_smul_of_is_homogeneous hd, (h_arg_7007 i).1, mul_zero]
  obtain ⟨Q, hQ⟩ := T.exists_etale_solution (x := (x b)⁻¹ • x) (hT b) (by simp [hb]) hu
  have hQx : T.BaseChangeCompatibility Q x := by simpa [smul_smul, hb] using base_change_compatibility_smul T (base_change_of_etale_solution T hQ) hb
  have hQ' := polynomial_identity_condition_6.normalized_point_etale_solution T hQx (hT b') hb'
  have e1 := h_loc_6271 L b ((x b)⁻¹ • x) (fun l => (y l * x b - x l * y b) / x b ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← h_ne_zero_1119 b hb]; exact hP) (T.etale_solution_map_iff _ hQ)
  have e2 := h_loc_6271 L b' ((x b')⁻¹ • x) (fun l => (y l * x b' - x l * y b') / x b' ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← h_ne_zero_1119 b' hb']; exact hP') (T.etale_solution_map_iff _ hQ')
  simpa using congrArg TrivSqZeroExt.snd (congrFun (etale_solution_unique T e1 e2) a)

theorem normalized_coordinate_sum {M : ℕ} {valuation_det_le_of_span : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hc : ∀ l, (valuation_det_le_of_span l).IsHomogeneous M) (h_loc_1568 : ∑ l, valuation_det_le_of_span l * X l = 0) {x y : Fin (r + 1) → L} {b : Fin (r + 1)}
    (hb : x b ≠ 0) :
    ∑ l, aeval ((x b)⁻¹ • x) (valuation_det_le_of_span l) * ((y l * x b - x l * y b) / x b ^ 2) = logValue_1 M valuation_det_le_of_span ∅ b x y := by
  have h1 : ∑ l, aeval x (valuation_det_le_of_span l) * x l = 0 := by simpa using congrArg (aeval x) h_loc_1568
  have h2 : ∀ l, aeval ((x b)⁻¹ • x) (valuation_det_le_of_span l) * ((y l * x b - x l * y b) / x b ^ 2) =
      aeval x (valuation_det_le_of_span l) * y l / x b ^ (M + 1) - y b / x b ^ (M + 2) * (aeval x (valuation_det_le_of_span l) * x l) := fun l => by
    rw [aeval_smul_of_is_homogeneous (hc l), inv_pow]
    field_simp
    ring
  simp only [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_zero, sub_zero, ← Finset.sum_div, logValue_1]
  simp

end polynomial_derivation_rank_condition
end Corollaries_1.LogCotangent_1
