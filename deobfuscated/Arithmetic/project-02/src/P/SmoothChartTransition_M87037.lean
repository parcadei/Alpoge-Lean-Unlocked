module
public import P.FlatBoundOfSurjectiveTests_M05418
public import P.AevalQuotientVariables_M55056

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial TrivSqZeroExt prime_ring_polynomial_factorization_condition polynomial_derivation_rank_condition

namespace PolynomialGroupFunctor
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialGroupFunctor ρ)
  {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {e : Fin (r + 1) → k}
  {c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}


theorem smooth_chart_transition (hρ : Homogeneous_1 ρ) (h_loc_6271 : T.structure_polynomial_condition o e c)
    {x y : Fin (r + 1) → L} (hxy : w_arith.AmpleCotangent_1.Tangent_1 ρ x y) {b b' : Fin (r + 1)} (hb : x b ≠ 0)
    (hb' : x b' ≠ 0) (hc : T.AnalyticGroupCoordinatesAtOne b) (hc' : T.AnalyticGroupCoordinatesAtOne b') (a : Fin (r + 1)) :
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
  obtain ⟨P, hP⟩ := T.exists_etale_solution (x := s b • Z) (hc) (by simpa using hs b hb) (h_le_6177 b)
  have hw : (s b' * Z b) * (s b • Z) b' = 1 := by
    calc (s b' * Z b) * (s b • Z) b' = (s b * Z b) * (s b' * Z b') := by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = 1 := by rw [hs b hb, hs b' hb', one_mul]
  have hP' : T.EtaleSolution P b' (s b' • Z) := by
    have h := T.smul (hc') hP hw
    have h_loc_21868 : (s b' * Z b) • s b • Z = s b' • Z := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (s b' * Z l) * hs b hb
    rwa [h_loc_21868] at h
  have hu : ∀ i, aeval ((x b)⁻¹ • x) (ρ i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [aeval_smul_of_is_homogeneous hd, (h_arg_7007 i).1, mul_zero]
  obtain ⟨Q, hQ⟩ := T.exists_etale_solution (x := (x b)⁻¹ • x) (hc) (by simp [hb]) hu
  have hQx : T.BaseChangeCompatibility Q x := by simpa [smul_smul, hb] using base_change_compatibility_smul T (base_change_of_etale_solution T hQ) hb
  have hQ' := polynomial_identity_condition_6.normalized_point_etale_solution T hQx (hc') hb'
  have e1 := h_loc_6271 L b ((x b)⁻¹ • x) (fun l => (y l * x b - x l * y b) / x b ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← h_ne_zero_1119 b hb]; exact hP) (T.etale_solution_map_iff _ hQ)
  have e2 := h_loc_6271 L b' ((x b')⁻¹ • x) (fun l => (y l * x b' - x l * y b') / x b' ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← h_ne_zero_1119 b' hb']; exact hP') (T.etale_solution_map_iff _ hQ')
  simpa using congrArg TrivSqZeroExt.snd (congrFun (etale_solution_unique T e1 e2) a)


end PolynomialGroupFunctor
end Corollaries_1.LogCotangent_1
