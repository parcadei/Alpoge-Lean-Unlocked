import P.FieldRangeLeOfRatiosGenerate_M97992
import P.DistLeOfRareResidueError_M20503
import P.ProjCompSmulAdd_M87866

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PolynomialMethods.M
open finite_scale_index Matrix
variable {F : ℕ → ℕ} (g : GradedFractionGenerators F) {R n : ℕ}
include g
theorem abs_lie_matrix_entry_le {D : IsHypersurfacePresentation} (s : HeightGrowthBounds D R) (i j) : |(D.L.c i * D.L.c j).trace| ≤ F R := by
  have b : 65536 ≤ R := s.1
  have n : ((Finset.univ : Finset (Fin D.n)).card : ℤ) ≤ R := Int.ofNat_le.2 ((Finset.card_fin _).trans_le s.2.1.1)
  have t : ∀ (f : Fin D.n → ℤ) (x : ℤ), 0 ≤ x → (∀ a, |f a| ≤ x) → |∑ a, f a| ≤ R * x := fun f x o h => (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ x fun a _ => h a).trans ((nsmul_eq_mul _ x).trans_le (mul_le_mul_of_nonneg_right n o)))
  refine (t _ (R * (R * R)) (by positivity) fun a => t _ _ (by positivity) fun c => (abs_mul _ _).trans_le
    (mul_le_mul (s.2.1.2 _ _ _) (s.2.1.2 _ _ _) (abs_nonneg _) (Nat.cast_nonneg _))).trans (.trans (le_of_eq ?_) (Int.ofNat_le.2 (g.pow R (a := R) (c := 4))))
  push_cast; ring
theorem nat_abs_det_le (b : ContainsSpecialLinear_1 R) (c : n ≤ R) {E : transform_compatible n ℤ} (h : ∀ i j, |E i j| ≤ R) : E.det.natAbs ≤ F (F R) := by
  have := g.exi_103 b
  have e := det_le (abv := .abs) h
  rw [Fintype.card_fin, AbsoluteValue.abs_apply, ← Int.natCast_natAbs, nsmul_eq_mul, ← Nat.cast_pow, ← Nat.cast_mul] at e
  exact (Int.ofNat_le.1 e).trans (g.mul (F R) (g.factorial_mem_prime_of_log_norm_bound R) (g.pow R))
theorem exists_bounded_rational_projection (b : ContainsSpecialLinear_1 R) (c : n ≤ R) {U : RootCorootAxioms n} (h : fib_100.finite_index_span_condition U R) : ∃ (P : transform_compatible n ℚ) (d : ℕ) (P' : transform_compatible n ℤ), (∀ x, P *ᵥ x ∈ U) ∧ (∀ x ∈ U, P *ᵥ x = x) ∧
    0 < d ∧ d ≤ F (F R) ∧ P'.map Int.cast = (d : ℚ) • P := by
  let E : Matrix {a : complex_coordinate_condition n ℤ // prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U ∧ ∀ i, |a i| ≤ R} (Fin n) ℤ := of fun a => a.1
  obtain ⟨r, l, f, k, z, e⟩ := lattice_hermite_polynomial.row_100 (lattice_hermite_polynomial.regular_function_field_of_card_le_1 ((Fintype.card_fin n).trans_le c) E)
  obtain ⟨P, p, q⟩ := proj_comp_smul_add E f k e
  have d1 := nat_abs_det_le g b l (E := E.submatrix f k) fun i j => (f i).2.2 _
  have d0 := Int.natAbs_pos.2 z
  generalize (E.submatrix f k).det.natAbs = d at q d0 d1
  have d2 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  refine ⟨(d : ℚ)⁻¹ • P.map Int.cast, d, P, fun x => ?_, fun x m => (Submodule.span_le (p := LinearMap.eqLocus
    (mulVecLin ((d : ℚ)⁻¹ • P.map (Int.cast : ℤ → ℚ))) .id)).2 ?_ (h m), d0, d1, (smul_inv_smul₀ d2 _).symm⟩
  · obtain ⟨c, p⟩ := p x
    rw [smul_mulVec, p]
    exact U.smul_mem _ (sum_mem fun j _ => U.smul_mem _ (f j).2.1)
  rintro _ ⟨m, a, rfl, t⟩
  exact (smul_mulVec _ _ _).trans ((inv_smul_eq_iff₀ d2).2 (q ⟨a, m, t⟩))

end PolynomialMethods.M
