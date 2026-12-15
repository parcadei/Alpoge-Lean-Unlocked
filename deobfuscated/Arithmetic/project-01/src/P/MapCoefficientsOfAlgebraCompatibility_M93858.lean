import P.ExistsBoundedRadicalCertificate_M02337

open MvPolynomial

namespace SmoothHypersurfaces_1.centralizes_rational_vector
namespace binary_lie_comparison_property
theorem pow_mem_witt_evaluation_submodule {n : ℕ} {G : Fin n → MvPolynomial (Fin n) ℂ} (h : ∀ x : Fin n → ℂ, (∀ i, eval x (G i) = 0) → x = 0) (i : Fin n) :
    ∃ N : ℕ, (X i : MvPolynomial (Fin n) ℂ) ^ N ∈ Ideal.span (Set.range G) :=
  (vanishingIdeal_zeroLocus_eq_radical (K := ℂ) (Ideal.span (Set.range G))).le fun x m => by
    rw [aeval_X, h x fun j => m _ (Ideal.subset_span ⟨j, rfl⟩), Pi.zero_apply]
theorem map_coefficients_of_algebra_compatibility {n : ℕ} {G : Fin n → MvPolynomial (Fin n) ℂ} (h : ∀ x : Fin n → ℂ, (∀ i, eval x (G i) = 0) → x = 0) {k : Type} [Field k]
    (f : MvPolynomial (Fin n) ℂ →+* k) (z : ∀ i, f (G i) = 0) (i : Fin n) : f (X i) = 0 := by
  obtain ⟨N, m⟩ := pow_mem_witt_evaluation_submodule h i
  exact pow_eq_zero_iff'.1 ((map_pow f _ N).symm.trans ((Ideal.span_le.2 (Set.range_subset_iff.2 z) : _ ≤ RingHom.ker f) m)) |>.1
theorem residue_eval_of_small_pderiv {n d : ℕ} {F : MvPolynomial (Fin n) ℂ} (d1 : 1 ≤ d) (h : F.IsHomogeneous d) {x : Fin n → ℂ} (z : ∀ i, eval x (pderiv i F) = 0) : eval x F = 0 := by
  have e := congrArg (eval x) h.sum_X_mul_pderiv
  simp only [map_sum, map_mul, z, mul_zero, Finset.sum_const_zero, map_nsmul, nsmul_eq_mul, map_natCast] at e
  exact (mul_eq_zero.1 e.symm).resolve_left (Nat.cast_ne_zero.2 (by omega))
end binary_lie_comparison_property

theorem analytic_differential_condition_holds_2 : intermediate_field_valuation_extension_condition_3 := fun _ _ _ d1 h => ⟨⟨fun s x z => s ℂ (RingHom.id ℂ) x (binary_lie_comparison_property.residue_eval_of_small_pderiv d1 h z) z, fun s _ _ φ x _ z =>
  _root_.funext fun i => (eval₂_X φ x i).symm.trans (binary_lie_comparison_property.map_coefficients_of_algebra_compatibility s (eval₂Hom φ x) z i)⟩, binary_lie_comparison_property.pow_mem_witt_evaluation_submodule⟩

end SmoothHypersurfaces_1.centralizes_rational_vector
