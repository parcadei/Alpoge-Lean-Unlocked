import P.ExistsPositiveTraceRatio_M89270
import P.ExistsBoundedLargePrime_M67623
import P.ValuationBoundOfDerivationStability_M61588
import P.ContDiffAndPolynomialOfLinearGenerator_M90223

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 80000
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.M
open Matrix finite_scale_index.L finite_scale_index.E.comm_ring_condition PolynomialMethods PolynomialMethods.FiniteVariableFamily
variable [Sc] {D : IsHypersurfacePresentation}
omit [Sc] in
theorem truncated_cubic_coefficient_le {R : ℕ} (s : (WeightedIrreducibilityBounds D.L).p R) (i j k) : |D.L.c i j k| ≤ R := Int.natCast_natAbs _ ▸ Int.ofNat_le.2 (s.2 i j k)
theorem frequently_adjoint_generating_prime (h : valuation_differential_condition_1 D) :
    FiniteVariableFamily.determinant_product_equations (WeightedIrreducibilityBounds D.L) 76 WeightedIrreducibilityBounds fun r : ℕ => ∃ _ : Fact r.Prime, 16 ≤ r ∧ ∃ Z, AdjointGeneratingTriple D (K := ℚ_[r]) Z ∧ ∀ i j, ‖Z i j‖ ≤ 1 := by
  have p := fun R => PolynomialMethods.W.exists_bounded_large_prime (D := D) (R := R) K.box_parametrization_principle.number_field_valuation_condition_holds_6 K.box_parametrization_principle.polynomial_methods_valuation_extension_principle K.box_parametrization_principle.weighted_vanishing_transfer K.box_parametrization_principle.exists_bounded_conjugate_fields K.box_parametrization_principle.arithmetic_valuation_condition_holds
  refine determinant_product_equations.to_lang_silverman_variety (j := 74) ?_ fun R b s => p R b s.1 (truncated_cubic_coefficient_le s) h
  obtain ⟨H, e⟩ := (Set.finite_range fun p : _ × _ × _ => (D.L.c p.1 p.2.1 p.2.2).natAbs).bddAbove
  exact (p (65536 + D.n + H) (by unfold PolynomialMethods.ContainsSpecialLinear_1; omega) (by omega)
    (truncated_cubic_coefficient_le ⟨show D.n ≤ _ by omega, fun i j k => le_add_left (e ⟨(i, j, k), rfl⟩)⟩) h).imp fun _ => And.right
theorem factorial_matrix_estimate {n r R : ℕ} (a : n ≤ R) (b : r ≤ R) : PolynomialMethods.W.exists_diagonalizing_matrix n R + n * n + n.factorial * r ^ n ≤ complex_scalar_tuple_condition 99 R := by
  have x : ∀ {m}, m ≤ R → has_normalized_inverse_data (WeightedIrreducibilityBounds R) (WeightedIrreducibilityBounds m) 0 := fun l => ⟨fun _ e => l.trans e⟩
  have p := fun {a b i j} x y => @has_normalized_inverse_data.add (WeightedIrreducibilityBounds R) i j a b _ x y
  have m := fun {a b i j} x y => @has_normalized_inverse_data.mul (WeightedIrreducibilityBounds R) i j a b _ x y
  have w := fun {a b i j} x y => @has_normalized_inverse_data.pow (WeightedIrreducibilityBounds R) i j a b _ x y
  have s := fun {a i} x => @has_normalized_inverse_data.resolution_step_of_smooth (WeightedIrreducibilityBounds R) i a _ x
  have f := fun {a i} x => @has_normalized_inverse_data.factorial_mem_prime_of_log_norm_bound (WeightedIrreducibilityBounds R) i a _ x
  have q := m (x a) (x a)
  have u := w (s (m (x a) (x le_rfl))) q
  exact le_trans ((p (p (m (f q) (w (s (m q (m u u))) q)) q) (m (f (x a)) (w (x b) (x a)))).le R le_rfl) (valuation_bound_mono_3 (by decide) le_rfl)
theorem adjoint_triple_of_prime {r : ℕ} [Fact r.Prime] {Z₀} (h₀ : AdjointGeneratingTriple D (K := ℚ_[r]) Z₀) (hz : ∀ i j, ‖Z₀ i j‖ ≤ 1) :
    FiniteVariableFamily.determinant_product_equations ((WeightedIrreducibilityBounds D.L).eve_100 (WeightedIrreducibilityBounds r)) 99 WeightedIrreducibilityBounds fun c : ℕ => ∀ D' ι (X : ℕ), W.bounded_presentation_embedding D D' ι X X → ∃ (Z : _) (ν : transform_compatible D'.n ℚ_[r] → ℝ → Prop),
    AdjointGeneratingTriple D' (K := ℚ_[r]) Z ∧ ν 1 1 ∧ (∀ g a k b, ν g a → ν k b → ν (g * k) (a * b)) ∧
    (∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (definable_of_reindexed_polynomials D' (t • Z i j)) (2 ^ c)) ∧ ∀ g a, ν g a → ‖g‖ ≤ a * (X + 2) ^ c :=
  .reindex_bounded_family (affine_map_third_coefficient h₀) fun R s => (PolynomialMethods.W.affine_map_third_coefficient h₀ (truncated_cubic_coefficient_le s.1) hz).imp fun c h => ⟨h.1.trans (factorial_matrix_estimate s.1.1 s.2), h.2⟩
end finite_scale_index.polynomial_differentiation_condition_1.M
