module
public import P.ExistsIntegerOfRationalSize_M67870
public import P.UniformBoundOfParameterBounds_M70835
public import P.EffectiveFormBoundMono_M38879

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.uniform_bombieri_lang_height_bound

open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

theorem exists_polynomial_representation (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k : ℕ) {N : ℕ}
    (f : Fin N → P.K) (g₀ g₁ : ℕ) (hb : height_pair_condition_1 g₁ P T m k f) (hfr : MatrixNormConvexity g₁ P m k f) :
    ∃ (g : ℕ) (q : MvPolynomial (Fin (P.M + 1)) ℤ) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ),
      g₀ ≤ g ∧ height_pair_condition_1 g P T m k f ∧ MatrixNormConvexity g P m k f ∧ (∀ i, Bounded_1 g (p i)) ∧
        aeval P.x q ≠ 0 ∧ ∀ i, aeval P.x q * f i = aeval P.x (p i) := by
  obtain ⟨q, p, hq, hp⟩ := exists_common_polynomial_denominator_2 P f
  choose s hs using fun i => exists_bounded_coordinate_polynomial (p i)
  have hle : ∀ i, s i ≤ ∑ j, s j := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
  refine ⟨g₀ + g₁ + ∑ j, s j, q, p, by omega, height_pair_condition_mono (by omega) hb,
    matrix_norm_convexity_mono (by omega) hfr, fun i => effective_form_bound_mono ((hle i).trans (Nat.le_add_left _ _)) (hs i),
    hq, hp⟩

end w_arith.NumberFieldProjectiveHeights.uniform_bombieri_lang_height_bound
