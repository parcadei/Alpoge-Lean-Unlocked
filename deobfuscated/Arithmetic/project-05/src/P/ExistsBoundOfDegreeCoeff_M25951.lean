module
public import P.PolynomialBoundSpec_M16620

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

private theorem finite_int_polynomials_of_bounds (e H : ℕ) :
    {f : ℤ[X] | f.natDegree ≤ e ∧ ∀ i, |f.coeff i| ≤ (H : ℤ)}.Finite := by
  refine Set.Finite.of_injOn (f := fun f : ℤ[X] => fun i : Fin (e + 1) => f.coeff i)
    (t := Set.pi Set.univ fun _ => Set.Icc (-(H : ℤ)) H) ?_ ?_ (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · intro f hf i _
    exact abs_le.mp (hf.2 i)
  · intro f hf g hg hfg
    ext i
    by_cases hi : i ≤ e
    · exact congrFun hfg ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf.1 (by omega)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg.1 (by omega))]

private theorem exists_bound_of_degree_coeff (g : ℤ[X] → ℕ) (e H : ℕ) :
    ∃ M : ℕ, ∀ f : ℤ[X], f.natDegree ≤ e → (∀ i, |f.coeff i| ≤ (H : ℤ)) → g f ≤ M := by
  obtain ⟨M, hM⟩ := ((finite_int_polynomials_of_bounds e H).image g).bddAbove
  exact ⟨M, fun f he hH => hM ⟨f, ⟨he, hH⟩, rfl⟩⟩

private theorem le_ceil_inv_mul_of_mul_le {c X R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (h : c * X ≤ R) :
    X ≤ (⌈1 / c⌉₊ : ℝ) * R := by
  calc X = 1 / c * (c * X) := by field_simp
    _ ≤ 1 / c * R := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (⌈1 / c⌉₊ : ℝ) * R := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hR

private theorem le_mul_of_nat_le {X R : ℝ} {k K : ℕ} (hR : 0 ≤ R) (h_le_8571 : k ≤ K) (h : X ≤ (k : ℝ) * R) :
    X ≤ (K : ℝ) * R :=
  h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_8571) hR)

theorem exists_integer_ring_bound (h : differential_exactness_dedekind_property) : ∃ K : ℕ → ℕ → ℕ → ℕ, uniform_polynomial_bound_condition_2 K := by
  have hf : ∀ (f : ℤ[X]) (n : ℕ), ∃ k : ℕ, (f.map (Int.castRingHom ℚ)).Separable →
      ∀ a b : ℤ, IsCoprime a b → b * differential_exactness f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
          (k : ℝ) * (naturalRadical_1 (b * differential_exactness f a b).natAbs : ℝ) := by
    intro f n
    by_cases hsep : (f.map (Int.castRingHom ℚ)).Separable
    · obtain ⟨c, hc, hC⟩ := h f hsep (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⌈1 / c⌉₊, fun _ a b hab h0 =>
        le_ceil_inv_mul_of_mul_le hc (Nat.cast_nonneg _) (hC a b hab h0)⟩
    · exact ⟨0, fun h' => absurd h' hsep⟩
  choose k hk using hf
  choose K hK using fun e H n => exists_bound_of_degree_coeff (fun f => k f n) e H
  exact ⟨K, fun f hsep H n hH a b hab h0 => le_mul_of_nat_le (Nat.cast_nonneg _)
    (hK f.natDegree H n f le_rfl hH) (hk f n hsep a b hab h0)⟩

theorem exists_integer_bound_of_dedekind (h : separable_polynomial_radical_lower_bound) :
    ∃ K : ℕ → ℕ → ℕ → ℕ, joint_polynomial_bound_condition K := by
  have hf : ∀ (f : ℤ[X]) (n : ℕ), ∃ k : ℕ, (f.map (Int.castRingHom ℚ)).Separable →
      ∀ a b : ℤ, IsCoprime a b → differential_exactness f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - 1 / ((n : ℝ) + 1)) ≤
          (k : ℝ) * (naturalRadical_1 (differential_exactness f a b).natAbs : ℝ) := by
    intro f n
    by_cases hsep : (f.map (Int.castRingHom ℚ)).Separable
    · obtain ⟨c, hc, hC⟩ := h f hsep (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⌈1 / c⌉₊, fun _ a b hab h0 =>
        le_ceil_inv_mul_of_mul_le hc (Nat.cast_nonneg _) (hC a b hab h0)⟩
    · exact ⟨0, fun h' => absurd h' hsep⟩
  choose k hk using hf
  choose K hK using fun e H n => exists_bound_of_degree_coeff (fun f => k f n) e H
  exact ⟨K, fun f hsep H n hH a b hab h0 => le_mul_of_nat_le (Nat.cast_nonneg _)
    (hK f.natDegree H n f le_rfl hH) (hk f n hsep a b hab h0)⟩

theorem exists_integer_bound_of_integrality (h : separable_polynomial_radical_lower_bound_1) :
    ∃ K : ℕ → ℕ → ℕ → ℕ, ternary_polynomial_bound_spec K := by
  have hf : ∀ (f : ℤ[X]) (n : ℕ), ∃ k : ℕ, (f.map (Int.castRingHom ℚ)).Separable →
      ∀ m : ℤ, m ≠ 0 → f.eval m ≠ 0 →
        |(m : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤ (k : ℝ) * (naturalRadical_1 (f.eval m).natAbs : ℝ) := by
    intro f n
    by_cases hsep : (f.map (Int.castRingHom ℚ)).Separable
    · obtain ⟨c, hc, hC⟩ := h f hsep (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⌈1 / c⌉₊, fun _ m hm h0 =>
        le_ceil_inv_mul_of_mul_le hc (Nat.cast_nonneg _) (hC m hm h0)⟩
    · exact ⟨0, fun h' => absurd h' hsep⟩
  choose k hk using hf
  choose K hK using fun e H n => exists_bound_of_degree_coeff (fun f => k f n) e H
  exact ⟨K, fun f hsep H n hH m hm h0 => le_mul_of_nat_le (Nat.cast_nonneg _)
    (hK f.natDegree H n f le_rfl hH) (hk f n hsep m hm h0)⟩

end Corollaries_1
