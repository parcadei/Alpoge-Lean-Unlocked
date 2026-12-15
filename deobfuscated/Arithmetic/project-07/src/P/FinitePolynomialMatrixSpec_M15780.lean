module
public import P.DedekindDomainExtensionCondition_M78959

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.FixedPairDecomposition
open Polynomial

private lemma bivariate_order_antitone {G : ℚ[X][X]} {r s : ℕ} (hrs : r ≤ s) (hG : bivariate_order_condition G r) :
    bivariate_order_condition G s :=
  fun i j h => hG i j (by omega)

private lemma bivariate_order_sum {ι : Type*} {s : Finset ι} {f : ι → ℚ[X][X]} {r : ℕ}
    (hf : ∀ k ∈ s, bivariate_order_condition (f k) r) : bivariate_order_condition (∑ k ∈ s, f k) r := by
  intro i j h
  rw [finsetSum_coeff, finsetSum_coeff]
  exact Finset.sum_eq_zero fun k hk => hf k hk i j h

private lemma bivariate_order_add {G H : ℚ[X][X]} {r : ℕ} (hG : bivariate_order_condition G r) (hH : bivariate_order_condition H r) :
    bivariate_order_condition (G + H) r := by
  intro i j h
  rw [coeff_add, coeff_add, hG i j h, hH i j h, add_zero]

private lemma bivariate_order_mul {G H : ℚ[X][X]} {r s : ℕ} (hG : bivariate_order_condition G r) (hH : bivariate_order_condition H s) :
    bivariate_order_condition (G * H) (r + s) := by
  intro i j h
  rw [coeff_mul, finsetSum_coeff]
  refine Finset.sum_eq_zero fun kl exists_compatible_local_transform => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun exi_136 hmn => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at exists_compatible_local_transform hmn
  by_cases h1 : r < kl.1 + exi_136.1
  · rw [hG _ _ h1, zero_mul]
  · rw [hH kl.2 exi_136.2 (by omega), mul_zero]

private lemma bivariate_order_const (c : ℚ) : bivariate_order_condition (C (C c)) 0 := by
  intro i j h
  rw [coeff_C]
  split_ifs with hi
  · subst hi
    rw [coeff_C]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma bivariate_order_inner_variable : bivariate_order_condition (C X) 1 := by
  intro i j h
  rw [coeff_C]
  split_ifs with hi
  · subst hi
    rw [coeff_X]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma bivariate_order_outer_variable : bivariate_order_condition (X : ℚ[X][X]) 1 := by
  intro i j h
  rw [coeff_X]
  split_ifs with hi
  · subst hi
    rw [coeff_one]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma bivariate_order_pow {G : ℚ[X][X]} {r : ℕ} (hG : bivariate_order_condition G r) (n : ℕ) :
    bivariate_order_condition (G ^ n) (n * r) := by
  induction n with
  | zero => simpa using bivariate_order_const 1
  | succ n ih => simpa [pow_succ, Nat.succ_mul] using bivariate_order_mul ih hG

private lemma bivariate_support_expansion (G : ℚ[X][X]) :
    G = ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, C (C ((G.coeff i).coeff j)) * (C X) ^ j * X ^ i := by
  calc G = ∑ i ∈ G.support, C (G.coeff i) * X ^ i := G.as_sum_support_C_mul_X_pow
    _ = _ := Finset.sum_congr rfl fun i _ => by
      conv_lhs => rw [(G.coeff i).as_sum_support_C_mul_X_pow]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow]

private def variable_translation (a b : ℚ) : ℚ[X][X] →+* ℚ[X][X] :=
  (compRingHom (X + C (C b))).comp (mapRingHom (compRingHom (X + C a)))

private lemma series_hom_eq_comp_fin_succ (G : ℚ[X][X]) (a b : ℚ) : shift G a b = variable_translation a b G := rfl

private lemma variable_translation_constant (a b c : ℚ) : variable_translation a b (C (C c)) = C (C c) := by
  simp [variable_translation]

private lemma variable_translation_inner_variable (a b : ℚ) : variable_translation a b (C X) = C X + C (C a) := by
  simp [variable_translation]

private lemma variable_translation_outer_variable (a b : ℚ) : variable_translation a b X = X + C (C b) := by
  simp [variable_translation]

theorem finite_polynomial_matrix_spec : polynomial_matrix_estimate_2 := by
  intro G a b r hG
  rw [series_hom_eq_comp_fin_succ, bivariate_support_expansion G, map_sum]
  refine bivariate_order_sum fun i _ => ?_
  rw [map_sum]
  refine bivariate_order_sum fun j hj => ?_
  have hij : i + j ≤ r := by
    by_contra h
    exact (mem_support_iff.mp hj) (hG i j (by omega))
  rw [map_mul, map_mul, map_pow, map_pow, variable_translation_constant, variable_translation_inner_variable, variable_translation_outer_variable]
  have hx : bivariate_order_condition (C X + C (C a) : ℚ[X][X]) 1 :=
    bivariate_order_add bivariate_order_inner_variable (bivariate_order_antitone (by omega) (bivariate_order_const a))
  have hy : bivariate_order_condition (X + C (C b) : ℚ[X][X]) 1 :=
    bivariate_order_add bivariate_order_outer_variable (bivariate_order_antitone (by omega) (bivariate_order_const b))
  refine bivariate_order_antitone ?_
    (bivariate_order_mul (bivariate_order_mul (bivariate_order_const _) (bivariate_order_pow hx j))
      (bivariate_order_pow hy i))
  omega

end w_arith.PolynomialMeasure_10.FixedPairDecomposition
