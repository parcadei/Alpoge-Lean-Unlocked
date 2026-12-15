module
public import P.IntermediateFieldBoundCondition_M41089
public import P.SubmoduleLimitModelMono_M83791
public import P.FiniteConjugatesOfIntegralTuple_M49944

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

section Bounds

private lemma dimension_bound_monotone : Monotone dimension_bound_1 := fun a b h => by
  unfold dimension_bound_1
  exact Nat.pow_le_pow_left (by omega) 4

private lemma succ_le_dimension_bound (x : ℕ) : x + 1 ≤ dimension_bound_1 x := by
  unfold dimension_bound_1
  calc x + 1 ≤ 4 * (x + 1) := by omega
    _ = (4 * (x + 1)) ^ 1 := (pow_one _).symm
    _ ≤ (4 * (x + 1)) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

private lemma recursive_bound_le_pow (g : ℕ) :
    recursive_degree_bound_2 g (polynomial_degree_bound g) ≤ dimension_bound_1^[4] (g + 1) := by
  have h4 : dimension_bound_1^[4] (g + 1) =
      dimension_bound_1 (dimension_bound_1 (dimension_bound_1 (dimension_bound_1 (g + 1)))) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  obtain ⟨R, hR⟩ : ∃ R, R = dimension_bound_1 (dimension_bound_1 (g + 1)) := ⟨_, rfl⟩
  rw [h4, ← hR]
  have hs1 : dimension_bound_1 g ≤ dimension_bound_1 (g + 1) := dimension_bound_monotone (by omega)
  have h_lt_54 : dimension_bound_1 g ≤ R := by
    rw [hR]
    exact hs1.trans ((Nat.le_succ _).trans (succ_le_dimension_bound _))
  have hrR : dimension_bound_1 (dimension_bound_1 g) ≤ R := by
    rw [hR]
    exact dimension_bound_monotone hs1
  have h_loc_23712 : g + 2 ≤ R := by
    rw [hR]
    exact (succ_le_dimension_bound (g + 1)).trans ((Nat.le_succ _).trans (succ_le_dimension_bound _))
  have hR1 : 1 ≤ R := by omega
  have h_loc_21996 : R ≤ R ^ 3 := by
    calc R = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ 3 := Nat.pow_le_pow_right hR1 (by norm_num)
  have hc : polynomial_degree_bound g ≤ R ^ 3 := by
    unfold polynomial_degree_bound
    calc dimension_bound_1 (dimension_bound_1 g) * dimension_bound_1 g * (g + 2) ≤ R * R * R :=
          Nat.mul_le_mul (Nat.mul_le_mul hrR h_lt_54) h_loc_23712
      _ = R ^ 3 := by ring
  unfold recursive_degree_bound_2
  have hx : g + polynomial_degree_bound g + 1 ≤ 3 * R ^ 3 := by omega
  have ten_101 : (R : ℕ) ^ 15 ≤ (R + 1) ^ 16 :=
    (Nat.pow_le_pow_left (Nat.le_succ R) 15).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  calc 100 * (g + polynomial_degree_bound g + 1) ^ 5 ≤ 100 * (3 * R ^ 3) ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hx 5)
    _ = 24300 * R ^ 15 := by ring
    _ ≤ 4 ^ 20 * (R + 1) ^ 16 := Nat.mul_le_mul (by norm_num) ten_101
    _ = (4 * (4 * (R + 1)) ^ 4) ^ 4 := by ring
    _ ≤ (4 * ((4 * (R + 1)) ^ 4 + 1)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = dimension_bound_1 (dimension_bound_1 R) := by unfold dimension_bound_1; ring

end Bounds

section CommonModulusApproximation_1
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma submodule_limit_model_mono_1 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : SubmoduleLimitModel F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : SubmoduleLimitModel F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_le_2249.trans hg,
    fun i j => (h_loc_8034 i j).trans hH, fun j => (h_ne_zero_85 j).trans hH, he⟩

private lemma binary_height_nonneg (P : F[X][X]) : 0 ≤ height_1 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)

end CommonModulusApproximation_1

theorem number_field_extension_bound_8 : intermediate_field_bound_condition_1 := by
  intro hinv F K _ _ _ _ P t y f D g H hP hD exists_weighted_homogeneous_monic_relation hH hf m
  have h_ne_zero_173 : 0 ≤ H := (binary_height_nonneg P).trans hH
  have exists_strip_exp_power := submodule_model_iterate_derivation hD h_ne_zero_173 hf (derivation_bound_of_inverse hinv hP hD exists_weighted_homogeneous_monic_relation hH) m
  have hle := recursive_bound_le_pow g
  refine submodule_limit_model_mono_1 exists_strip_exp_power (Nat.mul_le_mul_right _ hle) ?_
  have exh_100 : 0 ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
  have hle' : (recursive_degree_bound_2 g (polynomial_degree_bound g) : ℝ) ≤ (dimension_bound_1^[4] (g + 1) : ℕ) := by
    exact_mod_cast hle
  gcongr

end Corollaries_1.Curves_1
