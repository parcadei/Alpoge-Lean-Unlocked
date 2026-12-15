module
public import P.PolynomialLocalCondition_M36394

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

private lemma sum_place_mult_eq_finrank_1 (F : Type) [Field F] [NumberField F] :
    ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem number_field_polynomial_bound_58 : local_number_field_polynomial_condition_1 := by
  intro hL hP d
  refine ⟨2 * d ^ 2 + 2 * d, fun F _ _ hd D T hD h_loc_10976 => ?_⟩
  obtain ⟨h_le_8600, hx⟩ := hL F
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have h_loc_2456 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by rw [sum_place_mult_eq_finrank_1, hd]
  have hD0 : 0 ≤ lie_hom_of_commutator D := (hx D D).2.2.2.1
  have hT : 0 ≤ T := hD0.trans h_loc_10976
  have h_le_3980 : derivation_finset_prod (Algebra.norm ℤ D) ≤ d * lie_hom_of_commutator D := by
    have := (hx D D).2.2.2.2.2.2.1
    rwa [hd] at this
  have h_loc_15195 := (hx D D).2.2.2.2.2.2.2.1 hD
  have h_loc_24193 : (d : ℝ) * lie_hom_of_commutator D ≤ d * T := mul_le_mul_of_nonneg_left h_loc_10976 (by linarith)
  obtain ⟨ζ, -, hζ, h_loc_4452⟩ := hP F ⊤ (by simp) (fun w => T - Real.log (w (D : F))) (by
    rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_loc_2456, ← h_loc_15195]
    linarith)
  rw [hd] at h_loc_4452
  set E : ℝ := 2 * d * number_field_log_bound F with hE
  have h_loc_2754 : (ζ : F) ≠ 0 := by exact_mod_cast hζ
  have hDF : (D : F) ≠ 0 := by exact_mod_cast hD
  have hw : ∀ w : InfinitePlace F, T - E ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ T + E := by
    intro w
    have h := abs_le.mp (h_loc_4452 w)
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * D by push_cast; rfl, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr h_loc_2754).ne'
      (InfinitePlace.pos_iff.mpr hDF).ne']
    constructor <;> linarith [h.1, h.2]
  have h_loc_18781 : ζ * D ≠ 0 := mul_ne_zero hζ hD
  have h_le_1819 : lie_hom_of_commutator (ζ * D) ≤ T + E := by
    refine ((hx (ζ * D) 0).2.2.2.2.2.2.2.2.1 (T + E) (by positivity)).mpr fun w => ?_
    have hpos : 0 < w ((ζ * D : 𝓞 F) : F) := InfinitePlace.pos_iff.mpr (by exact_mod_cast h_loc_18781)
    exact (Real.log_le_iff_le_exp hpos).mp (hw w).2
  have h_le_3801 : d * (T - E) ≤ derivation_finset_prod (Algebra.norm ℤ (ζ * D)) := by
    rw [(hx (ζ * D) 0).2.2.2.2.2.2.2.1 h_loc_18781, ← h_loc_2456, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w).1 (Nat.cast_nonneg _)
  have h_le_6818 : lie_hom_of_commutator ζ ≤ lie_hom_of_commutator (ζ * D) + ((d : ℝ) - 1) * lie_hom_of_commutator D := by
    have := (hx ζ D).2.2.2.2.1 hD
    rwa [hd] at this
  have h_loc_20489 : ((d : ℝ) - 1) * lie_hom_of_commutator D ≤ ((d : ℝ) - 1) * T := mul_le_mul_of_nonneg_left h_loc_10976 (by linarith)
  have hsq : 0 ≤ (d : ℝ) ^ 2 * number_field_log_bound F := by positivity
  have hdl : 0 ≤ (d : ℝ) * number_field_log_bound F := by positivity
  refine ⟨ζ, hζ, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

end w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
