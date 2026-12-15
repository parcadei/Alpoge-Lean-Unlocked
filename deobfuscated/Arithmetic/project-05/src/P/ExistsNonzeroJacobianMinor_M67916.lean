module
public import P.ExplicitInequalities_M28577
public import P.EffectiveFormBoundMono_M89552
public import P.SumProdDivPow_M41724
public import P.AlgOfSizeMono_M83915

@[expose] public section

noncomputable section
namespace w_arith.log_derivative_unit_det_criterion
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open w_arith.NumberFieldProjectiveHeights w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_bound_6

namespace MatrixNormConvexity

theorem exists_nonzero_jacobian_minor (P : Pair) {t : ℕ} (u : Fin t → P.K) (ι : Fin (2 * (P.M + 1) ^ 2) → Fin t)
    (hι : ∀ l, u (ι l) = pair_coordinate_1 P l) (O : ValuationSubring P.K) (b : Fin (P.M + 1)) :
    ∃ I : Fin P.n → Fin t, P.der_117 (u ∘ I) ≠ 0 ∧
      ∀ J : Fin P.n → Fin t,
        O.valuation (P.der_117 (u ∘ J)) ≤ O.valuation (P.der_117 (u ∘ I)) := by
  obtain ⟨σ, hσ⟩ := exists_ratio_jacobian_det_ne_zero P b
  have : Nonempty (Fin t) := ⟨ι 0⟩
  obtain ⟨I, hI⟩ := Finite.exists_max fun J : Fin P.n → Fin t => O.valuation (P.der_117 (u ∘ J))
  refine ⟨I, fun h => ?_, hI⟩
  have h₁ := hI fun i => ι (matrix_index_equiv P.M (0, b, σ i))
  rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
  have hu : (u ∘ fun i => ι (matrix_index_equiv P.M (0, b, σ i))) = fun i => P.x (σ i) / P.x b := by
    funext i
    simp [hι, pair_coordinate_ratio]
  rw [hu, Pair.der_117] at h₁
  have h₂ : (Matrix.of fun i j => P.aev_100 j (P.x (σ i) / P.x b) / (P.x (σ i) / P.x b)) =
      Matrix.of fun i j => (P.x (σ i) / P.x b)⁻¹ * P.aev_100 j (P.x (σ i) / P.x b) := by
    ext i j
    simp [div_eq_inv_mul]
  have h₃ := Matrix.det_mul_column (fun i => (P.x (σ i) / P.x b)⁻¹)
    (Matrix.of fun i j => P.aev_100 j (P.x (σ i) / P.x b))
  simp only [Matrix.of_apply] at h₃
  rw [h₂, h₃] at h₁
  refine hσ ((mul_eq_zero.1 h₁).resolve_left ?_)
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (div_ne_zero (P.x_ne _) (P.x_ne _))

end MatrixNormConvexity

theorem number_field_polynomial_valuation_2 : valuation_reduction_condition_6 := by
  intro _ _ G G' hL exists_bihomogeneous_coordinates global_valuation_condition_holds_1 alg unit g P T m k N f hP hf
  obtain ⟨t, ht, u, hu, ⟨ι, hι⟩, hlist⟩ := MatrixNormConvexity.exists_bounded_quotient_family hL exists_bihomogeneous_coordinates global_valuation_condition_holds_1 hP
  refine ⟨t, ht, u, hu, fun O b hQ hx => ?_⟩
  by_cases hD : ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1
  · obtain ⟨j, hj⟩ := hD
    obtain ⟨I, h₀, hf', hunit⟩ := MatrixNormConvexity.regular_differential_family_valuation P u ι hι f hf O b hQ hx hj
    exact ⟨I, h₀, hf', fun _ => hunit⟩
  obtain ⟨I, h₀, hmax⟩ := MatrixNormConvexity.exists_nonzero_jacobian_minor P u ι hι O b
  obtain ⟨q, hq⟩ := exists_center_of_proper_1 P O b hQ hx
  refine ⟨I, h₀, fun i => ?_, fun h => absurd h hD⟩
  have hbound : ∀ i a, Alg_102 (G (G (G g))) (P.x ∘ T) a →
      MatrixNormConvexity.pair_coordinate_derivation P (u ∘ I) i a / a ∈ O := by
    intro i a ha
    obtain ⟨l, rfl⟩ := hlist a ha
    have h := MatrixNormConvexity.jacobian_update P (u ∘ I) h₀ i (u l)
    rw [← Function.comp_update] at h
    rw [← O.valuation_le_one_iff, eq_div_of_mul_eq h₀ h.symm, map_div₀]
    exact div_le_one_of_le₀ (hmax _) zero_le
  obtain ⟨t', c, w, hc, hw, heq⟩ := hf i b q
  rw [← div_div, heq, MatrixNormConvexity.sum_prod_div_pow]
  refine sum_mem fun a _ =>
    mul_mem (valuation_center_of_chart P O b hQ hx q hq (hc a)) (prod_mem fun e _ => ?_)
  exact MatrixNormConvexity.height_index_valuation_bound hL.1 exists_bihomogeneous_coordinates alg unit hP O b hQ hx q hq _ h₀ hbound
    (w a e) (hw a e)

end w_arith.log_derivative_unit_det_criterion
