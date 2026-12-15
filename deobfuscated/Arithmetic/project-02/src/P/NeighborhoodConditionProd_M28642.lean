import P.Bounded_M84505
import P.TendstoOfFlatValuationTransfer_M27544

noncomputable section
namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V Module IntermediateField Filter WithZero
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor separates_subsets
open scoped Classical

namespace IntermediateFieldGenerators

theorem neighborhood_condition_prod {K L : Type} [Field K] [Field L] [Algebra K L] (x : PadicComplexValuation K L) (u : L) :
    x.valuation_pow_degree_le_of_total_degree_le u = 1 ↔ x.1 u ≤ exp (-1 : ℤ) ∧ ¬ x.1 u ≤ exp (-2 : ℤ) := by
  rcases eq_or_ne u 0 with rfl | h
  · simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
  · rw [x.valuation_eq_exp_neg_valuation_exponent h, exp_le_exp, exp_le_exp]
    omega

end IntermediateFieldGenerators

open IntermediateFieldGenerators in
theorem span_bounds_of_intermediate_field_hypotheses (_h : IntermediateFieldSpanHypotheses) : FiniteSpanBounds.absolute_value_condition_26 := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hψ _ _ _ _ g _ M π x Δ _ hπ G
  choose u hu using hl.1 Δ.u
  choose w hw using fun i => hl.1 (Δ.w i)
  choose q hq using fun i a a' => he.1 (Δ.q i a a')
  choose z hz using fun j => hl.1 (Δ.z j)
  have fin := Set.finite_Icc (2 * g) (4 * g + 1)
  have graded_coordinate_value : ∀ j : ℕ, ((Δ.z j * Δ.u ^ j : M) : Ω) = ℓ fun k => z j k * u k ^ j := fun j => by
    push_cast
    rw [← hu, ← hz, ← map_pow, ← map_mul]
    rfl
  refine ⟨fun k => ⟨Δ.n, u k, fun i => w i k, fun i a a' => q i a a' k, fun j => z j k⟩, fun _ => rfl, hu.symm,
    ?_, fun m y b b' hb W => ?_⟩
  · obtain ⟨def_101, ist_100⟩ := (neighborhood_condition_prod _ _).1 G.ord
    rw [hπ.val x _ u _ hu.symm] at def_101 ist_100
    have reg : ∀ i, ∀ᶠ k in 𝒰, (x k).1 (w i k) ≤ 1 := fun i =>
      (hπ.val x _ (w i) 0 (hw i).symm).1 (G.reg i)
    have sys : ∀ i, ∀ᶠ k in 𝒰, w i k = algebraMap (E k) (L k) ((x k).ev (w i k)) +
        u k * ∑ a, ∑ a', q i a a' k • (w a k * w a' k) := fun i => by
      have := congrArg (algebraMap M Ω) (G.sys i)
      simp only [map_add, map_mul, map_sum, Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
        hπ.ev x _ _ (hw i).symm, ← hq, hψ, IntermediateField.algebraMap_apply, ← hw, ← hu] at this
      simp only [← map_mul, ← map_sum, ← map_add] at this
      refine ((GeometricExtension.normalized_polynomial_eq_iff hl).1 this).mono fun k hk => ?_
      simpa [Algebra.smul_def, Finset.sum_apply] using hk
    have pole : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ᶠ k in 𝒰, z j k ∈ galois_double_theta_translate (j • field_range_le_of_ratios_generate (x k)) ∧
        (z j k * u k ^ j ∈ Set.range fun i => w i k) ∧ (x k).ev (z j k * u k ^ j) = 1 := fun j hj => by
      obtain ⟨p1, ⟨i, p2⟩, projection_eq_of_bracket_eq_zero⟩ := G.pole j hj
      rw [hπ.ev x _ _ (graded_coordinate_value j), ← map_one e] at projection_eq_of_bracket_eq_zero
      filter_upwards [(hπ.pole x _ _ j (hz j).symm).1 p1,
        (GeometricExtension.normalized_polynomial_eq_iff hl).1 ((hw i).trans ((congrArg Subtype.val p2).trans (graded_coordinate_value j))), (GeometricExtension.normalized_polynomial_eq_iff he).1 projection_eq_of_bracket_eq_zero]
        with k a b c using ⟨a, ⟨i, b⟩, c⟩
    filter_upwards [def_101, Ultrafilter.eventually_not.2 ist_100, eventually_all.2 reg, eventually_all.2 sys,
      (eventually_all_finite fin).2 pole] with k a b c d f using ⟨(neighborhood_condition_prod _ _).2 ⟨a, b⟩, c, d, f⟩
  · obtain ⟨tez_100, twm_100, analytic_tensor_entry⟩ := W
    have a1 := fun i => hb _ (hπ.ev x _ _ (hw i).symm ▸ tez_100 i)
    have a2 := fun i a a' => hb (q i a a') ((hq i a a').symm ▸ twm_100 i a a')
    have a3 := fun j hj i => hb _ (hπ.ev (fun k => y k i) _ _ (hz j).symm ▸ analytic_tensor_entry j hj i)
    filter_upwards [eventually_all.2 a1, eventually_all.2 fun i => eventually_all.2 fun a => eventually_all.2 (a2 i a),
      (eventually_all_finite fin).2 fun j hj => eventually_all.2 (a3 j hj)] with k c1 c2 curve_point_vanishing_of_fiber_hypotheses using ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩

end w_arith.UniformTestBounds.FiniteSpanBounds
