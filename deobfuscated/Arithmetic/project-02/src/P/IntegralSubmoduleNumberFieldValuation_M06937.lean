module
public import P.WeightedFinsetEstimate_M42375
import P.ExistsPolynomialOfIndependentRatios_M54371

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness
  w_arith.NumberFieldProjectiveHeights w_arith.polynomial_submodule_integrality_condition
open w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition (pair_with_derivation_basis alg_111 val_eq_hom_of_mem residue_congr_mul specialize_mv_polynomial log_height_le_of_proportional
  log_abs_number_field_discr_nonneg_1)

namespace lifted_basis_number_field_valuation_condition

theorem iterated_power_growth_bounds {g s : ℕ} {G : ℕ → ℕ} (hG : SublatticeShiftAndTailConditions (g + 1) G) (hs : G^[(2 * G (G g) + 1) * G g] g ≤ s) :
    G^[(g + 1) * G g] g ≤ s ∧ G (G g) ≤ s := by
  have h1 := hG.lev_100 g
  have h2 := hG.lev_100 (G g)
  refine ⟨(hG.maj_100 (Nat.mul_le_mul_right _ (by omega)) le_rfl).trans hs, ?_⟩
  have h3 : G^[2] g ≤ G^[(2 * G (G g) + 1) * G g] g :=
    hG.maj_100 ((show 2 ≤ G g by omega).trans (Nat.le_mul_of_pos_left _ (by omega))) le_rfl
  exact h3.trans hs

end lifted_basis_number_field_valuation_condition

theorem integral_submodule_number_field_valuation : LogarithmicHeights_1.lifted_basis_number_field_valuation_condition := by
  intro hS s N e err hC hlo_101 h_loc_7162 g P T m k r f p q hB hF _ hq F _ _ y hy
  obtain ⟨G, hG, h_loc_14536, hHG, -, hs⟩ := hC g
  obtain ⟨hsj, hss⟩ := lifted_basis_number_field_valuation_condition.iterated_power_growth_bounds hG hs
  have exists_homogeneous_specialization : m ≤ g := by have := hB.2.1; omega
  have h_lt_325 := log_abs_number_field_discr_nonneg_1 F
  have h_loc_1940 := hlo_101 g (finrank ℚ F) _ h_lt_325
  have lie_103 : 0 ≤ Real.log ((N g : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have exh_100 : (4 * m + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) ≤ (4 * g + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (by have : (m : ℝ) ≤ g := (by exact_mod_cast exists_homogeneous_specialization); linarith) lie_103
  have h_loc_17229 : (0 : ℝ) ≤ m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) h_loc_1940) (Nat.cast_nonneg _)
  by_cases hf : f = 0
  · right
    have house_zero_2 : (fun i => aeval y (p i)) = 0 := funext fun i => hy _ (by rw [← hq i, hf, Pi.zero_apply, mul_zero])
    rw [house_zero_2, logHeight_zero, zero_div]
    have h1 := ArithmeticPolynomials_1.pair_height_nonneg P y
    have h2 : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) :=
      mul_nonneg (by positivity) (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg _))
    have h3 : (0 : ℝ) ≤ m * P.projective_height_1 y := mul_nonneg (Nat.cast_nonneg _) h1
    have h4 : (0 : ℝ) ≤ (4 * g + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) := mul_nonneg (by positivity) lie_103
    beta_reduce
    linarith
  rcases Dual.weighted_finset_estimate hS h_loc_7162 hB hF F y hy with hE | ⟨b, δ, z, hδ, hT, hD, hB', hF', hzy, hz⟩
  · exact Or.inl hE
  right
  subst hzy
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hf
  have hf₀ : f i₀ / δ ^ m ≠ 0 := div_ne_zero hi₀ (pow_ne_zero _ hδ)
  have hf' : (fun i => f i / δ ^ m) ≠ 0 := fun h => hf₀ (congrFun h i₀)
  have hH : logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F ≤ m * P.projective_height_1 (z.val ∘ P.x) +
      (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
        (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) + 1) :=
    hHG g g (s g) (N g) _ (pair_with_derivation_basis P b) T m k r _ hT hB' hD hF' hf' hsj F z hz
  have hA := (h_loc_14536 g (pair_with_derivation_basis P b) T m k r _ hT hB' hD).1
  have hgs : g ≤ s g := le_trans (hG.le_iterate_of_growth 2 g) hss
  have hxA : ∀ c, P.x c ∈ z.A := fun c => hz.tangent_finrank_eq_trdeg_of_adjoin_eq_top _ (alg_111 hgs (hB.1.2.2.1 c))
  have hmem : ∀ i, f i / δ ^ m ∈ z.A :=
    fun i => hz.tangent_finrank_eq_trdeg_of_adjoin_eq_top _ (alg_111 ((hG.le_iterate_of_growth 1 _).trans hss) (hA i))
  have hw : (z.val ∘ fun i => f i / δ ^ m) ≠ 0 := by
    intro h0
    have h1 := hG.specialization_bound_of_alg_size hB.1.2.1 hss hz.tangent_finrank_eq_trdeg_of_adjoin_eq_top (hA i₀) hf₀
    have h2 : z.val (f i₀ / δ ^ m) = 0 := congrFun h0 i₀
    rw [h2, zero_mul] at h1
    exact zero_ne_one h1
  have hp : logHeight (fun i => aeval (z.val ∘ P.x) (p i)) ≤ logHeight (z.val ∘ fun i => f i / δ ^ m) := by
    refine log_height_le_of_proportional hw fun i j => ?_
    have hK : aeval P.x (p i) * (f j / δ ^ m) = aeval P.x (p j) * (f i / δ ^ m) := by
      rw [← hq i, ← hq j]
      ring
    have hi := specialize_mv_polynomial z P.x hxA (p i)
    have hj := specialize_mv_polynomial z P.x hxA (p j)
    simp only [Function.comp_apply]
    rw [show (fun c => z.val (P.x c)) = z.val ∘ P.x from rfl] at hi hj
    rw [← hi.2, ← hj.2, ← residue_congr_mul z hi.1 (hmem j), ← residue_congr_mul z hj.1 (hmem i), hK]
  have hp' := div_le_div_of_nonneg_right hp (Nat.cast_nonneg (finrank ℚ F))
  beta_reduce
  linarith

end w_arith.LogarithmicHeights_1
