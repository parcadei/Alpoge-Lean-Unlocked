module
public import P.WeightedFinsetEstimate_M42375
import P.ExistsPolynomialOfIndependentRatios_M54371

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness
  w_arith.NumberFieldProjectiveHeights w_arith.polynomial_submodule_integrality_condition
open w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition (pair_with_derivation_basis alg_111 pair_bound_mono val_eq_hom_of_mem log_abs_number_field_discr_nonneg_1)

namespace lifted_basis_valuation_bound

theorem height_bound_of_mul_le {g s : ℕ} {G : ℕ → ℕ} (hG : SublatticeShiftAndTailConditions (g + 1) G) (hs : G^[(2 * G (G g) + 1) * G g] g ≤ s) :
    2 * G (G g) * (4 * g + 2) ≤ s := by
  have h1 := hG.lev_100 g
  have h2 := hG.lev_100 (G g)
  have hx : G (G g) ≤ g + 1 + G^[2] g := Nat.le_add_left _ _
  have hy : 4 * g + 2 ≤ g + 1 + G^[2] g := by
    change 4 * g + 2 ≤ g + 1 + G (G g)
    omega
  have h3 := hG.add_mul_le_iterate hx hy
  have h4 : G^[2 + 1] g ≤ G^[(2 * G (G g) + 1) * G g] g :=
    hG.maj_100 ((show 2 + 1 ≤ G g by omega).trans (Nat.le_mul_of_pos_left _ (by omega))) le_rfl
  have h5 : 2 * G (G g) * (4 * g + 2) ≤ 4 * (G (G g) * (4 * g + 2) + G (G g) + (4 * g + 2) + 1) := by
    nlinarith [Nat.zero_le (G (G g) * g)]
  exact h5.trans (h3.trans (h4.trans hs))

end lifted_basis_valuation_bound

theorem logarithmic_valuation_bound : LogarithmicHeights_1.lifted_basis_valuation_bound := by
  intro hS s N e err hC hlo_101 h_loc_7162 g P T m f hB hQ hind F _ _ y hy
  obtain ⟨G, hG, h_loc_14536, hHG, h_loc_7240, hs⟩ := hC g
  have hK := lifted_basis_valuation_bound.height_bound_of_mul_le hG hs
  have exists_homogeneous_specialization : m ≤ g := by have := hB.2.1; omega
  rcases Dual.weighted_finset_estimate hS h_loc_7162 hB hQ F y hy with hE | ⟨b, δ, z, hδ, hT, hD, hB', hF', hzy, hz⟩
  · exact Or.inl hE
  right
  subst hzy
  have hA := (h_loc_14536 g (pair_with_derivation_basis P b) T m 0 _ _ hT hB' hD).1
  have h_le_3485 : G (G g) ≤ s g := le_trans (by nlinarith) hK
  have h_le_7478 : g ≤ G g := by have := hG.lev_100 g; omega
  have h_inj_21 : AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / δ ^ m / (f 0 / δ ^ m) := by
    simpa only [div_div_div_cancel_right₀ (pow_ne_zero m hδ)] using hind
  have h_loc_8475 : logHeight (z.val ∘ P.x) ≤
      G (G g) * (finrank ℚ F + logHeight (z.val ∘ fun i => f i / δ ^ m)) :=
    h_loc_7240 (G g) (pair_with_derivation_basis P b) T (fun i => f i / δ ^ m) hT (pair_bound_mono h_le_7478 hB.1) hA h_inj_21 F z
      (fun x hx => hz.tangent_finrank_eq_trdeg_of_adjoin_eq_top x (alg_111 h_le_3485 hx))
  have h_lt_325 := log_abs_number_field_discr_nonneg_1 F
  have h_loc_1940 := hlo_101 g (finrank ℚ F) _ h_lt_325
  have lie_103 : 0 ≤ Real.log ((N g : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have has_matrix_derivative_at_ratio : (0 : ℝ) < finrank ℚ F := by linarith
  have ht := ArithmeticPolynomials_1.pair_height_nonneg P (z.val ∘ P.x)
  have log_height_linear_family : 0 ≤ logHeight (z.val ∘ P.x) / finrank ℚ F := div_nonneg (logHeight_nonneg _) has_matrix_derivative_at_ratio.le
  have h_le_3797 : 0 ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F := div_nonneg h_loc_1940 has_matrix_derivative_at_ratio.le
  have shifted_commutator_sandwich_eq_zero : (2 * G (G g) * m : ℝ) ≤ s g := by exact_mod_cast (show 2 * G (G g) * m ≤ s g by nlinarith)
  have mul_106 : (4 * G (G g) : ℝ) ≤ s g := by exact_mod_cast (show 4 * G (G g) ≤ s g by nlinarith)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (2 * G (G g) * (4 * m + 2) : ℝ) ≤ s g := by
    exact_mod_cast (show 2 * G (G g) * (4 * m + 2) ≤ s g by nlinarith)
  have h_ne_zero_861 : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ s g := Nat.cast_nonneg _
  have key : logHeight (z.val ∘ P.x) / finrank ℚ F ≤ 2 * G (G g) * (1 + m * P.projective_height_1 (z.val ∘ P.x) +
      (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) +
        1)) := by
    have e1 : logHeight (z.val ∘ P.x) / finrank ℚ F ≤
        G (G g) + G (G g) * (logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F) := by
      rw [div_le_iff₀ has_matrix_derivative_at_ratio]
      calc logHeight (z.val ∘ P.x) ≤ _ := h_loc_8475
        _ = (G (G g) + G (G g) * (logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F)) * finrank ℚ F := by
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ has_matrix_derivative_at_ratio.ne']
          ring
    by_cases h0 : (fun i => f i / δ ^ m) = 0
    · have height_cons_one_le_sum : z.val 0 = 0 := by
        rw [val_eq_hom_of_mem z z.A.zero_mem]
        exact map_zero z.φ
      have hX : (z.val ∘ fun i => f i / δ ^ m) = 0 := by
        funext i
        change z.val (f i / δ ^ m) = 0
        rw [show f i / δ ^ m = 0 from congrFun h0 i, height_cons_one_le_sum]
      rw [hX, logHeight_zero, zero_div, mul_zero, add_zero] at e1
      have c1 : 0 ≤ (m : ℝ) * P.projective_height_1 (z.val ∘ P.x) := mul_nonneg (Nat.cast_nonneg _) ht
      have c2 : 0 ≤ (m : ℝ) * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) h_loc_1940) has_matrix_derivative_at_ratio.le
      have curve_point_vanishing_of_fiber_hypotheses : 0 ≤ (4 * m + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) := mul_nonneg (by positivity) lie_103
      nlinarith
    have hH : logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F ≤ m * P.projective_height_1 (z.val ∘ P.x) +
        (((0 : ℕ) : ℝ) + 1 / (((2 * G (G g) : ℕ) : ℝ) + 1)) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
          (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F +
            (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) + 1) :=
      hHG g (2 * G (G g)) (s g) (N g) _ (pair_with_derivation_basis P b) T m 0 _ _ hT hB' hD hF' h0 hs F z hz
    push_cast at hH
    have h_loc_13737 : (G (G g) : ℝ) * (0 + 1 / (2 * G (G g) + 1)) ≤ 1 / 2 := by
      rw [zero_add, mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have e2 := mul_le_mul_of_nonneg_left hH h_ne_zero_861
    have spe_100 := mul_le_mul_of_nonneg_right h_loc_13737 log_height_linear_family
    nlinarith
  beta_reduce
  have f1 := mul_le_mul_of_nonneg_right shifted_commutator_sandwich_eq_zero ht
  have f2 := mul_le_mul_of_nonneg_right ad_mul_vec_eq_inclusion_mul_ad_mul_projection lie_103
  have map_ring_bifiltration_exp_mul_exp : (2 * G (G g) * m : ℝ) * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) ≤
      s g * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) := mul_le_mul_of_nonneg_right shifted_commutator_sandwich_eq_zero h_le_3797
  have lie_bracket_matrix_intertwine : (m : ℝ) * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F =
      m * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) := mul_div_assoc _ _ _
  rw [lie_bracket_matrix_intertwine] at key
  nlinarith

end w_arith.LogarithmicHeights_1
