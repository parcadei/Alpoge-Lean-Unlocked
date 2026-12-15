module
public import P.MvPolynomialReductionCondition_M00728
import P.GaloisEmbeddingEstimate_M36945
import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
open AbcStatement_1 w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime Matrix
open w_arith.V.weighted_order_bound.is_surjective_mod_prime (exists_alg_closed_valuation_extension AbsoluteValueExtensionLaws)

private theorem alg_111 {τ K : Type} [CommRing K] {e e' : ℕ} (h : e ≤ e') {y : τ → K} {x : K}
    (hx : Alg_102 e y x) : Alg_102 e' y x := by
  obtain ⟨H, h0, ⟨hd, hs⟩, hz⟩ := hx
  exact ⟨H, h0, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem height_nonneg_6 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem arithmetic_scale_of_bound_le {X : AnalyticLocalSection} {g e e' : ℕ} {J : ℝ} (h : e' ≤ e) (hX : X.ArithmeticScaleConditions g e J) :
    X.ArithmeticScaleConditions g e' J := by
  obtain ⟨hsize, h_le_641, ⟨blo_104, hc⟩, hgen⟩ := hX
  have h' : (e' : ℝ) ≤ e := Nat.cast_le.2 h
  exact ⟨hsize, h_le_641, ⟨h'.trans blo_104, fun k =>
    (mul_le_mul_of_nonneg_right h' (height_nonneg_6 _)).trans (hc k)⟩,
    fun f hf => hgen f (alg_111 h hf)⟩

private theorem height_bound_nonneg (Λ : ℝ) (w : Option Nat.Primes) : 0 ≤ bound Λ w := by
  cases w <;> simp [bound, Real.exp_nonneg]

private theorem parametrization_support_bound (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ : Finset X.K)
    {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (e : Matrix (Fin r) (Fin r) ℚ) (Λ : ℝ) (w : Option Nat.Primes)
    (h_loc_24452 : ∀ f ∈ Φ, X.parametrization_support_condition E w f → ∀ a, rational_place_norm w ((e *ᵥ X.row v f) a) ≤ bound Λ w) :
    rational_place_norm w e.det * X.local_derivation_bound_1 E Φ v w ≤ etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) (r.factorial : ℝ) * bound Λ w ^ r * 1 := by
  classical
  have hw : ∀ x, rational_place_norm w x = exists_alg_closed_valuation_extension w x := fun x => (exists_finsupp_finite_place_exponents.1 w x).symm
  have hR : 0 ≤ etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) (r.factorial : ℝ) * bound Λ w ^ r :=
    mul_nonneg (w_arith.V.weighted_order_bound.MatrixImplicationChain.derivation_coordinate_condition_1.absolute_value_bound_nonneg _ r) (pow_nonneg (height_bound_nonneg Λ w) r)
  rw [mul_one, hw, AnalyticLocalSection.local_derivation_bound_1, hilbert_growth_and_card_bound, Real.mul_iSup_of_nonneg ((exists_alg_closed_valuation_extension w).nonneg _)]
  refine Real.iSup_le (fun f => ?_) hR
  by_cases szp_100 : ∀ b, X.parametrization_support_condition E w (f b).1
  · rw [← map_mul, mul_comm, ← det_transpose e, ← det_mul]
    refine w_arith.V.weighted_order_bound.MatrixImplicationChain.derivation_coordinate_condition_1.absolute_value_det_le_factorial_mul (exists_alg_closed_valuation_extension w) _ fun b c => ?_
    rw [← hw]
    have height_bihomogeneous_le := h_loc_24452 _ (f b).2 (szp_100 b) c
    convert height_bihomogeneous_le using 2
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      szp_100 b, ↓reduceIte]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · obtain ⟨b, hb⟩ := not_forall.1 szp_100
    have hz : (Matrix.of fun b a => (if X.parametrization_support_condition E w (f b).1 then X.row v (f b).1 else 0) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [hb]
    rw [hz, map_zero, mul_zero]
    exact hR

theorem prime_matrix_polynomial_estimate : height_condition_of_lift_and_prime_abs := by
  intro exists_finsupp_finite_place_exponents sum G G' hlift prime_absolute_value_condition_5 X E Φ r g v Λ J h_le_2285 h_loc_13319 hme_109 h_loc_24452
  obtain ⟨e, he, h_loc_20222⟩ := h_loc_24452
  have h_le_422 : G g ≤ G' g := hlift.le (i := 1) le_rfl (by norm_num)
  obtain ⟨hloc, hsupp, -, -⟩ := prime_absolute_value_condition_5 X E Φ g (Fin r) v J (arithmetic_scale_of_bound_le h_le_422 h_le_2285) h_loc_13319 hme_109
  have key := sum (X.local_derivation_bound_1 E Φ v) (fun _ => 1) Λ (r.factorial : ℝ) r e.det he hsupp (by simp)
    fun w => ⟨(hloc w).1, one_pos, parametrization_support_bound exists_finsupp_finite_place_exponents X E Φ v e Λ w (h_loc_20222 w)⟩
  have hfac : r.factorial ≤ G' r := hlift.le (hlift.1.factorial_mul_exp_pow_le (i := 0) le_rfl) (by norm_num)
  have h_loc_2017 : (r.factorial : ℝ) ≤ G' r := by exact_mod_cast hfac
  simp only [Real.log_one, finsum_zero, zero_add] at key
  exact key.trans (by linarith)

end w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
