import P.SmoothContinuityCondition_M80590
import P.ExpMulExpNeg_M62028

set_option autoImplicit false
set_option pp.maxSteps 120
noncomputable section
namespace finite_scale_index.N.ContinuousMatrix
open Matrix Complex Filter Topology finite_scale_index.IsHypersurfacePresentation NormedSpace finite_scale_index.L
open scoped Matrix.Norms.Operator
variable {n : ℕ}

theorem exists_etale_chart_auxiliary (A : transform_compatible n ℝ) : HasSum (fun k : ℕ => (k.factorial⁻¹ : ℝ) • A ^ k) (exp A) := exp_series_hasSum_exp' (𝕂 := ℝ) A
theorem has_sum_exp_mul_vec (A : transform_compatible n ℝ) (v : complex_coordinate_condition n ℝ) : HasSum (fun k : ℕ => (k.factorial⁻¹ : ℝ) • A ^ k *ᵥ v) (exp A *ᵥ v) := by
  have := (exists_etale_chart_auxiliary A).map (mulVec.addMonoidHomLeft v) (continuous_id.matrix_mulVec continuous_const)
  simp only [← smul_mulVec]
  exact this
theorem matrix_relation_combine (D : IsHypersurfacePresentation) : Continuous (ad D.L ℝ) := (matrix_to_derivation_polynomial D.L ℝ).continuous_of_finiteDimensional

theorem exp_ad_mul_vec : continuous_independence_condition_1 := by
  refine ⟨fun n A => ⟨fun c v h => ?_, fun S h v wed_100 => ?_, exp_mul_exp_neg A⟩, fun D => ⟨?_, fun Z h => ?_⟩⟩
  · have e : ∀ k : ℕ, A ^ k *ᵥ v = c ^ k • v := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ]
    refine (has_sum_exp_mul_vec A v).unique ?_
    rw [Real.exp_eq_exp_ℝ]
    simpa only [e, smul_assoc] using (exp_series_hasSum_exp' (𝕂 := ℝ) c).smul_const v
  · refine S.closed_of_finiteDimensional.mem_of_tendsto (has_sum_exp_mul_vec A v).tendsto_sum_nat
      (.of_forall fun m => sum_mem fun k _ => S.smul_mem _ ?_)
    induction k with
    | zero => simpa using wed_100
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact h _ (ih (Finset.mem_range.2 (by simp at *; omega)))
  · exact (exp_continuous (𝔸 := transform_compatible D.n ℝ)).comp (matrix_relation_combine D)
  · rw [(exists_etale_chart_auxiliary _).unique (hasSum_sum_of_ne_finset_zero (s := Finset.range 3) fun k hk => by
      rw [pow_eq_zero_of_le (by simpa using hk) h, smul_zero]), e2, ad_complexification]
    ext i j
    simp [Finset.sum_range_succ, pow_two, Matrix.mul_apply, one_apply, apply_ite]

theorem exists_exponential_summability : valuation_tuple_number_field_condition := by
  intro D K hK cp
  have := matrix_relation_combine D
  obtain ⟨c, c0, h⟩ := (cp.prod (isCompact_sphere (0 : complex_coordinate_condition D.n ℝ) 1)).exists_forall_le'
    (f := fun p => p.2 ⬝ᵥ D.exists_exponential_summability p.1 *ᵥ p.2) (continuous_snd.dotProduct (((continuous_const.matrix_mul (continuous_const.add
      (((this.comp continuous_fst).pow 2).const_smul (2 : ℝ)))).neg).matrix_mulVec continuous_snd)).continuousOn (a := 0)
    fun p hp => (connectedComponentIn_subset _ _ (hK hp.1)).2.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨_, hp.2⟩)
  refine ⟨c, c0, fun x hx v => ?_⟩
  obtain rfl | v0 := eq_or_ne v 0
  · simp
  have n0 := norm_pos_iff.2 v0
  have := h (x, ‖v‖⁻¹ • v) ⟨hx, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm v0)⟩
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul, ← mul_inv, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)] at this
  rwa [pow_two]

end finite_scale_index.N.ContinuousMatrix
