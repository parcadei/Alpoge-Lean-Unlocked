import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_trace_of_wronskian_bound

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem uniform_extension_finset_forall_1 (k : NormalLevelSubgroup) (h : TrivialPolynomialReduction L t) {ι : Type} (p : ι → AbsoluteValueExtensionPoint L t → Prop)
    (hp : ∀ i, uniform_extension_property (p i)) (s : Finset ι) : uniform_extension_property fun b => ∀ i ∈ s, p i b := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact ⟨1, one_ne_zero, fun _ _ i hi => by simp at hi⟩
  · intro a s _ ih
    obtain ⟨c, hc, hb⟩ := (k.valuation_matrix_of_block_normal_form h).both _ _ (hp a) ih
    refine ⟨c, hc, fun b hb1 i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    exacts [(hb b hb1).1, (hb b hb1).2 i hi]

theorem integral_family_bound (k : NormalLevelSubgroup) [IsCurveFunctionField Ω F] (h : TrivialPolynomialReduction L t) (x : F)
    (hx : ∀ c, x ≠ algebraMap Ω F c) {ι : Type} [Fintype ι] (g : ι → F) :
    uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∀ i, ∀ w, IntegralValuationPresentation b.1 w x → w (g i) ≤ 1 := by
  obtain ⟨c, hc, hb⟩ := uniform_extension_finset_forall_1 k h (fun i b => ∀ w, IntegralValuationPresentation b.1 w x → w (g i) ≤ 1)
    (fun i => k.place_extension_condition_3 L Ω F t h x (g i) hx) Finset.univ
  exact ⟨c, hc, fun b hb1 i => hb b hb1 i (Finset.mem_univ i)⟩

theorem iterate_derivation_sum_smul (D : Derivation Ω F F) {r : ℕ} (a : Fin r → Ω) (e : Fin r → F) (n : ℕ) :
    (⇑D)^[n] (∑ j, a j • e j) = ∑ j, a j • (⇑D)^[n] (e j) := by
  have hp : (⇑D)^[n] = ⇑((D : F →ₗ[Ω] F) ^ n) := by rw [Module.End.coe_pow]; rfl
  rw [hp]
  simp [map_sum, map_smul]

theorem valuation_bound_of_wronskian_ne_zero {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} {x : F} (hg : IntegralValuationPresentation b w x)
    (D : Derivation Ω F F) (hD : ∀ f, w (D f) ≤ w f) {r : ℕ} (e : Fin r → F)
    (dif_105 : (Matrix.of fun i j : Fin r => (⇑D)^[i] (e j)).det ≠ 0) (he : ∀ j, w (e j) ≤ 1)
    (hinv : ∀ j k, w ((Matrix.of fun i j : Fin r => (⇑D)^[i] (e j))⁻¹ j k) ≤ 1) :
    valued_family_condition b w e := by
  intro a
  have h_loc_11490 : ∀ n f, w ((⇑D)^[n] f) ≤ w f := by
    intro n
    induction n with
    | zero => intro f; exact le_rfl
    | succ n ih => intro f; rw [Function.iterate_succ_apply']; exact (hD _).trans (ih f)
  apply le_antisymm
  · apply Valuation.map_sum_le
    intro j _
    rw [Algebra.smul_def, map_mul, (hg (a j)).1]
    calc b (a j) * w (e j) ≤ b (a j) * 1 := mul_le_mul_right (he j) _
      _ = b (a j) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ j)
  · apply Finset.sup_le
    intro j _
    set M : Matrix (Fin r) (Fin r) F := Matrix.of fun i j : Fin r => (⇑D)^[i] (e j) with hM
    have hy : M *ᵥ (fun j => algebraMap Ω F (a j)) =
        fun i : Fin r => (⇑D)^[i] (∑ j, a j • e j) := by
      funext i
      rw [iterate_derivation_sum_smul]
      simp [M, Matrix.mulVec, dotProduct, Algebra.smul_def, mul_comm]
    have hc : (fun j => algebraMap Ω F (a j)) =
        M⁻¹ *ᵥ (fun i : Fin r => (⇑D)^[i] (∑ j, a j • e j)) := by
      rw [← hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr dif_105),
        Matrix.one_mulVec]
    have hj : algebraMap Ω F (a j) = _ := congrFun hc j
    rw [← (hg (a j)).1, hj]
    simp only [Matrix.mulVec, dotProduct]
    apply Valuation.map_sum_le
    intro k _
    rw [map_mul]
    calc w (M⁻¹ j k) * w ((⇑D)^[k] (∑ j, a j • e j)) ≤ 1 * w (∑ j, a j • e j) :=
          mul_le_mul' (hinv j k) (h_loc_11490 k _)
      _ = w (∑ j, a j • e j) := one_mul _

end valuation_trace_of_wronskian_bound

theorem valuation_trace_of_wronskian_bound : valuation_trace_condition := by
  intro k L Ω F _ _ _ _ _ _ t h x r e hx he
  obtain ⟨D, hD⟩ := k.has_100.continuous_polynomial_eq Ω F x hx
  have dif_105 : (Matrix.of fun i j : Fin r => (⇑D)^[i] (e j)).det ≠ 0 :=
    k.linear_independence_of_constants_field Ω F ⟨x, D, hD⟩ r e he
  obtain ⟨c, hc, hb⟩ := (k.valuation_matrix_of_block_normal_form h).both _ _ (valuation_trace_of_wronskian_bound.integral_family_bound k h x hx e)
    (valuation_trace_of_wronskian_bound.integral_family_bound k h x hx
      fun p : Fin r × Fin r => (Matrix.of fun i j : Fin r => (⇑D)^[i] (e j))⁻¹ p.1 p.2)
  refine ⟨c, hc, fun b hb1 w hw => ?_⟩
  obtain ⟨-, hcon, -⟩ := k.pow_dvd_of_mem_sup_span L Ω F t h b w x hw
  have hD' : ∀ f, w (D f) ≤ w f :=
    hcon (D.restrictScalars ℤ) (fun c => by simp) (by simp [hD])
  exact valuation_trace_of_wronskian_bound.valuation_bound_of_wronskian_ne_zero hw D hD' e dif_105 (fun j => (hb b hb1).1 j w hw)
    (fun j k => (hb b hb1).2 (j, k) w hw)

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
