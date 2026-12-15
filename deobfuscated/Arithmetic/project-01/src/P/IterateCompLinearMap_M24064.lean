import P.IsIntegralAdjoinIffMonicEvalEqZero_M48158
import P.FiniteConjugatesOfIntegralTuple_M44992
import P.ContDiffAtComplexLinearApply_M26042
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section
variable {S : DerivationEmbeddingInvariance base_field} {Ω : Type} [Field Ω] [Algebra base_field Ω]
namespace CompatibleThetaTower
variable (T : CompatibleThetaTower S Ω) {u n m : ℕ}
theorem iterate_comp_linear_map {K L : Type} [Field K] [Field L] [Algebra base_field K] [Algebra base_field L] (φ : K →ₐ[base_field] L) (J : ℕ)
    (y : S.ι → K) : S.cont_diff_at_complex_linear_apply^[J] (φ ∘ y) = φ ∘ S.cont_diff_at_complex_linear_apply^[J] y := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext fun i => (comp_aeval_apply _ φ _).symm
theorem iterate_transition_eq_previous (u J : ℕ) : S.cont_diff_at_complex_linear_apply^[J] (T.w (u + J)) = T.w u := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Function.iterate_succ_apply, ← add_assoc, T.app, ih]
theorem power_series_evaluation_of_comp {M L : Type} [Field M] [Field L] [Algebra base_field M] [Algebra base_field L] (v : M →ₐ[base_field] Ω) (φ : M →ₐ[base_field] L)
    {J : ℕ} (y y₀ : S.ι → M) (h1 : v ∘ y = T.w (u + J)) (h0 : v ∘ y₀ = T.w u) :
    S.power_series_evaluation_condition (φ ∘ y) ∧ S.cont_diff_at_complex_linear_apply^[J] (φ ∘ y) = φ ∘ y₀ := by
  constructor
  · intro P hP
    have h : aeval (v ∘ y) P = 0 := by rw [h1]; exact T.on (u + J) hP
    have : aeval y P = 0 := (map_eq_zero v).1 ((comp_aeval_apply y v P).trans h)
    exact (comp_aeval_apply y φ P).symm.trans (by rw [this, map_zero])
  · rw [iterate_comp_linear_map]
    congr 1
    refine Function.Injective.comp_left (g := v) v.injective ?_
    show v ∘ _ = v ∘ _
    rw [← iterate_comp_linear_map, h1, h0, T.iterate_transition_eq_previous]
theorem relfinrank_le_degree_pow (u J : ℕ) : (T.bilinear_indexed_matrix u).relfinrank (T.bilinear_indexed_matrix (u + J)) = S.d ^ J * (T.Φ u).relfinrank (T.Φ (u + J)) ∧
    0 < (T.bilinear_indexed_matrix u).relfinrank (T.bilinear_indexed_matrix (u + J)) ∧ (T.bilinear_indexed_matrix u).relfinrank (T.bilinear_indexed_matrix (u + J)) ≤ S.d ^ (J * S.n) := by
  have h0 : ∀ u, T.s u 0 ≠ 0 := fun u h => by simpa [h] using T.dual u 0 0
  have hle := T.bilinear_indexed_matrix_mono (Nat.le_add_right u J)
  constructor
  · have hc : T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J) ∈ T.Φ (u + J) := by
      have := T.valuation_level_add_1 (u := u) (g := T.s u 0) (e := 1) (by simp [div_zpow_mem_level, h0]) J
      rw [div_zpow_mem_level, mul_one] at this
      exact_mod_cast this
    have := ValuedFieldExtensions_6.J.adjoin_scaled_power_identity (T.phi_mono (Nat.le_add_right u J)) (T.trdeg_eq_1 u) (T.trdeg_eq_1 _) _ (T.transcendental_and_sup_eq (u + J)).1 _ hc
      (div_ne_zero (h0 u) (pow_ne_zero _ (h0 _))) (S.d ^ J) (pow_pos (by have := S.two_le; omega) J)
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ (h0 _)), (T.transcendental_and_sup_eq u).2, (T.transcendental_and_sup_eq _).2] at this
  · haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap base_field Ω).injective
    have e : extendScalars hle = adjoin (T.bilinear_indexed_matrix u) (Set.range (T.w (u + J))) := by
      refine le_antisymm (show T.bilinear_indexed_matrix (u + J) ≤ (adjoin (T.bilinear_indexed_matrix u) (Set.range (T.w (u + J)))).restrictScalars base_field from
        adjoin_le_iff.2 ?_) (adjoin_le_iff.2 fun x hx => subset_adjoin base_field _ (.inl hx))
      rintro x (hx | hx)
      · exact subset_adjoin (T.bilinear_indexed_matrix u) _ hx
      · exact (adjoin (T.bilinear_indexed_matrix u) (Set.range (T.w (u + J)))).algebraMap_mem ⟨x, subset_adjoin base_field _ (.inr hx)⟩
    rw [relfinrank_eq_finrank_of_le hle, e]
    let z : S.ι → AlgebraicClosure Ω := fun i => algebraMap Ω _ (T.w u i)
    refine (ValuedFieldExtensions_6.J.finite_conjugates_of_integral_tuple (T.w (u + J)) (fun i => ?_) _ (S.exists_finite_field_parameters J z) fun φ => ?_).imp_right
      (·.trans (S.integral_adjoin_transfer_1 J z))
    · exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (T.bilinear_indexed_matrix u).toSubalgebra)
        (Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact T.section_mem_indexed_family u a))
        (IsIntegral.isAlgebraic ((T.is_integral_adjoin_iff_monic_eval_eq_zero _ u _).1 (T.exists_bounded_integral_lift (u + J) i)))).isIntegral (K := T.bilinear_indexed_matrix u)
    · exact (T.power_series_evaluation_of_comp ((adjoin (T.bilinear_indexed_matrix u) (Set.range (T.w (u + J)))).val.restrictScalars base_field) (φ.restrictScalars base_field)
        (fun i => ⟨T.w (u + J) i, subset_adjoin _ _ ⟨i, rfl⟩⟩)
        (fun i => algebraMap (T.bilinear_indexed_matrix u) _ ⟨T.w u i, subset_adjoin base_field _ (.inl ⟨i, rfl⟩)⟩) rfl rfl).imp_right
        (·.trans (funext fun i => φ.commutes _))
end CompatibleThetaTower
end
end ValuedFieldExtensions_6
