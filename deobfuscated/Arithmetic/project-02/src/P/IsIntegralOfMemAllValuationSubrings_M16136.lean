import P.IsSubadditiveDegree_M76460
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical

namespace complex_realization_from_interpolation

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K]

theorem is_integral_of_mem_all_valuation_subrings (f : K) (h : ∀ V : ValuationSubring K, (∀ a : Ω, algebraMap Ω K a ∈ V) → f ∈ V) :
    IsIntegral Ω f := by
  have hmem : f ∈ (⨅ V : {V : ValuationSubring K // Set.range (algebraMap Ω K) ⊆ V.toSubring},
      V.1.toSubring) := Subring.mem_iInf.2 fun V => h V.1 fun a => V.2 ⟨a, rfl⟩
  rw [iInf_valuationSubring_superset] at hmem
  have e : Subring.closure (Set.range (algebraMap Ω K)) = (algebraMap Ω K).range := by
    rw [← RingHom.coe_range]; exact Subring.closure_eq _
  have hI : IsIntegral (Subring.closure (Set.range (algebraMap Ω K))) f := hmem
  rw [e] at hI
  let φ : Ω ≃+* (algebraMap Ω K).range := RingEquiv.ofBijective (algebraMap Ω K).rangeRestrict
    ⟨fun a b hab => (algebraMap Ω K).injective (congrArg Subtype.val hab),
      (algebraMap Ω K).rangeRestrict_surjective⟩
  exact (RingEquiv.isIntegral_iff φ (by ext a; rfl) f).2 hI

theorem inv_smul_mem_span {W : Type} [AddCommGroup W] [Module K W] {V : ValuationSubring K} {u : K} (hu : u ≠ 0)
    {ι : Type} (g : ι → W) (S : Set ι) {y : W} (hy : y ∈ Submodule.span V ((fun f => u • g f) '' S)) :
    u⁻¹ • y ∈ Submodule.span V (g '' S) := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f, hf, rfl⟩ := hz
    rw [inv_smul_smul₀ hu]
    exact Submodule.subset_span ⟨f, hf, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul a z _ hz =>
    rw [smul_comm]
    exact Submodule.smul_mem _ a hz

def germ_expression_submodule_1 {ρ : ℕ} (V : ValuationSubring K) (u σ : K) (w' : Fin ρ → K) : Submodule V (GermExpressionBound K ρ) where
  carrier := {z | z.2 / σ ∈ V ∧ ∀ j, (z.1 j - z.2 / σ * w' j) / u ∈ V}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simpa [add_div] using add_mem ha hb, fun j => ?_⟩
    have : ((a + b).1 j - (a + b).2 / σ * w' j) / u =
        (a.1 j - a.2 / σ * w' j) / u + (b.1 j - b.2 / σ * w' j) / u := by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
    rw [this]; exact add_mem (ha' j) (hb' j)
  zero_mem' := by simp
  smul_mem' := by
    rintro c z ⟨hz, hz'⟩
    refine ⟨?_, fun j => ?_⟩
    · have : (c • z).2 / σ = (c : K) * (z.2 / σ) := by
        have h2 : (c • z).2 = (c : K) * z.2 := rfl
        rw [h2, mul_div_assoc]
      rw [this]; exact mul_mem c.2 hz
    · have : ((c • z).1 j - (c • z).2 / σ * w' j) / u = (c : K) * ((z.1 j - z.2 / σ * w' j) / u) := by
        have h1 : (c • z).1 j = (c : K) * z.1 j := rfl
        have h2 : (c • z).2 = (c : K) * z.2 := rfl
        rw [h1, h2]; ring
      rw [this]; exact mul_mem c.2 (hz' j)

end complex_realization_from_interpolation

open complex_realization_from_interpolation in
theorem valuation_extension_criterion_holds_1 : valuation_extension_criterion_9 := by
  intro exists_map_of_projective_relations transcendence_basis_specialization_step admissible_polynomial_family_estimate nb L Ω K _ _ _ _ _ t x hL h_mem_2487 A A' hD r κ ν P G D CompatibleTorsionAction DefinableFormula hS
  have := h_mem_2487.closed
  intro w hw m hm s hs H
  by_cases hρ : lie_representation_of_adjoint_generation κ w = 0
  ·
    have exists_norm_reduction : w.2 = 0 := (Prod.ext_iff.1 hρ).2
    obtain ⟨j, hj⟩ : ∃ j, w.1 j ≠ 0 := by
      by_contra! h
      exact hw (Prod.ext (funext h) exists_norm_reduction)
    obtain ⟨b, hb⟩ := exists_of_uniform_extension exists_map_of_projective_relations hL hS.flat
    have key : ∀ V : ValuationSubring K, (∀ a : Ω, algebraMap Ω K a ∈ V) →
        s * w.1 j ^ m ∈ V ∧ s * w.1 j ^ m * x ∈ V := by
      intro V h_loc_12449
      have hH : PolynomialTraceRealization b.1 V := fun a _ => h_loc_12449 a
      obtain ⟨c, u, hc, hu, hwl, h1, -, h3⟩ := H V (over_of_trace_realization hH)
      obtain ⟨u', θ, x', hu', hθ, hx', -, p, -, ⟨c', p₀, -, rfl⟩, w', hlo_136⟩ := hS.shape b V hH
      obtain ⟨-, hgen, -⟩ := admissible_polynomial_family_estimate K V
      have hu0 := (hgen D u hu).1
      have h_ne_zero_415 := (hgen D u' hu').1
      have h_ne_zero_1249 := (hgen CompatibleTorsionAction θ hθ).1
      have h_le_2045 := (hgen (-DefinableFormula) x' hx').1
      have hvx : V.valuation x' = 1 := by
        have h := (hgen DefinableFormula 1 (hb V hH)).2.1
        simpa using ((hgen (-DefinableFormula) _ h).2.2.1 x').1 hx'
      have h_mem_2192 : x'⁻¹ ∈ V := by
        rw [← V.valuation_le_one_iff, map_inv₀, hvx, inv_one]
      have hσ : u' * θ * x' ≠ 0 := mul_ne_zero (mul_ne_zero h_ne_zero_415 h_ne_zero_1249) h_le_2045
      have hle : exists_kernel_vector_or_bounded_multiplier G V ≤ germ_expression_submodule_1 V u' (u' * θ * x') w' := by
        unfold exists_kernel_vector_or_bounded_multiplier
        rw [hlo_136, Submodule.span_le]
        rintro z (⟨e, -, rfl⟩ | hz)
        · refine ⟨by simp [up], fun i => ?_⟩
          simpa [up, h_ne_zero_415] using h_loc_12449 (e i)
        · rcases hz with rfl | rfl
          · refine ⟨by simp [up], fun i => ?_⟩
            have : (((u' / x') • up K (c' • p₀)).1 i - ((u' / x') • up K (c' • p₀)).2 / (u' * θ * x') * w' i) / u' =
                algebraMap Ω K ((c' • p₀) i) * x'⁻¹ := by
              simp only [up, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_zero, zero_div,
                zero_mul, sub_zero]
              field_simp
            rw [this]; exact mul_mem (h_loc_12449 _) h_mem_2192
          · exact ⟨by simp [div_self hσ], fun i => by simp [div_self hσ]⟩
      have hz := hle hwl
      have hwc : w.1 j / c ∈ V := by
        have h4 := hz.2 j
        have e1 : ((u / c) • w).1 j - ((u / c) • w).2 / (u' * θ * x') * w' j = u / c * w.1 j := by
          simp [exists_norm_reduction]
        rw [e1] at h4
        have h5 : u' / u ∈ V := by
          rw [← valuation_aeval_le_pow V hu0, ((hgen D u hu).2.2.1 u').1 hu']
        have : w.1 j / c = u / c * w.1 j / u' * (u' / u) := by field_simp
        rw [this]; exact mul_mem h4 h5
      have e2 : s * w.1 j ^ m = s * c ^ m * (w.1 j / c) ^ m := by rw [div_pow]; field_simp
      refine ⟨?_, ?_⟩
      · rw [e2]; exact mul_mem h1 (pow_mem hwc m)
      · rw [e2, mul_right_comm]; exact mul_mem h3 (pow_mem hwc m)
    have hf : s * w.1 j ^ m ≠ 0 := mul_ne_zero hs (pow_ne_zero _ hj)
    have ist_101 := is_integral_of_mem_all_valuation_subrings (Ω := Ω) _ fun V hV => (key V hV).1
    have ite_101 := is_integral_of_mem_all_valuation_subrings (Ω := Ω) _ fun V hV => (key V hV).2
    have : x = s * w.1 j ^ m * x * (s * w.1 j ^ m)⁻¹ := by field_simp
    exact h_mem_2487.trans (this ▸ (ite_101.mul ist_101.inv).isAlgebraic)
  ·
    obtain ⟨Ψ, hΨ⟩ := hS.log
    refine nb L Ω K t x hL h_mem_2487 A A' hD Ψ (lie_representation_of_adjoint_generation κ w) m s hρ hm hs fun V hV => ?_
    obtain ⟨c, u, hc, hu, hwl, h1, h2, h3⟩ := H V hV
    have hu0 := ((admissible_polynomial_family_estimate K V).2.1 D u hu).1
    refine ⟨c, hc, ?_, h1, h2, h3⟩
    have h_loc_3002 : ∀ z ∈ exists_kernel_vector_or_bounded_multiplier G V, lie_representation_of_adjoint_generation κ z ∈ Submodule.span V ((fun f => u • det_linear_evaluations_eq_det_mul_det A A' f) '' (Ψ : Set K)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem g hg => exact hΨ V hV u hu g hg
      | zero =>
        have : lie_representation_of_adjoint_generation κ (0 : GermExpressionBound K (r + 1)) = 0 := by rw [← adjoint_generation_eq, map_zero]
        rw [this]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [← adjoint_generation_eq, map_add, adjoint_generation_eq, adjoint_generation_eq]; exact add_mem ha hb
      | smul a z _ hz =>
        have : lie_representation_of_adjoint_generation κ (a • z) = (a : K) • lie_representation_of_adjoint_generation κ z := by
          rw [← adjoint_generation_eq, ← adjoint_generation_eq]; exact (germ_pair_linear_map κ).map_smul (a : K) z
        rw [this]; exact Submodule.smul_mem _ a hz
    have h := inv_smul_mem_span hu0 (det_linear_evaluations_eq_det_mul_det A A') (Ψ : Set K) (h_loc_3002 _ hwl)
    have e : u⁻¹ • lie_representation_of_adjoint_generation κ ((u / c) • w) = c⁻¹ • lie_representation_of_adjoint_generation κ w := by
      rw [← adjoint_generation_eq, map_smul, adjoint_generation_eq, smul_smul]
      congr 1; field_simp
    rwa [e] at h

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
