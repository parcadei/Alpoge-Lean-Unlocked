import P.ExistsTorsionScalarTranslate_M56308

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.ContinuousMeasureMaps
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {C : BoundaryClosedFlags X 1}

theorem isolated_boundary_chart {Δ : MvPolynomial (Fin 1) ℂ} {r : ℝ}
    (hr : ∀ b : ℂ, MvPolynomial.eval (fun _ => b) Δ = 0 → ‖b‖ + r < r⁻¹ ∧
      ∀ b' : ℂ, MvPolynomial.eval (fun _ => b') Δ = 0 → b' ≠ b → 2 * r < ‖b' - b‖)
    {b : Option ℂ} (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) Δ = 0) {t : ℂ} (ht : t ∈ meromorphic_domain 1 r) :
    MvPolynomial.eval (fun _ => meromorphic_factor b 1 t) Δ ≠ 0 := by
  intro h0
  obtain ⟨exc_101, ht⟩ := ht
  rw [pow_one] at ht
  have hpos := norm_pos_iff.2 exc_101
  cases b with
  | none =>
    have h1 := (hr _ h0).1
    simp only [meromorphic_factor, Option.elim, pow_one, norm_inv] at h1
    have h2 := inv_strictAnti₀ hpos ht
    linarith
  | some c =>
    have h1 := (hr c (hb c rfl)).2 _ h0 (by simpa [meromorphic_factor] using exc_101)
    simp only [meromorphic_factor, Option.elim, pow_one, add_sub_cancel_left] at h1
    linarith

theorem exists_ramified_local_charts (pd : punctured_ball_power_parametrization) (hC : C.radial_contraction_condition) (b : Option ℂ) {r : ℝ} (hr : 0 < r)
    (hΔ : ∀ t ∈ meromorphic_domain 1 r, MvPolynomial.eval (fun _ => meromorphic_factor b 1 t) C.Δ ≠ 0) :
    ∃ (k : ℕ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X), (∀ i, 0 < e i ∧ ContinuousOn (σ i) (meromorphic_domain (e i) r) ∧
      ∀ s ∈ meromorphic_domain (e i) r, σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = meromorphic_factor b (e i) s) ∧
      ∀ x ∈ C.Ω, exists_torsion_scalar_translate b (C.p x 0) ∈ meromorphic_domain 1 r →
        ∃! z : Fin k × ℂ, z.2 ∈ meromorphic_domain (e z.1) r ∧ σ z.1 z.2 = x := by
  have hd : meromorphic_domain 1 r = ball 0 r \ {0} := by
    ext t
    simp [meromorphic_domain, and_comm]
  obtain ⟨k, e, σ, h1, h2⟩ := pd C.Ω (fun x => exists_torsion_scalar_translate b (C.p x 0)) r hr (covering_map_on_meromorphic_domain hC b hΔ)
    fun t _ => by
      refine Finite.of_finite_image ((hC.2.2.2 fun _ => meromorphic_factor b 1 t).subset ?_) Subtype.val_injective.injOn
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨x.2, ?_⟩
      rw [mem_preimage, mem_singleton_iff, ← directional_order_condition.constant_fin_one_eq_self (C.p x),
        (translate_eq_pow_iff_meromorphic_factor b 1 _ t).1 (hx.trans (pow_one t).symm)]
  refine ⟨k, e, fun i s => σ i s, fun i => ⟨(h1 i).1, continuous_subtype_val.comp_continuousOn (h1 i).2.1,
    fun s hs => ⟨(σ i s).2, (translate_eq_pow_iff_meromorphic_factor b _ _ s).1 ((h1 i).2.2 s hs)⟩⟩, fun x hx hc => ?_⟩
  simpa only [Subtype.ext_iff] using h2 ⟨x, hx⟩ (hd ▸ hc)

theorem boundary_chart_reindex {ι κ : Type} {β : ι → Option ℂ} {e : ι → ℕ} {σ : ι → ℂ → X} {r : ℝ}
    (h : C.boundary_chart_condition β e σ r) (ε : κ ≃ ι) : C.boundary_chart_condition (β ∘ ε) (e ∘ ε) (σ ∘ ε) r := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, h1, fun i => h2 (ε i), fun x hx hc => ?_⟩
  exact ((ε.prodCongr (Equiv.refl ℂ)).existsUnique_congr fun _ => Iff.rfl).2 (h3 x hx hc)

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.ContinuousMeasureMaps
