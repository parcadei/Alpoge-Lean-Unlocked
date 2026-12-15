import P.IsolatedBoundaryChart_M70645

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

open ContinuousMeasureMaps

private theorem separated_boundary_points {Δ : MvPolynomial (Fin 1) ℂ} {r : ℝ}
    (hr : ∀ b : ℂ, MvPolynomial.eval (fun _ => b) Δ = 0 → ‖b‖ + r < r⁻¹ ∧
      ∀ b' : ℂ, MvPolynomial.eval (fun _ => b') Δ = 0 → b' ≠ b → 2 * r < ‖b' - b‖)
    {b b' : Option ℂ} (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) Δ = 0)
    (hb' : ∀ c, b' = some c → MvPolynomial.eval (fun _ => c) Δ = 0) {z : ℂ} (h : exists_torsion_scalar_translate b z ∈ meromorphic_domain 1 r)
    (h' : exists_torsion_scalar_translate b' z ∈ meromorphic_domain 1 r) : b = b' := by
  have key : ∀ c, MvPolynomial.eval (fun _ => c) Δ = 0 → exists_torsion_scalar_translate none z ∈ meromorphic_domain 1 r →
      exists_torsion_scalar_translate (some c) z ∉ meromorphic_domain 1 r := fun c hc h₁ h₂ => by
    have hz : 0 < ‖z‖ := norm_pos_iff.2 fun e => h₁.1 (by simp [exists_torsion_scalar_translate, e])
    have h₃ : ‖z‖⁻¹ < r := by simpa [exists_torsion_scalar_translate] using h₁.2
    have h₄ : ‖z - c‖ < r := by simpa [exists_torsion_scalar_translate] using h₂.2
    linarith [inv_lt_of_inv_lt₀ hz h₃, norm_sub_norm_le z c, (hr c hc).1]
  cases b with
  | none =>
    cases b' with
    | none => rfl
    | some c' => exact absurd h' (key c' (hb' c' rfl) h)
  | some c =>
    cases b' with
    | none => exact absurd h (key c (hb c rfl) h')
    | some c' =>
      by_contra eva_108
      have h₁ : ‖z - c‖ < r := by simpa [exists_torsion_scalar_translate] using h.2
      have h₂ : ‖z - c'‖ < r := by simpa [exists_torsion_scalar_translate] using h'.2
      have h₃ := (hr c (hb c rfl)).2 c' (hb' c' rfl) fun e => eva_108 (e ▸ rfl)
      have h₄ : c' - c = z - c - (z - c') := by ring
      linarith [norm_sub_le (z - c) (z - c'), h₄ ▸ h₃]

theorem polynomial_measure_differentiation : analytic_coordinate_condition_12 := by
  intro pd X _ C hC
  have int_109 := directional_order_condition.finite_univariate_zero_set hC.1
  obtain ⟨r, hr, hsep⟩ := exists_scale_and_small_parameter int_109
  let B : Set (Option ℂ) := {b | ∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0}
  have hB : B.Finite := ((int_109.image some).insert none).subset fun b hb => by
    cases b with
    | none => exact mem_insert _ _
    | some c => exact mem_insert_of_mem _ ⟨c, hb c rfl, rfl⟩
  have := hB.to_subtype
  choose k e σ he hx using fun b : B =>
    exists_ramified_local_charts pd hC b.1 hr fun t ht => isolated_boundary_chart hsep b.2 ht
  have h : C.boundary_chart_condition (fun i : Σ b, Fin (k b) => i.1.1) (fun i => e i.1 i.2) (fun i => σ i.1 i.2) r := by
    refine ⟨hr, hsep, fun i => ⟨(he i.1 i.2).1, i.1.2, (he i.1 i.2).2⟩, fun x h_mem_1366 h_loc_19040 => ?_⟩
    have hΔ : MvPolynomial.eval (fun _ => C.p x 0) C.Δ ≠ 0 := by
      rw [directional_order_condition.constant_fin_one_eq_self]
      exact hC.2.1 x h_mem_1366
    obtain ⟨b, hb⟩ : ∃ b : B, exists_torsion_scalar_translate b.1 (C.p x 0) ∈ meromorphic_domain 1 r := by
      rcases h_loc_19040 with hz | ⟨c, hc, hz⟩
      · have hpos := (inv_pos.2 hr).trans hz
        refine ⟨⟨none, fun _ h => absurd h (by simp)⟩, inv_ne_zero (norm_pos_iff.1 hpos), ?_⟩
        simpa [exists_torsion_scalar_translate] using inv_lt_of_inv_lt₀ hr hz
      · refine ⟨⟨some c, fun _ h => Option.some.inj h ▸ hc⟩, sub_ne_zero.2 fun h => hΔ (h ▸ hc), ?_⟩
        simpa [exists_torsion_scalar_translate] using hz
    obtain ⟨z, hz, huniq⟩ := hx b x h_mem_1366 hb
    refine ⟨(⟨b, z.1⟩, z.2), hz, ?_⟩
    rintro ⟨⟨b', i⟩, s⟩ ⟨hs, hsx⟩
    have hb' : exists_torsion_scalar_translate b'.1 (C.p x 0) ∈ meromorphic_domain 1 r := by
      rw [(translate_eq_pow_iff_meromorphic_factor b'.1 (e b' i) _ s).2 (hsx ▸ ((he b' i).2.2 s hs).2)]
      exact ⟨pow_ne_zero _ hs.1, by simpa using hs.2⟩
    obtain rfl : b' = b := Subtype.ext (separated_boundary_points hsep b'.2 b.2 hb' hb)
    rw [← huniq (i, s) ⟨hs, hsx⟩]
  exact ⟨_, _, _, _, r, boundary_chart_reindex h (Finite.equivFin _).symm⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
