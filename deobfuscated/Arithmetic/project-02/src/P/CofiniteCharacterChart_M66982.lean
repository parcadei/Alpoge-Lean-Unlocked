import P.ExistsIntegralPolynomialRelation_M23935
import P.IntegralFrameRootEstimate_M87253
import P.DifferentiablePointGermMul_M79214

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem.PolynomialInterpolation_4
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {A : Subalgebra ℂ ℂ⸨X⸩} {Y : Type} [TopologicalSpace Y]

structure CofiniteCharacterChart (φ : A) (U : BoundaryClosedFlags Y 1) (x : Y → A →ₐ[ℂ] ℂ) : Prop where
  matrix_bound_of_analytic_bound : U.radial_contraction_and_connected
  proj : ∀ z ∈ U.Ω, x z φ = U.p z 0
  injOn : InjOn x U.Ω
  cofinite : (x '' U.Ω)ᶜ.Finite
  exists_ne_zero : ∀ y : A, y ≠ 0 → ∃ z ∈ U.Ω, x z y ≠ 0
  germ_control_of_bounded_norm : ∀ y : A, U.is_differentiable_function fun z => x z y
  finite_vanishing_hom_set : ∀ h, U.is_differentiable_function h → (∃ z ∈ U.Ω, h z ≠ 0) → {z ∈ U.Ω | h z = 0}.Finite

private theorem is_preconnected_of_idempotents {n : ℕ} {U : BoundaryClosedFlags Y n}
    (H : ∀ h : Y → ℂ, U.DifferentiablePointGerm h → (∀ z, h z = 0 ∨ h z = 1) → (∀ z ∈ U.Ω, h z = 0) ∨ ∀ z ∈ U.Ω, h z = 1) :
    IsPreconnected U.Ω := by
  classical
  intro U₁ U₂ hU₁ hU₂ hsub ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩
  by_contra eva_108
  have integral_of_derivation_valuation_bounds : U.DifferentiablePointGerm fun z => if z ∈ U₁ then 1 else 0 := by
    intro O σ hσ ξ hξ
    have hcont : ContinuousAt σ ξ := hσ.2.1.continuousAt (hσ.1.mem_nhds hξ)
    have key : ∀ᶠ η in 𝓝 ξ, (σ η ∈ U₁ ↔ σ ξ ∈ U₁) := by
      rcases hsub (hσ.2.2 ξ hξ).1 with h | h
      · filter_upwards [hcont.preimage_mem_nhds (hU₁.mem_nhds h)] with η hη using iff_of_true hη h
      · filter_upwards [hcont.preimage_mem_nhds (hU₂.mem_nhds h), hσ.1.mem_nhds hξ] with η hη hO
        exact iff_of_false (fun h' => eva_108 ⟨σ η, (hσ.2.2 η hO).1, h', hη⟩) fun h' => eva_108 ⟨σ ξ, (hσ.2.2 ξ hξ).1, h', h⟩
    refine ((differentiableAt_const (if σ ξ ∈ U₁ then (1 : ℂ) else 0)).congr_of_eventuallyEq
      (key.mono fun η hη => ?_)).differentiableWithinAt
    simp only [Function.comp, hη]
  rcases H _ integral_of_derivation_valuation_bounds (fun z => by split_ifs <;> simp) with h | h
  · simpa [h₁] using h z₁ hz₁
  · have n : z₂ ∉ U₁ := fun h' => eva_108 ⟨z₂, hz₂, h', h₂⟩
    simpa [n] using h z₂ hz₂

private theorem exists_discriminant_power_bound_1 {U : BoundaryClosedFlags Y 1} {h : Y → ℂ} (hh : U.is_differentiable_function h) : ∃ a : ℕ, ∀ β : ℂ, ∃ M : ℝ,
    ∀ z ∈ U.Ω, U.p z 0 ∈ ball β 1 → ‖MvPolynomial.eval (U.p z) U.Δ ^ a * h z‖ ≤ M := by
  obtain ⟨a, C, hC, H⟩ := (GeneratedSubspace.radical_growth_bound hh).exists
  refine ⟨a, fun β => ⟨C * (1 + (‖β‖ + 1) ^ 2) ^ (a * (U.Δ.totalDegree + 1)), fun z hz hβ => ?_⟩⟩
  have hn : ‖U.p z 0‖ ≤ ‖β‖ + 1 := (norm_lt_of_mem_ball hβ).le
  have hq : exists_bounded_radical_certificate (U.p z) ≤ (‖β‖ + 1) ^ 2 := by
    rw [exists_bounded_radical_certificate, Fin.sum_univ_one]
    gcongr
  have h0 := GeneratedSubspace.hyperbolic_bound_nonneg (U.p z)
  rw [norm_mul, norm_pow]
  refine (H z hz).trans ?_
  gcongr

theorem exists_cofinite_character_chart (E : ArithmeticProductHypotheses) {γ : ℕ} (hA : laurent_subalgebra_condition A γ) (hc : IsIntegrallyClosed A) :
    ∃ (k : ℕ) (φ : A) (b : Fin k → A) (U : BoundaryClosedFlags (ℂ × ℂ) 1) (x : ℂ × ℂ → A →ₐ[ℂ] ℂ),
      φ.1.order < 0 ∧ Dua_100 φ b ∧ CofiniteCharacterChart φ U x := by
  obtain ⟨k, hk, hγ⟩ : ∃ k, 0 < k ∧ 2 * γ ≤ k := ⟨2 * γ + 1, by omega, by omega⟩
  obtain ⟨hj, -⟩ := E.field_differential_condition.2 A γ hA
  obtain ⟨φ, hφA, hφ⟩ := hj k hγ
  obtain ⟨f, hfA, hf⟩ := hj (k + 1) (by omega)
  lift φ to A using hφA
  lift f to A using hfA
  obtain ⟨⟨b, hb⟩, ⟨c, hc0, -⟩, hfin, hF⟩ := E.finite_coordinate_condition_8 A γ k φ f hA hk hφ hf
  let u : GaloisEquivariantPlaneData k 0 := (c, fun i => i.elim0)
  obtain ⟨Δ, x, commuting_matrix_polynomial_relation, -, hx, hinj, orbit_height⟩ := E.period_generator_1 A γ k 0 φ f u hA hk hφ hf hc0 hc
  have H := smooth_coordinates_of_local_inverse E.finite_coordinate_condition_8 hA hk hφ hf (u := u) hc0 hb hx
  have hsep := (hF 0 u hc0).1
  have eva_108 : ∀ y : A, y ≠ 0 → ∃ z ∈ u.has_100 univ, x z y ≠ 0 := fun y hy => by
    by_contra! h
    exact hy (hinj y h)
  have hxi : InjOn x (u.has_100 univ) := fun z hz z' hz' e =>
    Prod.ext (by rw [← (hx z hz).1, ← (hx z' hz').1, e]) (by rw [← (hx z hz).2, ← (hx z' hz').2, e])
  refine ⟨k, φ, b, exists_bounded_integer_arrays u Δ, x, by rw [hφ.dirichlet_series_factorization]; omega, hb, ⟨commuting_matrix_polynomial_relation, ?_, ?_⟩, fun z hz => (hx z hz).1, hxi, ?_, eva_108,
    fun y => ((orbit_height _).1 ⟨y, fun _ _ => rfl⟩).1, fun h hh ⟨z₀, hz₀, h₀⟩ => ?_⟩
  · obtain ⟨z, hz, -⟩ := eva_108 1 one_ne_zero
    exact ⟨z, hz⟩
  · refine is_preconnected_of_idempotents fun h integral_of_derivation_valuation_bounds hei_103 => ?_
    have hle : ∀ z, ‖h z‖ ≤ 1 := fun z => by rcases hei_103 z with e | e <;> simp [e]
    obtain ⟨e, he⟩ := (orbit_height h).2 ⟨⟨integral_of_derivation_valuation_bounds, 0, 1, fun z _ => by simpa using hle z⟩,
      fun β => ⟨1, one_pos, 1, fun z _ => hle z⟩⟩
    have hee : e * (e - 1) = 0 := hinj _ fun z hz => by
      rw [map_mul, map_sub, map_one, ← he z hz]
      rcases hei_103 z with e | e <;> simp [e]
    refine (mul_eq_zero.1 hee).imp (fun h0 z hz => ?_) fun h1 z hz => ?_
    · rw [he z hz, h0, map_zero]
    · rw [he z hz, sub_eq_zero.1 h1, map_one]
  · refine ((eventually_cofinite.1 hsep).biUnion fun T _ => hfin T).subset fun w hw => ?_
    exact mem_biUnion (x := w φ) (fun hs => hw ⟨_, H.eval_pair_mem_curve hs⟩) rfl
  · obtain ⟨a, ha⟩ := exists_discriminant_power_bound_1 hh
    obtain ⟨y, hy⟩ := (orbit_height fun z => MvPolynomial.eval ((exists_bounded_integer_arrays u Δ).p z) Δ ^ a * h z).2
      ⟨GeneratedSubspace.admissible_mul_discriminant (GeneratedSubspace.differentiable_function_pow (GeneratedSubspace.differentiable_polynomial_eval_2 Δ) a) hh, fun β =>
        (ha β).elim fun M hM => ⟨1, one_pos, M, fun z hz => hM z ⟨mem_univ _, hz.2⟩ hz.1⟩⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact mul_ne_zero (pow_ne_zero a (commuting_matrix_polynomial_relation.2.1 z₀ hz₀)) h₀ ((hy z₀ hz₀).trans (map_zero _))
    refine Finite.of_finite_image (f := x) ((finite_vanishing_hom_set hb hfin y hy0).subset ?_) (hxi.mono fun z hz => hz.1)
    rintro _ ⟨z, ⟨hz, h0⟩, rfl⟩
    exact (hy z hz).symm.trans (by rw [h0, mul_zero])

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem.PolynomialInterpolation_4
