import P.ExistsLocalChartCoefficients_M40827
import P.DifferentialMembershipIff_M30732
noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open Module NumberField KaehlerDifferential SmoothCurve_1
open Scheme (EquivariantDomainMap)
open scoped ENNReal NNReal
namespace scheme_valuation_condition_2
theorem linear_independent_smul_generator {E K V : Type} [Field E] [Field K] [Algebra E K] [AddCommGroup V] [Module K V] [Module E V]
    [IsScalarTower E K V] {ω : V} (hω : Function.Bijective fun φ : K => φ • ω) {S : Submodule E V} {n : ℕ}
    {s : Fin n → K} (hs : LinearIndependent E s) (h : ∀ φ : K, φ • ω ∈ S ↔ φ ∈ Submodule.span E (.range s)) :
    finrank E S = n := by
  let Φ : K ≃ₗ[E] V := .ofBijective ((LinearMap.toSpanSingleton K V ω).restrictScalars E) hω
  have e : S = (Submodule.span E (.range s)).map (Φ : K →ₗ[E] V) := by
    rw [← Submodule.map_comap_eq_of_surjective (f := (Φ : K →ₗ[E] V)) Φ.surjective S]
    exact congrArg _ (Submodule.ext h)
  rw [e, Φ.finrank_map_eq, finrank_span_eq_card hs, Fintype.card_fin]
end scheme_valuation_condition_2
open scheme_valuation_condition_2
theorem scheme_valuation_condition_2 : local_valuation_condition_27 := by
  intro k E _ _ C hg
  have hK := (k.differential_membership_iff E C).1
  obtain ⟨t, ht, hfd⟩ := hK.1
  obtain ⟨d, d1, -, hp, hf, -⟩ := Scheme.absolute_value_bound_condition_holds_1 k.toAri_101 E C t ht
  obtain ⟨hex, hb⟩ := valuation_on_intermediate_field.exists_local_chart_coefficients k hK d1
  obtain ⟨g, s, hs⟩ := hex 1
  obtain rfl : C.prime_matrix_condition_of_siegel_geometry = g := linear_independent_smul_generator ((k.valuation_growth_of_transcendental E C.field hK.1).2.2 t ⟨ht, inferInstance⟩) hs.1
    fun φ => (hf φ).trans (hs.2 φ)
  refine ⟨linear_independent_smul_generator (valuation_of_absolute_value.bijective_smul_differential_pow C k ht 1) hs.1 fun φ => (hp 1 φ).trans (hs.2 φ), fun m hm => ?_⟩
  obtain ⟨e, he⟩ := hb _ s hs hg m hm
  exact linear_independent_smul_generator (valuation_of_absolute_value.bijective_smul_differential_pow C k ht m) he.1 fun φ => (hp m φ).trans (he.2 φ)
end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
