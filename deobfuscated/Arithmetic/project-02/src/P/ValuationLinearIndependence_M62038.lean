import P.DisjointAverageNormDistBounds_M26994
import P.ExistsFiniteFiberOffExceptionalSet_M85140
import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.SubmoduleSystem

open Module uniform_ideal_estimate
open scoped Classical NNReal

theorem valuation_linear_independence_3 : global_independence_criterion := by
  intro GradedFractionGenerators exists_valuation_comparison_family de finite_maximal_orbit_subsets padic_value_prime_zpow ga hb hl L Ω F _ _ _ _ _ _ t ht hg C n hn
  have n0 : n ≥ 0 := by omega
  obtain ⟨r, e, he, li, inv, -⟩ := de L Ω F t ht hg C (C.X.R n 0) (GradedFractionGenerators.has_100.field_algebra_condition_18 _ _ _) fun γ =>
    (exists_valuation_comparison_family Ω F C.X ⟨C.ρ γ, γ.toRingEquiv, C.map_aeval_eq_aeval_map_of_compatible γ⟩ (C.fix γ)).2.1 n
  have em : ∀ j, e j ∈ C.X.R n 0 := fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩
  have lo := hl L Ω F t ht hg C n n0
  have mv : ∀ (γ : Ω ≃ₐ[C.N.1] Ω) (a : Fin r → Ω), C.ρ γ (∑ i, a i • e i) = ∑ i, γ (a i) • e i := fun γ a => by
    simp only [map_sum, Algebra.smul_def, map_mul, C.map_aeval_eq_aeval_map_of_compatible, inv]
  have definable_coordinate_bounds := fun γ b b' h (a : Fin r → Ω) => mv γ a ▸ (lo b _ (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (a j) (em j))).2.2.1 γ b' h
  have r1 : is_adapted_family C.N (C.ν n) e := fun γ b b' h a => (definable_coordinate_bounds γ b b' h a).1
  have r2 : is_adapted_family C.N (C.hat n) e := fun γ b b' h a => (definable_coordinate_bounds γ b b' h a).2
  have al := finite_maximal_orbit_subsets L Ω F t ht hg C n n0 r e li em
  refine ⟨⟨fun b => (padic_value_prime_zpow L Ω F t ht hg C b n n0).1, C.N, r, e, he, r1, al⟩, ⟨fun b => ?_, C.N, r, e, he, r2,
    al.imp fun a h => ⟨h.1, fun b hb => ga Ω F b.1 _ r e li
      (fun j => ⟨em j, (inv · j), ((unit_norm_and_coeff_le (h.2 b hb)).1 j).le⟩) fun q hq => ?_⟩⟩, ⟨r, e, he, li, inv, r1, r2⟩,
    fun b q hq => ⟨(lo b q hq).1, (lo b q hq).2.1⟩, fun n' hn' b q hq q' hq' =>
      ⟨((padic_value_prime_zpow L Ω F t ht hg C b n n0).2 n' (by omega) q hq q' hq').2, (lo b q hq).2.2.2 n' (by omega) q' hq'⟩⟩
  · obtain ⟨r', e', h1, -, -, h2, -⟩ := hb L Ω F t ht hg C b n n0
    exact ⟨r', e', h1, h2⟩
  · obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (he.ge hq.1)
    exact ⟨x, fun j => ((unit_norm_and_coeff_le (h.2 b hb)).2 x j).trans hq.2.2, rfl⟩

end w_arith.IntermediateFieldIndependence_2.SubmoduleSystem
