module

public import P.ScalarFiberConditions_M61046
public import P.LieWordBoundOfInjectiveSumElim_M28524
import P.ReduceLieEquation_M12329
import P.ExistsValuationComparisonFamily_M93186

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration.PrimeMeasureEstimates_4
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

namespace PrimeMultiplicity

variable {p : ℕ} [Fact p.Prime] [NeZero p] {m r : ℕ} (ι : ℕ ↪ ℕ)

theorem residue_family_compatibility : siegel_uniformization_1 fun ω (α : Fin (r + 1)) => derivation_minor_term (p := p) (m := m) ι r α ω := by
  have h := uniformization_of_basis_images (ι := ι) (1 : fib_100 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) ω) =
      fun ω α => derivation_minor_term (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [derivation_minor_term]
    rw [PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation]
  rwa [e] at h

end PrimeMultiplicity

open PrimeMultiplicity

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ) {ξ : local_measure_index W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem exists_base_coordinates_of_galois_stable_line (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) (hc : coefficient_level_condition (m + 1) c)
    {η : scalar_extension_condition_1 p W.M} (hη : ScalarFiberConditions S ι hφ (X := X) (U := U) ξ c η) :
    ∀ s, bou_100 (fun (ω : characteristic_locus) (α : Fin (r + 1)) => derivation_minor_term (p := p) (m := m) ι r α ω) (η.exi_113 s) := by
  intro s g hg
  have hunif := residue_family_compatibility (p := p) (m := m) (r := r) ι
  set η' := TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) η with complex_coordinates
  have hlo_133 : ∀ t, η'.exi_113 t = g • η.exi_113 t := fun t => by
    rw [complex_coordinates, TranscendentalParameter.hom_apply_fiber]
    rfl
  have key : ∀ u : padic_matrix_set_transform p, u ≠ 0 → u ≠ 1 →
      η'.exi_113 (u : OnePoint (padic_matrix_set_transform p)) = η.exi_113 (u : OnePoint (padic_matrix_set_transform p)) := by
    intro u h0 h1
    rw [hlo_133]
    have e1 := hη.fib (Units.mk0 u h0) h1
    simp only [Units.val_mk0] at e1
    rw [e1]
    exact scalar_step_bounded_parameter S (Z := derivation_minor_term (p := p) (m := m) ι r) hU hUI ok hξ hc hunif _ g hg
  haveI : Infinite (OnePoint (padic_matrix_set_transform p)) := Infinite.of_injective _ OnePoint.coe_injective
  have exi_115 : ∀ᶠ t in Filter.cofinite, η'.exi_113 t = η.exi_113 t := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)),
      ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))} : Set (OnePoint (padic_matrix_set_transform p)))).subset ?_
    intro t ht
    induction t using OnePoint.rec with
    | infty => simp
    | coe u =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1⟩ := hmem
      exact ht (key u (fun h => n0 (by rw [h])) (fun h => n1 (by rw [h])))
  have h_loc_5274 : matrix_family_bilinear_form η' η = matrix_family_bilinear_form η' η' :=
    tendsto_nhds_unique (TranscendentalParameter.tendsto_specialized_pairing (ξ := η') (η := η))
      ((TranscendentalParameter.tendsto_specialized_pairing (ξ := η') (η := η')).congr' (exi_115.mono fun t ht => by
        show matrix_family_bilinear_form (η'.exi_113 t) (η'.exi_113 t) = matrix_family_bilinear_form (η'.exi_113 t) (η.exi_113 t)
        rw [ht]))
  have h_loc_5346 : matrix_family_bilinear_form η' η = matrix_family_bilinear_form η η :=
    tendsto_nhds_unique (TranscendentalParameter.tendsto_specialized_pairing (ξ := η') (η := η))
      ((TranscendentalParameter.tendsto_specialized_pairing (ξ := η) (η := η)).congr' (exi_115.mono fun t ht => by
        show matrix_family_bilinear_form (η.exi_113 t) (η.exi_113 t) = matrix_family_bilinear_form (η'.exi_113 t) (η.exi_113 t)
        rw [ht]))
  have hd : dist η' η ^ 2 = 0 := by
    rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq]
    linarith
  have h0 : dist η' η = 0 := (pow_eq_zero_iff two_ne_zero).1 hd
  have hs := TranscendentalParameter.controlled_differential_dist_le (ξ := η') (η := η) (s := s)
  rw [h0] at hs
  rw [← hlo_133]
  exact dist_le_zero.1 hs

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration.PrimeMeasureEstimates_4
