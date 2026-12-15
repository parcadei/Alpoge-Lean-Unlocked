import P.ExistsIntegralPolynomialRelation_M22223
import P.HomogeneousMemSpanOfDegreeGt_M52822
import P.ExistsIntegralTraceDenominator_M09985
import P.CurveIntegralityCorollary_M06321
import P.DerivationsOfTranscendenceBasis_M12838
import P.AdjoinInvEqAdjoin_M35897
import P.IntegralBasisComparison_M80944
import P.CurveLinearIndependence_M47392
import P.ExistsHomogeneousSubstitution_M95344
import P.ResidueCongrMul_M50845
import P.ExistsRingModelOfGaloisRatFunc_M01538
import P.ContDiffClmApplyOfContDiff_M17814
import P.CurveAbsoluteValueBound_M23113

noncomputable section

namespace w_arith.ArithmeticExtensions_1

open Polynomial IntermediateField Module V V.EffectiveForm_1 Corollaries_1.Curves_1

theorem valuation_geometry_estimate : BaseValGeom.fueter_polya_condition :=
  have h := riemann_roch_dimension curve_absolute_value_compatibility curve_integrality_corollary (tower_pairing_reduction_holds curve_integrality_corollary)
  BaseValGeom.dedekind_valuation_property h.2 fun k K _ _ _ _ f t y hf hd ⟨h1, h2, h3, h4⟩ => by
    have hn : (X ^ 2 - C f : k[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
    exact (h.1 k K f t y hf hd ⟨h1, h2, by simp [h3], by omega, by rw [hn, h4]⟩).2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem curve_polynomial_of_transcendental [CharZero k] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    [Algebra k L] (h : IsCurveFunctionField k K) {ι : Type} [Fintype ι] (x : ι → K) (i₀ : ι) (hx : Transcendental k (x i₀))
    (ρ : MvPolynomial ι ℤ) (hρ : MvPolynomial.aeval x ρ ≠ 0) (fin : ∀ (F : Type) [Field F] [NumberField F],
      {z : ι → F | Specialises_1 x z ∧ MvPolynomial.aeval z ρ ≠ 0}.Finite) : 2 ≤ prime_matrix_condition_of_siegel_geometry k K := by
  by_contra! lt
  obtain ⟨𝓑, hB, -⟩ := curve_absolute_value_compatibility k K h _ hx
  have := BaseValGeom.dedekind_valuation_property.finite_dimensional_over_transcendental_1 h _ hx
  have : CharZero k⟮x i₀⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨u, hu⟩ := Field.exists_primitive_element k⟮x i₀⟯ K
  have int : IsIntegral k⟮x i₀⟯ u := Algebra.IsIntegral.isIntegral u
  obtain ⟨G, -, deg, root⟩ := level_bound_of_free_family hx int
  have hG : IntegralProjectiveFamily G (x i₀) u := ⟨hx, by rw [← adjoin_simple_adjoin_simple, hu, restrictScalars_top], root,
    deg ▸ minpoly.natDegree_pos int, by rw [deg, ← adjoin.finrank int, hu, finrank_top']⟩
  obtain ⟨E, _, _, _, _, emb, hE, adj, lin, aev_100⟩ := curve_linear_independence k K L h
  obtain ⟨D, D₁, D₂⟩ := aev_100 0 𝓑.D
  have hGE := IntermediateAdjoin.derivation_ext_of_adjoin_eq_top_1 emb lin hE adj D (fun c => by rw [D₁]; simp) 𝓑.D D₂ (hB ▸ 𝓑.derivation_eq) hG
  obtain ⟨Γ, hΓ⟩ := tower_pairing_criterion.curve_absolute_value_bound (absolute_value_valuation_compatible_1 curve_absolute_value_compatibility curve_integrality_corollary) (tower_pairing_reduction_holds curve_integrality_corollary) exists_ring_model_of_galois_rat_func
    tower_pairing_criterion.con_101 k K G _ u h hG
  let z : FieldValuedPoint k L := ⟨⊤, (algebraMap k L).comp (⊤ : Subring k).subtype⟩
  have eq : prime_matrix_condition_of_siegel_geometry L E = prime_matrix_condition_of_siegel_geometry k K := hΓ L z ⟨fun _ _ => Subring.mem_top _, fun _ => Subring.mem_top _⟩ E _ _
    (by rw [IntermediateAdjoin.spec_eq_map_of_constants z fun c => by simp [FieldValuedPoint.val, z]]; exact hGE)
  have val : ∀ H : MvPolynomial ι ℤ, MvPolynomial.aeval (fun i => emb (x i)) H = emb (MvPolynomial.aeval x H) :=
    fun H => (MvPolynomial.comp_aeval_apply x emb.toRingHom.toIntAlgHom H).symm
  obtain ⟨F, hF, inf⟩ := homogeneous_mem_span_of_degree_gt (valuation_geometry_estimate L E hE (show prime_matrix_condition_of_siegel_geometry L E ≤ 1 by omega) (curve_function_field_points_nonempty hE))
    (fun i => emb (x i)) i₀ hGE.transcendental ρ (by rw [val]; simpa using hρ)
  have : NumberField F := @NumberField.mk F _ _ hF
  exact inf ((fin F).subset fun z hz => ⟨fun H hH => hz.1 H (by rw [val, hH, map_zero]), hz.2⟩)

theorem archimedean_log_sum_le : archimedean_log_sum_bound := by
  intro k K _ _ _ _ _ ι _ x i ρ hC ht hρ fin
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure k) := Algebra.IsAlgebraic.trans ℚ k _
  obtain ⟨𝓑, hB, -⟩ := curve_absolute_value_compatibility k K hC _ ht
  obtain ⟨s₁, s₂, h⟩ := prime_sum_measure_criterion_1.ideal_membership_of_rank_reindex (tower_pairing_reduction_holds curve_integrality_corollary) 𝓑
    (curve_polynomial_of_transcendental (AlgebraicClosure k) hC x i ht ρ hρ fin)
  rw [← hB]
  exact ⟨𝓑.D, s₁, s₂, 𝓑.derivation_eq, h⟩

end w_arith.ArithmeticExtensions_1
