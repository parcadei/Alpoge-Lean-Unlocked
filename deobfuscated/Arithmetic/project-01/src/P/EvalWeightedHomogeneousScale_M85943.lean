import P.ReductionAndAtlasHypotheses_M18148
import P.IsIntegralOfPrimeLocalTests_M68066
import P.TendstoOfFlatValuationTransfer_M69144

set_option autoImplicit false
open MvPolynomial SmoothHypersurfaces_1
namespace ProjectiveVarieties_1

theorem h_arg_1201.eval_weighted_homogeneous_scale {σ : ValuativeRankOneBounds} {k A J' : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {p j : ℕ} (ϑ : indexed_valuation_space σ J')
    (δ : Fin p → Derivation k A A) (G' : J' → is_polynomial_map σ.N' A) (P : CompatibleCoordinateModel σ A) (φ : A →ₐ[k] ℂ) (v : Fin j → Fin p → ℂ) (c : ℂ) :
    ‖coordinate_condition_iterate ϑ δ G' P φ fun i => c • v i‖ = ‖c‖ ^ j * ‖coordinate_condition_iterate ϑ δ G' P φ v‖ := by
  have e : ∀ w, differentiable_on_fderiv_apply δ G' φ (c • w) = c • differentiable_on_fderiv_apply δ G' φ w := fun w => by
    simp only [differentiable_on_fderiv_apply, Finset.smul_sum, Pi.smul_apply, smul_assoc]
  simp only [coordinate_condition_iterate, e]
  rw [MultilinearMap.map_smul_univ _ fun _ => c, Finset.prod_const, Finset.card_fin, norm_smul, norm_pow]

theorem finite_index_of_arithmetic_and_valuation : ReductionAndAtlasHypotheses → chart_number_field_extension_condition → extend_family_off_zero_locus → separated_basis_arithmetic_scheme_condition → valuation_integrality_condition_7 := by
  intro o matrix_transform_bound_mono_1 sl co s N n d u u' e
  obtain ⟨B₂, e₂, exi_122, ha⟩ := e.arch
  obtain ⟨ε, -, hε⟩ := (o.exists_ratio_generators s N d).1
  refine ⟨u + e₂ * u', ?_⟩
  intro k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ N' d' r q e' l S J' _ θ ϑ ν F G' P g st mu pro_100
  obtain ⟨B₁, hl⟩ := st.iter.link
  obtain ⟨B₀, c₀, vector_submodule_of_matrix, hs⟩ := matrix_transform_bound_mono_1 k E p m A τ δ₀ δ y hb hr hδ
  refine ⟨B₁ * B₂ ^ u', fun φ t j v R ρ maximal_valuation_difference family_projection_1 hc => ?_⟩
  have local_pair_relation : 1 ≤ 1 + ∑ i, ‖φ (y i)‖ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨Φ, sh, e0, -⟩ := hs φ _ local_pair_relation fun i => (Finset.single_le_sum (f := fun i => ‖φ (y i)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have mem : (fun i => φ (τ i)) ∈ Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ :=
    Metric.mem_ball_self (by positivity)
  generalize Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ = U at sh mem
  clear local_pair_relation
  generalize (fun i => φ (τ i)) = w at e0 mem
  subst e0
  have aev_100 := (sl k E p m A τ δ₀ δ y hb hr hδ U Φ sh).1 w mem
  obtain ⟨c1, c2⟩ := co p k A (PairedCoordinateIndices s N d) J' U Φ sh.1 sh.2.1
  obtain ⟨-, f1, f2⟩ := c1 N n d 0 0 _ pro_100
  have map_ring_bifiltration_exp_mul_exp := ((co p k A J' J' U Φ sh.1 sh.2.1).1 N' (r * n) d' 0 0 G' st.top).2.2
  have embed_doubled_index : ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), valuation_le_aeval_pow ϑ (fun w => eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) G') (fun w => P.eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ)) w v =
      coordinate_condition_iterate ϑ δ G' P (Φ w) v := fun j v => congrArg _ (_root_.funext fun i => map_ring_bifiltration_exp_mul_exp p δ (v i) w (v i) fun x => aev_100 x _)
  have mu' := ((o.matrix_action_on_polynomial s N A F).2.2.2.1 d mu).1 g.val
  have cn := fun y => lie_trace_nondegeneracy.common_zero_iff_of_span_eq (Φ y : A →+* ℂ) g (((o.exists_ratio_generators s N d).2 A F mu).2.1 g)
  generalize matrix_action_on_polynomial g.val F = F' at *
  have linear_independence_eq := (o.matrix_action_on_polynomial s N A F').2.2.2.2.2.1 ℂ (Φ w : A →+* ℂ)
  have eg : eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) (exists_ratio_generators d F') = exists_ratio_generators d (map (Φ w : A →+* ℂ) F') :=
    _root_.funext fun j => MvPolynomial.ext _ _ fun α => by simp [eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map, hε]
  have cf : ∀ (v : Fin p → ℂ) j α, (differentiable_on_fderiv_apply δ (exists_ratio_generators d F') (Φ w) v j).coeff α = ∑ i, v i * Φ w (δ i (F'.coeff (ε j α))) :=
    fun v j α => by simp [differentiable_on_fderiv_apply, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_sum, coeff_map, hε, fun i G => ((o.subst N A G).2.2.2.2.2.2.2.2.2 k (δ i)).1]
  have p0 : 0 < B₂ * R ^ e₂ := by positivity
  have h_loc_9012 : ‖((ρ⁻¹ : ℝ) : ℂ)‖ = ρ⁻¹ := Complex.norm_of_nonneg (inv_pos.2 family_projection_1).le
  have h := hl p U _ _ _ (c2 _ _ G' P st.base st.top st.patch) _ (fun y => g.val.map (Φ y : A →+* ℂ)) f1
    (fun i j => sh.2.1 (g.val i j)) (fun y _ => ⟨lie_trace_nondegeneracy.det_eq_vandermonde_sum _ g, cn y⟩) w mem j (fun i => ((ρ⁻¹ : ℝ) : ℂ) • v i) R
    (‖Φ w (coefficient_eval_hom F' (e.φ t))‖ / (B₂ * R ^ e₂)) maximal_valuation_difference (by positivity) (fun b α => ⟨by
      rw [eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map, hε]
      exact (hc _).1, fun i => by
      refine (congrArg (fun G : PairedCoordinateIndices s N d → GeneratedDegreeBound N => ‖(G b).coeff α‖) (f2 p δ _ w _ fun x => aev_100 x _)).trans_le ?_
      simp only [cf, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, norm_mul, h_loc_9012]
      exact (inv_mul_le_one₀ family_projection_1).2 ((hc _).2 i)⟩) fun x hx x1 => by
      simp only [eg] at hx ⊢
      obtain ⟨ι, κ, h⟩ := ha t _ R (linear_independence_eq.2.2.2.2 d mu') maximal_valuation_difference (fun α => by rw [coeff_map]; exact (hc α).1) x hx x1
      rw [linear_independence_eq.2.2.2.1] at h
      exact ⟨ι, κ, (div_le_iff₀' p0).2 h⟩
  rw [embed_doubled_index, embed_doubled_index, h_arg_1201.eval_weighted_homogeneous_scale, h_loc_9012] at h
  refine (NumberFieldValuationRings.matrix_relation_of_modular_compatibility p0 family_projection_1 h).trans (le_of_eq ?_)
  congr 2
  ring

end ProjectiveVarieties_1
