module
public import P.ToProperIntegralVariety_M25134
public import P.ExistsAnalyticInverseAdd_M62924

noncomputable section

namespace w_arith.MonotoneChainCompleteness.has_smooth_model
open AlgebraicGeometry w_arith.V.SchemeSetting_1 ProperIntegralVariety Cardinal

variable {k : Type} [Field k] (V : ProperIntegralSchemeData k)

private def ratio_subalgebra (x : V.X) : Fin (V.M + 1) := (V.exists_chart_mem x).choose

private theorem mem_ratio_chart (x : V.X) : x ∈ (V.exists_chart_for_parameter_fiber (ratio_subalgebra V x)).1 :=
  (V.exists_chart_mem x).choose_spec

private theorem is_unit_at_chart_overlap {x : V.X} {a b : Fin (V.M + 1)} (ha : x ∈ (V.exists_chart_for_parameter_fiber a).1)
    (hb : x ∈ (V.exists_chart_for_parameter_fiber b).1) :
    ProperIntegralVariety.is_unit_at (V := to_proper_integral_variety V) x (V.coord a / V.coord b) := by
  refine ⟨div_ne_zero (V.diagonal_generator_ne_zero_1 a) (V.diagonal_generator_ne_zero_1 b), (V.mem_chart_iff_exists_polynomial b x).1 hb a, ?_⟩
  rw [inv_div]
  exact (V.mem_chart_iff_exists_polynomial a x).1 ha b

private def associated_cartier_divisor : (to_proper_integral_variety V).CartierDivisor where
  eqn x := V.coord 0 / V.coord (ratio_subalgebra V x)
  locally x := ⟨(V.exists_chart_for_parameter_fiber (ratio_subalgebra V x)).1, mem_ratio_chart V x, fun y hy => by
    rw [div_div_div_cancel_left' _ _ (V.diagonal_generator_ne_zero_1 0)]
    exact is_unit_at_chart_overlap V (mem_ratio_chart V y) hy⟩

private theorem associated_cartier_divisor_condition : cartier_divisor_condition V (associated_cartier_divisor V) := by
  intro b x hx
  change ProperIntegralVariety.is_unit_at (V := to_proper_integral_variety V) x
    (V.coord 0 / V.coord b / (V.coord 0 / V.coord (ratio_subalgebra V x)))
  rw [div_div_div_cancel_left' _ _ (V.diagonal_generator_ne_zero_1 0)]
  exact is_unit_at_chart_overlap V (mem_ratio_chart V x) hx

private theorem coordinate_ratio_weighted_frame (i : Fin (V.M + 1)) :
    (associated_cartier_divisor V).Wei_100 1 (V.coord i / V.coord 0) := by
  intro x
  change formal_series_relation x (V.coord i / V.coord 0 * (V.coord 0 / V.coord (ratio_subalgebra V x)) ^ 1)
  rw [pow_one, div_mul_div_cancel₀ (V.diagonal_generator_ne_zero_1 0)]
  exact (V.mem_chart_iff_exists_polynomial _ x).1 (mem_ratio_chart V x) i

private theorem generic_point_mem_initial_chart : genericPoint V.X ∈ (V.exists_chart_for_parameter_fiber 0).1 :=
  (V.mem_chart_iff_exists_polynomial 0 _).2 fun _ => formal_relation_generic_point _

private theorem is_algebraic_over_adjoin_transcendence_basis (hS : function_field_fraction_of_stalk) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun i => V.coord i / V.coord 0)) V.K := by
  refine ⟨fun f => ?_⟩
  obtain ⟨a, b, hab, hb, hba⟩ := hS k (to_proper_integral_variety V) (V.exists_chart_for_parameter_fiber 0) (genericPoint V.X) f
    (generic_point_mem_initial_chart V) (formal_relation_generic_point f)
  have ha' := (V.chart_relation_iff 0 a).1 fun y hy => (hab y hy).1
  have hb' := (V.chart_relation_iff 0 b).1 fun y hy => (hab y hy).2
  refine ⟨Polynomial.C ⟨b, hb'⟩ * Polynomial.X - Polynomial.C ⟨a, ha'⟩, fun h => hb.1 ?_, ?_⟩
  · have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    simpa using congrArg Subtype.val h1
  · simp [hba]

private theorem point_coordinate_extension_bound [NumberField k] (hS : function_field_fraction_of_stalk)
    (hA : number_field_valuation_hypothesis_5) : ∃ τ : Fin V.dim → V.K, AlgebraicIndependent k τ ∧
      ∀ l, ∃ i, τ l = V.coord i / V.coord 0 := by
  have := is_algebraic_over_adjoin_transcendence_basis V hS
  have : FaithfulSMul k V.K :=
    (faithfulSMul_iff_algebraMap_injective k V.K).2 (algebraMap k V.K).injective
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := exists_isTranscendenceBasis_subset (R := k)
    (Set.range fun i => V.coord i / V.coord 0)
  obtain ⟨q, s, 𝒜, -, -⟩ := hA k (to_proper_integral_variety V) Empty Empty.elim
  have hτ : AlgebraicIndependent k (𝒜.t 0 ∘ 𝒜.base) := 𝒜.independent.extendScalars k
  have hle : #(Fin V.dim) ≤ #t := hτ.cardinalMk_le_trdeg.trans_eq ht.cardinalMk_eq_trdeg.symm
  obtain ⟨e⟩ := Cardinal.le_def _ _ |>.1 hle
  refine ⟨fun l => (e l : V.K), ht.1.comp e e.injective, fun l => ?_⟩
  obtain ⟨i, hi⟩ := polynomial_criterion_of_level_bounds (e l).2
  exact ⟨i, hi.symm⟩

private theorem exists_section_associated_cartier_divisor [NumberField k] (hS : function_field_fraction_of_stalk) (hA : number_field_valuation_hypothesis_5) :
    ∃ σ, (associated_cartier_divisor V).divisor_coordinate_condition 1 σ := by
  obtain ⟨τ, hτ, h_mem_2368⟩ := point_coordinate_extension_bound V hS hA
  refine ⟨Fin.cons (1 : V.K) τ, one_pos, by simp, fun l => ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) l
    · have h := coordinate_ratio_weighted_frame V 0
      rwa [div_self (V.diagonal_generator_ne_zero_1 0)] at h
    · obtain ⟨i, hi⟩ := h_mem_2368 j
      simpa [hi] using coordinate_ratio_weighted_frame V i
  · convert hτ using 1
    funext l
    simp

end w_arith.MonotoneChainCompleteness.has_smooth_model

namespace w_arith.MonotoneChainCompleteness

public theorem exists_smooth_model : has_smooth_model := by
  intro hS hA _ hB k _ _ V
  obtain ⟨σ, hσ⟩ := has_smooth_model.exists_section_associated_cartier_divisor V hS hA
  exact ⟨has_smooth_model.associated_cartier_divisor V, has_smooth_model.associated_cartier_divisor_condition V,
    hB k (to_proper_integral_variety V) _ 1 σ hσ⟩

end w_arith.MonotoneChainCompleteness
