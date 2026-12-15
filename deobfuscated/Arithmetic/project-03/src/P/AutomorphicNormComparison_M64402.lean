import P.LiftOfValuationAndNonresonance_M38405
import P.MemPeriodLatticeIff_M92043
import P.DifferentiableThetaValue_M12865
import P.ExistsBihomogeneousCoordinates_M66894

namespace w_arith.AbelianHeights_1.Dual.number_field_fractional_ideal_condition

open NumberFieldEmbeddings_1 ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

private theorem automorphic_norm_comparison {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (a : V (Fin g))
    (b : FiniteRelationWitnesses (Fin g) M) :
    the_102 M Ω (ComplexArithmetic.K.eve_101 Ω a) b = ex (-(complex_of_rooted_direction_system a.1 ⬝ᵥ ComplexArithmetic.K.eve_101 Ω a)) * complex_relation_coefficient b * trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) a := by
  have e := congrFun (orbit_term_inr (P := (Ω, ComplexArithmetic.K.eve_101 Ω a)) h b) (.inl (.inl true))
  simp only [theta_value_derivative_vector, matrix_polynomial_eval, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, theta_summand_1,
    quadratic_feature_vector, one_mul] at e
  rw [e, theta_term_translation h.1, mul_mul_mul_comm, ← ex_add, neg_add_cancel, ex_zero_3, one_mul]

theorem theta_value_eq_mul_weierstrass_parameter {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (w : Fin g → ℂ) (b : FiniteRelationWitnesses (Fin g) M) :
    the_102 M Ω ((M : ℂ) • w) b = complex_relation_coefficient b * weierstrass_root_parameters M Ω w b := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  obtain ⟨a, rfl⟩ := P.surjective w
  rw [hP]
  have e₁ : (M : ℂ) • ComplexArithmetic.K.eve_101 Ω a = ComplexArithmetic.K.eve_101 Ω ((M : ℝ) • a) := by
    rw [scale_estimate_real_smul, Complex.ofReal_natCast]
  have e₂ : trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) ((M : ℝ) • a) = exi_110 M Ω a b := rfl
  rw [e₁, automorphic_norm_comparison h, e₂, Adj_101.four_tuple_congr h, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, valuation_estimate_smul,
    scale_estimate_real_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.ofReal_natCast]
  have e₃ : ex (-((M : ℂ) * ((M : ℂ) * (complex_of_rooted_direction_system a.1 ⬝ᵥ ComplexArithmetic.K.eve_101 Ω a)))) * ex ((M : ℂ) ^ 2 * (complex_of_rooted_direction_system a.1 ⬝ᵥ ComplexArithmetic.K.eve_101 Ω a)) = 1 := by
    rw [← ex_add, show -((M : ℂ) * ((M : ℂ) * (complex_of_rooted_direction_system a.1 ⬝ᵥ ComplexArithmetic.K.eve_101 Ω a))) + (M : ℂ) ^ 2 * (complex_of_rooted_direction_system a.1 ⬝ᵥ ComplexArithmetic.K.eve_101 Ω a) = 0 by ring,
      ex_zero_3]
  linear_combination (complex_relation_coefficient b * weierstrass_root_parameters M Ω (ComplexArithmetic.K.eve_101 Ω a) b) * e₃

private theorem projective_torus_embedding_postcomp_equiv (h : Pro_100 f Λ) (L : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) : Pro_100 (L ∘ f) Λ := by
  refine ⟨L.differentiable.comp h.differentiable, fun z => L.map_ne_zero_iff.2 (h.ne_zero z),
    fun z t c k => h.projective_derivative_injective z t c (L.injective ?_), fun z w => ?_, h.compact⟩
  · rw [L.comp_fderiv] at k
    exact k.trans (map_smul L c _).symm
  · rw [← h.fibre]
    exact exists_congr fun c => by rw [Function.comp, Function.comp, ← map_smul, L.injective.eq_iff]

private theorem mem_scaled_lattice_iff_inv_smul_mem {c : ℂ} (hc : c ≠ 0) (z : Fin g → ℂ) :
    z ∈ Λ.map (DistribSMul.toAddMonoidHom (Fin g → ℂ) c) ↔ c⁻¹ • z ∈ Λ := by
  simp only [AddSubgroup.mem_map, DistribSMul.toAddMonoidHom_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [inv_smul_smul₀ hc]
  · exact fun hz => ⟨_, hz, smul_inv_smul₀ hc z⟩

private theorem projective_torus_embedding_rescale (h : Pro_100 f Λ) {c : ℂ} (hc : c ≠ 0) :
    Pro_100 (fun z => f (c⁻¹ • z)) (Λ.map (DistribSMul.toAddMonoidHom (Fin g → ℂ) c)) := by
  refine ⟨h.differentiable.comp (by fun_prop), fun z => h.ne_zero _, fun z t a k => ?_,
    fun z w => ?_, ?_⟩
  · have d : fderiv ℂ (fun z => f (c⁻¹ • z)) z t = fderiv ℂ f (c⁻¹ • z) (c⁻¹ • t) := by
      have hd : HasFDerivAt (fun z => f (c⁻¹ • z))
          ((fderiv ℂ f (c⁻¹ • z)).comp (c⁻¹ • ContinuousLinearMap.id ℂ (Fin g → ℂ))) z :=
        (h.differentiable _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul c⁻¹)
      rw [hd.fderiv]
      rfl
    have := h.projective_derivative_injective _ _ a (d.symm.trans k)
    exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero hc)
  · rw [h.fibre, mem_scaled_lattice_iff_inv_smul_mem hc, smul_sub]
  · obtain ⟨K, hK, hK'⟩ := h.compact
    refine ⟨(c • ·) '' K, hK.image (continuous_const_smul c), fun z => ?_⟩
    obtain ⟨w, hw, hzw⟩ := hK' (c⁻¹ • z)
    exact ⟨c • w, ⟨w, hw, rfl⟩, (mem_scaled_lattice_iff_inv_smul_mem hc _).2 (by rwa [smul_sub, inv_smul_smul₀ hc])⟩

def period_subgroup (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) : AddSubgroup (Fin g → ℂ) :=
  (period_subgroup_locus τ).map (DistribSMul.toAddMonoidHom (Fin g → ℂ) (M : ℂ))

theorem mem_period_subgroup_iff_2 {τ : Matrix (Fin g) (Fin g) ℂ} (z : Fin g → ℂ) :
    z ∈ period_subgroup τ M ↔ FlatGradedFrame τ M z := by
  simp only [period_subgroup, AddSubgroup.mem_map, DistribSMul.toAddMonoidHom_apply, period_subgroup_locus,
    AddMonoidHom.mem_range, AddMonoidHom.coe_comp, Function.comp_apply, FlatGradedFrame, Dual.eve_101]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n, ?_⟩
    show (M : ℂ) • (fromCols τ 1 *ᵥ fun j => ((n j : ℤ) : ℂ)) = _
    rw [← mulVec_smul]
    congr 1
    funext j
    simp
  · rintro ⟨n, rfl⟩
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    show (M : ℂ) • (fromCols τ 1 *ᵥ fun j => ((n j : ℤ) : ℂ)) = _
    rw [← mulVec_smul]
    congr 1
    funext j
    simp

variable [Algebra base_field ℂ]

theorem tor {τ : Matrix (Fin g) (Fin g) ℂ} (hM : 0 < M) (hE : Even M) (hτ : NonvanishingHolomorphicLift τ) :
    is_dependent_over_set.Gal_100 (algebraMap base_field ℂ) (period_subgroup τ M) (the_102 M τ) := by
  have s : Adj_101 τ := hτ.1
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let L : (FiniteRelationWitnesses (Fin g) M → ℂ) ≃L[ℂ] (FiniteRelationWitnesses (Fin g) M → ℂ) :=
    .piCongrRight fun b => .unitsEquivAut ℂ (Units.mk0 (complex_relation_coefficient b) (ex_ne_zero_2 _))
  have hf : (fun z => (L ∘ weierstrass_root_parameters M τ) ((M : ℂ)⁻¹ • z)) = the_102 M τ := by
    funext z b
    conv_rhs => rw [← smul_inv_smul₀ M₀ z]
    rw [theta_value_eq_mul_weierstrass_parameter s]
    exact mul_comm _ _
  have E : Pro_100 (the_102 M τ) (period_subgroup τ M) := by
    rw [← hf]
    exact projective_torus_embedding_rescale (projective_torus_embedding_postcomp_equiv (exists_projective_torus_embedding s hE hM.ne') L) M₀
  refine ⟨E.differentiable, E.ne_zero, E.fibre, E.projective_derivative_injective, E.compact, fun z n n₀ hz => ?_⟩
  obtain ⟨m, hm⟩ := (mem_period_subgroup_iff_2 _).1 hz
  obtain ⟨y, κ, hκ⟩ := hτ.2 M (fun j => (M * m j : ℚ) / n) hM
  refine ⟨κ, y, ?_⟩
  have hz' : z = Dual.eve_101 τ (fun j => (M * m j : ℚ) / n) := by
    have n₀' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    rw [← inv_smul_smul₀ n₀' z, Nat.cast_smul_eq_nsmul ℂ, hm]
    simp only [Dual.eve_101, ← mulVec_smul]
    congr 1
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hz']
  exact hκ

end w_arith.AbelianHeights_1.Dual.number_field_fractional_ideal_condition
