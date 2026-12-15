module
public import P.AevalMatrixDet_M79226

@[expose] public section

noncomputable section
namespace w_arith.V.ValuationIntegralityCriterion.polynomial_size_arithmetic_bound_1.Field
open MvPolynomial w_arith.V.ValuationIntegralityCriterion.polynomial_size_arithmetic_bound_1.Derivation w_arith.V.ValuationIntegralityCriterion.polynomial_size_arithmetic_bound_1.LieSubalgebraReduction

variable {S : System} {lead : S.B → S.σ} {p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)} {K : Type} [Field K]
  [CharZero K] {f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K}

structure MinimalPrimeEvaluation (S : System) (lead : S.B → S.σ) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Prop where
  linear_condition_eq : S.valid_leading_assignment lead
  minimal : p ∈ ((combined_relation_ideal S) lead).minimalPrimes
  delta_condition_eq : (selected_jacobian_matrix S).det ∉ p
  ker : ∀ r, f r = 0 ↔ r ∈ p
  exists_valuation_extension_adjoin : ring_hom_condition_2 f

namespace MinimalPrimeEvaluation
variable (hc : MinimalPrimeEvaluation S lead p f)
include hc

theorem map_eq_zero_of_mem_relations {r : MvPolynomial (S.σ ⊕ S.ν) ℚ} (hr : r ∈ (combined_relation_ideal S) lead) : f r = 0 :=
  (hc.ker r).2 (hc.minimal.1.2 hr)

theorem map_auxiliary_relation (i : S.ν) : f ((auxiliary_variable_polynomial_2 S) i) = 0 :=
  hc.map_eq_zero_of_mem_relations (Ideal.subset_span (Or.inl ⟨i, rfl⟩))

theorem map_leading_variable (s : S.σ) : f (X (.inl (lead (S.β (.inl s))))) = 1 :=
  sub_eq_zero.1 (by rw [← map_one f, ← map_sub]; exact hc.map_eq_zero_of_mem_relations (Ideal.subset_span (Or.inr ⟨s, rfl⟩)))

theorem mapped_jacobian_det_ne_zero : f (selected_jacobian_matrix S).det ≠ 0 := fun h => hc.delta_condition_eq ((hc.ker _).1 h)

def tangent_1 (t : S.IndependentTriple lead) : Derivation ℚ K K :=
  (f (selected_jacobian_matrix S).det)⁻¹ • descended_derivation ((left_variable_derivation S) t.1) hc.exists_valuation_extension_adjoin fun r hr => (hc.ker _).2
    (derivation_mem_minimal_prime_1 _ ((leading_assignment_membership S) lead hc.linear_condition_eq t) hc.minimal ((hc.ker r).1 hr))

theorem tangent_on_coordinate_variables (t : S.IndependentTriple lead) (s : S.σ) : hc.tangent_1 t (f (X (.inl s))) = if t.1 = s then 1 else 0 := by
  simp only [tangent_1, Derivation.smul_apply, descended_derivation_apply_2, derivation_apply_variable, polynomial_variable_substitution, Sum.elim_inl,
    smul_eq_mul]
  by_cases h : t.1 = s
  · subst h; simp [inv_mul_cancel₀ hc.mapped_jacobian_det_ne_zero]
  · simp [h, Ne.symm h]

theorem derivation_constraint_of_etale (E : Derivation ℚ K K) (hE : ∀ s, E (f (X (.inl s))) = 0) : E = 0 := by
  have wed_100 : Matrix.mulVec (f.mapMatrix (selected_jacobian_matrix S)) (fun j => E (f (X (.inr j)))) = 0 := by
    ext i
    have h0 := congrArg E (hc.map_auxiliary_relation i)
    rw [map_zero, rat_polynomial_map_eq_aeval f ((auxiliary_variable_polynomial_2 S) i), derivation_mv_polynomial_aeval, Fintype.sum_sum_type] at h0
    simp only [hE, mul_zero, Finset.sum_const_zero, zero_add] at h0
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Pi.zero_apply]
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [selected_jacobian_matrix, Matrix.of_apply, rat_polynomial_map_eq_aeval f]
  have dif_105 : (f.mapMatrix (selected_jacobian_matrix S)).det ≠ 0 := by
    rw [← RingHom.map_det]; exact hc.mapped_jacobian_det_ne_zero
  have szp_100 : ∀ l, E (f (X l)) = 0 := by
    rintro (s | j)
    · exact hE s
    · exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero dif_105 wed_100) j
  refine derivation_eq_zero_of_vanishing hc.exists_valuation_extension_adjoin E fun r => ?_
  rw [rat_polynomial_map_eq_aeval f r, derivation_mv_polynomial_aeval]
  simp [szp_100]

omit hc in
abbrev sum_complement_equiv (S : System) (lead : S.B → S.σ) : Fin (Fintype.card (S.IndependentTriple lead)) ≃ S.IndependentTriple lead :=
  (Fintype.equivFin _).symm

theorem linear_independent_complement_tangents :
    LinearIndependent K fun j => hc.tangent_1 (sum_complement_equiv S lead j) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (fun E : Derivation ℚ K K => E (f (X (.inl (sum_complement_equiv S lead i).1)))) hg
  simp only [sum_smul_derivation_apply, tangent_on_coordinate_variables, Derivation.zero_apply] at h
  rw [Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hji
    rw [if_neg, mul_zero]
    intro h'
    exact hji ((sum_complement_equiv S lead).injective (Subtype.ext h'))
  · intro h'; exact absurd hi h'

theorem complement_tangents_span : ⊤ ≤ Submodule.span K (Set.range fun j => hc.tangent_1 (sum_complement_equiv S lead j)) := by
  intro E _
  have hE : E = ∑ j, E (f (X (.inl (sum_complement_equiv S lead j).1))) • hc.tangent_1 (sum_complement_equiv S lead j) := by
    rw [← sub_eq_zero]
    refine hc.derivation_constraint_of_etale _ fun s => ?_
    rw [Derivation.sub_apply, sum_smul_derivation_apply]
    by_cases hs : lead (S.β (.inl s)) = s
    · have h1 := hc.map_leading_variable s
      rw [hs] at h1
      simp [h1]
    · simp only [tangent_on_coordinate_variables]
      rw [Finset.sum_eq_single ((sum_complement_equiv S lead).symm ⟨s, hs⟩)]
      · simp
      · intro j _ hj
        rw [if_neg, mul_zero]
        intro h
        apply hj
        rw [Equiv.eq_symm_apply]
        exact Subtype.ext h
      · simp
  rw [hE]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

def derivation_basis_indexed_by_triple_card : Module.Basis (Fin (Fintype.card (S.IndependentTriple lead))) K (Derivation ℚ K K) :=
  Module.Basis.mk hc.linear_independent_complement_tangents hc.complement_tangents_span

theorem tangent_coordinate_eq_complement (j : Fin (Fintype.card (S.IndependentTriple lead))) :
    hc.derivation_basis_indexed_by_triple_card j = hc.tangent_1 (sum_complement_equiv S lead j) :=
  Module.Basis.mk_apply _ _ _

end MinimalPrimeEvaluation

abbrev specialization_fiber (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Type := {l : S.σ ⊕ S.ν // f (X l) ≠ 0}

def exists_embedding_tensor_retraction (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Fin (Nat.card (specialization_fiber f) + 1) → K :=
  Fin.cons 1 fun i => f (X ((Finite.equivFin (specialization_fiber f)).symm i).1)

theorem contraction_succ_variable (l : S.σ ⊕ S.ν) (hl : f (X l) ≠ 0) :
    exists_embedding_tensor_retraction f ((Finite.equivFin (specialization_fiber f) ⟨l, hl⟩).succ) = f (X l) := by
  simp [exists_embedding_tensor_retraction]

namespace MinimalPrimeEvaluation
variable (hc : MinimalPrimeEvaluation S lead p f)
include hc

theorem adjoin_generators_eq_top : IntermediateField.adjoin ℚ (Set.range (exists_embedding_tensor_retraction f)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨a, b, hb, rfl⟩ := hc.exists_valuation_extension_adjoin y
  have h1 : ∀ l, f (X l) ∈ IntermediateField.adjoin ℚ (Set.range (exists_embedding_tensor_retraction f)) := by
    intro l
    by_cases hl : f (X l) = 0
    · rw [hl]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨_, contraction_succ_variable l hl⟩
  have hmem : ∀ r, f r ∈ IntermediateField.adjoin ℚ (Set.range (exists_embedding_tensor_retraction f)) := by
    intro r
    rw [rat_polynomial_map_eq_aeval f r]
    induction r using MvPolynomial.induction_on with
    | C q => rw [aeval_C]; exact IntermediateField.algebraMap_mem _ q
    | add r q hr hq => rw [map_add]; exact add_mem hr hq
    | mul_X r l hr => rw [map_mul, aeval_X]; exact mul_mem hr (h1 l)
  exact div_mem (hmem a) (hmem b)

def exi_114 : AbcStatement_1.Pair where
  K := K
  M := Nat.card (specialization_fiber f)
  x := exists_embedding_tensor_retraction f
  x_zero := rfl
  x_ne := by
    intro b
    refine Fin.cases ?_ (fun i => ?_) b
    · simp [exists_embedding_tensor_retraction]
    · simpa [exists_embedding_tensor_retraction] using ((Finite.equivFin (specialization_fiber f)).symm i).2
  integral_comparison_eq := hc.adjoin_generators_eq_top
  n := Fintype.card (S.IndependentTriple lead)
  aev_100 := hc.derivation_basis_indexed_by_triple_card
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def lifted_constraint_subspace : S.ProjectiveImageCriterion lead where
  P := hc.exi_114
  X := fun l => f (X l)
  zero i := by
    show aeval (fun l => f (X l)) (S.ρ i) = 0
    rw [← (aeval_transformed_relation S), ← rat_polynomial_map_eq_aeval f]
    exact hc.map_auxiliary_relation i
  jacobian := by
    show (Matrix.of fun i j => aeval (fun l => f (X l)) (pderiv (.inr j) (S.ρ i))).det ≠ 0
    rw [← (aeval_matrix_det S), ← rat_polynomial_map_eq_aeval f]
    exact hc.mapped_jacobian_det_ne_zero
  lead_mul_upper_triangular := hc.map_leading_variable
  coordinate_inl_eq_ratio := by
    intro b
    refine Fin.cases (Or.inl ?_) (fun i => Or.inr ⟨((Finite.equivFin (specialization_fiber f)).symm i).1, ?_⟩) b
    · exact hc.exi_114.x_zero
    · show exists_embedding_tensor_retraction f i.succ = _
      exact Fin.cons_succ _ _ _
  coord := by
    intro l
    by_cases hl : f (X l) = 0
    · exact Or.inl hl
    · exact Or.inr ⟨(Finite.equivFin (specialization_fiber f) ⟨l, hl⟩).succ, contraction_succ_variable l hl⟩
  free := sum_complement_equiv S lead
  dual := by
    intro j s
    have h := hc.tangent_coordinate_eq_complement j
    show hc.derivation_basis_indexed_by_triple_card j (f (X (.inl s))) = _
    rw [h]
    exact hc.tangent_on_coordinate_variables _ s

theorem exists_algebra_hom_on_generated_subalgebra {F : Type} [Field F] [CharZero F] (x : S.σ ⊕ S.ν → F)
    (hx : p ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)) :
    ∃ φ : Algebra.adjoin ℚ (Set.range fun l => f (X l)) →ₐ[ℚ] F,
      ∀ l, φ ⟨f (X l), Algebra.subset_adjoin (Set.mem_range_self l)⟩ = x l := by
  let g : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] K := aeval fun l => f (X l)
  have hg : ∀ r, g r = f r := fun r => (rat_polynomial_map_eq_aeval f r).symm
  have exists_det_difference_representation : ∀ a ∈ RingHom.ker g, aeval x a = 0 := by
    intro r hr
    apply hx
    rw [RingHom.mem_ker, hg] at hr
    exact (hc.ker r).1 hr
  have hadj : Algebra.adjoin ℚ (Set.range fun l => f (X l)) = g.range := Algebra.adjoin_range_eq_range_aeval ℚ _
  let e₁ : Algebra.adjoin ℚ (Set.range fun l => f (X l)) ≃ₐ[ℚ] g.range :=
    Subalgebra.equivOfEq (Algebra.adjoin ℚ (Set.range fun l => f (X l))) g.range hadj
  let e₂ : (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ RingHom.ker g) ≃ₐ[ℚ] g.range := Ideal.quotientKerEquivRange g
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker g) (aeval x) exists_det_difference_representation).comp (e₂.symm.toAlgHom.comp e₁.toAlgHom),
    fun l => ?_⟩
  have h1 : e₁ ⟨f (X l), Algebra.subset_adjoin (Set.mem_range_self l)⟩ = e₂ (Ideal.Quotient.mk _ (X l)) := by
    apply Subtype.ext
    simp [e₁, e₂, Ideal.quotientKerEquivRange, g]
  show Ideal.Quotient.liftₐ (RingHom.ker g) (aeval x) exists_det_difference_representation (e₂.symm (e₁ _)) = x l
  rw [h1, AlgEquiv.symm_apply_apply, Ideal.Quotient.liftₐ_apply]
  exact (Ideal.Quotient.lift_mk (RingHom.ker g) _ exists_det_difference_representation).trans (by simp)

end MinimalPrimeEvaluation

end w_arith.V.ValuationIntegralityCriterion.polynomial_size_arithmetic_bound_1.Field
