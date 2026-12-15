import P.AffineRatioCoverBounds_M31453
import P.ProdBetaMemSpan_M13984

noncomputable section
namespace w_arith.UniformTestBounds
open Polynomial IntermediateField Module AdjoinBasis
open scoped Polynomial.Bivariate

theorem algebra_bound_of_independence_tests (_h : ValuationIndependenceTests) : valuation_base_change_condition_1 := by
  unfold valuation_base_change_condition_1 field_extension_predicate_condition
  intro K L _ _ _ _ _ _ m Q R c hc
  have hG : c.G ∈ T R := mem_coordinate_space_iff.2 fun i j => (hc.coeff i j).1
  have hh : c.h ∈ T R := mem_coordinate_space_iff.2 fun i j => (hc.coeff i j).2
  have n0 : c.G.natDegree ≠ 0 := by rw [hc.degree]; exact (finrank_pos_of_monic_relation c hc.monic hc.degree hc.root).ne'
  have hst : ({c.φ, c.z} : Set L) ⊆ {c.φ, c.z, (c.val c.h)⁻¹} :=
    Set.insert_subset_insert (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  have ht : ({c.φ, c.z, (c.val c.h)⁻¹} : Set L) ⊆ insert (c.val c.h)⁻¹ {c.φ, c.z} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  have hinv : (c.val c.h)⁻¹ ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L) := by simp
  refine ⟨eval_eq_zero_iff_dvd c hc.tr hc.monic hc.degree hc.root hc.top,
    eval_derivative_ne_zero_1 c hc.tr hc.monic hc.degree hc.root hc.top, fun y => ⟨fun hy => ?_, ?_⟩,
    fun y => mem_adjoin_inv_iff_clear_denominators hst (aeval_aeval_mem_subring c hh) hc.ne hinv ht y, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := exists_valuation_parameter_2 c hy
    obtain ⟨r, hr, hd, e⟩ := reduce c hc.monic hc.root hG hp
    exact ⟨r, hd, mem_coordinate_space_iff.1 hr, e⟩
  · rintro ⟨p, -, hp, rfl⟩
    exact aeval_aeval_mem_subring c (mem_coordinate_space_iff.2 hp)
  · intro R' _ _ hR
    apply exists_tensor_generated_ring_equiv R R' hR
    have hA : point_set_degree_condition R R' hR {c.φ, c.z} := point_degree_of_linear_independence R R' hR _ (mono c) (fun p => prod_beta_mem_span c p)
      (fun y hy => exists_monomial_expansion c hc.monic hc.root hG n0 hy) (linear_independent_monomials c hc.tr hc.monic hc.degree hc.root hc.top)
    exact point_degree_of_localization R R' hR (coordinate_condition_of_subfield_le le_rfl hst) hA (aeval_aeval_mem_subring c hh) hc.ne (coordinate_mem_generated_field hinv)
      (fun y hy => (mem_adjoin_inv_iff_clear_denominators hst (aeval_aeval_mem_subring c hh) hc.ne hinv ht y).1 hy)

end w_arith.UniformTestBounds
