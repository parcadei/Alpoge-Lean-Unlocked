import P.Bounded_M84505
import P.ReducePrimePowMul_M69557

noncomputable section
namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V IsLocalRing
open scoped Classical

namespace FinsuppValuation_2

theorem degree_bound_of_polynomial_identity {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [Mie_100 K L] {W : ValuationSubring K}
    {f z : L} (exists_weighted_homogeneous_monic_relation : ∀ c : ResidueDerivationData_1 W f, c.D.degree = ∑ᶠ V ∈ exists_bounded_irreducible_cover W f, (c.E V).degree) (b : PolynomialIdentityWitness L W)
    (on : b.1 ∈ exists_bounded_irreducible_cover W f) (only : ∀ b' : PolynomialIdentityWitness L W, b'.1 ∈ exists_bounded_irreducible_cover W f → b'.exists_column_choice_for_det_product f = b.exists_column_choice_for_det_product f → b' = b)
    {D : Isr_100 K L} (hz : z ∈ galois_double_theta_translate D) (v1 : b.1.V.valuation z = 1)
    (hD : ∀ P, exists_column_choice_for_det_product W f (exists_etale_factorization_1 W P) = b.exists_column_choice_for_det_product f → D P = 0) : b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error z) ≤ D.degree := by
  have z0 : z ≠ 0 := fun e => by simp [e] at v1
  let c : ResidueDerivationData_1 W f :=
    { t := fun O => if O = b.exists_column_choice_for_det_product f then z⁻¹ else 1
      D := (exists_monic_division_degree_bound K z).filter fun P => exists_column_choice_for_det_product W f (exists_etale_factorization_1 W P) = b.exists_column_choice_for_det_product f
      E := Pi.single b.1 (Finsupp.single b.2 (b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error z)))
      unit := fun b' finset_condition_4 => by
        split_ifs with e
        · rw [only b' finset_condition_4 e, map_inv₀, v1, inv_one]
        · exact map_one _
      tangent_finrank_eq_trdeg_of_adjoin_eq_top := fun P => by
        rw [Finsupp.filter_apply, local_order_eq_valuation_exponent]
        split_ifs <;> simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
      closed := fun b' finset_condition_4 => by
        split_ifs with e
        · rw [only b' finset_condition_4 e, Pi.single_eq_same, Finsupp.single_eq_same, b.1.red_inv_of_valuation_one v1]
          simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
        · rw [ValuationExtensionWithFrame.pow_succ_le_sup, show b'.2.valuation_pow_degree_le_of_total_degree_le 1 = 0 by simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le], neg_zero]
          obtain ⟨V, P⟩ := b
          obtain ⟨V', P'⟩ := b'
          by_cases s : V' = V
          · subst s
            rw [Pi.single_eq_same]
            exact Finsupp.single_eq_of_ne fun e' : P' = P => e (by rw [e'])
          · rw [Pi.single_eq_of_ne s]
            rfl }
  have continuous_dbar_norm_sq_sum : ∀ P, c.D P = if exists_column_choice_for_det_product W f (exists_etale_factorization_1 W P) = b.exists_column_choice_for_det_product f then P.valuation_pow_degree_le_of_total_degree_le z else 0 := fun P => by
    rw [← local_order_eq_valuation_exponent]; rfl
  have c1 : c.E b.1 = Finsupp.single b.2 (b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error z)) := by simp only [c, Pi.single_eq_same]
  have c0 : ∀ V ≠ b.1, c.E V = 0 := fun V ne => Pi.single_eq_of_ne ne _
  have deg : c.D.degree = b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error z) := by
    rw [exists_weighted_homogeneous_monic_relation c, finsum_eq_single _ b.1 fun V ne => by simp [c0 V ne], c1]
    simp [on]
  have le : 0 ≤ D + exists_monic_division_degree_bound K z - c.D := fun P => by
    have := (mem_divisor_space_iff_2 z0).1 hz P
    rw [Finsupp.sub_apply, Finsupp.add_apply, local_order_eq_valuation_exponent, continuous_dbar_norm_sq_sum, Finsupp.zero_apply]
    split_ifs with e
    · rw [hD P e]
      omega
    · omega
  have nn : 0 ≤ (D + exists_monic_division_degree_bound K z - c.D).degree := Finset.sum_nonneg fun P _ => le P
  rw [map_sub, map_add, total_degree_pderiv_le_4, deg] at nn
  omega

end FinsuppValuation_2

theorem count_of_uniform_field_bound (h : SpanPlaceBounds) : FiniteSpanBounds.Count_1 := fun K L _ _ _ _ _ _ W hW f m Q ν inertia_action_of_finite_order i _ _ hz v1 hD =>
  FinsuppValuation_2.degree_bound_of_polynomial_identity (h.exact K L W hW f m Q ν).2.2.1 _ (ν.coordinate_mem i) (h.finite_span_bound K L W hW f m Q ν inertia_action_of_finite_order i).2.1 hz v1 hD

end w_arith.UniformTestBounds.FiniteSpanBounds
