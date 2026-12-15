module
public import P.LocalPresentationMonic_M16532
public import P.NatDegreeCoeffDerivativeLe_M82411
public import P.PlaneInterpolationBound_M82382

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k : Type} [Field k]

theorem irreducible_map_rat_func_of_monic {G : k[X][Y]} (hm : G.Monic) (h : Irreducible G) :
    Irreducible (G.map (algebraMap k[X] (RatFunc k))) :=
  (hm.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).1 h

theorem exists_plane_function_field_presentation {G : k[X][Y]} (hm : G.Monic) (h : Irreducible G) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : Mie_100 k K) (ξ υ : K), PlaneFunctionFieldPresentation ξ υ G := by
  set f := G.map (algebraMap k[X] (RatFunc k))
  have hf := irreducible_map_rat_func_of_monic hm h
  have : Fact (Irreducible f) := ⟨hf⟩
  set ξ : AdjoinRoot f := algebraMap (RatFunc k) (AdjoinRoot f) RatFunc.X
  set υ : AdjoinRoot f := AdjoinRoot.root f
  have hinj : Function.Injective (algebraMap (RatFunc k) (AdjoinRoot f)) :=
    RingHom.injective (algebraMap (RatFunc k) (AdjoinRoot f))
  have hT : Transcendental k ξ := (transcendental_algebraMap_iff hinj).2 RatFunc.transcendental_X
  have hX : ∀ p : k[X], aeval ξ p = algebraMap (RatFunc k) (AdjoinRoot f) (algebraMap k[X] (RatFunc k) p) := by
    intro p
    rw [aeval_algebraMap_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  have exi_115 : ∀ u : k[X][Y], aevalAeval ξ υ u = aeval υ (u.map (algebraMap k[X] (RatFunc k))) := by
    intro u
    induction u using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, hp, hq]
    | monomial n a =>
      rw [Polynomial.map_monomial, aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C,
        aevalAeval_Y, hX]
  have h0 : aevalAeval ξ υ G = 0 := by rw [exi_115, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have htop : adjoin k {ξ, υ} = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    have hξ : ξ ∈ adjoin k {ξ, υ} := subset_adjoin _ _ (by simp)
    have h_mem_539 : υ ∈ adjoin k {ξ, υ} := subset_adjoin _ _ (by simp)
    have mem_adjoint_orbit_approximation_1 : ∀ p : k[X], algebraMap (RatFunc k) (AdjoinRoot f) (algebraMap k[X] (RatFunc k) p) ∈
        adjoin k {ξ, υ} := by
      intro p
      rw [← hX]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [aeval_monomial]
        exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hξ n)
    have log_height_rat_cast_le_1 : ∀ r : RatFunc k, algebraMap (RatFunc k) (AdjoinRoot f) r ∈ adjoin k {ξ, υ} := by
      intro r
      rw [← RatFunc.num_div_denom r, map_div₀]
      exact div_mem (mem_adjoint_orbit_approximation_1 _) (mem_adjoint_orbit_approximation_1 _)
    induction z using AdjoinRoot.induction_on with
    | ih p =>
      rw [← AdjoinRoot.aeval_eq]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [aeval_monomial]
        exact mul_mem (log_height_rat_cast_le_1 a) (pow_mem h_mem_539 n)
  have hP : PlaneFunctionFieldPresentation ξ υ G := plane_presentation_of_adjoin_eq_top hT hm h0 htop hf
  exact ⟨AdjoinRoot f, inferInstance, inferInstance, ⟨⟨ξ, hT, hP.finite_dimensional_of_algebraic_subextension⟩⟩, ξ, υ, hP⟩

theorem ValuativeRankOneBounds.Core.irreducible {σ : ValuativeRankOneBounds} {x : σ.ChartCoefficientIndex → k} (h : ValuativeRankOneBounds.Core x) (hk : polynomial_ring_condition k σ.eight_times_genus_sub_one)
    (c : σ.Γ) : Irreducible (ValuativeRankOneBounds.exists_local_hypersurface_presentation x c) := by
  have hn := eight_le_genus_bound σ
  refine bivariate_interpolation_criterion (local_presentation_monic x c) (nat_degree_local_presentation x c) (by omega)
    (fun j => ((local_presentation_degree_condition x c).coeff_degree_le_of_order j).trans (Nat.sub_le _ _)) hk ?_
  intro u hY h_loc_20584 hdvd
  obtain ⟨a, rfl⟩ := exists_indexed_bivariate_expansion hY h_loc_20584
  rw [scalar_extension_sum_smul] at hdvd
  rw [(h.irred c).coeff_eq_zero_of_dvd_sum (local_presentation_monic x c) hdvd]
  simp

theorem ValuativeRankOneBounds.Core.exists_eventual_residue_bound {σ : ValuativeRankOneBounds} {x : σ.ChartCoefficientIndex → k} (h : ValuativeRankOneBounds.Core x) (hk : polynomial_ring_condition k σ.eight_times_genus_sub_one) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : Mie_100 k K) (ξ υ : K),
      PlaneFunctionFieldPresentation ξ υ (ValuativeRankOneBounds.padic_auxiliary_polynomial_1 x) :=
  exists_plane_function_field_presentation (ValuativeRankOneBounds.local_presentation_monic x _) (h.irreducible hk _)

end w_arith.scalar_extension_condition_1
