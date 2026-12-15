import P.ZeroFreePolydiscIffRingBifiltration_M29731
import P.ValueDirectSumGeLogCard_M72776
import P.AevalPderivPolynomialAeval_M65054
import P.BlockMemLieAlgebraIff_M71773
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list
open RankedValueSpace MvPowerSeries double_block_equiv
open Ideal (span)

section
variable {p m : ℕ} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
theorem double_block_equiv.affine_lie_morphism_of_torsion_fixed (el : polynomial_integrality_principle) (hp : p.Prime) (hS : comm_ring_condition p S) {η : R →+* S} (h : ring_hom_condition_1 p η) : AffineLieMorphism p η := fun B _ => el p R S B η hp hS h

theorem double_block_equiv.power_series_map_of_derivations {P : Ideal A} (c : IsAdicComplete P A) : IsAdicComplete (P.comap (constantCoeff (σ := Fin m))) (BasePointFreeForms m A) := by
  have : P.comap (constantCoeff (σ := Fin m)) = P.map C ⊔ analytic_slice_decomposition.power_series_ideal (Fin m) A := le_antisymm (fun f hf => by
    obtain ⟨g, e, -⟩ := analytic_slice_decomposition.exists_approx_of_decomposition_invariant f
    rw [e]
    exact add_mem (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf)) (Ideal.mem_sup_right (sum_mem fun i _ =>
      Ideal.mul_mem_right _ _ (analytic_slice_decomposition.variable_mem_neg_weight i)))) (sup_le (Ideal.map_le_iff_le_comap.2 fun a h => by simpa using h)
      (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simp)))
  rw [this]
  exact analytic_slice_decomposition.adic_complete_mv_power_series c

theorem double_block_equiv.ring_condition_of_etale_quotient {U V : RingExtensionWithParameters p A m} {π : U.S →+* V.S} (h : SurjectiveParabolicLieEndomorphism U V π) : ring_hom_condition_1 p π := by
  obtain ⟨f, f1, f2⟩ := U.exists_unique_adic_variable_lift
  obtain ⟨g, g1, g2⟩ := V.exists_unique_adic_variable_lift
  refine ⟨Ideal.quotientMap _ π (comap_valuation_le_iff_2 π), etale_of_comp f1 ?_, rfl⟩
  convert g1
  refine Ideal.Quotient.ringHom_ext ?_
  rw [RingHom.comp_assoc, f2, g2]
  exact MvPolynomial.ringHom_ext (fun w => by simp [show π (U.j w) = V.j w from DFunLike.congr_fun h.1 w]) fun i => by simp [h.2]

theorem FourierJacobiConditions.eq_zero_of_orthogonal_brackets (h : FourierJacobiConditions p A) (w : A) : ∃ a b, w = a ^ p + p * b := by
  have := Ideal.Quotient.nontrivial_iff.2 h.2.2.1.ne_top
  have := (Ideal.Quotient.mk (differential_lie_comparison_reindex p A)).domain_nontrivial
  obtain ⟨a, b, e⟩ := h.2.2.2 _ (Polynomial.monic_X_pow_sub_C w h.1.ne_zero) (by
    rw [Polynomial.degree_X_pow_sub_C h.1.pos]; exact Nat.cast_pos.2 h.1.pos)
  refine ⟨a, -b, ?_⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at e
  linear_combination -e
end

theorem analytic_of_ideal_and_list (el : polynomial_integrality_principle) (e1 : analytic_polynomial_family_condition_2) : ratio_multiplier_analytic_polynomial_condition := fun p W _ m U hW z hz => by
  have L := affine_lie_morphism_of_torsion_fixed el hW.1 U.pad U.exists_unique_adic_variable_lift
  refine ⟨?_, fun θ hθ r h hr => ?_⟩
  · have := local_derivation_bound_2 L hW.2.1.2 (Ideal.mem_span_singleton_self _) (double_block_equiv.power_series_map_of_derivations hW.2.1.2) z
    rwa [show z.comp U.j = RingHom.id W from hz] at this
  have := (e1 p W m U hW).1
  obtain ⟨s, a, b⟩ := exists_column_choice_for_det_product L hz hθ.1 hθ.2.1 hθ.2.2 (fun f => (analytic_slice_decomposition.exists_approx_of_decomposition_invariant f).imp fun _ => And.left) (fun B _ I c => analytic_slice_decomposition.exists_power_series_eval_hom c)
    (span {(p : U.S), h}) (Ideal.subset_span (.inl rfl)) r (by rwa [Ideal.map_span, Set.image_pair, map_natCast])
  exact ⟨s, a ▸ isUnit_one, b⟩

theorem integrality_of_principle (el : polynomial_integrality_principle) : mv_polynomial_integrality := fun p W _ m U hW => by
  have L := affine_lie_morphism_of_torsion_fixed el hW.1 U.pad U.exists_unique_adic_variable_lift
  obtain ⟨θ, ⟨h1, h2, h3⟩, -⟩ := local_derivation_bound_2 L U.pad.2 (Ideal.mem_span_singleton_self _) (double_block_equiv.power_series_map_of_derivations U.pad.2) (RingHom.id _)
  obtain ⟨d, hd⟩ := dependence_of_maximal_independent θ h1 h2 h3
  refine ⟨fun V π => ring_condition_of_etale_quotient, d, hd, fun T _ u δ c => value_direct_sum_ge_log_card L hd c (D := δ.toLinearMap.toAddMonoidHom.comp u.toAddMonoidHom)
    (fun a b => (congrArg δ (u.map_mul a b)).trans (δ.leibniz _ _)) (eq_zero_of_orthogonal_brackets hW.eq_zero_of_orthogonal_brackets c (u := u.comp U.j) δ), fun τ hτ =>
    ⟨_, etale_specialization_of_relations _ MvPolynomial.C hW.2.2.1 ?_ ?_ fun B _ I => exists_section_derivative_matrix L hd hτ I, rfl⟩⟩
  · exact RingHom.finiteType_algebraMap.2 inferInstance
  obtain ⟨f, f1, f2⟩ := U.exists_unique_adic_variable_lift
  have : ((f.comp (Ideal.Quotient.mk _)).comp MvPolynomial.C).FiniteType :=
    ((RingHom.FiniteType.of_finitePresentation f1.2).comp (.of_surjective _ Ideal.Quotient.mk_surjective)).comp
      (RingHom.finiteType_algebraMap.2 inferInstance)
  convert this using 1
  rw [f2]
  ext w
  simp

theorem sum_range_double_even_odd (el : polynomial_integrality_principle) (e1 : analytic_polynomial_family_condition_2) : translation_integral_polynomial_condition := fun p W _ m U hW => by
  have ms : ∀ {A : Type} [CommRing A] {a : A}, a ∈ differential_lie_comparison_reindex p A ↔ (p : A) ∣ a := Ideal.mem_span_singleton
  refine ⟨fun 𝒪 h i => ?_, fun V π hπ => ?_⟩
  · induction i with
    | zero => simp
    | succ i ih =>
      intro f hf
      obtain ⟨f, rfl⟩ := h f fun z a b => (dvd_pow_self _ i.succ_ne_zero).trans (hf z a b)
      rw [pow_succ']
      refine mul_dvd_mul_left _ (ih f fun z a b => ?_)
      obtain ⟨c, e⟩ := hf z a b
      rw [map_mul, map_natCast, pow_succ', mul_assoc] at e
      exact ⟨c, hW.2.1.1.1 e⟩
  have L := affine_lie_morphism_of_torsion_fixed el hW.1 V.pad (ring_condition_of_etale_quotient hπ)
  obtain ⟨f, hf, e⟩ := ring_condition_of_etale_quotient hπ
  have sc : ∀ z : V.S →+* W, z.comp π ∈ U.FilteredRationalSection ↔ z ∈ V.FilteredRationalSection := fun z => by
    show (z.comp π).comp U.j = _ ↔ z.comp V.j = _
    rw [RingHom.comp_assoc, hπ.1]
  have key : ∀ b, ¬ (p : V.S) ∣ b → ∃ a, ¬ (p : U.S) ∣ a ∧ ∀ z ∈ U.FilteredRationalSection, ¬ (p : W) ∣ z a →
      ∃ z' : V.S →+* W, z'.comp π = z ∧ ¬ (p : W) ∣ z' b := fun b hb => by
    obtain ⟨a, a1, a2⟩ := aeval_option_map_eq_zero_iff hf e (b := b) fun h => hb (ms.1 ((e1 p W m V hW).2.1 h))
    refine ⟨a, mt ms.2 a1, fun z hz h => ?_⟩
    have coordinate_mul_j_mem_adjoin : ∀ w, z (U.j w) = w := DFunLike.congr_fun hz
    have := hW.2.2.1
    obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := a2 _ (Ideal.comap_isMaximal_of_surjective z (K := differential_lie_comparison_reindex p W) fun w => ⟨_, coordinate_mul_j_mem_adjoin w⟩) (comap_valuation_le_iff_2 z) (mt ms.1 h)
    obtain ⟨y, hy, rfl⟩ := (e1 p W m V hW).2.2.1 Q bracket_quadratic_form_le
    obtain ⟨y', mixed_anticommutator_eq_scaled_delta, y2⟩ := L.exists_extension_of_transcendence_basis hW.2.1.2 (Ideal.mem_span_singleton_self _) z y fun r => by
      have : y (π (r - U.j (z r))) ∈ differential_lie_comparison_reindex p W := eva_104.ge (Ideal.mem_comap.2 (by rw [map_sub, coordinate_mul_j_mem_adjoin, sub_self]; exact zero_mem _))
      rwa [map_sub, map_sub, show y (π (U.j (z r))) = z r from DFunLike.congr_fun ((sc y).2 hy) (z r)] at this
    exact ⟨y', y2, fun h => definable_formula_exists_arrays (Ideal.mem_comap.2 (by simpa using sub_mem (ms.2 h) (mixed_anticommutator_eq_scaled_delta b)))⟩
  have G : ∀ (P : Ideal U.S) (Q : Ideal V.S), P.IsPrime → Q.IsPrime → (p : U.S) ∈ P → P ≤ Q.comap π →
      ∃ Q' ≤ Q, Q'.IsPrime ∧ differential_lie_comparison_reindex p V.S ≤ Q' ∧ Q'.comap π = P := fun P Q hP hQ l h => g_of_lefschetz_and_symmetric_operators hf e hP hQ
    ((Ideal.span_singleton_le_iff_mem _).2 l) ((Ideal.span_singleton_le_iff_mem _).2 (map_natCast π p ▸ Ideal.mem_comap.1 (h l))) h
  refine ⟨fun 𝒪 h b hb => by_contra fun c => ?_, fun 𝒪 hV h b hb => ?_, fun hU hV => ?_, fun P Q hP hQ l h =>
    (G P Q hP hQ l h).imp fun _ k => ⟨k.1, k.2.1, k.2.2.2⟩⟩
  · obtain ⟨a, a1, a2⟩ := key b c
    refine a1 (h a fun z map_zeta_ratio_inv_action determinant_product_equations_of_fintype => by_contra fun k => ?_)
    obtain ⟨y, rfl, y2⟩ := a2 z map_zeta_ratio_inv_action k
    exact y2 (hb y ((sc y).1 map_zeta_ratio_inv_action) determinant_product_equations_of_fintype)
  · refine ms.1 (double_block_equiv.prime_quotient_substitution_relations hf e hV (K := span {(p : V.S), b}) (Ideal.span_mono (Set.singleton_subset_iff.2 (.inl rfl)))
      (fun a ha => ms.2 (h a ?_)) (Ideal.subset_span (.inr rfl)))
    rintro _ map_zeta_ratio_inv_action ⟨z, determinant_product_equations_of_fintype, rfl⟩
    obtain ⟨u, v, k⟩ := Ideal.mem_span_pair.1 (Ideal.mem_comap.1 ha)
    show _ ∣ z (π a)
    rw [← k, map_add, map_mul, map_mul, map_natCast]
    exact dvd_add (dvd_mul_left _ _) ((hb z ((sc z).1 map_zeta_ratio_inv_action) determinant_product_equations_of_fintype).mul_left _)
  have n1 : ¬ (p : V.S) ∣ 1 := fun h => one_ne_zero (eq_zero_of_forall_pow_dvd V.pad.2.toIsHausdorff fun n => one_pow (M := V.S) n ▸ pow_dvd_pow_of_dvd h n)
  obtain ⟨a, a1, a2⟩ := key 1 n1
  refine ⟨fun x hx => ?_, a, a1, fun z hz h => (a2 z hz fun k => hW.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (ms.2 k) h)).imp
    fun _ => And.left⟩
  obtain ⟨M, m1, dot_product_singleton_words⟩ := Ideal.exists_le_maximal (differential_lie_comparison_reindex p V.S) ((Ideal.ne_top_iff_one _).2 (mt ms.1 n1))
  obtain ⟨Q, -, -, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := G _ M hU m1.isPrime (Ideal.mem_span_singleton_self _) ((comap_valuation_le_iff_2 π).trans (Ideal.comap_mono dot_product_singleton_words))
  exact ms.1 (definable_formula_exists_arrays.le (bracket_quadratic_form_le (ms.2 hx)))
end finite_scale_index.period_coordinate_list
