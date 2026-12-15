import P.DifferentialWeierstrassCoordinates_M32608
import P.PolynomialExpressionBoundMapOfMonomial_M83412
import P.TrdegOfIndependentCoordinatePolynomial_M86379
import P.ExistsMaximalIdealOfValuation_M21504
import P.PowMulMemOfSpanMulLe_M80735
import P.FinrankAdjoinLeCardOfGaloisLabels_M46057
import P.TransferInvariantValuationPredicate_M67964
import P.MemValuationSubringOfMonic_M61891

set_option autoImplicit false
namespace UniformBounds_1.ValuedPolynomialExtensions_1
open IntermediateField Submodule Set Filter HermitianLieRepresentation
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (DifferentialGeneratingSystem CartierOperatorData InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility disjoint_average_norm_dist_bounds)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily Num_100 exists_map_of_projective_relations valuation_lifting_condition_holds_1)
open ValuedFieldExtensions_3.valuation_tuple_relation.intermediate_field_analyticity_2

variable {k L σ : Type} [Field k] [Field L] [Algebra k L]

theorem thi_100 [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} {u : σ → L} {i : σ} (d : is_valuation_minimal k O u i) :
    IntegralFieldRealization u (MvPolynomial.X i : MvPolynomial σ k) O := by
  have le : ∀ a : MvPolynomial σ k, O.valuation (MvPolynomial.aeval u a) ≤ 1 := fun a =>
    (O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs (exists_level_compatible_map d) (pow_mul_mem_of_span_mul_le d) a)
  refine ⟨le, by rw [MvPolynomial.aeval_X]; exact d.2.1, fun a n => ?_⟩
  obtain ⟨Q, P, rfl⟩ := ValuedPolynomialExtensions_1.split i a
  have h : O.valuation (MvPolynomial.aeval u (MvPolynomial.rename Subtype.val P)) = 1 := by
    rw [MvPolynomial.aeval_rename]
    exact exists_adjoin_coeffs_of_valuation_cover d P fun z => n (by rw [z, map_zero, add_zero]; exact dvd_mul_right _ _)
  rw [map_add, ← h]
  refine O.valuation.map_add_eq_of_lt_right (LT.lt.trans_eq ?_ h.symm)
  rw [map_mul, map_mul, MvPolynomial.aeval_X]
  exact (mul_le_of_le_one_right' (le Q)).trans_lt d.2.1

theorem common_divisor_coordinates {W : CompatibleLieCongruences k} (R : CompatibleValuationFamily W) (L : Type) [Field L] [Algebra k L] [BoundedProductRing k L] : AsymptoticRingHom InseparableResidueComparison fun p => derivation_residue_set (W L p) :=
  ⟨fun _ => residue_eq_zero_iff_lt_one, fun _ => residue_action_one, fun a b => ((R.mem L a).and (R.mem L b)).mono fun _ h => derivation_residue_set_add h.1 h.2,
    fun a b => ((R.mem L a).and (R.mem L b)).mono fun _ h => derivation_residue_set_mul h.1 h.2⟩

theorem submodule_bound_of_compatible_valuations [CharZero k] [Algebra.IsAlgebraic ℚ k] (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (derivation_of_leibniz_1 : UniformBounds_1.theta_integrality_condition) {W : CompatibleLieCongruences k} (R : CompatibleValuationFamily W) [g : BoundedProductRing k L] [Fintype σ] [DecidableEq σ]
    (u : σ → L) (s r : ℕ) (G H : Submodule k L) (evaluate_relation_family : G.FG) (bounded_degree_functions : H.FG) (S : Type) [Field S] [Algebra k S] [BoundedProductRing k S] (O : ValuationSubring L) (i : σ)
    (φ : O →+* S) (w : {j // j ≠ i} → S) (M : Submodule k L) (d : is_valuation_minimal k O u i) (un : siegel_uniformization_1 O (u i)) (lie_hom_of_commutator : IsLocalHom φ)
    (hc : ∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) (hw : ∀ j, ∃ h, φ ⟨u j.1, h⟩ = w j) (weighted_polynomial_value : M.FG) (mG : ∀ g ∈ G, g ∈ O)
    (mem_iff_mul_vec_eq : ∀ g ∈ H ⊔ M, u i * g ∈ O) (g_of_lefschetz_and_symmetric_operators : ValuedFieldExtensions_3.valuation_tuple_relation.Num_100 W u s G {r} (fun _ => H) M) :
    ValuedFieldExtensions_3.valuation_tuple_relation.Num_100 W w s (span k (res_100 φ G)) {r} (fun _ => span k (res_100 φ ((u i * ·) '' H))) (res_100 φ ((u i * ·) '' M)) := by
  obtain rfl : w = fun j => φ ⟨u j.1, pow_mul_mem_of_span_mul_le d j.1⟩ := funext fun j => (hw j).2.symm
  have : BoundedProductRing k k := { fg := fg_top_iff.2 inferInstance, reg := fun a _ => ⟨a, rfl⟩ }
  have : BoundedProductRing k (adjoin k (range u)) := ValuedFieldExtensions_3.valuation_tuple_relation.ValuedSubspaces_1.bounded_product_ring_adjoin u
  obtain ⟨⟨D, f, -⟩, -⟩ := exists_homogeneous_of_bounded_polynomial k L g.fg σ u d.1
  have := fg_top_iff.1 g.fg
  have := d.1.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range u)) L
  have fr : DifferentialGeneratingSystem (k := k) u D := ⟨f.dual, d.1.1, Algebra.finite_of_essFiniteType_of_isAlgebraic, inferInstance⟩
  obtain ⟨θ, χ, top, exists_unique_adic_variable_lift⟩ := (derivation_of_leibniz_1 k L g.fg σ O u i d).2 un
  obtain ⟨t0, t1, t2, matrix_submodule_bound_combined⟩ := mem_valuation_subring_of_monic O θ χ exists_unique_adic_variable_lift.1 exists_unique_adic_variable_lift.2.1 exists_unique_adic_variable_lift.2.2.1 exists_unique_adic_variable_lift.2.2.2 top
  have local_congruence_of_intertwining := eq_of_coeffs_of_nat_degree_le (minpoly.monic (A := adjoin k (range u)) (x := θ) ⟨χ, exists_unique_adic_variable_lift.1, exists_unique_adic_variable_lift.2.1⟩)
  obtain ⟨n₁, g₁, a₁, e₁, rfl, i₁⟩ := gen φ hc evaluate_relation_family 1 fun g m => (one_mul g).symm ▸ mG g m
  obtain ⟨n₂, g₂, a₂, e₂, rfl, i₂⟩ := gen φ hc bounded_degree_functions (u i) fun g m => mem_iff_mul_vec_eq g (mem_sup_left m)
  obtain ⟨n₃, g₃, a₃, e₃, rfl, i₃⟩ := gen φ hc weighted_polynomial_value (u i) fun g m => mem_iff_mul_vec_eq g (mem_sup_right m)
  simp only [one_mul, image_id'] at i₁
  have exi_136 := prime_specialization_of_uniformizer φ hc (common_divisor_coordinates R L) (common_divisor_coordinates R S) (fun j => ⟨u j, pow_mul_mem_of_span_mul_le d j⟩) (range (algebraMap (adjoin k (range u)) L))
    (fun l : Fin (minpoly (adjoin k (range u)) θ).natDegree => ⟨_, t1 l⟩) ⟨θ, t0⟩ (fun l => ⟨_, rfl⟩) (by
      rintro _ ⟨a, rfl⟩ o
      obtain ⟨P, Q, -, e, q⟩ := exists_integral_polynomial_representative d.1.1 a.2
      exact ⟨P, Q, (thi_100 d).2.2 Q (q _ O MvPolynomial.X_prime (thi_100 d) o), e⟩)
    ((eventually_generated_degree_bound _ θ).symm.trans ((congrArg _ local_congruence_of_intertwining.symm).trans (minpoly.aeval _ _)))
    ((congrArg O.valuation ((derivative_linear_generators _ θ).symm.trans (congrArg (fun q => Polynomial.aeval θ (Polynomial.derivative q)) local_congruence_of_intertwining.symm))).trans t2) matrix_submodule_bound_combined
    (Sum.elim a₁ (Sum.elim a₂ a₃))
  have z : φ ⟨u i, pow_mul_mem_of_span_mul_le d i⟩ = 0 := by_contra fun n =>
    d.2.1.ne ((O.valuation_eq_one_iff _).1 (lie_hom_of_commutator.map_nonunit _ (Ne.isUnit n)))
  unfold res_100
  rw [← i₁, ← i₂, ← i₃, span_eq, span_eq]
  have h_loc_10895 := exists_map_of_projective_relations W R k L
  have integer_component_hom := exists_map_of_projective_relations W R k S
  filter_upwards [g_of_lefschetz_and_symmetric_operators, exi_136, h_loc_10895.1, (exists_map_of_projective_relations W R (adjoin k (range u)) L).1, R.ind (adjoin k (range u)) L _ _ (linearIndependent_pow θ),
    (valuation_lifting_condition_holds_1 W R L L).2 σ u D fr, h_loc_10895.2.2.1 _ (finite_range g₁), h_loc_10895.2.2.1 _ (finite_range g₂), h_loc_10895.2.2.1 _ (finite_range g₃),
    integer_component_hom.2.2.1 _ (finite_range (φ ∘ a₁)), integer_component_hom.2.2.1 _ (finite_range (φ ∘ a₂)), integer_component_hom.2.2.1 _ (finite_range (φ ∘ a₃)),
    (mem_inf_of_right (mem_principal_self _) : {p : ℕ | p.Prime} ∈ InseparableResidueComparison), R.mem L θ, eventually_all.2 fun l => (common_divisor_coordinates R L).mul (u i) (g₂ l),
    eventually_all.2 fun l => (common_divisor_coordinates R L).mul (u i) (g₃ l)] with p g_of_lefschetz_and_symmetric_operators exi_136 ⟨⟨o⟩, ch, pf⟩ ⟨⟨o'⟩, _⟩ li mul_106 b₁ b₂ b₃ c₁ c₂ c₃ hp h_loc_22348 m₂ m₃ h_arg_10390 C' hC' j r' hr' e y hy
  obtain ⟨D', fr', -⟩ := mul_106
  obtain ⟨C, hC⟩ := ValuedFieldExtensions_3.DifferentialGeneratingSystem.valuation_extension_condition_holds_3 p (RationalSymplecticTransport (W k p)) _ σ _ D' hp fr'
  obtain ⟨B, transfer_invariant_valuation_predicate, cs, map_tensor_action_1, mu, ge⟩ := exi_136 (RationalSymplecticTransport (W k p)) hp (fun c => ⟨derivation_residue_set _ c, derivation_residue_set_algebra_map c, derivation_residue_set_algebra_map c⟩) fr'.ind
    (algebraMap (RationalSymplecticTransport (W (adjoin k (range u)) p)) (RationalSymplecticTransport (W L p))).fieldRange (fun c => by
      obtain ⟨c, -, rfl⟩ := exists_bounded_representative_2 c
      exact ⟨derivation_residue_set _ (algebraMap k _ c), (derivation_residue_set_algebra_map _).symm.trans (derivation_residue_set_algebra_map c)⟩)
    (fun j => ⟨derivation_residue_set _ ⟨u j, subset_adjoin _ _ ⟨j, rfl⟩⟩, (derivation_residue_set_algebra_map _).symm⟩) fun b m q l => by
      choose b' hb using m
      rw [← hb l, Fintype.linearIndependent_iff.1 li b' (Eq.trans (Finset.sum_congr rfl fun l _ => by
        rw [Algebra.smul_def, hb l, Function.comp_apply, residue_pow_1 h_loc_22348]) q) l, map_zero]
  have t : derivation_residue_set (W L p) (u i) ≠ 0 := fr'.ind.ne_zero i
  have coeff_add_2 := exists_image_pair_of_cartier (U := fun j => (derivation_residue_set (W L p) (u j), derivation_residue_set (W S p) (φ ⟨u j, pow_mul_mem_of_span_mul_le d j⟩))) hp.pos hC.lin hC.mon hC'.lin hC'.mon t
    ((congrArg _ z).trans residue_eq_zero_iff_lt_one) mu ge
  rw [c₁.1, c₂.1, ← range_comp, ← range_comp] at hy
  have la := valuation_specialization (F := RationalSymplecticTransport (W k p)) transfer_invariant_valuation_predicate cs t coeff_add_2 (a := derivation_residue_set (W L p) ∘ g₁) (b := derivation_residue_set (W L p) ∘ g₂) (d := derivation_residue_set (W L p) ∘ g₃) (d' := derivation_residue_set (W S p) ∘ φ ∘ a₃)
    (fun l => by
      have q := map_tensor_action_1 (.inl l)
      rw [Sum.elim_inl, e₁, one_mul] at q
      rw [one_mul]
      exact q) (fun l => by
      have q := map_tensor_action_1 (.inr (.inl l))
      rw [Sum.elim_inr, Sum.elim_inl, e₂, m₂] at q
      exact q) (fun l => by
      have q := map_tensor_action_1 (.inr (.inr l))
      rw [Sum.elim_inr, Sum.elim_inr, e₃, m₃] at q
      exact q) j (fun x m => by
      rw [range_comp, range_comp, ← b₁.1, ← b₂.1] at m
      rw [range_comp, ← b₃.1]
      exact subset_span (g_of_lefschetz_and_symmetric_operators C hC j r' hr' e x m)) y hy
  rw [range_comp, ← c₃.1] at la
  obtain ⟨x, m, -, q⟩ := mem_residue_image_iff_2.1 la
  exact ⟨x, m, q⟩

theorem differential_bound_of_theta_integrality (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (derivation_of_leibniz_1 : UniformBounds_1.theta_integrality_condition) : UniformBounds_1.analytic_map_differential_bound := by
  intro W R L σ _ _ _ _ _ u s r G H _ evaluate_relation_family bounded_degree_functions S _ _ _ O i φ w M d un _ lie_hom_of_commutator
  have : Algebra.IsAlgebraic ℚ DynamicalSetting_1.base_field := AlgebraicClosure.isAlgebraic ℚ
  exact submodule_bound_of_compatible_valuations exists_homogeneous_of_bounded_polynomial derivation_of_leibniz_1 R u s r G H evaluate_relation_family bounded_degree_functions S O i φ w M d un lie_hom_of_commutator

end UniformBounds_1.ValuedPolynomialExtensions_1
