import P.InseparableResidueComparison_M45289
set_option autoImplicit false

namespace ProjectiveVarieties_1.C.MonomialCoordinates
open MvPolynomial SmoothHypersurfaces_1 Set IntermediateField
variable {N n d a b : ℕ} {K R R' : Type} [Field K] [Field R] [Field R'] [Algebra K R] [Algebra K R'] {I : Ideal (is_polynomial_map N K)}

theorem exists_polynomial_relations_of_integral (h : ∀ f, f ∈ I ↔ IsSaturated_1 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) : ∃ (J : Type) (_ : Fintype J) (G : J → is_polynomial_map N K), (∀ j, (G j).IsHomogeneous d) ∧ exists_nsmul_mem_lattice_span (gen G) = I := by
  obtain ⟨s, p, q⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}))
  refine ⟨s, inferInstance, Subtype.val, fun j => (p j.2).2, Ideal.ext fun f => Iff.trans ?_ (h f).symm⟩
  rw [show gen (Subtype.val : s → is_polynomial_map N K) = Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} from (congrArg Ideal.span Subtype.range_coe).trans q.symm]
  rfl
variable [CharZero K]
theorem trdeg_of_independent_coordinate_polynomials (sub : UniformBounds_1.parabolic_automorphism_condition) (e : R ≃ₐ[K] R') (h : GT.GeneralType_1 K R) (f : UniformBounds_1.extension_valuation_condition K R') : GT.GeneralType_1 K R' :=
  sub K K R' R e h f ⟨fun y => isAlgebraic_algebraMap (⟨y, subset_adjoin K _ (e.surjective y)⟩ : adjoin K (range (e : R →ₐ[K] R')))⟩
theorem field_range_le_of_ratios_generate (o : ReductionAndAtlasHypotheses) (valuation_bound_polynomial_eval : specialized_root_with_unit_values) (fr : etale_solutions_and_general_type) (a0 : 0 < a) (exi_122 : 0 < b) {J : Type} [Fintype J] {G : J → is_polynomial_map N K} (h : ∀ j, (G j).IsHomogeneous d) (M : IntegralProjectiveFamily n d a b (exists_nsmul_mem_lattice_span (gen G))) :
    (∃ l, X l ∉ exists_nsmul_mem_lattice_span (gen G)) ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x : Fin N → R), (DifferentialCoordinateSystem G x ∧ adjoin K {w | ∃ i j, w = x i / x j} = ⊤) ∧ GT.GeneralType_1 K R := by
  obtain ⟨R, _, _, l, S, x, D, p⟩ := valuation_bound_polynomial_eval N n d a b K J G h M
  obtain ⟨e, γ, c⟩ := M.canonical
  exact ⟨⟨l, fun m => one_ne_zero (((aeval_X x l).trans p.one).symm.trans ((p.tangent_finrank_eq_trdeg_of_adjoin_eq_top.2 _ 1 (isHomogeneous_X K l)).1 m))⟩, R, inferInstance, inferInstance, x,
    ⟨p.tangent_finrank_eq_trdeg_of_adjoin_eq_top, top_le_iff.1 (p.top.ge.trans (adjoin.mono K _ _ (range_subset_iff.2 fun i => ⟨i, l, by rw [p.one, div_one]⟩)))⟩,
    (fr N n d K R J G l S x D h p a b e γ (((o.sat N K _).2.2.2.2.2.1 n a b e γ).1 c)).2 a0 exi_122⟩
end ProjectiveVarieties_1.C.MonomialCoordinates
