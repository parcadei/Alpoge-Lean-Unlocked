import P.ExistsCommonNumberField_M57343

noncomputable section
namespace w_arith.UniformTestBounds.IntermediateFieldValuations_1
open IntermediateField SmoothCurve_1 PolynomialLinearAlgebra_1 has_bounded_polynomial_representation.V Module CategoryTheory AlgebraicGeometry

section
variable {k M : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field M] [Algebra k M] [Mie_100 k M]

theorem is_integral_iff_polynomial_expansion (h : UniformTestBounds.field_extension_type) {t : M} (ht : Transcendental k t) (x : M) :
    IsIntegral (Algebra.adjoin k {t}) x ↔ ∀ Q : PadicComplexValuation k M, Q.1 t ≤ 1 → Q.1 x ≤ 1 := by
  rw [← (h k M ⊤ (fun _ => trivial) t ht).2.2.2.1 x, map_top_eq_generated_subring]
  exact Iff.rfl

theorem pole_eq_reduction_inv (h : UniformTestBounds.field_extension_type) {t : M} (ht : Transcendental k t) (m : ℕ) :
    bounded_degree_values k t m = galois_double_theta_translate (m • (exists_monic_division_degree_bound k t)⁻) := by
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  refine (congrArg (Submodule.span k) (Set.ext fun f => ?_)).trans (Submodule.span_eq _)
  rw [Set.mem_ofPred, is_integral_iff_polynomial_expansion h ht, is_integral_iff_polynomial_expansion h (fun c => ht (IsAlgebraic.inv_iff.1 c)), SetLike.mem_coe,
    mem_divisor_space_iff, ← forall_and]
  refine forall_congr' fun P => ?_
  have p0 : 0 < P.1 t := zero_lt_iff.2 (by simpa using t0)
  rw [Finsupp.smul_apply, WithZero.exp_nsmul, inverse_degree_bound_condition t0 P, map_inv₀, inv_le_one₀ p0, map_div₀, map_pow,
    div_le_one₀ (pow_pos p0 _)]
  rcases lt_trichotomy (P.1 t) 1 with c | c | c
  · simp [c.le, c.not_ge]
  · simp [c]
  · simp [c.le, c.not_ge]

theorem integral_basis_comparison (h : UniformTestBounds.field_extension_type) {g : ℕ} (hg : rational_bivariate_degree_condition k M g) : has_bounded_polynomial_representation.V.prime_matrix_condition_of_siegel_geometry k M = g := by
  obtain ⟨⟨t, ht⟩, hg⟩ := hg
  obtain ⟨ht, _, hg⟩ := hg t ht
  obtain ⟨N, hN⟩ := genus_of_minpoly_criterion (k := k) (F := M)
  obtain ⟨m, h1, h2⟩ := (hg.and (Filter.eventually_ge_atTop N.toNat)).exists
  have hd : (m • (exists_monic_division_degree_bound k t)⁻).degree = m * finrank k⟮t⟯ M := by rw [map_nsmul, degree_eq_finrank ht, nsmul_eq_mul]
  have hp : 0 < finrank k⟮t⟯ M := finrank_pos
  have h3 := hN (m • (exists_monic_division_degree_bound k t)⁻) (by rw [hd]; nlinarith [Int.toNat_le.1 h2])
  rw [pole_eq_reduction_inv h ht] at h1
  rw [hd, lie_residual_commutes] at h3
  have h4 := congrArg (Nat.cast : ℕ → ℤ) h1
  push_cast at h4
  omega

end

variable {F E E' : Type} [Field F] [Field E] [Field E']

theorem exists_basis_change_height_bound [PerfectField E] [Algebra E E'] [Algebra.IsAlgebraic E E'] (C : SmoothCurve_1 E) :
    ∃ (C' : SmoothCurve_1 E') (p : C'.X ⟶ C.X) (i : C.field →+* C'.field) (e : C.FieldValuedPoint → C'.FieldValuedPoint), is_curve_cover p ∧
      C'.prime_matrix_condition_of_siegel_geometry = C.prime_matrix_condition_of_siegel_geometry ∧ (∀ a, i (algebraMap E _ a) = algebraMap E' _ (algebraMap E E' a)) ∧
      adjoin E' (Set.range i) = ⊤ ∧ (∀ x, p ⁻¹' {x.exists_balanced_affine_rescaling} = {(e x).exists_balanced_affine_rescaling}) ∧
      ∀ x (O : ValuationSubring C'.field), Over E' O →
        (O.toSubring = localRing_1 (e x).exists_balanced_affine_rescaling ↔ ∀ f, i f ∈ O ↔ f ∈ localRing_1 x.exists_balanced_affine_rescaling) := by
  obtain ⟨⟨C', p, hp⟩, hC⟩ := sharp_mordell_conjecture_holds_3 E E' C
  obtain ⟨hg, e, he, -⟩ := hC C' p hp
  obtain ⟨i, h1, h2, h3⟩ := core_data_of_valuation_growth.integral_subfield_condition E E' C C' p hp
  obtain ⟨-, u, hu⟩ := core_data_of_valuation_growth.dedekind_domain_data_1 E C
  obtain ⟨-, v, wed_100⟩ := core_data_of_valuation_growth.dedekind_domain_data_1 E' C'
  refine ⟨C', p, i, e, hp, hg, h1, h2, he, fun x O hO => ⟨fun h f => ?_, fun h => ?_⟩⟩
  · have : p (e x).exists_balanced_affine_rescaling = x.exists_balanced_affine_rescaling := (he x).ge rfl
    rw [← this, ← (h3 _ f).1, ← h]
    exact Iff.rfl
  · obtain ⟨y, hy⟩ := v.surjective ⟨O, hO⟩
    have a : O.toSubring = localRing_1 y := by rw [← (wed_100 y).1, hy]
    have b : p y = x.exists_balanced_affine_rescaling := u.injective (Subtype.ext (SetLike.ext fun f => by
      change f ∈ (u _).1.toSubring ↔ f ∈ (u _).1.toSubring
      rw [(hu _).1, (hu _).1, ← h, ← (h3 _ f).1, ← a]
      exact Iff.rfl))
    rw [a, show y = (e x).exists_balanced_affine_rescaling from (he x).le b]

def curve_cover_data [Algebra F E] [Algebra E E'] [Algebra F E'] [IsScalarTower F E E'] {P : Pair F} {m : ℕ}
    (τ : P.MatrixSplittingConditions E m) {C' : SmoothCurve_1 E'} {p : C'.X ⟶ τ.C.X} (e : τ.C.FieldValuedPoint → C'.FieldValuedPoint) (hp : is_curve_cover p)
    (he : ∀ x, p ⁻¹' {x.exists_balanced_affine_rescaling} = {(e x).exists_balanced_affine_rescaling}) : P.MatrixSplittingConditions E' m where
  C := C'
  p := p ≫ τ.p
  x := e τ.x
  y j := e (τ.y j)
  change := by
    have := IsPullback.paste_horiz hp τ.change
    rwa [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq] at this
  point := by rw [Scheme.Hom.comp_apply, show p (e τ.x).exists_balanced_affine_rescaling = τ.x.exists_balanced_affine_rescaling from (he _).ge rfl, τ.point]
  injective j j' h := τ.injective ((core_data_of_valuation_growth.finite_field_data E ⟨τ.C, τ.x, ∅, by simp, by simp⟩ 0).1 (by
    have a : ∀ x, p (e x).exists_balanced_affine_rescaling = x.exists_balanced_affine_rescaling := fun x => (he x).ge rfl
    change (τ.y j).exists_balanced_affine_rescaling = (τ.y j').exists_balanced_affine_rescaling
    rw [← a, ← a (τ.y j')]
    exact congrArg (fun z => p z.exists_balanced_affine_rescaling) h))
  divisor := by
    ext w
    rw [Set.mem_preimage, Scheme.Hom.comp_apply, ← Set.mem_preimage, τ.divisor]
    exact exists_congr fun j => ⟨fun h => ((he _).le h.symm).symm, fun h => ((he _).ge h.symm).symm⟩

theorem coprime_curve_degree_criterion {k : Type} [Field k] [IsAlgClosed k] (C : SmoothCurve_1 k) [Mie_100 k C.field] : ∃ y : C.FieldValuedPoint →
    PadicComplexValuation k C.field, Function.Injective y ∧ ∀ x, (y x).1.valuationSubring.toSubring = localRing_1 x.exists_balanced_affine_rescaling := by
  obtain ⟨-, -, ⟨⟨t, ht⟩, -⟩, e, he⟩ := differential_membership_iff k C
  have : ∀ x, ∃ P : PadicComplexValuation k C.field, ∀ f, f ∈ (e x).1 ↔ P.1 f ≤ 1 := fun x => exists_coefficient_list _ (fun c => by
    obtain ⟨a, ha⟩ := (e x).2.2 t (by rw [c]; trivial)
    rcases (valuation_aeval_lt_one_iff_mem_span _ _).1 ha with d | d
    · exact ht ⟨a, (sub_eq_zero.1 d).symm⟩
    · exact d (by rw [c]; trivial)) (e x).2.1
  choose y hy using this
  refine ⟨y, fun x x' h => e.injective (Subtype.ext (SetLike.ext fun f => by rw [hy, hy, h])), fun x => ?_⟩
  rw [← he]
  exact SetLike.ext fun f => (hy x f).symm

end w_arith.UniformTestBounds.IntermediateFieldValuations_1
