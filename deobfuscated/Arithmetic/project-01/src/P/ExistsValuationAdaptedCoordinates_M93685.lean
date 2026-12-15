import P.SquareCornerBounds_M25158
import P.ExistsIntermediateFieldWithIndepGenera_M56639

namespace ind_102.ValuationExtension_10

open Polynomial Module IntermediateField

variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {P : Subfield Ω} {P' : Subfield Ω'}
  {O : ValuationSubring P} {O' : ValuationSubring P'}

theorem RationalBoxApproximation.tower_1 (S : RationalBoxApproximation O O') {ι κ : Type} {b : ι → S.A} (hb : LinearIndependent S.k b)
    {c : κ → Ω} (hc : LinearIndependent S.K c) :
    LinearIndependent P fun x : ι × κ => S.a (b x.1) * c x.2 :=
  linearIndependent_smul (b := fun i => (⟨S.a (b i), S.approximation_mem_field _⟩ : S.K))
    (LinearIndependent.of_comp S.K.val.toLinearMap (S.disjoint_span_image_1 _ _ hb)) hc

theorem linear_extension_comparison (S : RationalBoxApproximation O O') {T κ : Type} [CommRing T] [Algebra S.A T] [Countable κ]
    (c : Basis κ S.A T) {τ : T →+* Ω} {τ' : T →+* Ω'}
    (h : ∀ y, τ (algebraMap S.A T y) = S.a y) (h' : ∀ y, τ' (algebraMap S.A T y) = S.a' y)
    (hc : LinearIndependent S.K fun i => τ (c i))
    (hc' : LinearIndependent S.symm.K fun i => τ' (c i)) (t : T) :
    ∃ S₁ φ, Le S S₁ φ ∧ τ t ∈ Set.range S₁.a := by
  let _ : Algebra S.k T := ((algebraMap S.A T).comp (algebraMap S.k S.A)).toAlgebra
  have : IsScalarTower S.k S.A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let b := Basis.ofVectorSpace S.k S.A
  obtain ⟨S₁, ψ, h1, h2, -⟩ := hom_agree_on_base S.mat (τ := τ) (τ' := τ')
    (fun c => (h _).trans (S.comm c)) (fun c => (h' _).trans (S.comm' c)) (b.smulTower c)
    (by simpa only [Basis.smulTower_apply, Algebra.smul_def, map_mul, h] using!
      S.tower_1 b.linearIndependent hc)
    (by simpa only [Basis.smulTower_apply, Algebra.smul_def, map_mul, h'] using!
      S.symm.tower_1 b.linearIndependent hc')
  exact ⟨S₁, ψ.comp (algebraMap S.A T), ⟨fun y => (h1 _).trans (h y), fun y => (h2 _).trans (h' y)⟩,
    ψ t, h1 t⟩

theorem linear_independent_pow_of_transcendental {K : Type} [Field K] [Algebra K Ω] {x : Ω} (hx : Transcendental K x) :
    LinearIndependent K fun i : ℕ => x ^ i := by
  exact linear_independent_congr ((basisMonomials K).linearIndependent.map' (aeval x).toLinearMap
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hx))) fun i => by simp

theorem exists_extension_containing_transcendental (S : RationalBoxApproximation O O') {x : Ω} (hx : Transcendental S.K x) {x' : Ω'}
    (hx' : Transcendental S.symm.K x') : ∃ S₁ φ, Le S S₁ φ ∧ x ∈ Set.range S₁.a := by
  simpa using linear_extension_comparison S (basisMonomials S.A) (τ := eval₂RingHom S.a x)
    (τ' := eval₂RingHom S.a' x') (by simp) (by simp) (by simpa using linear_independent_pow_of_transcendental hx)
    (by simpa using linear_independent_pow_of_transcendental hx') X

theorem RationalBoxApproximation.residue_degree_eq_finrank_of_surjective (S : RationalBoxApproximation O O') {x : Ω} (hx : IsIntegral S.K x) {g g' : S.A[X]}
    (h : (g * g').map S.a = (minpoly S.K x).map (algebraMap S.K Ω)) (h0 : g.natDegree ≠ 0) :
    g'.natDegree = 0 := by
  let a : S.A →+* S.K := S.a.codRestrict S.K S.approximation_mem_field
  have h1 : minpoly S.K x = g.map a * g'.map a :=
    map_injective _ (algebraMap S.K Ω).injective (by
      rw [← h, ← Polynomial.map_mul, Polynomial.map_map]; rfl)
  rcases (minpoly.irreducible hx).isUnit_or_isUnit h1 with h2 | h2
  · exact absurd ((natDegree_map a).symm.trans (natDegree_eq_zero_of_isUnit h2)) h0
  · exact (natDegree_map a).symm.trans (natDegree_eq_zero_of_isUnit h2)

variable {p : ℕ} [Fact p.Prime] (h : PadicValuationRingConditions p O) (h' : PadicValuationRingConditions p O') (hr : RootedValuationFamily O) (hr' : RootedValuationFamily O')
include h h' hr hr'

theorem exists_symplectic_inverse_pair [IsAlgClosed Ω'] (S₀ : RationalBoxApproximation O O') {x : Ω} (hx : IsIntegral S₀.K x) :
    ∃ S₁ φ, Le S₀ S₁ φ ∧ x ∈ Set.range S₁.a := by
  obtain ⟨S, φ, h1, g, h2⟩ := exists_polynomial_lift_1 h h' hr' S₀ ((minpoly S₀.K x).map (algebraMap _ Ω))
    fun n => by rw [coeff_map]; exact SetLike.coe_mem _
  rw [← h1.K] at hx h2
  have hg : g.Monic := S.a.injective.monic_map_iff.2 (h2 ▸ (minpoly.monic hx).map _)
  have hd : g.natDegree = (minpoly S.K x).natDegree := by
    rw [← natDegree_map S.a, h2, natDegree_map]
  have h3 : g.eval₂ S.a x = 0 := by
    rw [← eval_map, h2, eval_map_algebraMap, minpoly.aeval]
  obtain ⟨x', h4⟩ := IsAlgClosed.exists_eval₂_eq_zero S.a' g
    (natDegree_pos_iff_degree_pos.1 (hd ▸ minpoly.natDegree_pos hx)).ne'
  let a' : S.A →+* S.symm.K := S.a'.codRestrict S.symm.K S.symm.approximation_mem_field
  have h5 : aeval x' (g.map a') = 0 := by
    rw [aeval_def, eval₂_map]
    exact h4
  have hx' : IsIntegral S.symm.K x' := ⟨g.map a', hg.map _, h5⟩
  have hd' : g.natDegree = (minpoly S.symm.K x').natDegree := by
    obtain ⟨q, hq⟩ := minpoly.dvd _ _ h5
    obtain ⟨S₂, ψ, e1, u, e2⟩ := exists_polynomial_lift_1 h' h hr S.symm
      ((minpoly S.symm.K x').map (algebraMap _ Ω')) fun n => by
        rw [coeff_map]; exact SetLike.coe_mem _
    obtain ⟨S₃, χ, spe_100, v, finite_prime_condition_of_max_valuation_diff⟩ := exists_polynomial_lift_1 h' h hr S₂ (q.map (algebraMap _ Ω')) fun n => by
      rw [coeff_map, e1.K]; exact SetLike.coe_mem _
    have integral_polynomial_hypothesis_of_aux_conditions := e1.trans spe_100
    have eval_zero_combination_eq_sq : u.map χ * v = g.map (χ.comp ψ) := map_injective _ S₃.a.injective (by
      rw [Polynomial.map_mul, Polynomial.map_map,
        show S₃.a.comp χ = S₂.a from RingHom.ext spe_100.left, e2, finite_prime_condition_of_max_valuation_diff, ← Polynomial.map_mul, ← hq,
        Polynomial.map_map]
      exact (congrArg (Polynomial.map · g) (RingHom.ext fun y => (integral_polynomial_hypothesis_of_aux_conditions.left y).symm)).trans
        (Polynomial.map_map _ _ _).symm)
    have h_loc_14860 : S₃.symm.K = S.K := integral_polynomial_hypothesis_of_aux_conditions.symm.K
    have differential_control_of_integrality : (u.map χ).natDegree = (minpoly S.symm.K x').natDegree := by
      rw [natDegree_map, ← natDegree_map S₂.a, e2, natDegree_map]
    have field_condition_of_matrix_valuation := S₃.symm.residue_degree_eq_finrank_of_surjective (x := x) (h_loc_14860 ▸ hx) (g := u.map χ) (g' := v) (by
      rw [h_loc_14860, ← h2]
      exact (congrArg _ eval_zero_combination_eq_sq).trans ((Polynomial.map_map _ _ _).trans
        (congrArg (Polynomial.map · g) (RingHom.ext integral_polynomial_hypothesis_of_aux_conditions.right))))
      (differential_control_of_integrality ▸ (minpoly.natDegree_pos hx').ne')
    have frame_sub_ne_zero := mul_ne_zero_iff.1 (eval_zero_combination_eq_sq ▸ (hg.map (χ.comp ψ)).ne_zero : u.map χ * v ≠ 0)
    have h_loc_8636 := (natDegree_mul frame_sub_ne_zero.1 frame_sub_ne_zero.2).symm.trans
      ((congrArg natDegree eval_zero_combination_eq_sq).trans (natDegree_map (χ.comp ψ)))
    exact h_loc_8636.symm.trans ((congrArg _ field_condition_of_matrix_valuation).trans differential_control_of_integrality)
  obtain ⟨S₁, ψ, abv_100, h7⟩ := linear_extension_comparison S (AdjoinRoot.powerBasis' hg).basis
    (τ := AdjoinRoot.lift S.a x h3) (τ' := AdjoinRoot.lift S.a' x' h4)
    (fun _ => AdjoinRoot.lift_of _) (fun _ => AdjoinRoot.lift_of _)
    (by
      simpa [PowerBasis.basis_eq_pow, Function.comp_def] using!
        (linearIndependent_pow (K := S.K) x).comp (Fin.cast hd) (Fin.cast_injective _))
    (by
      simpa [PowerBasis.basis_eq_pow, Function.comp_def] using!
        (linearIndependent_pow (K := S.symm.K) x').comp (Fin.cast hd') (Fin.cast_injective _))
    (AdjoinRoot.root g)
  exact ⟨S₁, _, h1.toLe.trans abv_100, by simpa using h7⟩

theorem con_101 [IsAlgClosed Ω']
    (hl : ∀ a : ℕ → Ω', ∃ x : Ω', Transcendental (Subfield.closure (P' ∪ Set.range a)) x)
    (S : RationalBoxApproximation O O') (x : Ω) : ∃ S₁ φ, Le S S₁ φ ∧ x ∈ Set.range S₁.a := by
  by_cases hx : IsAlgebraic S.K x
  · exact exists_symplectic_inverse_pair h h' hr hr' S hx.isIntegral
  · obtain ⟨e, he⟩ := exists_surjective_nat S.A
    obtain ⟨x', hx'⟩ := hl (S.a' ∘ e)
    have h1 : Subfield.closure (P' ∪ Set.range (S.a' ∘ e)) = S.symm.K.toSubfield := by
      rw [he.range_comp]
      exact congrArg (fun s => Subfield.closure (s ∪ _)) Subtype.range_coe.symm
    rw [h1] at hx'
    exact exists_extension_containing_transcendental S hx hx'

omit h h' hr hr' in
theorem ring_expr_eval_map {A : Type} [Field A] (a : A →+* Ω) (u : ℕ → A) (t : RingExpr) :
    t.eval (fun i => a (u i)) = a (t.eval u) := by
  induction t <;> simp [RingExpr.eval, *]

omit h h' hr hr' in
theorem RationalBoxApproximation.exists_valuation_adapted_coordinates (S : RationalBoxApproximation O O') {t : S.A} (ht : S.a t ∈ P) : S.a' t ∈ P' := by
  obtain ⟨c, rfl⟩ := S.disjoint_span_image_1.pow_mul_mem_of_span_mul_le ht
  exact S.comm' c ▸ (S.f' c).2

omit h h' hr hr' in
theorem RationalBoxApproximation.int (S : RationalBoxApproximation O O') {t : S.A} (ht : S.a t ∈ Subtype.val '' (O : Set P)) :
    S.a' t ∈ Subtype.val '' (O' : Set P') := by
  obtain ⟨y, h1, h2⟩ := ht
  obtain ⟨c, rfl⟩ := S.disjoint_span_image_1.pow_mul_mem_of_span_mul_le (h2 ▸ y.2 : S.a t ∈ P)
  obtain rfl : y = S.f c := Subtype.ext (h2.trans (S.comm c))
  exact ⟨_, (S.mat.int c).1 h1, (S.comm' c).symm⟩

theorem formal_point_lift_extension [IsAlgClosed Ω] [IsAlgClosed Ω']
    (hl : ∀ a : ℕ → Ω, ∃ x : Ω, Transcendental (Subfield.closure (P ∪ Set.range a)) x)
    (hl' : ∀ a : ℕ → Ω', ∃ x : Ω', Transcendental (Subfield.closure (P' ∪ Set.range a)) x)
    (φ : FormalPointLift) (S : RationalBoxApproximation O O') (u : ℕ → S.A) :
    (φ.PolynomialTraceRealization P (Subtype.val '' (O : Set P)) fun i => S.a (u i)) ↔
      φ.PolynomialTraceRealization P' (Subtype.val '' (O' : Set P')) fun i => S.a' (u i) := by
  induction φ generalizing S with
  | eq a b => simp only [FormalPointLift.PolynomialTraceRealization, ring_expr_eval_map, S.a.injective.eq_iff, S.a'.injective.eq_iff]
  | base a =>
    simp only [FormalPointLift.PolynomialTraceRealization, ring_expr_eval_map]
    exact ⟨S.exists_valuation_adapted_coordinates, S.symm.exists_valuation_adapted_coordinates⟩
  | int a =>
    simp only [FormalPointLift.PolynomialTraceRealization, ring_expr_eval_map]
    exact ⟨S.int, S.symm.int⟩
  | not φ ih => exact not_congr (ih S u)
  | and φ ψ ih ih' => exact and_congr (ih S u) (ih' S u)
  | exists_polynomial_lift_with_support l φ ih => exact ih S _
  | ex φ ih =>
    have key : ∀ S₁ ψ, Le S S₁ ψ → ∀ y : S₁.A,
        (φ.PolynomialTraceRealization P (Subtype.val '' (O : Set P)) fun i => Nat.casesOn i (S₁.a y) fun i => S.a (u i)) ↔
          φ.PolynomialTraceRealization P' (Subtype.val '' (O' : Set P'))
            fun i => Nat.casesOn i (S₁.a' y) fun i => S.a' (u i) := fun S₁ ψ h1 y => by
      convert ih S₁ (fun i => Nat.casesOn i y fun i => ψ (u i)) using 2 <;> funext i <;> cases i <;>
        simp [h1.left, h1.right]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨S₁, ψ, h1, y, rfl⟩ := con_101 h h' hr hr' hl' S x
      exact ⟨_, (key S₁ ψ h1 y).1 hx⟩
    · rintro ⟨x, hx⟩
      obtain ⟨S₁, ψ, h1, y, rfl⟩ := con_101 h' h hr' hr hl S.symm x
      exact ⟨_, (key S₁.symm ψ ⟨h1.2, h1.1⟩ y).2 hx⟩

omit h h' hr hr' in
theorem trace_realization_zero_iff {P O : Set Ω} {P' O' : Set Ω'} (h : RelationCountingBound p P O)
    (h' : RelationCountingBound p P' O') (φ : FormalPointLift) :
    (φ.PolynomialTraceRealization P O fun _ => 0) ↔ φ.PolynomialTraceRealization P' O' fun _ => 0 := by
  obtain ⟨_, P, O, rfl, rfl, h1, h2, h3⟩ := h
  obtain ⟨_, P', O', rfl, rfl, h_loc_21736, h2', h_loc_24669⟩ := h'
  have := h1.char
  have := h_loc_21736.char
  obtain ⟨S, -⟩ := hom_agree_on_base (valued_embeddings_agree_on_rationals h1 h_loc_21736 (Rat.castHom P) (Rat.castHom P'))
    (τ := P.subtype.comp (Rat.castHom P)) (τ' := P'.subtype.comp (Rat.castHom P'))
    (fun _ => rfl) (fun _ => rfl) (Basis.singleton Unit ℚ)
    (linearIndependent_unique_iff.2 (by simp)) (linearIndependent_unique_iff.2 (by simp))
  simpa using formal_point_lift_extension h1 h_loc_21736 h2 h2' h3 h_loc_24669 φ S fun _ => 0

end ind_102.ValuationExtension_10

namespace ind_102

theorem trace_realization_zero_iff {p : ℕ} [Fact p.Prime] {Ω Ω' : Type} [Field Ω] [Field Ω'] {P O : Set Ω}
    {P' O' : Set Ω'} (h : RelationCountingBound p P O) (h' : RelationCountingBound p P' O') (φ : FormalPointLift) :
    (φ.PolynomialTraceRealization P O fun _ => 0) ↔ φ.PolynomialTraceRealization P' O' fun _ => 0 :=
  ValuationExtension_10.trace_realization_zero_iff h h' φ

end ind_102
