module
public import P.FrameIndexWeight_M53790
import P.DerivationMvPolynomialAeval_M99598

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aeval_mem_larger_subfield {F : Type*} [Field F] {K L : Subfield F} (hKL : K ≤ L) (q : Polynomial K)
    {x : F} (hx : x ∈ L) : Polynomial.aeval x q ∈ L := by
  rw [Polynomial.aeval_eq_sum_range]
  refine L.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact L.mul_mem (hKL (q.coeff i).2) (L.pow_mem hx i)

private theorem derivation_mem_of_algebraic_1 {F : Type*} [Field F] [CharZero F] [Algebra ℚ F]
    (D : Derivation ℚ F F) {K L : Subfield F} (hKL : K ≤ L) (hD : ∀ y ∈ K, D y ∈ L) {x : F} (hxL : x ∈ L)
    (hx : IsAlgebraic K x) : D x ∈ L := by
  classical
  have key : ∀ q : Polynomial K,
      D (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * D x ∈ L := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      have h : D (Polynomial.aeval x (p + q)) - Polynomial.aeval x (Polynomial.derivative (p + q)) * D x =
          (D (Polynomial.aeval x p) - Polynomial.aeval x (Polynomial.derivative p) * D x) +
            (D (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * D x) := by
        simp only [map_add]
        ring
      rw [h]
      exact L.add_mem hp hq
    | monomial n c =>
      have h : D (Polynomial.aeval x (Polynomial.monomial n c)) -
          Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n c)) * D x =
            x ^ n * D (algebraMap K F c) := by
        simp only [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
          Polynomial.derivative_monomial, map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul]
        ring
      rw [h]
      exact L.mul_mem (L.pow_mem hxL n) (hD _ c.2)
  have hint : IsIntegral K x := hx.isIntegral
  have hsep : (minpoly K x).Separable := (minpoly.irreducible hint).separable
  have hp : Polynomial.aeval x (minpoly K x) = 0 := minpoly.aeval K x
  have hd := hsep.aeval_derivative_ne_zero hp
  have h1 := key (minpoly K x)
  rw [hp, map_zero, zero_sub] at h1
  have h2 := L.neg_mem h1
  rw [neg_neg] at h2
  have h3 := L.mul_mem (L.inv_mem (aeval_mem_larger_subfield hKL (Polynomial.derivative (minpoly K x)) hxL)) h2
  rwa [inv_mul_cancel_left₀ hd] at h3

private def derivation_preimage_subfield {F : Type*} [Field F] [Algebra ℚ F] (D : Derivation ℚ F F) (L : Subfield F) :
    Subfield F where
  carrier := {y | y ∈ L ∧ D y ∈ L}
  zero_mem' := ⟨L.zero_mem, by rw [map_zero]; exact L.zero_mem⟩
  one_mem' := ⟨L.one_mem, by rw [Derivation.map_one_eq_zero]; exact L.zero_mem⟩
  add_mem' ha hb := ⟨L.add_mem ha.1 hb.1, by rw [map_add]; exact L.add_mem ha.2 hb.2⟩
  mul_mem' ha hb := ⟨L.mul_mem ha.1 hb.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact L.add_mem (L.mul_mem ha.1 hb.2) (L.mul_mem hb.1 ha.2)⟩
  neg_mem' ha := ⟨L.neg_mem ha.1, by rw [map_neg]; exact L.neg_mem ha.2⟩
  inv_mem' a ha := ⟨L.inv_mem ha.1, by
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact L.mul_mem (L.neg_mem (L.pow_mem (L.inv_mem ha.1) 2)) ha.2⟩

private theorem algebraic_over_relative_coordinate_field (trace_bound_of_entry_bounds : level_algebraic_relation_condition g M) {f : Frame g M}
    (hf : frame_index M f ≠ 0) {y : relative_polynomial g} (hy : y ∈ relative_polynomial_subalgebra g M) :
    IsAlgebraic (Subfield.closure (Set.range fun i => relative_polynomial_of_rank (g := g) M (f i))) y := by
  classical
  set θ : polynomial_grid g → relative_polynomial g := fun i => relative_polynomial_of_rank M (f i) with hθ
  have h_loc_2086 : AnalyticHypotheses.holomorphic_subalgebra.complement_jacobian (fun s => theta_constant (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply hf
    rw [frame_index, combine_polynomial_indices, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (complex_coordinate_domain g : Set (polynomial_grid g → ℂ)) :=
    fun x hx y hy a b ha hb hab => convex_siegel_domain_1 hx hy ha hb hab
  have hR : AlgebraicIndependent ℚ fun s => theta_constant (g := g) M (f s) :=
    (AnalyticHypotheses.holomorphic_subalgebra.algebraic_independent_of_jacobian_ne_zero_1 hconv.isPreconnected h_loc_2086).restrictScalars
      (K := ℂ) (algebraMap ℚ ℂ).injective
  have hF : AlgebraicIndependent ℚ θ :=
    hR.map' (f := IsScalarTower.toAlgHom ℚ (polynomial_index_space_1 g) (relative_polynomial g))
      (IsFractionRing.injective (polynomial_index_space_1 g) (relative_polynomial g))
  obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hy
  have h_loc_5323 : ¬ Transcendental (Algebra.adjoin ℚ (Set.range θ))
      (IsScalarTower.toAlgHom ℚ (polynomial_index_space_1 g) (relative_polynomial g) r) := by
    rw [← hF.option_iff_transcendental]
    intro hind
    let w : Option (polynomial_grid g) → rational_polynomial_subalgebra g M := fun o =>
      o.elim ⟨r, hr⟩ fun s => ⟨theta_constant M (f s), derivation_matrix_mem M _⟩
    have hw : AlgebraicIndependent ℚ w := by
      refine AlgebraicIndependent.of_comp
        ((IsScalarTower.toAlgHom ℚ (polynomial_index_space_1 g) (relative_polynomial g)).comp (rational_polynomial_subalgebra g M).val) ?_
      convert hind using 1
      funext o
      cases o <;> rfl
    have h1 := hw.cardinalMk_le_trdeg.trans trace_bound_of_entry_bounds
    rw [Cardinal.mk_fintype, Fintype.card_option] at h1
    norm_cast at h1
    omega
  obtain ⟨p, hp0, hpx⟩ : IsAlgebraic (Algebra.adjoin ℚ (Set.range θ))
      (IsScalarTower.toAlgHom ℚ (polynomial_index_space_1 g) (relative_polynomial g) r) := not_not.1 h_loc_5323
  set K0 := Subfield.closure (Set.range θ)
  have hle : ∀ z ∈ Algebra.adjoin ℚ (Set.range θ), z ∈ K0 := fun z hz => by
    induction hz using Algebra.adjoin_induction with
    | mem z hz => exact Subfield.subset_closure hz
    | algebraMap q =>
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem K0 q
    | add _ _ _ _ h1 h2 => exact K0.add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact K0.mul_mem h1 h2
  let i : Algebra.adjoin ℚ (Set.range θ) →+* K0 :=
    (algebraMap (Algebra.adjoin ℚ (Set.range θ)) (relative_polynomial g)).codRestrict K0 fun s => hle _ s.2
  have hi : Function.Injective i := fun a b h => Subtype.ext (congrArg Subtype.val h :)
  refine ⟨p.map i, (Polynomial.map_ne_zero_iff hi).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap K0 (relative_polynomial g)).comp i = algebraMap (Algebra.adjoin ℚ (Set.range θ)) (relative_polynomial g) :=
    RingHom.ext fun _ => rfl
  rw [hcomp, ← Polynomial.aeval_def, hpx]

private theorem relative_polynomial_mem_subalgebra_1 (o : Option (Der_100 g M ⊕ Frame g M ⊕
    (Fin g → Der_100 g M))) : relative_polynomial_of_index g M o ∈ relative_polynomial_subalgebra g M := by
  refine Subalgebra.mem_map.2 ⟨_, ?_, rfl⟩
  rcases o with _ | a | f | E
  · exact residue_character_mem_subalgebra M
  · exact derivation_matrix_mem M a
  · exact frame_index_mem_subalgebra M f
  · exact rank_index_mem_subalgebra M E

theorem exists_dual_derivations_preserving_level_field (trace_bound_of_entry_bounds : level_algebraic_relation_condition g M) {f : Frame g M} (hf : frame_index M f ≠ 0) :
    ∃ D : polynomial_grid g → Derivation ℚ (relative_polynomial g) (relative_polynomial g),
      (∀ i j, D i (relative_polynomial_of_rank M (f j)) = if i = j then 1 else 0) ∧
      (∀ i, ∀ x ∈ level_subfield g M, D i x ∈ level_subfield g M) ∧
      ∀ t, ∀ x ∈ level_subfield g M, relative_derivation t x = ∑ i, relative_derivation t (relative_polynomial_of_rank M (f i)) * D i x := by
  classical
  set θ : polynomial_grid g → relative_polynomial g := fun i => relative_polynomial_of_rank M (f i) with hθ
  have : CharZero (relative_polynomial g) := charZero_of_injective_algebraMap (algebraMap ℚ (relative_polynomial g)).injective
  obtain ⟨A, hA⟩ : ∃ A : Matrix (polynomial_grid g) (polynomial_grid g) (relative_polynomial g),
      A = Matrix.of fun t i => relative_derivation t (θ i) := ⟨_, rfl⟩
  have h_loc_4905 : ∀ t i, A t i = relative_derivation t (θ i) := fun t i => by rw [hA, Matrix.of_apply]
  have dif_105 : A.det = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M f) := by
    rw [hA]
    exact combine_indices_algebra_map fun s => theta_constant M (f s)
  have hunit : IsUnit A.det := by
    rw [dif_105]
    exact ((map_ne_zero_iff _ (IsFractionRing.injective (polynomial_index_space_1 g) (relative_polynomial g))).2 hf).isUnit
  have h_loc_5046 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
  have h_loc_24839 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  let D : polynomial_grid g → Derivation ℚ (relative_polynomial g) (relative_polynomial g) := fun i =>
    ∑ t, A⁻¹ i t • relative_derivation t
  have hD : ∀ i x, D i x = ∑ t, A⁻¹ i t * relative_derivation t x := fun i x => by
    simp only [D, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have h_loc_16134 : ∀ i j, D i (θ j) = if i = j then 1 else 0 := fun i j => by
    have h := congrFun (congrFun h_loc_5046 i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [hD, ← h]
    simp only [h_loc_4905]
  refine ⟨D, h_loc_16134, fun i => ?_, fun t x _ => ?_⟩
  · set L := level_subfield g M
    have h_mem_679 : ∀ j, θ j ∈ L := fun j => Subfield.subset_closure ⟨some (Sum.inl (f j)), rfl⟩
    have hK0 : Subfield.closure (Set.range θ) ≤ derivation_preimage_subfield (D i) L := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨h_mem_679 j, ?_⟩
      rw [h_loc_16134]
      split_ifs
      exacts [L.one_mem, L.zero_mem]
    have hT : L ≤ derivation_preimage_subfield (D i) L := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨o, rfl⟩
      have hxL : relative_polynomial_of_index g M o ∈ L := Subfield.subset_closure ⟨o, rfl⟩
      exact ⟨hxL, derivation_mem_of_algebraic_1 (D i) (fun y hy => (hK0 hy).1) (fun y hy => (hK0 hy).2) hxL
        (algebraic_over_relative_coordinate_field trace_bound_of_entry_bounds hf (relative_polynomial_mem_subalgebra_1 o))⟩
    exact fun x hx => (hT hx).2
  · calc relative_derivation t x = ∑ s, (A * A⁻¹) t s * relative_derivation s x := by
          rw [h_loc_24839]
          simp [Matrix.one_apply]
      _ = ∑ i, relative_derivation t (θ i) * D i x := by
          simp only [Matrix.mul_apply, hD, Finset.mul_sum, Finset.sum_mul, mul_assoc, h_loc_4905]
          exact Finset.sum_comm

end w_arith.AbelianHeights_1.PolynomialRelations_11
