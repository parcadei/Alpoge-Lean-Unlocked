module
public import P.MemIffSupportWeightLe_M28137

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialSLRepresentation
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {A : Type} [CommRing A]

variable (p) in
def scaled_from_cols_weight_le (I J L : Mat_100 dep) : ℤ := (D p ℤ J (monomial L 1)).coeff I

theorem coeff_derivative_monomial_eq_scaled_block_height (I J L : Mat_100 dep) :
    (D p A J (monomial L 1)).coeff I = (scaled_from_cols_weight_le p I J L : A) := by
  rw [← map_one (Int.castRingHom A), ← map_monomial, differential_relation_under_embedding, coeff_map, scaled_from_cols_weight_le, eq_intCast]

theorem weight_balance_of_nonzero_coeff [DecidableEq ι] {I J L : Mat_100 dep} (h : scaled_from_cols_weight_le p I J L ≠ 0) :
    exists_ring_maps_with_nilpotent_images p L = exists_ring_maps_with_nilpotent_images p I + exists_ring_maps_with_nilpotent_images p J := by
  have hI : I ∈ (D p ℤ J (monomial L (1 : ℤ))).support := mem_support_iff.mpr h
  obtain ⟨b, hb, e⟩ := exists_support_of_derivative_support (p := p) hI
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)] at e

theorem commute_of_scalar_on_weight_spaces (I J L : Mat_100 dep) : scaled_from_cols_weight_le p I J L = scaled_from_cols_weight_le p J I L := by
  have e := congrArg (fun E => constantCoeff (E (monomial L (1 : ℤ))))
    (derivatives_commute (p := p) (K := ℤ) I J).eq
  simp only [Module.End.mul_apply, constant_coeff_atlas_polynomial] at e
  exact e

private theorem sum_supported_monomials_eq_self (Q : Pol_101 A dep) {s : Finset (Mat_100 dep)} (hs : Q.support ⊆ s) :
    ∑ L ∈ s, Q.coeff L • monomial L (1 : A) = Q := calc
  _ = ∑ L ∈ s, monomial L (Q.coeff L) :=
    Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  _ = ∑ L ∈ Q.support, monomial L (Q.coeff L) :=
    (Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, monomial_zero]).symm
  _ = Q := Q.as_sum.symm

theorem coeff_operator_eq_sum (I J : Mat_100 dep) (Q : Pol_101 A dep) {s : Finset (Mat_100 dep)} (hs : Q.support ⊆ s) :
    (D p A J Q).coeff I = ∑ L ∈ s, scaled_from_cols_weight_le p I J L • Q.coeff L := by
  conv_lhs => rw [← sum_supported_monomials_eq_self Q hs]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, coeff_derivative_monomial_eq_scaled_block_height, zsmul_eq_mul, smul_eq_mul, mul_comm]

section points
variable {S : Type} [CommRing S] [Algebra A S]

omit [Fact p.Prime] in
theorem coeff_eq_sum_support (z : WittCoordinateLift p ι S) (Q : Pol_101 A dep) {s : Finset (Mat_100 dep)} (hs : Q.support ⊆ s) :
    ev A dep z Q = ∑ I ∈ s, Q.coeff I • ev A dep z (monomial I 1) := by
  conv_lhs => rw [← sum_supported_monomials_eq_self Q hs]
  exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun I _ => map_smul _ _ _)

theorem eval_monomial_base_change {B : Type} [CommRing B] [Algebra B S] (y : WittCoordinateLift p ι A) (I : Mat_100 dep) :
    ev B dep (WittCoordinateLift.map (algebraMap A S) y) (monomial I 1) =
      algebraMap A S (ev A dep y (monomial I 1)) := by
  simp only [ev, aeval_monomial, map_one, one_mul, map_finsuppProd, map_pow, WittCoordinateLift.map,
    WittVector.map_coeff]

theorem witt_eval_zero_eq_constant_coeff (Q : Pol_101 A dep) :
    ev A dep (0 : WittCoordinateLift p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have e : ev A dep (0 : WittCoordinateLift p ι S) = (Algebra.ofId A S).comp (ev A dep (0 : WittCoordinateLift p ι A)) :=
    algHom_ext fun v => by simp [ev_variable]
  rw [e, AlgHom.comp_apply, finite_place_approximation, Algebra.ofId_apply]

theorem derivative_eq_coeff_mul {T : Pol_101 A dep}
    (h : ∀ x y : WittCoordinateLift p ι (Pol_101 (Pol_101 A dep) dep), ev A dep (x + y) T = ev A dep x T * ev A dep y T)
    (I : Mat_100 dep) : D p A I T = C (T.coeff I) * T := by
  have h1 : ev A dep (WittCoordinateLift.map (C : Pol_101 A dep →+* Pol_101 (Pol_101 A dep) dep) (exists_universal_support_polynomial p dep A)) T = C T := by
    let φ := IsScalarTower.toAlgHom A (Pol_101 A dep) (Pol_101 (Pol_101 A dep) dep)
    exact (map_coordinate_eval φ (exists_universal_support_polynomial p dep A) T).symm.trans (congrArg φ (eval_elimination_coordinate T))
  have h2 : ev A dep (exists_universal_support_polynomial p dep (Pol_101 A dep)) T = MvPolynomial.map C T := by
    have e := eval_elimination_coordinate (p := p) (MvPolynomial.map (algebraMap A (Pol_101 A dep)) T)
    rw [ev, aeval_map_algebraMap] at e
    exact e
  rw [derivation_eq_sum_pderiv_1, eventually_distance_bound_of_rationality, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]

theorem eval_add_eq_mul_1 {T : Pol_101 A dep} (h : ∀ I, D p A I T = C (T.coeff I) * T) (x y : WittCoordinateLift p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  classical
  have h₁ : (eventually_distance_bound_of_rationality p dep A T).support ⊆ (eventually_distance_bound_of_rationality p dep A T).support ∪ T.support :=
    Finset.subset_union_left
  have h₂ : T.support ⊆ (eventually_distance_bound_of_rationality p dep A T).support ∪ T.support := Finset.subset_union_right
  rw [exists_eval_sub_eq_sum x y T h₁, coeff_eq_sum_support y T h₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h I, map_mul, algHom_C, Algebra.smul_def]
  ring

end points

theorem mul_mono_mem_span {K E : Type} [CommRing K] [Ring E] [Algebra K E] {s s' : Set E}
    {M : Submodule K E} (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M) {x y : E}
    (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s') : x * y ∈ M := by
  have hM : Submodule.span K s * Submodule.span K s' ≤ M := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact h a ha b hb
  exact hM (Submodule.mul_mem_mul hx hy)

theorem mem_of_valuation_approximation_sum [DecidableEq ι] {K E : Type} [CommRing K] [AddCommGroup E] [Module K E]
    {M : Submodule K E} (I J : Mat_100 dep) (s : Finset (Mat_100 dep)) {t : Mat_100 dep → E}
    (h : ∀ L, exists_ring_maps_with_nilpotent_images p L = exists_ring_maps_with_nilpotent_images p I + exists_ring_maps_with_nilpotent_images p J → t L ∈ M) : ∑ L ∈ s, scaled_from_cols_weight_le p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  rcases eq_or_ne (scaled_from_cols_weight_le p I J L) 0 with h0 | h0
  · simp [h0]
  · exact zsmul_mem (h L (weight_balance_of_nonzero_coeff h0)) _

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialSLRepresentation
