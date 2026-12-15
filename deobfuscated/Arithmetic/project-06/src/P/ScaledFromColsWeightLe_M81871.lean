module
public import P.MemIffSupportWeightLe_M28137

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialSLRepresentation
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {A : Type} [CommRing A]

variable (p) in
def scaled_from_cols_weight_le (I J L : Mat_100 dep) : ℤ := (D p ℤ J (monomial L 1)).coeff I

theorem coeff_derivative_monomial_eq_scaled_block_height (I J L : Mat_100 dep) : (D p A J (monomial L 1)).coeff I = (scaled_from_cols_weight_le p I J L : A) := by
  have h := differential_relation_under_embedding (p := p) (Int.castRingHom A) J (monomial L (1 : ℤ))
  rw [map_monomial, map_one] at h
  rw [h, coeff_map]
  rfl

theorem weight_balance_of_nonzero_coeff [DecidableEq ι] {I J L : Mat_100 dep} (h : scaled_from_cols_weight_le p I J L ≠ 0) : exists_ring_maps_with_nilpotent_images p L = exists_ring_maps_with_nilpotent_images p I + exists_ring_maps_with_nilpotent_images p J := by
  obtain ⟨b, hb, hw⟩ := exists_support_of_derivative_support (p := p) (mem_support_iff.mpr h)
  have : b = L := by simpa [support_monomial] using hb
  rwa [this] at hw

theorem commute_of_scalar_on_weight_spaces (I J L : Mat_100 dep) : scaled_from_cols_weight_le p I J L = scaled_from_cols_weight_le p J I L := by
  unfold scaled_from_cols_weight_le
  rw [← constant_coeff_atlas_polynomial (p := p) I, ← constant_coeff_atlas_polynomial (p := p) J, ← Module.End.mul_apply, ← Module.End.mul_apply,
    (derivatives_commute I J).eq]

theorem coeff_operator_eq_sum (I J : Mat_100 dep) (Q : Pol_101 A dep) {s : Finset (Mat_100 dep)} (hs : Q.support ⊆ s) :
    (D p A J Q).coeff I = ∑ L ∈ s, scaled_from_cols_weight_le p I J L • Q.coeff L := by
  have hQ : Q = ∑ L ∈ s, Q.coeff L • monomial L (1 : A) := by
    conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero]]
    exact Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hQ]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, coeff_derivative_monomial_eq_scaled_block_height, smul_eq_mul, zsmul_eq_mul, mul_comm]

section points
variable {S : Type} [CommRing S] [Algebra A S]

omit [Fact p.Prime] in
theorem coeff_eq_sum_support (z : WittCoordinateLift p ι S) (Q : Pol_101 A dep) {s : Finset (Mat_100 dep)} (hs : Q.support ⊆ s) :
    ev A dep z Q = ∑ I ∈ s, Q.coeff I • ev A dep z (monomial I 1) := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero], map_sum]
  exact Finset.sum_congr rfl fun L _ => by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem eval_monomial_base_change {B : Type} [CommRing B] [Algebra B S] (y : WittCoordinateLift p ι A) (I : Mat_100 dep) :
    ev B dep (WittCoordinateLift.map (algebraMap A S) y) (monomial I 1) = algebraMap A S (ev A dep y (monomial I 1)) := by
  simp [ev, aeval_monomial, WittCoordinateLift.map, map_finsuppProd]

theorem witt_eval_zero_eq_constant_coeff (Q : Pol_101 A dep) : ev A dep (0 : WittCoordinateLift p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have h := map_coordinate_eval (Algebra.ofId A S) (0 : WittCoordinateLift p ι A) Q
  have h0 : WittCoordinateLift.map (Algebra.ofId A S : A →+* S) (0 : WittCoordinateLift p ι A) = 0 := by
    funext l
    exact map_zero _
  rw [h0, finite_place_approximation] at h
  exact h.symm

theorem derivative_eq_coeff_mul {T : Pol_101 A dep}
    (h : ∀ x y : WittCoordinateLift p ι (Pol_101 (Pol_101 A dep) dep), ev A dep (x + y) T = ev A dep x T * ev A dep y T) (I : Mat_100 dep) :
    D p A I T = C (T.coeff I) * T := by
  have h1 : ev A dep (WittCoordinateLift.map (C : Pol_101 A dep →+* Pol_101 (Pol_101 A dep) dep) (exists_universal_support_polynomial p dep A)) T = C T := by
    have := map_coordinate_eval (IsScalarTower.toAlgHom A (Pol_101 A dep) (Pol_101 (Pol_101 A dep) dep)) (exists_universal_support_polynomial p dep A) T
    rw [eval_elimination_coordinate] at this
    exact this.symm
  have h2 : ev A dep (exists_universal_support_polynomial p dep (Pol_101 A dep)) T = MvPolynomial.map C T := by
    have : ev A dep (exists_universal_support_polynomial p dep (Pol_101 A dep)) = mapAlgHom (Algebra.ofId A (Pol_101 A dep)) := by
      refine algHom_ext fun v => ?_
      rw [ev_variable]
      simp [exists_universal_support_polynomial, v.2]
      rfl
    rw [this]
    rfl
  rw [derivation_eq_sum_pderiv_1, eventually_distance_bound_of_rationality, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]

theorem eval_add_eq_mul_1 {T : Pol_101 A dep} (h : ∀ I, D p A I T = C (T.coeff I) * T) (x y : WittCoordinateLift p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  classical
  rw [exists_eval_sub_eq_sum x y T (s := (eventually_distance_bound_of_rationality p dep A T).support ∪ T.support) Finset.subset_union_left,
    coeff_eq_sum_support y T (s := (eventually_distance_bound_of_rationality p dep A T).support ∪ T.support) Finset.subset_union_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h, ← smul_eq_C_mul, map_smul, smul_mul_assoc, mul_smul_comm]

end points

theorem mul_mono_mem_span {K E : Type} [CommRing K] [Ring E] [Algebra K E] {s s' : Set E} {M : Submodule K E}
    (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M) {x y : E} (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s') :
    x * y ∈ M := by
  have := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_le.mpr ?_ this
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

theorem mem_of_valuation_approximation_sum [DecidableEq ι] {K E : Type} [CommRing K] [AddCommGroup E] [Module K E] {M : Submodule K E}
    (I J : Mat_100 dep) (s : Finset (Mat_100 dep)) {t : Mat_100 dep → E} (h : ∀ L, exists_ring_maps_with_nilpotent_images p L = exists_ring_maps_with_nilpotent_images p I + exists_ring_maps_with_nilpotent_images p J → t L ∈ M) :
    ∑ L ∈ s, scaled_from_cols_weight_le p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  by_cases h0 : scaled_from_cols_weight_le p I J L = 0
  · rw [h0, zero_smul]
    exact M.zero_mem
  · exact zsmul_mem (h L (weight_balance_of_nonzero_coeff h0)) _

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialSLRepresentation
