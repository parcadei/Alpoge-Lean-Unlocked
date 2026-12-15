import P.WittCoefficientConditionOfVariables_M10652
import P.SupportPolynomialTopCoeff_M21585
import P.MatrixMeasureMulLe_M23272

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.exists_symplectic_action_with_shift.Core (MonicPlaneModel)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

namespace PolynomialSubstitution_10

def witt_scalar_polynomial (p m : ℕ) {ι S : Type} [CommRing S] (r : S) : Pol_101 S fun _ : Option ι => m + 1 :=
  C r * coordinate_polynomial_atlas_hypotheses m none ^ p ^ m

lemma witt_scalar_pow_identity {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S]
    (hδ : δ = 0 ∨ δ = 1) (a : S) :
    ((δ : Pol_101 S fun _ : Option ι => m + 1) * C a * coordinate_polynomial_atlas_hypotheses m none) ^ p ^ m =
      witt_scalar_polynomial p m (ι := ι) ((δ : S) * a ^ p ^ m) := by
  have projection_intertwines_matrix : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h_mem_1783 : ((δ : Pol_101 S fun _ : Option ι => m + 1)) ^ p ^ m = δ := by
    rcases hδ with h | h <;> simp [h, zero_pow projection_intertwines_matrix]
  rw [mul_pow, mul_pow, h_mem_1783, witt_scalar_polynomial, map_mul, map_pow, map_natCast]

lemma one_add_witt_scalar_pow_identity {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (a : S) :
    (1 + (δ : Pol_101 S fun _ : Option ι => m + 1) * C a * coordinate_polynomial_atlas_hypotheses m none) ^ p ^ m =
      1 + witt_scalar_polynomial p m (ι := ι) ((δ : S) * a ^ p ^ m) := by
  rw [add_pow_char_pow, one_pow, witt_scalar_pow_identity hδ]

lemma frobenius_power_binomial_expansion {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (a : S) (n : ℕ) :
    (∑ i ∈ Finset.range n, (-((δ : Pol_101 S fun _ : Option ι => m + 1) * C a * coordinate_polynomial_atlas_hypotheses m
        none)) ^ i) ^ p ^ m =
      ∑ i ∈ Finset.range n, (-witt_scalar_polynomial p m (ι := ι) ((δ : S) * a ^ p ^ m)) ^ i := by
  rw [← iterateFrobenius_def (R := Pol_101 S fun _ : Option ι => m + 1) (p := p) (n := m), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, map_neg, iterateFrobenius_def, witt_scalar_pow_identity hδ]

lemma witt_auxiliary_first_coeff_pow {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (u u₁ : WittVector p S) (hu : u * u₁ = 1) (N : ℕ) :
    (witt_auxiliary_term p m ι u δ).coeff 0 ^ (N * p ^ m) = C (u.coeff 0 ^ (N * p ^ m)) *
      (1 + witt_scalar_polynomial p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ N := by
  have h_loc_2716 : u.coeff 0 * u₁.coeff 0 = 1 := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu
    simpa only [map_mul, map_one, WittVector.constantCoeff_apply] using this
  have h0 : (witt_auxiliary_term p m ι u δ).coeff 0 = C (u.coeff 0) *
      (1 + (δ : Pol_101 S fun _ : Option ι => m + 1) * C (u₁.coeff 0) * coordinate_polynomial_atlas_hypotheses m none) := by
    rw [← WittVector.constantCoeff_apply]
    simp only [witt_auxiliary_term, map_add, map_mul, map_natCast, WittVector.constantCoeff_apply,
      WittVector.map_coeff, universal_polynomial_coeff_zero]
    have : C (u.coeff 0) * C (u₁.coeff 0) = (1 : Pol_101 S fun _ : Option ι => m + 1) := by
      rw [← map_mul, h_loc_2716, map_one]
    linear_combination (-(δ : Pol_101 S fun _ : Option ι => m + 1) * coordinate_polynomial_atlas_hypotheses m none) * this
  rw [h0, mul_pow, map_pow]
  congr 1
  rw [mul_comm N, pow_mul, one_add_witt_scalar_pow_identity hδ]

lemma deformed_witt_first_coeff {p : ℕ} [Fact p.Prime] {m δ n : ℕ} {ι S : Type} [CommRing S]
    (x : WittCoordinateLift p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (l : ι) :
    (deform_witt_coordinates p m x u₁ e δ n l).coeff 0 = C ((x l).coeff 0) *
      ((1 + (δ : Pol_101 S fun _ : Option ι => m + 1) * C (u₁.coeff 0) * coordinate_polynomial_atlas_hypotheses m none) ^ (e l).toNat *
        (∑ i ∈ Finset.range n, (-((δ : Pol_101 S fun _ : Option ι => m + 1) * C (u₁.coeff 0) *
          coordinate_polynomial_atlas_hypotheses m none)) ^ i) ^ (-e l).toNat) * (1 + coordinate_polynomial_atlas_hypotheses m (some l)) := by
  rw [← WittVector.constantCoeff_apply]
  simp only [deform_witt_coordinates, witt_power_term, map_mul, map_add, map_pow, map_sum, map_neg, map_one,
    map_natCast, WittVector.constantCoeff_apply, WittVector.map_coeff, universal_polynomial_coeff_zero]

lemma deformed_witt_first_coeff_prod_pow {p : ℕ} [Fact p.Prime] {m δ n D : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    [Fintype ι] (hδ : δ = 0 ∨ δ = 1) (x : WittCoordinateLift p ι S) (u₁ : WittVector p S) (e : ι → ℤ) :
    (∏ l, (deform_witt_coordinates p m x u₁ e δ n l).coeff 0) ^ (D * p ^ m) =
      C (∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
        (1 + witt_scalar_polynomial p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ (D * ∑ l, (e l).toNat) *
        (∑ i ∈ Finset.range n, (-witt_scalar_polynomial p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ i) ^
          (D * ∑ l, (-e l).toNat) * ∏ l, (1 + coordinate_polynomial_atlas_hypotheses m (some l)) ^ (D * p ^ m) := by
  simp only [deformed_witt_first_coeff, ← Finset.prod_pow]
  rw [← one_add_witt_scalar_pow_identity hδ, ← frobenius_power_binomial_expansion hδ]
  simp only [← pow_mul, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, map_prod, map_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [mul_pow, ← pow_mul]
  ring

theorem witt_coordinate_exponent_bound (hSub : CharacteristicPhaseAction) {p : ℕ} [Fact p.Prime] {m Γ θ D N ε δ : ℕ}
    {K S ι : Type} [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype ι] (hΓ : 2 * m + 2 ≤ Γ)
    (Q : AnalyticCoordinateData K (m + 1) ι) (e : ι → ℤ) (R : Pol_101 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : WittCoordinateLift p ι A) (u : WittVector p A)
        (t : ι → A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
          (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
      (∀ l, MonicPlaneModel (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l =>
            WittVector.teichmuller p (t l)) R)
    (x u' t : WittCoordinateLift p ι S) (u u₁ : WittVector p S) (hu : u * u₁ = 1)
    (hx : ∀ l, IsUnit ((x l).coeff 0)) (hu0 : IsUnit (u.coeff 0)) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hεδ : ε = 0 ∨ δ = 0)
    (hδ : δ = 0 ∨ δ = 1) :
    Ideal.Quotient.mk (witt_bound_ideal p m Γ (Option ι) S ((θ + 1) * p ^ m))
        (C (u.coeff 0 ^ (N * p ^ m)) *
          Polynomial.eval₂ (Int.castRingHom _)
              (witt_scalar_polynomial p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m))
            ((1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
              (∑ i ∈ Finset.range ((θ + 1) * p ^ m + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l,
                  (e l).toNat)) *
          witt_lift_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)) =
      Ideal.Quotient.mk (witt_bound_ideal p m Γ (Option ι) S ((θ + 1) * p ^ m))
        (C (∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          witt_atlas_of_coordinates p m ((θ + 1) * p ^ m) δ D R u u' fun l => (t l).coeff 0) := by
  classical
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  set B := (θ + 1) * p ^ m with hB
  have key := witt_lift_universal_relation (B := B) (n := B + 1) hSub hΓ
      (Nat.lt_succ_self B) Q D N ε e R hR x u' t
    u u₁ δ hu hx hu0 ht hxu hεδ
  have hG : ev K _ (Sum.elim (fun o : Option ι => o.elim (witt_auxiliary_term p m ι u δ) (extend_witt_coordinates p m u'))
      fun l => WittVector.teichmuller p (lifted_witt_coordinates p m (B + 1) t l)) R =
      ev K _ (auxiliary_witt_family p m B δ u u' fun l => (t l).coeff 0) R := by
    congr 1
  rw [witt_auxiliary_first_coeff_pow hδ u u₁ hu N, deformed_witt_first_coeff_prod_pow hδ x u₁ e, hG] at key
  clear hR hx ht hxu hG
  set Z := witt_scalar_polynomial p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m) with int_109
  set g := ∑ i ∈ Finset.range (B + 1), (-Z) ^ i with hg
  set mk := Ideal.Quotient.mk (witt_bound_ideal p m Γ (Option ι) S B) with uniform_intermediate_valuation_condition_1
  have projection_intertwines_matrix : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h_diff : constantCoeff (-Z) = 0 := by
    rw [map_neg, int_109, witt_scalar_polynomial, map_mul, map_pow, coordinate_polynomial_atlas_hypotheses, constantCoeff_X, zero_pow projection_intertwines_matrix, mul_zero,
      neg_zero]
  have hinv : mk (1 + Z) * mk g = 1 := by
    have h1 := mul_neg_geom_sum (-Z) (B + 1)
    rw [sub_neg_eq_add] at h1
    rw [← map_mul, hg, h1, map_sub, map_one, pow_succ, (Ideal.Quotient.eq_zero_iff_mem).mpr
      (Ideal.mul_mem_right _ _ (pow_mem_witt_bound_ideal hΓ h_diff B)), sub_zero]
  have hw : (mk (1 + Z) * mk g) ^ (D * ∑ l, (e l).toNat + D * ∑ l, (-e l).toNat) = 1 := by
    rw [hinv, one_pow]
  have exi_115 : Polynomial.eval₂ (Int.castRingHom _) Z
      ((1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
        (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat)) =
      (1 + Z) ^ (N + D * ∑ l, (-e l).toNat) * g ^ (D * ∑ l, (e l).toNat) := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_finsetSum, hg]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_X]
  rw [exi_115]
  unfold witt_atlas_of_coordinates
  simp only [map_mul, map_pow] at key ⊢
  linear_combination (mk (1 + Z) ^ (D * ∑ l, (-e l).toNat) * mk g ^ (D * ∑ l, (e l).toNat)) * key +
    (mk (C (∏ l, (x l).coeff 0 ^ (D * p ^ m))) * mk (∏ l, (1 + coordinate_polynomial_atlas_hypotheses m (some l)) ^ (D * p ^ m)) *
      mk (ev K _ (auxiliary_witt_family p m B δ u u' fun l => (t l).coeff 0) R)) * hw

theorem witt_adjoin_polynomial_bound (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) {p : ℕ} [Fact p.Prime] {m Γ θ : ℕ} {K S ι η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (hΓ : 1 ≤ Γ) (w : η → WittVector p S)
    (𝔅 : Submodule K S) (a b : ℝ) (s r : S) (F : Polynomial ℤ) (hF : F.coeff 0 = 1)
    (P : Pol_101 S fun _ : Option ι => m + 1) (J : Mat_100 fun _ : Option ι => m + 1)
    (blo_104 : index p m Γ J < (θ + 1) * p ^ m)
    (hei_109 : ∀ I, index p m Γ I < θ * p ^ m → P.coeff I ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w a)
    (hsr : ∀ j ≤ θ, s * r ^ j ∈ witt_evaluation_submodule p K (m + 1) w b) :
    (C s * Polynomial.eval₂ (Int.castRingHom _) (witt_scalar_polynomial p m (ι := ι) r) F * P).coeff J -
      s * P.coeff J ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w (a + b) := by
  classical
  set v0 := coordinate_relation_term m (none : Option ι) with height_cons_one_le_sum
  have hE : Polynomial.eval₂ (Int.castRingHom _) (witt_scalar_polynomial p m (ι := ι) r) F =
      ∑ j ∈ F.support, X v0 ^ (j * p ^ m) * C ((F.coeff j : S) * r ^ j) := by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [witt_scalar_polynomial, coordinate_polynomial_atlas_hypotheses, eq_intCast, mul_pow, ← pow_mul, map_mul, map_pow,
        map_intCast, height_cons_one_le_sum]
    ring
  have hsum : (C s * Polynomial.eval₂ (Int.castRingHom _) (witt_scalar_polynomial p m (ι := ι) r) F * P).coeff J =
      ∑ j ∈ F.support, (if Finsupp.single v0 (j * p ^ m) ≤ J then s * ((F.coeff j : S) * r ^ j) *
        P.coeff (J - Finsupp.single v0 (j * p ^ m)) else 0) := by
    rw [hE, Finset.mul_sum, Finset.sum_mul, coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show C s * (X v0 ^ (j * p ^ m) * C ((F.coeff j : S) * r ^ j)) * P =
      monomial (Finsupp.single v0 (j * p ^ m)) (s * ((F.coeff j : S) * r ^ j)) * P by
        rw [← C_mul_X_pow_eq_monomial]; simp only [map_mul]; ring, coeff_monomial_mul']
  obtain ⟨hmono, -, hmul, -⟩ := special_linear p K (m + 1) η S w
  have h0 : (0 : ℕ) ∈ F.support := by rw [Polynomial.mem_support_iff, hF]; exact one_ne_zero
  rw [hsum, ← Finset.add_sum_erase _ _ h0]
  simp only [zero_mul, zero_le, ite_true, hF, Int.cast_one, pow_zero, mul_one,
    Finsupp.single_zero, tsub_zero]
  rw [add_sub_cancel_left]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
  split_ifs with hle
  · set J' := J - Finsupp.single v0 (j * p ^ m) with hJ'
    have h_le_2654 : J = J' + Finsupp.single v0 (j * p ^ m) :=
      (tsub_add_cancel_of_le hle).symm
    have hidx := index_add_single_none (p := p) (Γ := Γ) J' (j * p ^ m)
    rw [← h_le_2654] at hidx
    have projection_intertwines_matrix : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    have h2 : j * p ^ m ≤ j * p ^ m * Γ := Nat.le_mul_of_pos_right _ hΓ
    have h5 : p ^ m ≤ j * p ^ m := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj0)
    have h3 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
    have h_loc_13101 : j ≤ θ := by
      by_contra h
      rw [not_le] at h
      have h1 : (θ + 1) * p ^ m ≤ j * p ^ m := Nat.mul_le_mul_right _ h
      omega
    have h_loc_3292 : index p m Γ J' < θ * p ^ m := by omega
    have h_loc_16179 := hei_109 J' h_loc_3292
    have h_loc_24528 : s * ((F.coeff j : S) * r ^ j) ∈ witt_evaluation_submodule p K (m + 1) w b := by
      have hF' := int_cast_mem_witt_evaluation special_linear (K := K) m w (F.coeff j)
      have := hmul _ _ _ _ hF' (hsr j h_loc_13101)
      rw [zero_add] at this
      convert this using 1; ring
    have hpr : P.coeff J' * (s * ((F.coeff j : S) * r ^ j)) ∈
        𝔅 * witt_evaluation_submodule p K (m + 1) w a * witt_evaluation_submodule p K (m + 1) w b := Submodule.mul_mem_mul h_loc_16179 h_loc_24528
    refine (mul_le_mul' le_rfl (Submodule.mul_le.mpr fun x hx y hy => hmul _ _ _ _ hx hy)) ?_
    rw [mul_comm (s * _), ← mul_assoc 𝔅]
    exact hpr
  · exact Submodule.zero_mem _

theorem weight_filtration_substitution {p : ℕ} [Fact p.Prime] {m b δ D k θ : ℕ}
    {K S ι κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι]
    (hδ : δ = 0 ∨ δ = 1)
    (R : Pol_101 K fun _ : Option ι ⊕ ι => m + 1) (h_loc_23653 : R ∈ weight_filtration_1 p (fun _ : Option ι ⊕ ι => m + 1) K 1 k)
    (u : WittVector p S) (u' t : WittCoordinateLift p ι S) (y : Option ι × κ → WittVector p S)
    (J : Mat_100 fun _ : Option ι => m + 1) (blo_104 : adjoint_span_bound_1 p J < (θ + 1) * p ^ m) :
    (witt_atlas_of_coordinates p m b δ D R u u' fun l => (t l).coeff 0).coeff J ∈
      witt_evaluation_submodule p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          (k + θ + 1 : ℕ) := by
  classical
  set pro_100 : (Option ι ⊕ ι) ⊕ Option ι × κ → WittVector p S :=
    Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with extended_function_family
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) pro_100 with hφ
  set U := universal_witt_coordinate_lift_1 p m K ι κ with hU
  have exists_weighted_homogeneous_monic_relation := weight_filtration_adjoint_bound (κ := κ) b δ D k θ hδ R h_loc_23653 J blo_104
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × κ, ∀ j (hj : j < m + 1),
      φ (X (σ := RelationTerm fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) ⟨(v, j), hj⟩) =
        (pro_100 v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, MonicPlaneModel (m + 1) (WittVector.map (φ : _ →+* S) (U v)) (pro_100 v) := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [hU, universal_witt_coordinate_lift_1, exists_universal_support_polynomial, WittVector.coeff_mk, dite_eq_left hj]
    exact hX v j hj
  have exc_101 : (φ : _ →+* S) ∘ (fun l => (U (.inl (.inr l))).coeff 0) = fun l => (t l).coeff 0 :=
    funext fun l => by
      have := hE (.inl (.inr l)) 0 (Nat.succ_pos m)
      rw [WittVector.map_coeff] at this
      exact this
  have hW : MvPolynomial.map (φ : _ →+* S) (witt_atlas_of_coordinates p m b δ D R (U (.inl (.inl none)))
      (fun l => U (.inl (.inl (some l)))) (fun l => (U (.inl (.inr l))).coeff 0)) =
      witt_atlas_of_coordinates p m b δ D R u u' fun l => (t l).coeff 0 := by
    unfold witt_atlas_of_coordinates
    rw [map_mul]
    congr 1
    · simp [map_prod, map_pow, map_add, map_one, coordinate_polynomial_atlas_hypotheses, map_X]
    · have h1 := mv_polynomial_relation_lifting_condition.eval_frobenius_scaling
          (MvPolynomial.mapAlgHom (σ := RelationTerm fun _ : Option ι => m + 1) φ)
        (auxiliary_witt_family p m b δ (U (.inl (.inl none))) (fun l => U (.inl (.inl (some l))))
          (fun l => (U (.inl (.inr l))).coeff 0)) R
      have is_unit_of_matrix_base_change : (MvPolynomial.mapAlgHom (σ := RelationTerm fun _ : Option ι => m + 1) φ).toRingHom =
          MvPolynomial.map (φ : _ →+* S) := RingHom.ext fun P => by simp
      rw [is_unit_of_matrix_base_change, map_auxiliary_witt_family, exc_101] at h1
      rw [MvPolynomial.mapAlgHom_apply] at h1
      rw [h1]
      exact auxiliary_witt_of_monic_plane_model m b δ (hE _) (fun l => hE _) _ R
  rw [← hW, coeff_map]
  exact Submodule.mem_map_of_mem exists_weighted_homogeneous_monic_relation

end PolynomialSubstitution_10

end w_arith.FixedDegree_1
