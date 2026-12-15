import P.PolynomialExpressionBoundMapOfMonomial_M31974
import P.EvalWittPolynomialCoeff_M30697

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith w_arith.V MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.V.EffectiveForm_1
open NumberFieldPolynomials_7.FiltrationBreakpoints.PolynomialElimination_3

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem mem_ideal_iff_uniform_frame_bounds {κ S : Type} [CommRing S] {t : ℕ} {P : Pol_101 S fun _ : κ => m + 1} :
    P ∈ weighted_polynomial_ideal p m κ S t ↔ UniformSectionFrameBounds p m t P :=
  Iff.rfl

omit [Fact p.Prime] in
private theorem parameter_map_rename_inl {μ ν Ω : Type} [Field Ω] (q : Pol_101 Ω fun _ : μ => m + 1) :
    polynomial_parameter_map p m μ ν Ω (rename (extend_relation_inl (m := m) (ν := ν)) q) =
      Polynomial.C (rename (extend_relation_inl (m := m) (ν := ν)) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [polynomial_parameter_map]
  | add q r hq hr => simp only [map_add, hq, hr]
  | mul_X q v hq =>
    rw [map_mul, map_mul, hq, rename_X, map_mul]
    congr 1
    rw [polynomial_parameter_map, aeval_X]
    simp [extend_relation_inl]

private theorem parameter_map_inr {μ ν Ω : Type} [Field Ω] (k : ν) :
    WittVector.map (polynomial_parameter_map p m μ ν Ω).toRingHom
        (Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) =
      WittVector.teichmuller p Polynomial.X *
        WittVector.map Polynomial.C
          (Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) := by
  ext n
  rw [MultivariatePolynomial_2.teichmuller_mul_coeff_2, WittVector.map_coeff, WittVector.map_coeff]
  simp only [Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polynomial_parameter_map]
    erw [aeval_X]
    rfl
  · simp

private theorem witt_map_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) :
    (WittVector.map (p := p) g).comp (WittVector.map f) = WittVector.map (g.comp f) := by
  ext w n
  simp [WittVector.map_coeff]

private theorem map_witt_polynomial_eval_1 {K ι A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (φ : A →+* B) (hφ : φ.comp (algebraMap K A) = algebraMap K B) (z : WittCoordinateLift p ι A)
    (f : MvPolynomial ι (WittVector p K)) :
    WittVector.map φ (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K z f) = IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K
        (fun l => WittVector.map φ (z l)) f := by
  simp only [IntegralPolynomialModel.witt_vector_mv_polynomial_eval, coe_eval₂Hom]
  rw [eval₂_comp_left, witt_map_comp, hφ]
  rfl

omit [Fact p.Prime] in
private theorem parameter_map_monomial {μ ν Ω : Type} [Field Ω] (b : Mat_100 fun _ : μ ⊕ ν => m + 1)
    (c : Ω) :
    polynomial_parameter_map p m μ ν Ω (monomial b c) = Polynomial.monomial (split_adjoint_index p m b) (monomial b c) := by
  classical
  rw [polynomial_parameter_map, aeval_monomial, monomial_eq, split_adjoint_index, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

omit [Fact p.Prime] in
private theorem coeff_parameter_map {μ ν Ω : Type} [Field Ω] (P : Pol_101 Ω fun _ : μ ⊕ ν => m + 1)
    (k : ℕ)
    (a : Mat_100 fun _ : μ ⊕ ν => m + 1) :
    ((polynomial_parameter_map p m μ ν Ω P).coeff k).coeff a = if split_adjoint_index p m a = k then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [parameter_map_monomial, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : split_adjoint_index p m b = k <;> simp [hk]
    · split_ifs <;> simp_all
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all

private theorem parameter_map_weight_bound {K μ ν ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype ν]
    (f : MvPolynomial ι (WittVector p K)) (x₀ : WittCoordinateLift p ι (Pol_101 Ω fun _ : μ => m + 1)) (c' : ι → ν → Ω)
    (t j : ℕ) (hj : j ≤ m) (hx₀ : ∀ r ≤ m, UniformSectionFrameBounds p m t ((IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x₀ f).coeff r)) :
    (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K
        (fun l => WittVector.map (rename (extend_relation_inl (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
        exists_universal_support_polynomial p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) f).coeff j ∈
      truncated_witt_ideal p m μ ν Ω t (p ^ j) := by
  classical
  set R := Pol_101 Ω fun _ : μ ⊕ ν => m + 1
  set exists_polynomial_lift_with_support : (Pol_101 Ω fun _ : μ => m + 1) →ₐ[Ω] R := rename (extend_relation_inl (m := m) (ν := ν))
  set x₁ : WittCoordinateLift p ι R := fun l => WittVector.map exists_polynomial_lift_with_support.toRingHom (x₀ l) with hx₁
  set y : WittCoordinateLift p ι R := fun l => ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
    exists_universal_support_polynomial p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k) with hy
  have h_loc_21328 : (polynomial_parameter_map p m μ ν Ω).toRingHom.comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    refine RingHom.ext fun a => ?_
    change polynomial_parameter_map p m μ ν Ω (algebraMap K R a) = _
    rw [IsScalarTower.algebraMap_apply K Ω R, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hCK : (Polynomial.C : R →+* Polynomial R).comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    ext a
    simp [Polynomial.algebraMap_apply]
  have hRK : exists_polynomial_lift_with_support.toRingHom.comp (algebraMap K (Pol_101 Ω fun _ : μ => m + 1)) = algebraMap K R := by
    ext a
    simp [exists_polynomial_lift_with_support, IsScalarTower.algebraMap_apply K Ω R]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun l => WittVector.map (polynomial_parameter_map p m μ ν Ω).toRingHom (x₁ l + y l)) =
      (fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l) := by
    funext l
    rw [map_add, Pi.add_apply]
    congr 1
    · refine WittVector.ext fun n => ?_
      simp only [x₁, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact parameter_map_rename_inl _
    · simp only [y, map_sum, map_mul, WittVector.map_teichmuller, parameter_map_inr,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : (polynomial_parameter_map p m μ ν Ω).toRingHom (C (c' l k)) = Polynomial.C (C (c' l k)) := by
        simp [polynomial_parameter_map, Polynomial.algebraMap_apply]
      rw [hc, mul_left_comm]
  set A : WittVector p (Polynomial R) :=
    eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      (fun l => WittVector.map Polynomial.C (x₁ l)) f
  set B : WittVector p (Polynomial R) :=
    WittVector.map (polynomial_parameter_map p m μ ν Ω).toRingHom (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (x₁ + y) f)
  have hB : B = eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      ((fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l)) f := by
    simp only [B]
    rw [map_witt_polynomial_eval_1 _ h_loc_21328, ← exists_ad_nilpotent_eigenvector_of_row_pairings]
    rfl
  have hdiff : B - A ∈ Ideal.span {WittVector.teichmuller p (Polynomial.X : Polynomial R)} := by
    rw [hB]
    exact eval_add_sub_mem_ideal _ _ _ _
      (fun l => Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩) f
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hdiff
  have hA : A = WittVector.map Polynomial.C
      (WittVector.map exists_polynomial_lift_with_support.toRingHom (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x₀ f)) := by
    rw [map_witt_polynomial_eval_1 _ hRK, map_witt_polynomial_eval_1 _ hCK]
    rfl
  set I := Ideal.map (Polynomial.C : R →+* Polynomial R) (weighted_polynomial_ideal p m (μ ⊕ ν) Ω t)
  have h_le_5948 : ∀ r ≤ j, (WittVector.map (Ideal.Quotient.mk I) A).coeff r = 0 := by
    intro r hr
    rw [hA, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ (mem_ideal_iff_uniform_frame_bounds.2 (section_bounds_rename (hx₀ r (hr.trans hj))))
  have h_loc_10351 : Ideal.Quotient.mk I (B.coeff j) =
      Ideal.Quotient.mk I (Polynomial.X ^ p ^ j * g.coeff j) := by
    have hBA : B = A + WittVector.teichmuller p Polynomial.X * g := by
      rw [mul_comm, hg]; ring
    rw [← WittVector.map_coeff, hBA, map_add, witt_add_coeff_of_vanishing _ _ _ h_le_5948,
      WittVector.map_coeff, MultivariatePolynomial_2.teichmuller_mul_coeff_2]
  have hmem : B.coeff j - Polynomial.X ^ p ^ j * g.coeff j ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h_loc_10351, sub_self]
  have h_le_5717 : B.coeff j = polynomial_parameter_map p m μ ν Ω ((IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (x₁ + y) f).coeff j) := by
    simp only [B, WittVector.map_coeff]
    rfl
  rw [mem_iff_support_degree_bounds]
  intro a ha
  rcases le_or_gt (p ^ j) (split_adjoint_index p m a) with hle | hlt
  · exact Or.inl hle
  right
  have hc := coeff_parameter_map (p := p) ((IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (x₁ + y) f).coeff j) (split_adjoint_index
      p m a) a
  simp only [ite_true] at hc
  have hk : (polynomial_parameter_map p m μ ν Ω ((IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (x₁ + y) f).coeff j)).coeff (split_adjoint_index p m
      a) =
      (B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (split_adjoint_index p m a) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', h_le_5717]
    simp [not_le.2 hlt]
  have hab : UniformSectionFrameBounds p m t ((B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (split_adjoint_index p m a)) :=
    mem_ideal_iff_uniform_frame_bounds.1 (Ideal.mem_map_C_iff.1 hmem _)
  refine hab a ?_
  rw [mem_support_iff, ← hk, hc]
  exact mem_support_iff.1 ha

private theorem aeval_witt_constant_coeff {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : WittCoordinateLift p ι Ω) (P : MvPolynomial ι (WittVector p K)) :
    aeval (fun l => (x l).coeff 0)
        ((P.map (WittVector.map (algebraMap K Ω))).map WittVector.constantCoeff) =
      (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x P).coeff 0 := by
  rw [aeval_def, eval₂_map, eval₂_map, ← WittVector.constantCoeff_apply, IntegralPolynomialModel.witt_vector_mv_polynomial_eval,
      coe_eval₂Hom,
    eval₂_comp_left, Algebra.algebraMap_self, RingHom.id_comp]
  rfl

private theorem witt_eval_of_zero_constant_coeff {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype σ]
    [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : WittCoordinateLift p (σ ⊕ ν) Ω) (h0 : ∀ i, (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (ρ i)).coeff 0 = 0)
    (blo_104 : (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (complement_jacobian ρ)).coeff 0 ≠ 0) :
    polynomial_coordinate_family_condition (Finset.univ.map Function.Embedding.inl)
      (fun i => (extend_witt_substitution (Ω := Ω) ρ i).map WittVector.constantCoeff) fun l => (x l).coeff 0 := by
  refine ⟨fun i hi => ?_, fun v wed_100 hsum => ?_⟩
  · cases i with
    | inl s => exact absurd (by simp) hi
    | inr i => simpa [extend_witt_substitution, aeval_witt_constant_coeff] using h0 i
  · let φ : MvPolynomial (σ ⊕ ν) (WittVector p K) →+* Ω :=
      WittVector.constantCoeff.comp (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x)
    let N : Matrix ν ν Ω := Matrix.of fun i j => φ (pderiv (.inr j) (ρ i))
    have dif_105 : N.det ≠ 0 := by
      have h1 : φ (complement_jacobian ρ) = N.det := by
        rw [complement_jacobian, RingHom.map_det]
        rfl
      rw [← h1]
      simpa [φ, WittVector.constantCoeff_apply] using blo_104
    have hN : N.mulVec (fun j => v (.inr j)) = 0 := by
      funext i
      have h := hsum (.inr i) (by simp)
      simp only [extend_witt_substitution, Sum.elim_inr, pderiv_map, Fintype.sum_sum_type,
        aeval_witt_constant_coeff] at h
      have hl : ∀ s, v (.inl s) = 0 := fun s => wed_100 _ (by simp)
      simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, N, φ, RingHom.coe_comp,
        Function.comp_apply, WittVector.constantCoeff_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hz := Matrix.eq_zero_of_mulVec_eq_zero dif_105 hN
    funext l
    cases l with
    | inl s => exact wed_100 _ (by simp)
    | inr j => exact congrFun hz j

private theorem relation_term_weight_pos {μ ν : Type} (v : RelationTerm fun _ : μ ⊕ ν => m + 1) :
    1 ≤ relation_term_weight_2 p m v.1.2 := by
  have h2 : v.1.2 < m + 1 := v.2
  have hp := (Fact.out : p.Prime).pos
  unfold relation_term_weight_2
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_pos hp _).ne' (by omega))

private theorem relation_term_weight_sum {μ ν : Type} {b : Mat_100 fun _ : μ ⊕ ν => m + 1}
    (hb : b ≠ 0) :
    1 ≤ Finsupp.weight (fun v : RelationTerm fun _ : μ ⊕ ν => m + 1 => relation_term_weight_2 p m v.1.2) b := by
  obtain ⟨v, wed_100⟩ := Finsupp.ne_iff.mp hb
  have height_cons_one_le_sum : b v ≠ 0 := by simpa using wed_100
  have hv' : v ∈ b.support := Finsupp.mem_support_iff.mpr height_cons_one_le_sum
  rw [Finsupp.weight_apply, Finsupp.sum]
  calc 1 ≤ b v • relation_term_weight_2 p m v.1.2 := by
        simp only [smul_eq_mul]
        exact Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero height_cons_one_le_sum (Nat.pos_iff_ne_zero.mp (relation_term_weight_pos v)))
    _ ≤ ∑ x ∈ b.support, b x • relation_term_weight_2 p m x.1.2 :=
        Finset.single_le_sum (f := fun x => b x • relation_term_weight_2 p m x.1.2)
          (fun _ _ => Nat.zero_le _) hv'

private theorem weighted_fibre_support_lower_bound {μ ν Ω : Type} [Field Ω] {w d E : ℕ}
    (F u : Pol_101 Ω fun _ : μ ⊕ ν => m + 1) (hF : UniformSectionFrameBounds p m w F) (hu : constantCoeff u ≠ 0)
    (h : u ^ E * F ∈ truncated_witt_ideal p m μ ν Ω (w + 1) d) :
    ∀ a ∈ (weighted_sum_on_count_fibre p m w F).support, d ≤ split_adjoint_index p m a := by
  classical
  intro a ha
  set wt : Mat_100 (fun _ : μ ⊕ ν => m + 1) →+ ℕ :=
    Finsupp.weight (fun v : RelationTerm fun _ : μ ⊕ ν => m + 1 => relation_term_weight_2 p m v.1.2) with hwt
  have hmem : ∀ b ∈ (u ^ E * F).support, d ≤ split_adjoint_index p m b ∨ w + 1 ≤ witt_adjoint_degree p m b := h
  have hpa := mem_support_iff.mp ha
  rw [weighted_sum_on_count_fibre, coeff_weightedHomogeneousComponent] at hpa
  have hwa :
      (Finsupp.weight fun v : RelationTerm fun _ : μ ⊕ ν => m + 1 => relation_term_weight_2 p m v.1.2) a = w := by
    by_contra hc
    exact hpa (ite_eq_right hc)
  rw [ite_eq_left hwa] at hpa
  have hcoeff : (u ^ E * F).coeff a = constantCoeff u ^ E * F.coeff a := by
    rw [coeff_mul, Finset.sum_eq_single (0, a)]
    · change (u ^ E).coeff 0 * F.coeff a = _
      rw [← map_pow]
      rfl
    · rintro ⟨b, c⟩ hbc eva_108
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hbc
      simp only at hbc
      by_cases hc : F.coeff c = 0
      · simp [hc]
      · exfalso
        have hb : b ≠ 0 := by
          rintro rfl
          rw [zero_add] at hbc
          exact eva_108 (by rw [hbc])
        have h1 : 1 ≤ wt b := relation_term_weight_sum (p := p) hb
        have h2 : w ≤ wt c := hF c (mem_support_iff.mpr hc)
        have h3 : wt a = wt b + wt c := by rw [← hbc, map_add]
        have h4 : wt a = w := hwa
        omega
    · intro h0
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add a)) h0
  have eva_108 : (u ^ E * F).coeff a ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (pow_ne_zero _ hu) hpa
  rcases hmem a (mem_support_iff.mpr eva_108) with h1 | h1
  · exact h1
  · exfalso
    have h4 : witt_adjoint_degree p m a = w := hwa
    omega

private theorem witt_eval_base_change {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω] (x : WittCoordinateLift p ι Ω)
    (P : MvPolynomial ι (WittVector p K)) :
    eval x (P.map (WittVector.map (algebraMap K Ω))) = IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x P := by
  rw [MvPolynomial.eval_map]
  rfl

private theorem witt_eval_base_change_1 {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (y : WittCoordinateLift p ι (Pol_101 Ω fun _ : κ => m + 1)) (P : MvPolynomial ι (WittVector p K)) :
    eval₂ (WittVector.map C) y (P.map (WittVector.map (algebraMap K Ω))) = IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K y
        P := by
  rw [MvPolynomial.eval₂_map, witt_map_comp]
  change _ = eval₂ (WittVector.map (algebraMap K _)) y P
  rw [IsScalarTower.algebraMap_eq K Ω (Pol_101 Ω fun _ : κ => m + 1), MvPolynomial.algebraMap_eq]

theorem witt_polynomial_condition_holds : multivariate_relation_property_1 := by
  intro h_le_2234 h_finite_46 h_le_1681 p _ m θ K Ω σ ν μ _ _ _ _ _ _ _ _ _ _ ρ Q x v c w hV h_loc_5482 h_exists_166 h_loc_17045 h_loc_23078 I hI
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have h0 : ∀ i, (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (ρ i)).coeff 0 = 0 := fun i =>
    (h_loc_5482 i 0 (Nat.succ_pos m)).trans (WittVector.zero_coeff _ _ _)
  obtain ⟨x₀, h_arg_3896, h_loc_18716⟩ := h_le_1681 p m (w + 1) Ω (σ ⊕ ν) μ (Finset.univ.map Function.Embedding.inl)
    (extend_witt_substitution (Ω := Ω) ρ) x v (by
      rintro (s | i) hi
      · exact absurd (by simp) hi
      · simp only [extend_witt_substitution, Sum.elim_inr, witt_eval_base_change]
        exact h_loc_5482 i)
    (witt_eval_of_zero_constant_coeff ρ x h0 h_exists_166) (by
      rintro (s | i) hi k
      · exact absurd (by simp) hi
      · simp only [extend_witt_substitution, Sum.elim_inr, MvPolynomial.pderiv_map, witt_eval_base_change]
        exact h_loc_17045 i k)
  have h_le_3517 : ∀ i, ∀ r ≤ m, UniformSectionFrameBounds p m (w + 1) ((IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x₀ (ρ i)).coeff r) := by
    intro i r hr
    have := h_loc_18716 (.inr i) (by simp) r hr
    simp only [extend_witt_substitution, Sum.elim_inr, witt_eval_base_change_1] at this
    exact this
  let J₁ : σ ⊕ ν → μ ⊕ ν → Ω := fun l => Sum.elim 0 fun k => if l = .inr k then c k else 0
  have h_loc_16144 := (h_le_2234 p m Ω (σ ⊕ ν) (μ ⊕ ν) 0 J₁).1
  have coefficient_linear_map_3 := polynomial_jet_compatibility_comp h_le_2234 x (fun l => Sum.elim (v l) (0 : ν → Ω)) J₁ _ _
    (jet_compatibility_extend_zero (ν := ν) x v x₀ h_arg_3896) h_loc_16144
  let x'' : WittCoordinateLift p (σ ⊕ ν) (Pol_101 Ω fun _ : μ ⊕ ν => m + 1) := fun l =>
    WittVector.map (rename (extend_relation_inl (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (if l = .inr k then c k else 0)) *
        exists_universal_support_polynomial p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)
  have hx'' : ((fun l => WittVector.map (rename (extend_relation_inl (m := m) (ν := ν))).toRingHom (x₀ l)) +
      fun l => WittVector.map C ((0 : WittCoordinateLift p (σ ⊕ ν) Ω) l) +
        ∑ k, WittVector.teichmuller p (C (J₁ l k)) *
        exists_universal_support_polynomial p (fun _ : μ ⊕ ν => m + 1) Ω k) = x'' := by
    funext l
    simp [x'', J₁, Fintype.sum_sum_type]
  have blo_104 : ((fun l => Sum.elim (v l) (0 : ν → Ω)) + J₁) =
      fun l => Sum.elim (v l) fun k => if l = .inr k then c k else 0 := by
    funext l k
    rcases k with a | k <;> simp [J₁]
  rw [hx'', blo_104] at coefficient_linear_map_3
  obtain ⟨h_arg_12607, shear_error_le_max⟩ := h_finite_46 p m K Ω (σ ⊕ ν) (μ ⊕ ν) Q x _ x'' w h_loc_23078 coefficient_linear_map_3
  rw [← shear_error_le_max] at hI
  obtain ⟨E, hE⟩ := hV
  have hle_121 := Ideal.mem_map_of_mem (ev K (fun _ : σ ⊕ ν => m + 1) x'') hE
  rw [Ideal.map_span] at hle_121
  have hsub : Ideal.span (⇑(ev K (fun _ : σ ⊕ ν => m + 1) x'') ''
      (⇑(ev K (fun _ : ν => m + 1)
          fun i => IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
        {P | P ∈ weighted_polynomial_submodule_1 p (fun _ : ν => m + 1) K 1 θ})) ≤ truncated_witt_ideal p m μ ν Ω (w + 1) (θ * p ^ m) := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    have hcomp : ev K (fun _ : σ ⊕ ν => m + 1) x''
        (ev K (fun _ : ν => m + 1)
          (fun i => IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P) =
        aeval (fun u : RelationTerm fun _ : ν => m + 1 =>
            (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x'' (ρ u.1.1)).coeff u.1.2) P := by
      have exi_115 : ev K (fun _ : ν => m + 1)
          (fun i => IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P =
              aeval (fun u :
            RelationTerm fun _ : ν => m + 1 =>
              (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p
                  (fun _ : σ ⊕ ν => m + 1) K) (ρ u.1.1)).coeff u.1.2) P := rfl
      rw [exi_115, MvPolynomial.comp_aeval_apply]
      refine congrArg (fun g => aeval g P) (funext fun u => ?_)
      exact eval_witt_polynomial_coeff x'' (ρ u.1.1) (Nat.lt_succ_iff.mp u.2)
    rw [hcomp]
    exact parameter_map_weighted_substitution _ (fun u => parameter_map_weight_bound (ρ u.1.1) x₀ _ (w + 1) u.1.2
      (Nat.lt_succ_iff.mp u.2) (h_le_3517 u.1.1)) hP
  have hmem := hsub hle_121
  rw [map_mul, map_pow, eval_witt_polynomial_coeff x'' (complement_jacobian ρ) (Nat.zero_le m)] at hmem
  have hu : constantCoeff ((IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x'' (complement_jacobian ρ)).coeff 0) ≠ 0 := by
    rw [constant_coeff_of_jet_compatibility x _ x'' coefficient_linear_map_3]
    exact h_exists_166
  have := weighted_fibre_support_lower_bound _ _ h_arg_12607 hu hmem I hI
  rwa [split_adjoint_index_eq_sum] at this

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
