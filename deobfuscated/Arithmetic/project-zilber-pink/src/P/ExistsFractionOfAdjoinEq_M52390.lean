import Mathlib

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.K.NormalizedWeightCoordinates
open MvPolynomial

attribute [local instance] FractionRing.liftAlgebra in
theorem exists_bounded_conjugate_fields {P 𝔄 κ : Type} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [Algebra ℂ P] [CommRing 𝔄] [IsDomain 𝔄] [Algebra P 𝔄]
    [FaithfulSMul P 𝔄] [Module.Finite P 𝔄] [Fintype κ] (β : κ → 𝔄) (hβ : ∀ T : Subalgebra P 𝔄, (∀ i, β i ∈ T) → ∀ x, x ∈ T) :
    ∃ b : κ → ℂ, ∀ u, u = ∑ i, algebraMap ℂ P (b i) • β i → ∀ η, η = algebraMap 𝔄 (FractionRing 𝔄) u → ∀ x, IsIntegral P x →
      ∃ g : Fin (minpoly P u).natDegree → P, x = (∑ i, g i • η ^ (i : ℕ)) / (minpoly P u).derivative.aeval η := by
  classical
  have : CharZero P := charZero_of_injective_algebraMap (algebraMap ℂ P).injective
  let K := FractionRing P
  let L := FractionRing 𝔄
  let Ω := AlgebraicClosure L
  let ι := IsScalarTower.toAlgHom P 𝔄 L
  let f : (L →ₐ[K] Ω) × (L →ₐ[K] Ω) → Submodule ℂ (κ → ℂ) := fun σ => {
    carrier := {b | σ.1 (ι (∑ i, algebraMap ℂ P (b i) • β i)) = σ.2 (ι (∑ i, algebraMap ℂ P (b i) • β i))}
    add_mem' := fun a b => by
      simp only [Set.mem_setOf_eq, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib] at a b ⊢
      rw [a, b]
    zero_mem' := by simp
    smul_mem' := fun c x a => by
      simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, ← Finset.smul_sum, map_smul ι,
        AlgHom.map_smul_of_tower] at a ⊢
      rw [a] }
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem
    (s := (Finset.univ.filter fun σ => σ.1 ≠ σ.2).image f) fun m => by
      obtain ⟨σ, s1, s2⟩ := Finset.mem_image.1 m
      refine (Finset.mem_filter.1 s1).2 (AlgHom.coe_ringHom_injective (IsFractionRing.ringHom_ext (A := 𝔄) (hβ
        (AlgHom.equalizer ((σ.1.restrictScalars P).comp ι) ((σ.2.restrictScalars P).comp ι)) fun i => ?_)))
      have : _ = _ := s2.ge (Submodule.mem_top (x := Pi.single i 1))
      simpa [Pi.single_apply, apply_ite (algebraMap ℂ P)] using this)
  refine ⟨b, fun u hu η hη x hx => ?_⟩
  have valuation_int_eq_one_of_not_dvd_1 : IsIntegral P u := Algebra.IsIntegral.isIntegral u
  have h_loc_3930 : IsIntegral P η := hη ▸ valuation_int_eq_one_of_not_dvd_1.map ι
  have integral_base_of_positive_level : Algebra.adjoin K {η} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_loc_3930.tower_top.isAlgebraic,
      (Field.primitive_element_iff_algHom_eq_of_eval' K Ω (fun _ => IsAlgClosed.splits _) η).2 fun σ σ' e => by_contra fun n =>
        hb (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem f (a := (σ, σ')) (by simpa using n))) (by subst hη hu; exact e))]
    rfl
  have hw : x ∈ (Algebra.traceForm K L).dualSubmodule (Algebra.adjoin P {η}).toSubmodule :=
    (LinearMap.BilinForm.mem_dualSubmodule _).2 fun y hy => Submodule.mem_one.2 (IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (hx.mul (Algebra.adjoin_le (S := integralClosure P L) (Set.singleton_subset_iff.2 h_loc_3930) hy))))
  rw [traceForm_dualSubmodule_adjoin P K integral_base_of_positive_level h_loc_3930, hη, minpoly.isIntegrallyClosed_eq_field_fractions K L valuation_int_eq_one_of_not_dvd_1, Polynomial.derivative_map,
    Polynomial.aeval_map_algebraMap, ← hη, Algebra.adjoin_singleton_eq_range_aeval] at hw
  obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hw
  refine ⟨fun i => (p %ₘ minpoly P u).coeff i, ?_⟩
  rw [Fin.sum_univ_eq_sum_range fun i => (p %ₘ minpoly P u).coeff i • η ^ i, ← Polynomial.aeval_eq_sum_range'
    (Polynomial.natDegree_modByMonic_lt p (minpoly.monic valuation_int_eq_one_of_not_dvd_1) (minpoly.ne_one P u)), Polynomial.aeval_modByMonic_eq_self_of_root
    (by rw [hη, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]), div_eq_inv_mul]
  rfl

variable {κ τ : Type} {P Q R D : MvPolynomial κ ℂ} {i j k δ : ℕ}
def common_zero_iff_of_span_eq : MvPolynomial κ ℂ →ₐ[ℂ] Polynomial (MvPolynomial κ ℂ) := aeval fun i => Polynomial.monomial 1 (X i)
theorem coeff_eq_homogeneous_component_2 (P : MvPolynomial κ ℂ) (j : ℕ) : (common_zero_iff_of_span_eq P).coeff j = homogeneousComponent j P := by
  induction P using MvPolynomial.induction_on' with
  | monomial μ c =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial c rfl), show common_zero_iff_of_span_eq (monomial μ c) = Polynomial.monomial μ.degree (monomial μ c) by
      rw [monomial_eq]
      simp only [map_mul, Finsupp.prod, map_prod, map_pow, common_zero_iff_of_span_eq, aeval_C, aeval_X, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one, mul_pow,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
      rfl, Polynomial.coeff_monomial]
    exact if_congr eq_comm rfl rfl
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
theorem homogeneous_image_eq_monomial (h : P.IsHomogeneous j) : common_zero_iff_of_span_eq P = Polynomial.monomial j P := by
  refine Polynomial.ext fun n => ?_
  rw [coeff_eq_homogeneous_component_2, homogeneousComponent_of_mem h, Polynomial.coeff_monomial]
  exact if_congr eq_comm rfl rfl
def scaled_from_cols_weight_le (l : ℂ) : MvPolynomial κ ℂ →+* MvPolynomial κ ℂ := (Polynomial.evalRingHom (C l)).comp common_zero_iff_of_span_eq.toRingHom
theorem eval_scaled_polynomial_1 (l : ℂ) (x : κ → ℂ) (P : MvPolynomial κ ℂ) : eval x (scaled_from_cols_weight_le l P) = eval (l • x) P := by
  exact RingHom.congr_fun (ringHom_ext (f := (eval x).comp (scaled_from_cols_weight_le l)) (g := eval (l • x)) (by simp [scaled_from_cols_weight_le, common_zero_iff_of_span_eq]) (by simp [scaled_from_cols_weight_le, common_zero_iff_of_span_eq, mul_comm])) P
theorem scale_homogeneous_polynomial (l : ℂ) (h : P.IsHomogeneous j) : scaled_from_cols_weight_le l P = P * C l ^ j := by
  exact (congrArg (Polynomial.eval (C l)) (homogeneous_image_eq_monomial h)).trans Polynomial.eval_monomial
theorem valuation_coeff_le_of_vandermonde (V : Submodule ℂ (MvPolynomial κ ℂ)) (h : ∀ l ≠ 0, scaled_from_cols_weight_le l P ∈ V) (j : ℕ) : homogeneousComponent j P ∈ V := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun φ m => ?_
  have e : ∑ n ∈ (common_zero_iff_of_span_eq P).support, Polynomial.monomial n (φ ((common_zero_iff_of_span_eq P).coeff n)) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton 0).infinite_compl.mono fun l analytic_at_of_local_condition => by
      refine Eq.trans ?_ ((Submodule.mem_dualAnnihilator φ).1 m _ (h l analytic_at_of_local_condition))
      rw [show scaled_from_cols_weight_le l P = _ from Polynomial.eval_eq_sum, Polynomial.eval_finset_sum, Polynomial.sum, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Polynomial.eval_monomial, ← map_pow, mul_comm _ (C _), ← smul_eq_C_mul, map_smul, mul_comm]
      rfl)
  have := congrArg (Polynomial.coeff · j) e
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.coeff_zero] at this
  rw [← coeff_eq_homogeneous_component_2]
  split_ifs at this with z
  exacts [this, by rw [Polynomial.notMem_support_iff.1 z, map_zero]]
theorem base_change_of_transcendence_basis {s : τ → MvPolynomial κ ℂ} (h : ∀ o, (s o).IsHomogeneous 1) (g : MvPolynomial τ ℂ) :
    (aeval s g).totalDegree ≤ g.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent g, map_sum]
  exact totalDegree_finsetSum_le fun j m => ((homogeneousComponent_isHomogeneous j g).aeval s h).totalDegree_le.trans
    ((one_mul j).le.trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 m)))
theorem sum_mul_pow_eq_pow_mul_sum {A B : Type} [CommRing A] [Field B] (φ : A →+* B) (H : Polynomial A) (p q : A) (h : φ q ≠ 0) :
    φ ((H.scaleRoots q).eval p) = 0 ↔ H.eval₂ φ (φ p / φ q) = 0 := by
  rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (φ p) h, Polynomial.scaleRoots_eval₂_mul_of_commute _ _ _ (.all _ _) fun _ _ => .all _ _,
    mul_div_cancel₀ (φ p) h, mul_eq_zero, or_iff_right (pow_ne_zero _ h)]

variable {𝔄 : Type} [CommRing 𝔄] [IsDomain 𝔄] [Algebra ℂ 𝔄] (Φ : MvPolynomial κ ℂ →ₐ[ℂ] 𝔄) {Z : Set (κ → ℂ)}
def exists_fraction_of_adjoin_eq : MvPolynomial κ ℂ →+* FractionRing 𝔄 := (algebraMap 𝔄 _).comp Φ.toRingHom
def grid_data_condition (R D : MvPolynomial κ ℂ) : Prop := (exists_fraction_of_adjoin_eq Φ).IsIntegralElem (exists_fraction_of_adjoin_eq Φ R / exists_fraction_of_adjoin_eq Φ D)
variable {Φ}
theorem finrank_map_of_injective_on : exists_fraction_of_adjoin_eq Φ P = 0 ↔ Φ P = 0 := by
  exact map_eq_zero_iff _ (IsFractionRing.injective 𝔄 _)
theorem integral_relation_iff_monic_scale_roots (h : Φ D ≠ 0) : grid_data_condition Φ R D ↔ ∃ H : Polynomial (MvPolynomial κ ℂ), H.Monic ∧ Φ ((H.scaleRoots D).eval R) = 0 := by
  exact exists_congr fun H => and_congr_right fun _ => (sum_mul_pow_eq_pow_mul_sum _ H R D (mt finrank_map_of_injective_on.1 h)).symm.trans finrank_map_of_injective_on
variable (hz : ∀ P, Φ P = 0 ↔ ∀ x ∈ Z, eval x P = 0) (hs : ∀ x ∈ Z, ∀ t : ℂ, t • x ∈ Z)
include hz hs
omit [IsDomain 𝔄] in
theorem scale_mem_kernel (h : Φ P = 0) (l : ℂ) : Φ (scaled_from_cols_weight_le l P) = 0 := by
  exact (hz _).2 fun x m => (eval_scaled_polynomial_1 l x P).trans ((hz _).1 h _ (hs x m l))
omit [IsDomain 𝔄] in
theorem coeff_eq_aeval_homogeneous_component_1 (h : Φ P = 0) (j : ℕ) : Φ ((common_zero_iff_of_span_eq P).coeff j) = 0 := by
  exact coeff_eq_homogeneous_component_2 P j ▸ valuation_coeff_le_of_vandermonde (LinearMap.ker Φ.toLinearMap) (fun l _ => scale_mem_kernel hz hs h l) j
theorem grid_data_condition.co (h : grid_data_condition Φ R D) (d : D.IsHomogeneous δ) (d0 : Φ D ≠ 0) (j : ℕ) : grid_data_condition Φ ((common_zero_iff_of_span_eq R).coeff j) D := by
  have mu : ∀ c R, grid_data_condition Φ R D → grid_data_condition Φ (c * R) D := fun c R a => by
    rw [grid_data_condition, map_mul, mul_div_assoc]; exact (exists_fraction_of_adjoin_eq Φ).isIntegralElem_map.mul _ a
  rw [coeff_eq_homogeneous_component_2]
  refine valuation_coeff_le_of_vandermonde ⟨⟨⟨{R | grid_data_condition Φ R D}, fun a b => ?_⟩, by simpa using mu 0 R h⟩, fun c x a => (smul_eq_C_mul x c).symm ▸ mu _ x a⟩ (fun l analytic_at_of_local_condition => ?_) j
  · show (exists_fraction_of_adjoin_eq Φ).IsIntegralElem _
    rw [map_add, add_div]; exact RingHom.IsIntegralElem.add _ a b
  obtain ⟨H, m, e⟩ := (integral_relation_iff_monic_scale_roots d0).1 h
  have c0 : Φ (C l ^ δ) ≠ 0 := by simp [analytic_at_of_local_condition]
  have := (integral_relation_iff_monic_scale_roots (Φ := Φ) (R := scaled_from_cols_weight_le l R) (D := scaled_from_cols_weight_le l D) (by rw [scale_homogeneous_polynomial l d, map_mul]; exact mul_ne_zero d0 c0)).2 ⟨H.map (scaled_from_cols_weight_le l), m.map _, by
    rw [← Polynomial.map_scaleRoots _ _ _ (by simp [m]), Polynomial.eval_map, Polynomial.eval₂_at_apply]; exact scale_mem_kernel hz hs e l⟩
  convert RingHom.IsIntegralElem.mul _ this ((exists_fraction_of_adjoin_eq Φ).isIntegralElem_map (x := C l ^ δ)) using 1
  rw [scale_homogeneous_polynomial l d, map_mul, ← div_div, div_mul_cancel₀ _ (mt finrank_map_of_injective_on.1 c0)]
  rfl
theorem low (h : R.IsHomogeneous j) (d : D.IsHomogeneous δ) (d0 : Φ D ≠ 0) (l : j < δ)
    (e : (exists_fraction_of_adjoin_eq Φ R / exists_fraction_of_adjoin_eq Φ D) ^ (δ + 1) = exists_fraction_of_adjoin_eq Φ P / exists_fraction_of_adjoin_eq Φ D) : Φ R = 0 := by
  have d1 := mt finrank_map_of_injective_on.1 d0
  rw [div_pow, div_eq_div_iff (pow_ne_zero _ d1) d1, ← sub_eq_zero, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_sub, finrank_map_of_injective_on] at e
  have := coeff_eq_aeval_homogeneous_component_1 hz hs e (j * (δ + 1) + δ)
  rw [map_sub, homogeneous_image_eq_monomial ((h.pow _).mul d), map_mul common_zero_iff_of_span_eq, homogeneous_image_eq_monomial (d.pow _), Polynomial.coeff_sub, Polynomial.coeff_monomial_same,
    ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, Polynomial.coeff_mul_X_pow', ite_eq_right (by nlinarith), sub_zero, map_mul,
    map_pow] at this
  exact pow_eq_zero_iff δ.succ_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right d0)
theorem homogeneous_fraction_of_integrality {N : ℕ} (d : D.IsHomogeneous δ) (d0 : Φ D ≠ 0) (h : ∀ x, (exists_fraction_of_adjoin_eq Φ).IsIntegralElem x → ∃ (m : ℕ) (c R : Fin m → _),
      (∀ a, (R a).totalDegree ≤ N ∧ grid_data_condition Φ (R a) D) ∧ x = exists_fraction_of_adjoin_eq Φ (∑ a, R a * c a) / exists_fraction_of_adjoin_eq Φ D) (hP : P.IsHomogeneous (i + k))
    (hQ : Q.IsHomogeneous i) (q0 : Φ Q ≠ 0) (iq : grid_data_condition Φ P Q) : ∃ (m : ℕ) (e : Fin m → ℕ) (c R : Fin m → MvPolynomial κ ℂ),
      (∀ a, e a ≤ N ∧ e a ≤ k ∧ (c a).IsHomogeneous (k - e a) ∧ (R a).IsHomogeneous (δ + e a) ∧ grid_data_condition Φ (R a) D) ∧
        Φ (P * D - (∑ a, c a * R a) * Q) = 0 := by
  obtain ⟨m, c, R, r1, r2⟩ := h _ iq
  have ho : ∀ (P : MvPolynomial κ ℂ) j, ((common_zero_iff_of_span_eq P).coeff j).IsHomogeneous j := fun P j => coeff_eq_homogeneous_component_2 P j ▸ homogeneousComponent_isHomogeneous j P
  rw [div_eq_div_iff (mt finrank_map_of_injective_on.1 q0) (mt finrank_map_of_injective_on.1 d0), ← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, finrank_map_of_injective_on] at r2
  have := coeff_eq_aeval_homogeneous_component_1 hz hs r2 (δ + k + i)
  rw [map_sub, homogeneous_image_eq_monomial (hP.mul d), map_mul common_zero_iff_of_span_eq, homogeneous_image_eq_monomial hQ, Polynomial.coeff_sub, Polynomial.coeff_monomial, ite_eq_left (by omega),
    Polynomial.coeff_mul_monomial] at this
  let e : Fin m × Fin (k + 1) → ℕ := fun a => if a.2 ≤ N then a.2 else 0
  refine ⟨_, e ∘ finProdFinEquiv.symm, (fun a => if a.2 ≤ N then (common_zero_iff_of_span_eq (c a.1)).coeff (k - e a) else 0) ∘ finProdFinEquiv.symm,
    (fun a => (common_zero_iff_of_span_eq (R a.1)).coeff (δ + e a)) ∘ finProdFinEquiv.symm, finProdFinEquiv.forall_congr_right.1 fun a => ?_, ?_⟩
  · simp only [Function.comp, Equiv.symm_apply_apply]
    refine ⟨?_, ?_, ?_, ho _ _, (r1 _).2.co hz hs d d0 _⟩
    · simp only [e]; split_ifs <;> omega
    · simp only [e]; split_ifs <;> omega
    · split_ifs
      exacts [ho _ _, isHomogeneous_zero _ _ _]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← this]
  simp only [Function.comp, Equiv.symm_apply_apply, map_sub, map_mul, map_sum, Polynomial.finset_sum_coeff]
  refine congrArg (_ - · * _) (Finset.sum_congr rfl fun a _ => ?_)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one, add_assoc, map_sum,
    Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range δ) fun j m => ?_, zero_add, Finset.sum_range]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [e, map_mul, Nat.add_sub_add_left]
    split_ifs with l
    · exact mul_comm _ _
    · rw [coeff_eq_homogeneous_component_2 (R a) (δ + j), homogeneousComponent_eq_zero _ _ (by have := (r1 a).1; omega), map_zero, zero_mul, zero_mul]
  · have ist_101 := (r1 a).2.co hz hs d d0 j
    let _ := (exists_fraction_of_adjoin_eq Φ).toAlgebra
    obtain ⟨_, _, _, -, e⟩ := h _ (IsIntegral.pow ist_101 (δ + 1))
    rw [map_mul, low hz hs (ho _ j) d d0 (Finset.mem_range.1 m) e, zero_mul]

end PolynomialMethods.K.NormalizedWeightCoordinates
