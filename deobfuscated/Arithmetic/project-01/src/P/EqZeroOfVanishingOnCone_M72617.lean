import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.SubstitutionAdditionLaw_M29070
import P.ExistsBoundedReductionOfLocalBounds_M65448
import P.BoundedLieEquations_M47997
import P.RationalSymplecticTransport_M56999

set_option linter.unusedSectionVars false
namespace TupleClosureAxioms.H

open MvPolynomial ComplexArithmetic.K Filter Topology Matrix
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
  {U : Set E} {g : E → ι → ℂ} {F : E → ℂ}

theorem eq_zero_of_vanishing_on_cone (h : Cone U g) {u₀ : E} (hu : u₀ ∈ U) {L : Matrix (Fin (Module.finrank ℂ E + 1)) ι ℂ}
    (L1 : ∀ (t : E) (c : ℂ), L.mulVec (fderiv ℂ g u₀ t + c • g u₀) = 0 → t = 0 ∧ c = 0)
    {D : MvPolynomial _ ℂ} (z : ∀ u ∈ U, ∀ c : ℂ, eval (L.mulVec (c • g u)) D = 0) : D = 0 := by
  have := FiniteDimensional.complete ℂ E
  let CompatibleTorsionAction := LinearMap.toContinuousLinearMap L.mulVecLin
  have estimate_of_bounded_index := analytic_at_scalar_mul_cone h (w := (1, u₀)) hu
  have pri_104 := ((hasFDerivAt_fst (𝕜 := ℂ) (p := ((1 : ℂ), u₀))).smul
    ((h.ana_103 u₀ hu).differentiableAt.hasFDerivAt.comp ((1 : ℂ), u₀) hasFDerivAt_snd)).fderiv
  have h_loc_15551 := CompatibleTorsionAction.hasStrictFDerivAt.comp ((1 : ℂ), u₀) estimate_of_bounded_index.hasStrictFDerivAt
  have ap : ∀ w : ℂ × E, CompatibleTorsionAction.comp (fderiv ℂ (fun w : ℂ × E => w.1 • g w.2) (1, u₀)) w =
      L.mulVec (fderiv ℂ g u₀ w.2 + w.1 • g u₀) := fun w => by
    erw [pri_104]
    simp [CompatibleTorsionAction, Matrix.mulVec_add, Matrix.mulVec_smul]
  generalize CompatibleTorsionAction.comp (fderiv ℂ (fun w : ℂ × E => w.1 • g w.2) (1, u₀)) = Γ at h_loc_15551 ap
  have inj : Function.Injective Γ.toLinearMap := (injective_iff_map_eq_zero _).2 fun w e =>
    Prod.ext (L1 _ _ ((ap w).symm.trans e)).2 (L1 _ _ ((ap w).symm.trans e)).1
  have sj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [add_comm])).1 inj
  let Γ' := (LinearEquiv.ofBijective _ ⟨inj, sj⟩).toContinuousLinearEquiv
  replace h_loc_15551 : HasStrictFDerivAt (fun w : ℂ × E => L.mulVec (w.1 • g w.2))
    (Γ' : ℂ × E →L[ℂ] _) (1, u₀) := h_loc_15551
  have number_field_pair_height : ∀ᶠ w : ℂ × E in 𝓝 (1, u₀), w.2 ∈ U :=
    continuousAt_snd.eventually (h.isOpen.mem_nhds hu)
  by_contra hD
  have := frequently_eval_ne_zero hD (L.mulVec ((1 : ℂ) • g u₀))
  rw [← h_loc_15551.map_nhds_eq_of_equiv, frequently_map] at this
  obtain ⟨w, tez_100, twm_100⟩ := (this.and_eventually number_field_pair_height).exists
  exact tez_100 (z _ twm_100 _)

theorem exists_monic_relation_on_cone (h : Cone U g) (h' : Cone U (ext F g)) : ∃ Q : Polynomial (MvPolynomial ι ℂ), Q.Monic ∧
    ∀ u ∈ U, ∀ c : ℂ, Q.eval₂ (eval (c • g u)) (c * F u) = 0 := by
  classical
  let e := Fintype.equivFin ι
  let e' : Option ι → Fin (Fintype.card ι + 1) := fun o => o.elim 0 fun i => (e i).succ
  have : ¬ ∀ P : MvPolynomial (Option ι) ℂ, (∀ u ∈ U, ∀ c : ℂ, eval (c • ext F g u) P = 0) →
      eval (fun o => o.elim 1 fun _ => (0 : ℂ)) P = 0 := fun k => by
    obtain ⟨u, hu, c, e⟩ := h'.analytic_immersion_algebraic_dependence (fun e => one_ne_zero (congrFun e none)) k
    have e₁ : (1 : ℂ) = c * F u := congrFun e none
    exact h.ne u hu (funext fun i => (mul_eq_zero.1 (congrFun e (some i)).symm).resolve_left
      (left_ne_zero_of_mul_eq_one e₁.symm))
  push Not at this
  obtain ⟨P, P₁, P₂⟩ := this
  obtain ⟨Q, has_maximal_galois_displacement, weighted_value_condition⟩ := is_dependent_over_set.exists_monic_relation_of_homogeneous_eval (rename e' P) (c := 1) (by
    rw [eval_rename]
    convert P₂ using 3
    funext o
    cases o <;> simp [e'])
  refine ⟨Q.map (rename e.symm).toRingHom, has_maximal_galois_displacement.map _, fun u hu c => ?_⟩
  rw [Polynomial.eval₂_map, ← weighted_value_condition (c * F u) ((c • g u) ∘ e.symm) fun c' => ?_]
  · congr 1
    exact RingHom.ext fun p => eval_rename ..
  · rw [eval_rename, ← P₁ u hu (c' * c)]
    congr 2
    funext o
    cases o <;> simp [e', ext, mul_assoc]

theorem is_integral_of_monic_eval_zero {A R : Type} [CommRing A] [CommRing R] [Algebra A R] (ψ : MvPolynomial ι ℂ →+* R)
    (a : ∀ c, IsIntegral A (ψ (C c))) (b : ∀ i, IsIntegral A (ψ (X i))) {Q : Polynomial (MvPolynomial ι ℂ)}
    (m : Q.Monic) {x : R} (z : Q.eval₂ ψ x = 0) : IsIntegral A x := by
  have s : ∀ x, ψ x ∈ integralClosure A R := fun x => by
    induction x using MvPolynomial.induction_on with
    | C c => exact a c
    | add p q hp hq => exact map_add ψ p q ▸ add_mem hp hq
    | mul_X p i hp => exact map_mul ψ p _ ▸ mul_mem hp (b i)
  exact isIntegral_trans (A := integralClosure A R) _ ⟨Q.map (ψ.codRestrict (integralClosure A R) s), m.map _, by
    rw [Polynomial.eval₂_map]
    exact z⟩

theorem linear_projection_integrality_criterion {σ : Type} [Fintype σ] (h : Cone U g) (h' : Cone U (ext F g)) {u₀ : E} (hu : u₀ ∈ U) {L : Matrix σ ι ℂ}
    (L1 : ∀ D : MvPolynomial σ ℂ, (∀ u ∈ U, ∀ c : ℂ, eval (L.mulVec (c • g u)) D = 0) → D = 0)
    (L2 : ∀ i, ∃ Q : Polynomial (MvPolynomial σ ℂ), Q.Monic ∧
      ∀ u ∈ U, ∀ c : ℂ, Q.eval₂ (eval (L.mulVec (c • g u))) (c * g u i) = 0) :
    ∃ μ : Polynomial (MvPolynomial σ ℂ), μ.Monic ∧ 0 < μ.natDegree ∧ ∀ p : Polynomial (MvPolynomial σ ℂ),
      μ ∣ p ↔ ∀ u ∈ U, ∀ c : ℂ, p.eval₂ (eval (L.mulVec (c • g u))) (c * F u) = 0 := by
  classical
  choose Q has_maximal_galois_displacement weighted_value_condition using L2
  obtain ⟨Q₀, galois_extension_condition_3, CoordinateDifferentiation⟩ := exists_monic_relation_on_cone h h'
  let y : σ → MvPolynomial (Option ι) ℂ := fun i => ∑ l, C (L i l) * X (some l)
  have specialize_coefficients : ∀ z P, eval z (aeval y P) = eval (L.mulVec (z ∘ some)) P := fun z P => by
    rw [eval_aeval_eq_eval_comp]
    simp [y]
    rfl
  have ey' : ∀ z (P : Polynomial _) k, eval z (P.eval₂ (aeval y).toRingHom k) =
      P.eval₂ (eval (L.mulVec (z ∘ some))) (eval z k) := fun z P k => by
    rw [Polynomial.hom_eval₂]
    exact congrArg (fun φ => P.eval₂ φ _) (RingHom.ext (specialize_coefficients z))
  let I : Ideal (MvPolynomial (Option ι) ℂ) :=
    { carrier := {P | ∀ z ∈ coordinate_image U (ext F g), eval z P = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun a b z hz => by rw [map_add, a z hz, b z hz, add_zero]
      smul_mem' := fun _ _ a z hz => by rw [smul_eq_mul, map_mul, a z hz, mul_zero] }
  have hI : ∀ P, P ∈ I ↔ ∀ u ∈ U, ∀ c : ℂ, eval (c • ext F g u) P = 0 := fun _ =>
    ⟨fun k u hu c => k _ ⟨u, hu, c, rfl⟩, fun k _ ⟨u, hu, c, e⟩ => e ▸ k u hu c⟩
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun c => by simpa using (hI _).1 c _ hu 1, vanishing_product_on_coordinate_image h'⟩
  clear_value I
  obtain ⟨R, _, _, _, π, z0⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R)
      (π : MvPolynomial (Option ι) ℂ →ₐ[ℂ] R), ∀ P, π P = 0 ↔ P ∈ I :=
    ⟨_, _, inferInstance, _, Ideal.Quotient.mkₐ ℂ I, fun P => Ideal.Quotient.eq_zero_iff_mem⟩
  let _ := (π.comp (aeval y)).toRingHom.toAlgebra
  have valuation_bound_polynomial_eval : ∀ (P : Polynomial (MvPolynomial σ ℂ)) k,
      π (P.eval₂ (aeval y).toRingHom k) = Polynomial.aeval (π k) P := fun P k =>
    Polynomial.hom_eval₂ P _ π.toRingHom k
  have : FaithfulSMul (MvPolynomial σ ℂ) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 ((injective_iff_map_eq_zero _).2 fun P hP =>
      L1 P fun u hu c => by
        have := (hI (aeval y P)).1 ((z0 (aeval y P)).1 hP) u hu c
        rw [specialize_coefficients] at this
        exact this)
  have : IsScalarTower ℂ (MvPolynomial σ ℂ) R :=
    .of_algHom (π.comp (aeval y))
  have x : IsIntegral (MvPolynomial σ ℂ) (π (X none)) := by
    refine is_integral_of_monic_eval_zero (π.toRingHom.comp (rename some).toRingHom) (fun c => ?_) (fun i => ⟨Q i, has_maximal_galois_displacement i, (valuation_bound_polynomial_eval _ _).symm.trans
      ((z0 _).2 ((hI _).2 fun u hu c => ?_))⟩) galois_extension_condition_3 ((Polynomial.hom_eval₂ Q₀ (rename some).toRingHom π.toRingHom
        (X none)).symm.trans ((z0 _).2 ((hI _).2 fun u hu c => ?_)))
    · change IsIntegral _ (π (rename some (C c)))
      rw [rename_C, ← algebraMap_eq, AlgHom.commutes, IsScalarTower.algebraMap_apply ℂ
        (MvPolynomial σ ℂ)]
      exact isIntegral_algebraMap
    · rw [ey']
      change Polynomial.eval₂ _ (eval _ (rename some (X i))) _ = 0
      rw [rename_X, eval_X]
      exact weighted_value_condition i u hu c
    · rw [Polynomial.hom_eval₂, eval_X, ← CoordinateDifferentiation u hu c]
      exact congrArg (Q₀.eval₂ · _) (RingHom.ext fun p => eval_rename ..)
  refine ⟨_, minpoly.monic x, minpoly.natDegree_pos x, fun p => ?_⟩
  rw [← minpoly.isIntegrallyClosed_dvd_iff x, ← valuation_bound_polynomial_eval, z0, hI]
  exact forall₃_congr fun u _ c => by rw [ey', eval_X]; exact Iff.rfl

theorem exists_monic_relation (h : Cone U g) (h' : Cone U (ext F g)) {u₀ : E} (hu : u₀ ∈ U) :
    ∃ (L : Matrix (Fin (Module.finrank ℂ E + 1)) ι ℂ) (μ : Polynomial (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)),
      μ.Monic ∧ 0 < μ.natDegree ∧ ∀ p : Polynomial _,
        μ ∣ p ↔ ∀ u ∈ U, ∀ c : ℂ, p.eval₂ (eval (L.mulVec (c • g u))) (c * F u) = 0 :=
  (is_dependent_over_set.bounded_lie_equations h hu).imp fun _ a => linear_projection_integrality_criterion h h' hu (fun _ => eq_zero_of_vanishing_on_cone h hu a.1) a.2

theorem homogeneous_coeff_eval_eq_zero {σ : Type} (μ : Polynomial (MvPolynomial σ ℂ)) {x : σ → ℂ} {t : ℂ}
    (z : ∀ c : ℂ, μ.eval₂ (eval (c • x)) (c * t) = 0) (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), eval x (homogeneousComponent (d - k) (μ.coeff k)) * t ^ k = 0 := by
  have : ∀ a : MvPolynomial σ ℂ, ∃ p : Polynomial ℂ, (∀ c, p.eval c = eval (c • x) a) ∧
      ∀ d, p.coeff d = eval x (homogeneousComponent d a) := fun a => by
    refine ⟨∑ k ∈ Finset.range (a.totalDegree + 1), .monomial k (eval x (homogeneousComponent k a)), fun c => ?_,
      fun d => ?_⟩
    · rw [Polynomial.eval_finsetSum]
      conv_rhs => rw [← sum_homogeneousComponent a, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Adj_101.eval_smul_of_homogeneous (homogeneousComponent_isHomogeneous k a), Polynomial.eval_monomial, mul_comm]
    · simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs with o
      · rfl
      · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
  choose p p₁ p₂ using this
  have e : ∑ k ∈ Finset.range (μ.natDegree + d + 1), .C (t ^ k) * (p (μ.coeff k) * .X ^ k) = 0 :=
    Polynomial.funext fun c => by
      rw [Polynomial.eval_zero, ← z c, Polynomial.eval₂_eq_sum_range' _ (n := μ.natDegree + d + 1) (by omega),
        Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, p₁]
      ring
  have := congrArg (Polynomial.coeff · d) e
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow', p₂,
    Polynomial.coeff_zero] at this
  rw [← this, ← Finset.sum_subset (Finset.range_subset_range.2 (show d + 1 ≤ μ.natDegree + d + 1 by omega))
    fun k _ o => by rw [if_neg (by simpa using o), mul_zero]]
  exact Finset.sum_congr rfl fun k o => by rw [if_pos (by simpa [Nat.lt_succ_iff] using o), mul_comm]

theorem scaled_eval_relation {C δ : ℕ} (f : subgroup_growth_condition U (ext F g) C) (L : Matrix (Fin (Module.finrank ℂ E + 1)) ι ℂ) (o : 0 < δ)
    (m : ∀ p : Polynomial _, p.natDegree < δ →
      (∀ u ∈ U, ∀ c : ℂ, p.eval₂ (eval (L.mulVec (c • g u))) (c * F u) = 0) → p = 0) :
    δ ≤ (C * (Module.finrank ℂ E + 1)) ^ Module.finrank ℂ E := by
  classical
  generalize hs : Module.finrank ℂ E = s at L m
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = δ * (s + 1) := ⟨δ * (s + 1) - 1, Nat.sub_add_cancel (Nat.mul_pos o s.succ_pos)⟩
  let y : Fin (s + 1) → MvPolynomial (Option ι) ℂ := fun i => ∑ l, .C (L i l) * X (some l)
  have specialize_coefficients : ∀ z P, eval z (aeval y P) = eval (L.mulVec (z ∘ some)) P := fun z P => by
    rw [eval_aeval_eq_eval_comp]
    simp [y]
    rfl
  let κ := Fin δ × (Fin s → Fin δ)
  let ex (a : κ) : Fin (s + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (Fin.cons (k - a.1 - ∑ j, (a.2 j : ℕ)) fun j => a.2 j)
  let P (a : κ) : MvPolynomial (Option ι) ℂ := aeval y (monomial (ex a) (1 : ℂ)) * X none ^ (a.1 : ℕ)
  have hP : ∀ a, (P a).IsHomogeneous k := fun a => by
    have le : ∑ j, (a.2 j : ℕ) ≤ s * (δ - 1) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (a.2 j : ℕ)) (δ - 1) fun j _ =>
        Nat.le_sub_one_of_lt (a.2 j).2
    have := a.1.2
    have le' : s * (δ - 1) + δ ≤ k + 1 := by
      rw [hk, mul_add, mul_one, mul_comm δ]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _
    convert ((isHomogeneous_monomial (d := ex a) (1 : ℂ) rfl).aeval y (n := 1) fun i =>
      .sum _ _ _ fun l _ => isHomogeneous_C_mul_X ..).mul (isHomogeneous_X_pow none a.1)
    simp [ex, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    omega
  have li : LinearIndependent ℂ fun a (u : U) => eval (ext F g u) (P a) := Fintype.linearIndependent_iff.2 fun c z a => by
    have := m (∑ a, .monomial a.1 (monomial (ex a) (c a))) (lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le
      _ _ (n := δ - 1) fun a _ => (Polynomial.natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt a.1.2)) (by omega))
      fun u hu d => by
        have := congrArg (d ^ k * ·) (congrFun z ⟨u, hu⟩)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Pi.zero_apply, mul_zero,
          mul_left_comm (d ^ k), ← Adj_101.eval_smul_of_homogeneous (hP _)] at this
        rw [Polynomial.eval₂_finsetSum, ← this]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Polynomial.eval₂_monomial, map_mul, specialize_coefficients, map_pow, eval_X, ← mul_assoc, ← mul_one (c a), ← C_mul_monomial,
          map_mul, eval_C, mul_one]
        rfl
    have := congrArg (fun p => (p.coeff a.1).coeff (ex a)) this
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, coeff_sum, Polynomial.coeff_zero,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    rwa [Finset.sum_eq_single a (fun b _ n => ?_) (by simp), if_pos rfl, coeff_monomial, if_pos rfl] at this
    split_ifs with e
    · rw [coeff_monomial, if_neg fun e' => n (Prod.ext (Fin.ext e) (funext fun j => Fin.ext ?_))]
      simpa [ex] using DFunLike.congr_fun e' j.succ
    · rfl
  have := f k _ (P ∘ (Fintype.equivFin κ).symm) (fun _ => hP _) (li.comp _ (Equiv.injective _))
  rw [hs, hk, mul_left_comm, mul_pow, mul_comm] at this
  refine Nat.le_of_mul_le_mul_right (le_of_eq_of_le ?_ this) (pow_pos o s)
  simp [κ]

end TupleClosureAxioms.H
