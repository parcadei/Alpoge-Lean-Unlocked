import P.GaloisEquivariantOrbitData_M98976
import P.TenVariableDegreeInduction_M89297
import P.ExistsBihomogeneousCoordinates_M66894
import P.ExistsGradingOfHomogeneousKernel_M23563
import P.ExistsChartForParameterFiber_M57298
import P.VarImageMemDegreeOne_M86976
import P.ExistsEquivariantPolynomialDescent_M12599

namespace is_dependent_over_set

open CategoryTheory AlgebraicGeometry Limits MvPolynomial int_106 PairedCoreHypotheses
section

theorem exists_span_vanishing_family {ι L : Type} [Field L] (ε : Alg_100 →+* L) (f : MvPolynomial ι L) :
    ∃ T : Set (MvPolynomial ι Alg_100), f ∈ Ideal.span (map ε '' T) ∧
      ∀ z : ι → Alg_100, eval (ε ∘ z) f = 0 → ∀ q ∈ T, eval z q = 0 := by
  classical
  let _ := ε.toAlgebra
  let b := Module.Basis.ofVectorSpace Alg_100 L
  let q := fun m => ∑ d ∈ f.support, monomial d (b.repr (f.coeff d) m)
  let M := f.support.biUnion fun d => (b.repr (f.coeff d)).support
  have e : f = ∑ m ∈ M, C (b m) * map ε (q m) := by
    simp only [q, map_sum, map_monomial, Finset.mul_sum, C_mul_monomial]
    rw [Finset.sum_comm]
    refine f.as_sum.trans (Finset.sum_congr rfl fun d hd => ?_)
    rw [← map_sum]
    refine congrArg _ ((b.linearCombination_repr _).symm.trans ?_)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun d => (b.repr (f.coeff d)).support) hd) _ (by simp)]
    exact Finset.sum_congr rfl fun m _ => (Algebra.smul_def _ _).trans (mul_comm _ _)
  refine ⟨q '' M, e ▸ Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _
    (Ideal.subset_span ⟨_, ⟨m, hm, rfl⟩, rfl⟩), fun z hz => ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  refine linearIndependent_iff'.1 b.linearIndependent M (fun m => eval z (q m)) ?_ m hm
  rw [← hz, congrArg (eval _) e, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, eval_C, MvPolynomial.eval_map, ← eval₂_comp, Algebra.smul_def, mul_comm]
  rfl

variable {k : Equ_100} {G ι : Type} [MulAction (compatible_group_actions k) G] {x : G → ι → Alg_100}

variable (k x) in
noncomputable def geometric_relation_ideal : Ideal (MvPolynomial ι k) :=
  RingHom.ker (RingHom.pi fun z : G × Alg_100 => eval₂Hom (algebraMap k Alg_100) (z.2 • x z.1))

omit [MulAction (compatible_group_actions k) G] in
theorem mem_geometric_relation_ideal_iff {p : MvPolynomial ι k} :
    p ∈ geometric_relation_ideal k x ↔ ∀ a (c : Alg_100), eval₂ (algebraMap k Alg_100) (c • x a) p = 0 :=
  funext_iff.trans Prod.forall

omit [MulAction (compatible_group_actions k) G] in
theorem homogeneous_component_mem_relation_ideal {p : MvPolynomial ι k} (h : p ∈ geometric_relation_ideal k x) (n : ℕ) :
    homogeneousComponent n p ∈ geometric_relation_ideal k x := by
  refine mem_geometric_relation_ideal_iff.2 fun a c => ?_
  have : (∑ i ∈ Finset.range (p.totalDegree + 1), Polynomial.monomial i
      (eval₂ (algebraMap k Alg_100) (x a) (homogeneousComponent i p))) = 0 :=
    Polynomial.funext fun c => by
      rw [Polynomial.eval_zero, ← mem_geometric_relation_ideal_iff.1 h a c, ← congrArg (eval₂ _ _)
        (sum_homogeneousComponent p), eval₂_sum, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [eval_two_homogeneous_smul (homogeneousComponent_isHomogeneous i p), Polynomial.eval_monomial, mul_comm]
  have := congrArg (Polynomial.coeff · n) this
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range, Polynomial.coeff_zero] at this
  split_ifs at this with c
  · rw [eval_two_homogeneous_smul (homogeneousComponent_isHomogeneous n p), this, mul_zero]
  · rw [homogeneousComponent_eq_zero _ _ (by omega), eval₂_zero]

theorem vanishes_on_scalar_orbit (h : EquivariantProjectiveCoordinates k x) {R : Type} [CommRing R] (τ : MvPolynomial ι Alg_100 →+* R)
    (hτ : ∀ p ∈ geometric_relation_ideal k x, τ (map (algebraMap k Alg_100) p) = 0) {f : MvPolynomial ι Alg_100}
    (hf : ∀ a (c : Alg_100), eval (c • x a) f = 0) : τ f = 0 := by
  obtain ⟨T, h1, h2, h3⟩ := ComplexArithmetic.K.exists_equivariant_polynomial_descent k f
  refine (Ideal.span_le (I := RingHom.ker τ)).2 (fun m hm => ?_) h2
  obtain ⟨p, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap k Alg_100) (x := m)).2
    fun c hc => by
      obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, h1 m hm d⟩, rfl⟩
  refine hτ p (mem_geometric_relation_ideal_iff.2 fun a c => (MvPolynomial.eval_map _ _ _).symm.trans (h3 _ (fun g => ?_) _ hm))
  obtain ⟨c', e⟩ := h.smul g a
  rw [← hf (g • a) (g.1 c * c'), mul_smul, ← e]
  exact congrArg (eval · f) (funext fun i => map_mul g.1 _ _)

open TensorProduct in
theorem is_domain_base_change (h : EquivariantProjectiveCoordinates k x) {A : Type} [CommRing A] [Algebra k A]
    {π : MvPolynomial ι k →ₐ[k] A} (hπ : Function.Surjective π) (z : ∀ p, π p = 0 ↔ p ∈ geometric_relation_ideal k x)
    (L : Type) [Field L] [Algebra k L] : IsDomain (L ⊗[k] A) := by
  wlog _ : IsAlgClosed L generalizing L with H
  · have := H (AlgebraicClosure L) inferInstance
    exact Function.Injective.isDomain (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom k L (AlgebraicClosure L)) (AlgHom.id k A))
      (Module.Flat.rTensor_preserves_injective_linearMap
        (IsScalarTower.toAlgHom k L (AlgebraicClosure L)).toLinearMap (RingHom.injective _))
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic k Alg_100 := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  let ε : Alg_100 →ₐ[k] L := IsAlgClosed.lift
  let τ : MvPolynomial ι L →ₐ[L] L ⊗[k] A := aeval fun i => 1 ⊗ₜ π (X i)
  have t1 : ∀ p, τ (map ε.toRingHom (map (algebraMap k Alg_100) p)) = 1 ⊗ₜ π p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [map_C, map_C, aeval_C, show ε.toRingHom _ = _ from ε.commutes a,
        ← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
      exact congrArg _ (π.commutes a).symm
    | add p q hp hq => simp only [map_add, hp, hq, tmul_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp, map_mul, map_X, map_X, aeval_X,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have t2 : Function.Surjective τ := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul l a =>
      obtain ⟨p, rfl⟩ := hπ a
      exact ⟨_, (map_smul τ l _).trans ((congrArg _ (t1 p)).trans (by simp [smul_tmul']))⟩
    | add _ _ a b =>
      obtain ⟨f, rfl⟩ := a
      obtain ⟨g, rfl⟩ := b
      exact ⟨f + g, map_add _ _ _⟩
  have matrix_submodule_bound_combined : ∀ a (c : Alg_100) f, τ f = 0 → eval (ε.toRingHom ∘ (c • x a)) f = 0 := fun a c f hf => by
    let ψ : A →+* L := π.toRingHom.liftOfSurjective hπ ⟨(ε.comp (aeval (c • x a))).toRingHom,
      fun p hp => (congrArg ε (mem_geometric_relation_ideal_iff.1 ((z p).1 hp) a c)).trans (map_zero _)⟩
    have hψ : ∀ p, ψ (π p) = ε (aeval (c • x a) p) := RingHom.liftOfSurjective_comp_apply _ _ _
    let Φ := Algebra.TensorProduct.lift (AlgHom.id k L) ⟨ψ, fun r =>
      (congrArg ψ (π.commutes r).symm).trans ((hψ _).trans ((ε.comp (aeval (c • x a))).commutes r))⟩
      fun _ _ => .all _ _
    rw [← map_zero Φ, ← hf]
    refine RingHom.congr_fun (ringHom_ext (f := eval _) (g := Φ.toRingHom.comp τ.toRingHom)
      (fun l => ?_) fun i => ?_) f
    · simp [Φ, τ]
    · simp [Φ, τ, hψ]
  have integral_base_of_positive_level : ∀ {f T}, f ∈ Ideal.span (map ε.toRingHom '' T) →
      (∀ q ∈ T, ∀ a (c : Alg_100), eval (c • x a) q = 0) → τ f = 0 := fun hf hT =>
    (Ideal.span_le (I := RingHom.ker τ)).2 (by
      rintro _ ⟨q, hq, rfl⟩
      exact vanishes_on_scalar_orbit h (τ.toRingHom.comp (map ε.toRingHom)) (fun p hp => (t1 p).trans (by
        rw [(z p).2 hp, tmul_zero])) (hT q hq)) hf
  have : Nontrivial (L ⊗[k] A) := ⟨1, 0, fun e =>
    h.nonempty.elim fun a => by simpa using matrix_submodule_bound_combined a 1 1 ((map_one τ).trans e)⟩
  have : NoZeroDivisors (L ⊗[k] A) := ⟨fun {z w} e => by
    obtain ⟨f, rfl⟩ := t2 z
    obtain ⟨g, rfl⟩ := t2 w
    obtain ⟨T, a1, a2⟩ := exists_span_vanishing_family ε.toRingHom f
    obtain ⟨T', evr_100, blm_100⟩ := exists_span_vanishing_family ε.toRingHom g
    refine or_iff_not_imp_left.2 fun c => integral_base_of_positive_level evr_100 fun q' hq' => by_contra fun c' =>
      c (integral_base_of_positive_level a1 fun q hq => (h.minimal_relation_of_independent_eval q q' fun a c => ?_).resolve_right c')
    have := matrix_submodule_bound_combined a c _ ((map_mul τ f g).trans e)
    rw [map_mul, mul_eq_zero] at this ⊢
    exact this.imp (a2 _ · q hq) (blm_100 _ · q' hq')⟩
  exact NoZeroDivisors.to_isDomain _

end

theorem EquivariantProjectiveCoordinates.smooth_frame_specialization_1 {k : Equ_100} {G ι : Type} [Finite ι] [MulAction (compatible_group_actions k) G] {x : G → ι → Alg_100}
    (h : EquivariantProjectiveCoordinates k x) : ∃ (X : Over (Spec (.of k))) (_ : IsProper X.hom)
      (_ : GeometricallyIntegral X.hom) (c : SmoothCoordinateFrame X ι) (θ : (spec (algebraMap k Alg_100) ⟶ X) ≃ G),
      (∀ P, c.EtaleSolution P.left (x (θ P))) ∧ ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R),
        (∃ j, IsUnit (y j)) → ((∃ P : spec e ⟶ X, c.EtaleSolution P.left y) ↔ ∀ (p : MvPolynomial ι k) d,
          p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k Alg_100) (x a) p = 0) → eval₂ e y p = 0) := by
  obtain ⟨A, _, _, π, hπ, z⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A)
      (π : MvPolynomial ι k →ₐ[k] A), Function.Surjective π ∧ ∀ p, π p = 0 ↔ p ∈ geometric_relation_ideal k x :=
    ⟨_, _, _, Ideal.Quotient.mkₐ k (geometric_relation_ideal k x), Ideal.Quotient.mkₐ_surjective k _,
      fun p => Ideal.Quotient.eq_zero_iff_mem⟩
  have hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0 := fun p n e =>
    (z _).2 (homogeneous_component_mem_relation_ideal ((z _).1 e) n)
  obtain ⟨_⟩ := exists_grading_of_homogeneous_kernel hπ hk
  have g : ∀ n a, a ∈ (homogeneousSubmodule ι k n).map π.toLinearMap ↔
      ∃ p : MvPolynomial ι k, p.IsHomogeneous n ∧ π p = a := fun _ _ => Iff.rfl
  have : IsDomain A :=
    have := is_domain_base_change h hπ z k
    (Algebra.TensorProduct.lid k _).symm.toMulEquiv.isDomain _
  have : GeometricallyIntegral (specMap_1 (algebraMap k A)) := by
    refine ⟨geometrically_iff_of_commRing.2 fun L _ _ Z a b H => ?_⟩
    have := is_domain_base_change h hπ z L
    exact IsIntegral.of_isIso (H.flip.isoPullback ≪≫ pullbackSpecIso k L _).inv
  have un : ∀ y : ι → Alg_100, y ≠ 0 → ∃ j, IsUnit (y j) := fun y hy =>
    (Function.ne_iff.1 hy).imp fun _ => Ne.isUnit
  have homogeneous_system_of_integral_extension : ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R), (∃ j, IsUnit (y j)) →
      ((∃ P : spec e ⟶ scheme_over_field_1 _, (smooth_frame_of_surjection g hπ).EtaleSolution P.left y) ↔ ∀ (p : MvPolynomial ι k) d,
        p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k Alg_100) (x a) p = 0) → eval₂ e y p = 0) :=
    fun R _ e y hy => (exists_etale_solution_iff_homogeneous_vanishing g hπ hk e hy).trans (forall₃_congr fun p d hp => imp_congr_left
      ((z p).trans (mem_geometric_relation_ideal_iff.trans ⟨fun H a => by simpa using H a 1, fun H a c => by
        rw [eval_two_homogeneous_smul hp, H, mul_zero]⟩)))
  choose P hP using fun a => (homogeneous_system_of_integral_extension _ (algebraMap k Alg_100) (x a) (un _ (h.ne a))).2 fun _ _ _ H => H a
  have bij : Function.Bijective P := ⟨fun a b e => by
    obtain ⟨u, hu⟩ := (SmoothCoordinateFrame.EtaleSolution.smul _ (hP b)).1 (e ▸ hP a)
    exact h.inj a b u hu, fun Q => by
    obtain ⟨y, hy⟩ := (smooth_frame_of_surjection g hπ).exists_etale_solution Q.left
    have mixed_anticommutator_eq_scaled_delta : ∃ j, IsUnit (y j) := hy.imp fun _ H => H.2.1
    have frame_residual : y ≠ 0 := fun e => mixed_anticommutator_eq_scaled_delta.elim fun j H => H.ne_zero (congrFun e j)
    obtain ⟨a, c, rfl⟩ := h.closed y frame_residual fun f hf => vanishes_on_scalar_orbit h (eval y) (fun p hp => by
      rw [MvPolynomial.eval_map, ← sum_homogeneousComponent p, eval₂_sum]
      exact Finset.sum_eq_zero fun n _ => (exists_etale_solution_iff_homogeneous_vanishing g hπ hk _ mixed_anticommutator_eq_scaled_delta).1 ⟨Q, hy⟩ _ n
        (homogeneousComponent_isHomogeneous n p) (hk p n ((z p).2 hp))) hf
    exact ⟨a, SmoothCoordinateFrame.EtaleSolution.ext _ ((SmoothCoordinateFrame.EtaleSolution.smul _ (hP a)).2
      ⟨Units.mk0 c (left_ne_zero_of_smul frame_residual), rfl⟩) hy⟩⟩
  obtain ⟨a⟩ := h.nonempty
  obtain ⟨j, hj⟩ := un _ (h.ne a)
  refine ⟨_, proper_of_surjective_presentation g hπ, geometrically_integral_of_degree_one _ (var_image_mem_degree_one g j) fun e => hj.ne_zero ?_,
    smooth_frame_of_surjection g hπ, (Equiv.ofBijective P bij).symm, fun Q => ?_, homogeneous_system_of_integral_extension⟩
  · simpa using mem_geometric_relation_ideal_iff.1 ((z _).1 e) a 1
  · obtain ⟨a, rfl⟩ := bij.2 Q
    rw [Equiv.ofBijective_symm_apply_apply]
    exact hP a

end is_dependent_over_set
