import P.IntegralValuationPresentation_M93984
import P.ProjectiveGeneratorsTrdegBound_M11245

set_option autoImplicit false

open MvPolynomial IntermediateField

namespace ProjectiveVarieties_1.B

theorem mv_polynomial_derivative_bound.symplectic_similitude_product_transport (sub : UniformBounds_1.parabolic_automorphism_condition) {k A B : Type} [Field k] [CharZero k] [Field A] [Field B] [Algebra k A] [Algebra k B] (e : A →ₐ[k] B)
    (s : Function.Surjective e) (f : UniformBounds_1.extension_valuation_condition k A) (g : GT.GeneralType_1 k A) : GT.GeneralType_1 k B :=
  have := fg_top_iff.1 f
  sub k k B A e g (fg_top_iff.2 (.of_surjective e s))
    ⟨fun b => isAlgebraic_algebraMap (⟨b, subset_adjoin k _ (s b)⟩ : adjoin k (Set.range e))⟩

theorem mv_polynomial_derivative_bound.homogeneous_system_of_integral_extension (ge : polynomial_system_jacobian_and_base_change) (bounded_relation_complexity_of_section_coordinate : analytic_polynomial_condition) {N c d : ℕ} {k R J : Type} [Field k] [IsAlgClosed k] [Field R] [Algebra k R] [Fintype J]
    {G : J → is_polynomial_map N k} (hG : ∀ j, (G j).IsHomogeneous d) (cont_diff_at_smul_fderiv_apply : polynomial_map_family_bound c G) {x : Fin N → R} (g : DifferentialCoordinateSystem G x) {l : Fin N}
    (n : x l ≠ 0) (P : is_polynomial_map N k) : aeval ((x l)⁻¹ • x) P = 0 ↔ ∀ z, z l = 1 → (∀ j, eval z (G j) = 0) → eval z P = 0 := by
  obtain ⟨m, F, h, hF, rfl⟩ := ProjectiveDerivations.exists_homogeneous_substitution l P
  have e : aeval ((x l)⁻¹ • x) (F + (X l - 1) * h) = (x l)⁻¹ ^ m * aeval x F := by
    rw [aeval_def x, ← ProjectiveDerivations.eval_weighted_homogeneous_scale _ _ _ hF, ← aeval_def]
    simp [n]
  have on := fun z => ((ge N k J G).1 k (RingHom.id k) z).1
  rw [e, mul_eq_zero_iff_left (pow_ne_zero m (inv_ne_zero n))]
  refine ⟨fun q z map_zeta_ratio_inv_action determinant_product_equations_of_fintype => ?_, fun q => ?_⟩
  · obtain ⟨e, he⟩ := (g.2 F m hF).2 q l
    simpa [map_zeta_ratio_inv_action] using ((on z).2 ⟨Function.ne_iff.2 ⟨l, map_zeta_ratio_inv_action.trans_ne one_ne_zero⟩, determinant_product_equations_of_fintype⟩).2 _ he
  · have := (g.2 _ _ ((isHomogeneous_X k l).mul hF)).1 (bounded_relation_complexity_of_section_coordinate N c k J G cont_diff_at_smul_fderiv_apply (X l * F) k (RingHom.id k) fun z p => by
      rw [eval₂_mul, eval₂_X]
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun z0 => ?_)
      have t := q ((z l)⁻¹ • z) (inv_mul_cancel₀ z0) fun j =>
        (ProjectiveDerivations.eval_weighted_homogeneous_scale (RingHom.id k) _ z (hG j)).trans (mul_eq_zero_of_right _ (((on z).1 p).2 j))
      have t' : eval₂ (RingHom.id k) ((z l)⁻¹ • z) F = 0 := by simpa [z0] using t
      rwa [ProjectiveDerivations.eval_weighted_homogeneous_scale _ _ _ hF, mul_eq_zero_iff_left (pow_ne_zero m (inv_ne_zero z0))] at t')
    rwa [map_mul, aeval_X, mul_eq_zero_iff_left n] at this

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem mv_polynomial_derivative_bound.den {σ A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] (I : Ideal (MvPolynomial σ A))
    (f : MvPolynomial σ A) (h : map (algebraMap A K) f ∈ I.map (map (algebraMap A K))) : ∃ v : A, v ≠ 0 ∧ C v * f ∈ I := by
  obtain ⟨_, ⟨v, m, rfl⟩, q⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors A).map (C (σ := σ)))
    (MvPolynomial σ K) I f).1 h
  exact ⟨v, nonZeroDivisors.ne_zero m, q⟩

open mv_polynomial_derivative_bound

theorem polynomial_condition_of_finite_field : ArithmeticAtlasHypotheses → finite_fiber_dedekind_condition → geometric_reduction_with_prescribed_trdeg → ideal_norm_condition_4 := fun o admissible_polynomial_family_estimate gi N n d K J ι _ _ _ _ y G top hG => by
  let f : MvPolynomial ι ℚ →+* K := (aeval y : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom
  let A := MvPolynomial ι ℚ ⧸ RingHom.ker f
  let mk : MvPolynomial ι ℚ →+* A := Ideal.Quotient.mk _
  let _ : Algebra A K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap A K (mk P) = aeval y P := RingHom.kerLift_mk f
  have pr := RingHom.ker_isPrime f
  have : CharZero A := RingHom.charZero (RingHom.kerLift f)
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  have : IsFractionRing A K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (mem_adjoin_range_iff ℚ y z).1 (top.ge trivial)
    exact ⟨mk p, mk q, by rw [am, am, e]⟩
  have fb : ∀ (F : Type) [Field F] [CharZero F] (φ : A →+* F) (y' : ι → F), (∀ P, φ (mk P) = aeval y' P) → eval_eq_zero_of_aeval_eq_zero_of_indep φ (eval_eq_zero_of_aeval_eq_zero_of_indep mk G) = exi_113 G y' :=
    fun F _ _ φ y' h => funext fun j => (map_map mk φ (G j)).trans (congrArg (fun t => map t (G j)) (RingHom.ext h))
  suffices h : ∃ u : A, u ≠ 0 ∧ ∀ (F : Type) [Field F] [CharZero F] (φ : A →+* F) (y' : ι → F), (∀ P, φ (mk P) = aeval y' P) → φ u ≠ 0 →
      bounded_family_with_general_type_model n d (exi_113 G y') → bounded_family_with_general_type_model n d (exi_113 G y) by
    obtain ⟨u, u0, h⟩ := h
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
    exact ⟨u, fun e => u0 (Ideal.Quotient.eq_zero_iff_mem.2 e), fun F _ _ y' r q =>
      h F (Ideal.Quotient.lift _ (aeval y' : MvPolynomial ι ℚ →ₐ[ℚ] F).toRingHom r) y' (fun _ => rfl) q⟩
  obtain ⟨u, u0, hu⟩ := gi N n d A K J (eval_eq_zero_of_aeval_eq_zero_of_indep mk G) fun j => (hG j).map mk
  rw [fb K _ y am] at hu
  by_cases c : polynomial_family_bounds n d 0 0 (exi_113 G y) ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x : Fin N → R), polynomial_system_point_condition (exi_113 G y) x ∧
    Algebra.trdeg K R = n ∧ UniformBounds_1.GeometricReductionHypotheses K R
  swap
  · exact ⟨u, u0, fun F _ _ φ y' h q g => (c (hu F φ q inferInstance (fb F φ y' h ▸ g))).elim⟩
  obtain ⟨fa, R, _, _, x, exists_uniform_factorial_threshold, tr, ge⟩ := c
  choose s s0 g hg using fun l => o.general_position_analytic_theorem ι (Fin N) (insert (X (.inr l) - 1) (Set.range fun j =>
    eval₂ (rename Sum.inl : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial (ι ⊕ Fin N) ℚ).toRingHom (fun i => X (.inr i)) (G j))) _ pr
  have up : ∀ (F : Type) [Field F] [CharZero F] (φ : A →+* F) (y' : ι → F), (∀ P, φ (mk P) = aeval y' P) → polynomial_family_bounds n d 0 0 (exi_113 G y') →
      ∀ (R' : Type) [Field R'] [Algebra F R'] (x' : Fin N → R') l, φ (mk (s l)) ≠ 0 → polynomial_system_point_condition (exi_113 G y') x' → UniformBounds_1.GeometricReductionHypotheses F R' → x' l ≠ 0 →
        (GT.GeneralType_1 F R' ↔ g l) := fun F _ _ φ y' h fa' R' _ _ x' l q configuration_subgroup ge' n' => by
    let Ω := AlgebraicClosure F
    obtain ⟨⟨L, _, _, j, li⟩, t⟩ := (admissible_polynomial_family_estimate N d F R' J _ x' fa'.1 configuration_subgroup).2.2.2 Ω (algebraMap F Ω)
    obtain ⟨t1, -, t2⟩ := t L j ge' li
    have h_loc_7284 := ((o.gen N F J (exi_113 G y')).2.2.2 Ω (algebraMap F Ω)).2.2.2 n d 0 0 fa'
    have n'' : (j ∘ x') l ≠ 0 := (map_ne_zero j).2 n'
    have ev : ∀ P : MvPolynomial ι ℚ, aeval (algebraMap F Ω ∘ y') P = algebraMap F Ω (aeval y' P) := aeval_algebraMap_apply Ω y'
    have sum_vanishes_iff_on_uniqueness_sets : adjoin Ω (Set.range (((j ∘ x') l)⁻¹ • (j ∘ x'))) = ⊤ := top_unique (t1.2.ge.trans (adjoin_le_iff.2 (by
      rintro _ ⟨a, b, rfl⟩
      rw [← mul_div_mul_left _ _ (inv_ne_zero n'')]
      exact div_mem (subset_adjoin Ω _ ⟨a, rfl⟩) (subset_adjoin Ω _ ⟨b, rfl⟩))))
    have e := hg l Ω (algebraMap F Ω ∘ y') (fun P m => by rw [ev, ← h, Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero, map_zero])
      (by rwa [ev, ← h, map_ne_zero]) L (((j ∘ x') l)⁻¹ • (j ∘ x')) fun P => (homogeneous_system_of_integral_extension o.gen o.radical h_loc_7284.1 h_loc_7284.2.1 t1.1 n'' P).trans
        (forall_congr' fun z => by
          rw [Set.forall_mem_insert, Set.forall_mem_range, and_imp]
          refine imp_congr (by simp [sub_eq_zero]) (imp_congr_left (forall_congr' fun i => Eq.congr_left ?_))
          change eval z (map _ (map _ (G i))) = _
          induction G i using MvPolynomial.induction_on with
          | C a =>
            rw [map_C, map_C, eval_C, eval₂_C]
            exact (ev a).symm.trans (aeval_rename Sum.inl (Sum.elim (algebraMap F Ω ∘ y') z) a).symm
          | add p q a b => simp only [map_add, eval₂_add, a, b]
          | mul_X p i a => simp only [map_mul, eval₂_mul, a, map_X, eval_X, eval₂_X, aeval_X, Sum.elim_inr])
    have fg := (admissible_polynomial_family_estimate N d Ω L J _ _ h_loc_7284.1 t1).2.1
    have fg' := fg_top_iff.1 fg
    rw [sum_vanishes_iff_on_uniqueness_sets] at e
    exact t2.symm.trans (Iff.trans ⟨symplectic_similitude_product_transport o.sub topEquiv.symm.toAlgHom topEquiv.symm.surjective fg, symplectic_similitude_product_transport o.sub topEquiv.toAlgHom
      topEquiv.surjective (fg_top_iff.2 (.of_surjective topEquiv.symm.toAlgHom topEquiv.symm.surjective))⟩ e)
  have sp : ∀ l, ∃ (v : A) (e : ℕ), v ≠ 0 ∧ (x l = 0 → C v * (X l ^ e * X l) ∈ gen (eval_eq_zero_of_aeval_eq_zero_of_indep mk G)) := fun l => by
    by_cases z : x l = 0
    · obtain ⟨e, he⟩ := (exists_uniform_factorial_threshold.1.2 _ _ (isHomogeneous_X K l)).2 ((aeval_X x l).trans z) l
      rw [← fb K _ y am, ((o.gen N A J (eval_eq_zero_of_aeval_eq_zero_of_indep mk G)).2.2.2 K _).1] at he
      obtain ⟨v, v0, q⟩ := den (K := K) (gen (eval_eq_zero_of_aeval_eq_zero_of_indep mk G)) (X l ^ e * X l) (by rwa [map_mul, map_pow, map_X])
      exact ⟨v, e, v0, fun _ => q⟩
    · exact ⟨1, 0, one_ne_zero, fun q => (z q).elim⟩
  choose v e v0 wed_100 using sp
  have s1 : ∀ l, mk (s l) ≠ 0 := fun l q => s0 l (Ideal.Quotient.eq_zero_iff_mem.1 q)
  refine ⟨∏ l, mk (s l) * v l, Finset.prod_ne_zero_iff.2 fun l _ => mul_ne_zero (s1 l) (v0 l),
    fun F _ _ φ y' h q ⟨fa', R', _, _, x', configuration_subgroup, _, ge', gt⟩ => ⟨fa, R, _, _, x, exists_uniform_factorial_threshold, tr, ge, ?_⟩⟩
  obtain ⟨l, n'⟩ := Function.ne_iff.1 configuration_subgroup.1.1
  rw [map_prod] at q
  have q' := Finset.prod_ne_zero_iff.1 q l (Finset.mem_univ l)
  rw [map_mul] at q'
  refine (up K _ y am fa R x l ((map_ne_zero_iff _ (IsFractionRing.injective A K)).2 (s1 l)) exists_uniform_factorial_threshold ge fun z => ?_).2
    ((up F φ y' h fa' R' x' l (left_ne_zero_of_mul q') configuration_subgroup ge' n').1 gt)
  have m := Ideal.mem_map_of_mem (map φ) (wed_100 l z)
  rw [← ((o.gen N A J (eval_eq_zero_of_aeval_eq_zero_of_indep mk G)).2.2.2 F φ).1, fb F φ y' h] at m
  have := (admissible_polynomial_family_estimate N d F R' J _ x' fa'.1 configuration_subgroup).1.1.2 _ m
  simp only [map_mul, map_C, map_pow, map_X, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X] at this
  exact mul_ne_zero ((map_ne_zero _).2 (right_ne_zero_of_mul q')) (mul_ne_zero (pow_ne_zero _ n') n') this

end ProjectiveVarieties_1.B
