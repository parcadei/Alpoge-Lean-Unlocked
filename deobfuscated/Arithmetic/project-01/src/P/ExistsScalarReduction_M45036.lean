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
import P.EtaleSolution_M10272
import P.PrimeQuotientSubstitutionRelations_M39144
import P.AnalyticLocalSection_M34617
import P.ProportionalIffLatticeTranslate_M45770
import P.ExistsJointModularModel_M70597

namespace TupleClosureAxioms.H

open NumberField int_106 PairedCoreHypotheses Matrix Complex
open ComplexArithmetic.K (V FiniteRelationWitnesses Adj_101 EvenAutomorphicFunctionConditions trdeg_of_independent_coordinate_polynomials field_range_le_of_ratios_generate exists_kernel_vector_or_bounded_multiplier sym eve_101 Cone exi_110 ex DifferentiablePointGerm)
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω Ω' u : Matrix ν ν ℂ} {T : V ν →ₗ[ℝ] V ν} {N : ℕ}

theorem eq_zero_of_lattice_vanishing (s : Adj_101 Ω) {k m : ℕ} (h₀ : m ≠ 0) (h₁ : 2 * k ∣ m) {F : V ν → ℂ}
    (h₂ : DifferentiablePointGerm Ω (2 * k : ℕ) F) (h₃ : ∀ l, trdeg_of_independent_coordinate_polynomials (2 * k : ℕ) (exists_kernel_vector_or_bounded_multiplier l) F = F)
    (h₄ : ∀ a, valuation_neighborhood_condition m a → F a = 0) : F = 0 :=
  eq_zero_of_torsion_vanishing s h₀ h₁ h₂ h₃ h₄

theorem weierstrass_parameter_growth (s : Adj_101 Ω) : Cone Set.univ (ComplexArithmetic.K.weierstrass_root_parameters 2 Ω) ∧
    is_dependent_over_set.EquivariantThetaMap Set.univ (fun _ : Unit => ComplexArithmetic.K.weierstrass_root_parameters 2 Ω) ∧ subgroup_growth_condition Set.univ (ComplexArithmetic.K.weierstrass_root_parameters 2 Ω) 4 := by
  refine ⟨⟨isOpen_univ, isPreconnected_univ, analytic_weierstrass_parameters s, fun u _ => weierstrass_parameter_ne_zero s u, (exists_compact_period_representatives s).imp fun K k =>
    ⟨k.1, Set.subset_univ _, fun u _ => (k.2 u).imp fun x m => ⟨m.1, (weighted_pullback_self_iff s).2 m.2⟩⟩,
    fun u _ t c => s.translation_eq_zero_of_root_scaling⟩, fun u _ u' _ h N hN => ?_, fun k r P a b => ?_⟩
  · obtain ⟨l, rfl⟩ := (weighted_pullback_self_iff s).1 (h ())
    filter_upwards [(continuous_sub_right (eve_101 Ω (exists_kernel_vector_or_bounded_multiplier l))).continuousAt.preimage_mem_nhds
      (by rwa [add_sub_cancel_right])] with w m
    exact ⟨_, m, fun _ => (weighted_pullback_self_iff s).2 ⟨l, (sub_add_cancel _ _).symm⟩⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (s.reduction_ne_zero_of_even even_two two_ne_zero 0)
  obtain ⟨Q, hQ⟩ := s.exists_continuous_linear_equiv_uniformization
  have f := fun a' => comap_height_lattice_bound s ((a a').mul (MvPolynomial.isHomogeneous_X ℂ i))
  have := s.independent_germ_family_bound (k := 2 * (2 * (k + 1))) (by omega) (fun a => (f a).1) (fun a l => by
    rw [(f a).2, Even.neg_one_zpow (by push_cast; exact (even_two_mul _).mul_right _), one_smul])
    (Fintype.linearIndependent_iff.2 fun g e => Fintype.linearIndependent_iff.1 b g ?_)
  · simpa [← mul_assoc] using this
  have m : (∑ a, MvPolynomial.C (g a) * P a).IsHomogeneous k :=
    .sum _ _ _ fun j _ => (a j).C_mul _
  have z := not_not.1 fun n => DifferentiablePointGerm.mul_ne_zero_of_regular s (comap_height_lattice_bound s m).1
    (comap_height_lattice_bound s (MvPolynomial.isHomogeneous_X ℂ i)).1 n (fun z => hi (by simpa using congrFun z 0))
    (funext fun y => by simpa [Finset.sum_mul, mul_assoc] using congrFun e y)
  funext ⟨u, _⟩
  obtain ⟨y, rfl⟩ := Q.surjective u
  obtain ⟨c, -, p⟩ := weierstrass_parameters_scale s y
  have := Adj_101.eval_smul_of_homogeneous m c (exi_110 2 Ω y)
  rw [congrFun z y, ← p, ← hQ] at this
  simpa using this

theorem exists_rational_symplectic_transform (s : Adj_101 Ω) (s' : Adj_101 Ω') (h : ∀ a, ∃ (a' : V ν) (x : ℂ), exi_110 2 Ω a = x • exi_110 2 Ω' a')
    (h₀ : ∃ x : ℂ, exi_110 2 Ω 0 = x • exi_110 2 Ω' 0) :
    ∃ T u, RationalSymplecticTransport 1 T Ω Ω' u ∧ ∀ a, ∃ x : ℂ, exi_110 2 Ω a = x • exi_110 2 Ω' (T a) := by
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  obtain ⟨P', hP'⟩ := s'.exists_continuous_linear_equiv_uniformization
  have v : ∀ a a', (∃ x : ℂ, exi_110 2 Ω a = x • exi_110 2 Ω' a') ↔
      ∃ x : ℂ, ComplexArithmetic.K.weierstrass_root_parameters 2 Ω (P a) = x • ComplexArithmetic.K.weierstrass_root_parameters 2 Ω' (P' a') := fun a a' => by
    obtain ⟨c, p, q⟩ := weierstrass_parameters_scale s a
    obtain ⟨c', p', q'⟩ := weierstrass_parameters_scale s' a'
    rw [hP, hP', q, q']
    exact ⟨fun ⟨x, e⟩ => ⟨c * x * c'⁻¹, by rw [e, smul_smul, smul_smul, inv_mul_cancel_right₀ p']⟩,
      fun ⟨x, e⟩ => ⟨c⁻¹ * (x * c'), by rw [mul_smul, mul_smul, ← e, inv_smul_smul₀ p]⟩⟩
  obtain ⟨u, hu⟩ := exists_projective_linear_transform s s' (fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    exact (h a).elim fun a' e => ⟨_, (v a a').1 e⟩) (by simpa using (v 0 0).1 h₀)
  let T : V ν →ₗ[ℝ] V ν := P'.symm.toLinearMap ∘ₗ u.toLinearMap.restrictScalars ℝ ∘ₗ P.toLinearMap
  have t : ∀ a, P' (T a) = u (P a) := fun a => P'.apply_symm_apply _
  have k : ∀ a, ∃ x : ℂ, exi_110 2 Ω a = x • exi_110 2 Ω' (T a) := fun a => (v _ _).2 (t a ▸ hu _)
  have n := s.reduction_ne_zero_of_even even_two two_ne_zero
  have n' := s'.reduction_ne_zero_of_even even_two two_ne_zero
  choose x hx using id k
  have x0 : ∀ a, x a ≠ 0 := fun a z => n a (by rw [hx, z, zero_smul])
  have i : ∀ l, ∃ l', T (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier l' := fun l => by
    have := s.even_theta_lattice_translate even_two 0 l
    rw [zero_add, hx, hx 0, map_zero, smul_smul, ← eq_inv_smul_iff₀ (x0 _), smul_smul] at this
    simpa using s'.has_lattice_difference_of_proportional this
  have commuting_span_involution_bound : ∀ {W : Matrix ν ν ℂ}, Adj_101 W → ∀ b, Continuous (exi_110 2 W · b) := fun w b =>
    (w.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials w _).continuous_of_power_perturbation_bound.comp (continuous_const_smul _)
  have c : Continuous x := continuous_iff_continuousAt.2 fun a => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (n' (T a))
    have c' := ((commuting_span_involution_bound s' j).comp T.continuous_of_finiteDimensional).continuousAt (x := a)
    refine ((commuting_span_involution_bound s j).continuousAt.div c' hj).congr ((c'.eventually_ne hj).mono fun y e => ?_)
    exact (div_eq_iff e).2 (congrFun (hx y) j)
  let β : V ν →ₗ[ℝ] V ν →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun a b => sym a b - sym (T a) (T b))
    (fun _ _ _ => by simp only [map_add, ComplexArithmetic.K.AdjointGeneratingTriple.sym_add_left_2]; ring)
    (fun _ _ _ => by simp only [map_smul, ComplexArithmetic.K.AdjointGeneratingTriple.sym_smul_left, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [map_add, ComplexArithmetic.K.AdjointGeneratingTriple.sym_add_right_1]; ring)
    (fun _ _ _ => by simp only [map_smul, ComplexArithmetic.K.AdjointGeneratingTriple.sym_smul_right_2, smul_eq_mul]; ring)
  have q : ∀ l a, x (a + exists_kernel_vector_or_bounded_multiplier l) = exp (Real.pi * I * 4 * β a (exists_kernel_vector_or_bounded_multiplier l)) * x a := fun l a => by
    obtain ⟨l', e⟩ := i l
    have := s.even_theta_lattice_translate even_two a l
    rw [hx, hx a, map_add, e, s'.even_theta_lattice_translate even_two, smul_smul, smul_smul, ← e] at this
    rw [eq_div_of_mul_eq (ComplexArithmetic.K.AdjointGeneratingTriple.ex_pow_succ_ne_zero _) (smul_left_injective ℂ (n' _) this), mul_div_right_comm,
      ex, ex, ← exp_sub]
    congr 2
    simp only [β, LinearMap.mk₂_apply]
    push_cast
    ring
  have z : ∀ l l', β (exists_kernel_vector_or_bounded_multiplier l) (exists_kernel_vector_or_bounded_multiplier l') = 0 := fun l l' => by
    have := period_translation_identity c x0 (β := fun a b => Real.pi * I * 4 * β a b) (fun l => continuous_const.mul
      (continuous_ofReal.comp (β.flip l).continuous_of_finiteDimensional))
      (fun a b l => by simp [mul_add]) (q l) (q l')
    have := ofReal_injective (mul_left_cancel₀ (by simp) this)
    simp only [β, LinearMap.mk₂_apply] at this ⊢
    rw [ComplexArithmetic.K.AdjointGeneratingTriple.sym_skew (exists_kernel_vector_or_bounded_multiplier l'), ComplexArithmetic.K.AdjointGeneratingTriple.sym_skew (T (exists_kernel_vector_or_bounded_multiplier l'))] at this
    linarith
  refine ⟨T, LinearMap.toMatrix' u.toLinearMap, ⟨one_ne_zero, fun a b => ?_, fun a => ?_, fun l => ?_⟩, k⟩
  · exact (sub_eq_zero.1 (LinearMap.congr_fun (ComplexArithmetic.K.lin_102 (N := β.flip b) fun l =>
      LinearMap.congr_fun (ComplexArithmetic.K.lin_102 (z l)) b) a)).symm
  · rw [← hP', t, hP, LinearMap.toMatrix'_mulVec]
    rfl
  · simpa using i l

theorem exists_scalar_reduction : ∃ Φ, valuation_two_family_condition Φ ∧ ∀ (n m : ℕ) (ν : Type) [Fintype ν] [DecidableEq ν]
    (Ω Ω' : Matrix ν ν ℂ), Fintype.card ν ≤ n → m ≠ 0 → Φ n ∣ m → Adj_101 Ω → Adj_101 Ω' →
    (∀ b : FiniteRelationWitnesses ν m, ∃ x : ℂ, exi_110 2 Ω (field_range_le_of_ratios_generate b) = x • exi_110 2 Ω' (field_range_le_of_ratios_generate b)) →
      ∃ T u, RationalSymplecticTransport 1 T Ω Ω' u ∧ One m T := by
  obtain ⟨Φ, ⟨c₁, c₂, c₃⟩, h⟩ := exists_joint_modular_model
  refine ⟨fun n => 2 * (2 * Φ (n + 4)), ⟨Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) (c₁.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 4)))),
    fun a b k => by have := c₂ (Nat.add_le_add_right k 4); beta_reduce; omega,
    fun n => by have := c₃ (n + 4); beta_reduce; omega⟩, fun n m ν _ _ Ω Ω' g m0 d s s' k => ?_⟩
  have := NeZero.mk m0
  have n₀ := s.reduction_ne_zero_of_even even_two two_ne_zero
  have k' : ∀ a, valuation_neighborhood_condition m a → ∃ x : ℂ, exi_110 2 Ω a = x • exi_110 2 Ω' a := fun a ⟨_, l, e⟩ => by
    obtain ⟨r, hr⟩ := ComplexArithmetic.K.AdjointGeneratingTriple.dist_le_of_rare_residue_error (m := m) l
    obtain ⟨l', e'⟩ := hr 0
    rw [show ComplexArithmetic.K.AdjointGeneratingTriple.up (0 : FiniteRelationWitnesses ν m) = 0 from rfl, zero_add, zero_add] at e'
    obtain rfl : a = field_range_le_of_ratios_generate r + exists_kernel_vector_or_bounded_multiplier l' := by
      rw [ComplexArithmetic.K.AdjointGeneratingTriple.integral_generator_mod_prime, ← inv_smul_smul₀ (NeZero.ne (m : ℝ)) a, e, e', ComplexArithmetic.K.AdjointGeneratingTriple.weierstrass_p_add,
        ComplexArithmetic.K.AdjointGeneratingTriple.period_pair_smul_1, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _)]
    obtain ⟨x, hx⟩ := k r
    exact ⟨x, by rw [s.even_theta_lattice_translate even_two, s'.even_theta_lattice_translate even_two, hx, smul_comm]⟩
  obtain ⟨P', hP'⟩ := s'.exists_continuous_linear_equiv_uniformization
  obtain ⟨T, u, r, t⟩ := exists_rational_symplectic_transform s s' (fun a => by
    by_contra! no
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (n₀ a)
    obtain ⟨Q, q₁, q₂, q₃⟩ := h (n + 4) _ _ _ _ (Set.range fun p : FiniteRelationWitnesses ν 2 × FiniteRelationWitnesses ν 2 =>
      MvPolynomial.C (exi_110 2 Ω a p.1) * .X p.2 - .C (exi_110 2 Ω a p.2) * .X p.1) (by simp; omega)
      (weierstrass_parameter_growth s').1 (fun k r P a b => ((weierstrass_parameter_growth s').2.2 k r P a b).trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)) (by
        rintro _ ⟨p, rfl⟩
        exact ⟨1, by omega, (MvPolynomial.isHomogeneous_C_mul_X _ _).sub
          (MvPolynomial.isHomogeneous_C_mul_X _ _)⟩) (fun z _ => by
        by_contra! w
        obtain ⟨y, rfl⟩ := P'.surjective z
        obtain ⟨x, e⟩ := (exists_smul_iff_cross_products_eq (x := exi_110 2 Ω a) (weierstrass_parameter_ne_zero s' (P' y))).2 fun i j => by
          simpa [sub_eq_zero] using w _ ⟨(i, j), rfl⟩
        obtain ⟨c, -, e'⟩ := weierstrass_parameters_scale s' y
        exact no y _ (by rw [e, hP', e', smul_smul])) i
    have m := (MvPolynomial.isHomogeneous_X_pow (R := ℂ) i (Φ (n + 4))).sub q₂
    have := congrFun (eq_zero_of_lattice_vanishing s m0 d (comap_height_lattice_bound s m).1 (comap_height_lattice_bound s m).2 fun b o => by
      obtain ⟨x, e⟩ := k' b o
      rw [e, s'.four_tuple_congr, smul_smul, Adj_101.eval_smul_of_homogeneous m, map_sub, ← q₃ _ trivial]
      simp) a
    rw [map_sub, (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval (exi_110 2 Ω a)))).2 (by
      rintro _ ⟨p, rfl⟩
      simp [mul_comm]) q₁] at this
    exact pow_ne_zero _ hi (by simpa using this)) (k' 0 ⟨m0, 0, by simp [ComplexArithmetic.K.AdjointGeneratingTriple.lattice_embedding_zero]⟩)
  refine ⟨T, u, r, fun l => ?_⟩
  obtain ⟨x, p⟩ := t ((m : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier l)
  obtain ⟨y, q⟩ := k' ((m : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier l) ⟨m0, l, smul_inv_smul₀ (NeZero.ne _) _⟩
  have x0 : x ≠ 0 := fun z => n₀ _ (by rw [p, z, zero_smul])
  refine (s'.has_lattice_difference_of_proportional (c := x⁻¹ * y) (by rw [mul_smul, ← q, p, inv_smul_smul₀ x0])).imp fun l' e => ?_
  rw [map_smul, inv_smul_eq_iff₀ (NeZero.ne _), smul_add, smul_inv_smul₀ (NeZero.ne _)] at e
  exact e

end TupleClosureAxioms.H
