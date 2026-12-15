import P.ExistsColumnChoiceForDetProduct_M83617

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.RationalBoxApproximation
open Matrix Complex Set Filter Topology Sym_100.B Sym_100.MatrixDifferential
open finite_scale_index.analytic_on_complex_ball (local_parameter has_normalized_inverse_data)
open MvPolynomial Metric
variable {D : IsHypersurfacePresentation}

theorem ev_algebra_map_mul {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (s : ℂ) (x : σ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : d.degree = k := by_contra fun h => (mem_support_iff.1 hd) (hP.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_eq_sum, this]
  ring
theorem integral_over_adjoin_range {A ι : Type} [CommRing A] [Algebra ℂ A] (f : ι → A) (i : ι) :
    IsIntegral (Algebra.adjoin ℂ (range f)) (f i) :=
  isIntegral_algebraMap (R := Algebra.adjoin ℂ (range f)) (x := ⟨f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
theorem integral_of_prime_tests {A ι : Type} [CommRing A] [Algebra ℂ A] (x : ι → A) (a : A) (P : Polynomial (MvPolynomial ι ℂ)) (m : P.Monic)
    (h : P.eval₂ (aeval (R := ℂ) x).toRingHom a = 0) : IsIntegral (Algebra.adjoin ℂ (range x)) a := by
  let φ := aeval (R := ℂ) fun i => (⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℂ (range x))
  refine ⟨P.map φ.toRingHom, m.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← h]
  congr 1
  exact ringHom_ext (fun c => (congrArg Subtype.val (aeval_C _ c)).trans (aeval_C x c).symm)
    fun i => (congrArg Subtype.val (aeval_X _ i)).trans (aeval_X x i).symm
theorem exists_independent_subfamily_2 {A ι : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] {n : ℕ} (x : ι → A)
    (h : Algebra.IsIntegral (Algebra.adjoin ℂ (range x)) A) {q : Fin n → A} (a : AlgebraicIndependent ℂ q) :
    ∃ j : Fin n → ι, AlgebraicIndependent ℂ fun i => x (j i) := by
  obtain ⟨t, t1, t2⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (range x)
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 (a.cardinalMk_le_trdeg.trans_eq t2.cardinalMk_eq_trdeg.symm)
  choose j hj using fun i => t1 (f i).2
  exact ⟨j, by simp only [hj]; exact t2.1.comp f f.injective⟩
theorem quotient_coordinate_adjoin {κ κ' : Type} {S : Set (κ → ℂ)} {n : ℕ} (p : (vanishingIdeal ℂ S).IsPrime) (e : κ' → κ)
    (h : ∀ i, IsIntegral (Algebra.adjoin ℂ (range fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (e i))))
      (Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X i)))
    (r : ∀ j : Fin (n + 1) → κ', ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ ∀ x ∈ S, eval (fun i => x (e (j i))) R = 0) :
    FinitelyGeneratedRelAlgClosedBase S n := fun q => by
  have k : ∀ (q : Fin (n + 1) → MvPolynomial κ ℂ) R, aeval (fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (q i)) R = 0 ↔
      aeval q R ∈ vanishingIdeal ℂ S := fun q R => by
    rw [← comp_aeval_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have : Algebra.IsIntegral (Algebra.adjoin ℂ (range fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (e i))))
      (MvPolynomial κ ℂ ⧸ vanishingIdeal ℂ S) := ⟨fun a => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ _ a
    induction P using MvPolynomial.induction_on with
    | C c => exact IsIntegral.tower_top (isIntegral_algebraMap (x := c))
    | add _ _ a b => rw [map_add]; exact a.add b
    | mul_X _ i a => rw [map_mul]; exact a.mul (h i)⟩
  by_contra z
  obtain ⟨j, hj⟩ := exists_independent_subfamily_2 _ this (algebraicIndependent_iff.2 fun R u => by_contra fun v => z ⟨R, v, (k q R).1 u⟩)
  obtain ⟨R, tendsto_inv_pow_at_top_zero, hR⟩ := r j
  refine tendsto_inv_pow_at_top_zero (algebraicIndependent_iff.1 hj R ((k (fun i => X (e (j i))) R).2 fun x u => ?_))
  rw [comp_aeval_apply]
  simpa using hR x u
theorem analytic_differential_condition_at_single_depth : analytic_differential_condition_39 := fun κ _ S n P p m h r => quotient_coordinate_adjoin p Sum.inl (by
  rintro (i | i)
  · exact integral_over_adjoin_range _ i
  refine integral_of_prime_tests _ _ P m ?_
  have e : (aeval (R := ℂ) fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (Sum.inl i))).toRingHom =
      (Ideal.Quotient.mk _).comp (rename Sum.inl).toRingHom := ringHom_ext
    (fun c => (aeval_C _ c).trans (congrArg (Ideal.Quotient.mk _) (rename_C _ c)).symm)
    fun i => (aeval_X _ i).trans (congrArg (Ideal.Quotient.mk _) (rename_X _ i)).symm
  rw [e, Ideal.Quotient.mkₐ_eq_mk, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
  refine fun x u => (Polynomial.hom_eval₂ P _ (eval x) _).trans ?_
  rw [← h x u, Polynomial.eval_map, eval_X]
  congr 1
  exact ringHom_ext (fun c => by simp) fun i => by simp) fun j => (r fun i => X (j i)).imp fun R a => ⟨a.1, fun x u => by
    have := a.2 _ ⟨x, u, rfl⟩
    rw [comp_aeval_apply] at this
    simpa using this⟩
theorem pol_102 {κ : Type} (b : κ → ℕ) {u : complex_coordinate_condition D.n ℝ → κ → ℂ} (h : ∀ i, D.DifferentiablePointGerm fun y => u y i) {S : Set (complex_coordinate_condition D.n ℝ)}
    (i : D.root_algebra_compatibility S) (n : S.Nonempty) : (vanishingIdeal ℂ (common_zero_iff_of_span_eq b u S)).IsPrime := by
  let R := (integral_of_derivation_valuation_bounds D).map (Pi.ringHom fun y : S => Pi.evalRingHom (fun _ => ℂ) y.1)
  have := n.to_subtype
  have : NoZeroDivisors R := ⟨by
    rintro ⟨_, f, a, rfl⟩ ⟨_, f', a', rfl⟩ z
    exact (i f f' a a' fun y v => congrFun (congrArg Subtype.val z) ⟨y, v⟩).imp
      (fun w => Subtype.ext (funext fun y => w y.1 y.2)) fun w => Subtype.ext (funext fun y => w y.1 y.2)⟩
  have := NoZeroDivisors.to_isDomain R
  let φ : MvPolynomial κ ℂ →+* Polynomial R := eval₂Hom (Polynomial.C.comp ((Pi.constRingHom S ℂ).codRestrict R
    fun z => ⟨_, (constant_mem_dyadic_bound z).1, rfl⟩)) fun j => Polynomial.X ^ b j * Polynomial.C ⟨_, _, h j, rfl⟩
  have e : ∀ (y : S) s P, ((φ P).map ((Pi.evalRingHom _ y).comp R.subtype)).eval s =
      aeval (fun j => s ^ b j * u y j) P := fun y s P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp [φ]
    | add _ _ a b => rw [map_add, map_add, Polynomial.map_add, Polynomial.eval_add, a, b]
    | mul_X _ j a =>
      rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, a, aeval_X]
      congr 1
      simp only [φ, coe_eval₂Hom, eval₂_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      rfl
  convert RingHom.ker_isPrime φ using 1
  refine Ideal.ext fun P => ⟨fun a => Polynomial.ext fun k => Subtype.ext (funext fun y => ?_), fun a => ?_⟩
  · exact (Polynomial.coeff_map ((Pi.evalRingHom _ y).comp R.subtype) k).symm.trans (congrArg (·.coeff k)
      (Polynomial.eq_zero_of_infinite_isRoot _ ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s v =>
        (e y s P).trans (a _ ⟨s, v, y.1, y.2, fun _ => rfl⟩))))
  · rintro x ⟨s, -, y, v, w⟩
    rw [funext w, ← e ⟨y, v⟩, RingHom.mem_ker.1 a, Polynomial.map_zero, Polynomial.eval_zero]
theorem mem_analytic_sequence_of_transform {U y} (h : D.lie_subspace_compatible U y) : y ∈ D.analytic_sequence_of_auxiliary_hypotheses U y := ⟨h.1, (sub_self y).symm ▸ zero_mem _⟩
theorem exists_homogeneous_substitution {m : ℕ} (R : MvPolynomial (Fin m) ℂ) : ∃ (Q : MvPolynomial (Fin (m + 1)) ℂ) (d : ℕ), ∀ (c : ℂ) (x : Fin m → ℂ),
    eval (Fin.cons c (c • x) : Fin (m + 1) → ℂ) Q = c ^ d * eval x R := by
  refine ⟨∑ k ∈ Finset.range (R.totalDegree + 1), X 0 ^ (R.totalDegree - k) * rename Fin.succ (homogeneousComponent k R),
    R.totalDegree, fun c x => ?_⟩
  rw [← congrArg (eval x) (sum_homogeneousComponent R), map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k u => ?_
  rw [map_mul, map_pow, eval_X, eval_rename, show (Fin.cons c (c • x) : Fin (m + 1) → ℂ) ∘ Fin.succ = c • x from rfl,
    ev_algebra_map_mul (homogeneousComponent_isHomogeneous k R), Fin.cons_zero, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 u)]
theorem rel (shifted_commutator_sandwich_eq_zero : SiegelGeometry.F.coordinate_field) (mul_106 : SiegelGeometry.F.projective_image_homogenization_principle) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) {A κ : Type} [Fintype κ] {Y W : Set A} {θ : A → κ → ℂ} {𝒯 c₀}
    (m : SiegelGeometry.F.ProjectiveImageCriterion Y θ 𝒯) (v : SiegelGeometry.F.matrix_domain_condition Y (SiegelGeometry.F.exists_valuation_comparison_family θ) W) (z : ∃ x ∈ W, θ x c₀ ≠ 0) {r : ℕ}
    (d : SiegelGeometry.F.dim Y (SiegelGeometry.F.exists_valuation_comparison_family θ) W ≤ r) (j : Fin (r + 1) → κ) : ∃ R : MvPolynomial (Fin (r + 1)) ℂ, R ≠ 0 ∧
      ∀ x ∈ W, θ x c₀ ≠ 0 → eval (fun i => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ x (j i)) R = 0 := by
  by_contra n
  have a := ((shifted_commutator_sandwich_eq_zero κ _ (((mul_106 A κ Y θ 𝒯 m).2 c₀).1 W v z).1).1 (r + 1)).2 ⟨j, fun R u => by_contra fun w =>
    n ⟨R, w, fun x p q => by
      have := u _ ⟨x, ⟨p, q⟩, rfl⟩
      rw [aeval_rename] at this
      exact this⟩⟩
  rw [← (exists_bounded_integer_kernel_generators A κ Y θ 𝒯 m).2 W c₀ v z] at a
  omega
theorem matrix_comparison_of_valuative_condition {A κ : Type} {S : Set A} {θ : A → κ → ℂ} {r : ℕ} (j : Fin (r + 1) → κ) (h : (∃ x ∈ S, θ x (j 0) ≠ 0) →
    ∃ R : MvPolynomial (Fin r) ℂ, R ≠ 0 ∧ ∀ x ∈ S, θ x (j 0) ≠ 0 → eval (fun i => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ (j 0) x (j i.succ)) R = 0) :
    ∃ R : MvPolynomial (Fin (r + 1)) ℂ, R ≠ 0 ∧ ∀ x ∈ common_zero_iff_of_span_eq (fun _ => 1) θ S, eval (fun i => x (j i)) R = 0 := by
  by_cases z : ∃ x ∈ S, θ x (j 0) ≠ 0
  swap
  · exact ⟨X 0, X_ne_zero 0, fun x ⟨s, _, p, u, e⟩ => (eval_X _).trans ((e _).trans
      (mul_eq_zero_of_right _ (by_contra fun n => z ⟨p, u, n⟩)))⟩
  obtain ⟨R, tendsto_inv_pow_at_top_zero, r1⟩ := h z
  obtain ⟨Q, _, e⟩ := exists_homogeneous_substitution R
  refine ⟨X 0 * Q, mul_ne_zero (X_ne_zero 0) fun q => tendsto_inv_pow_at_top_zero (MvPolynomial.funext fun x => by simpa [q] using (e 1 x).symm),
    fun x ⟨s, _, p, u, w⟩ => ?_⟩
  rw [map_mul, eval_X, mul_eq_zero, or_iff_not_imp_left]
  intro n
  have n' := right_ne_zero_of_mul ((w _).symm.trans_ne n)
  have h2 : (fun i => x (j i)) = Fin.cons (x (j 0)) (x (j 0) • fun i => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ (j 0) p (j i.succ)) :=
    _root_.funext (Fin.cases rfl fun i => by
      show x (j i.succ) = x (j 0) * (θ p (j i.succ) / θ p (j 0))
      rw [w (j i.succ), w (j 0), mul_assoc, mul_div_cancel₀ _ n'])
  rw [h2, e, r1 p u n', mul_zero]
theorem finite_evaluation_comparison : analytic_inverse_condition_1 := fun shifted_commutator_sandwich_eq_zero mul_106 exists_bounded_integer_kernel_generators count_le_succ_height_mul_pi al D M κ _ θ 𝒯 m0 ad_cube_apply_eq_ad_apply b U y N => by
  obtain ⟨v, d⟩ := al D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply b U y N
  have subgroup_image_eq_orbit : D.analytic_sequence_of_auxiliary_hypotheses U y ⊆ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y) := fun x u => ⟨1, one_mem _, x, u, (one_matrix_action x).symm⟩
  have p := pol_102 (fun _ => 1) (fun i => (b.integral_of_derivation_valuation_bounds i).1) (count_le_succ_height_mul_pi D U y N).2.2.2.2.2.2.2.1 ⟨y, mem_analytic_sequence_of_transform N⟩
  generalize D.dyadic_quadratic_valuation_bound U y = m at d ⊢
  exact quotient_coordinate_adjoin p (fun i => i) (fun i => integral_over_adjoin_range (fun i => Ideal.Quotient.mkₐ ℂ _ (X i)) i) fun j => matrix_comparison_of_valuative_condition j fun ⟨x, u, z⟩ =>
    (rel shifted_commutator_sandwich_eq_zero mul_106 exists_bounded_integer_kernel_generators b.model v ⟨x, subgroup_image_eq_orbit u, z⟩ d.le fun i => j i.succ).imp fun R a => ⟨a.1, fun x u => a.2 x (subgroup_image_eq_orbit u)⟩

theorem int : analytic_rank_condition := fun lv ho nu D M κ _ θ 𝒯 _ _ _ k b Λ u lattice_span_locus_mono ⟨_, transform_polynomial_pair⟩ ⟨le, group_action_of_lie_data⟩ l => by
  classical
  have K := (nu D).2 (D.norm_kronecker_eq_mul M) fun _ v => mem_unit_bound_of_transformation lv (algebraic_adjoin_of_dimension_gap lv v)
  have := Fintype.ofFinite (D.norm_kronecker_eq_mul M ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul M))
  let sl := fun γ : D.norm_kronecker_eq_mul M => differential_continuity_condition.ClosedProjectiveEmbedding.mul_le_small_rpow (fun γ : D.norm_kronecker_eq_mul M => arithmeticAction_1 γ.1) (fun γ => D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1)) (k * b) u γ
  have s1 : ∀ γ δ, ∀ y ∈ D.X, sl γ (arithmeticAction_1 δ.1 y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D δ.1) y ^ (k * b) * sl (γ * δ) y := fun γ δ y v => by
    simp only [sl, differential_continuity_condition.ClosedProjectiveEmbedding.mul_le_small_rpow]
    rw [(K.mul γ δ y v).1, (K.mul γ δ y v).2, mul_pow, ← mul_div_assoc, mul_comm (D.automorphy_factor_pow_ne_zero_and_continuous _ y ^ _),
      mul_div_mul_right _ _ (pow_ne_zero _ (K.derivation_criterion_of_generators δ v))]
  have s0 : ∀ s : D.norm_kronecker_eq_mul M, s.1 ∈ Λ → ∀ y ∈ D.X, sl s y = u y := fun s w y v =>
    (div_eq_iff (pow_ne_zero _ (K.derivation_criterion_of_generators s v))).2 ((l s.1 w y v).trans (mul_comm _ _))
  have s2 : ∀ γ : D.norm_kronecker_eq_mul M, ∀ y ∈ D.X, sl (γ : _ ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul M)).out⁻¹ y = sl γ⁻¹ y := fun γ y v => by
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.norm_kronecker_eq_mul M)) γ
    refine mul_left_cancel₀ (pow_ne_zero (k * b) (K.derivation_criterion_of_generators γ⁻¹ v)) ?_
    rw [e, _root_.mul_inv_rev, ← s1 _ _ y v, s0 _ (Λ.inv_mem s.2) _ (K.mem _ y v), ← s0 1 Λ.one_mem _ (K.mem _ y v),
      s1 _ _ y v, one_mul]
  have mul_vec_eq_zero_of_det_ne_zero : ∀ γ, sl γ ∈ dyadic_quadratic_valuation_bound D := fun γ => by
    obtain ⟨C, n, n0, hC⟩ := K.dec
    have := mul_mem (dyadic_bound_arithmetic_pullback ho (algebraic_adjoin_of_dimension_gap lv γ.2) lattice_span_locus_mono) (pow_mem (dyadic_bound_of_normalized_inverse (k := 1) nu (differentiable_germ_inv ((ho D).1 _) fun y v => K.derivation_criterion_of_generators γ v)
      (derivative_bounds_iff_list.2 ⟨max 1 C, fun y v => by
        obtain ⟨p, q⟩ := K.pos _ (K.mem γ y v)
        rw [pow_one, ← K.exists_universal_support_polynomial γ y v, Pi.inv_apply, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 (K.derivation_criterion_of_generators γ v))]
        exact (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right (((le_self_pow₀ w n0.ne').trans
          (le_mul_of_one_le_right (by positivity) q)).trans (hC _ (K.mem γ y v)))⟩)) (k * b))
    rwa [inv_pow] at this
  let N := Finset.card (Finset.univ : Finset (D.norm_kronecker_eq_mul M ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul M)))
  let c := fun (i : ℕ) (s : ℂ) y => (∏ q : _ ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul M),
    (Polynomial.X + Polynomial.C (s * -sl q.out⁻¹ y))).coeff i
  have c1 : ∀ i ≤ N, ∀ s y, c i s y = s ^ (N - i) * c i 1 y := fun i h s y => by
    simp only [c, Finset.prod_X_add_C_coeff _ _ h, Finset.mul_sum, one_mul]
    exact Finset.sum_congr rfl fun t w => by
      rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 w).2]
  choose P p1 p2 using fun i : Fin N => (transform_polynomial_pair (b * (N - i)) (c i 1)).1 ⟨by
    simp only [c, Finset.prod_X_add_C_coeff _ _ i.2.le, one_mul]
    exact pointwise_sum_mem (R := dyadic_quadratic_valuation_bound D) fun t _ => mul_prod_mem_lie_word_functional fun q _ => neg_mem (mul_vec_eq_zero_of_det_ne_zero _), fun δ w y v => by
      rw [← mul_assoc k, pow_mul, ← c1 i i.2.le]
      refine congrArg (fun p : Polynomial ℂ => p.coeff i) (Fintype.prod_equiv (MulAction.toPerm (⟨δ, w⟩⁻¹ : D.norm_kronecker_eq_mul M)) _ _ fun q => ?_)
      rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, s2 _ y v, smul_eq_mul, _root_.mul_inv_rev, inv_inv,
        one_mul, s1 _ ⟨δ, w⟩ y v, mul_neg]
      rfl⟩
  refine ⟨_, Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt P), fun s y v => ?_⟩
  have m := Polynomial.monic_prod_of_monic Finset.univ (fun q : _ ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul M) =>
    Polynomial.X + Polynomial.C (s ^ b * -sl q.out⁻¹ y)) fun _ _ => Polynomial.monic_X_add_C _
  have e := congrArg (Polynomial.eval (s ^ b * u y)) m.as_sum
  rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ ((1 : D.norm_kronecker_eq_mul M) : _ ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul M))) (by
    simp [s2 1 y v, s0 1 Λ.one_mem y v]), Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _,
    Finset.sum_congr rfl fun _ _ => Polynomial.natDegree_X_add_C _, ← Finset.card_eq_sum_ones, Finset.sum_range] at e
  rw [e, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  refine congrArg (fun z => Polynomial.eval _ (_ + z)) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ev_algebra_map_mul (p1 i), ← p2 i y v, pow_mul,
    ← c1 i i.2.le]

theorem continuous_on_arithmetic_action_1 {n : ℕ} (γ : matrix_transformation_group n) : Continuous (arithmeticAction_1 γ) := continuous_const.matrix_mulVec continuous_id
theorem adjoin_generator_comparison (lv : F.CanonicalHeights_1) (coordinate_bound_of_growth : F.mv_polynomial_elimination_property) (cl : IsClosed D.X) {M : ℕ} {Λ U y} (f : coordinate_expansion_condition D M Λ) (N : D.lie_subspace_compatible U y) {C : Set (complex_coordinate_condition D.n ℝ)}
    (c1 : C ⊆ D.X) (c2 : IsCompact C) : ∃ K ⊆ D.analytic_sequence_of_auxiliary_hypotheses U y, IsCompact K ∧ ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, x ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) C → x ∈ mem_of_iterate_smul_relation Λ K := by
  have := f.2
  let φ := fun γ : D.norm_kronecker_eq_mul M => (arithmeticAction_1 γ.1 '' D.analytic_sequence_of_auxiliary_hypotheses U y, (γ : _ ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul M)))
  have h := (((coordinate_bound_of_growth D U y N).1 C c1 c2).prod finite_univ).image (Function.invFun φ)
  refine ⟨_, inter_subset_right, (h.isCompact_biUnion fun γ _ => c2.image (continuous_on_arithmetic_action_1 γ.1⁻¹)).inter_right
    (cl.inter ((derivation_residue_set U).closed_of_finiteDimensional.preimage (continuous_sub_right y))), ?_⟩
  rintro _ u ⟨γ, g, x, v, rfl⟩
  have m : x ∈ (φ ⟨γ, g⟩⁻¹).1 := ⟨_, u, inverse_action_action γ x⟩
  have e := Function.invFun_eq (f := φ) ⟨⟨γ, g⟩⁻¹, rfl⟩
  obtain ⟨p, p1, p2⟩ := (congrArg Prod.fst e).ge m
  have e2 : ((⟨γ, g⟩⁻¹ : D.norm_kronecker_eq_mul M) : _ ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul M)) = (Function.invFun φ (φ ⟨γ, g⟩⁻¹) : D.norm_kronecker_eq_mul M) :=
    (congrArg Prod.snd e).symm
  refine ⟨_, Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e2), p, ⟨mem_biUnion (mem_image_of_mem _ (x := φ ⟨γ, g⟩⁻¹)
    ⟨⟨⟨_, algebraic_adjoin_of_dimension_gap lv (inv_mem g), rfl⟩, x, m, v⟩, trivial⟩) ⟨x, v, (congrArg _ p2.symm).trans (inverse_action_action _ p)⟩, p1⟩, ?_⟩
  rw [← p2, ← matrix_mul_action_eq_comp_apply, inv_inv]
  rfl
theorem extended_coordinate_action {M k b : ℕ} {κ : Type} {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {Λ u} (w : DifferentialHeightData D M θ k) (le : Λ ≤ D.norm_kronecker_eq_mul M)
    (l : AdicLiftingConditions D Λ (k * b) u) {γ} (g : γ ∈ Λ) {x} (v : x ∈ D.X) (i : κ ⊕ Unit) :
    Sum.elim (θ (arithmeticAction_1 γ x)) (fun _ => u (arithmeticAction_1 γ x)) i = (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ k) ^ Sum.elim (fun _ => 1) (fun _ => b) i *
      Sum.elim (θ x) (fun _ => u x) i := by
  rw [← pow_mul]
  rcases i with i | i
  exacts [((w.2 1 fun y => θ y i).2 ⟨X i, isHomogeneous_X ℂ i, fun _ _ => (eval_X i).symm⟩).2 γ (le g) x v, l γ g x v]

theorem estimate_of_single_depth_weight : period_tuple_condition_of_height_data := fun fl lv count_le_succ_height_mul_pi polynomial_continuity_2 coordinate_bound_of_growth _ ch ho _ eventually_one_le_weighted_norm_sq lo tendsto_inv_pow_at_top_zero it real_imag_entry_realizations D M κ _ θ 𝒯 m0 ad_cube_apply_eq_ad_apply B k b Λ U y u lattice_span_locus_mono w f l N => by
  intro A x hx x0 ⟨T, hT, complex_cross_ratio⟩
  obtain ⟨i₀, x0⟩ := Function.ne_iff.1 x0
  have hU : ∀ i : κ ⊕ Unit, D.DifferentiablePointGerm fun x => Sum.elim (θ x) (fun _ => u x) i := Sum.rec (fun i => (B.integral_of_derivation_valuation_bounds i).1) fun _ => lattice_span_locus_mono.1
  have p : (vanishingIdeal ℂ A).IsPrime := pol_102 _ hU (count_le_succ_height_mul_pi D U y N).2.2.2.2.2.2.2.1 ⟨y, mem_analytic_sequence_of_transform N⟩
  have a1 : ∀ {z : κ ⊕ Unit → ℂ} {s : ℂ} {q}, (∀ i, z i = s ^ Sum.elim (fun _ => 1) (fun _ => b) i *
      Sum.elim (θ q) (fun _ => u q) i) → z ∘ Sum.inl = s • θ q := fun e => funext fun i => by simpa using e (.inl i)
  obtain ⟨P, p1, p2⟩ := it D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply B k b Λ u lattice_span_locus_mono w f l
  have ev : ∀ z : κ ⊕ Unit → ℂ, eval z (X (.inl i₀) * ∏ i ∈ T, X (.inl i)) = z (.inl i₀) * ∏ i ∈ T, z (.inl i) :=
    fun z => by simp
  refine fl _ _ (X (.inl i₀) * ∏ i ∈ T, X (.inl i)) (D.dyadic_quadratic_valuation_bound U y + 1) A p rfl (real_imag_entry_realizations κ A _ P p p1 (fun z ⟨s, _, q, v, e⟩ => by
    rw [a1 e, e]; exact p2 s q v.1) fun q => (tendsto_inv_pow_at_top_zero D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply B U y N q).imp fun R a => ⟨a.1, fun _ ⟨z, ⟨s, s0, q, v, e⟩, t⟩ =>
      a.2 _ ⟨s, s0, q, v, fun i => t ▸ e (.inl i)⟩⟩) (fun x hx e => ?_) ?_ x hx ((ev x).trans_ne (mul_ne_zero x0 complex_cross_ratio))
  · rw [ev] at e
    obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt (norm_pos_iff.2 (right_ne_zero_of_mul e)) (‖x ∘ Sum.inl‖ ^ T.card)
    obtain ⟨C, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := lo D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply B ε ε0
    obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := adjoin_generator_comparison lv coordinate_bound_of_growth (ch D).2.2.1 f N c1 c2
    have matrix_reduction_of_auxiliary_bounds := fun i => ((ho D).2.1 _ (hU i)).1.mono fun _ v => (shifted_commutator_sandwich_eq_zero v).1
    obtain ⟨δ, δ0, hδ⟩ := mul_106.exists_forall_le' (f := fun q => ‖θ q‖) (continuousOn_pi.2 fun i => matrix_reduction_of_auxiliary_bounds (.inl i)).norm
      fun q v => norm_pos_iff.2 (B.model.ne q (shifted_commutator_sandwich_eq_zero v).1)
    obtain ⟨⟨s, q⟩, ⟨-, v⟩, rfl⟩ := (((isCompact_closedBall (0 : ℂ) ((‖x ∘ Sum.inl‖ + 1) / δ)).prod mul_106).image_of_continuousOn
      (f := fun a i => a.1 ^ Sum.elim (fun _ => 1) (fun _ : Unit => b) i * Sum.elim (θ a.2) (fun _ => u a.2) i)
      (continuousOn_pi.2 fun i => (continuous_fst.pow _).continuousOn.mul
        ((matrix_reduction_of_auxiliary_bounds i).comp continuousOn_snd fun _ v => v.2))).isClosed.closure_subset (closure_mono (by
        rintro z ⟨⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, s, s0, q, v, t⟩
        obtain ⟨γ, g, q', v', rfl⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection q v (curve_point_vanishing_of_fiber_hypotheses T hT q v.1 ((norm_product_bound_smul_iff s0).1 (by
          rw [← a1 t]; exact ((mul_comm _ _).trans_lt map_zeta_ratio_inv_action).le)))
        simp only [extended_coordinate_action w f.1 l g (shifted_commutator_sandwich_eq_zero v').1, ← mul_assoc, ← mul_pow] at t
        refine ⟨(_, q'), ⟨mem_closedBall_zero_iff.2 ((le_div_iff₀ δ0).2 ?_), v'⟩, (funext t).symm⟩
        exact (mul_le_mul_of_nonneg_left (hδ _ v') (norm_nonneg _)).trans
          (((norm_smul _ _).symm.trans (congrArg _ (a1 t).symm)).trans_le (le_of_lt determinant_product_equations_of_fintype)))
      (((isOpen_lt (f := fun z : κ ⊕ Unit → ℂ => ‖z ∘ Sum.inl‖ ^ T.card * ε) (g := fun z => ‖∏ i ∈ T, (z ∘ Sum.inl) i‖)
        (by fun_prop) (by fun_prop)).inter (isOpen_lt (f := fun z : κ ⊕ Unit → ℂ => ‖z ∘ Sum.inl‖)
          (g := fun _ => ‖x ∘ Sum.inl‖ + 1) (by fun_prop) (by fun_prop))).inter_closure ⟨⟨hε, lt_add_one ‖x ∘ Sum.inl‖⟩, hx⟩))
    exact ⟨s, fun z => e (by simp [z]), q, shifted_commutator_sandwich_eq_zero v, fun _ => rfl⟩
  rintro x ⟨s, s0, q, v, e⟩ -
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := (polynomial_continuity_2 D U y N).1 q v
  rw [← power_growth_estimate_of_le_pow]
  obtain ⟨r, Φ, tendsto_inv_pow_at_top_zero, pair_eq_code_of_equality, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := eventually_one_le_weighted_norm_sq D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply B U q n1
  have r1 := lt_min tendsto_inv_pow_at_top_zero (norm_pos_iff.2 s0)
  have tendsto_coeff_sum_smul : ∀ z ∈ ball (0 : Fin (D.dyadic_quadratic_valuation_bound U q + 1) → ℂ) (min r ‖s‖), Fin.tail z ∈ ball (0 : Fin (D.dyadic_quadratic_valuation_bound U q) → ℂ) r :=
    fun z t => mem_ball_zero_iff.2 (((pi_norm_le_iff_of_nonneg (x := Fin.tail z)
      (norm_nonneg z)).2 fun i => norm_le_pi_norm z (Fin.succ i)).trans_lt
      ((mem_ball_zero_iff.1 t).trans_le (min_le_left _ _)))
  have d : DifferentiableOn ℂ (fun (z : Fin (D.dyadic_quadratic_valuation_bound U q + 1) → ℂ) i => (s + z 0) ^ Sum.elim (fun _ => 1) (fun _ : Unit => b) i *
      Sum.elim (θ (Φ (Fin.tail z))) (fun _ => u (Φ (Fin.tail z))) i) (ball 0 (min r ‖s‖)) :=
    differentiableOn_pi.2 fun i => (((differentiable_apply 0).const_add s).pow _).differentiableOn.mul ((f2 _ (hU i)).comp
      (differentiable_pi.2 fun j => differentiable_apply j.succ).differentiableOn tendsto_coeff_sum_smul)
  refine ⟨_, _, r1, funext fun i => ?_, d, ?_, fun z t => ⟨_, fun c => ?_, _, ⟨(f1 _ (tendsto_coeff_sum_smul z t)).1,
    sub_add_sub_cancel _ q y ▸ add_mem (f1 _ (tendsto_coeff_sum_smul z t)).2 v.2⟩, fun _ => rfl⟩⟩
  · rw [e, Pi.zero_apply, add_zero]
    exact congrArg (fun x => _ * Sum.elim (θ x) (fun _ => u x) i) pair_eq_code_of_equality
  · let π : (κ ⊕ Unit → ℂ) →L[ℂ] (κ → ℂ) := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)
    have h := map_ring_bifiltration_exp_mul_exp s s0
    rw [((π.hasFDerivAt.comp 0 (d.differentiableAt (ball_mem_nhds 0 r1)).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (a1 fun _ => rfl).symm)).fderiv, ContinuousLinearMap.coe_comp'] at h
    exact h.of_comp
  · exact ((norm_le_pi_norm z 0).trans_lt ((mem_ball_zero_iff.1 t).trans_le (min_le_right _ _))).ne
      (by rw [eq_neg_of_add_eq_zero_right c, norm_neg])

end finite_scale_index.RationalBoxApproximation
