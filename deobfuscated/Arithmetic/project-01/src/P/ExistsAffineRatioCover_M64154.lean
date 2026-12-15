import P.AbelianUniformizationData_M61882
import P.ExistsPreimageOfAlgebraic_M62269
import P.MemPeriodLatticeIff_M92043
import P.ExistsNonzeroGenericPoint_M14004
import P.FormTransformSelf_M82381

namespace NumberFieldEmbeddings_1

open CategoryTheory AlgebraicGeometry MvPolynomial Matrix ComplexArithmetic.K

section
open is_dependent_over_set int_106 PairedCoreHypotheses

private theorem exists_number_field_for_orbit {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] {e : Alg_100 →+* ℂ} {Λ : AddSubgroup E} {f : E → ι → ℂ} (h : Gal_100 e Λ f) (y : ι → Alg_100) :
    ∃ (K : Equ_100) (_ : NumberField K) (A : Abe_100 K) (c u : _), (∀ i, y i ∈ K) ∧ AbelianUniformization e A c Λ f u := by
  classical
  obtain ⟨s, hs⟩ := exists_finite_conjugacy_control (equivariant_triple_product h)
  let S : Set Alg_100 := (s ∪ Finset.univ.image y : Finset Alg_100)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  obtain ⟨A, c, u, hu⟩ := h.exists_equivariant_frame_lift (IntermediateField.adjoin ℚ S) fun σ hσ => by
    have key : ∀ z z', ∃ w w', conjugate_coordinate_relation f σ z w ∧ conjugate_coordinate_relation f σ z' w' ∧ conjugate_coordinate_relation f σ (z + z') (w + w') := fun z z' => by
      obtain ⟨w, c, k⟩ := hs σ (fun x hx => hσ x (IntermediateField.subset_adjoin _ _ (by simp [S, hx]))) (z, z')
      simp only [map_prod] at k
      have := (prod_proportional_iff (a := fun j i => σ (f (![z, z', z + z'] j) i)) fun j k =>
        h.ne _ (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))).1 ⟨c, k⟩
      exact ⟨_, _, this 0, this 1, this 2⟩
    refine exists_quotient_map_of_galois_orbit h (Q := conjugate_coordinate_relation f σ) (fun z => (key z 0).imp fun _ ⟨_, k, _⟩ => k) (fun z w z' w' a b => ?_)
      fun _ _ => id
    obtain ⟨v, v', a', b', k⟩ := key z z'
    rw [con_102 h k, add_sub_add_comm]
    exact add_mem ((con_102 h a').1 a) ((con_102 h b').1 b)
  exact ⟨_, {}, A, c, u, fun i => IntermediateField.subset_adjoin _ _ (by simp [S]), hu⟩

private theorem etale_solution_descent {K E ι : Type} [Field K] {Y : Over (Spec (.of K))} [LocallyOfFiniteType Y.hom]
    (c : SmoothCoordinateFrame Y ι) {σ : K →+* ℂ} {u : E → (spec σ ⟶ Y)} (exists_theta_mem_mul_with_smul_identity : Function.Surjective u) {f : E → ι → ℂ}
    (co : ∀ w, c.EtaleSolution (u w).left (f w)) {z : ℕ → E} (dense : ∀ (Q : MvPolynomial ι ℂ) n, Q.IsHomogeneous n →
      (∀ j, eval (f (z j)) Q = 0) → ∀ w, eval (f w) Q = 0) {O : Y.left.Opens} (h_loc_21430 : (O : Set Y.left).Nonempty) :
    ∃ j, ⊤ ≤ (u (z j)).left ⁻¹ᵁ O := by
  obtain ⟨_, ⟨P, rfl⟩, hP⟩ := homogeneous_mem_span_of_degree_gt σ Y Set.univ O isClosed_univ O.2 (by simpa using h_loc_21430)
  obtain ⟨w, rfl⟩ := exists_theta_mem_mul_with_smul_identity P
  obtain ⟨b, hb, unit, -⟩ := co w
  obtain ⟨s, le, hs⟩ := (c.vanishing_of_homogeneous_saturation b).exists_basicOpen_le ⟨_, (hP ⟨default, rfl⟩).2⟩ (hb (Set.mem_univ default))
  obtain ⟨p, hp⟩ := c.gen b s
  let d := (map σ p).totalDegree
  let Q : MvPolynomial ι ℂ := X b * ∑ i ∈ Finset.range (d + 1), X b ^ (d - i) * homogeneousComponent i (map σ p)
  have hQ : Q.IsHomogeneous (1 + d) := (isHomogeneous_X _ b).mul (.sum _ _ _ fun i hi => by
    have := (isHomogeneous_X_pow (R := ℂ) b (d - i)).mul (homogeneousComponent_isHomogeneous i (map σ p))
    rwa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hi)] at this)
  have value (v) (k : f v b ≠ 0) : ⊤ ≤ (u v).left ⁻¹ᵁ c.U b ∧
      eval (f v) Q = f v b ^ (1 + d) * ev (u v).left (c.U b) s := by
    obtain ⟨k₁, k₂⟩ := SmoothCoordinateFrame.EtaleSolution.exists_chart_for_parameter_fiber c (co v) b
    refine ⟨k₁.2 k.isUnit, ?_⟩
    have one := (mul_eq_left₀ k).1 (k₂ k.isUnit b).symm
    rw [hp ℂ σ _ (k₁.2 k.isUnit), ← MvPolynomial.eval_map]
    refine (congrArg (eval · Q) (funext (k₂ k.isUnit))).trans ((eval_smul_of_homogeneous_ternary hQ _ _).trans ?_)
    conv_rhs => rw [← sum_homogeneousComponent (map σ p)]
    simp only [Q, d, map_mul, map_sum, map_pow, eval_X, one, one_pow, one_mul]
  by_contra! none
  have zero := dense Q _ hQ (fun j => by
    by_cases k : f (z j) b = 0
    · simp [Q, k]
    · rw [(value _ k).2, of_not_not (mt (DifferentialLieComparison.eventually_ne_of_injective_fderiv (value _ k).1 s).2 fun m => none j fun y t => le (m t)), mul_zero]) w
  rw [(value w unit.ne_zero).2] at zero
  exact mul_ne_zero (pow_ne_zero _ unit.ne_zero) ((DifferentialLieComparison.eventually_ne_of_injective_fderiv hb s).1 fun y _ => Subsingleton.elim default y ▸ hs) zero

end

open Eff_100

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem exists_lattice_representative (h : Adj_101 Ω) {a : V (Fin g)} (k : eve_101 Ω a ∈ period_subgroup_locus Ω) : ∃ l, a = exists_kernel_vector_or_bounded_multiplier l := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  obtain ⟨v, wed_100⟩ := k
  refine ⟨(v ∘ Sum.inl, v ∘ Sum.inr), P.injective ?_⟩
  rw [hP, ← wed_100]
  funext i
  change (fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ fun i => (v i : ℂ)) i = _
  simp [eve_101, exists_kernel_vector_or_bounded_multiplier, complex_of_rooted_direction_system, mulVec, dotProduct, one_apply]

private theorem local_reduction_eq_scaled_generic_point (h : Adj_101 Ω) (a : V (Fin g)) : exi_110 N Ω a = exi_109 N Ω ((N : ℝ) • a) :=
  funext fun b => (generic_point_eq_orbit_eval h _ b).symm

private theorem weierstrass_parameters_galois_equivariant (h : Adj_101 Ω) (N₀ : N ≠ 0) (hN : 8 ∣ N) (e : Alg_100 →+* ℂ) {L : Type} [Field L] [NumberField L]
    {i : L →+* ℂ} {y : FiniteRelationWitnesses (Fin g) N → L} (hy : is_etale_polynomial_presentation i y (exi_109 N Ω 0)) : is_dependent_over_set.Gal_100 e (period_subgroup_locus Ω) (weierstrass_root_parameters N Ω) := by
  have two : 2 ∣ N := .trans (by decide) hN
  have E := exists_projective_torus_embedding h (even_iff_two_dvd.2 two) N₀
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := hy
  refine ⟨E.1, E.2, E.4, E.3, E.5, fun z n n₀ k => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP] at k
  obtain ⟨l, hl⟩ := exists_lattice_representative h k
  have alg (b : FiniteRelationWitnesses (Fin g) 8) : IsAlgebraic ℚ (theta_coefficient 8 Ω b / κ) := by
    obtain ⟨m, rfl⟩ := hN
    have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul N₀)
    let b' : FiniteRelationWitnesses (Fin g) (8 * m) := (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
      fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩)
    have e₁ : field_range_le_of_ratios_generate b' = field_range_le_of_ratios_generate b := by
      ext i <;> simp only [b', field_range_le_of_ratios_generate, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 m₀.ne' : (m : ℝ) ≠ 0)]
    have e₂ : theta_coefficient 8 Ω b = κ * i (y b') :=
      Eq.trans (by simp [generic_point_eq_orbit_eval h, theta_coefficient, trdeg_of_independent_coordinate_polynomials, sym, ex, e₁]) (congrFun hκ b')
    rw [e₂, mul_div_cancel_left₀ _ infinite_place_bounds_1]
    exact (Algebra.IsAlgebraic.isAlgebraic (y b')).algHom i.toRatAlgHom
  choose x hx using fun b => exists_preimage_of_algebraic_1 e (linear_independent_of_constants h infinite_place_bounds_1 alg (mul_ne_zero N₀ n₀)
    (two.mul_right n) (dvd_mul_right N n) ((N ^ 2 : ℤ) • l) b)
  have e₁ : torsion_card_le_degree_pow (N * n) ((N ^ 2 : ℤ) • l) = (N : ℝ) • a := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
    rw [torsion_card_le_degree_pow, AdjointGeneratingTriple.period_pair_smul_1, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    congr 1
    push_cast
    field_simp
  refine ⟨(ex (N ^ 2 * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)))⁻¹ * κ, x, ?_⟩
  rw [mul_smul, eq_inv_smul_iff₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _), hP, ← h.four_tuple_congr, local_reduction_eq_scaled_generic_point h, ← e₁]
  exact funext fun b => by rw [Pi.smul_apply, hx, smul_eq_mul, mul_div_cancel₀ _ infinite_place_bounds_1]

private theorem PeriodValueModel.exists_affine_ratio_cover {L : Type} [Field L] [NumberField L] (o : PeriodValueModel g N L) (N₀ : N ≠ 0)
    (hN : 8 ∣ N) : ∃ (K : Equ_100) (_ : NumberField K) (A : Abe_100 K) (σ : _) (m : ℕ)
      (_ : AbelianUniformizationData A σ g 1 N m) (P : WittCoordinateLift A (RingHom.id K)), witt_lift_compatibility P := by
  have h := o.exi_130
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) hN)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : Alg_100 →+* ℂ := (IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ)
  have tor := weierstrass_parameters_galois_equivariant h N₀ hN e (by simpa using o.torsion_subgroup_reduction 0)
  choose y hy using fun b => exists_preimage_of_algebraic_1 e
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (o.y 1 b)).algHom o.i.toRatAlgHom)
  obtain ⟨K, _, A, c, u, mem, hu⟩ := exists_number_field_for_orbit tor y
  obtain rfl : dim ⟨A.X, A.grp, A.proper, A.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨U, t, w, hw⟩ := exists_additive_base_change ⟨A.X, A.grp, A.proper, A.integral⟩ (e.comp (algebraMap K _))
  obtain ⟨T, hT⟩ := hu.exp tor (w := w) ⟨hw.1, hw.2, hw.3, hw.4⟩
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  have rep (v) : w (LinearMap.toMatrix' T.symm.toLinearMap *ᵥ v) = u v := (hT _).trans (congrArg u (by
    rw [LinearMap.toMatrix'_mulVec]
    exact T.apply_symm_apply _))
  have ker (v) : u v = 0 ↔ v ∈ period_subgroup_locus o.Ω := SetLike.ext_iff.1 hu.ker v
  have co (x) : c.EtaleSolution (u (eve_101 o.Ω x)).derivation_compatibility_of_realizations (exi_110 N o.Ω x) :=
    (hu.co _).smul.2 ⟨Units.mk0 _ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _), h.four_tuple_congr N x⟩
  have germ_dvd_of_principal_ideal (j : ℕ) : exi_110 N o.Ω (j • (N : ℝ)⁻¹ • o.a) = exi_109 N o.Ω (j • o.a) := by
    rw [local_reduction_eq_scaled_generic_point h, smul_comm, smul_inv_smul₀ N₁]
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := o.torsion_subgroup_reduction 1
  obtain ⟨Q, -, hQ⟩ := is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.ten_variable_degree_induction c (RingHom.id K) (e.comp (algebraMap K Alg_100))
    (P := (u (eve_101 o.Ω ((N : ℝ)⁻¹ • o.a))).hom) (x := fun b => ⟨y b, mem b⟩) ((co _).smul.2 ⟨(Units.mk0 κ infinite_place_bounds_1)⁻¹, by
      rw [eq_inv_smul_iff, ← one_nsmul ((N : ℝ)⁻¹ • o.a), germ_dvd_of_principal_ideal, hκ]
      exact congrArg (κ • ·) (funext hy)⟩)
  let r := (Fintype.equivFin (FiniteRelationWitnesses (Fin (dim ⟨A.X, A.grp, A.proper, A.integral⟩)) N)).symm
  refine ⟨K, ‹_›, ⟨A.X, A.grp, A.proper, A.integral⟩, _, _, ⟨U, t, w, o.Ω, LinearMap.toMatrix' T.symm.toLinearMap,
    ⟨fun j => c.U (r j), fun j i => c.t (r j) (r i), fun j => c.vanishing_of_homogeneous_saturation _, r.iSup_comp.trans c.cover, fun j => c.one _,
      fun i j => c.inf _ _, fun R _ P i j k => c.mul R P _ _ _, fun j s => ?_⟩, fun l x => exi_110 N o.Ω x (r l), rfl, hw, h,
    ?_, one_ne_zero, fun v k => (ker v).1 ((rep v).symm.trans k),
    fun v k => (one_nsmul _).trans ((rep v).trans ((ker v).2 k)), fun l => ?_, fun l x k => ?_, fun b => ?_,
    fun x => ?_⟩, Q, fun O h_loc_21430 => ?_⟩
  · obtain ⟨p, hp⟩ := c.gen (r j) s
    refine ⟨rename r.symm p, fun R _ e P k => (hp R e P k).trans ?_⟩
    rw [eval₂_rename]
    exact congrArg (eval₂ e · p) (funext fun i => by rw [Function.comp_apply, r.apply_symm_apply]; rfl)
  · rw [LinearMap.det_toMatrix']
    exact T.symm.toLinearEquiv.isUnit_det'.ne_zero
  · exact ⟨_, differentiable_pi.1 tor.diff (r l), fun a => by
      rw [Nat.cast_pow, Complex.ofReal_pow, Complex.ofReal_natCast]
      exact congrFun (h.four_tuple_congr N a) _⟩
  · obtain ⟨n, rfl⟩ := exists_lattice_representative h ((ker _).1 ((rep _).symm.trans k))
    funext a
    rw [trdeg_of_independent_coordinate_polynomials, h.even_theta_lattice_translate even, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← AdjointGeneratingTriple.determinant_product_equations_add, AdjointGeneratingTriple.sym_skew]
    convert one_mul _
    convert AdjointGeneratingTriple.ex_zero_2
    push_cast
    ring
  · exact Submodule.subset_span ⟨r.symm b, funext fun x => by simp only [r.apply_symm_apply, local_reduction_eq_scaled_generic_point h]⟩
  · obtain ⟨j, k₁, k₂, k₃⟩ := co x
    obtain ⟨j, rfl⟩ := r.surjective j
    rw [rep]
    exact ⟨j, k₁, k₂, fun i => k₃ _⟩
  obtain ⟨j, hj⟩ := etale_solution_descent c (u := fun x => (u (eve_101 o.Ω x)).hom) (fun S => by
      obtain ⟨z, hz⟩ := hu.surj S
      obtain ⟨x, rfl⟩ := P.surjective z
      exact ⟨x, hP ▸ hz⟩) co (z := fun j => j • (N : ℝ)⁻¹ • o.a)
    (fun G n hG k x => local_reduction_eq_scaled_generic_point h x ▸ o.dense G n hG (fun j => germ_dvd_of_principal_ideal j ▸ k j) _) h_loc_21430
  have e₁ : PairedCoreHypotheses.WittCoordinateLift.map A (e.comp (algebraMap K Alg_100)) (RingHom.comp_id _) Q = u (eve_101 o.Ω ((N : ℝ)⁻¹ • o.a)) :=
    PairedCoreHypotheses.WittCoordinateLift.ext hQ
  rw [← hP, map_nsmul, map_nsmul, hP, ← e₁, ← (PairedCoreHypotheses.WittCoordinateLift.map A _ (RingHom.comp_id _)).map_nsmul j Q] at hj
  exact ⟨j, fun x _ => Subsingleton.elim (specMap_1 (e.comp (algebraMap K Alg_100)) default) x ▸
    hj (Set.mem_univ (default : Spec (.of ℂ)))⟩

theorem arithmetic_variety_condition_holds_1 : arithmetic_variety_condition_5 := by
  intro N N₀ hN
  have h_loc_9582 : 8 ∣ N := .trans (by decide) hN
  obtain ⟨L, _, _, ⟨o⟩⟩ := nonempty_period_value_model N₀ h_loc_9582
  exact o.exists_affine_ratio_cover N₀ h_loc_9582

end NumberFieldEmbeddings_1
