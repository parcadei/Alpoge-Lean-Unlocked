import P.DifferentialHeightData_M03544
import P.ExistsQuarticDuplicationMatrix_M74775
import P.IntegerRingCriterionOfSaturation_M57578

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.weight_submonoid.E
open Matrix MvPolynomial finite_scale_index.IsHypersurfacePresentation finite_scale_index.H
open SiegelGeometry.scalar_extension_condition_1 (polynomial_valuation_bound_3 eval_int_mv_polynomial)
open finite_scale_index.analytic_on_complex_ball.P (intertwining_condition)

section
variable {κ S A : Type} [Fintype κ] [CommRing S] [CommRing A] (Φ Ψ : MvPolynomial κ S →+* A) {e : A}
  (hC : Φ.comp C = Ψ.comp C) (hX : ∀ i, Φ (.X i) = e * Ψ (.X i))
include hC hX
theorem power_series_lift_of_generators {P : MvPolynomial κ S} {n : ℕ} (h : P.IsHomogeneous n) : Φ P = e ^ n * Ψ P := by
  rw [map_mvPolynomial_eq_eval₂ Φ, map_mvPolynomial_eq_eval₂ Ψ, eval₂_eq', eval₂_eq', Finset.mul_sum, hC]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := h (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
  simp only [hX, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, show ∑ i, d i = n by simpa using this]
  ring
theorem eval_weighted_scaling {j : ℕ} {p : Polynomial (MvPolynomial κ S)} (h : coefficient_condition_2 j p) (y : A) :
    p.eval₂ Φ (e ^ j * y) = e ^ (j * p.natDegree) * p.eval₂ Ψ y := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, l⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  rw [power_series_lift_of_generators Φ Ψ hC hX (h i), l, Nat.add_sub_cancel_left]
  ring
end

theorem top {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (p0 : P ≠ 0) : ∃ (n : ℕ) (Q : MvPolynomial ι ℂ), Q ≠ 0 ∧
    Q.IsHomogeneous n ∧ ∀ y : ι → ℂ, (∀ s, eval (fun o => s * y o) P = 0) → eval y Q = 0 := by
  obtain ⟨n, a, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero (P.sum_homogeneousComponent.trans_ne p0)
  refine ⟨n, _, b, homogeneousComponent_isHomogeneous n P, fun y h => ?_⟩
  have : ∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval y (homogeneousComponent i P)) = 0 :=
    Polynomial.funext fun s => (map_sum (Polynomial.evalRingHom s) _ _).trans (by
      rw [Polynomial.eval_zero, ← h s, ← congrArg (eval fun o => s * y o) P.sum_homogeneousComponent, map_sum]
      exact Finset.sum_congr rfl fun i _ => (Polynomial.eval_monomial.trans (mul_comm _ _)).trans
        (SiegelGeometry.scaled_corrections_mem_valuation_subring.eval_homogeneous_mul_2 (homogeneousComponent_isHomogeneous i P) (RingHom.id ℂ) s y).symm)
  simpa [Polynomial.coeff_monomial, Finset.mem_range_succ_iff.1 a] using congrArg (·.coeff n) this

def witt_coordinate_bound_2 (f : ℕ → ℕ) : Prop := ∃ c, ∀ q, f q ≤ (q + 2) ^ c
theorem witt_coordinate_bound_2.c (a : ℕ) : witt_coordinate_bound_2 fun _ => a := ⟨a, fun _ => (Nat.lt_pow_self (by omega)).le⟩
theorem witt_coordinate_bound_2.analytic_at_matrix_of : witt_coordinate_bound_2 fun q => q := ⟨1, fun q => by simp⟩
variable {f g : ℕ → ℕ}
theorem witt_coordinate_bound_2.mul (h : witt_coordinate_bound_2 f) (h' : witt_coordinate_bound_2 g) : witt_coordinate_bound_2 fun q => f q * g q :=
  let ⟨a, h⟩ := h; let ⟨b, h'⟩ := h'; ⟨a + b, fun q => (Nat.mul_le_mul (h q) (h' q)).trans_eq (pow_add _ _ _).symm⟩
theorem witt_coordinate_bound_2.pow (h : witt_coordinate_bound_2 f) (k : ℕ) : witt_coordinate_bound_2 fun q => f q ^ k :=
  let ⟨a, h⟩ := h; ⟨a * k, fun q => (Nat.pow_le_pow_left (h q) k).trans_eq (pow_mul _ _ _).symm⟩
theorem witt_coordinate_bound_2.add (h : witt_coordinate_bound_2 f) (h' : witt_coordinate_bound_2 g) : witt_coordinate_bound_2 fun q => f q + g q :=
  let ⟨a, h⟩ := h
  let ⟨b, h'⟩ := h'
  ⟨a + 1 + (b + 1), fun q => by
    have k : ∀ a, (q + 2) ^ a ≤ (q + 2) ^ (a + 1) ∧ 2 ≤ (q + 2) ^ (a + 1) := fun a =>
      ⟨Nat.pow_le_pow_right (by omega) a.le_succ, le_trans (by omega) (Nat.le_self_pow a.succ_ne_zero _)⟩
    exact (add_le_add ((h q).trans (k a).1) ((h' q).trans (k b).1)).trans
      ((Nat.add_le_mul (k a).2 (k b).2).trans_eq (pow_add _ _ _).symm)⟩

theorem analytic_bound_of_arithmetic_data : valuation_polynomial_condition := fun ch _ count_le_succ_height_mul_pi mollify_support_and_fderiv h_loc_2298 cn polynomial_valuation_condition_holds_2 prime_ideal_criterion_of_residue_generator cos sym bounded_rename_monomial_mul_var automorphy_factor_norm_bounds D C c k wt ζ z y exists_simultaneous_valuation_decomposition cm => by
  classical
  obtain ⟨A, _, _, R, τ, e, K, c₀, t, dom, loc, e0, fd, tendsto_padic_of_pow_dvd_sub, tt, ⟨I, hI⟩, sz⟩ := automorphy_factor_norm_bounds D C c k wt ζ z y exists_simultaneous_valuation_decomposition cm
  replace bounded_rename_monomial_mul_var := fun q α (h : DomainScaleBound D q α) => bounded_rename_monomial_mul_var D C c k wt α h.1.1
  obtain ⟨j, hj⟩ : ∃ j, (c.N + 1) * k + 1 = j := ⟨_, rfl⟩
  simp only [hj] at sz bounded_rename_monomial_mul_var ⊢
  generalize map_polynomial_family_comp C c k = β at sz bounded_rename_monomial_mul_var ⊢
  have exists_valuation_comparison_family : ∀ i, D.OrthogonalTripotentDecomposition 3 (k * 1) (exists_rational_intertwiner_of_weight_vanishing C i) := fun i => (wt.2 1 _).2 ⟨.X i, isHomogeneous_X _ i, fun x _ => (eval_X (f := C.θ 3 x) i).symm⟩
  let ev : complex_coordinate_condition D.n ℝ → intertwining_condition D →+* ℂ := fun x => (Pi.evalRingHom (fun _ => ℂ) x).comp (intertwining_condition D).val.toRingHom
  have valuation_bound_weighted_family : ∀ {κ : Type} (u : κ → Fin (C.r 3)) x, (ev x).comp (aeval (t ∘ u) : MvPolynomial κ ℂ →ₐ[ℂ] _).toRingHom =
      eval fun o => C.θ 3 x (u o) := fun u x => ringHom_ext (fun a => (congrArg (ev x) (aeval_C _ a)).trans (eval_C a).symm)
    fun o => (congrArg (ev x) (aeval_X _ o)).trans ((congrFun (tt _) x).trans (eval_X (f := fun o => C.θ 3 x (u o)) o).symm)
  have hC : ∀ {κ : Type} (u : κ → Fin (C.r 3)), ((aeval fun o => e * τ (t (u o))).toRingHom.comp MvPolynomial.C : ℂ →+* A) =
      (τ.toRingHom.comp (aeval (t ∘ u)).toRingHom).comp MvPolynomial.C := fun u => RingHom.ext fun a => by simp
  have hX : ∀ {κ : Type} (u : κ → Fin (C.r 3)) i, (aeval (R := ℂ) fun o => e * τ (t (u o))).toRingHom (.X i) =
      e * (τ.toRingHom.comp (aeval (R := ℂ) (t ∘ u)).toRingHom) (.X i) := fun u i => by simp
  obtain ⟨c₁, ord⟩ := polynomial_valuation_condition_holds_2 A _ R dom loc _ _ I hI fun a => by
    obtain ⟨P, p0, v⟩ := fib_100.ContinuousAnalyticMaps_1.rel h_loc_2298 mollify_support_and_fderiv three_pos dvd_rfl (analytic_on_complex_ball.complex_intermediate_field_bound.base_dimension_eq_cone_dimension ch count_le_succ_height_mul_pi c)
      (G := fun o => exists_rational_intertwiner_of_weight_vanishing C (o.elim a I)) fun o => exists_valuation_comparison_family _
    obtain ⟨n, Q, q0, h, w⟩ := top p0
    exact ⟨n, Q, q0, h, (power_series_lift_of_generators _ _ (hC (Option.elim · a I)) (hX _) h).trans (mul_eq_zero_of_right _ ((tendsto_padic_of_pow_dvd_sub _).2 fun x m =>
      (DFunLike.congr_fun (valuation_bound_weighted_family (Option.elim · a I) x) Q).trans (w _ (v x m))))⟩
  obtain ⟨c₂, prime_ideal_criterion_of_residue_generator⟩ := prime_ideal_criterion_of_residue_generator K (C.r 3) fd
  have g1 := (((witt_coordinate_bound_2.c 3).mul (witt_coordinate_bound_2.analytic_at_matrix_of.pow 3)).pow (D.n ^ 2)).mul (.c (Fintype.card (FiniteRelationWitnesses C c)))
  have g2 := (witt_coordinate_bound_2.c c₁).mul (((witt_coordinate_bound_2.c j).mul ((witt_coordinate_bound_2.c c₂).mul g1)).mul g1)
  refine ((((g2.add (((g2.add .analytic_at_matrix_of).add (.c 2)).pow c₀)).add (.c j)).add g1).add (.c 2)).pow c₂ |>.imp fun c₃ num q q0 => ?_
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined⟩ := cos D q q0
  let b : ∀ α, DomainScaleBound D q α → FiniteRelationWitnesses C c → intertwining_condition D := fun α h a => ⟨z • β α a, (intertwining_condition D).smul_mem (bounded_rename_monomial_mul_var q α h a).1 z⟩
  obtain ⟨S, s0, power_series_ideal_1⟩ : ∃ S : Finset (D.X → ℂ), S.card ≤ (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (FiniteRelationWitnesses C c) ∧
      ∀ f, f ∈ S ↔ ∃ α h a, f = D.X.restrict (b α h a).1 := by
    refine ⟨(T ×ˢ Finset.univ).image fun p => D.X.restrict (z • β p.1 p.2), Finset.card_image_le.trans
      ((Finset.card_product _ _).trans_le (Nat.mul_le_mul_right _ t1)), fun f => Finset.mem_image.trans
        ⟨fun ⟨p, a, e⟩ => ⟨p.1, t2 _ (Finset.mem_product.1 a).1, p.2, e.symm⟩, ?_⟩⟩
    rintro ⟨_, h, a, rfl⟩
    obtain ⟨s, m, δ, g, rfl⟩ := (matrix_submodule_bound_combined _ h).1
    exact ⟨(s, a), by simpa using m, funext fun x => congrArg (z • ·) ((bounded_rename_monomial_mul_var q s (t2 s m) a).2 δ g x x.2).1.symm⟩
  replace num := num q
  beta_reduce at num
  generalize (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (FiniteRelationWitnesses C c) = d at num s0
  have sl : ∀ α h a γ g, ∀ x ∈ D.X, analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (k * j) (b α h a).1 x = (b _ ((matrix_submodule_bound_combined α h).2 γ g) a).1 x := fun α h a γ g x m =>
    (mul_div_assoc _ _ _).trans (congrArg (z * ·) ((bounded_rename_monomial_mul_var q α h a).2 γ g x m).2.symm)
  obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := sym D 3 k j _ _ S wt fun f m =>
    let ⟨α, h, a, e⟩ := (power_series_ideal_1 f).1 m
    ⟨_, (b α h a).2, e, fun γ g => (power_series_ideal_1 _).2 ⟨_, (matrix_submodule_bound_combined α h).2 γ g, a, funext fun x => sl α h a γ g x x.2⟩⟩
  obtain ⟨n, p', n0, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := prime_ideal_criterion_of_residue_generator A _ R ({g // DomainScaleBound D q g ∧ aeval_preserves_congruence D g y = y} × FiniteRelationWitnesses C c) _
    (fun f => e ^ j * τ (b _ f.1.2.1 f.2)) j _ (c₁ * (j * (c₂ * d) * d)) _ p ((sz q _ q0).imp fun _ h => ⟨h.1, h.2.1, fun a m => h.2.2 a
      (m.imp_right fun ⟨f, w⟩ => ⟨⟨_, _, _, f.1.2.1.1, f.1.2.2, rfl⟩, w⟩)⟩) p1 (p2.trans_le s0) projection_eq_of_bracket_eq_zero fun f =>
    (eval_weighted_scaling _ _ (hC id) (hX id) projection_eq_of_bracket_eq_zero _).trans (mul_eq_zero_of_right _ ((Polynomial.hom_eval₂ p _ τ.toRingHom _).symm.trans
      ((tendsto_padic_of_pow_dvd_sub _).2 fun x m => (Polynomial.hom_eval₂ p _ (ev x) _).trans ((congrArg (p.eval₂ · _) (valuation_bound_weighted_family id x)).trans
        ((transpose_mul_form_eq_form_mul ⟨x, m⟩ _).trans (Finset.prod_eq_zero ((power_series_ideal_1 _).2 ⟨_, f.1.2.1, f.2, rfl⟩) (sub_self _)))))))
  refine ⟨n, p', n0, ⟨s1.1, s1.2.1.trans num, fun i => (s1.2.2 i).mono num (pow_le_pow_right₀ one_le_two num)⟩,
    mul_vec_eq_zero_of_det_ne_zero, fun g h fx a x₀ m₀ => by_contra fun ne => ?_⟩
  let F : intertwining_condition D → intertwining_condition D := fun f => p'.eval₂ (eval₂Hom (Int.castRingHom _) t) (n * f)
  have upper_half_plane_twist : ∀ f x, (F f).1 x = p'.eval₂ (eval_int_mv_polynomial (C.θ 3 x)) (n * f.1 x) := fun f x => (Polynomial.hom_eval₂ p' _ (ev x) _).trans
    (congrArg₂ p'.eval₂ (ringHom_ext' (RingHom.ext_int _ _) fun i => (congrArg (ev x) (eval₂Hom_X' _ _ i)).trans
      ((congrFun (tt i) x).trans (aeval_X _ i).symm)) (by rw [map_mul, map_natCast]; rfl))
  obtain ⟨S', det_102, h_arg_11368⟩ : ∃ S' : Finset (D.X → ℂ), S'.card ≤ S.card ∧
      ∀ f, f ∈ S' ↔ f ≠ 0 ∧ ∃ α h a, f = D.X.restrict (F (b α h a)).1 :=
    ⟨(S.image fun f (x : D.X) => p'.eval₂ (eval_int_mv_polynomial (C.θ 3 x)) (n * f x)).erase 0, Finset.card_erase_le.trans Finset.card_image_le,
      fun f => Finset.mem_erase.trans (and_congr_right' (Finset.mem_image.trans ⟨fun ⟨u, m, e⟩ =>
        let ⟨α, h, a, k⟩ := (power_series_ideal_1 u).1 m; ⟨α, h, a, e.symm.trans (k ▸ funext fun x => (upper_half_plane_twist _ _).symm)⟩,
        fun ⟨α, h, a, e⟩ => ⟨_, (power_series_ideal_1 _).2 ⟨α, h, a, rfl⟩, (e.trans (funext fun x => upper_half_plane_twist _ _)).symm⟩⟩))⟩
  obtain ⟨P, -, BinaryPolynomial_1, finite_place_chordal_distance_properties, height_condition_finitely_generated_subfield⟩ := sym D 3 k (j * p'.natDegree) _ _ S' wt fun f m => by
    obtain ⟨pair_eq_code_of_equality, α, h, a, rfl⟩ := (h_arg_11368 f).1 m
    refine ⟨_, (F _).2, rfl, fun γ g => ?_⟩
    have J : ∀ x ∈ D.X, D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D γ) x ≠ 0 := fun x m => (analytic_on_complex_ball.P.valuation_subring_coordinate_criterion cn (fib_100.analytic_derivative_condition_6.algebraic_adjoin_of_dimension_gap g) m).1
    refine (h_arg_11368 _).2 ⟨fun k => pair_eq_code_of_equality (funext fun x => ?_), _, (matrix_submodule_bound_combined α h).2 γ g, a, funext fun x => ?_⟩
    · obtain ⟨w, m, e⟩ := (fib_100.analytic_derivative_condition_6.algebraic_adjoin_of_dimension_gap g).2.ge x.2
      exact (congrArg _ e.symm).trans ((div_eq_zero_iff.1 (congrFun k ⟨w, m⟩)).resolve_right (pow_ne_zero _ (J w m)))
    refine (div_eq_iff (pow_ne_zero _ (J x x.2))).2 ?_
    change _ = (F (b (α * inv_height_bound_iff_mul_mem γ) ((matrix_submodule_bound_combined α h).2 γ g) a)).1 x * _
    rw [upper_half_plane_twist, upper_half_plane_twist, (div_eq_iff (pow_ne_zero _ (J x x.2))).1 (sl α h a γ g x x.2), pow_mul, pow_mul _ k,
      ← mul_assoc, mul_comm, mul_comm (p'.eval₂ _ _)]
    exact eval_weighted_scaling _ _ (RingHom.ext_int _ _) (fun i => by simpa [eval_int_mv_polynomial, exists_rational_intertwiner_of_weight_vanishing, analytic_on_complex_ball.local_parameter] using (exists_valuation_comparison_family i).2 γ g x x.2) mul_vec_eq_zero_of_det_ne_zero _
  choose! G hG using fun f (m : f ∈ S') => show ∃ G : intertwining_condition D, f = D.X.restrict G.1 from let ⟨_, _, _, e⟩ := ((h_arg_11368 f).1 m).2; ⟨_, e⟩
  have m := (h_arg_11368 _).2 ⟨fun k => ne ((upper_half_plane_twist _ _).symm.trans (congrFun k ⟨x₀, m₀⟩)), g, h, a, rfl⟩
  have cartan_sum_bracket_generators : ∀ f f' : intertwining_condition D, (∀ x ∈ D.X, f.1 x = f'.1 x) → τ f = τ f' := fun f f' h =>
    sub_eq_zero.1 ((map_sub τ _ _).symm.trans ((tendsto_padic_of_pow_dvd_sub _).2 fun x m => sub_eq_zero.2 (h x m)))
  have E : aeval (fun i => e * τ (t i)) (P.coeff 0) = ∏ f ∈ S', e ^ (j * p'.natDegree) * -τ (G f) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, ← BinaryPolynomial_1]
    refine (power_series_lift_of_generators _ _ (hC id) (hX id) (finite_place_chordal_distance_properties 0)).trans (congrArg _ ((cartan_sum_bracket_generators _ (∏ f ∈ S', -G f) fun x m => ?_).trans (by simp)))
    refine (DFunLike.congr_fun (valuation_bound_weighted_family id x) _).trans ((Polynomial.eval₂_at_zero _).symm.trans ((height_condition_finitely_generated_subfield ⟨x, m⟩ 0).trans
      (.trans (Finset.prod_congr rfl fun f a => ?_) (map_prod (ev x) _ _).symm)))
    exact (zero_sub _).trans (congrArg _ (congrFun (hG f a) _))
  have fl : R.Flat _ (p'.eval₂ (eval₂Hom (Int.castRingHom A) fun o => e * τ (t o)) (n * (e ^ j * τ (b g h a)))) := determinant_product_equations_of_pos (⟨g, h, fx⟩, a)
  rw [mul_left_comm (n : A), eval_weighted_scaling (eval₂Hom (Int.castRingHom A) fun o => e * τ (t o))
      (τ.toRingHom.comp (eval₂Hom (Int.castRingHom _) t)) (e := e) (RingHom.ext_int _ _) (by simp) mul_vec_eq_zero_of_det_ne_zero,
    show p'.eval₂ (τ.toRingHom.comp (eval₂Hom (Int.castRingHom _) t)) (n * τ (b g h a)) = τ (F (b g h a)) from
      .symm ((Polynomial.hom_eval₂ p' _ τ.toRingHom _).trans (by rw [map_mul, map_natCast]; rfl)),
    cartan_sum_bracket_generators (F (b g h a)) (G (D.X.restrict (F (b g h a)).1)) fun x k => congrFun (hG _ m) ⟨x, k⟩] at fl
  obtain ⟨f, f1, f2⟩ := Finset.prod_eq_zero_iff.1 (E.symm.trans (ord _ _ (finite_place_chordal_distance_properties 0) fun w l => by
    rw [E, ← Finset.mul_prod_erase _ _ m, mul_neg, neg_mul_comm]
    exact PolynomialDescent.differential_transition_mul fl _ w (l.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ s2)
      (BinaryPolynomial_1.trans_le (det_102.trans s0)))))))
  exact ((h_arg_11368 f).1 f1).1 ((hG f f1).trans (funext fun x => (tendsto_padic_of_pow_dvd_sub _).1 (neg_eq_zero.1
    ((mul_eq_zero.1 f2).resolve_left (pow_ne_zero _ e0))) x x.2))

end finite_scale_index.weight_submonoid.E
