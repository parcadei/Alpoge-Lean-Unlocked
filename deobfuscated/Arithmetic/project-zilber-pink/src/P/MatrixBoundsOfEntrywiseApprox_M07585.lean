import P.ExistsNsmulMemLatticeSpan_M11612

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A IsHypersurfacePresentation
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses SmoothCoordinateFrame)
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {M L L' : ℕ} {α : transform_compatible D.n ℚ} {κ : transform_compatible D.n (EventuallyRingHom p)}
  {y : complex_coordinate_condition D.n ℝ} {γ : matrix_transformation_group D.n}

theorem frame_coordinate_eval_eq_one {a : OrthogonalParitySystem e L} {ξ E i f} (c : SmoothCoordinateFrame a i f) (u : a.power_series_evaluation_condition ξ y E) : ξ (f i) = 1 :=
  Subtype.ext (((c _ _ _ u).2 i).trans (div_self (c _ _ _ u).1.2.1))
theorem coordinate_action_cross_mul {a : OrthogonalParitySystem e L} {b : OrthogonalParitySystem e L'} {ξ coordinate_values E E' i f i' f'} (g : γ ∈ D.norm_kronecker_eq_mul 3) (c : SmoothCoordinateFrame a i f) (c' : SmoothCoordinateFrame b i' f')
    (u : a.power_series_evaluation_condition ξ y E) (u' : b.power_series_evaluation_condition coordinate_values (arithmeticAction_1 γ y) E') (l l') : ξ (f l) * coordinate_values (f' l') = ξ (f l') * coordinate_values (f' l) := by
  obtain ⟨s, -, h⟩ := ((𝒞.base 3 three_pos dvd_rfl).1.sep y (mem_domain_of_admissible (integral_condition_of_series_eval u)) _ (mem_domain_of_admissible (integral_condition_of_series_eval u'))).2 ⟨γ, g, rfl⟩
  refine Subtype.ext (show (ξ (f l) : ℂ) * coordinate_values (f' l') = ξ (f l') * coordinate_values (f' l) from ?_)
  rw [(c _ _ _ u).2, (c _ _ _ u).2, (c' _ _ _ u').2, (c' _ _ _ u').2]
  ring_nf
  rw [congrFun h l, congrFun h l', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring
theorem exists_preimage_of_decomposition (h3 : 3 < p) (l : 3 ∣ L) {a b : OrthogonalParitySystem e L} {ξ coordinate_values Γ} (k : κ ∈ exists_subgroup_matrix_decomposition D p 3) (t : IndicatorDecomposition e 0 a b κ α y ξ coordinate_values Γ) :
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, α = inv_height_bound_iff_mul_mem γ :=
  exists_witness_of_equiv_pullbacks t.1 (Nat.coprime_one_left p) three_pos (curve_point_vanishing_of_fiber_hypotheses h3) (projection_mem_subgroup t.1 (eqv_of_affine_relation three_pos (conjugate_period_lattice_trans (conjugate_lattice_of_inclusion l t.2.1) (by
    rw [endpoint_order_one]; exact k.2.1))))
theorem mab_100 (h3 : 3 < p) (c : M.Coprime p) {a : OrthogonalParitySystem e (3 * M)} {ξ coordinate_values E E'} (g : γ ∈ D.norm_kronecker_eq_mul 3) (u : a.power_series_evaluation_condition ξ y E)
    (u' : a.power_series_evaluation_condition coordinate_values (arithmeticAction_1 γ y) E') (n : IsBoundedIndependentPresentation ξ coordinate_values) : γ ∈ D.norm_kronecker_eq_mul (3 * M) ∧ ξ = coordinate_values ∧ E' * intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ) = E := by
  have g' := (((e.weighted_monomial_mem.tower_1 M 0 c).1 y y (germ_expression_refl (integral_condition_of_series_eval u))).2 γ g (germ_expression_bound_transport (theta_level_comparison u u' n))).1
  have v := evaluation_condition_mul_transform g' u'
  obtain rfl := ((a.scaled_ball_mean_le_integral ξ y E u y).1 (germ_expression_refl (integral_condition_of_series_eval u))).unique ⟨⟨E, u⟩, IsBoundedIndependentPresentation.exists_root_reflection_matrix⟩ ⟨⟨_, v⟩, n⟩
  exact ⟨g', rfl, power_series_evaluation_unique h3 (dvd_mul_right _ _) v u⟩
theorem bounded_independent_presentation {R : Type} [CommRing R] {ξ coordinate_values : R →+* e.w.V} (h : ∀ s, (p : e.w.V) ∣ ξ s - coordinate_values s) : IsBoundedIndependentPresentation ξ coordinate_values := fun s => by
  obtain ⟨w, h⟩ := h s
  rw [show (ξ s - coordinate_values s : ℂ) = p * w from congrArg Subtype.val h, map_mul]
  exact (mul_le_of_le_one_right' (e.w.V.valuation_le_one w)).trans_lt e.w.lt
theorem exists_congruence_separator (f670928 : mv_polynomial_integrality_condition_1) {a : OrthogonalParitySystem e L} (m : a ∈ e.𝒜 L) {i f} (c : SmoothCoordinateFrame a i f) : ∃ (n : ℕ) (u u' : Fin n → a.R),
    (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧ ∀ (T : Type) [CommRing T] (x x' : a.R →+* T), (∀ j, (p : T) ∣ x (f j) - x' (f j)) →
      ∀ s, (p : T) ∣ (∑ l, x (u l) * x' (u' l)) * (x s - x' s) := by
  obtain ⟨h, hm, exists_unique_adic_variable_lift⟩ := e.integral_matrix_bound_data.eta L a m i f c
  obtain ⟨n, b, b', s1, k⟩ := f670928 _ _ _ exists_unique_adic_variable_lift
  choose u hu using fun l => Ideal.Quotient.mk_surjective (b l)
  choose u' hu' using fun l => Ideal.Quotient.mk_surjective (b' l)
  refine ⟨n, u, u', mem_span_singleton.1 (Ideal.Quotient.eq.1 (by simp only [map_sum, map_mul, hu, hu', s1, map_one])),
    fun T _ x x' o s => mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)⟩
  let q := fun x : a.R →+* T => Ideal.quotientMap (differential_lie_comparison_reindex p T) x (finite_scale_index.SelfAdjointLieProjection.witt_lift_of_coordinate_congruence x)
  have r : (Set.range fun j => Ideal.Quotient.mk (differential_lie_comparison_reindex p a.R) (f j)) ⊆ ↑((q x).eqLocus (q x')) := by
    rintro _ ⟨j, rfl⟩
    exact Ideal.Quotient.eq.2 (mem_span_singleton.2 (o j))
  have r' : q x h⁻¹.1 = q x' h⁻¹.1 := left_inv_eq_right_inv (a := q x h.1) (by rw [← map_mul, h.inv_mul, map_one]) (by
    rw [show q x h.1 = q x' h.1 from Subring.closure_le.2 r hm, ← map_mul, h.mul_inv, map_one])
  have := k _ (q x) (q x') (RingHom.ext fun z => Subring.closure_le.2 (Set.insert_subset r' r) z.2) (Ideal.Quotient.mk _ s)
  simp only [← hu, ← hu', q, Ideal.quotientMap_mk] at this
  simp only [map_mul, map_sum, map_sub, this]
theorem dvd_sum_of_eval_difference {R T : Type} [CommRing R] [CommRing T] [IsLocalRing T] {n : ℕ} {u u' : Fin n → R} (h : (p : R) ∣ ∑ l, u l * u' l - 1)
    {x x' : R →+* T} (k : ∀ s, (p : T) ∣ (∑ l, x (u l) * x' (u' l)) * (x s - x' s)) :
    (p : T) ∣ ∑ l, x (u l) * x' (u' l) ∨ ∀ s, (p : T) ∣ x s - x' s := by
  refine (IsLocalRing.isUnit_or_isUnit_one_sub_self (∑ l, x (u l) * x' (u' l))).symm.imp (fun v => v.dvd_mul_right.1 ?_)
    fun v s => v.dvd_mul_left.1 (k s)
  convert dvd_sub (Finset.dvd_sum (s := Finset.univ) fun l _ => (k (u' l)).mul_left (x (u l)))
    ((prime_dvd_map x h).mul_left (∑ l, x (u l) * x' (u' l))) using 1
  generalize hε : ∑ l, x (u l) * x' (u' l) = ε
  simp only [mul_left_comm _ ε, ← Finset.mul_sum, mul_sub (x _), Finset.sum_sub_distrib, hε, map_sub, map_sum, map_mul, map_one]
  ring
theorem parity_system_evaluation_compatibility (f670928 : mv_polynomial_integrality_condition_1) (h3 : 3 < p) (c : M.Coprime p) {a : OrthogonalParitySystem e (3 * M)} (m : a ∈ e.𝒜 _) : ∃ (n : ℕ) (u u' : Fin n → a.R),
    (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ ξ coordinate_values y E E', a.power_series_evaluation_condition ξ y E → a.power_series_evaluation_condition coordinate_values (arithmeticAction_1 γ y) E' →
      (p : e.w.V) ∣ ∑ l, ξ (u l) * coordinate_values (u' l) ∨ γ ∈ D.norm_kronecker_eq_mul (3 * M) ∧ ξ = coordinate_values ∧ E' * intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ) = E := by
  obtain ⟨i, f, o, -⟩ := e.integral_matrix_bound_data.fn _ a m
  obtain ⟨n, u, u', h, k⟩ := exists_congruence_separator f670928 m o
  refine ⟨n, u, u', h, fun γ g ξ coordinate_values y E E' v v' => (dvd_sum_of_eval_difference h (k _ ξ coordinate_values fun j => ?_)).imp_right fun w => mab_100 h3 c g v v' (bounded_independent_presentation w)⟩
  have := coordinate_action_cross_mul g o o v v' j i
  rw [frame_coordinate_eval_eq_one o v, frame_coordinate_eval_eq_one o v', mul_one, one_mul] at this
  rw [this, sub_self]
  exact dvd_zero _

theorem coefficient_property_of_finite_expansion (f670928 : mv_polynomial_integrality_condition_1) : integer_polynomial_root_and_separation_bounds := determinant_equations_of_extension fun D 𝒞 p _ e _ h3 M c a m A _ j pa κ k => by
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨fun b _ x x' g i f i' f' P o o' r r' => sub_eq_zero.1 (eq_zero_of_forall_pow_dvd pa fun n => ?_), ?_⟩
  · have := P n (X (.inl (f r)) * X (.inr (.inl (f' r'))) - X (.inl (f r')) * X (.inr (.inl (f' r)))) fun α y ξ coordinate_values Γ _ t => by
      obtain ⟨γ, g, rfl⟩ := exists_preimage_of_decomposition h3 l k t
      obtain ⟨-, -, E, E', u, u', -⟩ := t
      simp [val, coordinate_action_cross_mul g o o' u (matrix_action_eq_arithmetic_action γ y ▸ u') r r']
    simpa [val] using this
  obtain ⟨n, u, u', h, s⟩ := parity_system_evaluation_compatibility f670928 h3 c m
  refine ⟨n, u, u', h, fun x x' g P v _ => ?_⟩
  have key : ∀ G, (∀ ξ, matrix_congruent_at_level (3 * M) κ 1 → val e a a e.ι ξ ξ 1 G = 0) → val e a a j x x' g G = 0 := fun G w => eq_zero_of_forall_pow_dvd pa fun i => by
    have q : ∀ (B : Type) [CommRing B] (j : e.W →+* B) x x' g, val e a a j x x' g
        ((∑ l, X (.inl (u l)) * X (.inr (.inl (u' l)))) ^ i * G) = (∑ l, x (u l) * x' (u' l)) ^ i * val e a a j x x' g G :=
      fun B _ j x x' g => by simp [val, MvPolynomial.eval₂_sum]
    refine (v.pow i).dvd_mul_left.1 (q A j x x' g ▸ P i _ fun α y ξ coordinate_values Γ _ t => ?_)
    obtain ⟨γ, g, rfl⟩ := exists_preimage_of_decomposition h3 l k t
    obtain ⟨-, t, E, E', o, o', z⟩ := t
    rw [q]
    obtain d | ⟨g', rfl, d⟩ := s γ g ξ coordinate_values y E E' o (matrix_action_eq_arithmetic_action γ y ▸ o')
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    obtain rfl : Γ = 1 := Matrix.map_injective e.w.V.subtype_injective (mul_right_cancel_of_evaluation o (by
      beta_reduce
      rw [← z, d, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, mul_zero, pow_zero, one_smul]))
    rw [w ξ (conjugate_period_lattice_trans (is_symm_congr t) (lift_congruent_one g' prod_vars_is_homogeneous)), mul_zero]
    exact dvd_zero _
  refine ⟨RingHom.ext fun r => sub_eq_zero.1 ?_, Matrix.ext fun i i' => sub_eq_zero.1 ?_, by_contra fun z => ?_⟩
  · have := key (X (.inl r) - X (.inr (.inl r))) fun _ _ => by simp [val]
    rwa [val, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at this
  · have := key (X (.inr (.inr (i, i'))) - if i = i' then 1 else 0) fun _ _ => by by_cases z : i = i' <;> simp [val, one_apply, z]
    by_cases z : i = i' <;> simpa [val, one_apply, z] using this
  · simpa [val] using key 1 fun _ w => (z w).elim

end finite_scale_index.period_coordinate_list
