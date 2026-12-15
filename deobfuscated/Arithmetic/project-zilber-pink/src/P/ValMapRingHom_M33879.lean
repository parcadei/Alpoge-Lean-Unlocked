import P.AevalPreservesCongruence_M25740
import P.DifferentialGeneratingSystem_M30939

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.X
open Matrix IsHypersurfacePresentation K BoundedLieFiltration MvPolynomial
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection Over)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L L' N d : ℕ} {a a' : AnalyticLocalSection e.w 𝒞 e.s L}
  {b b' : AnalyticLocalSection e.w 𝒞 e.s L'} {κ κ' : transform_compatible D.n (EventuallyRingHom p)} {A B : Type} [CommRing A] [CommRing B] {j : e.W →+* A} {x : a.R →+* A}
  {x' : a'.R →+* A} {Γ : transform_compatible e.s.N A} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
  {α α' : transform_compatible D.n ℚ}
theorem val_map_ring_hom (β : A →+* B) (f) : val e a a' (β.comp j) (β.comp x) (β.comp x') (Γ.map β) f = β (val e a a' j x x' Γ f) := by
  rw [val, val, eval₂_comp_left]
  congr 1; ext i; rcases i with i | i | i <;> rfl
theorem homogeneous_component_map (β : A →+* B) (h : matrix_point_compatibility e N a a' κ j x x' Γ) : matrix_point_compatibility e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) :=
  fun f t => by rw [val_map_ring_hom, h f t, map_zero]
theorem matrix_point_compatibility_descend (β : A →+* B) (i : Function.Injective β) (h : matrix_point_compatibility e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) :
    matrix_point_compatibility e N a a' κ j x x' Γ := fun f t => i (by rw [← val_map_ring_hom, h f t, map_zero])
theorem map_bounded_degree_polynomial (β : A →+* B) (h : subspace_weight e N a a' κ j x x' Γ) : subspace_weight e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) :=
  fun i f t => by simpa only [val_map_ring_hom, map_pow, map_natCast] using map_dvd β (h i f t)
omit [Fact p.Prime] in
theorem mem_ideal_power_of_constant_mul_mem {β : A →+* B} (s : IsSaturated_1 p β) (r : IsRegular (p : B)) (i : ℕ) : ∀ v, (p : B) ^ i ∣ β v → (p : A) ^ i ∣ v := by
  induction i with
  | zero => simp
  | succ i h =>
    rintro v ⟨w, t⟩
    obtain ⟨u, rfl⟩ := s v ⟨_, by rw [t, pow_succ', mul_assoc]⟩
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at t
    exact pow_succ' (p : A) i ▸ mul_dvd_mul_left _ (h u ⟨w, r.left t⟩)
omit [Fact p.Prime] in
theorem eq_zero_of_all_prime_powers_dvd_1 (P : comm_ring_condition p A) {v : A} (h : ∀ i, (p : A) ^ i ∣ v) : v = 0 := P.2.toIsHausdorff.haus v fun i => by
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact h i
theorem matrix_compatibility_of_subspace_weight (P : comm_ring_condition p A) (h : subspace_weight e N a a' κ j x x' Γ) : matrix_point_compatibility e N a a' κ j x x' Γ := fun f t =>
  eq_zero_of_all_prime_powers_dvd_1 P fun i => h i f fun _ _ _ _ _ _ u => t _ _ _ _ _ u ▸ dvd_zero _
theorem ring_bifiltration_of_point_compatibility (h : matrix_point_compatibility e N a a' κ j x x' Γ) : RingBifiltration e.H e.μ Γ := (ring_bifiltration_iff e.toHomogeneousMonomialCircuit).1 fun i i' l =>
  (eval₂_X _ _ (Sum.inr (Sum.inr (i, i')))).symm.trans (h _ fun _ _ _ _ _ ⟨k, _, _, _, o, o', t⟩ => (eval₂_X _ _ _).trans
    (Subtype.ext (ring_bifiltration_of_equivariance e.toHomogeneousMonomialCircuit (a.fr _ _ _ o).2.1 (a'.fr _ _ _ o').2.1 k.2.1 t i i' l)))
theorem subspace_weight_mono (c : matrix_congruent_at_level L κ κ') (h : subspace_weight e N a a' κ j x x' Γ) : subspace_weight e N a a' κ' j x x' Γ := fun i f t =>
  h i f fun _ _ _ _ _ o u => t _ _ _ _ _ o ⟨u.1, valuation_condition_iff_cartier_1.2 fun q => (valuation_condition_iff_cartier_1.1 u.2.1 q).trans (valuation_condition_iff_cartier_1.1 c q), u.2.2⟩
theorem exists_weighted_pullback_1 (n : ¬ (p : A) ∣ 1) (h : subspace_weight e N a a' κ j x x' Γ) : ∃ α, WeightedPullbackData D D (p ^ (2 * N)) α ∧ matrix_congruent_at_level L (skew_adjoint_of_hermitian_contraction p α) κ :=
  by_contra fun z => n (by simpa [val] using h 1 1 fun α _ _ _ _ _ u => (z ⟨α, u.1, u.2.1⟩).elim)
theorem pullback_matrix_congruence (l : L' * d ^ 2 ∣ L) (h : WeightedPullbackData D D d α) (h' : WeightedPullbackData D D d α') {u v : transform_compatible D.n (EventuallyRingHom p)} (c : matrix_congruent_at_level L u v) :
    matrix_congruent_at_level L' (skew_adjoint_of_hermitian_contraction p α' * u * skew_adjoint_of_hermitian_contraction p α⁻¹) (skew_adjoint_of_hermitian_contraction p α' * v * skew_adjoint_of_hermitian_contraction p α⁻¹) := valuation_condition_iff_cartier_1.2 fun q => by
  have := padic_norm_nat_cast_pos q h.1
  rw [← sub_mul, ← mul_sub]
  refine (((cartier_of_period_data h').mul ((valuation_condition_iff_cartier_1.1 c q).mono (padic_norm_le_of_dvd q l)) (by positivity) (by positivity)).mul (cartier_of_period_data (exists_left_inverse_pullback h))
    (by positivity) (by positivity)).mono (le_of_eq ?_)
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; field_simp
variable (h3 : 3 < p) (m : κ ∈ exists_subgroup_matrix_decomposition D p 3) (m' : κ' ∈ exists_subgroup_matrix_decomposition D p 3) (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (exi_119 : 3 ∣ L') (h : WeightedPullbackData D D d α)
  (h' : WeightedPullbackData D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α') (t : κ' * skew_adjoint_of_hermitian_contraction p α = skew_adjoint_of_hermitian_contraction p α' * κ)
include h3 m m' c l exi_119 h h' o o' t
theorem weighted_pullback_comparison {β y ξ coordinate_values Γ} (u : IndicatorDecomposition e N a a' κ β y ξ coordinate_values Γ) :
    IndicatorDecomposition e N b b' κ' (α' * β * α⁻¹) (trdeg_of_independent_coordinate_polynomials α y) (ξ.comp η) (coordinate_values.comp η') (g'.1.map coordinate_values * Γ * g⁻¹.1.map ξ) := by
  obtain ⟨k, cg, E, E', w, w', u⟩ := u
  have exi_119 := exi_119.trans ((dvd_mul_right _ _).trans l)
  obtain ⟨F, z, s⟩ := polynomial_transform_eq_1 h3 exi_119 o w
  obtain ⟨F', z', s'⟩ := polynomial_transform_eq_1 h3 exi_119 o' w'
  have t1 : skew_adjoint_of_hermitian_contraction p α' * κ * skew_adjoint_of_hermitian_contraction p α⁻¹ = κ' := by rw [← t, mul_assoc, matrix_transform_mul_inverse h, mul_one]
  have c1 := pullback_matrix_congruence l h h' cg
  have c2 := pullback_matrix_congruence l h' h (valuation_condition_iff_cartier_1.2 fun q => cartier_operator_sub_inverses (valuation_condition_iff_cartier_1.1 cg q) (norm_nonneg _) (pullback_factor_inv_mul k) (mul_inv_of_mem_fiber h3 m.1)
    ((cartier_of_period_data (exists_left_inverse_pullback k)).mono (by rw [Nat.cast_pow, norm_pow, valuation_eq_uniformizer_pow_2 prod_vars_is_homogeneous, one_pow, inv_one])) (unit_condition_iff_cartier.1 m.2.2 q))
  have t2 : skew_adjoint_of_hermitian_contraction p α * κ⁻¹ * skew_adjoint_of_hermitian_contraction p α'⁻¹ = κ'⁻¹ := by
    rw [← t1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_skew_adjoint_eq h', inv_eq_left_inv (matrix_transform_mul_inverse h), mul_assoc]
  rw [t1, ← local_matrix_map_mul, ← local_matrix_map_mul] at c1
  rw [t2, ← local_matrix_map_mul, ← local_matrix_map_mul] at c2
  refine ⟨exists_coprime_multiplier (mul_right_comm d _ d ▸ weighted_pullback_comp (weighted_pullback_comp h' k) (exists_left_inverse_pullback h)) (c.mul_left c)
    (fun q => (valuation_condition_iff_cartier_1.1 c1 q).cartier_of_sub (padic_inv_norm_le_of_dvd q _) (cartier_operator_and_inv m')) fun q => ?_, c1, F, F', z, ?_, ?_⟩
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (mul_inv_eq_one_of_weighted_pullback h), ← mul_assoc]
    exact (valuation_condition_iff_cartier_1.1 c2 q).cartier_of_sub (padic_inv_norm_le_of_dvd q _) (unit_condition_iff_cartier.1 m'.2.2 q)
  · rwa [action_iff_mul_action, inverse_pullback_action h, action_iff_mul_action]
  · refine eq_of_mul_intertwiner_eq h ?_
    rw [Matrix.mul_assoc _ F, s, ← Matrix.mul_assoc _ _ E, ← Matrix.map_mul, mul_assoc (_ * Γ), map_inv_mul_eq_one, mul_one, Matrix.map_mul,
      Matrix.mul_assoc _ _ E, ← u, Matrix.mul_smul, ← Matrix.mul_assoc _ E', ← s', Matrix.smul_mul, Matrix.mul_assoc F',
      Matrix.mul_assoc F', ← matrix_lift_mul_2, ← matrix_lift_mul_2, mul_assoc _ α⁻¹, inv_mul_of_weighted_pullback h, mul_one]
theorem subspace_weight_of_specializations (u : subspace_weight e N a a' κ j x x' Γ) : subspace_weight e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x) := by
  intro i f z
  let G : b.R ⊕ b'.R ⊕ Fin e.s.N × Fin e.s.N → Bou_100 e a a' := Sum.elim (fun r => X (.inl (η r))) (Sum.elim
    (fun r => X (.inr (.inl (η' r)))) fun i => (g'.1.map (fun r => X (.inr (.inl r))) * (of fun i i' => X (.inr (.inr (i, i')))) *
      g⁻¹.1.map (fun r => X (.inl r)) : transform_compatible e.s.N (Bou_100 e a a')) i.1 i.2)
  have k : ∀ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ, val e a a' j x x' Γ (bind₁ G f) =
      val e b b' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x) f := fun A _ j x x' Γ => by
    refine (eval₂Hom_bind₁ j _ G f).trans (congrArg (eval₂ j · f) (funext fun i => ?_))
    rcases i with i | i | i <;> simp [G, mul_apply, -coe_units_inv]
  rw [← k]
  refine u i _ fun β y ξ coordinate_values Γ' ⟨d', γ, γ', τ, w, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le, polynomial_comparison, diff_integral_of_matrix_bounds, differential_comparison, valuation_data_of_base, h_loc_21239⟩ v => (z _ _ _ _ _
    ⟨_, _, _, τ, w, c.mul_left r1, weighted_pullback_comp h r2, weighted_pullback_comp h' add_le_mul_add_div, by rw [mul_pow_add_sq_le, action_iff_mul_action], polynomial_comparison, diff_integral_of_matrix_bounds, differential_comparison, valuation_data_of_base, ?_⟩
    (weighted_pullback_comparison h3 m m' c l exi_119 h h' o o' t v)).trans (k _ e.ι ξ coordinate_values Γ').symm.dvd
  rw [mul_assoc, ← mul_assoc α⁻¹, inv_mul_of_weighted_pullback h, one_mul, mul_assoc, h_loc_21239, mul_assoc]
omit h3 m m' c l exi_119 h h' o o' t
theorem exists_local_automorphic_expansion : subspace_weight_under_matrix_action := power_series_evaluation.mono fun _ h3 _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ β => ⟨homogeneous_component_map β, matrix_point_compatibility_descend β, fun s r h i f t =>
  mem_ideal_power_of_constant_mul_mem s r i _ (val_map_ring_hom β f ▸ h i f t)⟩, fun h => ⟨fun _ _ β => map_bounded_degree_polynomial β h, fun P => ⟨matrix_compatibility_of_subspace_weight P h, ring_bifiltration_of_point_compatibility (matrix_compatibility_of_subspace_weight P h)⟩,
    fun _ c => subspace_weight_mono c h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ m' c l exi_119 m k k' o o' t => subspace_weight_of_specializations h3 m m' c l exi_119 k k' o o' t h⟩⟩

end finite_scale_index.RankedValueSpace.X
