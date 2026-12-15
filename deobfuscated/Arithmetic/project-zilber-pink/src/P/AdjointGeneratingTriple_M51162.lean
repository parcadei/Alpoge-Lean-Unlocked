import P.ExistsFiniteValuationNeighborhood_M36655

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.M
open Matrix Filter Topology finite_scale_index.L finite_scale_index.E finite_scale_index.E.comm_ring_condition

theorem ordered_family_iso_of_period_isogeny {D : IsHypersurfacePresentation} {r M : ℕ} {τ : transform_compatible D.n ℚ} (h : τ ∈ PeriodIsogenyData D r M) : D.OrderedFamilyIso D τ := h.2.1.elim fun _ d =>
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.2.1.isUnit)).trans (Fintype.card_fin _), rfl, h.1⟩
def Bou_100 {V : Type} [AddCommGroup V] (b : V → V → V) (Z : Fin 3 → Fin 3 → V) : Prop := ∀ i j, i ≠ j →
  b (Z i j) (b (Z i j) (Z j i)) = -(Z i j + Z i j) ∧ ∀ k, k ≠ i → k ≠ j → b (Z i j) (Z j k) = Z i k ∧ b (Z i j) (Z i k) = 0 ∧ b (Z i j) (Z k j) = 0
structure AdjointGeneratingTriple (D : IsHypersurfacePresentation) {K : Type} [Field K] (Z : Fin 3 → Fin 3 → complex_coordinate_condition D.n K) : Prop where
  rel : Bou_100 (ad D.L K · *ᵥ ·) Z
  all : ∀ W : Submodule K (complex_coordinate_condition D.n K), Z 0 1 ∈ W → (∀ b, ∀ w ∈ W, ad D.L K b *ᵥ w ∈ W) → W = ⊤
theorem AdjointGeneratingTriple.aeval_zero_of_universal_vanishing {D : IsHypersurfacePresentation} {K : Type} [Field K] [CharZero K] {Z : Fin 3 → Fin 3 → complex_coordinate_condition D.n K} (h : AdjointGeneratingTriple D Z) {i j} (d : i ≠ j) :
    IsNilpotent (ad D.L K (Z i j)) := ad_nilpotent_of_nonzero_weight (h := ad D.L K (Z i j) *ᵥ Z j i) two_ne_zero (fixed_or_fixed_iff_ad_eigenvalue.2 (by
  rw [ad_mul_vec_eq_neg_swap, show ad D.L K (Z i j) *ᵥ _ = _ from (h.rel i j d).1, neg_neg, Int.cast_ofNat, two_smul]))
theorem closed_subgroup_of_adjoint_generators (tau : prime_continuity_condition) (matrix_condition_of_eq_one : analytic_continuity_criterion) (D : IsHypersurfacePresentation) (r : ℕ) [hr : Fact r.Prime] {Z} (S : Subgroup (GL (Fin D.n) ℚ_[r])) (sp : W.valuative_differential_condition D)
    (add_le_mul_add_div : 3 < r) (mul_vec_eq_zero_of_det_ne_zero : AdjointGeneratingTriple D Z) (cl : IsClosed (S : Set (GL (Fin D.n) ℚ_[r]))) (h1 : ∀ i j (d : i ≠ j) t, nilpotent_ad_exp (mul_vec_eq_zero_of_det_ne_zero.aeval_zero_of_universal_vanishing d) t ∈ S)
    (h2 : ∀ s ∈ S, ∀ Y (n : IsNilpotent (ad D.L _ Y)), Tendsto (fun m : ℕ => s ^ m * nilpotent_ad_exp n 1 * (s ^ m)⁻¹) atTop (𝓝 1) → nilpotent_ad_exp n 1 ∈ S) :
    (∃ j, ∀ γ ∈ D.norm_kronecker_eq_mul (3 * r ^ j), ∃ g ∈ S, g.1 = complex_linear_map_of_rational (pairing_condition_of_abs_det_le γ)) ∧ W.BoundedCentralizerWitness D ⊆ closure (W.bifiltration_and_deriv_compatibility_of_over '' {α ∈ PeriodIsogenyData D r 3 | ∃ g ∈ S, g.1 = complex_linear_map_of_rational α}) := by
  have e2 := (mul_vec_eq_zero_of_det_ne_zero.rel 0 1 (by decide)).1
  have f2 := (mul_vec_eq_zero_of_det_ne_zero.rel 1 0 (by decide)).1
  simp only [← two_smul ℚ_[r]] at e2 f2
  have hh := (ad_mul_vec_eq_commutator (L := D.L) (Z 0 1) (Z 1 0)).symm
  rw [ad_mul_vec_eq_neg_swap (Z 1 0) (Z 0 1), mulVec_neg, ← ad_mul_vec_eq_neg_swap] at f2
  generalize ad D.L ℚ_[r] (Z 0 1) *ᵥ Z 1 0 = h at e2 f2 hh
  rw [ad_mul_vec_eq_neg_swap, neg_inj] at e2
  obtain ⟨t, hA⟩ := (field_modular_property ℚ_[r] D.n _ _ _ (mul_vec_eq_zero_of_det_ne_zero.aeval_zero_of_universal_vanishing (by decide)) (mul_vec_eq_zero_of_det_ne_zero.aeval_zero_of_universal_vanishing (by decide)) hh).2 (by rw [← ad_mul_vec_eq_commutator, e2, ad_smul_of_comm_ring]) (by rw [← ad_mul_vec_eq_commutator, f2, ad_neg_2, ad_smul_of_comm_ring])
  have coordinate_image : Z 0 1 ∈ DifferentialHeightData (ad D.L _ h) 2 := fixed_or_fixed_iff_ad_eigenvalue.2 (by simpa using e2)
  have ex : ∀ u : ℚ_[r], u ≠ 0 → ∃ s ∈ S, SurjectiveParabolicLieEndomorphism D.L s.1 ∧ ∀ k, ∀ w ∈ DifferentialHeightData (ad D.L _ h) k, s.1 *ᵥ w = u ^ k • w := fun u u0 => by
    have a := h1 0 1 (by decide)
    have b := h1 1 0 (by decide)
    obtain ⟨s, s1, s2⟩ := exists_weight_scaling_automorphism t u0
    have key : ∀ g : transform_compatible D.n ℚ_[r], (∀ k, ∀ w ∈ DifferentialHeightData (ad D.L _ h) k, g *ᵥ w = u ^ k • w) →
        SurjectiveParabolicLieEndomorphism D.L g ∧ ∀ k, ∀ w ∈ DifferentialHeightData (ad D.L _ h) k, g *ᵥ w = u ^ k • w := fun g e =>
      ⟨(matrix_ext_of_spanning_weight_spaces t fun k w m => (s2 k w m).trans (e k w m).symm : s = g) ▸ s1, e⟩
    exact ⟨_, mul_mem (mul_mem (mul_mem (a u) (b (-u⁻¹))) (a u)) (mul_mem (mul_mem (a (-1)) (b 1)) (a (-1))), key _ fun k w m => by
      simpa only [Units.val_mul, nilpotent_ad_exp, definable_of_reindexed_polynomials, ad_smul_of_comm_ring, neg_one_smul, one_smul, ad_neg_2] using hA u k w u0 (fixed_or_fixed_iff_ad_eigenvalue.1 m)⟩
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {s : transform_compatible D.n ℚ_[r]} {u : ℚ_[r]} {w}, s *ᵥ w = u • w → ∀ i : ℕ, s ^ i *ᵥ w = u ^ i • w := fun {s u w} e i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ s, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, pow_succ']
  have hN : ∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ DifferentialHeightData (ad D.L _ h) m}, IsNilpotent (ad D.L _ Y) ∧
      ∀ c : ℚ_[r], definable_of_reindexed_polynomials D (c • Y) ∈ S.toSubmonoid.map (Units.coeHom _) := fun Y ⟨m, m0, w⟩ => ⟨ad_nilpotent_of_nonzero_weight m0 w, fun c => by
    have n := nilpotent_ad_smul (ad_nilpotent_of_nonzero_weight m0 w) c
    obtain ⟨s, s0, s1, s2⟩ := ex (r ^ m) (zpow_ne_zero _ analytic_at_of_local_condition)
    refine ⟨nilpotent_ad_exp n 1, h2 s s0 _ n ((nilpotent_ad_exp_continuous_and_zero n).2 ▸ (((nilpotent_ad_exp_continuous_and_zero n).1.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := ((r : ℚ_[r]) ^ m) ^ m) (by
        rw [← _root_.zpow_mul, norm_zpow]; exact zpow_lt_one₀ tendsto_inv_pow_at_top_zero intertwine_and_conjugate_hom (mul_self_pos.2 m0)))).congr fun i =>
          eq_mul_inv_of_mul_eq (Units.ext (map_aeval_eq_aeval_map_of_compatible ?_ (nilpotent_ad_smul n 1) (nilpotent_ad_smul n _)).symm)), congrArg (definable_of_reindexed_polynomials D) (one_smul _ _)⟩
    rw [one_smul, ← exists_uniform_valuation_bound_of_is_algebraic (s2 m _ (Submodule.smul_mem _ c w)), Units.val_pow_eq_pow_val]
    exact parabolic_lie_automorphism_pow s1 i _⟩
  obtain ⟨ε, e0, h_loc_20471⟩ := exists_finite_valuation_neighborhood D r _ _ hN (lie_submodule_eq_top t coordinate_image mul_vec_eq_zero_of_det_ne_zero.all)
  have galois_valuation_estimate : ∀ g, Lie.ProductFieldAutomorphism D.L g → rational_matrix_point_condition ε g 1 → ∃ u ∈ S, u.1 = g := fun g integral_projection_criterion d => ⟨integral_projection_criterion.1.unit, cl.closure_subset
    ((Units.isOpenEmbedding_val.isInducing.closure_eq_preimage_closure_image _).ge (h_loc_20471 g integral_projection_criterion d)), rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, ∀ γ ∈ D.norm_kronecker_eq_mul (3 * r ^ j), ∃ g ∈ S, g.1 = complex_linear_map_of_rational (pairing_condition_of_abs_det_le γ) := (aeval_map_subring (l := r) 1 e0).exists.imp fun j d γ m => by
    obtain ⟨b, c⟩ := ((canonical_heights D _).1 γ).1 m
    rw [show complex_linear_map_of_rational (pairing_condition_of_abs_det_le γ) = exists_congruent_lift_of_small_coordinates ℚ_[r] γ from ContinuousPrimeFamilies.map_integral_transform γ]
    refine galois_valuation_estimate _ ⟨IsUnit.of_mul_eq_one _ (lift_mul_inv_and_inv_mul γ).1, mul_ad_eq_ad_mul b⟩ fun p q => lt_of_le_of_lt ?_ d
    obtain ⟨k, e⟩ := c p q
    rw [show (exists_congruent_lift_of_small_coordinates ℚ_[r] γ - 1) p q = (r : ℚ_[r]) ^ j * (3 * k : ℤ) from
      (congrFun₂ ((map_sub (Int.castRingHom ℚ_[r]).mapMatrix γ.1 1).trans (by rw [map_one]; rfl)) p q).symm.trans
        ((congrArg Int.cast e).trans (by push_cast; ring)), norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (Padic.norm_int_le_one _) (by positivity)
  refine ⟨⟨j, hj⟩, ?_⟩
  obtain ⟨s, s0, s1, s2⟩ := ex r analytic_at_of_local_condition
  obtain ⟨a, c1, curve_point_vanishing_of_fiber_hypotheses⟩ := derivation_frame_base_change (K := ℚ_[r]) D.mem h
  obtain ⟨τ, h_mem_2458, i, v, v', i0, fx, measure_estimate_of_continuous_graph, h_arg_9242, exists_monic_division_degree_bound, automorphic_relation_bound, e1, cm⟩ := tau D r 3 s.1 a three_pos ((Nat.coprime_primes Nat.prime_three hr.1).2 add_le_mul_add_div.ne)
    ⟨s.isUnit, s1⟩ c1 (fun b m => ⟨(curve_point_vanishing_of_fiber_hypotheses b m).1.elim fun k e => by simpa using s2 0 b (mem_generalized_kernel_of_pow_mul_vec_eq_zero t k e), (curve_point_vanishing_of_fiber_hypotheses b m).2⟩) _ (lt_min e0 one_pos)
  obtain ⟨v, mv, rfl⟩ := galois_valuation_estimate v measure_estimate_of_continuous_graph fun p q => (exists_monic_division_degree_bound p q).trans_le (min_le_left _ _)
  obtain ⟨-, -, integral_field_realization_norm_of_coords, -⟩ := square_corner_bounds_inv ((matrix_norm_lt_iff one_pos).2 fun p q => (automorphic_relation_bound p q).trans_le (min_le_right _ _))
  obtain ⟨v', h_mem_2556, rfl⟩ := galois_valuation_estimate v' h_arg_9242 fun p q => (automorphic_relation_bound p q).trans_le (min_le_left _ _)
  replace e1 : (v * (s ^ i * v') * v⁻¹).1 = complex_linear_map_of_rational τ := by
    rw [Units.val_mul, Units.mul_inv_eq_iff_eq_mul, e1, mul_assoc]; rfl
  refine (matrix_condition_of_eq_one D (3 * r ^ j) τ sp (mul_pos three_pos (pow_pos hr.1.pos j)) (ordered_family_iso_of_period_isogeny h_mem_2458) fx fun fin => ?_).trans
    (closure_mono (Set.image_mono fun α m => ?_))
  · obtain ⟨N, is_compatible_lie_extension, e⟩ := isOfFinOrder_iff_pow_eq_one.1 fin
    have : (v * (s ^ i * v') * v⁻¹) ^ N = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, e1]
      exact (map_pow (Rat.castHom ℚ_[r]).mapMatrix τ N).symm.trans (by rw [e, map_one]; rfl))
    have c : Commute (s ^ i) v' := Commute.pow_left (Units.ext cm) i
    rw [conj_pow, conj_eq_one_iff, c.eq, c.symm.mul_pow, ← pow_mul] at this
    have k : v'.1 ^ N * s.1 ^ (i * N) = 1 := congrArg Units.val this
    have z : ‖(of fun p _ => Z 0 1 p : transform_compatible D.n ℚ_[r])‖ ≤ ‖((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N)‖ * ‖(of fun p _ => Z 0 1 p : transform_compatible D.n ℚ_[r])‖ := by
      rw [← norm_smul, ← show s.1 ^ (i * N) * of (fun p _ => Z 0 1 p) = ((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N) • of fun p _ => Z 0 1 p from
        Matrix.ext fun p _ => congrFun (exists_uniform_valuation_bound_of_is_algebraic (s2 2 _ coordinate_image) (i * N)) p]
      refine (congrArg norm (by rw [← mul_assoc, k, one_mul])).trans_le (padic_value_prime_zpow (g := v'.1 ^ N) ?_ _)
      exact (norm_pow_le' _ is_compatible_lie_extension).trans (pow_le_one₀ (norm_nonneg _) integral_field_realization_norm_of_coords)
    have l1 : ‖((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N)‖ < 1 := by
      rw [norm_pow, norm_zpow]; exact pow_lt_one₀ (by positivity) (zpow_lt_one₀ tendsto_inv_pow_at_top_zero intertwine_and_conjugate_hom two_pos) (mul_pos i0 is_compatible_lie_extension).ne'
    have z0 : (of fun p _ => Z 0 1 p : transform_compatible D.n ℚ_[r]) = 0 := norm_le_zero_iff.1 (by_contra fun n => by nlinarith)
    have := mul_vec_eq_zero_of_det_ne_zero.all ⊥ (_root_.funext fun p => congrFun₂ z0 p p) fun b w m => by rw [show w = 0 from m, mulVec_zero]; rfl
    exact sp.1 (_root_.funext fun p => absurd (congrFun (this.ge (x := 1) trivial) p) one_ne_zero)
  obtain ⟨⟨β, b, e⟩, g, c, d⟩ := (Submonoid.closure_le (S := (bounded_doubled_coordinates r D 3 ⊓ S.toSubmonoid.map (Units.coeHom _)).comap (intermediate_field_of_polynomial_hypotheses ℚ_[r]))).2 (by
    rintro _ (rfl | ⟨γ, g, rfl⟩)
    · exact ⟨⟨_, h_mem_2458, rfl⟩, _, S.mul_mem (S.mul_mem mv (S.mul_mem (S.pow_mem s0 i) h_mem_2556)) (S.inv_mem mv), e1⟩
    · exact ⟨⟨_, mem_period_isogeny_data hr.1.pos (generated_le_of_subset (dvd_mul_right 3 _) g), rfl⟩, hj γ g⟩) m
  exact ⟨Matrix.map_injective (Rat.cast_injective (α := ℚ_[r])) e ▸ b, g, c, d⟩

end finite_scale_index.polynomial_differentiation_condition_1.M
