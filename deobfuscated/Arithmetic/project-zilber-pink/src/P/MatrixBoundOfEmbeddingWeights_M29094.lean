import P.ExistsFiniteFiberOffExceptionalSet_M30047
import P.NormKroneckerEqMul_M86732

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.RationalBoxApproximation
section
open Matrix Complex finite_scale_index finite_scale_index.L Set Module
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data SeparatingFormFamily)
open SiegelGeometry.F (exists_nsmul_mem_lattice_span)
theorem mem_rational_span_iff_1 {ι R : Type} [Fintype ι] [Field R] [CharZero R] {U : Submodule ℚ (ι → ℚ)} {y : ι → R} :
    y ∈ is_admissible_matrix.rational_span R (U : Set (ι → ℚ)) ↔ ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  unfold is_admissible_matrix.rational_span
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ U) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
        (congrArg φ (Rat.smul_one_eq_cast R _)))).mp (U.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_zero)).mpr U.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_add _ _)).mpr (U.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft ℚ c)
  · classical
    have b := Basis.ofVectorSpace ℚ R
    rw [show y = ∑ k ∈ Finset.univ.biUnion fun i => (b.repr (y i)).support, b k • fun i => (b.repr (y i) k : R) from
      funext fun i => (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
          (by simp [Rat.smul_def, mul_comm]))]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩)
variable {n : ℕ} {D : ApproximateRootTranslations n} {μ₀ a x : complex_coordinate_condition n ℂ} {Γ : Subgroup (matrix_transformation_group n)} {γ : matrix_transformation_group n} {G : Submodule ℚ (Fin n ⊕ Fin n → ℚ)}
theorem countable_ad_cube_eq_neg_ad : Countable (Submodule ℚ (Fin n ⊕ Fin n → ℚ)) := Function.Surjective.countable
  (f := fun s : Finset (Fin n ⊕ Fin n → ℚ) => Submodule.span ℚ (s : Set (Fin n ⊕ Fin n → ℚ))) fun U => IsNoetherian.noetherian U
theorem exists_comparison_family_of_quotient_relation (u : x ∈ prime_quotient_substitution_relations D μ₀) :
    ∃ G, FiniteComparisonData D G ∧ x ∈ exi_113 D μ₀ a G ∧ ∀ G', FiniteComparisonData D G' → x ∈ exi_113 D μ₀ a G' → exi_113 D μ₀ a G ⊆ exi_113 D μ₀ a G' :=
  ⟨sInf {G | FiniteComparisonData D G ∧ x ∈ exi_113 D μ₀ a G}, ⟨fun y v z w => Submodule.mem_sInf.2 fun _ h => h.1.1 y (sInf_le h v) z (sInf_le h w),
    fun s m => ⟨Submodule.mem_sInf.2 fun _ h => (h.1.2 s m).1, Submodule.mem_sInf.2 fun _ h => (h.1.2 s m).2⟩⟩,
    ⟨u, mem_rational_span_iff_1.2 fun φ => Submodule.mem_sInf.2 fun _ h => mem_rational_span_iff_1.1 h.2.2 φ⟩,
    fun G' t m _ h => ⟨h.1, mem_rational_span_iff_1.2 fun φ => Submodule.mem_sInf.1 (mem_rational_span_iff_1.1 h.2 φ) G' ⟨t, m⟩⟩⟩
theorem finite_fiber_map_congr (h : InvariantTensorStabilizer D μ₀ γ⁻¹) (u : FiniteComparisonData D G) : ∃ G', FiniteComparisonData D G' ∧ ac γ '' exi_113 D μ₀ a G = exi_113 D μ₀ a G' := by
  let L := (fromBlocks (1 : transform_compatible n ℚ) 0 0 (exists_congruent_lift_of_small_coordinates ℚ γ⁻¹)).mulVecLin
  have e : ∀ y, L y = Sum.elim (y ∘ .inl) (exists_congruent_lift_of_small_coordinates ℚ γ⁻¹ *ᵥ y ∘ .inr) := fun y => by simp [L, fromBlocks_mulVec]
  have k : ∀ μ, μ ∈ exi_113 D μ₀ a (G.comap L) ↔ ac γ⁻¹ μ ∈ exi_113 D μ₀ a G := fun μ =>
    and_congr ⟨h.pow_mul_mem_of_span_mul_le, fun v => ac_inv_ac_cancel γ⁻¹ μ ▸ h.mem' v⟩ (mem_rational_span_iff_1.trans (.trans (forall_congr' fun φ => iff_of_eq (congrArg (· ∈ G)
      ((e _).trans (funext fun o => by
        cases o <;> simp [ac, mulVec, dotProduct, ← zsmul_eq_mul])))) mem_rational_span_iff_1.symm))
  refine ⟨G.comap L, ⟨fun y v z w => ?_, fun s m => ⟨?_, ?_⟩⟩, Subset.antisymm (forall_mem_image.2 fun μ m =>
    (k _).2 ((ac_inv_ac_cancel γ μ).symm ▸ m)) fun μ m => ⟨_, (k μ).1 m, ac_inv_ac_cancel γ⁻¹ μ⟩⟩ <;> rw [Submodule.mem_comap, e]
  · simpa only [e, Sum.elim_comp_inl, Sum.elim_comp_inr, (h.rational_matrix_bound_base ℚ).exists_integral_commutator_expansion] using u.1 _ v _ w
  · exact (congrArg (Sum.elim s · ∈ G) (mulVec_zero _)).mpr (u.2 s m).1
  · exact (congrArg (Sum.elim (fun _ => 0) · ∈ G) (funext fun i => Rat.cast_injective (α := ℂ) (congrFun
      ((coordinate_map_equivariant s).symm.trans (h.exists_base_coordinates_of_galois_stable_line (mem_invariant_space_of_span (Submodule.subset_span ⟨s, m, rfl⟩)))) i))).mpr (u.2 s m).2
variable (aut : zilber_pink_height_bound_13) (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) (p : μ₀ ∈ homogeneous_system_of_integral_extension D)
include aut p
theorem translation_domain_of_finite_comparison (u : FiniteComparisonData D G) : translation_domain_condition D (exi_113 D μ₀ a G) := fun s c x m => ⟨((aut _ D μ₀ p).2.1 x m.1).1 s (mem_invariant_space_of_span c), by
  let j := (fromRows (0 : transform_compatible n ℂ) (1 : transform_compatible n ℂ)).mulVecLin
  have e : ∀ y, j y = Sum.elim (0 : complex_coordinate_condition n ℂ) y := fun y => by simp [j, fromRows_mulVec]
  rw [show Sum.elim a ((1 + ad D.L ℂ s) *ᵥ x) = Sum.elim a x + j (ad D.L ℂ s *ᵥ x) by
    rw [e, add_mulVec, one_mulVec]; ext o; cases o <;> simp]
  refine add_mem m.2 ((Submodule.span_le (p := Submodule.comap (j ∘ₗ toLin' (ad D.L ℂ s) ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr)
    (is_admissible_matrix.rational_span ℂ (G : Set (Fin n ⊕ Fin n → ℚ))))).2 ?_ m.2 :)
  rintro _ ⟨y, b, rfl⟩
  refine ((Submodule.span_le (p := Submodule.comap (j ∘ₗ (mulVecBilin ℂ ℂ).flip (derivation_valuation_bound_mono ℂ (y ∘ .inr)) ∘ₗ matrix_to_derivation_polynomial D.L ℂ)
    (is_admissible_matrix.rational_span ℂ (G : Set (Fin n ⊕ Fin n → ℚ))))).2 ?_ c :)
  rintro _ ⟨z, d, rfl⟩
  refine Submodule.subset_span ⟨_, u.1 _ (u.2 z d).2 y b, (((congrArg j (ad_mul_vec_base_change z _)).trans (e _)).trans (funext fun o => ?_)).symm⟩
  cases o
  · exact ((congrArg (fun A => ((A *ᵥ _) _ : ℚ) : transform_compatible n ℚ → ℂ) ad_zero_2).trans (by simp)).symm
  · rfl⟩
theorem exceptional_fiber_mem_lattice_span {S} : complex_point_condition D μ₀ Γ a S ↔ ∃ G, FiniteComparisonData D G ∧ (exi_113 D μ₀ a G).Nonempty ∧ S = exists_nsmul_mem_lattice_span ac Γ (exi_113 D μ₀ a G) :=
  exists_congr fun _ => and_assoc.symm.trans (and_congr_right fun u => by
    rw [← orbit_field_eq_lattice_span (translation_domain_of_finite_comparison aut p u)]
    exact and_congr_left fun e => e ▸ ⟨fun ⟨_, x, m, _⟩ => ⟨x, m⟩, fun ⟨x, m⟩ => ⟨x, x, m, eqv_refl x⟩⟩)
include zero_free_polydisc_iff_ring_bifiltration
theorem arithmetic_matrix_domain_of_action (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (power_growth_estimate_of_le_pow : SiegelGeometry.F.complex_binary_matrix) (le_pow_of_exponent_le : SiegelGeometry.F.zilber_pink_height_bound_8) {a₁ : complex_coordinate_condition n ℂ}
    (sp : ∀ Λ S, is_arithmetic_subgroup D μ₀ Λ → complex_point_condition D μ₀ Λ a₁ S → SiegelGeometry.F.matrix_domain_condition (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Λ) S) {Γ₀ N} (a₀ : is_arithmetic_subgroup D μ₀ Γ₀) (a : is_arithmetic_subgroup D μ₀ Γ)
    (n0 : SiegelGeometry.F.NoetherianHeightHypotheses (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ₀)) (symmetric_shear_conjugation : differential_continuity_condition.ControlledDifferentialFactorization.GeneralPosition_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ₀))
    (o : SiegelGeometry.F.witt_lift_matrix_differential_condition (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ₀) (complex_point_condition D μ₀ Γ₀ a₁))
    (d : IsGreatest (SiegelGeometry.F.exists_convex_interpolation_data (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ₀) (prime_quotient_substitution_relations D μ₀)) N) :
    is_admissible_matrix.SmallParameterValuation (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) (complex_point_condition D μ₀ Γ a₁) (Eqv D Γ) N := by
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a a₀
  have c := exists_ring_model_of_galois_rat_func aut zero_free_polydisc_iff_ring_bifiltration p a₀ b (l.trans inf_le_right) nm
  have c' := exists_ring_model_of_galois_rat_func aut zero_free_polydisc_iff_ring_bifiltration p a b (l.trans inf_le_left) nm
  have no := c.algebra_tower_comparison n0.wf n0.bdd
  have mv : ∀ {G}, is_arithmetic_subgroup D μ₀ G → ∀ S, complex_point_condition D μ₀ Λ a₁ S → ∀ γ ∈ (⊤ : Subgroup G), complex_point_condition D μ₀ Λ a₁ (ac γ.1 '' S) := fun g S h γ _ => by
    obtain ⟨U, u, t, rfl⟩ := (exceptional_fiber_mem_lattice_span aut p).1 h
    obtain ⟨U', u', e⟩ := finite_fiber_map_congr (a := a₁) (g.1 _ γ⁻¹.2) u
    refine (exceptional_fiber_mem_lattice_span aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨δ, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ (g.1 _ γ.2) δ v, _, ⟨x, m, rfl⟩, by rw [action_mul, ac_inv_ac_cancel, action_mul]⟩
    · rintro _ ⟨δ, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (g.1 _ γ⁻¹.2) δ v, x, m, rfl⟩, by simp only [← action_mul]; simp [mul_assoc]⟩
  have up : ∀ {G}, Λ ≤ G → ∀ S', complex_point_condition D μ₀ G a₁ S' ↔ ∃ S, complex_point_condition D μ₀ Λ a₁ S ∧ S' = exists_nsmul_mem_lattice_span (fun γ : G => ac γ.1) ⊤ S := fun l S' => by
    simp only [exceptional_fiber_mem_lattice_span aut p, subgroup_image_eq_orbit]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (top_saturation_saturation l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t, by
      rw [e', e, top_saturation_saturation l]⟩⟩
  have := countable_ad_cube_eq_neg_ad (n := n)
  have mul_vec_eq_zero_of_det_ne_zero := differential_continuity_condition.ControlledDifferentialFactorization.exists_local_analytic_factorization (c.gen n1 no symmetric_shear_conjugation) ((countable_range fun U => is_admissible_matrix.exists_bounded_galois_extension (Eqv D Λ) (exi_113 D μ₀ a₁ U)).mono
      fun _ h => h.imp fun _ e => e.2.2.2.symm) (fun S => sp Λ S b) fun x u => by
    obtain ⟨U₀, u₀, m, lt⟩ := exists_comparison_family_of_quotient_relation (a := a₁) u
    refine ⟨_, ⟨(exceptional_fiber_mem_lattice_span aut p).2 ⟨U₀, u₀, ⟨x, m⟩, rfl⟩, subset_lattice_saturation m⟩, fun S ⟨h, v⟩ => ?_⟩
    obtain ⟨U, a, -, rfl⟩ := (exceptional_fiber_mem_lattice_span aut p).1 h
    obtain ⟨γ, v, y, t, e⟩ := v
    rintro _ ⟨δ, v', z, t', rfl⟩
    obtain ⟨U', a', e'⟩ := finite_fiber_map_congr (a := a₁) (b.1 _ (inv_mem v)) a
    obtain ⟨z, w, rfl⟩ := e'.ge (lt U' a' (e'.le ⟨y, t, e.symm⟩) t')
    exact ⟨δ * γ, mul_mem v' v, z, w, (action_mul _ _ z).symm⟩
  obtain ⟨bracket_quadratic_form_le, -, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound⟩ := le_pow_of_exponent_le _ _ (fun γ : Γ => ac γ.1) ⊤ _ _ _ _ (complex_point_condition D μ₀ Γ a₁) no c'.act c'.definable_of_prime_presentations c'.cl (mv a)
    (up (l.trans inf_le_left)) mul_vec_eq_zero_of_det_ne_zero
  have op := normal_level_polynomial_bound (c.opt n1 no (mv a₀) (up (l.trans inf_le_right)) mul_vec_eq_zero_of_det_ne_zero o)
  have hl := fun W h => (((zero_free_polydisc_iff_ring_bifiltration _ D μ₀ p Γ a).1 W).1 h).2
  have k : ∀ {x Y}, SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) Y → x ∈ Y → is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) {x} ⊆ Y := fun c h q ⟨t, y, e⟩ =>
    (hl _ c).le ⟨t, y ▸ h, e⟩
  rw [differential_continuity_condition.ControlledDifferentialFactorization.interpolation_data_congr c.cl n1 no c.act c.definable_of_prime_presentations (differential_continuity_condition.ControlledDifferentialFactorization.orbit_subset_of_invariant c.act subset_rfl), ← eva_104] at d
  refine ⟨⟨fun x u => ⟨saturation_of_divisor_data.2 ⟨k ⟨∅, empty_subset _, by simp⟩ u, fun y v z => ?_⟩, ⟨_, x, rfl, map_sub_sum_zsmul (one_mem _) x⟩, fun Y Z y z h =>
    (h ⟨x, rfl, eqv_refl x⟩).imp (k y) (k z)⟩, hl, definable_exists_finite_coefficient_data.1, d, definable_exists_finite_coefficient_data.2⟩, op, power_growth_estimate_of_le_pow _ _ _ _ bracket_quadratic_form_le definable_exists_finite_coefficient_data op⟩
  obtain ⟨F, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := (zero_free_polydisc_iff_ring_bifiltration _ D μ₀ p Γ a).2 y v {x} (singleton_subset_iff.2 u) (finite_singleton x) z
  exact ⟨F, f1, f2, fun t m => (k ⟨{F}, singleton_subset_iff.2 f1, rfl⟩ ⟨u, fun _ e => e ▸ map_ring_bifiltration_exp_mul_exp x rfl⟩ m).2 F rfl⟩

end
open Matrix finite_scale_index Set is_admissible_matrix.subfield_descent
open PeriodDomainRepresentation hiding up
open SiegelGeometry.F (exists_valuation_comparison_family)
theorem matrix_bound_of_embedding_weights (A : EmbeddingWeightHypotheses) (lv : F.CanonicalHeights_1) (pd : fib_100.matrix_function_bound) : lie_matrix_submodule_condition := by
  rintro height_bound_of_valuation_bounds l1 wei_121 emb h_loc_9589 aut zero_free_polydisc_iff_ring_bifiltration grp analytic_estimate_of_local_identity homogeneous_pullback_vanishing ta total_degree_aeval_le_sq transfer_local_bound_1 tendsto_coeff_sum_smul mod alg ⟨S, zp⟩ n D μ₀ Γ p a a₁ ha
  obtain ⟨n1, power_growth_estimate_of_le_pow, le_pow_of_exponent_le, exists_bounded_integer_kernel_generators, tr, mu⟩ : SiegelGeometry.F.exists_symplectic_action_with_shift ∧ SiegelGeometry.F.complex_binary_matrix ∧ SiegelGeometry.F.zilber_pink_height_bound_8 ∧ SiegelGeometry.F.zilber_pink_height_conjecture ∧ is_admissible_matrix.analytic_derivative_condition_23 ∧ is_admissible_matrix.matrix_submodule_hypothesis :=
    ⟨A.G.f.symplectic_shift, A.G.f.integral_extension_condition_13, A.G.f.group_condition_1, A.G.f.siegel_finiteness, A.k.analytic_differential_condition_74, A.b.admissible_submodule_condition_1⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := norm_kronecker_eq_mul (norm_kronecker_eq_mul (norm_kronecker_eq_mul (wei_121 g) (grp n D μ₀ p g r B 𝔲 e)) (norm_kronecker_eq_mul (analytic_estimate_of_local_identity g) (homogeneous_pullback_vanishing g)))
    (norm_kronecker_eq_mul (norm_kronecker_eq_mul (mod g) (norm_kronecker_eq_mul (alg g) (zp g))) (mu g))
  have ad_cube_apply_eq_ad_apply := dvd_mul_right 3 M
  obtain ⟨⟨⟨wei_121, Γ₀, gp⟩, analytic_estimate_of_local_identity, homogeneous_pullback_vanishing⟩, ⟨mod, alg, zp⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.auxiliary_polynomial_substitution_1.1
  have bs := ((S.C B.D).base _ (mul_pos three_pos M0) ad_cube_apply_eq_ad_apply).1
  have gen := (wei_121 r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ bs).2
  replace analytic_estimate_of_local_identity := analytic_estimate_of_local_identity r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ bs n D μ₀ e Γ₀ p gp
  replace homogeneous_pullback_vanishing := homogeneous_pullback_vanishing r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ bs n D μ₀ e Γ₀ p gp
  obtain ⟨⟨𝒯, dyadic_quadratic_valuation_bound⟩, par⟩ := mod r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ bs
  replace alg := alg r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ bs
  replace zp := zp r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B
  beta_reduce at analytic_estimate_of_local_identity homogeneous_pullback_vanishing alg zp
  generalize exists_generators_with_coordinate_ratios 𝒟.θ ((S.C B.D).θ (3 * M)) = θ at gen analytic_estimate_of_local_identity homogeneous_pullback_vanishing dyadic_quadratic_valuation_bound par alg zp
  clear wei_121 mod mu bs h
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := l1 g r B
  replace l1 := l1 𝔲 e.auxiliary_polynomial_substitution_1.1
  obtain ⟨d1, d2, d3, -⟩ := h_loc_9589 n D μ₀ p g r B 𝔲 e
  have no := (exists_bounded_integer_kernel_generators _ _ _ _ _ dyadic_quadratic_valuation_bound).1
  have m : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have valuation_bound_polynomial_eval : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, SiegelGeometry.HomogeneousEliminationData (θ (e.σ μ)) (θ (e.σ μ')) ↔ Eqv D Γ₀ μ μ' := fun μ u μ' v =>
    (par _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).2
  have total_degree_X_and_coeff_le_one : ∀ 𝓕, SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) 𝓕 (prime_quotient_substitution_relations D μ₀) := fun _ => ⟨∅, empty_subset _, by simp⟩
  have hl := fun W h => (((zero_free_polydisc_iff_ring_bifiltration _ D μ₀ p Γ₀ gp.1).1 W).1 h).2
  have cl : ∀ W, SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (exists_valuation_comparison_family fun μ => θ (e.σ μ)) W → SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ₀) W := fun W c =>
    ((zero_free_polydisc_iff_ring_bifiltration _ D μ₀ p Γ₀ gp.1).1 W).2 ⟨analytic_estimate_of_local_identity W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := (hl _ (total_degree_X_and_coeff_le_one _)).le ⟨x, combine_coordinate_families c u, q⟩
      (mem_of_closed_of_elimination c (combine_coordinate_families c u) v ((valuation_bound_polynomial_eval _ (combine_coordinate_families c u) _ v).2 q)).2 u) fun x u => ⟨x, u, eqv_refl x⟩⟩
  have ul : ∀ {W Z}, W ⊆ prime_quotient_substitution_relations D μ₀ → SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → up (B.X r) θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (mem_of_closed_of_elimination c (m x (s u)) t q).2 (h x u)
  have lattice_span_locus_mono : ∀ {W W'}, W ⊆ W' → up (B.X r) θ e.σ W ⊆ up (B.X r) θ e.σ W' := fun s T ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩
  obtain ⟨E₂, e₂, pr⟩ := pd B.E B.E
  obtain ⟨subgroup_image_eq_orbit, zp⟩ := zp _ (m a₁ ha)
  have uo : ∀ W ⊆ prime_quotient_substitution_relations D μ₀, SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family θ) (mem_of_iterate_smul_relation (3 * M) (e.σ '' W)) → up (B.X r) θ e.σ W = mem_of_iterate_smul_relation (3 * M) (e.σ '' W) := fun W s c =>
    Subset.antisymm (ul s c fun x t => mem_orbit_closure_of_mem ⟨x, t, rfl⟩) fun T t => by
      obtain ⟨γ, b, δ, b', _, ⟨x, y, rfl⟩, q⟩ := id t
      exact ⟨combine_coordinate_families c t, x, y, (par _ (m x (s y)) _ (combine_coordinate_families c t)).2 ⟨γ, b, δ, b', _, ((exists_square_decomposition_of_quartic _ _).2 (l1 _ (m x (s y))).2.1).1, q⟩⟩
  have sU : ∀ U, FiniteComparisonData D U → (exi_113 D μ₀ a₁ U).Nonempty → DifferentialValuationCut (3 * M) 𝔲 (e.σ a₁) (up (B.X r) θ e.σ (exi_113 D μ₀ a₁ U)) := fun U u v => by
    obtain ⟨𝔥, G, shifted_commutator_sandwich_eq_zero, mul_106⟩ := (total_degree_aeval_le_sq n D μ₀ p g r B 𝔲 e a₁ ha E₂ e₂ pr).1 U u v
    have : DifferentialValuationCut (3 * M) 𝔲 (e.σ a₁) (mem_of_iterate_smul_relation (3 * M) (e.σ '' exi_113 D μ₀ a₁ U)) :=
      ⟨E₂, e₂, 𝔥, G, pr, (v.image _).mono fun _ => mem_orbit_closure_of_mem, shifted_commutator_sandwich_eq_zero, by rw [mul_106]⟩
    rwa [uo _ (fun _ x => x.1) (subgroup_image_eq_orbit.1 _ this).1]
  have exi_145 : ∀ Z, DifferentialValuationCut (3 * M) 𝔲 (e.σ a₁) Z → ∀ x ∈ prime_quotient_substitution_relations D μ₀, e.σ x ∈ Z → ∃ U, FiniteComparisonData D U ∧ x ∈ exi_113 D μ₀ a₁ U ∧ ∀ y ∈ exi_113 D μ₀ a₁ U, e.σ y ∈ Z := by
    intro Z s x u v
    have c := combine_coordinate_families (subgroup_image_eq_orbit.1 _ s).1
    obtain ⟨E', e', 𝔥, G, integral_realization, -, k, rfl⟩ := s
    obtain ⟨γ, b, δ, b', z, t, q⟩ := v
    have i := is_admissible_matrix.germ_computable_of_mem A.l b
    have i' := is_admissible_matrix.admissible_inv A.l i
    obtain ⟨h_arg_9587, G', k', w⟩ := ta g r B 𝔲 E' e' 𝔥 G γ δ (generated_le_of_subset lv _ ad_cube_apply_eq_ad_apply b') integral_realization i k
    have x' : LieFactorIsomorphism B B e' h_arg_9587 G' (e.σ a₁) (e.σ x) := q ▸ (w _ z (c (mem_orbit_closure_of_mem t))).1 t
    obtain ⟨U, u', f⟩ := (total_degree_aeval_le_sq n D μ₀ p g r B 𝔲 e a₁ ha E' e' integral_realization).2 h_arg_9587 G' k' x u x'
    refine ⟨U, u', f.ge ⟨u, x'⟩, fun y h => ?_⟩
    obtain ⟨_, -, -, mm, -⟩ := (height_bound_of_valuation_bounds g r B).1 _ i' _ (generated_le_of_subset lv _ ad_cube_apply_eq_ad_apply (inv_mem b'))
    have bilinear_operation_bound : aeval_preserves_congruence γ δ (aeval_preserves_congruence γ⁻¹ δ⁻¹ (e.σ y)) = e.σ y := by simpa using exists_monomial_phase_transform A i' δ⁻¹ (m y h.1)
    exact ⟨γ, b, δ, b', _, (w _ _ (mm _ (m y h.1)).1).2 (bilinear_operation_bound.symm ▸ (f.le h).2), bilinear_operation_bound.symm⟩
  have sum_vanishes_iff_on_uniqueness_sets : exists_uniform_specialization_bounds D μ₀ ⊤ = prime_quotient_substitution_relations D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => finite_scale_index.L.mem_rat_span_iff_forall_linear.2 fun _ => trivial
  have exists_uniform_fixed_space_bounds : exi_113 D μ₀ a₁ ⊤ = prime_quotient_substitution_relations D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => mem_rational_span_iff_1.2 fun _ => trivial
  have h_loc_15320 : FiniteComparisonData D ⊤ := ⟨fun _ _ _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩⟩
  have m0 : μ₀ ∈ exists_uniform_specialization_bounds D μ₀ ⊤ := sum_vanishes_iff_on_uniqueness_sets.ge (mem_connectedComponentIn p)
  have sY := exists_uniform_fixed_space_bounds ▸ sU ⊤ h_loc_15320 ⟨_, exists_uniform_fixed_space_bounds.ge ha⟩
  have exists_nonzero_specialization_factor := fun Λ Z b h => transfer_local_bound_1 _ D μ₀ p Λ Z b ((tendsto_coeff_sum_smul _ D μ₀ p Λ a₁ ha).1 Z h)
  have unit_of_sub_mem_nonunits := fun {W} c => closed_lift_of_closed (subgroup_image_eq_orbit.1 _ sY).1 (homogeneous_pullback_vanishing W c)
  have mu := fun {W} c {x} => map_mem_up_iff m (homogeneous_pullback_vanishing W c) (p := x)
  have dyadic_weighted_fiber_estimate : ∀ W, SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ₀) W → {x ∈ prime_quotient_substitution_relations D μ₀ | e.σ x ∈ up (B.X r) θ e.σ W} = W := fun W c =>
    Set.ext fun x => ⟨fun h => (mu c h.1).1 h.2, fun h => ⟨combine_coordinate_families c h, (mu c (combine_coordinate_families c h)).2 h⟩⟩
  have := countable_ad_cube_eq_neg_ad (n := n)
  obtain ⟨bracket_quadratic_form_le, -, eva_104, definable_exists_finite_coefficient_data⟩ := tr _ _ _ (filtered_piece_le_homogeneous_image D μ₀ Γ₀) (complex_point_condition D μ₀ Γ₀ a₁) _ _ _ (up (B.X r) θ e.σ) no subgroup_image_eq_orbit
    ⟨⊤, h_loc_15320.1, h_loc_15320.2, ⟨_, ha⟩, ((congrArg _ exists_uniform_fixed_space_bounds).trans (hl _ (total_degree_X_and_coeff_le_one _))).symm⟩
    (fun W W₁ => by ext T; simp only [is_admissible_matrix.subfield_descent.up, mem_union, mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [is_admissible_matrix.subfield_descent.up]) ⟨fun W c => ⟨unit_of_sub_mem_nonunits c, lattice_span_locus_mono (combine_coordinate_families c)⟩, fun W c W₁ c₁ e => by rw [← dyadic_weighted_fiber_estimate W c, e, dyadic_weighted_fiber_estimate W₁ c₁],
      fun W' c => ⟨_, cl _ (exists_prime_le_of_derivative_det_not_mem m c.1), up_preimage_eq m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := cl _ (exists_prime_le_of_derivative_det_not_mem m (no.union _ _ (unit_of_sub_mem_nonunits c) (unit_of_sub_mem_nonunits c₁)))
      simp only [mem_union, and_or_left, ofPred_or] at this
      rwa [dyadic_weighted_fiber_estimate W c, dyadic_weighted_fiber_estimate W₁ c₁] at this)
    (by simpa using cl _ (exists_prime_le_of_derivative_det_not_mem m no.empty)) fun Z => ⟨fun h => ⟨(exists_nonzero_specialization_factor Γ₀ Z gp.1 h).1, by
      have c := combine_coordinate_families (exists_nonzero_specialization_factor Γ₀ Z gp.1 h).1
      obtain ⟨U, u, u', t, rfl⟩ := h
      obtain ⟨_, t, t', -⟩ := t
      have s := sU U ⟨u, u'⟩ ⟨t, t'⟩
      rwa [Subset.antisymm (ul c (subgroup_image_eq_orbit.1 _ s).1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (valuation_bound_polynomial_eval _ q.1.1 _ (c v)).2 q.2⟩)
        (lattice_span_locus_mono fun x v => ⟨x, v, eqv_refl x⟩)]⟩, fun ⟨c, s⟩ => by
      obtain ⟨_, ⟨U, ⟨u, t, l⟩, rfl⟩, q⟩ := gen _ ((fun U => up (B.X r) θ e.σ (exi_113 D μ₀ a₁ U)) ''
        {U | FiniteComparisonData D U ∧ (exi_113 D μ₀ a₁ U).Nonempty ∧ exi_113 D μ₀ a₁ U ⊆ Z}) (subgroup_image_eq_orbit.1 _ s) ((to_countable _).image _)
        (forall_mem_image.2 fun U u => (subgroup_image_eq_orbit.1 _ (sU U u.1 u.2.1)).1) fun T ⟨t, x, v, q⟩ => by
          obtain ⟨U, u, i, k⟩ := exi_145 _ s x (combine_coordinate_families c v) ((mu c (combine_coordinate_families c v)).2 v)
          exact ⟨_, ⟨U, ⟨u, ⟨x, i⟩, fun y z => (mu c z.1).1 (k y z)⟩, rfl⟩, t, x, i, q⟩
      exact ⟨U, u.1, u.2, t.mono l, Subset.antisymm (fun x v => (q ((mu c (combine_coordinate_families c v)).2 v)).2.imp fun y z =>
        ⟨z.1, (valuation_bound_polynomial_eval _ z.1.1 _ (combine_coordinate_families c v)).1 z.2⟩) fun x ⟨y, z, w⟩ => (hl _ c).le ⟨y, l z, w⟩⟩⟩
  refine arithmetic_matrix_domain_of_action aut zero_free_polydisc_iff_ring_bifiltration p n1 power_growth_estimate_of_le_pow le_pow_of_exponent_le exists_nonzero_specialization_factor gp.1 a bracket_quadratic_form_le (fun V v 𝒵 map_zeta_ratio_inv_action determinant_product_equations_of_fintype u => ?_) (definable_exists_finite_coefficient_data fun V v _ => zp V v) ?_
  · obtain ⟨_, ⟨Z, z, rfl⟩, q⟩ := gen _ (up (B.X r) θ e.σ '' 𝒵) ⟨unit_of_sub_mem_nonunits v.1, v.2.1.elim fun x t => ⟨_, (mu v.1 (combine_coordinate_families v.1 t)).2 t⟩,
      fun Y Y' y y' s => (v.2.2 _ _ (cl _ (exists_prime_le_of_derivative_det_not_mem m y)) (cl _ (exists_prime_le_of_derivative_det_not_mem m y')) fun x t => (s ((mu v.1 (combine_coordinate_families v.1 t)).2 t)).imp
        (And.intro (combine_coordinate_families v.1 t)) (And.intro (combine_coordinate_families v.1 t))).imp (fun h => ul (combine_coordinate_families v.1) y fun x t => (h t).2)
        fun h => ul (combine_coordinate_families v.1) y' fun x t => (h t).2⟩ (map_zeta_ratio_inv_action.image _) (forall_mem_image.2 fun Z z => unit_of_sub_mem_nonunits (determinant_product_equations_of_fintype Z z))
      fun T ⟨t, x, w, q⟩ => let ⟨Z, z, i⟩ := u w; ⟨_, ⟨Z, z, rfl⟩, t, x, i, q⟩
    exact ⟨Z, z, fun x t => (mu (determinant_product_equations_of_fintype Z z) (combine_coordinate_families v.1 t)).1 (q ((mu v.1 (combine_coordinate_families v.1 t)).2 t))⟩
  · obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := d3 ⊤ (fun _ _ _ _ => trivial) _ m0
    have := alg _ _ ((exists_square_decomposition_of_quartic _ _).1 shifted_commutator_sandwich_eq_zero).1 (mul_106 le_top)
    rw [ad_mul_vec_eq_inclusion_mul_ad_mul_projection, sum_vanishes_iff_on_uniqueness_sets] at this
    rw [← uo _ subset_rfl this.1.1, d1, d2] at this
    rw [eva_104, ← this.2, Nat.add_sub_cancel]
    exact ((n1 _ _ _ no).2.2.2.2 _ this.1).1

end ArithmeticMatrix.RationalBoxApproximation
