import P.IntegralValuationPresentation_M93984
import P.ValuationBoundWeightedFamily_M64732
import P.ExistsRightInverseMinorBound_M70847
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces_1 Matrix

namespace ProjectiveVarieties_1.B
open ValuationEstimates

theorem matrix_valuation_of_finite_algebra : ArithmeticAtlasHypotheses → homogeneous_valuation_tests_nonempty → valuation_space_condition_1 → weighted_coordinate_iterate_norm_bound → derivation_test_integral_columns := by
  intro o el invariant_eq_prod_one_sub_sq matrix_transform_bound_mono_1 N n d p E R J H _ _ _ _ _ _ τ δ G x bs tr ge gt va local_congruence_of_intertwining hp inj
  classical
  have affine_lie_morphism_of_torsion_fixed := o.projective_valuation_data
  have cl := o.matrix_condition_of_geometry
  have eta_100 := o.matrix_condition_of_polynomial_data
  have integer_matrix_certificate_spec := o.valuation_condition_of_matrix_1
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Alg_100 E).injective
  obtain ⟨_⟩ : Nonempty (Algebra Alg_100 ℂ) := exists_map_of_aeval_eq_zero_iff
  obtain ⟨e⟩ := el N (N - (n + 1)) d J
  obtain ⟨W, all⟩ : ∃ W : Finset (Fin N →₀ ℕ), ∀ h (Q : E → Prop), Q 0 → (∀ u : J × W, Q ((G h u.1).coeff u.2.1)) →
      ∀ j α, Q ((G h j).coeff α) := by
    refine ⟨Finset.univ.biUnion fun u : Option H × J => (G u.1 u.2).support, fun h Q q0 k j α => ?_⟩
    by_cases m : α ∈ (G h j).support
    · exact k (j, ⟨α, Finset.mem_biUnion.2 ⟨(h, j), Finset.mem_univ _, m⟩⟩)
    · rw [notMem_support_iff.1 m]
      exact q0
  have ind : ∀ h (v : Fin p → E), (∀ j α, ∑ a, v a * δ a ((G h j).coeff α) = 0) → v = 0 := fun h v wed_100 => by
    have ap : ∀ x, (∑ a, v a • δ a : Derivation Alg_100 E E) x = ∑ a, v a * δ a x := fun x => by
      have := map_sum (Derivation.coeFnAddMonoidHom : Derivation Alg_100 E E →+ E → E) (fun a => v a • δ a) Finset.univ
      exact (congrFun this x).trans (Finset.sum_apply _ _ _)
    funext b
    have := ap (τ b)
    rw [inj h _ fun j α => (ap _).trans (wed_100 j α)] at this
    simpa [bs.dual] using this.symm
  obtain ⟨N', d', r, q, e', q', u, u', l, S, c, θ, ϑ, ν, G', exists_congruent_lift_of_small_coordinates, normalized_inverse_invariant_family, cont_diff_at_smul_fderiv_apply, rings⟩ :=
    matrix_transform_bound_mono_1 N n d p E R J H τ δ G x bs tr ge gt va local_congruence_of_intertwining
  obtain ⟨h_arg_12246, f₇, h₇⟩ := cl N' (r * n) d' p (Fin q') c θ Alg_100 E G' exists_congruent_lift_of_small_coordinates normalized_inverse_invariant_family
  obtain ⟨q₀, A', ε, D, z, lc, local_orbit_comparison⟩ := affine_lie_morphism_of_torsion_fixed Alg_100 E p τ h_arg_12246 bs.fg bs.basis f₇
  have ex : ∀ (D : Derivation Alg_100 E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((o.smooth_hypersurface_condition_1 Alg_100 E).2.2 E).2 p τ δ bs.basis bs.dual D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun μ => (lc μ).1
  obtain ⟨L, hL⟩ : ∃ L : Option H → (Fin p → J × W) → Matrix (Fin p) (Fin p) E,
      ∀ j α, (of fun a b => δ a ((G j (α b).1).coeff (α b).2.1))⁻¹ = L j α := ⟨_, fun _ _ => rfl⟩
  obtain ⟨m, A, τ₁, y, δ₁, G₀, G₁, P, B, h_loc_8968, ring, hT, hδ, h_loc_16674, hh, norm_sq_mul_pow_le_sum_of_squares⟩ := rings ((⋃ μ, (g μ : Set E)) ∪
    (Set.range fun μ => (ε μ)⁻¹) ∪ (Set.range fun x : Fin q₀ × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪
    (Set.range fun x : (Option H × (Fin p → J × W)) × Fin p × Fin p => L x.1.1 x.1.2 x.2.1 x.2.2) ∪ h_arg_12246)
    (((((Set.finite_iUnion fun μ => (g μ).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union f₇)
  subst h_loc_8968
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨t1, t2⟩, matrix_submodule_bound_combined⟩, integral_base_of_positive_level⟩, t8⟩ := hT
  have exists_injective_matrix_extension := (hh none).2.1
  have h_loc_2805 := eta_100 Alg_100 E p m A τ₁ δ δ₁ y bs ring hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ J (Fin q')
  obtain ⟨M, M0, FreeGradedGenerators, M2⟩ : ∃ M : Option (Fin q₀ ⊕ Option H × Fin e.t × (Fin p → J × W)) → Matrix (Fin p) (Fin p) A,
      M none = 1 ∧ (∀ μ a b, (M (some (.inl μ)) a b : E) = D μ a (τ₁ b)) ∧
        ∀ j t α a b, (M (some (.inr (j, t, α))) a b : E) = L j α a b :=
    ⟨fun x => x.elim 1 (Sum.elim (fun μ => of fun a b => ⟨_, matrix_submodule_bound_combined (μ, a, b)⟩)
      fun x => of fun a b => ⟨_, integral_base_of_positive_level ((x.1, x.2.2), a, b)⟩), rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have key : ∀ x, ∃ (w : ℕ) (a : Fin w → A) (b : A), directional_valuation_estimate ϑ ν δ₁ G₁ (P none) (M x) a b ∧ x.elim (IsUnit b) fun x =>
      ∀ O : ValuationSubring E, x.elim (fun μ => ∀ a ∈ A' μ, a ∈ O) (fun x =>
        O.valuation (coefficient_eval (G x.1) (e.φ x.2.1)) = 1 ∧ ∀ j α, (G x.1 j).coeff α ∈ O ∧
          ∀ i, ∑ c, L x.1 x.2.2 i c * δ c ((G x.1 j).coeff α) ∈ O) →
        (∀ β, (a β : E) ∈ O) ∧ O.valuation (b : E) = 1 := by
    rintro (_ | μ | ⟨j, t, α⟩)
    · obtain ⟨w, a, B', -, hB⟩ := h₇ A A 1 δ δ₁ (M none) G₁ ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, ring.gen.symm⟩,
        A.one_mem, one_ne_zero, fun t ht => A.mul_mem A.one_mem (t8 ht), fun b => ⟨ring.keep b, by simp⟩⟩ le_rfl (by simp) h_loc_16674
        fun b x => ((Finset.sum_eq_single b (fun a _ n => by rw [M0, one_apply_ne' n]; simp) (by simp)).trans
          (by rw [M0, one_apply_eq, hδ]; simp)).symm
      exact ⟨w, a, 1, h_loc_2805 (Fin w) u u' θ ϑ ν (G₀ none) G₁ (P none) _ a B' exists_injective_matrix_extension hB, isUnit_one⟩
    · obtain ⟨w, a, B', hy, hB⟩ := h₇ (A' μ) A (ε μ) (D μ) δ₁ (M (some (.inl μ))) G₁ (lc μ)
        (hg μ ▸ Algebra.adjoin_le (t1 μ)) (t2 μ) h_loc_16674 fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [hδ, FreeGradedGenerators])
      exact ⟨w, a, 1, h_loc_2805 (Fin w) u u' θ ϑ ν (G₀ none) G₁ (P none) _ a B' exists_injective_matrix_extension hB, fun O hO => ⟨fun β => hO _ (hy β), map_one _⟩⟩
    · obtain ⟨w, a, ha, fb⟩ := invariant_eq_prod_one_sub_sq Alg_100 E p m A τ₁ δ δ₁ y bs ring hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ J (Fin q') u u' θ ϑ ν e
        (G₀ none) (G₀ j) G₁ (P none) (P j) t (M (some (.inr (j, t, α)))) exists_injective_matrix_extension (hh j).2.1 cont_diff_at_smul_fderiv_apply (hh j).2.2
      have hc : ∀ i β, (((G₀ j i).coeff β : A) : E) = (G j i).coeff β := fun i β => by
        rw [← (hh j).1]
        exact (coeff_map (A.val : A →+* E) _ _).symm
      have wed_100 : ((coefficient_eval (G₀ j) (e.φ t) : A) : E) = coefficient_eval (G j) (e.φ t) := by
        rw [← (hh j).1]
        exact (card_common_zeros_le_of_not_dvd.valuation_bound_weighted_family (A.val : A →+* E) _ _).symm
      refine ⟨w, a, _, fb, fun O hO => ⟨ha (O.toSubring.comap (A.val : A →+* E)) fun i' β => ⟨?_, fun i => ?_⟩, ?_⟩⟩
      · exact (congrArg (· ∈ O) (hc i' β)).mpr (hO.2 i' β).1
      · refine (congrArg (· ∈ O) ((map_sum (A.val : A →+* E) _ _).trans (Finset.sum_congr rfl fun c _ => ?_))).mpr
          ((hO.2 i' β).2 i)
        exact (congrArg₂ (· * ·) (M2 j t α i c) ((hδ c _).trans (congrArg (δ c) (hc i' β))) :)
      · rw [Subalgebra.coe_pow, wed_100, map_pow, hO.1, one_pow]
  choose w a b fb hQ using key
  obtain ⟨m', π, h_loc_21154, hs⟩ := integer_matrix_certificate_spec Alg_100 E p m A τ₁ δ δ₁ y bs ring hδ inferInstance ⟨N, n, d, N', d', r, q, e', l, S⟩ J
    (Fin q') _ (fun x => Fin (w x)) u u' θ ϑ ν (G₀ none) G₁ (P none) M a b B hp exists_injective_matrix_extension norm_sq_mul_pow_le_sum_of_squares fb ⟨none, M0, hQ none⟩
  have sum_range_double_even_odd : ∀ i, ((tendsto_of_flat_valuation_transfer τ₁ i : A) : E) = tendsto_of_flat_valuation_transfer (fun i => (τ₁ i : E)) i := fun i => Fin.cases rfl (fun _ => rfl) i
  refine ⟨m', π, h_loc_21154, fun O hO => ⟨?_, fun j g_of_lefschetz_and_symmetric_operators => ?_⟩⟩
  · obtain ⟨μ, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := local_orbit_comparison O hO
    obtain ⟨R₁, hR, iR⟩ := exi_104 O (of fun b i => D μ b (z μ i) / z μ i) mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := hQ (some (.inl μ)) O u1
    refine ⟨z μ, R₁ * of fun a b => D μ a (τ₁ b), ?_, fun i => tensor_sum_mem_of_mul_left O π _ R₁ _ iR fun I => ?_⟩
    · rw [Matrix.mul_assoc, ← hR]
      congr 1
      ext b i
      rw [mul_apply, of_apply, ex, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => (mul_div_assoc _ _ _).symm
    · have := hs O hO _ shifted_commutator_sandwich_eq_zero mul_106 i I
      simp only [FreeGradedGenerators, sum_range_double_even_odd] at this
      exact this
  · obtain ⟨u1, t, mem_subfield_of_algebraic_sequence⟩ := (e.good E O _ (local_congruence_of_intertwining j).1.1).1 g_of_lefschetz_and_symmetric_operators
    obtain ⟨α, v1, v2⟩ := exi_138 O (fun a (β : J × W) => δ a ((G j β.1).coeff β.2.1)) fun v wed_100 =>
      ind j v (all j (fun x => ∑ a, v a * δ a x = 0) (by simp) wed_100)
    rw [hL] at v1 v2
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := hQ (some (.inr (j, t, α))) O ⟨mem_subfield_of_algebraic_sequence, fun i' β => ⟨u1 i' β,
      all j (fun x => ∀ i, ∑ c, L j α i c * δ c x ∈ O) (fun i => by simp) v2 i' β⟩⟩
    refine ⟨fun b => ((α b).1, (α b).2.1), L j α, v1, fun i I => ?_⟩
    have := hs O hO _ shifted_commutator_sandwich_eq_zero mul_106 i I
    simp only [M2, sum_range_double_even_odd] at this
    exact this

end ProjectiveVarieties_1.B
