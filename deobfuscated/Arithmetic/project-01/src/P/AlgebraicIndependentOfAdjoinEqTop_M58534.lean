import P.ReductionAndAtlasHypotheses_M18148
import P.MapSumBilinearColumns_M65672
import P.ExistsRightInverseMinorBound_M70847
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces_1 Matrix
open SmoothHypersurfaces_1.polynomial_continuity_condition_17 (exists_gl_of_entries_mem)

namespace ProjectiveVarieties_1
namespace ValuationEstimates
variable {k E : Type} [Field k] [Field E] [Algebra k E] {s N n d p a b : ℕ}

theorem padic_etale_realization {J : Type} {G : J → is_polynomial_map N E} (h : polynomial_family_bounds n d a b G) : polynomial_family_bounds n d 0 0 G := by
  obtain ⟨h1, h2, e, γ, -, h3⟩ := h
  refine ⟨h1, h2, 0, fun _ _ => 1, fun _ _ => by rw [zero_mul]; exact isHomogeneous_one _ _, fun k _ φ x x0 hx => ?_⟩
  obtain ⟨w, c, li, sp, -⟩ := h3 k φ x x0 hx
  exact ⟨w, 1, li, sp, one_ne_zero, fun l S => by simp⟩

theorem matrix_action_zero (g : Matrix (Fin N) (Fin N) E) : matrix_action_on_polynomial g (0 : matrix_coordinate_polynomial s N E) = 0 := map_zero (aeval _)

attribute [local irreducible] relation_monomials matrix_action_on_polynomial sum_relation_monomials

theorem all {G : matrix_coordinate_polynomial s N E} (hG : matrix_polynomial_degree_bound d G) (Q : E → Prop) (q0 : Q 0) (h : ∀ α : relation_monomials s N d, Q (G.coeff α.1)) (α) :
    Q (G.coeff α) := by
  by_cases m : α ∈ relation_monomials s N d
  · exact h ⟨α, m⟩
  · rw [notMem_support_iff.1 fun h' => m (hG h')]
    exact q0

theorem algebraic_independent_of_adjoin_eq_top (exists_subst_hom_preserving_constant : adjoint_quadratic_local_valuation_hypothesis) {τ : Fin p → E} {δ : Fin p → Derivation k E E} (bs : TrivialPolynomialReduction τ δ) {F : matrix_coordinate_polynomial s N E}
    (inj : ∀ (D : Derivation k E E) Y, derive_matrix_polynomial D F = transform_matrix_polynomial Y F → D = 0) (g : GL (Fin N) E) (v : Fin p → E)
    (wed_100 : ∀ α, ∑ a, v a * δ a ((matrix_action_on_polynomial g.val F).coeff α) = 0) : v = 0 := by
  have ap : ∀ x, (∑ a, v a • δ a : Derivation k E E) x = ∑ a, v a * δ a x := fun x => by
    have := map_sum (Derivation.coeFnAddMonoidHom : Derivation k E E →+ E → E) (fun a => v a • δ a) Finset.univ
    exact (congrFun this x).trans (Finset.sum_apply _ _ _)
  generalize (∑ a, v a • δ a : Derivation k E E) = D at ap
  obtain ⟨c1, -, -, c2⟩ := (exists_subst_hom_preserving_constant s N E (matrix_action_on_polynomial g.val F)).2.2.2.2.2.2.2.2.2 k D
  have z : derive_matrix_polynomial D (matrix_action_on_polynomial g.val F) = 0 := MvPolynomial.ext _ _ fun α => (c1 α).trans ((ap _).trans (wed_100 α))
  have e := c2 g⁻¹
  rw [z, matrix_action_zero, zero_add, (exists_subst_hom_preserving_constant s N E F).2.1, Units.mul_inv, (exists_subst_hom_preserving_constant s N E F).1] at e
  funext b
  have := ap (τ b)
  rw [inj _ _ e] at this
  simpa [bs.dual] using this.symm

end ValuationEstimates
open ValuationEstimates
attribute [local irreducible] relation_monomials matrix_action_on_polynomial sum_relation_monomials

theorem matrix_valuation_of_exponential_bound : ReductionAndAtlasHypotheses → log_derivative_unit_det_criterion → valued_tower_condition_1 → valuation_field_condition_6 → ScaledIntegralLift → unit_ball_integral_sum_bound → valuation_restriction_condition_7 → valuation_lift_condition := by
  intro o affine_lie_morphism_of_torsion_fixed matrix_transform_bound_mono_1 cl eta_100 invariant_eq_prod_one_sub_sq integer_matrix_certificate_spec s N n d a₀ b₀ p E _ _ τ δ F a0 exi_122 bs exists_iterate_stable_prime_subset inj J _ h hp
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Alg_100 E).injective
  obtain ⟨_⟩ : Nonempty (Algebra Alg_100 ℂ) := exists_map_of_aeval_eq_zero_iff
  have := Fintype.ofFinite J
  have exists_subst_hom_preserving_constant := o.matrix_action_on_polynomial
  obtain ⟨e⟩ := o.valuation_integrality_4 s N (N - (n + 1)) d
  obtain ⟨N', d', r, q, e', q', u, u', l, S, c, θ, ϑ, ν, G', exists_congruent_lift_of_small_coordinates, normalized_inverse_invariant_family, rings⟩ := matrix_transform_bound_mono_1 s N n d a₀ b₀ p E τ δ F a0 exi_122 bs exists_iterate_stable_prime_subset inj
  obtain ⟨h_arg_12246, f₇, h₇⟩ := cl N' (r * n) d' p (Fin q') c θ Alg_100 E G' exists_congruent_lift_of_small_coordinates normalized_inverse_invariant_family
  have gj := fun j => (((o.finite_field_condition_2 s N n d a₀ b₀ E F).1 exists_iterate_stable_prime_subset).1 (h j)).1
  choose T f hT' using fun j => o.finite_field_of_ideal_conditions N n d 0 0 E _ _ (padic_etale_realization (gj j).nice.1)
  obtain ⟨q₀, A', ε, D, z, lc, local_orbit_comparison⟩ := affine_lie_morphism_of_torsion_fixed Alg_100 E p τ h_arg_12246 bs.fg bs.basis f₇
  have ex : ∀ (D : Derivation Alg_100 E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((o.smooth_hypersurface_condition_1 Alg_100 E).2.2 E).2 p τ δ bs.basis bs.dual D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun μ => (lc μ).1
  obtain ⟨L, hL⟩ : ∃ L : J → (Fin p → relation_monomials s N d) → Matrix (Fin p) (Fin p) E,
      ∀ j α, (of fun a b => δ a ((matrix_action_on_polynomial (h j).val F).coeff (α b).1))⁻¹ = L j α := ⟨_, fun _ _ => rfl⟩
  obtain ⟨m, A, τ₁, y, δ₁, F₁, G₁, P, B, h_loc_8968, ring, hT, hδ, upper_half_plane_twist, h_loc_16674, exists_injective_matrix_extension, norm_sq_mul_pow_le_sum_of_squares⟩ := rings ((⋃ μ, (g μ : Set E)) ∪
    (Set.range fun μ => (ε μ)⁻¹) ∪ (Set.range fun x : Fin q₀ × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪
    (Set.range fun x : (J × (Fin p → relation_monomials s N d)) × Fin p × Fin p => L x.1.1 x.1.2 x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => (h x.1).val x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => ((h x.1)⁻¹).val x.2.1 x.2.2) ∪ h_arg_12246 ∪ ⋃ j, T j)
    ((((((((Set.finite_iUnion fun μ => (g μ).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union f₇).union (Set.finite_iUnion f))
  subst h_loc_8968
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, matrix_submodule_bound_combined⟩, integral_base_of_positive_level⟩, polynomial_criterion_of_valuation_reduction⟩, prime_condition_of_torsion_uniformization⟩, t8⟩, t10⟩ := hT
  have hF' : matrix_polynomial_degree_bound d F₁ := fun α hα => exists_iterate_stable_prime_subset.multiadditive_extension (by
    rwa [← upper_half_plane_twist, support_map_of_injective F₁ (f := (A.val : A →+* E)) Subtype.val_injective])
  choose h' common_divisor_coordinates using fun j => exists_gl_of_entries_mem A (h j) (fun a b => polynomial_criterion_of_valuation_reduction (j, a, b)) fun a b => prime_condition_of_torsion_uniformization (j, a, b)
  have em : ∀ j, MvPolynomial.map (A.val : A →+* E) (matrix_action_on_polynomial (h' j).val F₁) = matrix_action_on_polynomial (h j).val F := fun j => by
    rw [((exists_subst_hom_preserving_constant s N A F₁).2.2.2.2.2.1 E _).1, common_divisor_coordinates, upper_half_plane_twist]
  have h_loc_2805 := eta_100 Alg_100 E p m A τ₁ δ δ₁ y bs ring hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ (PairedCoordinateIndices s N d) (Fin q')
  obtain ⟨M, M0, FreeGradedGenerators, M2⟩ : ∃ M : Option (Fin q₀ ⊕ J × Fin e.t × (Fin p → relation_monomials s N d)) → Matrix (Fin p) (Fin p) A,
      M none = 1 ∧ (∀ μ a b, (M (some (.inl μ)) a b : E) = D μ a (τ₁ b)) ∧
        ∀ j t α a b, (M (some (.inr (j, t, α))) a b : E) = L j α a b :=
    ⟨fun x => x.elim 1 (Sum.elim (fun μ => of fun a b => ⟨_, matrix_submodule_bound_combined (μ, a, b)⟩)
      fun x => of fun a b => ⟨_, integral_base_of_positive_level ((x.1, x.2.2), a, b)⟩), rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have key : ∀ x, ∃ (w : ℕ) (a : Fin w → A) (b : A), directional_valuation_estimate ϑ ν δ₁ G₁ P (M x) a b ∧ x.elim (IsUnit b) fun x =>
      ∀ O : ValuationSubring E, x.elim (fun μ => ∀ a ∈ A' μ, a ∈ O) (fun x =>
        O.valuation (coefficient_eval_hom (matrix_action_on_polynomial (h x.1).val F) (e.φ x.2.1)) = 1 ∧ ∀ α, (matrix_action_on_polynomial (h x.1).val F).coeff α ∈ O ∧
          ∀ i, ∑ c, L x.1 x.2.2 i c * δ c ((matrix_action_on_polynomial (h x.1).val F).coeff α) ∈ O) →
        (∀ β, (a β : E) ∈ O) ∧ O.valuation (b : E) = 1 := by
    rintro (_ | μ | ⟨j, t, α⟩)
    · obtain ⟨w, a, B', -, hB⟩ := h₇ A A 1 δ δ₁ (M none) G₁ ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, ring.gen.symm⟩,
        A.one_mem, one_ne_zero, fun t ht => A.mul_mem A.one_mem (t8 ht), fun b => ⟨ring.keep b, by simp⟩⟩ le_rfl (by simp) h_loc_16674
        fun b x => ((Finset.sum_eq_single b (fun a _ n => by rw [M0, one_apply_ne' n]; simp) (by simp)).trans
          (by rw [M0, one_apply_eq, hδ]; simp)).symm
      exact ⟨w, a, 1, h_loc_2805 (Fin w) u u' θ ϑ ν (exists_ratio_generators d F₁) G₁ P _ a B' exists_injective_matrix_extension hB, isUnit_one⟩
    · obtain ⟨w, a, B', hy, hB⟩ := h₇ (A' μ) A (ε μ) (D μ) δ₁ (M (some (.inl μ))) G₁ (lc μ)
        (hg μ ▸ Algebra.adjoin_le (t1 μ)) (t2 μ) h_loc_16674 fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [hδ, FreeGradedGenerators])
      exact ⟨w, a, 1, h_loc_2805 (Fin w) u u' θ ϑ ν (exists_ratio_generators d F₁) G₁ P _ a B' exists_injective_matrix_extension hB, fun O hO => ⟨fun β => hO _ (hy β), map_one _⟩⟩
    · obtain ⟨w, a, ha, fb⟩ := invariant_eq_prod_one_sub_sq Alg_100 E p m A τ₁ δ δ₁ y bs ring hδ s N n d N' d' r q e' l S (Fin q') u u' θ ϑ ν e F₁ G₁ P
        (h' j) t (M (some (.inr (j, t, α)))) exists_injective_matrix_extension hF' (hT' j A (A.val : A →+* E) _ Subtype.val_injective
          (fun x hx => ⟨⟨x, t10 j hx⟩, rfl⟩) ((polynomial_continuity_condition_17.map_sum_bilinear_columns o.exists_ratio_generators _ _).trans (congrArg _ (em j))))
      have hc : ∀ β, (((matrix_action_on_polynomial (h' j).val F₁).coeff β : A) : E) = (matrix_action_on_polynomial (h j).val F).coeff β := fun β =>
        em j ▸ (coeff_map (A.val : A →+* E) _ _).symm
      have wed_100 : ((coefficient_eval_hom (matrix_action_on_polynomial (h' j).val F₁) (e.φ t) : A) : E) = coefficient_eval_hom (matrix_action_on_polynomial (h j).val F) (e.φ t) :=
        em j ▸ (((exists_subst_hom_preserving_constant s N A _).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 _).symm
      refine ⟨w, a, _, fb, fun O hO => ⟨ha (O.toSubring.comap (A.val : A →+* E)) fun β => ⟨?_, fun i => ?_⟩, ?_⟩⟩
      · exact (congrArg (· ∈ O) (hc β)).mpr (hO.2 β).1
      · refine (congrArg (· ∈ O) ((map_sum (A.val : A →+* E) _ _).trans (Finset.sum_congr rfl fun c _ => ?_))).mpr
          ((hO.2 β).2 i)
        exact (congrArg₂ (· * ·) (M2 j t α i c) ((hδ c _).trans (congrArg (δ c) (hc β))) :)
      · rw [Subalgebra.coe_pow, wed_100, map_pow, hO.1, one_pow]
  choose w a b fb hQ using key
  obtain ⟨m', π, h_loc_21154, hs⟩ := integer_matrix_certificate_spec Alg_100 E p m A τ₁ δ δ₁ y bs ring hδ inferInstance ⟨N, n, d, N', d', r, q, e', l, S⟩ (PairedCoordinateIndices s N d)
    (Fin q') _ (fun x => Fin (w x)) u u' θ ϑ ν (exists_ratio_generators d F₁) G₁ P M a b B hp exists_injective_matrix_extension norm_sq_mul_pow_le_sum_of_squares fb ⟨none, M0, hQ none⟩
  have sum_range_double_even_odd : ∀ i, ((tendsto_of_flat_valuation_transfer τ₁ i : A) : E) = tendsto_of_flat_valuation_transfer (fun i => (τ₁ i : E)) i := fun i => Fin.cases rfl (fun _ => rfl) i
  refine ⟨m', π, h_loc_21154, fun O hO => ⟨?_, fun j g_of_lefschetz_and_symmetric_operators => ?_⟩⟩
  · obtain ⟨μ, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := local_orbit_comparison O hO
    obtain ⟨R, hR, iR⟩ := exi_104 O (of fun b i => D μ b (z μ i) / z μ i) mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := hQ (some (.inl μ)) O u1
    refine ⟨z μ, R * of fun a b => D μ a (τ₁ b), ?_, fun i => tensor_sum_mem_of_mul_left O π _ R _ iR fun I => ?_⟩
    · rw [Matrix.mul_assoc, ← hR]
      congr 1
      ext b i
      rw [mul_apply, of_apply, ex, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => (mul_div_assoc _ _ _).symm
    · have := hs O hO _ shifted_commutator_sandwich_eq_zero mul_106 i I
      simp only [FreeGradedGenerators, sum_range_double_even_odd] at this
      exact this
  · obtain ⟨u1, t, mem_subfield_of_algebraic_sequence⟩ := (e.good E O _ (gj j).multiadditive_extension).1 g_of_lefschetz_and_symmetric_operators
    obtain ⟨α, v1, v2⟩ := exi_138 O (fun a (β : relation_monomials s N d) => δ a ((matrix_action_on_polynomial (h j).val F).coeff β.1)) fun v wed_100 =>
      algebraic_independent_of_adjoin_eq_top exists_subst_hom_preserving_constant bs inj (h j) v (all (gj j).multiadditive_extension (fun x => ∑ a, v a * δ a x = 0) (by simp) wed_100)
    rw [hL] at v1 v2
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := hQ (some (.inr (j, t, α))) O ⟨mem_subfield_of_algebraic_sequence, fun β => ⟨u1 β,
      all (gj j).multiadditive_extension (fun x => ∀ i, ∑ c, L j α i c * δ c x ∈ O) (fun i => by simp) v2 β⟩⟩
    refine ⟨fun b => (α b).1, L j α, v1, fun i I => ?_⟩
    have := hs O hO _ shifted_commutator_sandwich_eq_zero mul_106 i I
    simp only [M2, sum_range_double_even_odd] at this
    exact this

end ProjectiveVarieties_1
