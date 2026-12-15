import P.ExistsNearbyValueWithBoundedFinset_M50068
import P.PrimeDegreeBoundsMapCastIntMatrix_M98250
import P.MatrixActionMemOfMapsLe_M88026

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.subfield_descent
open Matrix Complex SiegelGeometry MvPolynomial is_admissible_matrix is_admissible_matrix.subfield_descent
variable {A A' κ : Type} [Fintype κ] {X : Set A} {X' : Set A'} {θ : A' → κ → ℂ} {σ : A → A'}

section
variable {𝓕 : Set (A → ℂ)} {𝓕' : Set (A' → ℂ)} {φ : Set A → Set A'} (h : K.NaturalArithmetic_4.CubicSplittingHeightData X 𝓕 X' 𝓕' φ) {h_arg_2979 : Set A' → Prop}
include h
theorem is_least_closed_of_image {W S : Set A} (bounded_projection_weight : F.Closed_1 X 𝓕 W) (cS : F.Closed_1 X 𝓕 S)
    (l : IsLeast {S' | h_arg_2979 S' ∧ φ W ⊆ S'} (φ S)) : IsLeast {S | (F.Closed_1 X 𝓕 S ∧ h_arg_2979 (φ S)) ∧ W ⊆ S} S :=
  ⟨⟨⟨cS, l.1.1⟩, K.NaturalArithmetic_4.exists_root_reflection_matrix h bounded_projection_weight cS l.1.2⟩, fun _ x => K.NaturalArithmetic_4.exists_root_reflection_matrix h cS x.1.1 (l.2 ⟨x.1.2, K.NaturalArithmetic_4.mono h x.2⟩)⟩
theorem closed_set_transfer (no : F.NoetherianHeightHypotheses X' 𝓕') (subgroup_image_eq_orbit : F.zilber_pink_height_bound_2 X' 𝓕' h_arg_2979) (h_arg_9220 : F.NoetherianHeightHypotheses X 𝓕)
    (h_arg_2036 : F.zilber_pink_height_bound_2 X 𝓕 fun S => F.Closed_1 X 𝓕 S ∧ h_arg_2979 (φ S)) (sY : h_arg_2979 (φ X)) {V W : Set A} (is_adic_complete_span_singleton : F.Closed_1 X 𝓕 V)
    (o : F.domain_pair_condition X 𝓕 (fun S => F.Closed_1 X 𝓕 S ∧ h_arg_2979 (φ S)) V W) : F.domain_pair_condition X' 𝓕' h_arg_2979 (φ V) (φ W) := by
  have transfer_definable_iff_from_distinguished_model : ∀ W, F.matrix_domain_condition X 𝓕 W →
      F.local_derivation_defect X' 𝓕' h_arg_2979 (φ W) = F.local_derivation_defect X 𝓕 (fun S => F.Closed_1 X 𝓕 S ∧ h_arg_2979 (φ S)) W := fun W s => by
    obtain ⟨S', l⟩ := subgroup_image_eq_orbit.2 _ ((K.NaturalArithmetic_4.matrix_domain_iff_image h s.1).1 s)
    obtain ⟨S, c, rfl⟩ := K.NaturalArithmetic_4.surjective_aeval_of_presentation_equiv h (subgroup_image_eq_orbit.1 _ l.1.1).1 (l.2 ⟨sY, (K.NaturalArithmetic_4.prime_degree_bounds_map_cast_int_matrix h s.1).2⟩)
    unfold F.local_derivation_defect
    rw [K.NaturalArithmetic_4.dimension_eq_infimum no.bdd subgroup_image_eq_orbit.1 l, K.NaturalArithmetic_4.dimension_eq_infimum h_arg_9220.bdd h_arg_2036.1 (is_least_closed_of_image h s.1 c l), K.NaturalArithmetic_4.trdeg_quotient_of_ker_aeval h c,
      K.NaturalArithmetic_4.trdeg_quotient_of_ker_aeval h s.1]
  refine ⟨(K.NaturalArithmetic_4.matrix_domain_iff_image h o.1.1).1 o.1, K.NaturalArithmetic_4.mono h o.2.1, fun W' x y z => ?_⟩
  obtain ⟨W₁, c, rfl⟩ := K.NaturalArithmetic_4.surjective_aeval_of_presentation_equiv h x.1 (z.trans (K.NaturalArithmetic_4.prime_degree_bounds_map_cast_int_matrix h is_adic_complete_span_singleton).2)
  have s := (K.NaturalArithmetic_4.matrix_domain_iff_image h c).2 x
  rw [transfer_definable_iff_from_distinguished_model W o.1, transfer_definable_iff_from_distinguished_model W₁ s]
  exact o.2.2 W₁ s ((K.NaturalArithmetic_4.ssubset_iff_image_ssubset h o.1.1 c).2 y) (K.NaturalArithmetic_4.exists_root_reflection_matrix h c is_adic_complete_span_singleton z)
end

def coordinate_descent_condition (X : Set A) (X' : Set A') (θ : A' → κ → ℂ) (σ : A → A') (h_arg_2979 : Set A' → Prop) (h_arg_4024 : Set (A → ℂ))
    (h_arg_9081 : Set A → Prop) (R : A → A → Prop) (𝒟 : Set (Set A)) : Prop := ∀ V, F.Closed_1 X h_arg_4024 V →
  F.Closed_1 X (F.exists_valuation_comparison_family fun p => θ (σ p)) V ∧ ∀ W₀, F.domain_pair_condition X h_arg_4024 h_arg_9081 V W₀ →
    (∃ W', F.domain_pair_condition X' (F.exists_valuation_comparison_family θ) h_arg_2979 (up X' θ σ V) W' ∧ W₀ = exists_bounded_galois_extension R {p ∈ X | σ p ∈ W'} ∧ ∀ D ∈ 𝒟,
      IsLeast {S | h_arg_2979 S ∧ W' ⊆ S} (up X' θ σ D) → IsLeast {S | h_arg_9081 S ∧ W₀ ⊆ S} (exists_bounded_galois_extension R D)) ∧
    ∀ p ∈ W₀, ∃ W', F.domain_pair_condition X' (F.exists_valuation_comparison_family θ) h_arg_2979 (up X' θ σ V) W' ∧ σ p ∈ W' ∧ F.dim X' (F.exists_valuation_comparison_family θ) W' = F.dim X h_arg_4024 W₀

theorem noetherian_height_reduction (n1 : F.exists_symplectic_action_with_shift) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : F.prime_level_subgroup_1) (tr : analytic_derivative_condition_23) {G : Type} [Group G] {a : G → A → A}
    {Γ : Subgroup G} {h_arg_2979 : Set A' → Prop} {h_arg_4024 : Set (A → ℂ)} {h_arg_9081 : Set A → Prop} {R : A → A → Prop}
    (no : F.NoetherianHeightHypotheses X' (F.exists_valuation_comparison_family θ)) (subgroup_image_eq_orbit : F.zilber_pink_height_bound_2 X' (F.exists_valuation_comparison_family θ) h_arg_2979)
    (ne : ∀ T ∈ X', θ T ≠ 0) (m : ∀ p ∈ X, σ p ∈ X') (sY : h_arg_2979 (up X' θ σ X))
    (ac : ∀ p ∈ X, a 1 p = p ∧ ∀ γ ∈ Γ, a γ p ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) p = a δ (a γ p))
    (hR : ∀ p ∈ X, ∀ q, R p q ↔ ∃ γ ∈ Γ, q = a γ p)
    (mv : ∀ γ ∈ Γ, ∀ W, F.Closed_1 X' (F.exists_valuation_comparison_family θ) W → F.Closed_1 X (F.exists_valuation_comparison_family fun p => θ (σ p)) {p ∈ X | σ (a γ p) ∈ W})
    (group_action_of_lie_data : ∃ G₀ : Set G, G₀.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ G₀, γ' ∈ Γ ∧ ∀ p ∈ X, HomogeneousEliminationData (θ (σ p)) (θ (σ (a (γ'⁻¹ * γ) p))))
    (sep : ∀ p ∈ X, ∀ q ∈ X, HomogeneousEliminationData (θ (σ p)) (θ (σ q)) → ∃ γ ∈ Γ, q = a γ p)
    (f1 : ∀ f ∈ h_arg_4024, F.Closed_1 X (F.exists_valuation_comparison_family fun p => θ (σ p)) {p ∈ X | f p = 0} ∧
      ∀ γ ∈ Γ, ∀ p ∈ X, f p = 0 → f (a γ p) = 0)
    (f2 : ∀ h ∈ F.exists_valuation_comparison_family θ, ∃ f ∈ h_arg_4024, ∀ p ∈ X, f p = 0 ↔ ∃ γ ∈ Γ, h (σ (a γ p)) = 0)
    (𝒟 : Set (Set A)) (dX : ∀ D ∈ 𝒟, D ⊆ X ∧ ∀ γ ∈ Γ, a γ '' D ∈ 𝒟)
    (s0 : ∀ S, h_arg_9081 S ↔ ∃ D ∈ 𝒟, S = exists_bounded_galois_extension R D)
    (s1 : ∀ S' ⊆ up X' θ σ X, h_arg_2979 S' ↔ ∃ D ∈ 𝒟, S' = up X' θ σ D) :
    coordinate_descent_condition X X' θ σ h_arg_2979 h_arg_4024 h_arg_9081 R 𝒟 := by
  classical
  have nm : ∀ γ ∈ Γ, ∀ p ∈ X, ∀ q ∈ X, HomogeneousEliminationData (θ (σ p)) (θ (σ q)) → HomogeneousEliminationData (θ (σ (a γ p))) (θ (σ (a γ q))) :=
    fun γ hγ p hp q hq e => by
      have u := m _ ((ac p hp).2 γ hγ).1
      exact ((mem_of_closed_of_elimination (mv γ hγ _ (exists_nearby_value_with_bounded_finset ne u)) hp hq e).2 ⟨hp, u, homogeneous_elimination_refl _⟩).2.2
  have weierstrass_coordinate_data := (subgroup_image_eq_orbit.1 _ sY).1
  have total_degree_X_and_coeff_le_one : ∀ 𝓕 : Set (A → ℂ), F.Closed_1 X 𝓕 X := fun _ => ⟨∅, by simp, by simp⟩
  have dyadic_weighted_fiber_estimate : ∀ W, F.Closed_1 X (F.exists_valuation_comparison_family fun p => θ (σ p)) W → {p ∈ X | σ p ∈ up X' θ σ W} = W := fun W c =>
    Set.ext fun p => ⟨fun h => (map_mem_up_iff m c h.1).1 h.2, fun h => ⟨combine_coordinate_families c h, (map_mem_up_iff m c (combine_coordinate_families c h)).2 h⟩⟩
  have lattice_span_locus_mono : ∀ W ⊆ X, up X' θ σ W ⊆ up X' θ σ X := fun W s T ⟨a, p, hp, e⟩ => ⟨a, p, s hp, e⟩
  have hy : K.NaturalArithmetic_4.CubicSplittingHeightData X (F.exists_valuation_comparison_family fun p => θ (σ p)) X' (F.exists_valuation_comparison_family θ) (up X' θ σ) := K.NaturalArithmetic_4.CubicSplittingHeightData.mk
    (fun W W₁ => by ext T; simp only [up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [up]) ⟨fun W c => ⟨closed_lift_of_closed weierstrass_coordinate_data c, lattice_span_locus_mono W (combine_coordinate_families c)⟩, fun W c W₁ c₁ e => by rw [← dyadic_weighted_fiber_estimate W c, e, dyadic_weighted_fiber_estimate W₁ c₁],
      fun W' c => ⟨_, exists_prime_le_of_derivative_det_not_mem m c.1, up_preimage_eq m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := exists_prime_le_of_derivative_det_not_mem m (no.union _ _ (closed_lift_of_closed weierstrass_coordinate_data c) (closed_lift_of_closed weierstrass_coordinate_data c₁))
      simp only [Set.mem_union, and_or_left, Set.ofPred_or] at this
      rwa [dyadic_weighted_fiber_estimate W c, dyadic_weighted_fiber_estimate W₁ c₁] at this)
    (by simpa using exists_prime_le_of_derivative_det_not_mem m no.empty) (total_degree_X_and_coeff_le_one _)
  obtain ⟨h_arg_9220, h_arg_2036, -, -⟩ := tr A A' X (F.exists_valuation_comparison_family fun p => θ (σ p))
    (fun S => F.Closed_1 X (F.exists_valuation_comparison_family fun p => θ (σ p)) S ∧ h_arg_2979 (up X' θ σ S)) X' _ h_arg_2979 (up X' θ σ) no subgroup_image_eq_orbit ⟨total_degree_X_and_coeff_le_one _, sY⟩
    hy.U hy.e hy.B hy.Uc hy.c0 fun _ => Iff.rfl
  have exists_uniform_adjoint_residual_bound : ∀ γ ∈ Γ, ∀ p ∈ X, a γ⁻¹ (a γ p) = p ∧ a γ (a γ⁻¹ p) = p := fun γ hγ p hp =>
    ⟨by rw [← ((ac p hp).2 γ hγ).2 _ (Γ.inv_mem hγ), inv_mul_cancel, (ac p hp).1],
      by rw [← ((ac p hp).2 _ (Γ.inv_mem hγ)).2 _ hγ, mul_inv_cancel, (ac p hp).1]⟩
  have am : ∀ γ ∈ Γ, ∀ p ∈ X, a γ p ∈ X := fun γ hγ p hp => ((ac p hp).2 γ hγ).1
  have hs : ∀ W ⊆ X, exists_bounded_galois_extension R W = F.exists_nsmul_mem_lattice_span a Γ W := fun W s => Set.ext fun q =>
    ⟨fun ⟨p, hp, h⟩ => let ⟨γ, x, y⟩ := (hR p (s hp) q).1 h; ⟨γ, x, p, hp, y⟩,
      fun ⟨γ, x, p, hp, y⟩ => ⟨p, hp, (hR p (s hp) q).2 ⟨γ, x, y⟩⟩⟩
  have is_semisimple_ad_of_commuting : ∀ W ⊆ X, W ⊆ F.exists_nsmul_mem_lattice_span a Γ W := fun W s p hp => ⟨1, Γ.one_mem, p, hp, (ac p (s hp)).1.symm⟩
  obtain ⟨G₀, evaluate_relation_family, group_action_of_lie_data⟩ := group_action_of_lie_data
  have tendsto_coeff_sum_smul : ∀ W, F.Closed_1 X (F.exists_valuation_comparison_family fun p => θ (σ p)) W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧
      ∀ γ ∈ Γ, F.Closed_1 X (F.exists_valuation_comparison_family fun p => θ (σ p)) (a γ '' W) := fun W c => by
    refine ⟨(evaluate_relation_family.image fun γ => a γ '' W).subset ?_, fun γ hγ => ?_⟩
    · rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨γ', x, y, z⟩ := group_action_of_lie_data γ hγ
      have he := Γ.mul_mem (Γ.inv_mem y) hγ
      have k : ∀ p ∈ X, a γ' (a (γ'⁻¹ * γ) p) = a γ p := fun p hp => by
        rw [← ((ac p hp).2 _ he).2 _ y, mul_inv_cancel_left]
      refine ⟨γ', x, Set.Subset.antisymm ?_ ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        have u := am _ (Γ.inv_mem he) p (combine_coordinate_families c hp)
        have v := (exists_uniform_adjoint_residual_bound _ he p (combine_coordinate_families c hp)).2
        exact ⟨_, (mem_of_closed_of_elimination c u (am _ he _ u) (z _ u)).1 (by rwa [v]), by rw [← k _ u, v]⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨_, (mem_of_closed_of_elimination c (combine_coordinate_families c hp) (am _ he _ (combine_coordinate_families c hp)) (z _ (combine_coordinate_families c hp))).2 hp, k p (combine_coordinate_families c hp)⟩
    · convert mv _ (Γ.inv_mem hγ) _ (closed_lift_of_closed weierstrass_coordinate_data c) using 1
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨am γ hγ q (combine_coordinate_families c hq), by rw [(exists_uniform_adjoint_residual_bound γ hγ q (combine_coordinate_families c hq)).1]; exact (map_mem_up_iff m c (combine_coordinate_families c hq)).2 hq⟩
      · exact fun h => ⟨_, (map_mem_up_iff m c (am _ (Γ.inv_mem hγ) p h.1)).1 h.2, (exists_uniform_adjoint_residual_bound γ hγ p h.1).2⟩
  have coordinate_extensionality : ∀ W, F.Closed_1 X h_arg_4024 W ↔ F.Closed_1 X (F.exists_valuation_comparison_family fun p => θ (σ p)) W ∧ F.exists_nsmul_mem_lattice_span a Γ W = W := fun W => by
    constructor
    · intro c
      refine ⟨closed_of_separating_functions (combine_coordinate_families c) fun p hp n => ?_, Set.Subset.antisymm ?_ (is_semisimple_ad_of_commuting W (combine_coordinate_families c))⟩
      · obtain ⟨f, hf, z, nz⟩ := exists_vanishing_ne_zero c hp n
        obtain ⟨h, x, y, w⟩ := exists_vanishing_ne_zero (f1 f hf).1 hp fun h => nz h.2
        exact ⟨h, x, fun q hq => y q ⟨combine_coordinate_families c hq, z q hq⟩, w⟩
      · obtain ⟨T, hT, rfl⟩ := c
        rintro _ ⟨γ, hγ, p, hp, rfl⟩
        exact ⟨am γ hγ p hp.1, fun f hf => (f1 f (hT hf)).2 γ hγ p hp.1 (hp.2 f hf)⟩
    · rintro ⟨c, st⟩
      refine closed_of_separating_functions (combine_coordinate_families c) fun p hp n => ?_
      obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := ((ad_mul_vec_eq_inclusion_mul_ad_mul_projection A κ X _).1 W c).2.2
        (((evaluate_relation_family.inter_of_left Γ).image fun γ => a γ⁻¹ p).toFinset) (by
          simp only [Set.Finite.mem_toFinset]
          rintro _ ⟨γ, hγ, rfl⟩
          exact ⟨am _ (Γ.inv_mem hγ.2) p hp, fun h => n (st.subset ⟨γ, hγ.2, _, h, (exists_uniform_adjoint_residual_bound γ hγ.2 p hp).2.symm⟩)⟩)
      have mm : (fun T => eval (θ T) P) ∈ F.exists_valuation_comparison_family θ := ⟨k, P, hP, fun _ => trivial, rfl⟩
      obtain ⟨f, hf, e⟩ := f2 _ mm
      refine ⟨f, hf, fun q hq => (e q (combine_coordinate_families c hq)).2 ⟨1, Γ.one_mem, by rw [(ac q (combine_coordinate_families c hq)).1]; exact z q hq⟩,
        fun h => ?_⟩
      obtain ⟨γ, hγ, h⟩ := (e p hp).1 h
      obtain ⟨γ', x, y, w⟩ := group_action_of_lie_data _ (Γ.inv_mem hγ)
      have := (vanishes_iff_of_homogeneous_elimination mm (w _ (am γ hγ p hp))).2 h
      rw [← ((ac p hp).2 γ hγ).2 _ (Γ.mul_mem (Γ.inv_mem y) (Γ.inv_mem hγ)), inv_mul_cancel_right] at this
      exact nz _ ((Set.Finite.mem_toFinset _).2 ⟨γ', ⟨x, y⟩, rfl⟩) this
  have uniform_bound_self_adjoint_integral_matrix : ∀ D ⊆ X, F.exists_nsmul_mem_lattice_span a Γ {p ∈ X | σ p ∈ up X' θ σ D} = F.exists_nsmul_mem_lattice_span a Γ D := fun D s => by
    refine Set.Subset.antisymm ?_ fun q ⟨γ, x, p, hp, e⟩ => ⟨γ, x, p, ⟨s hp, m p (s hp), p, hp, homogeneous_elimination_refl _⟩, e⟩
    rintro _ ⟨γ, hγ, q, ⟨hq, -, p, hp, e⟩, rfl⟩
    obtain ⟨δ, hδ, rfl⟩ := sep p (s hp) q hq e
    exact ⟨γ * δ, Γ.mul_mem hγ hδ, p, hp, (((ac p (s hp)).2 δ hδ).2 γ hγ).symm⟩
  intro V is_adic_complete_span_singleton
  refine ⟨((coordinate_extensionality V).1 is_adic_complete_span_singleton).1, fun W₀ o => ?_⟩
  obtain ⟨⟨W, tez_100, twm_100, analytic_tensor_entry⟩, invariant_period_coefficient⟩ := PolynomialMatrix_4.GroupActions.subalgebra_orbit_invariance
    (is_subalgebra_orbit_image := fun S => F.Closed_1 X (F.exists_valuation_comparison_family fun p => θ (σ p)) S ∧ h_arg_2979 (up X' θ σ S)) (h_arg_2979 := h_arg_9081) coordinate_extensionality n1 h_arg_9220 ac tendsto_coeff_sum_smul
    (fun S ⟨c, s⟩ γ hγ => by
      obtain ⟨D, hD, e⟩ := (s1 _ (lattice_span_locus_mono S (combine_coordinate_families c))).1 s
      have c' := (tendsto_coeff_sum_smul S c).2 γ hγ
      refine ⟨c', (s1 _ (lattice_span_locus_mono _ (combine_coordinate_families c'))).2 ⟨_, (dX D hD).2 γ hγ, Set.Subset.antisymm ?_ ?_⟩⟩
      · rintro T ⟨x, _, ⟨q, hq, rfl⟩, t, ht, y⟩
        obtain ⟨-, p, hp, z⟩ := e.subset ((map_mem_up_iff m c (combine_coordinate_families c hq)).2 hq)
        obtain ⟨u, hu, w⟩ := nm γ hγ p ((dX D hD).1 hp) q (combine_coordinate_families c hq) z
        exact ⟨x, _, ⟨p, hp, rfl⟩, t * u, mul_ne_zero ht hu, by rw [y, w, mul_smul]⟩
      · rintro T ⟨x, _, ⟨p, hp, rfl⟩, y⟩
        have u := (dX D hD).1 hp
        exact ⟨x, _, ⟨p, (map_mem_up_iff m c u).1 (e.symm.subset ⟨m p u, p, hp, homogeneous_elimination_refl _⟩), rfl⟩, y⟩)
    (fun S' => (s0 S').trans ⟨fun ⟨D, hD, e⟩ => by
        have s := (s1 _ (lattice_span_locus_mono D (dX D hD).1)).2 ⟨D, hD, rfl⟩
        refine ⟨_, ⟨exists_prime_le_of_derivative_det_not_mem m (subgroup_image_eq_orbit.1 _ s).1, by rwa [up_preimage_eq m (subgroup_image_eq_orbit.1 _ s).1 (lattice_span_locus_mono D (dX D hD).1)]⟩, ?_⟩
        rw [e, hs D (dX D hD).1, uniform_bound_self_adjoint_integral_matrix D (dX D hD).1],
      fun ⟨S, ⟨c, s⟩, e⟩ => by
        obtain ⟨D, hD, e'⟩ := (s1 _ (lattice_span_locus_mono S (combine_coordinate_families c))).1 s
        exact ⟨D, hD, by rw [e, hs D (dX D hD).1, ← uniform_bound_self_adjoint_integral_matrix D (dX D hD).1, ← e', dyadic_weighted_fiber_estimate S c]⟩⟩) h_arg_2036 is_adic_complete_span_singleton o
  have tr := fun W => closed_set_transfer hy no subgroup_image_eq_orbit h_arg_9220 h_arg_2036 sY ((coordinate_extensionality V).1 is_adic_complete_span_singleton).1 (W := W)
  refine ⟨⟨_, tr W tez_100, by rw [dyadic_weighted_fiber_estimate W tez_100.1.1, hs W (combine_coordinate_families tez_100.1.1), twm_100], fun D hD h => ?_⟩, fun p hp => ?_⟩
  · have c := (subgroup_image_eq_orbit.1 _ h.1.1).1
    have e := up_preimage_eq m c (lattice_span_locus_mono D (dX D hD).1)
    rw [hs D (dX D hD).1, ← uniform_bound_self_adjoint_integral_matrix D (dX D hD).1]
    exact analytic_tensor_entry _ (is_least_closed_of_image hy tez_100.1.1 (exists_prime_le_of_derivative_det_not_mem m c) (by rwa [e]))
  · obtain ⟨W, x, y, z⟩ := invariant_period_coefficient p hp
    exact ⟨_, tr W x, (map_mem_up_iff m x.1.1 (combine_coordinate_families x.1.1 y)).2 y, (K.NaturalArithmetic_4.trdeg_quotient_of_ker_aeval hy x.1.1).symm.trans z⟩
end differentiable_function_integral_estimate.subfield_descent
