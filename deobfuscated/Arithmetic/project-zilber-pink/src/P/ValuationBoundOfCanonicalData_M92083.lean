import P.RationalBoxApproximation_M64158

set_option autoImplicit false
namespace differential_continuity_condition.intermediate_field_matrix_condition_8
open Matrix differential_continuity_condition.OrthogonalCoordinateConditions Set
open SiegelGeometry hiding Closed_1 matrix_domain_condition exists_convex_interpolation_data dim local_derivation_defect domain_pair_condition witt_lift_matrix_differential_condition matrix_differential_condition_5 filtered_piece_le_homogeneous_image dyadic_derivation_condition IsForm_1 DifferentiablePointGerm
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → WittCoordinateLift g → WittCoordinateLift g} {j : G → WittCoordinateLift g → ℂ} {w : ℕ}

theorem valuation_bound_of_canonical_data (l1 : coefficientNorm_1) (d : ApproximateRootTranslations 𝔥 a j w) {τ : WittCoordinateLift g} (h : τ ∈ exists_uniform_specialization_bounds 𝔥) : SmallRangeSequence 𝔥 τ :=
  ⟨h.1, d.sp, h.2.elim fun Y u => (((l1 g).1 τ h.1).2.2.2.2 Y).1 u.2 ▸ u.1⟩

theorem closed_iff_separated_by_functions {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} :
    Closed_1 X 𝓕 W ↔ W ⊆ X ∧ ∀ τ ∈ X, τ ∉ W → ∃ f ∈ 𝓕, f τ ≠ 0 ∧ ∀ σ ∈ W, f σ = 0 :=
  ⟨fun ⟨T, t, e⟩ => ⟨fun _ u => (e.subset u).1, fun τ h n => by_contra fun c => n (e.superset ⟨h, fun f hf =>
    by_contra fun u => c ⟨f, t hf, u, fun σ v => (e.subset v).2 f hf⟩⟩)⟩,
  fun ⟨h1, h2⟩ => ⟨{f ∈ 𝓕 | ∀ σ ∈ W, f σ = 0}, fun _ u => u.1, Set.ext fun τ => ⟨fun u => ⟨h1 u, fun f v => v.2 τ u⟩,
    fun u => by_contra fun n => (h2 τ u.1 n).elim fun f v => v.2.1 (u.2 f ⟨v.1, v.2.2⟩)⟩⟩⟩

theorem matrix_map_action_mul_1 (d : ApproximateRootTranslations 𝔥 a j w) (δ γ : G) {τ : WittCoordinateLift g} (h : τ ∈ exists_uniform_specialization_bounds 𝔥) : a (δ * γ) τ = a δ (a γ τ) :=
  (((d.mul τ h).2 γ).2 δ).1
theorem action_mem_domain (d : ApproximateRootTranslations 𝔥 a j w) (γ : G) {τ : WittCoordinateLift g} (h : τ ∈ exists_uniform_specialization_bounds 𝔥) : a γ τ ∈ exists_uniform_specialization_bounds 𝔥 := ((d.mul τ h).2 γ).1
theorem inv_action_action_eq_self (d : ApproximateRootTranslations 𝔥 a j w) (γ : G) {τ : WittCoordinateLift g} (h : τ ∈ exists_uniform_specialization_bounds 𝔥) : a γ⁻¹ (a γ τ) = τ := by
  rw [← matrix_map_action_mul_1 d _ _ h, inv_mul_cancel, (d.mul τ h).1]
theorem action_inv_cancel_of_approximate_translations (d : ApproximateRootTranslations 𝔥 a j w) (γ : G) {τ : WittCoordinateLift g} (h : τ ∈ exists_uniform_specialization_bounds 𝔥) : a γ (a γ⁻¹ τ) = τ := by
  rw [← matrix_map_action_mul_1 d _ _ h, mul_inv_cancel, (d.mul τ h).1]
theorem invariant_iff_forall_mem (d : ApproximateRootTranslations 𝔥 a j w) {Γ : Subgroup G} {W : Set (WittCoordinateLift g)} (h : W ⊆ exists_uniform_specialization_bounds 𝔥) :
    exists_nsmul_mem_lattice_span a Γ W = W ↔ ∀ γ ∈ Γ, ∀ τ ∈ W, a γ τ ∈ W :=
  ⟨fun e γ u τ v => e.subset ⟨γ, u, τ, v, rfl⟩, fun e => Subset.antisymm (fun _ ⟨γ, u, τ, v, x⟩ => x ▸ e γ u τ v)
    fun τ v => ⟨1, Γ.one_mem, τ, v, (d.mul τ (h v)).1.symm⟩⟩

theorem integral_mvpoly_mem_range (l1 : coefficientNorm_1) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : F.prime_level_subgroup_1) : matrix_norm_hypothesis := by
  intro sum_mul_vec_smul filtered_independent_frame matrix_norm_bound_of_independence isi_100 g 𝔥 G _ a j w G₀ M 𝒯 st Γ hΓ W
  classical
  have d := st.exists_limit_polynomial_system
  refine ⟨fun h => ?_, fun ⟨h, hs⟩ => ?_⟩ <;> obtain ⟨h1, h2⟩ := closed_iff_separated_by_functions.1 h
  · refine ⟨closed_iff_separated_by_functions.2 ⟨h1, fun τ hτ n => ?_⟩, (invariant_iff_forall_mem d h1).2 fun γ u τ v => by_contra fun n => ?_⟩
    · obtain ⟨f, ⟨k, f1⟩, f2, map_ring_bifiltration_exp_mul_exp⟩ := h2 τ hτ n
      obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := st.field_tower_polynomial_criterion
      obtain ⟨T, t1, t2⟩ := hB.exists_bounded_eliminant_of_invariant_family τ hτ.1
      obtain ⟨e, b, e0, r⟩ := filtered_independent_frame g 𝔥 G a j w G₀ M 𝒯 st f ⟨k, f1.holo, fun γ u => f1.inv γ (hΓ u), f1.scaled_span_pow_mul_mem⟩ T t1
      obtain ⟨galois_valuation_estimate, e1, -⟩ := (polynomial_matrix_data_5 g τ).2.1 𝔥 (valuation_bound_of_canonical_data l1 d hτ)
      have c := sum_mul_vec_smul g M 𝒯 st.field_tower_polynomial_criterion 𝔥 τ galois_valuation_estimate b _ (e1 ▸ r)
      rw [← e1] at c
      obtain ⟨f', u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := (closed_iff_separated_by_functions.1 c).2 τ hτ fun u => mul_ne_zero t2 (pow_ne_zero e f2) u.2
      exact ⟨f', u1, mem_subfield_of_algebraic_sequence, fun σ v => triple_sub_one_mul_eq_zero σ ⟨h1 v, mul_eq_zero_of_right _ ((pow_eq_zero_iff e0.ne').2 (map_ring_bifiltration_exp_mul_exp σ v))⟩⟩
    · obtain ⟨f, ⟨k, f1⟩, f2, map_ring_bifiltration_exp_mul_exp⟩ := h2 _ (action_mem_domain d γ (h1 v)) n
      exact f2 ((f1.inv γ u τ (h1 v)).trans (mul_eq_zero_of_right _ (map_ring_bifiltration_exp_mul_exp τ v)))
  refine closed_iff_separated_by_functions.2 ⟨h1, fun τ hτ n => ?_⟩
  obtain ⟨Λ, group_action_of_lie_data, -, hΛ⟩ := matrix_norm_bound_of_independence g 𝔥 G a j w G₀ M 𝒯 st
  obtain ⟨s, hq⟩ : ∃ s : Finset Γ, ∀ γ : Γ, ∃ γ' ∈ s, (QuotientGroup.mk γ'.1⁻¹ : G ⧸ Λ) = QuotientGroup.mk γ.1⁻¹ :=
    ⟨(toFinite (univ : Set (G ⧸ Λ))).toFinset.image (Function.invFun fun γ : Γ => (QuotientGroup.mk γ.1⁻¹ : G ⧸ Λ)),
      fun γ => ⟨_, Finset.mem_image_of_mem _ ((Finite.mem_toFinset _).2 (mem_univ _)), Function.invFun_eq
        (f := fun γ : Γ => (QuotientGroup.mk γ.1⁻¹ : G ⧸ Λ)) ⟨γ, rfl⟩⟩⟩
  obtain ⟨h, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := ((ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ _ (exists_uniform_specialization_bounds 𝔥) (number_field_evaluation_estimate M)).1 W h).2.2 (s.image fun γ => a γ.1 τ) fun σ v => by
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 v
    exact ⟨action_mem_domain d _ hτ, fun u => n (inv_action_action_eq_self d γ.1 hτ ▸ (invariant_iff_forall_mem d h1).1 hs _ (Γ.inv_mem γ.2) _ u)⟩
  obtain ⟨f, ⟨k, f1⟩, f2⟩ := hΛ h u1
  obtain ⟨f', v1, v2⟩ := (isi_100 g 𝔥 G a j w d Λ f ⟨k, f1⟩).2 group_action_of_lie_data Γ
  refine ⟨f', v1, fun z => ?_, fun σ v => (v2 σ (h1 v)).2 ⟨1, Γ.one_mem, by
    rw [(d.mul σ (h1 v)).1]; exact (f2 σ (h1 v)).2 (mem_subfield_of_algebraic_sequence σ v)⟩⟩
  obtain ⟨γ, x1, deformed_anticommutator⟩ := (v2 τ hτ).1 z
  obtain ⟨γ', mixed_anticommutator_eq_scaled_delta, y2⟩ := hq ⟨γ, x1⟩
  have := f1.inv _ (QuotientGroup.eq.1 y2) _ (action_mem_domain d γ hτ)
  rw [deformed_anticommutator, mul_zero, ← matrix_map_action_mul_1 d _ _ hτ, inv_inv, inv_mul_cancel_right] at this
  exact triple_sub_one_mul_eq_zero _ (Finset.mem_image_of_mem _ mixed_anticommutator_eq_scaled_delta) ((f2 _ (action_mem_domain d _ hτ)).1 this)

end differential_continuity_condition.intermediate_field_matrix_condition_8
