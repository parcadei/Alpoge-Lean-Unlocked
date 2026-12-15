import P.GeneralPosition_M55112

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace scaled_corrections_mem_valuation_subring

def pow_100 (N : ℕ) : upper_half_plane_relation g ℤ →+* upper_half_plane_relation g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem congruent_iff_eq_add_smul {N : ℕ} {A B : upper_half_plane_relation g ℤ} : congruent_at_prime N A B ↔ pow_100 N A = pow_100 N B := by
  constructor
  · intro h; ext i j
    have := h i j
    rw [Matrix.sub_apply] at this
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).2 this).symm
  · intro h i j
    rw [Matrix.sub_apply]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).1 (congrFun (congrFun h i) j).symm

theorem congruent_at_prime_refl (N : ℕ) (A : upper_half_plane_relation g ℤ) : congruent_at_prime N A A := congruent_iff_eq_add_smul.2 rfl
theorem congruent_at_prime_symm {N : ℕ} {A B : upper_half_plane_relation g ℤ} (h : congruent_at_prime N A B) : congruent_at_prime N B A := congruent_iff_eq_add_smul.2 (congruent_iff_eq_add_smul.1 h).symm
theorem congruent_at_prime_trans {N : ℕ} {A B C : upper_half_plane_relation g ℤ} (h : congruent_at_prime N A B) (h' : congruent_at_prime N B C) : congruent_at_prime N A C :=
  congruent_iff_eq_add_smul.2 ((congruent_iff_eq_add_smul.1 h).trans (congruent_iff_eq_add_smul.1 h'))
theorem congruent_of_dvd {N N' : ℕ} {A B : upper_half_plane_relation g ℤ} (d : N ∣ N') (h : congruent_at_prime N' A B) : congruent_at_prime N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)
theorem congruent_intertwiner_mul {N : ℕ} {A B C D : upper_half_plane_relation g ℤ} (h : congruent_at_prime N A B) (h' : congruent_at_prime N C D) : congruent_at_prime N (A * C) (B * D) := by
  rw [congruent_iff_eq_add_smul] at *; rw [map_mul, map_mul, h, h']

theorem germ_value_mul (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A * B) = exists_derivation_over_algebraic_extension A * exists_derivation_over_algebraic_extension B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem extension_map_one : exists_derivation_over_algebraic_extension (1 : upper_half_plane_relation g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem derivation_matrix_neg (A : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (-A) = -exists_derivation_over_algebraic_extension A := by ext i j; simp [exists_derivation_over_algebraic_extension]
theorem val_mul_inv_val (γ : GermExpressionBound g) : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
theorem inv_val_mul_val (γ : GermExpressionBound g) : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
theorem inverse_matrix_mul_self (γ : GermExpressionBound g) : (exists_derivation_over_algebraic_extension γ.1)⁻¹ = exists_derivation_over_algebraic_extension (γ⁻¹).1 :=
  Matrix.inv_eq_right_inv (by rw [← germ_value_mul, val_mul_inv_val, extension_map_one])

section
variable (h2 : nondegenerate_matrix_conditions)
include h2
theorem arithmetic_action_block_formula (γ : upper_half_plane_relation g ℤ) : arithmeticAction_1 γ = upper_half_plane_action (exists_derivation_over_algebraic_extension γ) := funext fun τ => (h2 g).1 γ τ
theorem matrix_action_mem_of_maps_le (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : arithmeticAction_1 γ.1 τ ∈ exi_130 g := by
  rw [arithmetic_action_block_formula h2]; exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).1
theorem matrix_mul_action_eq_comp_apply (δ γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : arithmeticAction_1 (δ * γ).1 τ = arithmeticAction_1 δ.1 (arithmeticAction_1 γ.1 τ) := by
  simp only [arithmetic_action_block_formula h2]
  have : exists_derivation_over_algebraic_extension (δ * γ).1 = exists_derivation_over_algebraic_extension δ.1 * exists_derivation_over_algebraic_extension γ.1 := germ_value_mul _ _
  rw [this]
  exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).2.2 _ ((h2 g).2.1 δ).1
theorem one_matrix_action (τ : WittCoordinateLift g) : arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ := by
  rw [arithmetic_action_block_formula h2]
  have : exists_derivation_over_algebraic_extension (1 : GermExpressionBound g).1 = 1 := extension_map_one
  rw [this]; exact ((h2 g).2.2.1 τ).1
theorem inverse_arithmetic_action_cancel (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : arithmeticAction_1 (γ⁻¹).1 (arithmeticAction_1 γ.1 τ) = τ := by
  rw [← matrix_mul_action_eq_comp_apply h2 _ _ h, inv_mul_cancel, one_matrix_action h2]
theorem inverse_action_action (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : arithmeticAction_1 γ.1 (arithmeticAction_1 (γ⁻¹).1 τ) = τ := by
  rw [← matrix_mul_action_eq_comp_apply h2 _ _ h, mul_inv_cancel, one_matrix_action h2]
theorem exists_equivalent_action {K : ℕ} (ε : GermExpressionBound g) (h : congruent_at_prime K ε.1 1 ∨ congruent_at_prime K ε.1 (-1)) :
    ∃ ε' : GermExpressionBound g, congruent_at_prime K ε'.1 1 ∧ ∀ τ ∈ exi_130 g, arithmeticAction_1 ε'.1 τ = arithmeticAction_1 ε.1 τ := by
  rcases h with h | h
  · exact ⟨ε, h, fun _ _ => rfl⟩
  · let m : GermExpressionBound g := ⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩
    refine ⟨m * ε, ?_, fun τ hτ => ?_⟩
    · have := congruent_intertwiner_mul (congruent_at_prime_refl K (-1 : upper_half_plane_relation g ℤ)) h
      rw [neg_mul_neg, one_mul] at this
      exact this
    · rw [matrix_mul_action_eq_comp_apply h2 _ _ hτ, arithmetic_action_block_formula h2 m.1]
      have : exists_derivation_over_algebraic_extension m.1 = -1 := by rw [← extension_map_one, ← derivation_matrix_neg]
      rw [this]; exact ((h2 g).2.2.1 _).2
theorem arithmetic_action_mul_image (δ γ : GermExpressionBound g) {X : Set (WittCoordinateLift g)} (h : X ⊆ exi_130 g) :
    arithmeticAction_1 (δ * γ).1 '' X = arithmeticAction_1 δ.1 '' (arithmeticAction_1 γ.1 '' X) := by
  rw [Set.image_image]; exact Set.image_congr fun τ hτ => matrix_mul_action_eq_comp_apply h2 _ _ (h hτ)
theorem auxiliary_space_one (X : Set (WittCoordinateLift g)) : arithmeticAction_1 (1 : GermExpressionBound g).1 '' X = X := by
  rw [Set.image_congr fun τ _ => one_matrix_action h2 τ, Set.image_id']
theorem iterate_scalar_relation (γ : GermExpressionBound g) {X : Set (WittCoordinateLift g)} (h : X ⊆ exi_130 g) : arithmeticAction_1 γ.1 '' X ⊆ exi_130 g := by
  rintro _ ⟨τ, hτ, rfl⟩; exact matrix_action_mem_of_maps_le h2 γ (h hτ)
theorem inverse_action_image_eq {γ : GermExpressionBound g} {X Y : Set (WittCoordinateLift g)} (h : X ⊆ exi_130 g) (e : arithmeticAction_1 γ.1 '' X = Y) :
    arithmeticAction_1 (γ⁻¹).1 '' Y = X := by
  rw [← e, ← arithmetic_action_mul_image h2 _ _ h, inv_mul_cancel, auxiliary_space_one h2]
theorem subset_group_saturation (Γ : Subgroup (GermExpressionBound g)) (X : Set (WittCoordinateLift g)) : X ⊆ mem_of_iterate_smul_relation Γ X :=
  fun τ h => ⟨1, Γ.one_mem, τ, h, (one_matrix_action h2 τ).symm⟩
theorem period_domain_image_eq {Γ : Subgroup (GermExpressionBound g)} {γ : GermExpressionBound g} (hγ : γ ∈ Γ) {X : Set (WittCoordinateLift g)} (h : X ⊆ exi_130 g) :
    mem_of_iterate_smul_relation Γ (arithmeticAction_1 γ.1 '' X) = mem_of_iterate_smul_relation Γ X := by
  ext τ; constructor
  · rintro ⟨δ, hδ, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨δ * γ, Γ.mul_mem hδ hγ, y, hy, (matrix_mul_action_eq_comp_apply h2 _ _ (h hy)).symm⟩
  · rintro ⟨δ, hδ, y, hy, rfl⟩
    refine ⟨δ * γ⁻¹, Γ.mul_mem hδ (Γ.inv_mem hγ), _, ⟨y, hy, rfl⟩, ?_⟩
    rw [← matrix_mul_action_eq_comp_apply h2 _ _ (h hy), inv_mul_cancel_right]
theorem finite_arithmetic_orbit_images (Γ : Subgroup (GermExpressionBound g)) (hΓ : Γ.FiniteIndex) {X : Set (WittCoordinateLift g)} (h : X ⊆ exi_130 g) :
    {Z | ∃ γ : GermExpressionBound g, Z = mem_of_iterate_smul_relation Γ (arithmeticAction_1 γ.1 '' X)}.Finite := by
  refine (Set.finite_range fun q : GermExpressionBound g ⧸ Γ => mem_of_iterate_smul_relation Γ (arithmeticAction_1 (q.out⁻¹).1 '' X)).subset ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul Γ γ⁻¹
  refine ⟨QuotientGroup.mk γ⁻¹, ?_⟩
  simp only [hδ, _root_.mul_inv_rev, inv_inv]
  rw [arithmetic_action_mul_image h2 _ _ h, period_domain_image_eq h2 (Γ.inv_mem δ.2) (iterate_scalar_relation h2 γ h)]
theorem move (h12 : continuous_polynomial_condition_36) (γ : GermExpressionBound g) (𝔩 : Lie g) : ∃ h_arg_6425 : Lie g, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_6425 ∧
    Module.finrank ℚ h_arg_6425 = Module.finrank ℚ 𝔩 ∧ ∀ τ ∈ exi_130 g, (lie_subspace_compatible 𝔩 τ → lie_subspace_compatible h_arg_6425 (arithmeticAction_1 γ.1 τ)) ∧
      (ultrafilter_bounded 𝔩 τ → ultrafilter_bounded h_arg_6425 (arithmeticAction_1 γ.1 τ)) ∧ arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ = analytic_sequence_of_auxiliary_hypotheses h_arg_6425 (arithmeticAction_1 γ.1 τ) ∧
      dyadic_quadratic_valuation_bound h_arg_6425 (arithmeticAction_1 γ.1 τ) = dyadic_quadratic_valuation_bound 𝔩 τ := by
  obtain ⟨a, -, c⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨h_arg_6425, h⟩ := a 𝔩
  obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses⟩ := c 𝔩 h_arg_6425 h
  refine ⟨h_arg_6425, h, c1, fun τ hτ => ?_⟩
  rw [arithmetic_action_block_formula h2]
  exact ⟨(curve_point_vanishing_of_fiber_hypotheses τ hτ).1, (curve_point_vanishing_of_fiber_hypotheses τ hτ).2.1, (curve_point_vanishing_of_fiber_hypotheses τ hτ).2.2.2⟩
end

theorem orbit_locus_mono (Γ : Subgroup (GermExpressionBound g)) {X Y : Set (WittCoordinateLift g)} (h : X ⊆ Y) : mem_of_iterate_smul_relation Γ X ⊆ mem_of_iterate_smul_relation Γ Y := by
  rintro _ ⟨γ, hγ, y, hy, rfl⟩; exact ⟨γ, hγ, y, h hy, rfl⟩
theorem analytic_sequence_subset_cone (𝔩 : Lie g) (τ : WittCoordinateLift g) : analytic_sequence_of_auxiliary_hypotheses 𝔩 τ ⊆ exi_130 g := fun _ h => h.1

theorem galois_level_compatibility_translate (h4 : height_condition) {ρ : ℂ ≃+* ℂ} {a b : WittCoordinateLift g} {u : ℕ → upper_half_plane_relation g ℤ} (m : GaloisLevelCompatibility ρ a b u) (δ : GermExpressionBound g)
    (h : congruent_at_prime 4 δ.1 1 ∨ congruent_at_prime 4 δ.1 (-1)) : GaloisLevelCompatibility ρ a (arithmeticAction_1 δ.1 b) fun N => δ.1 * u N :=
  (h4 g).1 ρ (RingEquiv.refl ℂ) a b _ u _ m ((h4 g).2 δ b m.tgt h)
theorem galois_level_compatibility_mul_right (h4 : height_condition) {ρ : ℂ ≃+* ℂ} {a b : WittCoordinateLift g} {u : ℕ → upper_half_plane_relation g ℤ} (ha : a ∈ exi_130 g) (δ : GermExpressionBound g)
    (h : congruent_at_prime 4 δ.1 1 ∨ congruent_at_prime 4 δ.1 (-1)) (m : GaloisLevelCompatibility ρ (arithmeticAction_1 δ.1 a) b u) : GaloisLevelCompatibility ρ a b fun N => u N * δ.1 :=
  (h4 g).1 (RingEquiv.refl ℂ) ρ a _ b _ u ((h4 g).2 δ a ha h) m
theorem conjugate_orbit_of_dvd {ρ : ℂ ≃+* ℂ} {a b x y : WittCoordinateLift g} {u : ℕ → upper_half_plane_relation g ℤ} (m : GaloisLevelCompatibility ρ a b u) {N N' : ℕ} (h0 : 0 < N')
    (d : N ∣ N') (h : conjugate_orbit_condition ρ u N' x y) : conjugate_orbit_condition ρ u N x y := by
  obtain ⟨v, mv, c⟩ := h
  exact ⟨v, mv, congruent_at_prime_trans (mv.cyclotomic_exponents_compatible N N' h0 d) (congruent_at_prime_trans (congruent_of_dvd d c) (congruent_at_prime_symm (m.cyclotomic_exponents_compatible N N' h0 d)))⟩
theorem conjugate_orbit_of_galois_compatibility {ρ : ℂ ≃+* ℂ} {a b : WittCoordinateLift g} {u : ℕ → upper_half_plane_relation g ℤ} (m : GaloisLevelCompatibility ρ a b u) (N : ℕ) : conjugate_orbit_condition ρ u N a b :=
  ⟨u, m, congruent_at_prime_refl _ _⟩

theorem congruent_one_or_neg_one {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (l : Sig_100 g M 𝒯) {γ : GermExpressionBound g} (h : γ ∈ trace_span_of_paired_scalars g M) :
    congruent_at_prime (2 * M) γ.1 1 ∨ congruent_at_prime (2 * M) γ.1 (-1) := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, b⟩ := l
  exact b.symplectic_phase_eq γ h
theorem trace_span_congruent_one_or_neg_one {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (l : Sig_100 g M 𝒯) {γ : GermExpressionBound g} (h : γ ∈ trace_span_of_paired_scalars g M) :
    congruent_at_prime 4 γ.1 1 ∨ congruent_at_prime 4 γ.1 (-1) :=
  (congruent_one_or_neg_one l h).imp (congruent_of_dvd (l.2.1.mul_left 2)) (congruent_of_dvd (l.2.1.mul_left 2))

theorem exists_small_relation_of_card_bound {α : Type} {𝒳 : Set α} (f : 𝒳.Finite) (P : α → ℕ → Prop)
    (hP : ∀ Y n n', 0 < n' → n ∣ n' → P Y n' → P Y n) (h : ∀ n, 0 < n → ∃ Y ∈ 𝒳, P Y n) :
    ∃ Y ∈ 𝒳, ∀ n, 0 < n → P Y n := by
  by_contra hc
  have : ∀ Y, ∃ n, 0 < n ∧ (Y ∈ 𝒳 → ¬ P Y n) := fun Y => by
    by_contra h'
    push Not at h'
    exact hc ⟨Y, (h' 1 one_pos).1, fun n hn => (h' n hn).2⟩
  choose n hn using this
  have hp : 0 < ∏ Y ∈ f.toFinset, n Y := Finset.prod_pos fun Y _ => (hn Y).1
  obtain ⟨Y, hY, h_loc_19448⟩ := h _ hp
  exact (hn Y).2 hY (hP Y _ _ hp (Finset.dvd_prod_of_mem n (f.mem_toFinset.2 hY)) h_loc_19448)

theorem scaled_product_span (M : ℕ) : (fun _ => 1 : WittCoordinateLift g → ℂ) ∈ level_function_space M :=
  ⟨0, 1, isHomogeneous_one _ _, fun _ => trivial, by simp⟩
theorem mul_mem_level {M : ℕ} {f f' : WittCoordinateLift g → ℂ} (h : f ∈ level_function_space M) (h' : f' ∈ level_function_space M) :
    (fun τ => f τ * f' τ) ∈ level_function_space M := by
  obtain ⟨k, P, hP, -, rfl⟩ := h
  obtain ⟨k', P', hP', -, rfl⟩ := h'
  exact ⟨k + k', P * P', hP.mul hP', fun _ => trivial, by simp⟩
theorem closed_zero_locus {𝓕 : Set (WittCoordinateLift g → ℂ)} {f : WittCoordinateLift g → ℂ} (h : f ∈ 𝓕) : Closed_1 𝓕 {τ ∈ exi_130 g | f τ = 0} :=
  ⟨{f}, Set.singleton_subset_iff.2 h, by simp⟩
theorem closed_subset_domain_1 {𝓕 : Set (WittCoordinateLift g → ℂ)} {W : Set (WittCoordinateLift g)} (h : Closed_1 𝓕 W) : W ⊆ exi_130 g := by
  obtain ⟨T, -, rfl⟩ := h; exact fun _ h => h.1

theorem finite_family_vanishing_dichotomy {M : ℕ} {B : Set (WittCoordinateLift g)} (hB : B ⊆ exi_130 g) (ne : B.Nonempty)
    (minimal_relation_of_independent_eval : ∀ f ∈ level_function_space M, ∀ f' ∈ level_function_space M, (∀ τ ∈ B, f τ * f' τ = 0) →
      (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0) {𝒞 : Set (Set (WittCoordinateLift g))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, Closed_1 (level_function_space M) Y) (local_orbit_comparison : B ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, B ⊆ Y := by
  by_contra hc
  have hc' : ∀ Y ∈ 𝒞, ¬ B ⊆ Y := fun Y hY h => hc ⟨Y, hY, h⟩
  have key : ∃ f ∈ level_function_space M, (∀ Y ∈ 𝒞, ∀ τ ∈ Y, f τ = 0) ∧ ¬ ∀ τ ∈ B, f τ = 0 := by
    clear local_orbit_comparison hc
    induction 𝒞, fin using Set.Finite.induction_on with
    | empty => exact ⟨_, scaled_product_span M, by simp, fun h => one_ne_zero (h _ ne.some_mem)⟩
    | @insert Y s _ _ ih =>
      obtain ⟨f, hf, pair_eq_code_of_equality, f1⟩ := ih (fun Z int_109 => cl Z (Set.mem_insert_of_mem _ int_109))
        (fun Z int_109 => hc' Z (Set.mem_insert_of_mem _ int_109))
      obtain ⟨T, hT, e⟩ := cl Y (Set.mem_insert _ _)
      have : ∃ f' ∈ T, ¬ ∀ τ ∈ B, f' τ = 0 := by
        by_contra h
        push Not at h
        exact hc' Y (Set.mem_insert _ _) fun τ hτ => e ▸ ⟨hB hτ, fun f' hf' => h f' hf' τ hτ⟩
      obtain ⟨f', hf', f2⟩ := this
      refine ⟨_, mul_mem_level hf (hT hf'), ?_, fun h => (minimal_relation_of_independent_eval f hf f' (hT hf') h).elim f1 f2⟩
      rintro Z (rfl | int_109) τ hτ
      · rw [e] at hτ; simp [hτ.2 f' hf']
      · simp [pair_eq_code_of_equality Z int_109 τ hτ]
  obtain ⟨f, -, pair_eq_code_of_equality, f1⟩ := key
  exact f1 fun τ hτ => let ⟨Y, hY, h⟩ := local_orbit_comparison hτ; pair_eq_code_of_equality Y hY τ h

end scaled_corrections_mem_valuation_subring
end SiegelGeometry
