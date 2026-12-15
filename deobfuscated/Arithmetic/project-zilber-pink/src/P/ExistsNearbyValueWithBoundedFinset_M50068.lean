import P.ValuationComparisonOfLinearForms_M96277
import P.CurvePointVanishingOfFiberHypotheses_M68198

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open Matrix Complex SiegelGeometry MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
theorem vanishes_iff_of_homogeneous_elimination {f : A → ℂ} (hf : f ∈ F.exists_valuation_comparison_family θ) {a b : A} (h : HomogeneousEliminationData (θ a) (θ b)) : f b = 0 ↔ f a = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, e⟩ := h
  have : eval (θ b) P = s ^ k * eval (θ a) P := by rw [e]; exact scaled_corrections_mem_valuation_subring.eval_homogeneous_mul_2 hP (RingHom.id ℂ) s (θ a)
  simp [this, hs]
omit [Fintype κ] in
theorem combine_coordinate_families {𝓕 : Set (A → ℂ)} {W : Set A} (h : F.Closed_1 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h; exact fun _ h => h.1
theorem mem_of_closed_of_elimination {W : Set A} (h : F.Closed_1 X (F.exists_valuation_comparison_family θ) W) {a b : A} (ha : a ∈ X) (hb : b ∈ X) (p : HomogeneousEliminationData (θ a) (θ b)) :
    b ∈ W ↔ a ∈ W := by
  obtain ⟨T, hT, rfl⟩ := h
  simp only [Set.mem_ofPred_eq, ha, hb, true_and]
  exact forall₂_congr fun f hf => vanishes_iff_of_homogeneous_elimination (hT hf) p
omit [Fintype κ] in
theorem homogeneous_elimination_refl (x : κ → ℂ) : HomogeneousEliminationData x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
omit [Fintype κ] in
theorem closed_of_separating_functions {𝓕 : Set (A → ℂ)} {W : Set A} (s : W ⊆ X)
    (h : ∀ p ∈ X, p ∉ W → ∃ f ∈ 𝓕, (∀ q ∈ W, f q = 0) ∧ f p ≠ 0) : F.Closed_1 X 𝓕 W :=
  ⟨{f ∈ 𝓕 | ∀ q ∈ W, f q = 0}, fun _ h => h.1, Set.ext fun p => ⟨fun m => ⟨s m, fun _ hf => hf.2 p m⟩, fun m =>
    by_contra fun n => let ⟨f, a, b, c⟩ := h p m.1 n; c (m.2 f ⟨a, b⟩)⟩⟩
omit [Fintype κ] in
theorem exists_vanishing_ne_zero {𝓕 : Set (A → ℂ)} {W : Set A} (h : F.Closed_1 X 𝓕 W) {p : A} (hp : p ∈ X) (n : p ∉ W) :
    ∃ f ∈ 𝓕, (∀ q ∈ W, f q = 0) ∧ f p ≠ 0 := by
  obtain ⟨T, hT, rfl⟩ := h
  by_contra c
  exact n ⟨hp, fun f hf => by_contra fun z => c ⟨f, hT hf, fun q hq => hq.2 f hf, z⟩⟩
theorem exists_nearby_value_with_bounded_finset (ne : ∀ p ∈ X, θ p ≠ 0) {p : A} (hp : p ∈ X) : F.Closed_1 X (F.exists_valuation_comparison_family θ) {q ∈ X | HomogeneousEliminationData (θ p) (θ q)} := by
  refine closed_of_separating_functions (fun _ h => h.1) fun q hq n => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne p hp)
  have : ∃ j, θ p i * θ q j - θ p j * θ q i ≠ 0 := by
    by_contra c
    push Not at c
    have e : θ q = (θ q i / θ p i) • θ p := funext fun j => by
      have h0 : θ p i ≠ 0 := hi
      rw [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination c j
    exact n ⟨hq, _, fun z => ne q hq (by rw [e, z, zero_smul]), e⟩
  obtain ⟨j, hj⟩ := this
  refine ⟨_, ⟨1, C (θ p i) * MvPolynomial.X j - C (θ p j) * MvPolynomial.X i,
    (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _), fun _ => trivial, rfl⟩, ?_, by simpa using hj⟩
  rintro t ⟨-, s, -, e⟩
  simp [e]; ring
theorem closed_preimage_of_valuation_comparison {a : A → A} (m : ∀ p ∈ X, a p ∈ X) (ζ : κ → ℂ) (π : κ → κ)
    (h : ∀ p ∈ X, HomogeneousEliminationData (fun k => ζ k * θ p (π k)) (θ (a p))) {W : Set A} (c : F.Closed_1 X (F.exists_valuation_comparison_family θ) W) :
    F.Closed_1 X (F.exists_valuation_comparison_family θ) {p ∈ X | a p ∈ W} := by
  refine closed_of_separating_functions (fun _ h => h.1) fun p hp n => ?_
  obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := exists_vanishing_ne_zero c (m p hp) fun h => n ⟨hp, h⟩
  have e : ∀ q ∈ X, eval (θ (a q)) P = 0 ↔ eval (θ q) (eval₂ C (fun c => C (ζ c) * MvPolynomial.X (π c)) P) = 0 := by
    intro q hq
    obtain ⟨s, hs, e⟩ := h q hq
    have e1 : eval (θ (a q)) P = s ^ k * eval (fun k => ζ k * θ q (π k)) P := by
      rw [e]; exact scaled_corrections_mem_valuation_subring.eval_homogeneous_mul_2 hP (RingHom.id ℂ) s _
    have e2 : eval (θ q) (eval₂ C (fun c => C (ζ c) * MvPolynomial.X (π c)) P) = eval (fun k => ζ k * θ q (π k)) P := by
      rw [eval₂_comp_left, eval, coe_eval₂Hom]
      congr 1
      · ext r; simp
      · funext c; simp
    simp [e1, e2, hs]
  exact ⟨_, ⟨1 * k, _, hP.eval₂ _ _ (fun r => isHomogeneous_C _ _) fun c => isHomogeneous_C_mul_X _ _,
    fun _ => trivial, rfl⟩, fun q hq => (e q hq.1).1 (z _ hq.2), fun h => nz ((e p hp).2 h)⟩
end

section
variable {A A' κ : Type} [Fintype κ] {X : Set A} (X' : Set A') (θ : A' → κ → ℂ) (σ : A → A')
def up (W : Set A) : Set A' := {T ∈ X' | ∃ p ∈ W, HomogeneousEliminationData (θ (σ p)) (θ T)}
variable {X' θ σ}
omit [Fintype κ] in
theorem exists_prime_le_of_derivative_det_not_mem (m : ∀ p ∈ X, σ p ∈ X') {W' : Set A'} (c : F.Closed_1 X' (F.exists_valuation_comparison_family θ) W') :
    F.Closed_1 X (F.exists_valuation_comparison_family fun p => θ (σ p)) {p ∈ X | σ p ∈ W'} := by
  refine closed_of_separating_functions (fun _ h => h.1) fun p hp n => ?_
  obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := exists_vanishing_ne_zero c (m p hp) fun h => n ⟨hp, h⟩
  exact ⟨_, ⟨k, P, hP, fun _ => trivial, rfl⟩, fun q hq => z _ hq.2, nz⟩
theorem map_mem_up_iff (m : ∀ p ∈ X, σ p ∈ X') {W : Set A} (c : F.Closed_1 X (F.exists_valuation_comparison_family fun p => θ (σ p)) W) {p : A} (hp : p ∈ X) :
    σ p ∈ up X' θ σ W ↔ p ∈ W :=
  ⟨fun ⟨_, _, hq, h⟩ => (mem_of_closed_of_elimination c (combine_coordinate_families c hq) hp h).2 hq, fun h => ⟨m p hp, p, h, homogeneous_elimination_refl _⟩⟩
theorem up_preimage_eq (m : ∀ p ∈ X, σ p ∈ X') {W' : Set A'} (c : F.Closed_1 X' (F.exists_valuation_comparison_family θ) W') (s : W' ⊆ up X' θ σ X) :
    up X' θ σ {p ∈ X | σ p ∈ W'} = W' :=
  Set.ext fun T => ⟨fun ⟨a, p, hp, h⟩ => (mem_of_closed_of_elimination c (m p hp.1) a h).2 hp.2, fun h =>
    let ⟨a, p, hp, e⟩ := s h; ⟨a, p, ⟨hp, (mem_of_closed_of_elimination c (m p hp) a e).1 h⟩, e⟩⟩
theorem closed_lift_of_closed (weierstrass_coordinate_data : F.Closed_1 X' (F.exists_valuation_comparison_family θ) (up X' θ σ X)) {W : Set A}
    (c : F.Closed_1 X (F.exists_valuation_comparison_family fun p => θ (σ p)) W) : F.Closed_1 X' (F.exists_valuation_comparison_family θ) (up X' θ σ W) := by
  refine closed_of_separating_functions (fun _ h => h.1) fun T hT n => ?_
  by_cases h : T ∈ up X' θ σ X
  · obtain ⟨-, p, hp, e⟩ := h
    obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := exists_vanishing_ne_zero c hp fun h => n ⟨hT, p, h, e⟩
    have m : (fun T => eval (θ T) P) ∈ F.exists_valuation_comparison_family θ := ⟨k, P, hP, fun _ => trivial, rfl⟩
    exact ⟨_, m, fun _ ⟨_, q, hq, e⟩ => (vanishes_iff_of_homogeneous_elimination m e).2 (z q hq), fun h => nz ((vanishes_iff_of_homogeneous_elimination m e).1 h)⟩
  · obtain ⟨f, hf, z, nz⟩ := exists_vanishing_ne_zero weierstrass_coordinate_data hT h
    exact ⟨f, hf, fun q ⟨a, p, hp, e⟩ => z q ⟨a, p, combine_coordinate_families c hp, e⟩, nz⟩

theorem fin (n1 : F.exists_symplectic_action_with_shift) (power_growth_estimate_of_le_pow : F.complex_binary_matrix) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : F.prime_level_subgroup_1) (le_pow_of_exponent_le : F.zilber_pink_height_bound_8) (tr : analytic_derivative_condition_23) {G : Type} [Group G] {a : G → A → A}
    {Γ : Subgroup G} {h_arg_2979 : Set A' → Prop} {h_arg_4024 : Set (A → ℂ)} {h_arg_9081 : Set A → Prop} {R : A → A → Prop} {N : ℕ}
    (no : F.NoetherianHeightHypotheses X' (F.exists_valuation_comparison_family θ)) (subgroup_image_eq_orbit : F.zilber_pink_height_bound_2 X' (F.exists_valuation_comparison_family θ) h_arg_2979) (op : F.witt_lift_matrix_differential_condition X' (F.exists_valuation_comparison_family θ) h_arg_2979)
    (ne : ∀ T ∈ X', θ T ≠ 0) (m : ∀ p ∈ X, σ p ∈ X') (sY : h_arg_2979 (up X' θ σ X))
    (lift_radius : F.dim X' (F.exists_valuation_comparison_family θ) (up X' θ σ X) = N)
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
    SmallParameterValuation X h_arg_4024 h_arg_9081 R N := by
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
  obtain ⟨h_arg_9220, h_arg_2036, h_arg_1575, op₁⟩ := tr A A' X (F.exists_valuation_comparison_family fun p => θ (σ p))
    (fun S => F.Closed_1 X (F.exists_valuation_comparison_family fun p => θ (σ p)) S ∧ h_arg_2979 (up X' θ σ S)) X' _ h_arg_2979 (up X' θ σ) no subgroup_image_eq_orbit ⟨total_degree_X_and_coeff_le_one _, sY⟩
    (fun W W₁ => by ext T; simp only [up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [up]) ⟨fun W c => ⟨closed_lift_of_closed weierstrass_coordinate_data c, lattice_span_locus_mono W (combine_coordinate_families c)⟩, fun W c W₁ c₁ e => by rw [← dyadic_weighted_fiber_estimate W c, e, dyadic_weighted_fiber_estimate W₁ c₁],
      fun W' c => ⟨_, exists_prime_le_of_derivative_det_not_mem m c.1, up_preimage_eq m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := exists_prime_le_of_derivative_det_not_mem m (no.union _ _ (closed_lift_of_closed weierstrass_coordinate_data c) (closed_lift_of_closed weierstrass_coordinate_data c₁))
      simp only [Set.mem_union, and_or_left, Set.ofPred_or] at this
      rwa [dyadic_weighted_fiber_estimate W c, dyadic_weighted_fiber_estimate W₁ c₁] at this)
    (by simpa using exists_prime_le_of_derivative_det_not_mem m no.empty) (fun _ => Iff.rfl)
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
  obtain ⟨h_arg_11603, -, h_arg_2035, h_arg_5881, h_arg_5061⟩ := le_pow_of_exponent_le A G a Γ X _ h_arg_4024
    (fun S => F.Closed_1 X (F.exists_valuation_comparison_family fun p => θ (σ p)) S ∧ h_arg_2979 (up X' θ σ S)) h_arg_9081 h_arg_9220 ac tendsto_coeff_sum_smul coordinate_extensionality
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
        exact ⟨D, hD, by rw [e, hs D (dX D hD).1, ← uniform_bound_self_adjoint_integral_matrix D (dX D hD).1, ← e', dyadic_weighted_fiber_estimate S c]⟩⟩) h_arg_2036
  have h_loc_18639 := h_arg_5061 (op₁ fun V h _ => op V h)
  refine ⟨⟨fun p hp => ?_, fun W c => (hs W (combine_coordinate_families c)).trans ((coordinate_extensionality W).1 c).2, h_arg_5881.1, ?_, h_arg_5881.2⟩, h_loc_18639,
    power_growth_estimate_of_le_pow A X h_arg_4024 h_arg_9081 h_arg_11603 h_arg_5881 h_loc_18639⟩
  · have sp := Set.singleton_subset_iff.2 hp
    rw [hs _ sp]
    have c := exists_nearby_value_with_bounded_finset (θ := fun p => θ (σ p)) (fun q h => ne _ (m q h)) hp
    refine ⟨(coordinate_extensionality _).2 ⟨?_, Set.Subset.antisymm ?_ (is_semisimple_ad_of_commuting _ ?_)⟩, ⟨p, is_semisimple_ad_of_commuting _ sp rfl⟩, fun Y Z exists_residue_unit_generator prime_dvd_of_deriv_eq_zero_of_residue_eq_zero h => ?_⟩
    · convert ((n1 A X _ h_arg_9220).2.2.1 _ (tendsto_coeff_sum_smul _ c).1 (by rintro _ ⟨γ, x, rfl⟩; exact (tendsto_coeff_sum_smul _ c).2 γ x)).1 using 1
      rw [← uniform_bound_self_adjoint_integral_matrix _ sp]
      ext q
      constructor
      · rintro ⟨γ, x, t, ⟨y, -, _, rfl, z⟩, e⟩
        exact ⟨_, ⟨γ, x, rfl⟩, t, ⟨y, z⟩, e.symm⟩
      · rintro ⟨_, ⟨γ, x, rfl⟩, t, ⟨y, z⟩, e⟩
        exact ⟨γ, x, t, ⟨y, m t y, p, rfl, z⟩, e.symm⟩
    · rintro _ ⟨γ, x, _, ⟨δ, y, _, rfl, rfl⟩, rfl⟩
      exact ⟨γ * δ, Γ.mul_mem x y, _, rfl, (((ac _ hp).2 δ y).2 γ x).symm⟩
    · rintro _ ⟨γ, x, _, rfl, rfl⟩; exact am γ x _ hp
    · have k : ∀ Y, F.Closed_1 X h_arg_4024 Y → p ∈ Y → F.exists_nsmul_mem_lattice_span a Γ {p} ⊆ Y := fun Y c h q ⟨γ, x, t, y, e⟩ =>
        ((coordinate_extensionality Y).1 c).2.subset ⟨γ, x, t, y ▸ h, e⟩
      exact (h (is_semisimple_ad_of_commuting _ sp rfl)).imp (k Y exists_residue_unit_generator) (k Z prime_dvd_of_deriv_eq_zero_of_residue_eq_zero)
  · have := ((n1 A' X' _ no).2.2.2.2 _ (subgroup_image_eq_orbit.1 _ sY)).1
    rw [lift_radius, ← h_arg_1575, ← h_arg_2035] at this
    exact this
end

end is_admissible_matrix.subfield_descent
