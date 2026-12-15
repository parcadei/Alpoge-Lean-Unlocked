import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace scheme_condition_holds_3
open AlgebraicGeometry CategoryTheory

theorem boundary_potential_mono_of_dvd {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : InvariantBoundaryPotential β) {M M' : ℕ+}
    (h : M ∣ M') {x : L} (hx : x ∈ β M) : x ∈ β M' := by
  obtain ⟨k, rfl⟩ := h
  exact hβ.mono M k hx

theorem sum_mem_pow_bound {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : InvariantBoundaryPotential β) (K : ℕ+) :
    ∀ (n : ℕ) (x : Fin n → L), (∀ l, x l ∈ β K) → ∑ l, x l ∈ β ((2 * K) ^ n)
  | 0, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero]
    rcases hβ.total 0 with h | h
    · exact h
    · simpa using h
  | n + 1, x, hx => by
    rw [Fin.sum_univ_succ, pow_succ']
    exact hβ.add K _ (x 0) (hx 0) _ (sum_mem_pow_bound hβ K n (fun l => x l.succ) fun l => hx l.succ)

theorem function_field_specialization {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    (p : Spec (.of L) ⟶ X) {n : ℕ} (x y : Fin n → X.functionField) (smul_mixed_monomial_inl zy : Fin n → L)
    (hx : ∀ l, has_rational_function_value p (x l) (smul_mixed_monomial_inl l)) (hy : ∀ l, has_rational_function_value p (y l) (zy l)) :
    has_rational_function_value p (∑ l, x l * y l) (∑ l, smul_mixed_monomial_inl l * zy l) := by
  choose a ha ha' using hx
  choose b hb hb' using hy
  refine ⟨∑ l, a l * b l, ?_, ?_⟩
  · simp [map_sum, map_mul, ha, hb]
  · simp [map_sum, map_mul, ha', hb']

end scheme_condition_holds_3

open AlgebraicGeometry CategoryTheory scheme_condition_holds_3

theorem scheme_condition_holds_3 : uniform_growth_condition_1 := by
  intro _ h_loc_8282 h_arg_13648 h_loc_10260 _ h_ne_79 h_loc_20186 Φ ι κ _ _ W V U S S' h_arg_9666 h_arg_14161 h_integrable_60 h_loc_3583
  have h_mem_1416 : ∀ i j f, ∃ (n : ℕ) (a g' : Fin n → Φ.X.functionField),
      (f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i) →
      (∀ l, IsRegularOn_1 (U j) (a l) ∧ ∃ g : Γ(Φ.T, V i), projective_pullback_compatible Φ.π g (g' l)) ∧
        f = ∑ l, a l * g' l := by
    intro i j f
    by_cases h : f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i
    · obtain ⟨n, a, g', g, hg, hf⟩ := h_loc_20186 Φ.X Φ.T Φ.π Φ.b (U j) (V i) f (h_loc_3583 i j).1
        (h_integrable_60 i).2.1 h.2 ((h_loc_3583 i j).2.2 f h.1)
      exact ⟨n, a, g', fun _ => ⟨fun l => ⟨(hg l).1, g l, (hg l).2⟩, hf⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun h' => absurd h' h⟩
  choose len coef pull hP using h_mem_1416
  let D : ι → κ → Set Φ.X.functionField := fun i j =>
    {f | f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i}
  have hD : ∀ i j, (D i j).Finite := fun i j => (h_loc_3583 i j).2.1.subset fun _ hf => hf.1
  let A : κ → Set Φ.X.functionField := fun j => ⋃ i, ⋃ f ∈ D i j, Set.range (coef i j f)
  let G : ι → Set Φ.X.functionField := fun i => ⋃ j, ⋃ f ∈ D i j, Set.range (pull i j f)
  have hA : ∀ j, (A j).Finite ∧ ∀ a ∈ A j, IsRegularOn_1 (U j) a := by
    refine fun j => ⟨Set.finite_iUnion fun i => (hD i j).biUnion fun f _ => Set.finite_range _,
      fun a ha => ?_⟩
    simp only [A, Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨i, f, hf, l, rfl⟩ := ha
    exact ((hP i j f hf).1 l).1
  have hG : ∀ i, (G i).Finite ∧ ∀ g ∈ G i, IsRegularOn_1 (W i) g := by
    refine fun i => ⟨Set.finite_iUnion fun j => (hD i j).biUnion fun f _ => Set.finite_range _,
      fun a ha => ?_⟩
    simp only [G, Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨j, f, hf, l, rfl⟩ := ha
    obtain ⟨g, h, hh⟩ := ((hP i j f hf).1 l).2
    intro z hz
    rw [← hh]
    exact ((h_loc_8282 Φ.X).2.2 _ h _ z ((h_integrable_60 i).1 hz)).1
  obtain ⟨h_arg_11746, h_arg_8905⟩ : BddAbove (⋃ i, ⋃ j, len i j '' D i j) :=
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => (hD i j).image _).bddAbove
  obtain ⟨exists_symplectic_action_with_shift, hN1⟩ := h_ne_79 Φ.X (Φ.π ≫ Φ.b) ι W (fun i => S i ∪ G i) h_arg_9666 fun i =>
    ⟨(h_integrable_60 i).2.2.1.union (hG i).1, fun f hf => hf.elim ((h_integrable_60 i).2.2.2 f) ((hG i).2 f)⟩
  obtain ⟨N2, hN2⟩ := h_ne_79 Φ.X (Φ.π ≫ Φ.b) κ U A h_arg_14161 hA
  refine ⟨exists_symplectic_action_with_shift * N2 * (2 * (exists_symplectic_action_with_shift * N2 * (exists_symplectic_action_with_shift * N2))) ^ h_arg_11746, fun E _ p β hβ => ?_⟩
  obtain ⟨i, hpi, hpS⟩ := hN1 E p β hβ
  have h_loc_14251 : exists_symplectic_action_with_shift ∣ exists_symplectic_action_with_shift * N2 * (2 * (exists_symplectic_action_with_shift * N2 * (exists_symplectic_action_with_shift * N2))) ^ h_arg_11746 :=
    (dvd_mul_right exists_symplectic_action_with_shift N2).trans (dvd_mul_right _ _)
  refine ⟨i, ⟨hpi, fun f hf => ?_⟩, fun L _ σ q β' hβ' hmaps hq => ?_⟩
  · obtain ⟨z, hz, wed_100⟩ := hpS f (Or.inl hf)
    exact ⟨z, boundary_potential_mono_of_dvd hβ h_loc_14251 hz, wed_100⟩
  obtain ⟨j, h_ne_zero_254, hlo_100⟩ := hN2 L q β' hβ'
  have hpV : combine_projector_height_bounds p ∈ Φ.π ⁻¹ᵁ V i := (h_integrable_60 i).1 hpi
  have hqV : combine_projector_height_bounds q ∈ Φ.π ⁻¹ᵁ V i := by
    have e1 : combine_projector_height_bounds (q ≫ Φ.π) = combine_projector_height_bounds (spec σ ≫ p ≫ Φ.π) := by rw [hq]
    have e2 : combine_projector_height_bounds (q ≫ Φ.π) = Φ.π (combine_projector_height_bounds q) := rfl
    have spe_100 : combine_projector_height_bounds (spec σ ≫ p ≫ Φ.π) = Φ.π (combine_projector_height_bounds (spec σ ≫ p)) := rfl
    have finite_prime_condition_of_max_valuation_diff : combine_projector_height_bounds (spec σ ≫ p) = combine_projector_height_bounds p := ((h_arg_13648 Φ.X E p).2.2 L σ).1
    show Φ.π (combine_projector_height_bounds q) ∈ V i
    rw [← e2, e1, spe_100, finite_prime_condition_of_max_valuation_diff]
    exact hpV
  refine ⟨j, h_ne_zero_254, fun f hf => ?_⟩
  have h_loc_4093 : f ∈ D i j := ⟨hf, ((genericPoint_spec Φ.X).mem_open_set_iff
    (U j ⊓ Φ.π ⁻¹ᵁ V i).isOpen).2 ⟨combine_projector_height_bounds q, trivial, h_ne_zero_254, hqV⟩⟩
  obtain ⟨hreg, hfeq⟩ := hP i j f h_loc_4093
  have ha : ∀ l, ∃ z ∈ β' N2, has_rational_function_value q (coef i j f l) z := fun l =>
    hlo_100 _ (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2 ⟨f, h_loc_4093, Set.mem_range_self l⟩⟩)
  have hg : ∀ l, ∃ z ∈ β' exists_symplectic_action_with_shift, has_rational_function_value q (pull i j f l) z := by
    intro l
    obtain ⟨z, hz, wed_100⟩ := hpS _ (Or.inr
      (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨f, h_loc_4093, Set.mem_range_self l⟩⟩))
    obtain ⟨g, h, hh⟩ := (hreg l).2
    refine ⟨σ z, hmaps exists_symplectic_action_with_shift hz, ?_⟩
    rw [← hh] at wed_100 ⊢
    have s1 := ((h_arg_13648 Φ.X E p).2.1 _ h _ z hpV).1 wed_100
    rw [Scheme.Hom.app_eq_appLE] at s1
    have s2 := (((h_loc_10260 Φ.X _ E).1 p).2.2 Φ.T Φ.π (V i) le_rfl g z hpV).1 s1
    have mul_vec_eq_zero_of_det_ne_zero := (((h_loc_10260 Φ.T (V i) E).1 (p ≫ Φ.π)).2.1 L σ g z s2)
    rw [← hq] at mul_vec_eq_zero_of_det_ne_zero
    have determinant_product_equations_of_pos := (((h_loc_10260 Φ.X _ L).1 q).2.2 Φ.T Φ.π (V i) le_rfl g (σ z) hqV).2 mul_vec_eq_zero_of_det_ne_zero
    rw [← Scheme.Hom.app_eq_appLE] at determinant_product_equations_of_pos
    exact ((h_arg_13648 Φ.X L q).2.1 _ h _ _ hqV).2 determinant_product_equations_of_pos
  choose norm_sub_real_le_one_add_im hza hva using ha
  choose padic_group_element h_mem_2380 h_loc_4404 using hg
  have wed_100 := function_field_specialization q _ _ _ _ hva h_loc_4404
  rw [← hfeq] at wed_100
  refine ⟨∑ l, norm_sub_real_le_one_add_im l * padic_group_element l, ?_, wed_100⟩
  have hlen : len i j f ≤ h_arg_11746 :=
    h_arg_8905 (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, ⟨f, h_loc_4093, rfl⟩⟩⟩)
  refine boundary_potential_mono_of_dvd hβ' ((pow_dvd_pow _ hlen).trans (dvd_mul_left _ _))
    (sum_mem_pow_bound hβ' _ _ _ fun l => hβ'.mul _ _ _ ?_ _ ?_)
  · exact boundary_potential_mono_of_dvd hβ' (dvd_mul_left N2 exists_symplectic_action_with_shift) (hza l)
  · exact boundary_potential_mono_of_dvd hβ' (dvd_mul_right exists_symplectic_action_with_shift N2) (h_mem_2380 l)

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
