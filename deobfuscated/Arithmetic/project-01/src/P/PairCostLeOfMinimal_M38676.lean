import P.BalancedIndicesEstimate_M33612

set_option autoImplicit false

namespace NumberFieldPolynomials_1.SchemeSetting_1
open Finset

variable {r m : ℕ}

theorem exists_pair_of_nonzero_coefficients {f g : Fin r → ℝ} {k l : Fin r} (exists_compatible_local_transform : k ≠ l) (h : ∀ x, x ≠ k → x ≠ l → f x = g x)
    (hle : ∑ x, f x ≤ ∑ x, g x) : f k + f l ≤ g k + g l := by
  have := Fintype.sum_eq_add (f := fun x => g x - f x) k l exists_compatible_local_transform fun x hx => by rw [h x hx.1 hx.2, sub_self]
  rw [sum_sub_distrib] at this
  linarith

theorem pair_cost_le_of_minimal {τ₀ : Fin r ⊕ Fin r ≃ Fin (m + 3)} {D : Fin (m + 3) → Fin (m + 3) → ℝ}
    (stable_subspace_of_commuting_span : ∀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3), paired_edge_weight τ₀ D ≤ paired_edge_weight τ D) {k l : Fin r} (exists_compatible_local_transform : k ≠ l) :
    D (τ₀ (.inl k)) (τ₀ (.inr k)) + D (τ₀ (.inl l)) (τ₀ (.inr l)) ≤
        D (τ₀ (.inl k)) (τ₀ (.inr l)) + D (τ₀ (.inl l)) (τ₀ (.inr k)) ∧
      D (τ₀ (.inl k)) (τ₀ (.inr k)) + D (τ₀ (.inl l)) (τ₀ (.inr l)) ≤
        D (τ₀ (.inl k)) (τ₀ (.inl l)) + D (τ₀ (.inr k)) (τ₀ (.inr l)) := by
  constructor
  · have := exists_pair_of_nonzero_coefficients exists_compatible_local_transform (fun x hk hl => by simp [Equiv.swap_apply_of_ne_of_ne, hk, hl])
      (stable_subspace_of_commuting_span ((Equiv.swap (.inr k) (.inr l)).trans τ₀))
    simpa [Equiv.swap_apply_of_ne_of_ne] using this
  · have := exists_pair_of_nonzero_coefficients exists_compatible_local_transform (fun x hk hl => by simp [Equiv.swap_apply_of_ne_of_ne, hk, hl])
      (stable_subspace_of_commuting_span ((Equiv.swap (.inr k) (.inl l)).trans τ₀))
    simpa [Equiv.swap_apply_of_ne_of_ne, exists_compatible_local_transform, exists_compatible_local_transform.symm] using this

theorem symmetric_pairing_estimate (hr : 5 ≤ r) (τ₀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (p : Fin (m + 2) → Fin (m + 3))
    (hi lo : Fin (m + 3) × Fin (m + 3)) (D : Fin (m + 3) → Fin (m + 3) → ℝ) {κ Λ : ℝ} (hκ : 0 ≤ κ)
    (symm : ∀ i j, D i j = D j i) (diag : ∀ i j k, D i i ≤ D j k) (top : ∀ i j, D i j ≤ Λ)
    (nonproportional_of_distinct_unit_residues : ∀ j, j ≠ 0 → D 0 j = Λ) (exists_adic_ultraproduct_field : ∀ i j k, D i k ≤ max (D i j) (D j k) + κ)
    (stable_subspace_of_commuting_span : ∀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3), paired_edge_weight τ₀ D ≤ paired_edge_weight τ D)
    (mab_100 : ∀ (k : Fin (m + 2)) j, j < k.succ → D k.succ (p k) ≤ D k.succ j)
    (hlo : lo.1 ≠ lo.2) (hhi : hi.1 ≠ 0 ∧ hi.2 ≠ 0) :
    -(32 * r ^ 4 * κ) ≤ gram_form_eq_quadratic_of_sum τ₀ τ p hi lo D := by
  classical
  have hcard : (Fintype.card (Fin (m + 3) × Fin (m + 3)) : ℝ) * (2 * κ * (4 * r ^ 2)) = 32 * r ^ 4 * κ := by
    rw [Fintype.card_prod, Fintype.card_fin, ← card_coordinate_extension τ]
    push_cast
    ring
  rw [← hcard]
  refine linear_functional_bound_of_thresholds _ D (by linarith) (by positivity) (gram_form_ones_eq_zero τ₀ τ p hi lo) top
    (fun t => gram_form_of_unit_bounds (by omega) τ₀ τ p hi lo _ (fun _ _ => residual_algebraic_independence_nonneg _ _) fun _ _ => finite_density_le_one _ _) ?_
  rintro t ht ⟨a, b, hab⟩ field_tower_derivation_property_of_uniformity
  have trans : ∀ {i j k}, D i j ≤ t → D j k ≤ t → D i k ≤ t := fun {i j k} h1 h2 =>
    (field_tower_derivation_property_of_uniformity i k).resolve_right fun h => by linarith [exists_adic_ultraproduct_field i j k, max_le h1 h2]
  let s : Setoid (Fin (m + 3)) := ⟨fun i j => D i j ≤ t, fun i => (diag i a b).trans hab, fun h => by rwa [symm], trans⟩
  let S : Quotient s → Finset (Fin (m + 3)) := fun β => univ.filter fun i => Quotient.mk s i = β
  have hS : ∀ β i, i ∈ S β ↔ Quotient.mk s i = β := fun β i => by simp [S]
  have combine_arithmetic_bounds : ∀ {β i j}, i ∈ S β → j ∈ S β → D i j ≤ t := fun {β i j} hi hj =>
    Quotient.exact (s := s) (((hS β i).1 hi).trans ((hS β j).1 hj).symm)
  have nonvanishing_on_closed_ball_of_frequently : ∀ {β i j}, i ∈ S β → D i j ≤ t → j ∈ S β := fun {β i j} hi h =>
    (hS β j).2 ((Quotient.sound (s := s) h).symm.trans ((hS β i).1 hi))
  have hsum : (fun i j => algebraic_independent_of_adjoin_eq_top t (D i j)) =
      ∑ β, fun i j => (if i ∈ S β then (1 : ℝ) else 0) * (if j ∈ S β then 1 else 0) := by
    funext i j
    simp only [Finset.sum_apply, hS, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, algebraic_independent_of_adjoin_eq_top]
    exact if_congr ⟨fun h => (Quotient.sound (s := s) h).symm, fun h => Quotient.exact (s := s) h.symm⟩ rfl rfl
  rw [hsum, map_sum]
  refine sum_nonpos fun β _ => balanced_pairing_comparison hr τ₀ τ p hi lo (S β) (fun k l hk hl => ?_)
    (fun k hk j hj hlt => nonvanishing_on_closed_ball_of_frequently hk ((mab_100 k j hlt).trans (combine_arithmetic_bounds hk hj))) (fun h0 j hj => ?_) hlo hhi
  · by_contra exists_compatible_local_transform
    have key : ∀ u u' v v', u ∈ S β → u' ∉ S β → v ∈ S β → v' ∉ S β → D u v + D u' v' < D u u' + D v v' := by
      intro u u' v v' hu hu' wed_100 hv'
      have h1 := (field_tower_derivation_property_of_uniformity u u').resolve_left fun h => hu' (nonvanishing_on_closed_ball_of_frequently hu h)
      have h2 := (field_tower_derivation_property_of_uniformity v v').resolve_left fun h => hv' (nonvanishing_on_closed_ball_of_frequently wed_100 h)
      have h3 := combine_arithmetic_bounds hu wed_100
      have h4 := exists_adic_ultraproduct_field u' u v'
      have h5 := exists_adic_ultraproduct_field u v v'
      rw [symm u' u] at h4
      rw [max_eq_right (by linarith)] at h5
      rcases le_total (D u u') (D u v') with h | h
      · rw [max_eq_right h] at h4; linarith
      · rw [max_eq_left h] at h4; linarith
    obtain ⟨e1, e2⟩ := pair_cost_le_of_minimal stable_subspace_of_commuting_span exists_compatible_local_transform
    by_cases h1 : τ₀ (.inl k) ∈ S β <;> by_cases h2 : τ₀ (.inl l) ∈ S β
    · linarith [key _ (τ₀ (.inr k)) _ (τ₀ (.inr l)) h1 (by tauto) h2 (by tauto)]
    · linarith [key _ (τ₀ (.inr k)) (τ₀ (.inr l)) _ h1 (by tauto) (by tauto) h2, symm (τ₀ (.inr k)) (τ₀ (.inl l)),
        symm (τ₀ (.inr l)) (τ₀ (.inl l))]
    · linarith [key (τ₀ (.inr k)) _ _ (τ₀ (.inr l)) (by tauto) h1 h2 (by tauto), symm (τ₀ (.inr k)) (τ₀ (.inl l)),
        symm (τ₀ (.inr k)) (τ₀ (.inl k))]
    · linarith [key (τ₀ (.inr k)) _ (τ₀ (.inr l)) _ (by tauto) h1 (by tauto) h2, symm (τ₀ (.inr k)) (τ₀ (.inl k)),
        symm (τ₀ (.inr l)) (τ₀ (.inl l))]
  · by_contra hj0
    linarith [combine_arithmetic_bounds h0 hj, nonproportional_of_distinct_unit_residues j hj0]

end NumberFieldPolynomials_1.SchemeSetting_1
