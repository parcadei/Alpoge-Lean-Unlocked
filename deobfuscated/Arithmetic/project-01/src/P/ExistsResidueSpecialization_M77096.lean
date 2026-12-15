import P.ReductionAndAtlasHypotheses_M18148

set_option autoImplicit false
noncomputable section

open MvPolynomial Set

namespace ProjectiveVarieties_1.PolynomialDerivation
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem fin {σ : Type} (f : MvPolynomial σ E) : (range f.coeff).Finite :=
  ((f.support.finite_toSet.image f.coeff).insert 0).subset (range_subset_iff.2 fun m =>
    (eq_or_ne (f.coeff m) 0).imp id fun h => ⟨m, mem_support_iff.2 h, rfl⟩)

theorem lift {σ : Type} (A : Subalgebra k E) (f : MvPolynomial σ E) (h : range f.coeff ⊆ A) : ∃ g : MvPolynomial σ A, map (A.val : A →+* E) g = f :=
  ⟨∑ m ∈ f.support, monomial m ⟨f.coeff m, h ⟨m, rfl⟩⟩, by
    rw [map_sum]
    exact (Finset.sum_congr rfl fun m _ => map_monomial _ _ _).trans f.as_sum.symm⟩

theorem exists_residue_specialization (A : Subalgebra k E) (δ : Derivation k E E) (h : ∀ x ∈ A, δ x ∈ A) : ∃ δ' : Derivation k A A, ∀ x : A, (δ' x : E) = δ x :=
  ⟨Derivation.mk' { toFun := fun x => ⟨δ x, h x x.2⟩, map_add' := fun a b => Subtype.ext (map_add δ (a : E) b), map_smul' := fun c a => Subtype.ext (δ.map_smul c (a : E)) }
    fun a b => Subtype.ext (δ.leibniz (a : E) b), fun _ => rfl⟩

theorem padic_etale_realization {N n d a b : ℕ} {A J : Type} [CommRing A] {G : J → is_polynomial_map N A} (h : polynomial_family_bounds n d a b G) : polynomial_family_bounds n d 0 0 G := by
  obtain ⟨h1, h2, e, γ, -, h3⟩ := h
  refine ⟨h1, h2, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one (Fin N) A, fun K _ φ x x0 hx => ?_⟩
  obtain ⟨w, -, li, sp, -⟩ := h3 K φ x x0 hx
  exact ⟨w, 1, li, sp, one_ne_zero, fun _ _ => by simp⟩

theorem map_ratio_generators (tb : arithmetic_valuation_hypothesis) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (F : matrix_coordinate_polynomial s N A) : eval_eq_zero_of_aeval_eq_zero_of_indep φ (exists_ratio_generators d F) = exists_ratio_generators d (map φ F) := by
  obtain ⟨⟨ε, -, hε⟩, -⟩ := tb s N d
  funext β
  ext α
  rw [eval_eq_zero_of_aeval_eq_zero_of_indep, hε, coeff_map, coeff_map, hε]

theorem exists_exponential_counting_parameters {x z ψ w B R v : ℝ} {u u₁ p : ℕ} (hx : 0 ≤ x) (hψ : 0 ≤ ψ) (hw : 0 ≤ w) (h1 : ψ * w = 1) (h2 : w ≤ R)
    (h : x * ψ ^ (u * 1) ≤ (B * R ^ u₁ * (p * v * R)) ^ 1 * z) : x ≤ B * p * R ^ (u₁ + u + 1) * v * z := by
  rw [mul_one, pow_one] at h
  calc x = x * ψ ^ u * w ^ u := by rw [mul_assoc, ← mul_pow, h1, one_pow, mul_one]
    _ ≤ B * R ^ u₁ * (p * v * R) * z * R ^ u :=
      mul_le_mul h (pow_le_pow_left₀ hw h2 u) (pow_nonneg hw u) ((mul_nonneg hx (pow_nonneg hψ u)).trans h)
    _ = _ := by ring
end ProjectiveVarieties_1.PolynomialDerivation

namespace ProjectiveVarieties_1
open PolynomialDerivation
attribute [local irreducible] relation_monomials matrix_action_on_polynomial sum_relation_monomials exists_ratio_generators

theorem finite_algebra_of_boundedness : ReductionAndAtlasHypotheses → arithmetic_valuation_hypothesis_3 → rational_matrix_bound_3 → ValuationRingParametrization → exists_filtered_coordinate_model → bounded_homogeneous_model_criterion → polynomial_coordinate_model_criterion → coordinate_model_compatibility_criterion → indexed_coordinate_model_criterion → extend_family_off_zero_locus → valuation_integrality_condition_7 → Bounded_1 → valued_tower_condition_1 := by
  intro o wed_100 adjoin_image_eq_top_of_base_change weierstrass_invariants_and_torsion_mem pa zero_free_polydisc_iff_ring_bifiltration exists_factorial_unit_bound pu pm sl rel_index_eq_map_mul_ker norm_sq_mul_pow_le_sum_of_squares s N n d a b p E _ _ τ δ F ha hb base exists_iterate_stable_prime_subset inj _
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Alg_100 E).injective
  obtain ⟨u, u', wed_100⟩ := wed_100 N n d
  obtain ⟨el⟩ := o.valuation_integrality_4 s N (N - (n + 1)) d
  obtain ⟨u₁, rel_index_eq_map_mul_ker⟩ := rel_index_eq_map_mul_ker s N n d u u' el
  obtain ⟨t, ht⟩ := ((el.good E ⊤ F exists_iterate_stable_prime_subset.multiadditive_extension).1 ((o.finite_field_condition_2 s N n d a b E F).1 exists_iterate_stable_prime_subset).2.2).2
  have psi_cast_add : coefficient_eval_hom F (el.φ t) ≠ 0 := fun q => zero_ne_one (((congrArg _ q).trans (map_zero _)).symm.trans ht)
  obtain ⟨T₀, f₀, sp⟩ := o.finite_field_of_ideal_conditions N n d a b E _ _ exists_iterate_stable_prime_subset.nice.1
  obtain ⟨⟨m, y, A₀, r₀, hy⟩, -⟩ := weierstrass_invariants_and_torsion_mem Alg_100 E p τ δ (insert (coefficient_eval_hom F (el.φ t))⁻¹ (T₀ ∪ (range F.coeff ∪ ⋃ i, δ i '' range F.coeff))) base
    ((f₀.union ((fin F).union (finite_iUnion fun i => (fin F).image _))).insert _)
  have shi_101 : range y ⊆ A₀ := r₀.gen ▸ Algebra.subset_adjoin
  have pro_100 : ∀ A : Subalgebra Alg_100 E, A₀ ≤ A → ∃ F₁ : matrix_coordinate_polynomial s N A, map (A.val : A →+* E) F₁ = F ∧ eval_eq_zero_of_aeval_eq_zero_of_indep (A.val : A →+* E) (exists_ratio_generators d F₁) = exists_ratio_generators d F ∧ polynomial_family_bounds n d a b (exists_ratio_generators d F₁) := fun A h => by
    obtain ⟨F₁, e⟩ := lift A F fun x m => h (shi_101 (hy (.inr (.inr (.inl m)))))
    have e' := (map_ratio_generators o.exists_ratio_generators (d := d) _ F₁).trans (congrArg _ e)
    exact ⟨F₁, e, e', sp A _ _ Subtype.val_injective (fun x m => ⟨⟨x, h (shi_101 (hy (.inr (.inl m))))⟩, rfl⟩) e'⟩
  obtain ⟨F₀, -, g₀, -, -, e₀, γ₀, can⟩ := pro_100 A₀ le_rfl
  choose δ₀ hδ₀ using fun i => exists_residue_specialization A₀ (δ i) (r₀.keep i)
  let τ₀ : Fin p → A₀ := fun i => ⟨τ i, shi_101 (r₀.mem ⟨i, rfl⟩)⟩
  let y₀ : Fin m → A₀ := fun i => ⟨y i, shi_101 ⟨i, rfl⟩⟩
  obtain ⟨κ, norm_sq_mul_pow_le_sum_of_squares⟩ := norm_sq_mul_pow_le_sum_of_squares Alg_100 E p m A₀ τ₀ δ δ₀ y₀ base r₀ hδ₀ (u₁ + u' + 1)
  obtain ⟨r, L, _, _, _, _, l₀, S₀, x, D, ω, local_exponent_sum_sub_correction⟩ := adjoin_image_eq_top_of_base_change s N n d a b p E τ δ F ha hb base exists_iterate_stable_prime_subset inj m e₀ κ y A₀ _ γ₀ r₀ g₀ can
  obtain ⟨N', d', q, e, q', l, S, G', P, z, is_term_eval_section⟩ := pa Alg_100 E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) exists_iterate_stable_prime_subset.nice.1.1 can local_exponent_sum_sub_correction
  obtain ⟨T₁, f₁, zero_free_polydisc_iff_ring_bifiltration⟩ := zero_free_polydisc_iff_ring_bifiltration Alg_100 E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) exists_iterate_stable_prime_subset.nice.1.1 can local_exponent_sum_sub_correction N' d' q e q' l S G' P z is_term_eval_section
  obtain ⟨T₂, f₂, exists_factorial_unit_bound⟩ := exists_factorial_unit_bound Alg_100 E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) exists_iterate_stable_prime_subset.nice.1.1 can local_exponent_sum_sub_correction N' d' q e q' l S G' P z is_term_eval_section
  obtain ⟨T₃, f₃, pu⟩ := pu Alg_100 E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) exists_iterate_stable_prime_subset.nice.1.1 can local_exponent_sum_sub_correction N' d' q e q' l S G' P z is_term_eval_section
  obtain ⟨h_le_4594, f₄, pm⟩ := pm Alg_100 E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) exists_iterate_stable_prime_subset.nice.1.1 can local_exponent_sum_sub_correction N' d' q e q' l S G' P z is_term_eval_section
  obtain ⟨c, θ, ϑ, ν, eventually_eq_local_chart_test, iter⟩ := wed_100 ⟨N, n, d, N', d', r, q, e, l, S⟩ (PairedCoordinateIndices s N d) (Fin q') rfl rfl rfl
  refine ⟨N', d', r, q, e, q', u, u', l, S, c, θ, ϑ, ν, G', eventually_eq_local_chart_test, is_term_eval_section.pro_100, fun T rational_box_approximation_of_coordinates => ?_⟩
  obtain ⟨Δ, A, h_ne_zero_33, r₁, hT⟩ := (weierstrass_invariants_and_torsion_mem Alg_100 E p τ δ ((T ∪ (T₁ ∪ T₂ ∪ (T₃ ∪ h_le_4594))) ∪ (((⋃ j, range (G' j).coeff) ∪ ⋃ β, range (P.h β).coeff) ∪
    ((⋃ β, range (P.u β).coeff) ∪ ⋃ β, ⋃ i, ⋃ j, range (P.ψ β i j).coeff))) base ((rational_box_approximation_of_coordinates.union ((f₁.union f₂).union (f₃.union f₄))).union
      (((finite_iUnion fun _ => fin _).union (finite_iUnion fun _ => fin _)).union ((finite_iUnion fun _ => fin _).union
        (finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => fin _))))).2 m y A₀ r₀
  simp only [union_subset_iff, iUnion_subset_iff] at hT
  obtain ⟨⟨t0, ⟨t1, t2⟩, matrix_submodule_bound_combined, integral_base_of_positive_level⟩, ⟨c1, c2⟩, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := hT
  have eA : A = Algebra.adjoin Alg_100 (insert (aeval τ Δ)⁻¹ (A₀ : Set E)) := by
    rw [r₁.gen, Fin.range_cons, r₀.gen, Algebra.adjoin_insert_adjoin]
  have h : A₀ ≤ A := fun w m => eA ▸ Algebra.subset_adjoin (.inr m)
  have fg : A.FG := Subalgebra.fg_def.2 ⟨_, finite_range _, r₁.gen.symm⟩
  obtain ⟨F₁, upper_half_plane_twist, g₁, h_arg_12923⟩ := pro_100 A h
  choose δ₁ hδ₁ using fun i => exists_residue_specialization A (δ i) (r₁.keep i)
  choose G₁ h_loc_16674 using fun j => lift A _ (c1 j)
  choose bilinear_indexed_matrix common_divisor_coordinates using fun β => lift A _ (c2 β)
  choose matrix_index_condition map_partial_sum using fun β => lift A _ (curve_point_vanishing_of_fiber_hypotheses β)
  choose h_arg_4447 h_loc_5319 using fun β i j => lift A _ (integer_ring_criterion_of_saturation β i j)
  let P₁ : CompatibleCoordinateModel ⟨N, n, d, N', d', r, q, e, l, S⟩ A := ⟨bilinear_indexed_matrix, matrix_index_condition, h_arg_4447⟩
  have component_mul_projection_apply : P₁.eval_eq_zero_of_aeval_eq_zero_of_indep (A.val : A →+* E) = P := by simp only [CompatibleCoordinateModel.eval_eq_zero_of_aeval_eq_zero_of_indep, P₁, common_divisor_coordinates, map_partial_sum, h_loc_5319]
  have h_loc_19778 : eval_eq_zero_of_aeval_eq_zero_of_indep (A.val : A →+* E) G₁ = G' := funext h_loc_16674
  let τ₁ : Fin p → A := fun i => Subalgebra.inclusion h (τ₀ i)
  let y₁ : Fin m → A := fun i => Subalgebra.inclusion h (y₀ i)
  let y₂ : Fin (m + 1) → A := fun i => ⟨(Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) i, r₁.gen.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have zero_free_polydisc_iff_ring_bifiltration := zero_free_polydisc_iff_ring_bifiltration A τ₁ y₁ _ G₁ P₁ fg t1 (fun _ => rfl) (fun _ => rfl) g₁ h_loc_19778 component_mul_projection_apply
  have exists_injective_matrix_extension : WeightedCoordinateComparison Alg_100 u u' θ ϑ ν (exists_ratio_generators d F₁) G₁ P₁ := ⟨iter, padic_etale_realization h_arg_12923, zero_free_polydisc_iff_ring_bifiltration.1, zero_free_polydisc_iff_ring_bifiltration.2, exists_factorial_unit_bound A τ₁ y₁ _ G₁ P₁ fg t2 (fun _ => rfl) (fun _ => rfl) g₁ h_loc_19778 component_mul_projection_apply⟩
  have m1 : matrix_action_on_polynomial (1 : GL (Fin N) A).val F₁ = F₁ := (o.matrix_action_on_polynomial s N A F₁).1
  obtain ⟨B₁, rel_index_eq_map_mul_ker⟩ := rel_index_eq_map_mul_ker Alg_100 E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ N' d' r q e l S (Fin q') θ ϑ ν F₁ G₁ P₁ 1 exists_injective_matrix_extension
    ((support_map_of_injective F₁ (f := (A.val : A →+* E)) Subtype.val_injective).ge.trans (upper_half_plane_twist.symm ▸ exists_iterate_stable_prime_subset.multiadditive_extension)) (m1.symm ▸ padic_etale_realization h_arg_12923)
  rw [m1] at rel_index_eq_map_mul_ker
  obtain ⟨B, hB⟩ := norm_sq_mul_pow_le_sum_of_squares Δ A h δ₁ _ _ _ u u' θ ϑ ν _ G₁ P₁ (B₁ * p) h_ne_zero_33 eA (fun U Φ sh => (sl Alg_100 E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ U Φ sh).1) exists_injective_matrix_extension
    (pu A τ₁ y₁ _ G₁ P₁ fg matrix_submodule_bound_combined (fun _ => rfl) (fun _ => rfl) g₁ h_loc_19778 component_mul_projection_apply) (pm A τ₁ y₁ _ G₁ P₁ fg integral_base_of_positive_level (fun _ => rfl) (fun _ => rfl) g₁ h_loc_19778 component_mul_projection_apply) fun φ R v maximal_valuation_difference hR => by
      have le : ∀ w : A, (w : E) ∈ range y → ‖φ w‖ ≤ R := fun w ⟨i, e⟩ => (show y₁ i = w from Subtype.ext e) ▸ hR i
      have cf : ∀ α, (F₁.coeff α : E) = F.coeff α := fun α => upper_half_plane_twist ▸ (coeff_map (A.val : A →+* E) F₁ α).symm
      rcases eq_or_ne v 0 with rfl | v0
      · rw [coordinate_condition_iterate, MultilinearMap.map_coord_zero _ 0 (by simp [differentiable_on_fderiv_apply])]
        simp
      have p0 : 0 < p := Nat.pos_of_ne_zero fun e => v0 (funext fun i => (e ▸ i : Fin 0).elim0)
      have w : coefficient_eval_hom F₁ (el.φ t) * ⟨(coefficient_eval_hom F (el.φ t))⁻¹, h (shi_101 (hy (.inl rfl)))⟩ = 1 := Subtype.ext (by
        have := ((o.matrix_action_on_polynomial s N A F₁).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 (el.φ t)
        rw [upper_half_plane_twist] at this
        exact (congrArg (· * _) this.symm).trans (mul_inv_cancel₀ psi_cast_add))
      refine exists_exponential_counting_parameters (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by rw [← norm_mul, ← map_mul, w, map_one, norm_one]) (le _ (hy (.inl rfl)))
        (rel_index_eq_map_mul_ker φ t 1 ![v] R (p * ‖v‖ * R) maximal_valuation_difference (by have := norm_pos_iff.2 v0; positivity) fun α => ⟨le _ (hy (.inr (.inr (.inl ⟨α, (cf α).symm⟩)))), fun i => ?_⟩)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖v‖ * R) fun j _ => ?_).trans_eq (by simp [mul_assoc]))
      rw [norm_mul, Subsingleton.elim i 0]
      exact mul_le_mul (norm_le_pi_norm v j) (le _ (hy (.inr (.inr (.inr (mem_iUnion.2 ⟨j, _, ⟨α, rfl⟩, by rw [hδ₁, cf]⟩)))))) (norm_nonneg _) (norm_nonneg _)
  exact ⟨m + 1, A, τ₁, y₂, δ₁, F₁, G₁, P₁, B, rfl, r₁, t0, hδ₁, upper_half_plane_twist, h_loc_19778, exists_injective_matrix_extension, hB⟩

end ProjectiveVarieties_1
