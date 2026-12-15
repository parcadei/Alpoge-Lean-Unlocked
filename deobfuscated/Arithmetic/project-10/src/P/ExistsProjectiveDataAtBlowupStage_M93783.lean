module
public import P.GradedWittAction_M02900

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialExpansion
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K] {N : ℝ}

theorem derivative_eq_zero_of_weight_ge {I : Mat_100 dep} (hI : N ≤ finrank_adjoin_le_card_of_galois_labels p 1 I) (Q : uniform_projective_property p dep K N) : D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨b, hb, hab⟩ := exists_support_of_derivative_support ha
  have h1 : finrank_adjoin_le_card_of_galois_labels p 1 b = finrank_adjoin_le_card_of_galois_labels p 1 (a + I) := by rw [label_weight_eq_vector_weight, label_weight_eq_vector_weight, hab, refinement_add]
  have h2 := mem_weighted_submodule_iff_support.1 Q.2 b hb
  have h3 := degree_nonneg_of_effective (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [support_partial_degree_add] at h1
  linarith

theorem prime_le_weight_of_refinement {I : Mat_100 dep} {l : ι} (h : p ^ dep l ≤ exists_ring_maps_with_nilpotent_images p I l) : (p : ℝ) ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [adjoint_weight_one_eq_sum]
  refine le_trans ?_ (Finset.single_le_sum (fun l _ => by simp only [Pi.one_apply]; positivity) (Finset.mem_univ l))
  have h' : (p : ℝ) ^ dep l ≤ exists_ring_maps_with_nilpotent_images p I l := by exact_mod_cast h
  rw [Pi.one_apply, one_mul, le_div_iff₀ (pow_pos hp _), mul_comm]
  exact mul_le_mul_of_nonneg_right h' hp.le

section image
variable {A : Type} [CommRing A] [Algebra K A] {T : Pol_101 A dep} {ν : ι → ℕ → A}

theorem restrict_support_witt_character (h : WittCharacter p T) (hν : ∀ l i, ν l i ∈ weighted_polynomial_span p K T (Pi.single l (p ^ i)))
    (hT : GradedWittAction p K ν T) (ε : A →ₗ[K] height_parameter_space p dep K N) (hε : ∀ I, ε (T.coeff I) = eval_two_relation_of_algebraic_coefficients p K N I) (S : (ι → ℕ) → Prop) :
    (restrictSupport K {a : Mat_100 dep | S (exists_valuation_between_finsets p a)}).map (ε.comp (gen dep K ν).toLinearMap) =
      exists_bounded_integral_polynomial p dep K N (restrictSupport K {a : Mat_100 dep | ¬ S (exists_ring_maps_with_nilpotent_images p a)}) := by
  rw [restrict_support_kernel]
  apply le_antisymm
  · rw [restrictSupport_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine (Submodule.map_span_le ε _ _).2 ?_ ⟨_, witt_mem_weighted_span h hν a, rfl⟩
    rintro _ ⟨I, hI, rfl⟩
    rw [hε]
    exact Submodule.subset_span ⟨I, fun h => h (hI ▸ ha), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    obtain ⟨φ, hφ, h_loc_17302⟩ := hT I
    refine ⟨φ, restrictSupport_mono K (fun a ha => ?_) hφ, ?_⟩
    · rw [Set.mem_ofPred_eq, show exists_valuation_between_finsets p a = exists_ring_maps_with_nilpotent_images p I from ha]
      exact not_not.1 hI
    · rw [LinearMap.comp_apply, h_loc_17302, hε]
end image

variable (p K N) in
def projective_family_criterion : Module.End K (uniform_projective_property p dep K N) →ₗ[K] height_parameter_space p dep K N := LinearMap.llcomp K _ _ _ (eval_two_relation_of_algebraic_coefficients p K N 0)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem functional_mul_eq_dual_map (u u' : Module.End K (uniform_projective_property p dep K N)) :
    projective_family_criterion p K N (u * u') = u'.dualMap (projective_family_criterion p K N u) := rfl

theorem exists_projective_data_at_blowup_stage [CharP K p] [Infinite K] {c : ℕ → ℕ} (hc : WittExponentialCoefficients p c) (hN : N ≤ p) :
    ∃ π : Pol_101 K dep →ₗ[K] height_parameter_space p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : Mat_100 dep | S (exists_valuation_between_finsets p a)}).map π =
        exists_bounded_integral_polynomial p dep K N (restrictSupport K {a : Mat_100 dep | ¬ S (exists_ring_maps_with_nilpotent_images p a)})) ∧
      ∀ (z : ι → ℤ) (B M : Submodule K (Pol_101 K dep)), B.map π = exists_bounded_integral_polynomial p dep K N M →
        (B.map (LinearMap.mulLeft K (integer_weight_polynomial p dep c K z))).map π =
          exists_bounded_integral_polynomial p dep K N (M.comap (trdeg_of_independent_coordinate_polynomials dep K (integer_witt_lift p K z)).toLinearMap) := by
  obtain ⟨t, ht, h_loc_6324, trace_bound_of_entry_bounds⟩ := regular_polynomial_representation (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, h_loc_21738, com_102⟩ := ht.exists_periodic_model
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have house_zero_2 : ∀ I l i, dep l ≤ i → p ^ i ≤ exists_ring_maps_with_nilpotent_images p I l → T.coeff I = 0 := fun I l i hi h => by
    apply hf
    rw [h_loc_21738, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [h_loc_6324]
    exact derivative_eq_zero_of_weight_ge (hN.trans (prime_le_weight_of_refinement ((Nat.pow_le_pow_right hp1 hi).trans h))) Q
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, height_bound_prod⟩ := hT.exists_witt_coefficients_of_support_bound hc K (Finset.univ.sup dep) fun I l => house_zero_2 I l _ (hM l)
  have h_loc_5653 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact house_zero_2 I l i hi (by rw [hI, Pi.single_eq_same])
  have hgr : GradedWittAction p K ν T := height_bound_prod ▸ graded_witt_action_sum hp h_loc_5653 _
  have hε : ∀ I, ((projective_family_criterion p K N).comp f.toLinearMap) (T.coeff I) = eval_two_relation_of_algebraic_coefficients p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h_loc_21738, expansion_eq_div_coeff, ← constant_coeff_atlas_polynomial (p := p), ← h_loc_6324]
    rfl
  refine ⟨_, restrict_support_witt_character hT hν hgr _ hε, fun z B M hB => ?_⟩
  have he : f (gen dep K ν (integer_weight_polynomial p dep c K z)) = val t (integer_witt_lift p K z) := by
    rw [witt_coordinate_factorial_bound hc.zero h_loc_5653 hM, ← height_bound_prod, ← com_102, WittCoordinateLift.map_integer_witt_lift]
  have hinv : ∀ y y' : WittCoordinateLift p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' h Q => by
    apply Subtype.ext
    rw [trace_bound_of_entry_bounds, trace_bound_of_entry_bounds, ← period_uniformization_add, h, period_action_zero, AlgHom.id_apply]
  rw [← polynomial_image_comparison (trace_bound_of_entry_bounds (integer_witt_lift p K z)) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, functional_mul_eq_dual_map]

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialExpansion
