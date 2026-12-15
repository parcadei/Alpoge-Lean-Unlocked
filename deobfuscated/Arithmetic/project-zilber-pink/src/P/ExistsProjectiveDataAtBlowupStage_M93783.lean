module
public import P.GradedWittAction_M02900

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialExpansion
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type}
  [Field K] {N : ℝ}

theorem derivative_eq_zero_of_weight_ge {I : Mat_100 dep} (hI : N ≤ finrank_adjoin_le_card_of_galois_labels p 1 I) (Q : uniform_projective_property p dep K N) : D p K I Q = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
  obtain ⟨b, hb, hab⟩ := exists_support_of_derivative_support ha
  refine (mem_weighted_submodule_iff_support.1 Q.2 b hb).not_ge (hI.trans ?_)
  rw [label_weight_eq_vector_weight 1 b, hab, ← refinement_add, ← label_weight_eq_vector_weight, support_partial_degree_add]
  exact le_add_of_nonneg_left (degree_nonneg_of_effective (fun _ => zero_le_one) a)

theorem prime_le_weight_of_refinement {I : Mat_100 dep} {l : ι} (h : p ^ dep l ≤ exists_ring_maps_with_nilpotent_images p I l) : (p : ℝ) ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hh : (p : ℝ) ^ dep l ≤ exists_ring_maps_with_nilpotent_images p I l := by exact_mod_cast h
  simp only [adjoint_weight_one_eq_sum, Pi.one_apply, one_mul]
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => by positivity) (Finset.mem_univ l))
  rw [le_div_iff₀ (pow_pos hp _)]
  nlinarith [mul_le_mul_of_nonneg_right hh hp.le]

section image
variable {A : Type} [CommRing A] [Algebra K A] {T : Pol_101 A dep} {ν : ι → ℕ → A}

theorem restrict_support_witt_character (h : WittCharacter p T) (hν : ∀ l i, ν l i ∈ weighted_polynomial_span p K T (Pi.single l (p ^ i)))
    (hT : GradedWittAction p K ν T) (ε : A →ₗ[K] height_parameter_space p dep K N) (hε : ∀ I, ε (T.coeff I) = eval_two_relation_of_algebraic_coefficients p K N I)
    (S : (ι → ℕ) → Prop) :
    (restrictSupport K {a : Mat_100 dep | S (exists_valuation_between_finsets p a)}).map (ε.comp (gen dep K ν).toLinearMap) =
      exists_bounded_integral_polynomial p dep K N (restrictSupport K {a : Mat_100 dep | ¬ S (exists_ring_maps_with_nilpotent_images p a)}) := by
  rw [restrict_support_kernel]
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [restrictSupport_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine (Submodule.span_le.2 ?_ : weighted_polynomial_span p K T (exists_valuation_between_finsets p a) ≤
      (Submodule.span K (eval_two_relation_of_algebraic_coefficients p K N '' {I : Mat_100 dep | ¬ S (exists_ring_maps_with_nilpotent_images p I)}ᶜ)).comap ε)
      (witt_mem_weighted_span h hν a)
    rintro _ ⟨I, hI, rfl⟩
    exact Submodule.mem_comap.2 (Submodule.subset_span ⟨I, fun hn => hn (hI ▸ ha), (hε I).symm⟩)
  · rintro _ ⟨I, hI, rfl⟩
    obtain ⟨φ, hφ, h_loc_17302⟩ := hT I
    refine ⟨φ, restrictSupport_mono K (fun a (ha : exists_valuation_between_finsets p a = exists_ring_maps_with_nilpotent_images p I) => ?_) hφ, ?_⟩
    · show S (exists_valuation_between_finsets p a)
      exact ha ▸ not_not.1 hI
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
  have h_mem_2162 : (p : A) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (algebraMap K A) (CharP.cast_eq_zero K p)
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have house_zero_2 : ∀ I l i, dep l ≤ i → p ^ i ≤ exists_ring_maps_with_nilpotent_images p I l → T.coeff I = 0 := fun I l i hi hle => by
    have exists_weighted_homogeneous_monic_relation := hN.trans (prime_le_weight_of_refinement ((Nat.pow_le_pow_right hp1 hi).trans hle))
    refine hf ((h_loc_21738 I).trans ((LinearMap.ext fun Q => Subtype.ext ?_).trans (map_zero f).symm))
    exact (h_loc_6324 I Q).trans (derivative_eq_zero_of_weight_ge exists_weighted_homogeneous_monic_relation Q)
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, height_bound_prod⟩ := hT.exists_witt_coefficients_of_support_bound hc K (Finset.univ.sup dep) fun I l => house_zero_2 I l _ (hM l)
  have h_loc_5653 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    have hbot : weighted_polynomial_span p K T (Pi.single l (p ^ i)) = ⊥ := Submodule.span_eq_bot.2
      fun _ ⟨I, hI, e⟩ => e.trans (house_zero_2 I l i hi (by simp [hI]))
    simpa [hbot] using hν l i
  have hgr : GradedWittAction p K ν T := height_bound_prod ▸ graded_witt_action_sum h_mem_2162 h_loc_5653 _
  have hε : ∀ I, ((projective_family_criterion p K N).comp f.toLinearMap) (T.coeff I) = eval_two_relation_of_algebraic_coefficients p K N I := by
    intro I
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h_loc_21738, expansion_eq_div_coeff,
      ← constant_coeff_atlas_polynomial (p := p) I (Q : Pol_101 K dep), ← h_loc_6324]
    rfl
  refine ⟨_, restrict_support_witt_character hT hν hgr _ hε, fun z B M hB => ?_⟩
  have he : f (gen dep K ν (integer_weight_polynomial p dep c K z)) = val t (integer_witt_lift p K z) := by
    rw [witt_coordinate_factorial_bound hc.zero h_loc_5653 hM, ← height_bound_prod, ← com_102, WittCoordinateLift.map_integer_witt_lift]
  have hinv : ∀ y y' : WittCoordinateLift p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' hy Q =>
    Subtype.ext (by rw [trace_bound_of_entry_bounds, trace_bound_of_entry_bounds, ← period_uniformization_add, hy, period_action_zero]; rfl)
  rw [← polynomial_image_comparison (trace_bound_of_entry_bounds (integer_witt_lift p K z)) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
    mul_comm (integer_weight_polynomial p dep c K z) φ, map_mul, he, functional_mul_eq_dual_map]

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialExpansion
