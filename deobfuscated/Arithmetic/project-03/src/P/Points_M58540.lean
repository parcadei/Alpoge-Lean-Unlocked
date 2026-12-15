import P.FieldPointFunctor_M95514

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.weierstrass_arithmetic_condition_11
open CategoryTheory AlgebraicGeometry MvPolynomial NumberFieldEmbeddings_1

variable {O ι : Type} [CommRing O] {f : MvPolynomial ι O} {d₀ : ℕ} (M : PolynomialSchemeCharts (Ideal.span {f}))
  {F : Type} [Field F]

private theorem homogeneous_specialization_eq_zero (hf : f.IsHomogeneous d₀) {k : ι} (a : M.ring k →+* F) (c : F) :
    eval₂ (a.comp ((M.exists_nonzero_integer_specialization k).comp C)) (c • fun i => a (M.exists_nonzero_integer_specialization k (X i))) f = 0 := by
  have h := RingHom.congr_fun (show a.comp (M.exists_nonzero_integer_specialization k) =
      eval₂Hom (a.comp ((M.exists_nonzero_integer_specialization k).comp C)) (fun i => a (M.exists_nonzero_integer_specialization k (X i))) from
    MvPolynomial.ringHom_ext (fun o => by simp) (fun i => by simp)) f
  simp only [RingHom.comp_apply, coe_eval₂Hom, M.frobenius_lift_approximation k f (Ideal.mem_span_singleton_self f), map_zero] at h
  rw [is_dependent_over_set.eval_two_homogeneous_smul hf, ← h, mul_zero]

private theorem exists_point_coordinates (Q : Spec (.of F) ⟶ M.space.left) : ∃ e y, point_coordinate_condition M Q e y := by
  have : Subsingleton (Spec (.of F)) := (inferInstance : Subsingleton (PrimeSpectrum F))
  let x : Spec (.of F) := (default : PrimeSpectrum F)
  obtain ⟨k, z, hz⟩ := M.cover (Q x)
  have hr : Set.range Q ⊆ Set.range (M.exists_chart_for_parameter_fiber k) := by
    rintro _ ⟨x', rfl⟩
    exact ⟨z, by rw [hz, Subsingleton.elim x' x]⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift (M.exists_chart_for_parameter_fiber k) Q hr)
  refine ⟨a.hom.comp ((M.exists_nonzero_integer_specialization k).comp C), fun i => a.hom (M.exists_nonzero_integer_specialization k (X i)), k, 1, a.hom, ?_, fun o => rfl,
    fun i => by simp⟩
  rw [CommRingCat.ofHom_hom, ha, IsOpenImmersion.lift_fac]

private theorem exists_separable_polynomial_relation (hf : f.IsHomogeneous d₀) {k l : ι} (a : M.ring k →+* F) (b : M.ring l →+* F)
    (h : Spec.map (CommRingCat.ofHom a) ≫ M.exists_chart_for_parameter_fiber k = Spec.map (CommRingCat.ofHom b) ≫ M.exists_chart_for_parameter_fiber l) :
    ∃ t : F, ∀ i, a (M.exists_nonzero_integer_specialization k (X i)) = t * b (M.exists_nonzero_integer_specialization l (X i)) := by
  let x : Spec (.of F) := (default : PrimeSpectrum F)
  have hw : b (M.exists_nonzero_integer_specialization l (X k)) ≠ 0 := by
    have hmem : Spec.map (CommRingCat.ofHom b) x ∈ M.exists_chart_for_parameter_fiber l ⁻¹ᵁ (M.exists_chart_for_parameter_fiber k).opensRange := by
      show M.exists_chart_for_parameter_fiber l (Spec.map (CommRingCat.ofHom b) x) ∈ (M.exists_chart_for_parameter_fiber k).opensRange
      rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    rw [M.preimage] at hmem
    have h_loc_11548 : M.exists_nonzero_integer_specialization l (X k) ∉ (Spec.map (CommRingCat.ofHom b) x).asIdeal := hmem
    intro h0
    exact h_loc_11548 (by rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal]; exact Ideal.mem_comap.2 (by
      rw [CommRingCat.hom_ofHom, h0]; exact zero_mem _))
  let ψ : MvPolynomial ι O →+* F :=
    eval₂Hom (b.comp ((M.exists_nonzero_integer_specialization l).comp C)) ((b (M.exists_nonzero_integer_specialization l (X k)))⁻¹ • fun i => b (M.exists_nonzero_integer_specialization l (X i)))
  have h_loc_18362 : ∀ i, ψ (X i) = (b (M.exists_nonzero_integer_specialization l (X k)))⁻¹ * b (M.exists_nonzero_integer_specialization l (X i)) := fun i => by simp [ψ]
  have h_loc_24539 : ∀ p ∈ Ideal.span {f}, ψ p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    rw [map_mul, show ψ f = 0 from homogeneous_specialization_eq_zero M hf b _, mul_zero]
  obtain ⟨a', ha'⟩ := M.lift k F ψ (by rw [h_loc_18362]; exact inv_mul_cancel₀ hw) h_loc_24539
  have hg := M.glue k l F a' b _ (isUnit_iff_ne_zero.2 (inv_ne_zero hw))
    (fun o => by rw [← RingHom.comp_apply a', ha']; simp [ψ])
    (fun i => by rw [← RingHom.comp_apply a', ha', h_loc_18362])
  have heq : a' = a := congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono (M.exists_chart_for_parameter_fiber k)).1 (hg.trans h.symm)))
  exact ⟨_, fun i => by rw [← heq, ← RingHom.comp_apply a', ha', h_loc_18362]⟩

theorem poi_100 : FieldPointFunctor := by
  intro O ι _ f d₀ M hf F _ Q
  refine ⟨exists_point_coordinates M Q, fun e y h_ne_zero_775 => ?_⟩
  obtain ⟨k, u, a, hQ, hc, hy⟩ := h_ne_zero_775
  have hy' : y = (u : F) • fun i => a (M.exists_nonzero_integer_specialization k (X i)) := funext fun i => by rw [hy]; rfl
  have he : e = a.comp ((M.exists_nonzero_integer_specialization k).comp C) := RingHom.ext fun o => (hc o).symm
  refine ⟨fun h0 => u.ne_zero ?_, ?_, ?_, fun Q' y' h' => ?_⟩
  · have := congrFun h0 k
    rw [hy, M.eval_variable_eq_one, map_one, mul_one] at this
    exact this
  · rw [hy', he]
    exact homogeneous_specialization_eq_zero M hf a u
  · rw [hQ, Category.assoc, M.chart_comp_structure, he, CommRingCat.ofHom_comp, Spec.map_comp]
  · obtain ⟨k', u', a', hQ', hc', h_arg_6823⟩ := h'
    constructor
    · intro h_loc_969
      obtain ⟨t, ht⟩ := exists_separable_polynomial_relation M hf a' a (hQ'.symm.trans (h_loc_969.trans hQ))
      refine ⟨u' * t * (u : F)⁻¹, funext fun i => ?_⟩
      rw [h_arg_6823, ht, Pi.smul_apply, hy, smul_eq_mul, mul_assoc (_ * t), inv_mul_cancel_left₀ u.ne_zero, mul_assoc]
    · rintro ⟨t, rfl⟩
      have ht : t ≠ 0 := by
        rintro rfl
        have := h_arg_6823 k'
        rw [zero_smul, Pi.zero_apply, M.eval_variable_eq_one, map_one, mul_one] at this
        exact u'.ne_zero this.symm
      have e1 : ∀ i, (u' : F) * a' (M.exists_nonzero_integer_specialization k' (X i)) = t * (u * a (M.exists_nonzero_integer_specialization k (X i))) := fun i =>
        (h_arg_6823 i).symm.trans (by rw [Pi.smul_apply, hy, smul_eq_mul])
      have hg := M.glue k' k F a' a ((u' : F)⁻¹ * t * u)
        (isUnit_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero (inv_ne_zero u'.ne_zero) ht) u.ne_zero))
        (fun o => (hc' o).trans (hc o).symm)
        (fun i => by rw [mul_assoc, mul_assoc, ← e1 i, ← mul_assoc, inv_mul_cancel₀ u'.ne_zero, one_mul])
      rw [hQ', hQ]
      exact hg

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.weierstrass_arithmetic_condition_11
