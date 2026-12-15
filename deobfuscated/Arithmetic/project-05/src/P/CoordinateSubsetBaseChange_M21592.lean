module
public import P.ExistsUniformTraceBound_M13190

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace number_field_finite_place_condition
variable (S : SmoothHomogeneousPresentation)

theorem coordinate_subset_base_change {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.FieldValuedPoint K₀} (int_109 : S.binary_witt_polynomials Z = Set.univ) {ζ : Fin (S.r + 1) → K₀} (hζ : Z.BaseChangeCompatibility ζ)
    {T₀ : Finset (Fin (S.r + 1))} (hT : AlgebraicIndependent S.E fun t : T₀ => ζ t) :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra S.k K₂) (_ : Algebra S.E K₂) (_ : IsScalarTower S.k S.E K₂)
      (i i' : K₀ →ₐ[S.E] K₂) (s s' : K₂),
      AlgebraicIndependent S.E (Sum.elim (Sum.elim (fun t : T₀ => i (ζ t)) fun _ : Unit => s)
        (Sum.elim (fun t : T₀ => i' (ζ t)) fun _ : Unit => s')) ∧
      ∀ b b' : Fin (S.r + 1), ζ b ≠ 0 → ζ b' ≠ 0 →
        (∀ j, aeval (fun l => s * (i (ζ l) / i (ζ b))) (S.ρ j) = 0) ∧
        (∀ j, aeval (fun l => s' * (i' (ζ l) / i' (ζ b'))) (S.ρ j) = 0) ∧
        ∀ (p q : S.G.FieldValuedPoint S.E) (x y : Fin (S.r + 1) → S.E), p.BaseChangeCompatibility x → q.BaseChangeCompatibility y → x b ≠ 0 → y b' ≠ 0 →
          is_specialization_over S.E (Sum.elim (fun l => s * (i (ζ l) / i (ζ b))) fun l => s' * (i' (ζ l) / i' (ζ b')))
            (Sum.elim x y) := by
  classical
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let adjoin_complex_parameters := FractionRing (MvPolynomial Unit S.E)
  let product_mem_shifted_level : adjoin_complex_parameters := algebraMap (MvPolynomial Unit S.E) adjoin_complex_parameters (X ())
  obtain ⟨L₁, _, _, _, _, i₀, j₀, h₀⟩ := intermediate_field_condition_108.exists_common_field_extension S.k S.E K₀ adjoin_complex_parameters
  obtain ⟨K₂, _, _, _, _, i₁, i₁', h₁⟩ := intermediate_field_condition_108.exists_common_field_extension S.k S.E L₁ L₁
  refine ⟨K₂, inferInstance, inferInstance, inferInstance, inferInstance, i₁.comp i₀, i₁'.comp i₀, i₁ (j₀ product_mem_shifted_level),
    i₁' (j₀ product_mem_shifted_level), ?_, fun b b' hb hb' => ?_⟩
  · have hs : AlgebraicIndependent S.E fun _ : Unit => product_mem_shifted_level :=
      (MvPolynomial.algebraicIndependent_X Unit S.E).map'
        (f := IsScalarTower.toAlgHom S.E (MvPolynomial Unit S.E) adjoin_complex_parameters) (IsFractionRing.injective _ _)
    have h1 := theta_embedding_of_point_specialization.algebraic_independent_sum_elim i₀ j₀ h₀ hT hs
    have h2 := theta_embedding_of_point_specialization.algebraic_independent_sum_elim i₁ i₁' h₁ h1 h1
    convert h2 using 1
    funext v
    rcases v with (t | u) | (t | u) <;> rfl
  have h_le_2865 : product_mem_shifted_level ≠ 0 := fun h => X_ne_zero (R := S.E) () (IsFractionRing.injective _ adjoin_complex_parameters (h.trans (map_zero _).symm))
  have weierstrass_root_parameters : ∀ (f : K₀ →ₐ[S.E] K₂) (c : K₂), c ≠ 0 → ∀ (o : Fin (S.r + 1)), ζ o ≠ 0 →
      ∀ j, aeval (fun l => c * (f (ζ l) / f (ζ o))) (S.ρ j) = 0 := by
    intro f c hc o ho j
    have hm := S.G.base_change_compatibility_map S.homogeneous (f.restrictScalars S.k) hζ
    have hfo : f (ζ o) ≠ 0 := (map_ne_zero f).2 ho
    have h := hm.smul (div_ne_zero hc hfo)
    have e : (fun l => c * (f (ζ l) / f (ζ o))) = (c / f (ζ o)) • fun l => (f.restrictScalars S.k) (ζ l) := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, AlgHom.coe_restrictScalars']
      ring
    rw [e]
    exact HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.polynomial_window_estimate S.homogeneous h j
  refine ⟨weierstrass_root_parameters _ _ ((map_ne_zero i₁).2 ((map_ne_zero j₀).2 h_le_2865)) b hb,
    weierstrass_root_parameters _ _ ((map_ne_zero i₁').2 ((map_ne_zero j₀).2 h_le_2865)) b' hb', fun p q x y hp hq hx hy => ?_⟩
  have bounded_field_representation_one : ∀ (p : S.G.FieldValuedPoint S.E) (x : Fin (S.r + 1) → S.E) (o : Fin (S.r + 1)), p.BaseChangeCompatibility x → x o ≠ 0 → ζ o ≠ 0 →
      coordinate_specialization_condition_2 S.E (fun l => i₀ ((ζ o)⁻¹ * ζ l) * j₀ product_mem_shifted_level) fun l => (x o)⁻¹ * x l * x o := by
    intro p x o hp hx ho
    have h_mem_666 : Z.Specialises_1 S.E p := normalized_valuation_condition_2.witt_specialization_of_surjective S int_109 S.E p
    have hξ := hζ.smul (inv_ne_zero ho)
    have hx' := hp.smul (inv_ne_zero hx)
    have hs1 := (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing (b := o) hξ hx' (by simp [ho]) (by simp [hx])).1 h_mem_666
    have J := (ring_condition_of_specialization hs1).exi_114 i₀ j₀ h₀ (rational_variable_specialization_1 (x o))
    have J' := J.aeval (fun l : Fin (S.r + 1) => X (Sum.inl l) * X (Sum.inr ()))
    simpa using J'
  have J := (bounded_field_representation_one p x b hp hx hb).exi_114 i₁ i₁' h₁ (bounded_field_representation_one q y b' hq hy hb')
  have e1 : (Sum.elim (fun l => i₁ (j₀ product_mem_shifted_level) * ((i₁.comp i₀) (ζ l) / (i₁.comp i₀) (ζ b)))
      fun l => i₁' (j₀ product_mem_shifted_level) * ((i₁'.comp i₀) (ζ l) / (i₁'.comp i₀) (ζ b'))) =
      Sum.elim (fun l => i₁ (i₀ ((ζ b)⁻¹ * ζ l) * j₀ product_mem_shifted_level)) fun l => i₁' (i₀ ((ζ b')⁻¹ * ζ l) * j₀ product_mem_shifted_level) := by
    funext v
    rcases v with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr, AlgHom.comp_apply, map_mul, map_inv₀] <;> ring
  have e2 : Sum.elim x y = Sum.elim (fun l => (x b)⁻¹ * x l * x b) fun l => (y b')⁻¹ * y l * y b' := by
    funext v
    rcases v with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> field_simp
  rw [e1, e2]
  exact J.specialization_of_ring_condition

end number_field_finite_place_condition
end Corollaries_1.LogCotangent_1
