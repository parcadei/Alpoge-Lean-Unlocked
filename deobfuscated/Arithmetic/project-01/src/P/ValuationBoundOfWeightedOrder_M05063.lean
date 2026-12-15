import P.GaloisEquivariantPlaneData_M89221
import P.FinrankAdjoinLeCardOfGaloisLabels_M43023
set_option autoImplicit false

namespace SmoothHypersurfaces_1
open MvPolynomial ValuedSubfield

theorem valuation_bound_of_weighted_order : substitution_and_coefficient_derivation_laws → weighted_order_bound → intermediate_valuation_hypothesis → valuation_extension_hypothesis_3 := by
  intro exists_subst_hom_preserving_constant sh prepend_two_weights n d K Ω _ _ _ _ _ T 𝓕 d3 cont_diff_at_smul_fderiv_apply rational_box_approximation_of_coordinates h1 h2
  rcases 𝓕.eq_empty_or_nonempty with rfl | ⟨F₀, m₀⟩
  · exact ⟨∅, subset_rfl, Set.finite_empty, fun _ m => m.elim⟩
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have scaled_det_eq_of_mem_span := fun F => (exists_subst_hom_preserving_constant n Ω F).2.1
  have g_of_lefschetz_and_symmetric_operators : ∀ F ∈ 𝓕, ∀ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) → iterated_derivative_bound O (map (algebraMap K Ω) F) := fun F m O o => by
    obtain ⟨G, e, s⟩ := (h1 F m).2 (O.comap (algebraMap K Ω)) o
    refine ⟨_, ?_, ((exists_subst_hom_preserving_constant n _ G).2.2.2.2.2.1 O (((algebraMap K Ω).comp (O.comap (algebraMap K Ω)).subtype).codRestrict O fun x => x.2)).2.2.2.2 s⟩
    rw [← e, map_map, map_map]
    rfl
  obtain ⟨E, hE⟩ : ∃ E, E = map (algebraMap K Ω) F₀ := ⟨_, rfl⟩
  have hm : E.IsHomogeneous d := hE ▸ (h1 F₀ m₀).1.map _
  have exists_uniform_adjoint_residual_bound : ∀ g h : GL (Fin n) Ω, subst g.val E = subst h.val E → subst (g * h⁻¹).val E = E := fun g h e => by
    rw [Units.val_mul, ← scaled_det_eq_of_mem_span, e, scaled_det_eq_of_mem_span, Units.mul_inv, (exists_subst_hom_preserving_constant n Ω E).1]
  let A : Subgroup (GL (Fin n) Ω) := .ofDiv {g | subst g.val E = E} ⟨1, (exists_subst_hom_preserving_constant n Ω E).1⟩ fun g a h b => exists_uniform_adjoint_residual_bound g h (Eq.trans a (Eq.symm b))
  have : Finite A := by
    obtain ⟨G, e, s⟩ := g_of_lefschetz_and_symmetric_operators F₀ m₀ ⊤ fun _ _ => trivial
    exact prepend_two_weights n d Ω E d3 hm (by rw [hE, ← e]; exact ((exists_subst_hom_preserving_constant n _ G).2.2.2.2.2.1 Ω _).2.2.2.2 s)
  choose! g hg using h2 F₀ m₀
  have fx : ∀ (σ : Ω ≃ₐ[K] Ω) (F : MvPolynomial (Fin n) K), map (σ : Ω →+* Ω) (map (algebraMap K Ω) F) = map (algebraMap K Ω) F := fun σ F =>
    (map_map _ _ F).trans (congrArg (fun f => map f F) (RingHom.ext σ.commutes))
  have c : ∀ F ∈ 𝓕, ∀ σ : Ω ≃ₐ[K] Ω, exists_map_of_cone_preserving σ (g F) * (g F)⁻¹ ∈ A := fun F m σ => exists_uniform_adjoint_residual_bound _ _ (by
    have := ((exists_subst_hom_preserving_constant n Ω E).2.2.2.2.2.1 Ω (σ : Ω →+* Ω)).1 (g F).val
    rw [hE, fx, ← hg F m, fx] at this
    rw [hE, ← hg F m]
    exact this.symm)
  obtain ⟨M, _, hM⟩ := cont_diff_at_smul_fderiv_apply Ω (insert (Nat.card A : K)⁻¹ T) (Nat.card A) (rational_box_approximation_of_coordinates.insert _)
  obtain ⟨s, l, f, q⟩ := fin 𝓕 g c M fun F m i j => hM _ (finrank_adjoin_le_card_of_galois_labels (c F m) i j) fun O o σ t => by
    have o' := fun t u => o t (Set.mem_insert_of_mem _ u)
    have u := o _ (Set.mem_insert _ _)
    rw [map_inv₀, map_natCast] at u
    exact derivation_of_leibniz_1 O (c F m σ) u (sh n d Ω O _ (g F) d3 ((h1 F₀ m₀).1.map _) (g_of_lefschetz_and_symmetric_operators F₀ m₀ O o') (hg F m ▸ g_of_lefschetz_and_symmetric_operators F m O o')) t i j
  refine ⟨s, l, f, fun F m => (q F m).imp fun F₁ r => ⟨r.1, r.2.imp fun γ e => map_injective _ (algebraMap K Ω).injective ?_⟩⟩
  rw [((exists_subst_hom_preserving_constant n K F₁).2.2.2.2.2.1 Ω (algebraMap K Ω)).1, hg F m, hg F₁ (l r.1), scaled_det_eq_of_mem_span, e]
end SmoothHypersurfaces_1
