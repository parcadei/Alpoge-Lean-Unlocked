import P.ValMapRingHom_M91105
noncomputable section
namespace w_arith.EffectiveForm_1
open V.SchemeSetting_1 SearchHeights_1 Encodable PolynomialSection

theorem mv_polynomial_coefficient_property : polynomial_subfield_condition_2 := by
  intro _T S L scale_dominates_family h_arg_13812 h_arg_732 P _ V κ a R hκ hR
  obtain ⟨G, polynomial_atlas_data, scale_dominates_family⟩ := scale_dominates_family
  obtain ⟨W, mem_103, hL⟩ := L
  obtain ⟨B, coordinate_transform, mul_pair_indexed_matrix_apply, hB⟩ := mem_103
  obtain ⟨c, scaled_matrix_product_expansion, hc⟩ := hR
  have first_factor_relation_of_product := hκ.2
  have span_pow_le_derivation_filtration := SublatticeShiftAndTailConditions.bounded_sum_of_computable coordinate_transform
  refine ⟨fun π => 2 * B (G (G (G (c π + G (Nat.card (κ π) + G (2 * encode polynomial_search)) + G (2 * encode polynomial_search) + 3))
    + Nat.card (κ π))), by fun_prop, fun π y v hy h_loc_18314 => ?_⟩
  have := hκ.1 π
  obtain ⟨R', hd, hR'⟩ := hc π
  have h_le_1430 : ∀ y' : V π → ℂ, R π y' ↔ R' (Sum.elim Empty.elim y') := fun y' =>
    hR' (PUnit.unit, y') (Sum.elim Empty.elim y') ⟨trivial, by rw [Sum.elim_comp_inr]⟩
  have hA : bounded_locus_condition (c π) fun z : Option (κ π) ⊕ V π → ℂ => R π (z ∘ Sum.inr) := by
    refine bounded_locus_condition.congr' (bounded_locus_condition.exists_polynomial_lift_with_support hd (Sum.elim Empty.elim Sum.inr : Empty ⊕ V π → Option (κ π) ⊕ V π)) fun z => ?_
    rw [h_le_1430]
    have : (Sum.elim Empty.elim (z ∘ Sum.inr) : Empty ⊕ V π → ℂ) = z ∘ Sum.elim Empty.elim Sum.inr :=
      funext fun o => by rcases o with e | u; exact e.elim; rfl
    rw [this]
  have h_loc_5482 : bounded_locus_condition (G (Nat.card (κ π) + G (2 * encode polynomial_search)))
      fun z : Option (κ π) ⊕ V π → ℂ => ∀ k, z (Sum.inr (a π k)) = z (Sum.inl (some k)) :=
    scale_dominates_family.all _ (κ π) (fun k z => z (Sum.inr (a π k)) = z (Sum.inl (some k))) _ (by omega)
      fun k => bounded_locus_condition.mono' (bounded_locus_coordinate_eq_1 S scale_dominates_family _ _) (by omega)
  have hV : bounded_locus_condition (G (2 * encode polynomial_search)) fun z : Option (κ π) ⊕ V π → ℂ => z (Sum.inr v) = z (Sum.inl none) :=
    bounded_locus_coordinate_eq_1 S scale_dominates_family _ _
  let RationalSymplecticTransport : Fin 3 → (Option (κ π) ⊕ V π → ℂ) → Prop := ![fun z => R π (z ∘ Sum.inr),
    fun z => ∀ k, z (Sum.inr (a π k)) = z (Sum.inl (some k)), fun z => z (Sum.inr v) = z (Sum.inl none)]
  have h3 := scale_dominates_family.all _ (Fin 3) RationalSymplecticTransport (c π + G (Nat.card (κ π) + G (2 * encode polynomial_search)) + G (2 * encode polynomial_search) + 3)
    (by simp) fun j => by
      fin_cases j
      · exact bounded_locus_condition.mono' hA (by omega)
      · exact bounded_locus_condition.mono' h_loc_5482 (by omega)
      · exact bounded_locus_condition.mono' hV (by omega)
  have hQ := scale_dominates_family.ex (Option (κ π)) (V π) (fun z => ∀ j, RationalSymplecticTransport j z) _ h3
  let enum : κ π ≃ Fin (Nat.card (κ π)) := Finite.equivFin (κ π)
  let e : Option (κ π) → ℕ := fun o => o.elim 0 fun k => (enum k : ℕ) + 1
  obtain ⟨E', hle_121, hO⟩ := scale_dominates_family.order (Option (κ π)) _ e (G (G (c π + G (Nat.card (κ π) + G (2 * encode polynomial_search)) + G (2 * encode polynomial_search) + 3)) + Nat.card (κ π))
    (bounded_locus_condition.mono' hQ (Nat.le_add_right _ (Nat.card (κ π))))
    fun o => by rcases o with _ | k <;> simp [e]; have := (enum k).2; omega
  let x' : ℕ → ℂ := fun k => if h : k < Nat.card (κ π) then y (a π (enum.symm ⟨k, h⟩)) else 0
  have hce : ∀ t, bound_of_adjoint_spectral_condition t x' ∘ e = fun o => o.elim t (y ∘ a π) := fun t => funext fun o => by
    rcases o with _ | k
    · rfl
    · simp [e, x', prepend_succ_index]
  have key : ∀ t, (∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t) ↔ siegel_scale_estimate E' (bound_of_adjoint_spectral_condition t x') := by
    intro t
    rw [← hO, hce]
    constructor
    · rintro ⟨y', h1, h2, h3⟩
      refine ⟨y', fun j => ?_⟩
      fin_cases j
      · exact h1
      · exact fun k => congrFun h2 k
      · exact h3
    · rintro ⟨y', h⟩
      exact ⟨y', h 0, funext fun k => h 1 k, h 2⟩
  obtain ⟨p, hp, eva_108, h_mem_2233⟩ := hL E' x'
  have h_monic_25 : encode p ≤ B (G (G (G (c π + G (Nat.card (κ π) + G (2 * encode polynomial_search)) + G (2 * encode polynomial_search) + 3))
      + Nat.card (κ π))) := hp.trans ((hB _ : W _ ≤ B _).trans (mul_pair_indexed_matrix_apply hle_121))
  obtain ⟨hfin, -⟩ := finite_zero_set_card_le S p x' eva_108
  rcases h_mem_2233 with h1 | h1
  · let v₀ : ℕ → Option (Option (κ π)) := bound_of_adjoint_spectral_condition (some none) fun k =>
      if h : k < Nat.card (κ π) then some (some (enum.symm ⟨k, h⟩)) else none
    have exi_115 : ∀ t : ℂ, MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π))
        (Sea_100.val (fun i => (v₀ i).elim 0 (MvPolynomial.X : Option (κ π) → MvPolynomial (Option (κ π)) ℤ)) p) =
          p.val (bound_of_adjoint_spectral_condition t x') := by
      intro t
      rw [show ∀ q : MvPolynomial (Option (κ π)) ℤ, MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π)) q =
        (MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π))).toRingHom q from fun _ => rfl, val_map_ring_hom]
      congr 1
      funext i
      rcases i with _ | k
      · simp [v₀, prepend_zero_1]
      · simp only [Function.comp, v₀, x', prepend_succ_index]
        split_ifs <;> simp
    refine ⟨_, (S.primrec_homogeneous_vanishing_bound _ p v₀).trans (by beta_reduce; omega), ?_, ?_⟩
    · rw [exi_115]
      exact h1 _ ((key _).1 ⟨y, hy, rfl, rfl⟩)
    · obtain ⟨t, ht⟩ := eva_108
      exact ⟨t, by rw [exi_115]; exact ht⟩
  · have hsub : {t | ∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t}ᶜ ⊆ {t | p.val (bound_of_adjoint_spectral_condition t x') = 0} :=
      fun t ht => h1 t fun h => ht ((key t).2 h)
    exact absurd (by simpa using h_loc_18314.union (hfin.subset hsub).countable) not_countable_complex

end w_arith.EffectiveForm_1
