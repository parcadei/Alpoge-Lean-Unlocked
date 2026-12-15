import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace integral_extension_valuation_1

theorem exists_alg_closed_valuation_extension {K Ω : Type} [Field K] [Field Ω] (C : Subring K) (χ : C →+* Ω)
    (hχ : Function.Surjective χ) (w : ValuationSubring Ω) (hC : boundedness_dedekind_hypothesis) :
    ∃ P W : ValuationSubring K, (∀ b : C, b.1 ∈ P) ∧
      (∀ b : C, P.valuation b.1 < 1 ↔ χ b = 0) ∧
      (∀ f ∈ P, ∀ b : C, P.valuation (b.1 - f) < 1 → χ b ∈ w → f ∈ W) ∧
      ∀ f ∈ P, ∀ b : C, P.valuation (b.1 - f) < 1 → w.valuation (χ b) < 1 →
        W.valuation f < 1 := by
  obtain ⟨P, h_le_822, hI⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker χ)
    (RingHom.ker_ne_top χ)
  have exists_det_difference_representation : ∀ b : C, χ b = 0 → P.valuation b.1 < 1 := fun b hb =>
    (ValuationSubring.mem_nonunits_iff P).1 (hI ⟨b, RingHom.mem_ker.2 hb, rfl⟩)
  let h_loc_993 : C →+* IsLocalRing.ResidueField P :=
    (IsLocalRing.residue P).comp (Subring.inclusion h_le_822)
  have h_loc_18951 : RingHom.ker χ ≤ RingHom.ker h_loc_993 := by
    intro b hb
    rw [RingHom.mem_ker] at hb ⊢
    simp only [h_loc_993, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
    exact (ValuationSubring.valuation_lt_one_iff P _).2 (exists_det_difference_representation b hb)
  let ι : Ω →+* IsLocalRing.ResidueField P := χ.liftOfSurjective hχ ⟨h_loc_993, h_loc_18951⟩
  have hι : ∀ b : C, ι (χ b) = IsLocalRing.residue P ⟨b.1, h_le_822 b.2⟩ := fun b =>
    χ.liftOfRightInverse_comp_apply _ _ ⟨h_loc_993, h_loc_18951⟩ b
  obtain ⟨Q, hQ, hloc⟩ := IsLocalRing.exists_factor_valuationRing (ι.comp w.subtype)
  obtain ⟨h0, W, -, hW⟩ :=
    hC K _ P (IsLocalRing.residue P) Q IsLocalRing.residue_surjective
  have hres : ∀ f (hf : f ∈ P) (b : C), P.valuation (b.1 - f) < 1 →
      IsLocalRing.residue P ⟨f, hf⟩ = ι (χ b) := by
    intro f hf b hbf
    rw [hι, ← sub_eq_zero, ← map_sub, h0]
    show P.valuation (f - b.1) < 1
    rwa [Valuation.map_sub_swap]
  refine ⟨P, W, fun b => h_le_822 b.2, fun b => ⟨fun h => ?_, exists_det_difference_representation b⟩, ?_, ?_⟩
  · have h1 : ι (χ b) = 0 := by
      rw [hι, h0]
      exact h
    exact (map_eq_zero ι).1 h1
  · intro f hf b hbf hb
    refine (hW ⟨f, hf⟩).1.2 ?_
    rw [hres f hf b hbf]
    exact hQ ⟨χ b, hb⟩
  · intro f hf b hbf hb
    have hb' : χ b ∈ w := (ValuationSubring.valuation_le_one_iff w _).1 hb.le
    have h_mem_1994 : f ∈ W := (hW ⟨f, hf⟩).1.2 (by rw [hres f hf b hbf]; exact hQ ⟨χ b, hb'⟩)
    refine lt_of_le_of_ne ((W.valuation_le_one_iff f).2 h_mem_1994) fun h1 => ?_
    have h2 := (hW ⟨f, hf⟩).2.1 h1
    rw [hres f hf b hbf] at h2
    have hu : IsUnit ((ι.comp w.subtype).codRestrict Q.toSubring hQ ⟨χ b, hb'⟩) :=
      (ValuationSubring.valuation_eq_one_iff Q _).2 h2
    have h3 := (ValuationSubring.valuation_eq_one_iff w _).1 (IsLocalHom.map_nonunit _ hu)
    exact (ne_of_lt hb) h3

end integral_extension_valuation_1

theorem integral_extension_valuation_1 : binary_rational_region_reduction := by
  intro _ _ hComp h_loc_3615 h_loc_7339 h_arg_8435 M Γ Γ' Q Q' A A' ψ Ω _ χ w hA hA' hψ hχ h_arg_14654 hπ hw hw'
  obtain ⟨P, W, h_le_822, exists_det_difference_representation, hmem, hlt⟩ :=
    integral_extension_valuation_1.exists_alg_closed_valuation_extension (exists_seq_lift_with_algebraic_extension M.F ψ⁻¹).toSubring χ hχ w hComp
  have h_mem_2065 : ∀ c : M.F, algebraMap M.F M.K c ∈ exists_seq_lift_with_algebraic_extension M.F ψ⁻¹ := fun c =>
    (exists_seq_lift_with_algebraic_extension M.F ψ⁻¹).algebraMap_mem c
  have h_mem_1787 : ∀ a : M.O, algebraMap M.O M.K a ∈ exists_seq_lift_with_algebraic_extension M.F ψ⁻¹ := fun a => by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact h_mem_2065 _
  have h_loc_4848 : Over M.F P := fun c => h_le_822 ⟨_, h_mem_2065 c⟩
  have lie_filtration_index : ψ⁻¹ ∈ exists_seq_lift_with_algebraic_extension M.F ψ⁻¹ := by
    show IsIntegral (Algebra.adjoin M.F {ψ⁻¹}) ψ⁻¹
    exact isIntegral_algebraMap (R := Algebra.adjoin M.F {ψ⁻¹}) (A := M.K)
      (x := ⟨ψ⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩)
  have h_ne_zero_999 : ψ ≠ 0 := fun h => hψ (h ▸ isAlgebraic_zero)
  have hPi : P.valuation ψ⁻¹ < 1 := (exists_det_difference_representation ⟨ψ⁻¹, lie_filtration_index⟩).2 (h_arg_14654 ⟨ψ⁻¹, lie_filtration_index⟩ rfl)
  have hL : ∀ x, ψ * x ∈ P → P.valuation x < 1 := fun x hx => by
    have e : x = ψ⁻¹ * (ψ * x) := by rw [inv_mul_cancel_left₀ h_ne_zero_999]
    rw [e, map_mul]
    exact mul_lt_one_of_lt_of_le hPi ((P.valuation_le_one_iff _).2 hx)
  have h_loc_13337 : ψ ∉ P := fun h => by
    have h1 := mul_lt_one_of_lt_of_le hPi ((P.valuation_le_one_iff _).2 h)
    rw [← map_mul, inv_mul_cancel₀ h_ne_zero_999, map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have h_loc_4282 : ϖ ∈ IsLocalRing.maximalIdeal M.O := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ]
    exact Ideal.mem_span_singleton_self ϖ
  have h_mem_2218 : algebraMap M.O M.F ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 hϖ.ne_zero
  have key : ∀ (Γ₀ : DifferentialMatrixModel M) Q₀ (B : Subalgebra M.O M.K), CompatibleValuedDerivations Γ₀ Q₀ B →
      (∀ b, ∀ a ∈ B, flag_vanishing_condition ψ B (b.1 - a) → χ b ∈ w) →
        Dominates_1 W (B : Set M.K) := by
    intro Γ₀ Q₀ B hB h_mem_1474
    have h_le_5717 : (B : Set M.K) ⊆ P := by
      intro f hf
      by_contra hfP
      have hsub : ¬ (B : Set M.K) ⊆ P := fun h => hfP (h hf)
      obtain ⟨b, h_mem_1359, h_mem_816, hout⟩ := (h_arg_8435 M Γ₀ Q₀ B ψ hB hψ).2 0 1
        (algebraMap M.O M.F ϖ)⁻¹ one_ne_zero (by rw [one_smul]; exact B.zero_mem)
      have h1 := hL _ (hout P h_loc_4848 hsub h_loc_13337)
      have h2 := h_mem_1474 ⟨b, h_mem_1359⟩ 0 B.zero_mem h_mem_816
      let y_eq_b_and_c : exists_seq_lift_with_algebraic_extension M.F ψ⁻¹ := ⟨_, h_mem_2065 (algebraMap M.O M.F ϖ)⁻¹⟩
      let period_field_value : exists_seq_lift_with_algebraic_extension M.F ψ⁻¹ := ⟨_, h_mem_1787 ϖ⟩
      have h3 : χ (⟨b, h_mem_1359⟩ - y_eq_b_and_c) = 0 := (exists_det_difference_representation (⟨b, h_mem_1359⟩ - y_eq_b_and_c)).1 h1
      rw [map_sub, sub_eq_zero] at h3
      have h5 : w.valuation (χ period_field_value) < 1 := hπ period_field_value ϖ h_loc_4282 rfl
      have abv_100 : period_field_value * y_eq_b_and_c = 1 := by
        apply Subtype.ext
        show algebraMap M.O M.K ϖ * algebraMap M.F M.K (algebraMap M.O M.F ϖ)⁻¹ = 1
        rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← map_mul, mul_inv_cancel₀ h_mem_2218,
          map_one]
      have h7 := mul_lt_one_of_lt_of_le h5 ((w.valuation_le_one_iff _).2 (h3 ▸ h2))
      rw [← map_mul, ← map_mul, abv_100, map_one, map_one] at h7
      exact lt_irrefl _ h7
    obtain ⟨⟨t, ht⟩, h_loc_284⟩ := h_loc_7339 M Γ₀ Q₀ B ψ hB hψ
    have h_mem_1894 : (B : Set M.K) ⊆ W := by
      intro f hf
      obtain ⟨b, h_mem_1359, h_mem_816, -⟩ := (h_arg_8435 M Γ₀ Q₀ B ψ hB hψ).2 f 1 0 one_ne_zero
        (by rw [one_smul]; exact hf)
      exact hmem f (h_le_5717 hf) ⟨b, h_mem_1359⟩ (hL _ (h_mem_816 P h_loc_4848 h_le_5717 h_loc_13337)) (h_mem_1474 ⟨b, h_mem_1359⟩ f hf h_mem_816)
    refine (h_loc_284 t ht).2.2 W h_mem_1894 ?_ ?_
    · obtain ⟨c, hc, h_loc_13642⟩ := (ht.2 t ht.1).2 ⟨1, B.one_mem, (mul_one t).symm⟩
      have hcF : algebraMap M.O M.F c ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 hc
      have h_loc_22233 : ψ * t ∈ P := by
        have e : ψ * t = algebraMap M.F M.K (algebraMap M.O M.F c)⁻¹ * c • (t * ψ) := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K, ← mul_assoc,
            ← map_mul, inv_mul_cancel₀ hcF, map_one, one_mul, mul_comm]
        rw [e]
        exact P.mul_mem _ _ (h_loc_4848 _) (h_le_5717 h_loc_13642)
      refine hlt t (h_le_5717 ht.1) 0 ?_ ?_
      · show P.valuation (0 - t) < 1
        rw [zero_sub, Valuation.map_neg]
        exact hL t h_loc_22233
      · show w.valuation (χ 0) < 1
        rw [map_zero, map_zero]
        exact zero_lt_one
    · intro a ha
      refine hlt _ (h_le_822 ⟨_, h_mem_1787 a⟩) ⟨_, h_mem_1787 a⟩ ?_ (hπ ⟨_, h_mem_1787 a⟩ a ha rfl)
      show P.valuation (algebraMap M.O M.K a - algebraMap M.O M.K a) < 1
      rw [sub_self, map_zero]
      exact zero_lt_one
  exact (h_loc_3615 M Γ Γ' Q Q' A A' hA hA').1 W (key Γ Q A hA hw) (key Γ' Q' A' hA' hw')

end w_arith.SmoothCurve_1
