import P.PolynomialParameterBoundOfPowLe_M82316

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Local

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}

theorem valuation_map_sub_lt_one (hb : AlgebraicallyClosedValuedExtension L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a))
    (hL : ∀ l : L, γ (algebraMap L Ω l) = algebraMap L Ω l) {c : Ω} (hc : b c ≤ 1) : b (γ c - c) < 1 := by
  obtain ⟨l, hl⟩ := hb.residue c hc
  have h1 : γ c - c = γ (c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by
    rw [map_sub, hL]; ring
  rw [h1]
  exact b.map_sub_lt (by rwa [← hγ]) hl

theorem polynomial_norm_map_eq (hK : GaussNormLaws L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a)) (p : Polynomial Ω) :
    adjoin_image_eq_top_of_base_change b (p.map γ) = adjoin_image_eq_top_of_base_change b p := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := hK.exists_strip_exp_power (p.map γ)
    rw [hk, coeff_map, ← hγ]
    exact hK.coeff p k
  · obtain ⟨k, hk⟩ := hK.exists_strip_exp_power p
    rw [hk, hγ, ← coeff_map]
    exact hK.coeff _ k

theorem polynomial_norm_map_sub_lt_one (hb : AlgebraicallyClosedValuedExtension L b) (hK : GaussNormLaws L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a))
    (hL : ∀ l : L, γ (algebraMap L Ω l) = algebraMap L Ω l) {p : Polynomial Ω} (hp : adjoin_image_eq_top_of_base_change b p ≤ 1) :
    adjoin_image_eq_top_of_base_change b (p.map γ - p) < 1 := by
  obtain ⟨k, hk⟩ := hK.exists_strip_exp_power (p.map γ - p)
  rw [hk, coeff_sub, coeff_map]
  exact valuation_map_sub_lt_one hb γ hγ hL ((hK.coeff p k).trans hp)

end Local

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem action_aeval_eq_aeval_map (C : witt_homogeneous_certificate L F t) (γ : Ω ≃ₐ[C.N.1] Ω) (p : Polynomial Ω) :
    C.ρ γ (aeval C.X.x p) = aeval C.X.x (p.map (γ : Ω →+* Ω)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n a => simp [aeval_monomial, C.map_aeval_eq_aeval_map_of_compatible, C.fix]

theorem automorphism_fixes_base (C : witt_homogeneous_certificate L F t) (γ : Ω ≃ₐ[C.N.1] Ω) (l : L) :
    γ (algebraMap L Ω l) = algebraMap L Ω l := by
  have hy : algebraMap L Ω l ∈ L⟮t⟯ := IntermediateField.algebraMap_mem _ l
  have hz : algebraMap L Ω l ∈ C.N.1 := C.N.1.algebraMap_mem (⟨algebraMap L Ω l, hy⟩ : L⟮t⟯)
  exact γ.commutes (⟨algebraMap L Ω l, hz⟩ : C.N.1)

theorem uniform_extension_forall_fin
    (h_loc_9098 : ∀ p q : AbsoluteValueExtensionPoint L t → Prop, uniform_extension_property p → uniform_extension_property q → uniform_extension_property fun b => p b ∧ q b) :
    ∀ (n : ℕ) (p : Fin n → AbsoluteValueExtensionPoint L t → Prop), (∀ j, uniform_extension_property (p j)) → uniform_extension_property fun b => ∀ j, p j b
  | 0, _, _ => ⟨1, one_ne_zero, fun _ _ j => j.elim0⟩
  | n + 1, p, h => by
    obtain ⟨a, ha, H⟩ := h_loc_9098 _ _ (h 0) (uniform_extension_forall_fin h_loc_9098 n (fun j => p j.succ) fun j => h j.succ)
    exact ⟨a, ha, fun b hb => Fin.forall_fin_succ.2 (H b hb)⟩


theorem gauss_valuation_automorphism {b : Valuation Ω ℝ≥0} (hb : AlgebraicallyClosedValuedExtension L b) (hK : GaussNormLaws L b) (C : witt_homogeneous_certificate L F t)
    (γ : Ω ≃ₐ[C.N.1] Ω) (hγ : ∀ a, b a = b (γ a)) {w : Valuation F ℝ≥0}
    (hw : ∀ p, w (aeval C.X.x p) = adjoin_image_eq_top_of_base_change b p) {c : F} {p q : Polynomial Ω} (hq : adjoin_image_eq_top_of_base_change b q = 1) (hp : adjoin_image_eq_top_of_base_change b p ≤ 1)
    (h_loc_4405 : c * aeval C.X.x q = aeval C.X.x p) : w (C.ρ γ c - c) < 1 := by
  have hL : ∀ l : L, (γ : Ω →+* Ω) (algebraMap L Ω l) = algebraMap L Ω l := automorphism_fixes_base C γ
  have hγ' : ∀ a, b a = b ((γ : Ω →+* Ω) a) := hγ
  have hρ : C.ρ γ c * aeval C.X.x (q.map (γ : Ω →+* Ω)) = aeval C.X.x (p.map (γ : Ω →+* Ω)) := by
    rw [← action_aeval_eq_aeval_map, ← action_aeval_eq_aeval_map, ← map_mul, h_loc_4405]
  have hq' : w (aeval C.X.x (q.map (γ : Ω →+* Ω))) = 1 := by
    rw [hw, polynomial_norm_map_eq hK _ hγ', hq]
  have h_loc_19504 : w (C.ρ γ c) ≤ 1 := by
    have h1 := congrArg w hρ
    rw [map_mul, hq', mul_one, hw, polynomial_norm_map_eq hK _ hγ'] at h1
    rw [h1]
    exact hp
  have local_valuation_transfer_of_variable_family : (C.ρ γ c - c) * aeval C.X.x q =
      aeval C.X.x (p.map (γ : Ω →+* Ω) - p) - C.ρ γ c * aeval C.X.x (q.map (γ : Ω →+* Ω) - q) := by
    simp only [map_sub]
    linear_combination hρ - h_loc_4405
  have hlt : w ((C.ρ γ c - c) * aeval C.X.x q) < 1 := by
    rw [local_valuation_transfer_of_variable_family]
    apply w.map_sub_lt
    · rw [hw]
      exact polynomial_norm_map_sub_lt_one hb hK _ hγ' hL hp
    · rw [map_mul, hw]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) h_loc_19504)
        (polynomial_norm_map_sub_lt_one hb hK _ hγ' hL hq.le)
  rwa [map_mul, hw, hq, mul_one] at hlt

theorem gauss_extension_property : valued_extension_bound_condition := by
  intro hC hA hPL h_loc_7162 h_loc_23519 h_loc_8987 h_mem_2400 hne_103 hAI hAF L Ω F _ _ _ _ _ _ t ht C
  have hML := hA.mean L Ω t ht
  have hnc : ∀ c : Ω, C.X.x ≠ algebraMap Ω F c := by
    intro c h
    have h1 := C.X.hD
    rw [h, Derivation.map_algebraMap] at h1
    exact zero_ne_one h1
  have hfd : FiniteDimensional Ω⟮C.X.x⟯ F := (hC.divisor_degree_1 Ω F C.X.x hnc).1
  have : CharZero Ω := IsCurveFunctionField.field_identity_eq (k := Ω) (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  have : CharZero Ω⟮C.X.x⟯ := inferInstance
  have trace_bound_of_entry_bounds : Transcendental Ω C.X.x := transcendental_of_ne_constants hnc
  let e := Module.finBasis Ω⟮C.X.x⟯ F
  let d := (Algebra.traceForm Ω⟮C.X.x⟯ F).dualBasis (traceForm_nondegenerate Ω⟮C.X.x⟯ F) e
  choose growth_ideal h_loc_6076 using fun i => C.cont (d i)
  obtain ⟨a0, ha0, H⟩ := uniform_extension_forall_fin hML.both _
    (fun i b => (∀ γ : Ω ≃ₐ[C.N.1] Ω, b.TranslatedFrame γ b → ∀ a ∈ (growth_ideal i).1, γ a = a) ∧
      (∀ w, IntegralValuationPresentation b.1 w C.X.x → w (d i) ≤ 1) ∧ (∀ w, IntegralValuationPresentation b.1 w C.X.x → w (e i) ≤ 1))
    fun i => hML.both _ _ (hAF L Ω t ht C.N (growth_ideal i))
      (hML.both _ _ (hAI L Ω F t ht _ _ hnc) (hAI L Ω F t ht _ _ hnc))
  refine ⟨a0, ha0, fun b hb γ hγ f hf w hw => ?_⟩
  have H' := H b hb
  have h_mem_1614 : AlgebraicallyClosedValuedExtension L b.1 := h_mem_2400 L Ω t ht b
  have hK : GaussNormLaws L b.1 := hPL L Ω b.1 h_mem_1614
  obtain ⟨n, v, -, wed_100⟩ := h_loc_23519 L Ω F b.1 h_mem_1614 C.X.x trace_bound_of_entry_bounds hfd
  obtain ⟨j, rfl⟩ := (wed_100 w).1 hw
  have h_loc_2787 : ∀ j', IntegralValuationPresentation b.1 (v j') C.X.x := fun j' => (wed_100 (v j')).2 ⟨j', rfl⟩
  have hc : ∀ i, v j (Algebra.trace Ω⟮C.X.x⟯ F (f * e i) : F) ≤ 1 := fun i =>
    (h_loc_8987 L Ω F b.1 h_mem_1614 C.X.x (Fin (n + 1)) v wed_100 (f * e i)
      (fun j' => by rw [map_mul]; exact mul_le_one' (hf _ (h_loc_2787 j')) ((H' i).2.2 _ (h_loc_2787 j'))) j).1
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : f = ∑ i, (Algebra.trace Ω⟮C.X.x⟯ F (f * e i) : F) * d i := by
    conv_lhs => rw [← d.sum_repr f]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, Algebra.smul_def]
    rfl
  have h_loc_5232 := h_loc_7162 L Ω F b.1 h_mem_1614 (v j) C.X.x hw
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, map_sum, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [map_mul, h_loc_6076 i γ ((H' i).1 γ hγ), ← sub_mul, map_mul]
  obtain ⟨p, q, hq, hpq⟩ := h_loc_5232.2.2 Unit fun _ => Algebra.trace Ω⟮C.X.x⟯ F (f * e i)
  have hp : adjoin_image_eq_top_of_base_change b.1 (p ()) ≤ 1 := (hpq ()).1 ▸ hc i
  exact (mul_le_of_le_one_right (by positivity) ((H' i).2.1 _ hw)).trans_lt
    (gauss_valuation_automorphism h_mem_1614 hK C γ hγ h_loc_5232.1 hq hp (hpq ()).2)

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
