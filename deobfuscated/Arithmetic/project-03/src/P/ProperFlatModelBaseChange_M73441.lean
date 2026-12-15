module
public import P.WittCoordinateRelations_M53833
public import P.ValuationProperty_M38584
public import P.DerivationMvPolynomialAeval_M59310

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual
open scoped NNReal ENNReal
open NumberField Neron_1

private theorem proper_flat_model_base_change (h : gram_sum_zero_base_change) {L K F : Type} [Field L] [CharZero L] [Field K] [Algebra L K] [Field F]
    [Algebra base_field F] {a : L →+* base_field} {ψ : K →+* F} (hψ : ProperFlatModel a ψ) {g : ℕ} {φ : K} {x : Fin g → K} {O : Set K}
    {O' : Set F} (le : ∀ y ∈ O, ψ y ∈ O') (r : RegularOn_1 L O (gram_form_eq_quadratic_of_sum L φ x)) :
    RegularOn_1 base_field O' (gram_form_eq_quadratic_of_sum base_field (ψ φ) (ψ ∘ x)) := by
  obtain ⟨n, b, f, hb, e⟩ := r
  refine ⟨n, ψ ∘ b, fun j => ψ ∘ f j, fun j => ⟨le _ (hb j).1, fun i => le _ ((hb j).2 i)⟩, ?_⟩
  have := (h L K base_field F a ψ g (n + 1) (Fin.cons (-φ) b) (Fin.cons x f) hψ.1).1 (by
    simpa [Fin.sum_univ_succ, gram_form_eq_quadratic_of_sum, neg_add_eq_zero] using e)
  simpa [Fin.sum_univ_succ, gram_form_eq_quadratic_of_sum, neg_add_eq_zero] using this

public theorem number_field_valuation_ring_property : ring_extension_condition_2 := by
  intro K₀ hP hQ hG hN hM K _ A m hm
  obtain ⟨F, _, _, ψ, G, hψ, local_orbit_comparison, inv, comp⟩ := hG K A m hm
  refine ⟨F, _, _, ψ, hψ, local_orbit_comparison, fun 𝒩 h c hc s => ?_⟩
  obtain ⟨w, hw⟩ := (K₀.dual_extends_number_field_embedding K (algebraMap K base_field)).2.1 s
  have h_loc_12373 : ∀ d : K, ψ (algebraMap K _ d) = algebraMap base_field F (algebraMap K base_field d) := RingHom.congr_fun hψ.1
  have key : ∀ (v : Valuation F ℝ≥0) t z, top_form_bound s v (gram_form_eq_quadratic_of_sum base_field (ψ m.coeff) fun j => ψ (m.coord j)) t →
      (∀ y ∈ 𝒩.localRing_1 z, v (ψ y) ≤ 1) → s.v (algebraMap K base_field c) * t ≤ 1 := by
    rintro v _ z ⟨wed_100, T, χ, hT, e, rfl⟩ le
    refine (hN F s _ (ψ (algebraMap K _ c * m.coeff)) (ψ ∘ fun j => m.coord j)).1 v _
      ⟨wed_100, T, ψ (algebraMap K _ c) * χ, hT, ?_, by rw [map_mul, h_loc_12373, wed_100.const]⟩
      (proper_flat_model_base_change K₀.dual_valued_subfield_condition hψ le (by simpa [gram_form_eq_quadratic_of_sum, AffineFunctionFieldModel.base_change_volume_form, mul_smul] using hc z))
    simp only [gram_form_eq_quadratic_of_sum, map_mul, mul_smul, Function.comp] at e ⊢
    rw [e]
  obtain h | h := h
  · obtain ⟨z, O, k, φ, k₀, hz, hO, norm_bound_operator_action, mul, fix⟩ := hP K A 𝒩 w s.p s.prime.pos h
    obtain ⟨T, hT⟩ := number_ring_condition_3.dedekind_field_condition_holds_14 K _ _ w O _ m.isTranscendenceBasis hO norm_bound_operator_action
    obtain ⟨ν, v, j, hν, j₀, eve_101, wed_100, fr, cut⟩ := hQ K _ F _ ψ hψ _ s w O T φ hw hT
      (((K₀.dual_intermediate_valuation_restriction K _ _ _).2.2 ((K₀.dual_additive_lattice_condition K _ _).1 m).1).2.1 T hT.indep) fix
    obtain ⟨χ, e, -⟩ := ((K₀.dual_intermediate_valuation_restriction base_field F _ _).2.2 fr.basis).1 (gram_form_eq_quadratic_of_sum base_field (ψ m.coeff) fun j => ψ (m.coord j))
    have exists_uniform_valuation_bound_of_is_algebraic : ∀ i : ℕ, G.pt (ν ^ i) = s.p ^ (k * i) • G.pt (AlgHom.id base_field F) := fun i => by
      induction i with
      | zero => exact (one_smul ℕ _).symm
      | succ i ih =>
        rw [pow_succ, show ν ^ i * ν = (ν ^ i).comp ν from rfl, ← G.map_pt, comp _ φ ν mul hν, map_nsmul, G.map_pt,
          AlgHom.comp_id, ih, smul_smul, ← pow_add, mul_add, mul_one, add_comm]
    obtain ⟨n, n₀, hn⟩ := (hN F s _ _ _).2 local_orbit_comparison
    have fin : weighted_local_height s (ψ m.coeff) (fun j => ψ (m.coord j)) < ⊤ := lt_top_iff_ne_top.2 fun q => by
      simpa [q, n₀.ne'] using hn s
    refine (mul_le_mul_right (hM F G s _ _ _ _ _ v _ inv fin (Nat.mul_pos k₀ j₀) (exists_uniform_valuation_bound_of_is_algebraic j) eve_101 ⟨wed_100, _, χ, fr, e, rfl⟩) _).trans ?_
    exact_mod_cast key v _ z ⟨wed_100, _, χ, fr, e, rfl⟩ fun y hy => (cut y).1 (by rwa [hz] at hy)
  · simp only [weighted_local_height, ENNReal.mul_iSup]
    refine iSup₂_le fun v t => iSup_le fun ht => ?_
    have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
    obtain ⟨z, hz⟩ := valuation_property K (𝓞 K) ⊥ A 𝒩 h (v.comap ψ).valuationSubring fun r => by
      rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, h_loc_12373, ht.1.const, hw]
      exact w.valuation_le_one r
    exact_mod_cast key v t z ht fun y hy => hz hy

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
