module
public import P.ExteriorProductMemSpan_M60805
public import P.DerivationMvPolynomialAeval_M59310
public import P.HeightOneNormBound_M99019
public import P.ValuationEqExpNegOfOrderEq_M16539

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open NumberField IsDedekindDomain Neron_1 Dual
open scoped NNReal ENNReal nonZeroDivisors

namespace exists_nonzero_smooth_multiplier

theorem valuation_restriction_dichotomy {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : Subalgebra (𝓞 L) K) (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) :
    (∀ c : L, algebraMap L K c ∈ O) ∨
      ∃ w : HeightOneSpectrum (𝓞 L), ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1 := by
  classical
  by_cases h : ∀ c : L, algebraMap L K c ∈ O
  · exact Or.inl h
  right
  push_neg at h
  obtain ⟨c₀, hc₀⟩ := h
  let V : ValuationSubring L := (number_ring_condition_3.valuation_subring_of_subalgebra O hO).comap (algebraMap L K)
  have hV : ∀ c, c ∈ V ↔ algebraMap L K c ∈ O := fun c => by
    rw [ValuationSubring.mem_comap]
    exact Iff.rfl
  have hint : ∀ r : 𝓞 L, (r : L) ∈ V := fun r => by
    rw [hV, ← IsScalarTower.algebraMap_apply]
    exact O.algebraMap_mem r
  let p : Ideal (𝓞 L) :=
    { carrier := {r | V.valuation (algebraMap (𝓞 L) L r) < 1}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, map_add] at hx hy ⊢
        exact lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt hx hy)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at hx ⊢
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hint c))) hx }
  have hp : ∀ r : 𝓞 L, r ∈ p ↔ V.valuation (r : L) < 1 := fun r => Iff.rfl
  have h_loc_20885 : ∀ x y : 𝓞 L, ((x * y : 𝓞 L) : L) = (x : L) * (y : L) := fun x y => map_mul (algebraMap (𝓞 L) L) x y
  have hprime : p.IsPrime := by
    refine ⟨fun h1 => ?_, fun {x y} hxy => ?_⟩
    · have := (hp 1).1 (h1 ▸ Submodule.mem_top)
      simp at this
    · rw [hp, h_loc_20885, map_mul] at hxy
      by_contra eva_108
      push_neg at eva_108
      rw [hp, hp, not_lt, not_lt] at eva_108
      have hx1 := le_antisymm ((V.valuation_le_one_iff _).2 (hint x)) eva_108.1
      have hy1 := le_antisymm ((V.valuation_le_one_iff _).2 (hint y)) eva_108.2
      rw [hx1, hy1, one_mul] at hxy
      exact lt_irrefl _ hxy
  have eva_108 : p ≠ ⊥ := by
    intro hbot
    apply hc₀
    obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.mk'_surjective (𝓞 L)⁰ c₀
    dsimp only at hrd
    rw [← hrd, ← hV, IsFractionRing.mk'_eq_div]
    have has_matrix_derivative_at_ratio : (d : 𝓞 L) ≠ 0 := nonZeroDivisors.ne_zero d.2
    have exists_normalized_moment_derivative : V.valuation ((d : 𝓞 L) : L) = 1 := by
      refine le_antisymm ((V.valuation_le_one_iff _).2 (hint _)) (not_lt.1 fun hlt => has_matrix_derivative_at_ratio ?_)
      have : (d : 𝓞 L) ∈ p := (hp _).2 hlt
      rw [hbot] at this
      exact this
    rw [div_eq_mul_inv]
    refine V.mul_mem _ _ (hint r) ((V.valuation_le_one_iff _).1 ?_)
    rw [map_inv₀, exists_normalized_moment_derivative, inv_one]
  let w : HeightOneSpectrum (𝓞 L) := ⟨p, hprime, eva_108⟩
  refine ⟨w, fun c => ?_⟩
  rw [← hV]
  refine Neron_1.number_ring_factorization.height_one_norm_bound L w V hint (fun r hr x hx hrx => ?_) c
  have h1 : V.valuation ((r : L) * x) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hx)) ((hp r).1 hr)
  rw [hrx, map_one] at h1
  exact lt_irrefl _ h1

theorem affine_function_field_model_condition (hF : WittCoordinateRelations) {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F]
    [Algebra base_field F] (a : L →+* base_field) (ψ : K →+* F) (nonvanishing_on_closed_ball_of_frequently : ProperFlatModel a ψ) {g : ℕ} (m : AffineFunctionFieldModel L K g)
    (n : ℕ) (hn : ∀ s : AbsoluteValueExtensionPoint, s.v n * weighted_local_height s (ψ m.coeff) (fun j => ψ (m.coord j)) ≤ 1)
    (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (hO : IsSmoothPlace_1 L O)
    (hw : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) :
    RegularOn_1 L (O : Set K) (algebraMap L K (n : L) • m.base_change_volume_form L K) := by
  obtain ⟨hxb, -⟩ := (hF.dual_additive_lattice_condition L K g).1 m
  obtain ⟨T, hT⟩ := number_ring_condition_3.dedekind_field_condition_holds_14 L K g w O (fun j => (m.coord j : K))
    m.isTranscendenceBasis hO hw
  have hle_123 : Dua_100 L T := ((hF.dual_intermediate_valuation_restriction L K g (fun j => (m.coord j : K))).2.2 hxb).2.1 T hT.indep
  obtain ⟨h_loc_16503, h_loc_20390, -⟩ := ((hF.dual_intermediate_valuation_restriction L K g T).2.2 hle_123).1 (m.base_change_volume_form L K)
  obtain ⟨s, hs⟩ := (hF.dual_extends_number_field_embedding L a).1 w
  obtain ⟨v, hvp, hvf, h_iff_47⟩ := hF.dual_dedekind_condition L K F a ψ nonvanishing_on_closed_ball_of_frequently g s w O T hs hT hle_123
  have complex_function_pairing : m.base_change_volume_form L K = gram_form_eq_quadratic_of_sum L (m.coeff : K) (fun j => (m.coord j : K)) := by
    simp [AffineFunctionFieldModel.base_change_volume_form, gram_form_eq_quadratic_of_sum]
  have hrel := (hF.dual_valued_subfield_condition L K base_field F a ψ g 2 ![(m.coeff : K), -h_loc_16503] ![fun j => (m.coord j : K), T] nonvanishing_on_closed_ball_of_frequently.1).1 (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← complex_function_pairing, h_loc_20390]
    simp [gram_form_eq_quadratic_of_sum, neg_smul])
  rw [Fin.sum_univ_two] at hrel
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hrel
  have h_loc_20454 : gram_form_eq_quadratic_of_sum base_field (ψ m.coeff) (fun j => ψ (m.coord j)) = gram_form_eq_quadratic_of_sum base_field (ψ h_loc_16503) (ψ ∘ T) := by
    rw [← sub_eq_zero, ← hrel]
    simp [gram_form_eq_quadratic_of_sum, neg_smul, sub_eq_add_neg]
  have hnorm : top_form_bound s v (gram_form_eq_quadratic_of_sum base_field (ψ m.coeff) (fun j => ψ (m.coord j))) (v (ψ h_loc_16503)) :=
    ⟨hvp, ψ ∘ T, ψ h_loc_16503, hvf, h_loc_20454, rfl⟩
  have hle : ((v (ψ h_loc_16503) : ℝ≥0) : ℝ≥0∞) ≤ weighted_local_height s (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    unfold weighted_local_height
    exact le_iSup_of_le v (le_iSup_of_le (v (ψ h_loc_16503)) (le_iSup_of_le hnorm le_rfl))
  have hmul : ((s.v n * v (ψ h_loc_16503) : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
    rw [ENNReal.coe_mul]
    exact (mul_le_mul' le_rfl hle).trans (hn s)
  have hv1 : v (ψ (algebraMap L K (n : L) * h_loc_16503)) ≤ 1 := by
    have h_loc_12245 : ψ (algebraMap L K (n : L)) = algebraMap base_field F (n : base_field) := by simp
    rw [map_mul, h_loc_12245, map_mul, hvp.const]
    exact_mod_cast hmul
  have hmem : algebraMap L K (n : L) * h_loc_16503 ∈ O := (h_iff_47 _).2 hv1
  rw [h_loc_20390, gram_form_eq_quadratic_of_sum, smul_smul]
  refine ⟨1, ![algebraMap L K (n : L) * h_loc_16503], ![T], fun j => ⟨?_, fun i => ?_⟩, by simp⟩
  · fin_cases j
    simpa using hmem
  · fin_cases j
    simpa using hT.mem i

theorem regular_on_smul {L K S : Type} [Field L] [Field K] [Algebra L K] [CommRing S] [Algebra S K] {g : ℕ}
    {O : Subalgebra S K} {t : K}
    (ht : t ∈ O) {ω : ⋀[K]^g Ω[K⁄L]} (h : RegularOn_1 L (O : Set K) ω) : RegularOn_1 L (O : Set K) (t • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => t * a j, f, fun j => ⟨mul_mem ht (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

theorem ring_condition_of_number_field_extension (hgen : number_field_extension_condition_27) : ring_condition_8 := by
  intro hF h_loc_19003 L K F _ _ _ _ _ _ a ψ nonvanishing_on_closed_ball_of_frequently g m hcov
  have h_loc_18392 := fun O hO hc => hgen hF L K F a ψ nonvanishing_on_closed_ball_of_frequently g m O hcov hO hc
  by_cases hs : Nonempty AbsoluteValueExtensionPoint
  · obtain ⟨s⟩ := hs
    obtain ⟨n, hn, hnb⟩ := (h_loc_19003 F s g (ψ m.coeff) (fun j => ψ (m.coord j))).2 hcov
    refine ⟨(n : L), fun O hO _ => ?_, by exact_mod_cast hn.ne'⟩
    rcases valuation_restriction_dichotomy O hO.1 with hc | ⟨w, hw⟩
    · exact regular_on_smul (hc n) (h_loc_18392 O hO hc)
    · exact affine_function_field_model_condition hF a ψ nonvanishing_on_closed_ball_of_frequently m n hnb w O hO hw
  · refine ⟨1, fun O hO _ => ?_, one_ne_zero⟩
    rcases valuation_restriction_dichotomy O hO.1 with hc | ⟨w, _⟩
    · rw [map_one, one_smul]
      exact h_loc_18392 O hO hc
    · exact absurd ⟨((hF.dual_extends_number_field_embedding L a).1 w).choose⟩ hs

end exists_nonzero_smooth_multiplier

public theorem arithmetic_ring_condition : ring_condition_8 :=
  exists_nonzero_smooth_multiplier.ring_condition_of_number_field_extension exists_nonzero_smooth_multiplier.number_field_extension_condition_64

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
