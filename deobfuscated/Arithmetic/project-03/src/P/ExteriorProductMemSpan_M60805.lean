module
public import P.ScaledVolumeFormIntegralExpansion_M67380
public import P.AlgebraMapMemAdjoin_M84555
public import P.NumberFieldValuationEstimate_M54293
public import P.MemOfIntegralFraction_M60376
public import P.IntegralOfAllValuationOverrings_M46036

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.exists_nonzero_smooth_multiplier
open NumberField Neron_1 Dual

namespace DifferentialCoordinateSystem

variable {K' : Type} [Field K'] {M : Type} [AddCommGroup M] [Module K' M]

theorem exterior_product_mem_span {g : ℕ} (S : Subring K')
    (hM : ∀ (s : S) (x : M), s • x = (s : K') • x) (hE : ∀ (s : S) (e : ⋀[K']^g M), s • e = (s : K') • e)
    (V : Set M) (v : Fin g → M) (wed_100 : ∀ i, v i ∈ Submodule.span S V) :
    exteriorPower.ιMulti K' g v ∈
      Submodule.span S (Set.range fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : M)) := by
  classical
  choose n c u hcu using fun i => Submodule.mem_span_set'.mp (wed_100 i)
  have hv' : v = fun i => ∑ t, ((c i t : S) : K') • ((u i t : V) : M) := by
    funext i
    rw [← hcu i]
    simp only [hM]
  rw [hv']
  have hsum := (exteriorPower.ιMulti K' g (M := M)).toMultilinearMap.map_sum
    (fun i t => ((c i t : S) : K') • ((u i t : V) : M))
  simp only [AlternatingMap.coe_multilinearMap] at hsum
  rw [hsum]
  refine Submodule.sum_mem _ fun r _ => ?_
  have aeval_smul_of_homogeneous_2 := (exteriorPower.ιMulti K' g (M := M)).toMultilinearMap.map_smul_univ
    (fun i => ((c i (r i) : S) : K')) (fun i => ((u i (r i) : V) : M))
  simp only [AlternatingMap.coe_multilinearMap] at aeval_smul_of_homogeneous_2
  rw [aeval_smul_of_homogeneous_2]
  have hmem : (∏ i, ((c i (r i) : S) : K')) ∈ S := prod_mem fun i _ => (c i (r i)).2
  rw [show (∏ i, ((c i (r i) : S) : K')) = ((⟨_, hmem⟩ : S) : K') from rfl, ← hE]
  exact Submodule.smul_mem _ (⟨_, hmem⟩ : S) (Submodule.subset_span (Set.mem_range_self
    (f := fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : M)) fun i => u i (r i)))

end DifferentialCoordinateSystem

open DifferentialCoordinateSystem in
theorem extension_of_valuation_comparison (hD : scaled_volume_form_integral_expansion) (hI : integral_mem_closure_of_base_change) (hQ : valuation_ring_integral_fraction_condition) :
    number_field_extension_condition_27 := by
  classical
  intro hF L K F _ _ _ _ _ _ a ψ nonvanishing_on_closed_ball_of_frequently g m h_loc_21430 hcov hO hc
  let O : ValuationSubring K := { h_loc_21430.toSubring with mem_or_inv_mem' := hO.1 }
  obtain ⟨L', K', _, _, _, _, _, b, O', c, n, A, f, hK, halg, hcomap, hL', hc0, hmem, heq⟩ :=
    hD hF L K F a ψ nonvanishing_on_closed_ball_of_frequently g m O hcov hc
  set ι := algebraMap K K'
  have h_loc_17866 (y : K) : ι y ∈ O' ↔ y ∈ h_loc_21430 := by
    rw [← ValuationSubring.mem_comap, hcomap]
    rfl
  set R := Subring.closure (ι '' O ∪ Set.range (algebraMap L' K')) with hR
  have h_le_2182 : R ≤ O'.toSubring := by
    refine Subring.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨y, hy, rfl⟩
      exact (h_loc_17866 y).mpr hy
    · rintro _ ⟨l, rfl⟩
      exact hL' l
  set x : Fin g → K := fun j => (m.coord j : K) with hx
  have hxb : Dua_100 L x := ((hF.dual_additive_lattice_condition L K g).1 m).1
  have h_loc_7375 : Dua_100 L' (ι ∘ x) := has_class_group_bound.dual_tangent_family_map hK hxb
  obtain ⟨hrep, -, -⟩ := (hF.dual_intermediate_valuation_restriction L K g x).2.2 hxb
  choose J blo_104 using fun o : Fin g → K => (hrep (gram_form_eq_quadratic_of_sum L 1 o)).exists
  obtain ⟨h_loc_13598, -, -⟩ := (hF.dual_intermediate_valuation_restriction L' K' g (ι ∘ x)).2.2 h_loc_7375
  set h_loc_16306 := exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (ι (x j)) with h_ne_zero_1075
  have h_ne_zero_86 : h_loc_16306 ≠ 0 := by
    have := ((hF.dual_intermediate_valuation_restriction L' K' g (ι ∘ x)).2.1).mp h_loc_7375.1
    simpa [gram_form_eq_quadratic_of_sum, h_ne_zero_1075] using this
  have hJ' (o : Fin g → K) :
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.D L' K' (ι (o i))) = ι (J o) • h_loc_16306 := by
    have h0 : ∑ j, gram_form_eq_quadratic_of_sum L (![1, -J o] j) (![o, x] j) = 0 := by
      rw [Fin.sum_univ_two]
      show gram_form_eq_quadratic_of_sum L 1 o + gram_form_eq_quadratic_of_sum L (-J o) x = 0
      rw [blo_104 o]
      simp only [gram_form_eq_quadratic_of_sum, neg_smul, add_neg_cancel]
    have h1 := (hF.dual_valued_subfield_condition L K L' K' b ι g 2 ![1, -J o] ![o, x] hK.1).1 h0
    rw [Fin.sum_univ_two] at h1
    change gram_form_eq_quadratic_of_sum L' (ι 1) (ι ∘ o) + gram_form_eq_quadratic_of_sum L' (ι (-J o)) (ι ∘ x) = 0 at h1
    simp only [gram_form_eq_quadratic_of_sum, map_one, one_smul, map_neg, neg_smul, Function.comp_apply, add_neg_eq_zero] at h1
    exact h1
  let S := O'.toSubring
  set V : Set (Ω[K'⁄L']) := (fun y => KaehlerDifferential.D L' K' (ι y)) '' O
  have h_le_487 (z : K') (hz : z ∈ R) : KaehlerDifferential.D L' K' z ∈ Submodule.span S V := by
    rw [hR] at hz
    induction hz using Subring.closure_induction with
    | mem z hz =>
      rcases hz with ⟨y, hy, rfl⟩ | ⟨l, rfl⟩
      · exact Submodule.subset_span ⟨y, hy, rfl⟩
      · rw [Derivation.map_algebraMap]
        exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | one => rw [Derivation.map_one_eq_zero]; exact Submodule.zero_mem _
    | add z₁ z₂ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | neg z _ h => rw [map_neg]; exact Submodule.neg_mem _ h
    | mul z₁ z₂ hz₁ hz₂ h₁ h₂ =>
      rw [Derivation.leibniz]
      exact Submodule.add_mem _ (Submodule.smul_mem _ (⟨z₁, h_le_2182 (hR ▸ hz₁)⟩ : S) h₂)
        (Submodule.smul_mem _ (⟨z₂, h_le_2182 (hR ▸ hz₂)⟩ : S) h₁)
  have h_loc_24513 (y : K') (hy : y ∈ O') : KaehlerDifferential.D L' K' y ∈ Submodule.span S V := by
    obtain ⟨r, s, hr, hs, hs0, hsi, uniform_points_of_torsion_orbit_sum⟩ := hQ K K' O O' halg hcomap y hy
    have hlb := (KaehlerDifferential.D L' K').leibniz y s
    rw [uniform_points_of_torsion_orbit_sum] at hlb
    have hy' : KaehlerDifferential.D L' K' y =
        s⁻¹ • (KaehlerDifferential.D L' K' r - y • KaehlerDifferential.D L' K' s) := by
      rw [hlb, add_sub_cancel_left, inv_smul_smul₀ hs0]
    rw [hy']
    exact Submodule.smul_mem _ (⟨s⁻¹, hsi⟩ : S) (Submodule.sub_mem _ (h_le_487 r (hI L K L' K' b O hK hc r hr))
      (Submodule.smul_mem _ (⟨y, hy⟩ : S) (h_le_487 s (hI L K L' K' b O hK hc s hs))))
  set exists_finite_bihomogeneous_relations : Set (⋀[K']^g Ω[K'⁄L']) :=
    Set.range fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : Ω[K'⁄L'])
  have h_exists_77 (j : Fin n) :
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.D L' K' (f j i)) ∈ Submodule.span S exists_finite_bihomogeneous_relations :=
    exterior_product_mem_span S (fun _ _ => rfl) (fun _ _ => rfl) V _ fun i => h_loc_24513 _ ((hmem j).2 i)
  let Num_100 : K' → Prop := fun z => z = 0 ∨ ∃ o : Fin g → K, (∀ i, o i ∈ h_loc_21430) ∧ J o ≠ 0 ∧ z * (ι (J o))⁻¹ ∈ O'
  have h_loc_21843 (e) (he : e ∈ Submodule.span S exists_finite_bihomogeneous_relations) : ∃ z, e = z • h_loc_16306 ∧ Num_100 z := by
    induction he using Submodule.span_induction with
    | mem e he =>
      obtain ⟨u, rfl⟩ := he
      choose o ho polynomial_bound_of_arithmetic_point using fun i => (u i).2
      have hu : (fun i => ((u i : V) : Ω[K'⁄L'])) = fun i => KaehlerDifferential.D L' K' (ι (o i)) :=
        funext fun i => (polynomial_bound_of_arithmetic_point i).symm
      refine ⟨ι (J o), ?_, ?_⟩
      · show exteriorPower.ιMulti K' g (fun i => ((u i : V) : Ω[K'⁄L'])) = _
        rw [hu, hJ']
      by_cases h0 : J o = 0
      · left
        rw [h0, map_zero]
      · right
        refine ⟨o, ho, h0, ?_⟩
        rw [mul_inv_cancel₀ ((map_ne_zero ι).mpr h0)]
        exact O'.one_mem
    | zero => exact ⟨0, (zero_smul _ _).symm, Or.inl rfl⟩
    | add e₁ e₂ _ _ h₁ h₂ =>
      obtain ⟨z₁, rfl, g₁⟩ := h₁
      obtain ⟨z₂, rfl, g₂⟩ := h₂
      refine ⟨z₁ + z₂, (add_smul _ _ _).symm, ?_⟩
      rcases g₁ with rfl | ⟨o₁, ho₁, hJ₁, hz₁⟩
      · simpa using g₂
      rcases g₂ with rfl | ⟨o₂, ho₂, h_le_2898, hz₂⟩
      · rw [add_zero]
        exact Or.inr ⟨o₁, ho₁, hJ₁, hz₁⟩
      right
      have h_ne_zero_1108 : ι (J o₁) ≠ 0 := (map_ne_zero ι).mpr hJ₁
      have h_ne_zero_591 : ι (J o₂) ≠ 0 := (map_ne_zero ι).mpr h_le_2898
      rcases O.mem_or_inv_mem (J o₂ / J o₁) with h | h
      · refine ⟨o₁, ho₁, hJ₁, ?_⟩
        have hq : ι (J o₂ / J o₁) ∈ O' := (h_loc_17866 _).mpr h
        have he : (z₁ + z₂) * (ι (J o₁))⁻¹ = z₁ * (ι (J o₁))⁻¹ + z₂ * (ι (J o₂))⁻¹ * ι (J o₂ / J o₁) := by
          rw [map_div₀]
          field_simp
        rw [he]
        exact add_mem hz₁ (mul_mem hz₂ hq)
      · refine ⟨o₂, ho₂, h_le_2898, ?_⟩
        have hq : ι (J o₁ / J o₂) ∈ O' := (h_loc_17866 _).mpr (by rw [inv_div] at h; exact h)
        have he : (z₁ + z₂) * (ι (J o₂))⁻¹ = z₁ * (ι (J o₁))⁻¹ * ι (J o₁ / J o₂) + z₂ * (ι (J o₂))⁻¹ := by
          rw [map_div₀]
          field_simp
        rw [he]
        exact add_mem (mul_mem hz₁ hq) hz₂
    | smul s e _ h =>
      obtain ⟨z, rfl, hz⟩ := h
      refine ⟨(s : K') * z, ?_, ?_⟩
      · show (s : K') • (z • h_loc_16306) = _
        rw [smul_smul]
      rcases hz with rfl | ⟨o, ho, h_loc_36, h_ne_208⟩
      · left
        rw [mul_zero]
      · right
        refine ⟨o, ho, h_loc_36, ?_⟩
        rw [mul_assoc]
        exact mul_mem s.2 h_ne_208
  have h_loc_14233 : (∑ j, A j • exteriorPower.ιMulti K' g fun i => KaehlerDifferential.D L' K' (f j i)) ∈
      Submodule.span S exists_finite_bihomogeneous_relations :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (⟨A j, (hmem j).1⟩ : S) (h_exists_77 j)
  obtain ⟨z, hz, h_ne_zero_105⟩ := h_loc_21843 _ h_loc_14233
  rw [← heq] at hz
  have hφ : algebraMap L' K' c * ι (m.coeff : K) = z := by
    apply smul_left_injective K' h_ne_zero_86
    simp only
    rw [← hz, AffineFunctionFieldModel.base_change_volume_form, smul_smul]
  have hc' : algebraMap L' K' c ≠ 0 := (map_ne_zero _).mpr hc0
  have h_loc_8439 : z ≠ 0 := by
    rw [← hφ]
    exact mul_ne_zero hc' ((map_ne_zero _).mpr (by exact_mod_cast m.coeff_ne_zero))
  obtain ⟨o, ho, h_loc_36, h_ne_208⟩ := h_ne_zero_105.resolve_left h_loc_8439
  have h_ne_zero_606 : ι (J o) ≠ 0 := (map_ne_zero ι).mpr h_loc_36
  have hq : (m.coeff : K) / J o ∈ h_loc_21430 := by
    rw [← h_loc_17866, map_div₀]
    have he : ι (m.coeff : K) / ι (J o) = algebraMap L' K' c⁻¹ * (z * (ι (J o))⁻¹) := by
      rw [← hφ, map_inv₀]
      field_simp
    rw [he]
    exact mul_mem (hL' _) h_ne_208
  refine ⟨1, fun _ => (m.coeff : K) / J o, fun _ => o, fun _ => ⟨hq, ho⟩, ?_⟩
  have h1 := blo_104 o
  simp only [gram_form_eq_quadratic_of_sum, one_smul] at h1
  rw [Fin.sum_univ_one, h1, smul_smul, div_mul_cancel₀ _ h_loc_36, AffineFunctionFieldModel.base_change_volume_form]
  simp [hx]

public theorem number_field_extension_condition_64 : number_field_extension_condition_27 :=
  extension_of_valuation_comparison number_field_valuation_estimate_4 valuation_normalization_1 valuation_comparison_10

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.exists_nonzero_smooth_multiplier
