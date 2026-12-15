import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace valuation_comparison_eq

theorem residue_zero_iff_valuation_small {M : ProjectiveImageCriterion} (Γ : DifferentialMatrixModel M) (x : Γ.V) :
    Γ.ρ x = 0 ↔ Γ.V.valuation x.1 < 1 := by
  rw [← RingHom.mem_ker, IsLocalRing.ker_eq_maximalIdeal Γ.ρ Γ.exists_theta_mem_mul_with_smul_identity]
  exact Γ.V.valuation_lt_one_iff x

theorem valuation_lt_one_iff_mem_maximal_ideal {M : ProjectiveImageCriterion} (Γ : DifferentialMatrixModel M) (a : M.O) :
    Γ.V.valuation (algebraMap M.O M.K a) < 1 ↔ a ∈ IsLocalRing.maximalIdeal M.O := by
  have h := residue_zero_iff_valuation_small Γ ⟨_, Γ.base a⟩
  rw [Γ.const a, map_eq_zero_iff _ (algebraMap M.extended_coordinate_values Γ.L).injective,
    IsLocalRing.residue_eq_zero_iff] at h
  exact h.symm

theorem compatible_valued_derivations_agree {M : ProjectiveImageCriterion} (hG : DifferentialCoordinateSystem) {Γ Γ' : DifferentialMatrixModel M} {Q : ValuationSubring Γ.L}
    {Q' : ValuationSubring Γ'.L} {A : Subalgebra M.O M.K} (hA : CompatibleValuedDerivations Γ Q A)
    (hA' : CompatibleValuedDerivations Γ' Q' A) {s : M.K} (hs : s ∈ A) (h1 : Γ.V.valuation s = 1) :
    Γ'.V.valuation s = 1 := by
  by_contra eva_108
  have hlt : Γ'.V.valuation s < 1 :=
    lt_of_le_of_ne ((Γ'.V.valuation_le_one_iff s).2 (hA'.le hs)) eva_108
  obtain ⟨a, ha⟩ := (hG M Γ').2.2.1 s
  have h_subset_92 : algebraMap M.F M.K a ∈ Γ'.V := by
    rw [← Γ'.V.valuation_le_one_iff, ← ha]
    exact hlt.le
  obtain ⟨a0, rfl⟩ := ((hG M Γ').2.2.2.1 a).1 h_subset_92
  rw [← IsScalarTower.algebraMap_apply] at ha
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have height_cons_one_le_sum : Γ'.V.valuation s ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
  have ha0 : algebraMap M.O M.K a0 ≠ 0 := (Valuation.ne_zero_iff _).1 (ha ▸ height_cons_one_le_sum)
  obtain ⟨g, hg⟩ : ∃ g, g = s * (algebraMap M.O M.K a0)⁻¹ := ⟨_, rfl⟩
  have hsg : a0 • g = s := by
    rw [Algebra.smul_def, hg, mul_comm s, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  have hg1 : Γ'.V.valuation g = 1 := by
    rw [hg, map_mul, map_inv₀, ← ha, mul_inv_cancel₀ height_cons_one_le_sum]
  have hgV : g ∈ Γ'.V := (Γ'.V.valuation_le_one_iff g).1 hg1.le
  have hgA : g ∈ A := hA'.exists_forall_of_finite_prefix g hgV a0 (by rintro rfl; exact ha0 (map_zero _))
    (by rw [hsg]; exact hs)
  have h_le_6368 : Γ.V.valuation g ≤ 1 := (Γ.V.valuation_le_one_iff g).2 (hA.le hgA)
  have hm : a0 ∈ IsLocalRing.maximalIdeal M.O := (valuation_lt_one_iff_mem_maximal_ideal Γ' a0).1 (ha ▸ hlt)
  have hlt' := (valuation_lt_one_iff_mem_maximal_ideal Γ a0).2 hm
  have hslt : Γ.V.valuation s < 1 := by
    rw [← hsg, Algebra.smul_def, map_mul]
    calc _ ≤ Γ.V.valuation (algebraMap M.O M.K a0) * 1 := by gcongr
      _ < 1 := by rwa [mul_one]
  exact absurd h1 hslt.ne

theorem valuation_subring_le_of_compatible {M : ProjectiveImageCriterion} (hG : DifferentialCoordinateSystem) {Γ Γ' : DifferentialMatrixModel M} {Q : ValuationSubring Γ.L}
    {Q' : ValuationSubring Γ'.L} {A : Subalgebra M.O M.K} (hA : CompatibleValuedDerivations Γ Q A)
    (hA' : CompatibleValuedDerivations Γ' Q' A) : Γ.V ≤ Γ'.V := by
  intro f hf
  obtain ⟨c, hc, h_loc_24499, -⟩ := hA.exists_chart_for_parameter_fiber
  have h_mem_256 : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hA.le (h_loc_24499 hx)
  obtain ⟨s, hs, hs1, finite_place_sum_of_projective_image⟩ := ((hG M Γ).2.2.2.2 c hc h_mem_256).1 f hf
  have hs' := compatible_valued_derivations_agree hG hA hA' (h_loc_24499 hs) hs1
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, map_zero] at hs'
    exact zero_ne_one hs'
  have hinv : s⁻¹ ∈ Γ'.V :=
    (Γ'.V.valuation_le_one_iff _).1 (le_of_eq (by rw [map_inv₀, hs', inv_one]))
  have hfe : f = s⁻¹ * (s * f) := by rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  rw [hfe]
  exact mul_mem hinv (hA'.le (h_loc_24499 finite_place_sum_of_projective_image))

theorem valuation_of_nonzero_constant_coeff {K : Type} [Field K] (W : ValuationSubring K) {s : K} (hs : s ∈ W)
    (hsi : s⁻¹ ∈ W) (hs0 : s ≠ 0) : W.valuation s = 1 := by
  have h1 := (W.valuation_le_one_iff s).2 hs
  have h2 := (W.valuation_le_one_iff _).2 hsi
  have hm : W.valuation s * W.valuation s⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hs0, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = W.valuation s * W.valuation s⁻¹ := hm.symm
    _ ≤ W.valuation s * 1 := by gcongr
    _ = W.valuation s := mul_one _

theorem domination_of_compatible_valuations {M : ProjectiveImageCriterion} {Γ Γ' : DifferentialMatrixModel M} {Q : ValuationSubring Γ.L}
    {Q' : ValuationSubring Γ'.L} {A A' : Subalgebra M.O M.K} (hA : CompatibleValuedDerivations Γ Q A)
    (hA' : CompatibleValuedDerivations Γ' Q' A') (W : ValuationSubring M.K) (hW : Dominates_1 W (A : Set M.K))
    (hW' : Dominates_1 W (A' : Set M.K)) : A ≤ A' := by
  intro x hx
  obtain ⟨c, hc, h_loc_24499, hloc⟩ := hA.exists_chart_for_parameter_fiber
  obtain ⟨c', hc', h_loc_4555, -⟩ := hA'.exists_chart_for_parameter_fiber
  obtain ⟨s, hs, hs0, hsi, hsx⟩ := hloc x hx
  have h_loc_17032 : (c.1 : Set M.K) ⊆ W := fun y hy => hW.1 (h_loc_24499 hy)
  have h_exists_157 : (c'.1 : Set M.K) ⊆ W := fun y hy => hW'.1 (h_loc_4555 hy)
  obtain ⟨t, ht, mem_base_of_mem_dvr_localizations, htx⟩ := M.atlas.separated W c' hc' c hc h_exists_157 h_loc_17032 (s * x) hsx
  obtain ⟨u, hu, hu1, hus⟩ := M.atlas.separated W c' hc' c hc h_exists_157 h_loc_17032 s hs
  have hs1 : W.valuation s = 1 := valuation_of_nonzero_constant_coeff W (hW.1 (h_loc_24499 hs)) (hW.1 hsi) hs0
  have he1 : W.valuation (u * s * t) = 1 := by
    rw [map_mul, map_mul, hu1, hs1, mem_base_of_mem_dvr_localizations, one_mul, one_mul]
  have he0 : u * s * t ≠ 0 := by
    intro h
    rw [h, map_zero] at he1
    exact zero_ne_one he1
  have five_dimensional_bracket : (u * s * t)⁻¹ ∈ A' := hW'.2 _ (h_loc_4555 (c'.1.mul_mem hus ht)) he1
  have hxe : x = (u * s * t)⁻¹ * (u * (t * (s * x))) := by
    rw [show u * (t * (s * x)) = u * s * t * x by ring, ← mul_assoc, inv_mul_cancel₀ he0,
      one_mul]
  rw [hxe]
  exact A'.mul_mem five_dimensional_bracket (A'.mul_mem (h_loc_4555 hu) (h_loc_4555 htx))

end valuation_comparison_eq

theorem valuation_comparison_eq : dedekind_height_of_bounded_interpolation := by
  intro hG M Γ Γ' Q Q' A A' hA hA'
  refine ⟨fun W hW hW' => le_antisymm (valuation_comparison_eq.domination_of_compatible_valuations hA hA' W hW hW')
    (valuation_comparison_eq.domination_of_compatible_valuations hA' hA W hW' hW), ?_⟩
  rintro rfl
  exact le_antisymm (valuation_comparison_eq.valuation_subring_le_of_compatible hG hA hA')
    (valuation_comparison_eq.valuation_subring_le_of_compatible hG hA' hA)

end w_arith.SmoothCurve_1
