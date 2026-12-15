import P.CutOutInWeight_M09808
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair.IntermediateFieldValuation_3

open Module IntermediateField
open scoped NNReal

section uniform_derivation_property

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r : ℕ}

def valued_linear_size (b : Valuation Ω ℝ≥0) (x : Fin r → Ω) : ℝ≥0 := Finset.univ.sup fun i => b (x i)

theorem sum_smul_basis_fun_1 (a : Fin r → Ω) : ∑ i, a i • Pi.basisFun Ω (Fin r) i = a := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem valued_family_linear_size (b : Valuation Ω ℝ≥0) : valued_family_condition b (valued_linear_size (r := r) b) (Pi.basisFun Ω (Fin r)) := by
  intro a
  rw [sum_smul_basis_fun_1]
  rfl

theorem exists_ltwo_coordinate {e : Fin r → V} (he : LinearIndependent Ω e) :
    ∃ C : V →ₗ[Ω] (Fin r → Ω), ∀ a : Fin r → Ω, C (∑ i, a i • e i) = a := by
  obtain ⟨C, hC⟩ := LinearMap.exists_extend (Basis.span he).equivFun.toLinearMap
  refine ⟨C, fun a => ?_⟩
  have h1 : ∑ i, a i • e i = ((∑ i, a i • Basis.span he i : Submodule.span Ω (Set.range e)) : V) := by
    simp [Basis.span_apply]
  have h2 : (Basis.span he).equivFun (∑ i, a i • Basis.span he i) = a := by
    rw [← Basis.equivFun_symm_apply]
    exact LinearEquiv.apply_symm_apply _ _
  calc C (∑ i, a i • e i)
      = (C ∘ₗ (Submodule.span Ω (Set.range e)).subtype) (∑ i, a i • Basis.span he i) := by rw [h1]; rfl
    _ = a := by rw [hC]; exact h2

theorem sum_smul_pair {V' : Type} [AddCommGroup V'] [Module Ω V'] (c : Fin r → Ω) (x : Fin r → V)
    (y : Fin r → V') : ∑ i, c i • (x i, y i) = (∑ i, c i • x i, ∑ i, c i • y i) := by
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem bounded_subspace_linear_size : is_bounded_subspace (fun (b : AbsoluteValueExtensionPoint L t) (x : Fin r → Ω) => valued_linear_size b.1 x) ⊤ := by
  refine ⟨fun b => ⟨r, Pi.basisFun Ω (Fin r), (Pi.basisFun Ω (Fin r)).span_eq, valued_family_linear_size b.1⟩,
    IterateUpperBound.box_parametrization_bot, r, Pi.basisFun Ω (Fin r), (Pi.basisFun Ω (Fin r)).span_eq, ?_, 1, one_ne_zero,
    fun b _ => valued_family_linear_size b.1⟩
  intro γ b b' hm a
  simp only [sum_smul_basis_fun_1]
  unfold valued_linear_size
  simp only [hm _]

theorem valued_linear_size_top (hA : ValuationNormMeanHypotheses) (hB : TrivialPolynomialReduction L t) :
    weighted_subspace_height (fun (b : AbsoluteValueExtensionPoint L t) (x : Fin r → Ω) => valued_linear_size b.1 x) ⊤ = 0 := by
  have hD := (hA.degree L Ω t hB (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)).basis (fun b x => valued_linear_size b.1 x) r
    (Pi.basisFun Ω (Fin r)) (by rw [(Pi.basisFun Ω (Fin r)).span_eq]; exact bounded_subspace_linear_size)
    (Pi.basisFun Ω (Fin r)).linearIndependent
  rw [(Pi.basisFun Ω (Fin r)).span_eq] at hD
  rw [hD.2.1]
  have wed_100 : ∀ b : AbsoluteValueExtensionPoint L t, compact_chart_density_gluing Ω (valued_linear_size b.1) (Pi.basisFun Ω (Fin r)) = 1 := by
    intro b
    have h := (hA.norm Ω (Fin r → Ω) (Fin r → Ω) b.1).log_derivative_eq_derivative_mul_inv_prod (valued_linear_size b.1) r (Pi.basisFun Ω (Fin r)) 1
      (valued_family_linear_size b.1)
    have he : (fun i => ∑ j, (1 : Matrix (Fin r) (Fin r) Ω) i j • Pi.basisFun Ω (Fin r) j) =
        Pi.basisFun Ω (Fin r) := by
      funext i
      simp [Matrix.one_apply]
    rw [he, Matrix.det_one, map_one] at h
    exact h
  simp only [wed_100, multiplier_one]
  exact (hA.mean L Ω t hB).valuation_extension_condition_77.exists_bounded_local_ideal_expansion

end uniform_derivation_property

section SemilinearNormComparison

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : IterateUpperBound L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ} {j : V ≃+ V'}
  {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {ν' : AbsoluteValueExtensionPoint L t → V' → ℝ≥0} {e : Fin r → V}

theorem coordinate_abs_le_weighted_norm (hM : ValuationActionHypotheses L t) (hT : SemilinearNormComparison N σ j ν ν' e)
    (hH : ∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) (b : AbsoluteValueExtensionPoint L t) (a : Fin r → Ω)
    (i : Fin r) : b.1 (a i) ≤ ν' b (∑ l, a l • j (e l)) := by
  obtain ⟨b', hb'⟩ := hM.move σ b
  have hs : ∑ l, a l • j (e l) = j (∑ l, σ.symm (a l) • e l) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hT.map_aeval_eq_aeval_map_of_compatible, AlgEquiv.apply_symm_apply]
  rw [hs, hT.conj b b' hb']
  calc b.1 (a i) = b'.1 (σ.symm (a i)) := by rw [hb' (σ.symm (a i)), AlgEquiv.apply_symm_apply]
    _ ≤ _ := hH b' (fun l => σ.symm (a l)) i

theorem algebra_map_mem_of_abs_le_one (N : IterateUpperBound L t) (c : L) : algebraMap L Ω c ∈ N.1 :=
  N.1.algebraMap_mem ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩

theorem automorphism_fixes_constants (σ : Ω ≃ₐ[L⟮t⟯] Ω) (c : L) : σ (algebraMap L Ω c) = algebraMap L Ω c :=
  σ.commutes ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩

theorem abs_le_exp_neg_of_lt_one (hM : ValuationActionHypotheses L t) (b : AbsoluteValueExtensionPoint L t) {d : Ω} (hd : d ∈ N.1) (h1 : b.1 d < 1) :
    (b.1 d : ℝ) ≤ Real.exp (-b.exists_adjoin_coeffs_of_valuation_cover N) := by
  by_cases h0 : d = 0
  · simp only [h0, Valuation.map_zero, NNReal.coe_zero]
    exact (Real.exp_pos _).le
  obtain ⟨-, -, hn⟩ := hM.eventually_norm_sub_fderiv_le_second_variable N b
  obtain ⟨n, hn⟩ := hn d hd
  have h_lt_1018 : (0 : ℝ) < b.1 d :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr h0))
  have hlt : (b.1 d : ℝ) < 1 := by exact_mod_cast h1
  have hlg : 0 < eta_100 (b.1 d) := by
    unfold eta_100
    have := Real.log_neg h_lt_1018 hlt
    linarith
  have hpos := (hM.eventually_norm_sub_fderiv_le_second_variable N b).1
  rw [hn] at hlg
  have form_nonneg_of_mem : (0 : ℝ) < n := by
    by_contra hc
    have := not_lt.mp hc
    nlinarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < n := Int.cast_pos.mp form_nonneg_of_mem
    exact_mod_cast this
  have has_independent_restrictions : b.exists_adjoin_coeffs_of_valuation_cover N ≤ eta_100 (b.1 d) := by
    rw [hn]
    nlinarith
  unfold eta_100 at has_independent_restrictions
  calc (b.1 d : ℝ) = Real.exp (Real.log (b.1 d)) := (Real.exp_log h_lt_1018).symm
    _ ≤ Real.exp (-b.exists_adjoin_coeffs_of_valuation_cover N) := Real.exp_le_exp.mpr (by linarith)

theorem abs_sub_conjugate_le_exp_neg (hM : ValuationActionHypotheses L t) (b : AbsoluteValueExtensionPoint L t) (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) {g : Ω}
    (hg : g ∈ N.1) (h1 : b.1 g ≤ 1) : (b.1 (g - σ g) : ℝ) ≤ Real.exp (-b.exists_adjoin_coeffs_of_valuation_cover N) := by
  obtain ⟨c, hc⟩ := hM.residue b g h1
  have hd : g - algebraMap L Ω c ∈ N.1 := N.1.sub_mem hg (algebra_map_mem_of_abs_le_one N c)
  have module_condition_of_valuation_and_aut : σ (g - algebraMap L Ω c) = σ g - algebraMap L Ω c := by rw [map_sub, automorphism_fixes_constants]
  have he : g - σ g = (g - algebraMap L Ω c) - σ (g - algebraMap L Ω c) := by rw [module_condition_of_valuation_and_aut]; ring
  have h3 := abs_le_exp_neg_of_lt_one hM b hd hc
  have h2 : (b.1 (σ (g - algebraMap L Ω c)) : ℝ) ≤ Real.exp (-b.exists_adjoin_coeffs_of_valuation_cover N) := by rw [hcol _ hd]; exact h3
  rw [he]
  have := Valuation.map_sub b.1 (g - algebraMap L Ω c) (σ (g - algebraMap L Ω c))
  calc (b.1 ((g - algebraMap L Ω c) - σ (g - algebraMap L Ω c)) : ℝ)
      ≤ ((max (b.1 (g - algebraMap L Ω c)) (b.1 (σ (g - algebraMap L Ω c))) : ℝ≥0) : ℝ) := by
        exact_mod_cast this
    _ ≤ _ := by rw [NNReal.coe_max]; exact max_le h3 h2

variable (N σ) in
def extension_weight (b : AbsoluteValueExtensionPoint L t) : ℝ≥0 := ⟨Real.exp (-extension_weight_1 N σ b), (Real.exp_pos _).le⟩

theorem extension_factor_coe_eq_exp (b : AbsoluteValueExtensionPoint L t) : (extension_weight N σ b : ℝ) = Real.exp (-extension_weight_1 N σ b) := rfl

theorem log_weight_eq_extension_weight (b : AbsoluteValueExtensionPoint L t) : eta_100 (extension_weight N σ b) = extension_weight_1 N σ b := by
  simp [eta_100, extension_factor_coe_eq_exp]

theorem extension_factor_pos (b : AbsoluteValueExtensionPoint L t) : 0 < extension_weight N σ b :=
  NNReal.coe_pos.mp (Real.exp_pos _)

theorem semilinear_coordinate_norm_comparison (hM : ValuationActionHypotheses L t) (hT : SemilinearNormComparison N σ j ν ν' e)
    (hH : ∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) {C : V →ₗ[Ω] (Fin r → Ω)}
    {C' : V' →ₗ[Ω] (Fin r → Ω)} (hC : ∀ a, C (∑ i, a i • e i) = a) (hC' : ∀ a, C' (∑ i, a i • j (e i)) = a)
    (b : AbsoluteValueExtensionPoint L t) (p : V × V') (hp : p ∈ tag_map_of_disjoint_indices N σ j ν ν' e b) (i : Fin r) :
    b.1 ((C p.1 - C' p.2) i) ≤ extension_weight N σ b := by
  rw [← NNReal.coe_le_coe, extension_factor_coe_eq_exp]
  rcases hp with ⟨⟨g, h_loc_11898, hg⟩, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · have hp2 : p.2 = ∑ l, σ (g l) • j (e l) := by
      rw [h2, hg, map_sum]
      exact Finset.sum_congr rfl fun l _ => hT.map_aeval_eq_aeval_map_of_compatible _ _
    have hb1 : b.1 (g i) ≤ 1 := (hH b g i).trans (hg ▸ h3)
    have hb2 : b.1 (σ (g i)) ≤ 1 := (coordinate_abs_le_weighted_norm hM hT hH b (fun l => σ (g l)) i).trans (hp2 ▸ h4)
    rw [hp2, hg, hC, hC' (fun l => σ (g l)), Pi.sub_apply]
    unfold extension_weight_1
    split_ifs with hcol
    · exact abs_sub_conjugate_le_exp_neg hM b hcol (h_loc_11898 i) hb1
    · rw [neg_zero, Real.exp_zero]
      have := Valuation.map_sub b.1 (g i) (σ (g i))
      exact_mod_cast this.trans (max_le hb1 hb2)
  · obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h1
    obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h2
    simp only [Function.comp_apply] at ha'
    have hb1 : b.1 (a i) ≤ ν b p.1 := ha ▸ hH b a i
    have hb2 : b.1 (a' i) ≤ ν' b p.2 := ha' ▸ coordinate_abs_le_weighted_norm hM hT hH b a' i
    rw [← ha, ← ha', hC, hC', Pi.sub_apply]
    have := (Valuation.map_sub b.1 (a i) (a' i)).trans (max_le_max hb1 hb2)
    exact le_trans (by exact_mod_cast this) h3

theorem filtered_semilinear_norm_comparison (hM : ValuationActionHypotheses L t) (hG : WeightedRingFiltration) (hT : SemilinearNormComparison N σ j ν ν' e)
    (hH : ∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) {C : V →ₗ[Ω] (Fin r → Ω)}
    {C' : V' →ₗ[Ω] (Fin r → Ω)} (hC : ∀ a, C (∑ i, a i • e i) = a) (hC' : ∀ a, C' (∑ i, a i • j (e i)) = a)
    (b : AbsoluteValueExtensionPoint L t) (hlo_136 : Submodule.span Ω (tag_map_of_disjoint_indices N σ j ν ν' e b) = both Ω j e) (v : V × V')
    (wed_100 : v ∈ both Ω j e) :
    valued_linear_size b.1 ((C ∘ₗ LinearMap.fst Ω V V' - C' ∘ₗ LinearMap.snd Ω V V') v) ≤
      extension_weight N σ b * paired_coordinate_norm N σ j ν ν' e b v := by
  refine (hG Ω (V × V') (Fin r → Ω) (Fin r → Ω) b.1 (tag_map_of_disjoint_indices N σ j ν ν' e b)).1 (valued_linear_size b.1) ⊤ _
    (extension_weight N σ b) ⟨r, Pi.basisFun Ω (Fin r), (Pi.basisFun Ω (Fin r)).span_eq, valued_family_linear_size b.1⟩
    (fun p hp => ⟨Submodule.mem_top, Finset.sup_le fun i _ => ?_⟩) v (hlo_136 ▸ wed_100)
  exact semilinear_coordinate_norm_comparison hM hT hH hC hC' b p hp i

end SemilinearNormComparison

end w_arith.IntermediateFieldIndependence_2.Pair.IntermediateFieldValuation_3
