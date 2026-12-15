module
public import P.IntegralPolynomialSystemCondition_M61311

public section

noncomputable section

namespace Corollaries_1

open Polynomial Finset Real NumberField Module

private lemma norm_leading_coeff_mul_root_le (f : ℤ[X]) (hf : f ≠ 0) {Y : ℝ} (hY : 0 ≤ Y)
    (hc : ∀ i, |(f.coeff i : ℝ)| ≤ Y) (z : ℂ) (hz : (f.map (Int.castRingHom ℂ)).IsRoot z) :
    ‖(f.leadingCoeff : ℂ) * z‖ ≤ Y + |(f.leadingCoeff : ℝ)| := by
  set p := f.map (Int.castRingHom ℂ) with hp
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hp0 : p ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hf
  have hlc : p.leadingCoeff = (f.leadingCoeff : ℂ) := by
    rw [hp, Polynomial.leadingCoeff_map_of_injective hinj]
    rfl
  have ha : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf
  have h_mem_925 : 0 < |(f.leadingCoeff : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 ha)
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hp0 hz
  have hsup : (Finset.range p.natDegree).sup (fun j => ‖p.coeff j‖₊) ≤ Y.toNNReal := by
    refine Finset.sup_le fun j _ => ?_
    rw [Real.le_toNNReal_iff_coe_le hY, coe_nnnorm, hp, Polynomial.coeff_map, eq_intCast,
      Complex.norm_intCast]
    exact hc j
  have h_loc_2240 : (((Finset.range p.natDegree).sup (fun j => ‖p.coeff j‖₊) : NNReal) : ℝ) ≤ Y := by
    have := NNReal.coe_le_coe.2 hsup
    rwa [Real.coe_toNNReal _ hY] at this
  have hb : (Polynomial.cauchyBound p : ℝ) ≤ Y / |(f.leadingCoeff : ℝ)| + 1 := by
    unfold Polynomial.cauchyBound
    rw [NNReal.coe_add, NNReal.coe_div, coe_nnnorm, hlc, Complex.norm_intCast, NNReal.coe_one]
    gcongr
  have hz' : ‖z‖ ≤ Y / |(f.leadingCoeff : ℝ)| + 1 := by
    have h2 := NNReal.coe_lt_coe.2 h
    rw [coe_nnnorm] at h2
    exact h2.le.trans hb
  rw [norm_mul, Complex.norm_intCast]
  calc |(f.leadingCoeff : ℝ)| * ‖z‖ ≤ |(f.leadingCoeff : ℝ)| * (Y / |(f.leadingCoeff : ℝ)| + 1) :=
        mul_le_mul_of_nonneg_left hz' h_mem_925.le
    _ = Y + |(f.leadingCoeff : ℝ)| := by field_simp

private lemma abs_discr_le_power_basis (K : Type*) [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (hgen : IsIntegral ℤ pb.gen) :
    |(discr K : ℚ)| ≤ |Algebra.discr ℚ pb.basis| := by
  classical
  set b := integralBasis K
  have hcard : Fintype.card (Fin pb.dim) = Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) := by
    rw [Fintype.card_fin, ← pb.finrank, Module.finrank_eq_card_basis b]
  let e : Fin pb.dim ≃ Free.ChooseBasisIndex ℤ (𝓞 K) := Fintype.equivOfCardEq hcard
  let c := pb.basis.reindex e
  have hc : Algebra.discr ℚ c = Algebra.discr ℚ pb.basis := by
    rw [Basis.coe_reindex, Algebra.discr_reindex]
  let g : 𝓞 K := ⟨pb.gen, hgen⟩
  let P : Matrix (Free.ChooseBasisIndex ℤ (𝓞 K)) (Free.ChooseBasisIndex ℤ (𝓞 K)) ℤ :=
    fun i j => (RingOfIntegers.basis K).repr (g ^ (e.symm j : ℕ)) i
  have h_loc_10914 : ∀ i j, b.repr (c j) i = algebraMap ℤ ℚ (P i j) := by
    intro i j
    have hcj : c j = algebraMap (𝓞 K) K (g ^ (e.symm j : ℕ)) := by
      simp [c, g, PowerBasis.coe_basis]
      rfl
    rw [hcj, integralBasis_repr_apply]
  have weierstrass_root_parameters : (⇑c) = Matrix.vecMul (⇑b) ((P.map (algebraMap ℤ ℚ)).map (algebraMap ℚ K)) := by
    funext j
    conv_lhs => rw [← b.sum_repr (c j)]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_loc_10914, Algebra.smul_def, mul_comm]
  have key : Algebra.discr ℚ pb.basis = (algebraMap ℤ ℚ P.det) ^ 2 * (discr K : ℚ) := by
    rw [← hc, weierstrass_root_parameters, Algebra.discr_of_matrix_vecMul, coe_discr, RingHom.map_det,
      RingHom.mapMatrix_apply]
  have dif_105 : P.det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ pb.basis
    rw [key, h0]
    simp
  have h1 : (1 : ℚ) ≤ (algebraMap ℤ ℚ P.det) ^ 2 := by
    have int_109 : (1 : ℤ) ≤ P.det ^ 2 := by nlinarith [Int.one_le_abs dif_105, sq_abs P.det]
    rw [algebraMap_int_eq, eq_intCast]
    exact_mod_cast int_109
  rw [key, abs_mul, abs_of_nonneg (sq_nonneg (algebraMap ℤ ℚ P.det))]
  exact le_mul_of_one_le_left (abs_nonneg _) h1

private lemma abs_discriminant_le_house_pow (K : Type*) [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) {B : ℝ} (hB : 1 ≤ B) (h : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ pb.gen‖ ≤ B) :
    |(Algebra.discr ℚ pb.basis : ℝ)| ≤ (2 * B) ^ (2 * pb.dim ^ 2) := by
  classical
  have hcard : Fintype.card (Fin pb.dim) = Fintype.card (K →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_fin, AlgHom.card, pb.finrank]
  let e : Fin pb.dim ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  have hd := Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e
  have hnorm : |(Algebra.discr ℚ pb.basis : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis)‖ := by
    rw [eq_ratCast, Complex.norm_ratCast]
  have h2B : 1 ≤ 2 * B := by linarith
  rw [hnorm, hd, norm_prod]
  calc ∏ i : Fin pb.dim, ‖∏ j ∈ Ioi i, (e j pb.gen - e i pb.gen) ^ 2‖
      ≤ ∏ _i : Fin pb.dim, (2 * B) ^ (2 * pb.dim) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        rw [norm_prod]
        calc ∏ j ∈ Ioi i, ‖(e j pb.gen - e i pb.gen) ^ 2‖ ≤ ∏ _j ∈ Ioi i, (2 * B) ^ 2 := by
              refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
              rw [norm_pow]
              have hs : ‖e j pb.gen - e i pb.gen‖ ≤ 2 * B := by
                calc ‖e j pb.gen - e i pb.gen‖ ≤ ‖e j pb.gen‖ + ‖e i pb.gen‖ := norm_sub_le _ _
                  _ ≤ B + B := add_le_add (h _) (h _)
                  _ = 2 * B := by ring
              exact pow_le_pow_left₀ (norm_nonneg _) hs 2
          _ = (2 * B) ^ (2 * #(Ioi i)) := by rw [prod_const, ← pow_mul]
          _ ≤ (2 * B) ^ (2 * pb.dim) := by
              refine pow_le_pow_right₀ h2B ?_
              have := (Finset.card_le_univ (Ioi i)).trans_eq (Fintype.card_fin pb.dim)
              omega
    _ = (2 * B) ^ (2 * pb.dim ^ 2) := by
        rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
        ring_nf

theorem intermediate_number_ring_condition : log_discr_bound_of_generating_root := by
  intro r A
  refine ⟨2 * r ^ 2 * (2 + |A|), ?_⟩
  intro K _ _ α f X hX hf exists_weighted_homogeneous_monic_relation h_loc_16179 scaled_root_bound hgen
  have h_loc_24386 : 0 < X := by linarith
  have ha : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf
  have h_mem_925 : 1 ≤ |(f.leadingCoeff : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have h_le_8482 : |(f.leadingCoeff : ℝ)| ≤ X ^ A := h_loc_16179 f.natDegree
  have h_le_6454 : 1 ≤ X ^ A := h_mem_925.trans h_le_8482
  have h_loc_10687 : IsIntegral ℚ α := .of_finite ℚ α
  have h_loc_1851 : IsIntegral ℤ ((f.leadingCoeff : K) * α) := by
    have := isIntegral_leadingCoeff_smul f α scaled_root_bound
    rwa [zsmul_eq_mul] at this
  have h_loc_8660 : IsIntegral ℚ ((f.leadingCoeff : K) * α) := .of_finite ℚ _
  have h_loc_643 : Algebra.adjoin ℚ {α} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_loc_10687.isAlgebraic, hgen,
      IntermediateField.top_toSubalgebra]
  have h_loc_10726 : Algebra.adjoin ℚ {(f.leadingCoeff : K) * α} = ⊤ := by
    rw [eq_top_iff, ← h_loc_643, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    have hmem : (f.leadingCoeff : K) * α ∈ Algebra.adjoin ℚ {(f.leadingCoeff : K) * α} :=
      Algebra.subset_adjoin rfl
    have haK : (f.leadingCoeff : K) ≠ 0 := Int.cast_ne_zero.2 ha
    have hα : α = ((f.leadingCoeff : ℚ)⁻¹ : ℚ) • ((f.leadingCoeff : K) * α) := by
      rw [Algebra.smul_def, ← mul_assoc, map_inv₀, map_intCast, inv_mul_cancel₀ haK, one_mul]
    have hs := Subalgebra.smul_mem _ hmem ((f.leadingCoeff : ℚ)⁻¹ : ℚ)
    rwa [← hα] at hs
  let pb := PowerBasis.ofAdjoinEqTop h_loc_8660 h_loc_10726
  have h_loc_22097 : pb.gen = (f.leadingCoeff : K) * α := rfl
  have h_loc_18300 : pb.dim = finrank ℚ K := pb.finrank.symm
  have h_loc_11228 : finrank ℚ K ≤ r := by
    have h1 := IntermediateField.adjoin.finrank h_loc_10687
    rw [hgen, IntermediateField.finrank_top'] at h1
    rw [h1]
    have h_ne_158 : f.map (algebraMap ℤ ℚ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 hf
    have hdvd : minpoly ℚ α ∣ f.map (algebraMap ℤ ℚ) :=
      minpoly.dvd ℚ α (by rw [aeval_map_algebraMap, scaled_root_bound])
    exact (natDegree_le_of_dvd hdvd h_ne_158).trans (natDegree_map_le.trans exists_weighted_homogeneous_monic_relation)
  have h_loc_6245 : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ pb.gen‖ ≤ 2 * X ^ A := by
    intro σ
    have h0 : aeval (σ α) f = 0 := by
      have := Polynomial.aeval_algHom_apply (σ.restrictScalars ℤ) α f
      rw [scaled_root_bound, map_zero] at this
      simpa using this
    have hz : (f.map (Int.castRingHom ℂ)).IsRoot (σ α) := by
      rw [IsRoot.def, eval_map, ← algebraMap_int_eq, ← aeval_def, h0]
    rw [h_loc_22097, map_mul, map_intCast]
    have := norm_leading_coeff_mul_root_le f hf (by linarith) h_loc_16179 (σ α) hz
    linarith
  have h_loc_24806 := abs_discriminant_le_house_pow K pb (by linarith) h_loc_6245
  have int_109 := abs_discr_le_power_basis K pb (by rw [h_loc_22097]; exact h_loc_1851)
  have h_le_3096 : |(discr K : ℝ)| ≤ (4 * X ^ A) ^ (2 * finrank ℚ K ^ 2) := by
    have h3 : |((discr K : ℚ) : ℝ)| ≤ |((Algebra.discr ℚ pb.basis : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_abs]
      exact_mod_cast int_109
    rw [Rat.cast_intCast] at h3
    calc |(discr K : ℝ)| ≤ _ := h3
      _ ≤ (2 * (2 * X ^ A)) ^ (2 * pb.dim ^ 2) := h_loc_24806
      _ = (4 * X ^ A) ^ (2 * finrank ℚ K ^ 2) := by rw [h_loc_18300]; ring_nf
  have hlt_101 : 0 < |(discr K : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K))
  have h_le_3053 : 0 < log X := log_pos (by linarith)
  have h4 : log 4 ≤ 2 * log X := by
    have h42 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [h42]
    have := log_le_log (by norm_num) hX
    linarith
  have h_le_8662 : 0 ≤ A * log X := by
    rw [← log_rpow h_loc_24386]
    exact log_nonneg h_le_6454
  have hA : A * log X ≤ |A| * log X := mul_le_mul_of_nonneg_right (le_abs_self A) h_le_3053.le
  have hdr : ((2 * finrank ℚ K ^ 2 : ℕ) : ℝ) ≤ ((2 * r ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h_loc_11228 2)
  calc log |(discr K : ℝ)| ≤ log ((4 * X ^ A) ^ (2 * finrank ℚ K ^ 2)) := log_le_log hlt_101 h_le_3096
    _ = ((2 * finrank ℚ K ^ 2 : ℕ) : ℝ) * (log 4 + A * log X) := by
        rw [Real.log_pow, log_mul (by norm_num) (by positivity), log_rpow h_loc_24386]
    _ ≤ ((2 * r ^ 2 : ℕ) : ℝ) * (2 * log X + |A| * log X) :=
        mul_le_mul hdr (by linarith) (by positivity) (by positivity)
    _ = 2 * r ^ 2 * (2 + |A|) * log X := by push_cast; ring

end Corollaries_1
