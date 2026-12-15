import P.Cone_M94995
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace AlgebraicCoordinates_1.auxiliary_coefficient_polynomial
open MvPolynomial IntermediateField E291425 Matrix AlgebraicCoordinates_1.admissible_local_sections
open AlgebraicCoordinates_1.W (exists_map_of_cone_preserving cone_map_up mem_open_of_bijective_reindex eval_map_generated aeval_map_subtype_rename eval_eq_zero_of_aeval_eq_zero_of_indep base_change_of_compatible_maps)
noncomputable section
variable {κ K W : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] [Field K] [IsAlgClosed K] [CharZero K] [Field W]
  [IsAlgClosed W] [CharZero W] [Algebra κ K] [Algebra K W] [Algebra κ W] [IsScalarTower κ K W]
  {f g : DifferentialLieComparison κ 2} {b m m' e : ℕ} {ι ι' : Fin 3 → GeneratedDegreeBound K 1} {q q' : GeneratedDegreeBound K 2} {t : Fin 2 → W} {x x' : Fin 3 → W}

def padic_matrix_polynomial_condition (J : (Fin 2 → W) → Fin 3 → W) (H : GeneratedDegreeBound κ 2) : Prop := ∀ s i, s i = 0 → aeval (J s) H = 0
set_option maxHeartbeats 800000 in
theorem addition_formula_derivatives (I : integral_form_condition) (B : ratio_multiplier_intermediate_valuation_condition) (d2 : 2 ≤ f.d) (p : IntegralFieldRealization m ι q) (w : TupleClosureAxioms f b ι) (p' : IntegralFieldRealization m' ι' q') (l : ℕ) (e0 : 0 < e)
    (k : ∀ s : Fin 2 → W, (f.pow l).cont_diff_at_complex_linear_apply (field_range_le_of_ratios_generate ι s) = field_range_le_of_ratios_generate ι' (s ^ e)) (ht : AlgebraicIndependent K t) {u : Fin 2 → W}
    (hu : u ^ e = t) (θ : W →ₐ[κ] W) (bi : Function.Bijective θ)
    (d : exists_map_of_cone_preserving θ (map (algebraMap K W) q) ∣ up W (f.pow l) (map (algebraMap K W) q))
    (hx : (f.pow l).cont_diff_at_complex_linear_apply (θ ∘ field_range_le_of_ratios_generate ι t) = field_range_le_of_ratios_generate ι t) : ∃ j : Fin 3 → GeneratedDegreeBound W 1, (∀ s : Fin 2 → W, (f.pow l).cont_diff_at_complex_linear_apply (field_range_le_of_ratios_generate j s) = field_range_le_of_ratios_generate ι (s ^ e)) ∧
      field_range_le_of_ratios_generate j u = θ ∘ field_range_le_of_ratios_generate ι t ∧ ∀ H : GeneratedDegreeBound κ 2, padic_matrix_polynomial_condition (W := W) (field_range_le_of_ratios_generate j) H ↔ padic_matrix_polynomial_condition (W := W) (field_range_le_of_ratios_generate ι) H := by
  obtain ⟨β, hβ⟩ : ∃ β, β = (θ : W →+* W).comp (algebraMap K W) := ⟨_, rfl⟩
  have sum_vanishes_iff_on_uniqueness_sets : ∀ (ι : Fin 3 → GeneratedDegreeBound K 1) (s : Fin 2 → W), field_range_le_of_ratios_generate (fun i => map β (ι i)) (θ ∘ s) = θ ∘ field_range_le_of_ratios_generate ι s := fun ι s =>
    funext fun i => (eval_map _ _ _).trans (hβ ▸ (eval₂_comp_left (θ : W →+* W) _ s _).symm)
  have sj : ∀ s : Fin 2 → W, ∃ s', θ ∘ s' = s := bi.2.comp_left
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ s : Fin 2 → W, θ ∘ (s ^ e) = (θ ∘ s) ^ e := fun s => funext fun i => map_pow θ (s i) e
  have antilinear_part_eq : ∀ (F : Fin 3 → GeneratedDegreeBound W 1) (G : GeneratedDegreeBound W 2) x, eval x (bind₁ F G) = eval (field_range_le_of_ratios_generate F x) G := fun F G x => aeval_bind₁ x F G
  have P0 := (B K m ι q p).2.2.2.1 W
  have scaled_corrections_mem_valuation_subring : IntegralFieldRealization m' (fun i => map β (ι' i)) (map β q') := by
    have := (B K m' ι' q' p').2.2.2.1
    exact @this W _ _ β.toAlgebra
  have z : bind₁ (fun i => map β (ι' i)) (map (algebraMap K W) q) = 0 := MvPolynomial.funext fun s => by
    obtain ⟨s, rfl⟩ := sj s
    obtain ⟨r, rfl⟩ := coordinate_derivative_of_simple_root e0 s
    obtain ⟨c, d⟩ := d
    rw [antilinear_part_eq, sum_vanishes_iff_on_uniqueness_sets, ← k, ← differential_comparison_map, ← aeval_map_subtype_rename, d, map_mul, eval_map_generated, on p, map_zero, map_zero, zero_mul]
  have as := scaled_corrections_mem_valuation_subring.prime.associated_of_dvd P0.prime (((B W _ _ _ scaled_corrections_mem_valuation_subring).1 _ (gram_form_eq_quadratic_of_sum P0).1).1 z)
  obtain rfl : m' = m := (gram_form_eq_quadratic_of_sum scaled_corrections_mem_valuation_subring).2.symm.trans ((le_antisymm (totalDegree_le_of_dvd_of_isDomain as.dvd P0.prime.ne_zero)
    (totalDegree_le_of_dvd_of_isDomain as.symm.dvd scaled_corrections_mem_valuation_subring.prime.ne_zero)).trans (gram_form_eq_quadratic_of_sum P0).2)
  obtain ⟨M, M0, hM⟩ := (B W _ _ _ P0).2.2.1 _ ⟨⟨scaled_corrections_mem_valuation_subring.hom.1, P0.hom.2⟩, scaled_corrections_mem_valuation_subring.nz, P0.prime, z⟩
  simp only [ratio_generator_comp] at hM
  obtain ⟨n, ζ, h_loc_16452, hζ⟩ := exists_iterate_with_root_symmetry d2 w l e0 k
  obtain ⟨π, μ, hμ⟩ := mono I B w ht M0 (z := θ ∘ Pi.mulSingle 0 ζ) (fun c => h_loc_16452 (by simpa using bi.1 c)) n fun s => by
    obtain ⟨s, rfl⟩ := sj s
    rw [← hM, ← hM, sum_vanishes_iff_on_uniqueness_sets, differential_comparison_map, ← hζ 0, ← differential_comparison_map, ← sum_vanishes_iff_on_uniqueness_sets]
    exact congrArg (fun y => (f.pow n).cont_diff_at_complex_linear_apply (field_range_le_of_ratios_generate _ y)) (funext fun i => (map_mul θ (Pi.mulSingle (M := fun _ => W) 0 ζ i) (s i)).symm)
  have k' : ∀ s : Fin 2 → W, (f.pow l).cont_diff_at_complex_linear_apply (field_range_le_of_ratios_generate (fun i => map β (ι i)) s) = field_range_le_of_ratios_generate ι (M *ᵥ s ^ e) := fun s => by
    obtain ⟨s, rfl⟩ := sj s
    rw [sum_vanishes_iff_on_uniqueness_sets, differential_comparison_map, k, ← sum_vanishes_iff_on_uniqueness_sets, hM, exists_uniform_valuation_bound_of_is_algebraic]
  rw [← sum_vanishes_iff_on_uniqueness_sets, k'] at hx
  obtain ⟨Δ, h_ne_zero_33, hΔ⟩ := inj (W := W) I B p
  have t0 : ∀ i, t i ≠ 0 := ht.ne_zero
  have u0 : ∀ i, u i ≠ 0 := fun i c => t0 i (by rw [← hu, Pi.pow_apply, c, zero_pow e0.ne'])
  obtain ⟨c, hc⟩ : ∃ c : W, M *ᵥ (θ ∘ t) ^ e = c • t := ⟨_ / t 0, funext (Fin.forall_fin_two.2
    ⟨(div_mul_cancel₀ _ (t0 0)).symm, by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, hΔ _ _ (mt (ht.eq_zero_of_aeval_eq_zero _) h_ne_zero_33) hx,
        mul_div_cancel_right₀ _ (t0 0)]⟩)⟩
  obtain ⟨i, hi⟩ := not_forall.1 fun c => t0 0 (congrFun (P0.nz t c) 0)
  have c1 : c ^ m' = 1 := mul_right_cancel₀ (b := field_range_le_of_ratios_generate ι t i) (fun c => hi ((congrFun (ratio_generator_comp ι t) i).trans c))
    ((congrFun ((exists_smul_projective_repr p.hom.1 c t).symm.trans (by rw [← hc, hx])) i).trans (one_mul _).symm)
  obtain ⟨a, ha⟩ : ∃ a : Fin 2 → W, ∀ i, a i * u (π.symm i) = θ (t i) := ⟨_, fun i => div_mul_cancel₀ _ (u0 _)⟩
  have a0 : ∀ i, a i ≠ 0 := fun i => left_ne_zero_of_mul ((ha i).trans_ne ((map_ne_zero θ).2 (t0 i)))
  have pj : ∀ s : Fin 2 → W, field_range_le_of_ratios_generate (fun i => bind₁ (fun k => C (a k) * X (π.symm k)) (map β (ι i))) s
      = field_range_le_of_ratios_generate (fun i => map β (ι i)) fun k => a k * s (π.symm k) := fun s => funext fun i =>
    (aeval_bind₁ s _ _).trans (by simp only [map_mul, aeval_X, aeval_C]; rfl)
  have exists_rational_intertwiner_of_weight_vanishing : ∀ (y : Fin 3 → W) (H : GeneratedDegreeBound κ 2), aeval (θ ∘ y) H = 0 ↔ aeval y H = 0 := fun y H =>
    (comp_aeval_apply y θ H).congr_left.symm.trans (map_eq_zero θ)
  refine ⟨_, fun s => ?_, (pj u).trans ((congrArg _ (funext ha)).trans (sum_vanishes_iff_on_uniqueness_sets ι t)), fun H => ⟨fun h s i z => ?_, fun h s i z => ?_⟩⟩
  · rw [pj, k', ← one_smul W (field_range_le_of_ratios_generate ι (s ^ e)), ← c1, ← exists_smul_projective_repr p.hom.1]
    refine congrArg _ (funext fun i => mul_right_cancel₀ (t0 i) ?_)
    have := congrFun hc i
    rw [hμ, Pi.pow_apply, Function.comp_apply, ← ha, π.symm_apply_apply, mul_pow, show u i ^ e = t i from congrFun hu i,
      Pi.smul_apply, smul_eq_mul] at this
    rw [hμ, Pi.pow_apply, π.symm_apply_apply, mul_pow, Pi.smul_apply, smul_eq_mul, Pi.pow_apply]
    linear_combination s i ^ e * this
  · have := h (fun k => θ (s (π k)) / a (π k)) (π.symm i) (by simp [z])
    rw [pj] at this
    simp only [π.apply_symm_apply, mul_div_cancel₀ _ (a0 _)] at this
    exact (exists_rational_intertwiner_of_weight_vanishing _ H).1 ((congrArg (aeval · H) (sum_vanishes_iff_on_uniqueness_sets ι s)).symm.trans this)
  · obtain ⟨s', e'⟩ := sj fun k => a k * s (π.symm k)
    rw [pj, ← e', sum_vanishes_iff_on_uniqueness_sets, exists_rational_intertwiner_of_weight_vanishing]
    exact h s' (π i) (by simpa [z] using congrFun e' (π i))

end
end AlgebraicCoordinates_1.auxiliary_coefficient_polynomial
