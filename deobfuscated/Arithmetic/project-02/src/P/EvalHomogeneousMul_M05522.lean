import P.ModelLiftingPrinciples_M83199
import P.DualPairingDimensionBound_M65452
import P.AevalSmulOfIsHomogeneous_M67768
import P.DerivationMvPolynomialAeval_M20740
import P.ExistsPowerSeriesOfCoeffNegEqZero_M76815

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1

private lemma eval_homogeneous_mul_1 {O S : Type} [CommRing O] [CommRing S] {P : CommonFormallyEtaleHypersurfaceChart O} {n : ℕ}
    (h : P.IsHomogeneous n) (g : O →+* S) (c : S) (y : Fin 3 → S) :
    eval₂ g (fun k => c * y k) P = c ^ n * eval₂ g y P := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ d.support, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private lemma chart_value_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : CommonFormallyEtaleHypersurfaceChart A) : value_1 Δ (map f G) = f (value_1 Δ G) := by
  simp only [value_1, coeff_map]
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private lemma chart_prime_factor_map {O E S : Type} [CommRing O] [CommRing E] [CommRing S] [Algebra E S]
    (f : O →+* E) (G : CommonFormallyEtaleHypersurfaceChart O) (y : Fin 3 → S) (l : Fin 3) :
    prime_factors_at_chart (map f G) y l = eval₂ ((algebraMap E S).comp f) y (pderiv l G) := by
  rw [prime_factors_at_chart, pderiv_map, aeval_def, eval₂_map]

theorem discriminant_reduction : chart_discriminant_condition := by
  intro hsq δ Δ hδ hΔ O E _ _ _ _ _ _ G x X ρ c i hG h_arg_10420 hx hB hc hW
  obtain ⟨h_loc_4101, h_loc_24386, h_arg_6477, -, h_loc_4251⟩ := hB
  set f := algebraMap O E with h_arg_849
  have hf : Function.Injective f := IsFractionRing.injective O E
  set κ := HahnSeries.ofPowerSeries ℤ E with h_arg_9161
  have hκ : Function.Injective κ := HahnSeries.ofPowerSeries_injective
  set m : (PowerSeries O) →+* PowerSeries E := PowerSeries.map f with h_loc_5267
  have hm : Function.Injective m := PowerSeries.map_injective f hf
  set ι : (PowerSeries O) →+* E⸨X⸩ := κ.comp m with h_arg_14392
  have hι : Function.Injective ι := hκ.comp hm
  set chart_repr_eventually_eq_comp : O →+* PowerSeries E := (algebraMap E (PowerSeries E)).comp f with h_arg_10153
  choose P hP using fun j => DifferentialIntegration.absolute_value_comparison_4.PolynomialSubstitution_3.exists_power_series_of_coeff_neg_eq_zero (X j) (h_loc_24386 j).2
  obtain ⟨r, hr⟩ := DifferentialIntegration.absolute_value_comparison_4.PolynomialSubstitution_3.exists_power_series_of_coeff_neg_eq_zero ρ h_arg_6477
  have hP0 : ∀ j, PowerSeries.constantCoeff (P j) = x j := fun j => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← LaurentSeries.coeff_coe_powerSeries, hP]
    exact (h_loc_24386 j).1
  have hr0 : PowerSeries.constantCoeff r = ρ.coeff 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← LaurentSeries.coeff_coe_powerSeries, hr]
    rfl
  have h_loc_8088 : ∀ (y : Fin 3 → PowerSeries E) (F : CommonFormallyEtaleHypersurfaceChart O),
      κ (eval₂ chart_repr_eventually_eq_comp y F) = eval₂ ((algebraMap E E⸨X⸩).comp f) (fun j => κ (y j)) F := by
    intro y F
    rw [eval₂_comp_left]
    congr 1
  have h_le_8345 : X = fun j => κ (P j) := funext fun j => (hP j).symm
  subst h_le_8345
  have hPG : eval₂ chart_repr_eventually_eq_comp P G = 0 := by
    apply hκ
    rw [h_loc_8088, map_zero, ← h_loc_4101, aeval_def, eval₂_map]
  have h_loc_5495 : ∀ l, (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) l =
      r * eval₂ chart_repr_eventually_eq_comp P (pderiv l G) := by
    intro l
    apply hκ
    have h1 := congrFun h_loc_4251 l
    have h2 := congrFun (DifferentialIntegration.absolute_value_comparison_4.PolynomialSubstitution_3.map_cross_product κ P fun k => PowerSeries.derivative (R := E) (P k)) l
    have h3 : (fun k => LaurentSeries.derivative E (κ (P k))) =
        ⇑κ ∘ fun k => PowerSeries.derivative (R := E) (P k) :=
      funext fun k => DifferentialIntegration.absolute_value_comparison_4.PolynomialSubstitution_3.derivative_of_power_series_1 (P k)
    rw [map_mul, h_loc_8088, hr, ← chart_prime_factor_map]
    rw [h2, ← h3]
    exact h1
  set c₀ := c.powerSeriesPart with h_arg_7368
  have hcc : c = HahnSeries.single c.order 1 * κ c₀ :=
    (LaurentSeries.single_order_mul_powerSeriesPart c).symm
  have h_le_5846 : PowerSeries.constantCoeff c₀ ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff]
    simpa using HahnSeries.coeff_order_eq_zero.not.mpr hc
  have hZc : ∀ j (n : ℕ), ∃ a, f a = PowerSeries.coeff n (c₀ * P j) := by
    intro j n
    have h : (c * κ (P j)).coeff ((n : ℤ) + c.order) ∈ (f.range : Set E) := hW j _
    have h_subset_83 : c * κ (P j) = HahnSeries.single c.order 1 * κ (c₀ * P j) := by
      rw [map_mul, ← mul_assoc, ← hcc]
    rw [h_subset_83, HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.coeff_coe_powerSeries] at h
    exact RingHom.mem_range.mp h
  choose z hz using hZc
  set Z : Fin 3 → (PowerSeries O) := fun j => PowerSeries.mk (z j) with h_arg_9428
  have h_loc_17113 : ∀ j, m (Z j) = c₀ * P j := by
    intro j
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hz]
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := Function.ne_iff.mp hx
  have h_diff : Z ≠ 0 := by
    intro int_109
    have h := congrArg PowerSeries.constantCoeff (h_loc_17113 eventually_eq_of_equal_invariants)
    rw [int_109, Pi.zero_apply, map_zero, map_zero, map_mul, hP0] at h
    exact mul_ne_zero h_le_5846 hj0 h.symm
  obtain ⟨g, hg0, Y, h_arg_7657, h_le_5853⟩ := DifferentialIntegration.absolute_value_comparison_4.PrimeFields.exists_rational_derivation_eigenvalue Z h_diff
  have h_mem_1528 : Y ≠ 0 := by
    rintro rfl
    apply h_diff
    funext j
    simp [h_le_5853 j]
  set v := m g with h_arg_13349
  have wed_100 : v ≠ 0 := (map_ne_zero_iff m hm).mpr hg0
  set Ŷ : Fin 3 → PowerSeries E := fun j => m (Y j) with h_arg_412
  have h_loc_12185 : (fun k => v * Ŷ k) = fun k => c₀ * P k :=
    funext fun k => by simp only [v, Ŷ, ← map_mul, ← h_le_5853 k, h_loc_17113]
  have h_loc_399 : ∀ F : CommonFormallyEtaleHypersurfaceChart O, m (eval Y (map (algebraMap O (PowerSeries O)) F)) = eval₂ chart_repr_eventually_eq_comp Ŷ F := by
    intro F
    rw [eval_map, eval₂_comp_left]
    congr 1
    ext a n
    simp [m, chart_repr_eventually_eq_comp, PowerSeries.coeff_C]
  have h_loc_23661 : eval Y (map (algebraMap O (PowerSeries O)) G) = 0 := by
    apply hm
    rw [h_loc_399, map_zero]
    have h := eval_homogeneous_mul_1 hG chart_repr_eventually_eq_comp v Ŷ
    rw [h_loc_12185, eval_homogeneous_mul_1 hG, hPG, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ wed_100)
  have h_loc_13452 : ∀ l, v ^ (δ - 1) * eval₂ chart_repr_eventually_eq_comp Ŷ (pderiv l G) =
      c₀ ^ (δ - 1) * eval₂ chart_repr_eventually_eq_comp P (pderiv l G) := by
    intro l
    rw [← eval_homogeneous_mul_1 hG.pderiv, ← eval_homogeneous_mul_1 hG.pderiv, h_loc_12185]
  have h_loc_12270 : v ^ 2 • (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) =
      c₀ ^ 2 • (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) := by
    have h := congrArg (fun w : Fin 3 → PowerSeries E =>
      w ⨯₃ fun k => PowerSeries.derivative (R := E) (w k)) h_loc_12185
    rw [DifferentialIntegration.absolute_value_comparison_4.PolynomialSubstitution_3.cross_deriv_smul, DifferentialIntegration.absolute_value_comparison_4.PolynomialSubstitution_3.cross_deriv_smul] at h
    exact h
  set τ := P i ^ (δ - 3) * r with h_arg_7988
  have hlo_102 : ∀ l, τ * eval₂ chart_repr_eventually_eq_comp Ŷ (pderiv l G) =
      Ŷ i ^ (δ - 3) * (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) l := by
    intro l
    obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    have e1 := h_loc_13452 l
    have e2 := h_loc_5495 l
    have spe_100 := congrFun h_loc_12270 l
    have finite_prime_condition_of_max_valuation_diff : v * Ŷ i = c₀ * P i := congrFun h_loc_12185 i
    have h_loc_10603 : (v * Ŷ i) ^ k = (c₀ * P i) ^ k := by rw [finite_prime_condition_of_max_valuation_diff]
    simp only [Pi.smul_apply, smul_eq_mul, show k + 3 - 1 = k + 2 by omega] at e1 spe_100
    simp only [τ, show k + 3 - 3 = k by omega]
    apply mul_left_cancel₀ (pow_ne_zero (k + 2) wed_100)
    linear_combination (P i ^ k * r) * e1 - (v ^ k * Ŷ i ^ k) * spe_100 -
      (c₀ ^ 2 * (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) l) * h_loc_10603 -
      (P i ^ k * c₀ ^ (k + 2)) * e2
  set t := κ τ with h_arg_6956
  have h_loc_4073 : ∀ l, m (eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G))) =
      eval₂ chart_repr_eventually_eq_comp Ŷ (pderiv l G) := by
    intro l
    rw [pderiv_map, h_loc_399]
  have h_loc_5027 : ∀ l, m ((Y ⨯₃ fun k => PowerSeries.derivative (R := O) (Y k)) l) =
      (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) l := by
    intro l
    have h := congrFun (DifferentialIntegration.absolute_value_comparison_4.PolynomialSubstitution_3.map_cross_product m Y fun k => PowerSeries.derivative (R := O) (Y k)) l
    have hd : (⇑m ∘ fun k => PowerSeries.derivative (R := O) (Y k)) =
        fun k => PowerSeries.derivative (R := E) (Ŷ k) :=
      funext fun k => (DifferentialIntegration.absolute_value_comparison_4.PolynomialSubstitution_3.laurent_derivative_map f (Y k)).symm
    rw [hd] at h
    exact h
  have ht : ∀ l, t * ι (eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G))) =
      ι (Y i ^ (δ - 3) * (Y ⨯₃ fun k => PowerSeries.derivative (R := O) (Y k)) l) := by
    intro l
    show κ τ * κ (m _) = κ (m _)
    rw [h_loc_4073, ← map_mul, hlo_102, map_mul m, map_pow m, h_loc_5027]
  obtain ⟨l, hl⟩ : ∃ l, eval₂ f x (pderiv l G) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    set h_loc_21634 : O →+* AlgebraicClosure E := (algebraMap E (AlgebraicClosure E)).comp f
    have h_loc_8339 : Function.Injective h_loc_21634 := (algebraMap E (AlgebraicClosure E)).injective.comp hf
    have com_102 : value_1 Δ (map h_loc_21634 G) ≠ 0 := by
      rw [chart_value_map]
      exact (map_ne_zero_iff h_loc_21634 h_loc_8339).mpr h_arg_10420
    apply com_102
    refine (hΔ.2.2 (AlgebraicClosure E) (map h_loc_21634 G) (hG.map h_loc_21634)).mpr
      ⟨fun j => algebraMap E (AlgebraicClosure E) (x j), ?_, ?_⟩
    · intro h0
      apply hx
      funext j
      exact (algebraMap E (AlgebraicClosure E)).injective (by simpa using congrFun h0 j)
    · funext l
      have h := congrArg (algebraMap E (AlgebraicClosure E)) (hcon l)
      rw [map_zero, eval₂_comp_left] at h
      rw [chart_prime_factor_map, Algebra.algebraMap_self, RingHom.id_comp]
      exact h
  have h_loc_14348 : ∃ l, eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G)) ≠ 0 := by
    refine ⟨l, fun h0 => hl ?_⟩
    have h1 := congrArg PowerSeries.constantCoeff (h_loc_13452 l)
    have h2 : PowerSeries.constantCoeff (eval₂ chart_repr_eventually_eq_comp P (pderiv l G)) = eval₂ f x (pderiv l G) := by
      rw [eval₂_comp_left]
      have hx' : (⇑PowerSeries.constantCoeff ∘ P) = x := funext hP0
      rw [hx']
      congr 1
    rw [← h_loc_4073, h0, map_zero, mul_zero, map_zero, map_mul, map_pow, h2] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ h_le_5846)
  have h_le_7863 := fun j => DifferentialIntegration.absolute_value_comparison_4.UnivariateSpecialization.exceptional_power_factorization hsq hδ hΔ ι (hG.map (algebraMap O (PowerSeries O))) h_loc_23661 (t := t)
    (fun k => ⟨_, (ht k).symm⟩) j
  have h_exists_177 : value_1 Δ (map (algebraMap O (PowerSeries O)) G) =
      algebraMap O (PowerSeries O) (value_1 Δ G) := chart_value_map _ _ _
  have h_loc_7192 : t ^ 2 * ι (value_1 Δ (map (algebraMap O (PowerSeries O)) G)) ∈ ι.range :=
    DifferentialIntegration.absolute_value_comparison_4.PrimeFields.dual_pairing_dimension_bound ι hι h_arg_7657 h_mem_1528 fun j => (h_le_7863 j).1
  have coefficient_linear_map_3 : t * ι (value_1 Δ (map (algebraMap O (PowerSeries O)) G)) ∈ ι.range :=
    DifferentialIntegration.absolute_value_comparison_4.PrimeFields.dual_pairing_dimension_bound ι hι h_arg_7657 h_mem_1528 fun j => (h_le_7863 j).2
  have hconst : ∀ b : PowerSeries E, κ b ∈ ι.range → PowerSeries.constantCoeff b ∈ f.range := by
    rintro b ⟨q, hq⟩
    have hb : m q = b := hκ hq
    refine ⟨PowerSeries.constantCoeff q, ?_⟩
    rw [← hb, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map]
  have h_le_4907 : PowerSeries.constantCoeff τ = x i ^ (δ - 3) * ρ.coeff 0 := by
    simp [τ, hP0, hr0]
  have h_le_3730 : ∀ a : O, ι (algebraMap O (PowerSeries O) a) = κ (PowerSeries.C (f a)) := by
    intro a
    show κ (m _) = _
    congr 1
    ext n
    simp [m, PowerSeries.coeff_C]
  refine ⟨?_, fun h_loc_21914 => ?_⟩
  · have h := hconst (τ ^ 2 * PowerSeries.C (f (value_1 Δ G)))
      (by rw [map_mul, map_pow, ← h_le_3730, ← h_exists_177]; exact h_loc_7192)
    simpa [h_le_4907] using h
  · have h := DifferentialIntegration.absolute_value_comparison_4.ValuationMvPolynomialEval.power_series_residue_lifting ι hι hG h_loc_21914 h_arg_7657 h_loc_23661 h_loc_14348 i ht h_arg_10420 (by rw [← h_exists_177]; exact coefficient_linear_map_3)
    have h' := hconst τ h
    rwa [h_le_4907] at h'

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
