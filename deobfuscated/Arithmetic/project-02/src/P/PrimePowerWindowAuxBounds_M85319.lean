import P.ModelLiftingPrinciples_M83199
import P.LogNormLeOfBadReduction_M87403

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DedekindNumberField
open Genus_1 FinitePlaceValuation

theorem finprod_pos_1 {α : Type} {f : α → ℝ} (h : ∀ a, 0 < f a) : 0 < ∏ᶠ a, f a := by
  classical
  rw [finprod_def]
  split_ifs
  · exact Finset.prod_pos fun a _ => h a
  · exact one_pos

theorem log_height_eq_sum_of_units_outside {K ι : Type} [Field K] [NumberField K] [Finite ι] (y : ι → K) (hy : y ≠ 0) :
    Height.logHeight y = ∑ v : InfinitePlace K, v.mult * Real.log (⨆ i, v (y i)) +
      ∑ᶠ v : FinitePlace K, Real.log (⨆ i, v (y i)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have hI : ∀ v : InfinitePlace K, 0 < ⨆ i, v (y i) := fun v =>
    lt_of_lt_of_le (v.pos_iff.mpr hj) (le_ciSup (f := fun i => v (y i)) (Set.finite_range _).bddAbove j)
  have hF : ∀ v : FinitePlace K, 0 < ⨆ i, v (y i) := fun v =>
    lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj) (le_ciSup (f := fun i => v (y i)) (Set.finite_range _).bddAbove j)
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy,
    Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hI v) _).ne' (finprod_pos_1 hF).ne',
    Real.log_prod (fun v _ => (pow_pos (hI v) _).ne'), Real.log_finprod hF]
  simp [Real.log_pow]

theorem log_product_formula_of_mul_support_subset {K : Type} [Field K] [NumberField K] (D : K) (hD : D ≠ 0) :
    ∑ v : InfinitePlace K, v.mult * Real.log (v D) + ∑ᶠ v : FinitePlace K, Real.log (v D) = 0 := by
  have h := NumberField.prod_abs_eq_one hD
  have hI : ∀ v : InfinitePlace K, 0 < v D := fun v => v.pos_iff.mpr hD
  have hF : ∀ v : FinitePlace K, 0 < v D := fun v => FinitePlace.pos_iff.mpr hD
  have := congrArg Real.log h
  rw [Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hI v) _).ne' (finprod_pos_1 hF).ne',
    Real.log_prod (fun v _ => (pow_pos (hI v) _).ne'), Real.log_finprod hF, Real.log_one] at this
  simpa [Real.log_pow] using this

theorem nonarchimedean_int_cast_le_one {K : Type} [Field K] (f : AbsoluteValue K ℝ) (hf : IsNonarchimedean f) (n : ℤ) :
    f n ≤ 1 := by
  have log_height_nat_cast_le_finrank_mul : ∀ k : ℕ, f k ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (hf _ _).trans (max_le ih (by simp))
  rcases n with k | k
  · simpa using log_height_nat_cast_le_finrank_mul k
  · rw [Int.cast_negSucc, map_neg_eq_map]
    exact log_height_nat_cast_le_finrank_mul _

def nonarchimedean_unit_ball_1 {K : Type} [Field K] (f : AbsoluteValue K ℝ) (hf : IsNonarchimedean f) : Subring K where
  carrier := {t | f t ≤ 1}
  mul_mem' {a b} ha hb := by
    change f a ≤ 1 at ha
    change f b ≤ 1 at hb
    change f (a * b) ≤ 1
    rw [map_mul]
    calc f a * f b ≤ 1 * 1 := mul_le_mul ha hb (f.nonneg _) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by simp
  add_mem' {a b} ha hb := (hf a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem abs_value_le_one_of_integral_coeff {K : Type} [Field K] (f : AbsoluteValue K ℝ) (hf : IsNonarchimedean f)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : CommonFormallyEtaleHypersurfaceChart K) (hG : ∀ m, f (G.coeff m) ≤ 1) : f (value_1 Δ G) ≤ 1 := by
  change value_1 Δ G ∈ nonarchimedean_unit_ball_1 f hf
  unfold value_1
  induction Δ using MvPolynomial.induction_on with
  | C n => simpa using nonarchimedean_int_cast_le_one f hf n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hG i)

theorem value_map_of_derivation_compatibility {K L : Type} [Field K] [Field L] (φ : K →+* L) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ)
    (G : CommonFormallyEtaleHypersurfaceChart K) : value_1 Δ (map φ G) = φ (value_1 Δ G) := by
  unfold value_1
  induction Δ using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, aeval_X, hp, coeff_map, map_mul]

theorem is_smooth_form_map {K L : Type} [Field K] [Field L] (φ : K →+* L) (G : CommonFormallyEtaleHypersurfaceChart K)
    (hs : IsSmoothForm_1 G) : IsSmoothForm_1 (map φ G) := by
  intro M _ ρ x h0 h1
  refine hs M (ρ.comp φ) x ?_ fun i => ?_
  · rwa [eval₂_map] at h0
  · have := h1 i
    rwa [pderiv_map, eval₂_map] at this

theorem exists_maximal_coefficient {K : Type} [Field K] (f : AbsoluteValue K ℝ) (G : CommonFormallyEtaleHypersurfaceChart K) (hG : G ≠ 0) :
    ∃ m ∈ G.support, ∀ m', f (G.coeff m') ≤ f (G.coeff m) := by
  obtain ⟨m, hm, hmax⟩ := G.support.exists_max_image (fun m => f (G.coeff m))
    (Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty]))
  refine ⟨m, hm, fun m' => ?_⟩
  by_cases h : m' ∈ G.support
  · exact hmax m' h
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]
    exact f.nonneg _

theorem isup_coeff_eq_of_max {K : Type} [Field K] (f : AbsoluteValue K ℝ) (G : CommonFormallyEtaleHypersurfaceChart K) (m : G.support)
    (hm : ∀ m', f (G.coeff m') ≤ f (G.coeff m)) : (⨆ m' : G.support, f (G.coeff m')) = f (G.coeff m) :=
  haveI : Nonempty G.support := ⟨m⟩
  le_antisymm (ciSup_le fun m' => hm m') (le_ciSup (f := fun m' : G.support => f (G.coeff m'))
    (Set.finite_range _).bddAbove m)

theorem place_extension_unique {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {w₁ w₂ : FinitePlace F} {v : FinitePlace E} (h₁ : v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w₁}) (h₂ : v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w₂}) :
    w₁ = w₂ := by
  obtain ⟨u₁, hu₁, e₁⟩ := h₁
  obtain ⟨finite_index_system_data, hu₂, e₂⟩ := h₂
  rw [Set.mem_singleton_iff] at hu₁ hu₂
  subst hu₁ hu₂
  exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext (e₁.symm.trans e₂))

theorem finite_support_above_place {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (f : FinitePlace E → ℝ) (hf : (Function.support f).Finite) :
    (Function.support fun w : FinitePlace F => ∑ᶠ v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w}, f v).Finite := by
  refine (hf.biUnion fun v _ => Set.Subsingleton.finite (s := {w : FinitePlace F | v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w}})
    fun w₁ h₁ w₂ h₂ => place_extension_unique h₁ h₂).subset ?_
  intro w hw
  by_contra h
  exact hw (finsum_mem_eq_zero_of_forall_eq_zero fun v wed_100 => by_contra fun eva_108 => h (Set.mem_biUnion eva_108 wed_100))

theorem finite_place_extension_estimate {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (exists_lift_of_coeff_mem_range : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) (q b : FinitePlace E → ℝ) (hq : (Function.support q).Finite)
    (hbs : (Function.support b).Finite) (D : FinitePlace F → F) (hD : ∀ w, D w ≠ 0) (h_le_3096 : ∀ w : FinitePlace F, w (D w) ≤ 1)
    (hS2 : {w : FinitePlace F | w (D w) < 1}.Finite)
    (hb : ∀ w v, v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w} → b v = -Real.log (v (algebraMap F E (D w))))
    (tangent_size_one_of_height_axioms : ∀ w v, v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w} → q v ≤ -Real.log (v (algebraMap F E (D w))) / 2)
    (rat_norm_inv_two_le_one : ∀ w v, v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w} → (∀ s t : F, w s < 1 → w t < 1 → D w ≠ s * t) → q v ≤ 0)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ∑ᶠ v, q v + finrank F E * (1 + ε) * finite_place_set_weight {w : FinitePlace F | w (D w) < 1} ≤ (1 + ε) * ∑ᶠ v, b v := by
  classical
  set paired_coordinate_locus_1 := {w : FinitePlace F | w (D w) < 1}
  set K : ℝ := (finrank F E : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have h_loc_13898 : ∀ w : FinitePlace F, (DenseRationalPlaceSystem.exists_field_extension_of_integral E {w}).Finite := fun w =>
    (exists_lift_of_coeff_mem_range.2.2.1 F E).2.1 {w} (Set.finite_singleton w)
  have hA : ∀ w : FinitePlace F, ∑ᶠ v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w}, q v ≤
      (if ∀ s t : F, w s < 1 → w t < 1 → D w ≠ s * t then 0 else K * (-Real.log (w (D w))) / 2) := by
    intro w
    split_ifs with hs
    · rw [finsum_mem_eq_finite_toFinset_sum _ (h_loc_13898 w)]
      exact Finset.sum_nonpos fun v wed_100 => rat_norm_inv_two_le_one w v ((h_loc_13898 w).mem_toFinset.mp wed_100) hs
    · calc ∑ᶠ v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w}, q v
            ≤ ∑ᶠ v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w}, -Real.log (v (algebraMap F E (D w))) / 2 := by
            rw [finsum_mem_eq_finite_toFinset_sum _ (h_loc_13898 w), finsum_mem_eq_finite_toFinset_sum _ (h_loc_13898 w)]
            exact Finset.sum_le_sum fun v wed_100 => tangent_size_one_of_height_axioms w v ((h_loc_13898 w).mem_toFinset.mp wed_100)
        _ = K * (-Real.log (w (D w))) / 2 := by
            rw [finsum_mem_eq_finite_toFinset_sum _ (h_loc_13898 w), ← Finset.sum_div, Finset.sum_neg_distrib,
              ← finsum_mem_eq_finite_toFinset_sum _ (h_loc_13898 w), sum_log_above_eq_finrank_mul_log]
            ring
  have hB : ∀ w : FinitePlace F, ∑ᶠ v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w}, b v = K * (-Real.log (w (D w))) := by
    intro w
    rw [finsum_mem_congr rfl fun v wed_100 => hb w v wed_100, finsum_mem_eq_finite_toFinset_sum _ (h_loc_13898 w),
      Finset.sum_neg_distrib, ← finsum_mem_eq_finite_toFinset_sum _ (h_loc_13898 w), sum_log_above_eq_finrank_mul_log]
    ring
  have hP : finite_place_set_weight paired_coordinate_locus_1 = ∑ᶠ w, paired_coordinate_locus_1.indicator (fun w => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) w :=
    finsum_mem_def _ _
  have hIs : (Function.support fun w => paired_coordinate_locus_1.indicator
      (fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) w).Finite :=
    hS2.subset fun w hw => by_contra fun h => hw (Set.indicator_of_notMem h _)
  have bounded_field_representation_one : ∀ w, w ∉ paired_coordinate_locus_1 → w (D w) = 1 := fun w hw => le_antisymm (h_le_3096 w) (not_lt.mp hw)
  rw [finsum_partition_by_restriction (F := F) exists_lift_of_coeff_mem_range q hq, finsum_partition_by_restriction (F := F) exists_lift_of_coeff_mem_range b hbs, finsum_congr hB, hP, mul_finsum,
    mul_finsum, ← finsum_add_distrib (finite_support_above_place (F := F) q hq)]
  · refine finsum_le_finsum ?_ ?_ fun w => ?_
    · refine ((finite_support_above_place (F := F) q hq).union hIs).subset ?_
      intro w hw
      by_contra h
      simp only [Set.mem_union, not_or, Function.mem_support, not_not] at h
      simp [h.1, h.2] at hw
    · refine hS2.subset fun w hw => ?_
      by_contra h
      simp [bounded_field_representation_one w h] at hw
    · have hL : 0 ≤ -Real.log (w (D w)) := neg_nonneg.mpr (Real.log_nonpos (w.1.nonneg _) (h_le_3096 w))
      by_cases hw : w ∈ paired_coordinate_locus_1
      · rw [Set.indicator_of_mem hw]
        have hn := log_norm_le_of_bad_reduction w (D w) (hD w) hw
        refine (add_le_add_left (hA w) _).trans ?_
        split_ifs with hs
        · nlinarith [mul_nonneg hK hε]
        · push Not at hs
          obtain ⟨s, t, hs1, mem_base_of_mem_dvr_localizations, hst⟩ := hs
          have hs0 : s ≠ 0 := by rintro rfl; exact hD w (by simp [hst])
          have exc_101 : t ≠ 0 := by rintro rfl; exact hD w (by simp [hst])
          have h2 := twice_log_norm_le_neg_log_product w s t hs0 exc_101 hs1 mem_base_of_mem_dvr_localizations
          rw [← hst] at h2
          nlinarith [mul_nonneg hK hε, mul_nonneg (mul_nonneg hK hε) hL, mul_nonneg hK hL]
      · rw [Set.indicator_of_notMem hw, bounded_field_representation_one w hw, Real.log_one, neg_zero, mul_zero, mul_zero, mul_zero, add_zero]
        refine (hA w).trans ?_
        rw [ite_eq_left_iff.mpr (fun h => absurd ?_ h)]
        intro s t hs ht hst
        have := bounded_field_representation_one w hw
        rw [hst, map_mul] at this
        have h0 : (0 : ℝ) ≤ w s := w.1.nonneg s
        nlinarith [mul_le_mul_of_nonneg_left ht.le h0]
  · exact hIs.subset (Function.support_mul_subset_right _ _)

theorem finite_support_log_place_sup {K ι : Type} [Field K] [NumberField K] [Finite ι] (y : ι → K)
    (hy : y ≠ 0) : (Function.support fun v : FinitePlace K => Real.log (⨆ i, v (y i))).Finite := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have : Nonempty ι := ⟨j⟩
  have hfin : (⋃ i ∈ {i | y i ≠ 0}, Function.mulSupport fun v : FinitePlace K => v (y i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hfin.subset fun v wed_100 => ?_
  by_contra h
  have key : ∀ i, y i ≠ 0 → v (y i) = 1 := fun i hi => by
    by_contra eva_108
    exact h (Set.mem_biUnion hi eva_108)
  have h1 : (⨆ i, v (y i)) = 1 := by
    refine le_antisymm (ciSup_le fun i => ?_) ((key j hj).symm.le.trans
      (le_ciSup (f := fun i => v (y i)) (Set.finite_range _).bddAbove j))
    by_cases hi : y i = 0
    · simp [hi]
    · exact (key i hi).le
  exact wed_100 (by simp [h1])

theorem log_mul_le_of_factorial_bound {M P A V C : ℝ} (k N : ℕ) (hM : 0 < M) (hP : 0 < P) (hA : 0 < A) (hV : 0 < V)
    (h : (M ^ k * P / A) ^ 2 * (A ^ N * V) ≤ C) :
    k * Real.log M + Real.log P - Real.log A ≤ (-(N * Real.log A + Real.log V) + Real.log C) / 2 := by
  have := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity) hV.ne',
    Real.log_pow, Real.log_div (by positivity) hA.ne', Real.log_mul (by positivity) hP.ne', Real.log_pow] at this
  push_cast at this
  linarith

theorem log_ratio_nonpos {M P A : ℝ} (k : ℕ) (hM : 0 < M) (hP : 0 < P) (hA : 0 < A)
    (h : M ^ k * P / A ≤ 1) : k * Real.log M + Real.log P - Real.log A ≤ 0 := by
  have := Real.log_nonpos (by positivity) h
  rw [Real.log_div (by positivity) hA.ne', Real.log_mul (by positivity) hP.ne', Real.log_pow] at this
  linarith

theorem finite_place_weight_union_le {F : Type} [Field F] [NumberField F] (exists_lift_of_coeff_mem_range : DenseRationalPlaceSystem.number_field_absolute_value_condition_12)
    {A B : Set (FinitePlace F)} (hA : A.Finite) (hB : B.Finite) : finite_place_set_weight (A ∪ B) ≤ finite_place_set_weight A + finite_place_set_weight B := by
  have h := finsum_mem_union_inter (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
    hA hB
  have h0 := (exists_lift_of_coeff_mem_range.1 F (A ∩ B) A).1
  unfold finite_place_set_weight at h0 ⊢
  linarith

theorem weighted_slope_inequality (h_loc_20248 h_le_7867 L s separating_coordinates_smul ε RationalMatrixFamilyBounds d : ℝ) (h_le_1056 : 0 ≤ h_le_7867) (a1 : ε * (h_loc_20248 * L) ≤ h_loc_20248 * L)
    (a2 : ε * separating_coordinates_smul ≤ separating_coordinates_smul) (a3 : h_loc_20248 * L ≤ h_le_7867 * (7 / 10)) (le_one_sub_inv_mul : h_le_7867 * L ≤ h_le_7867 * (7 / 10)) (h_lt_43 : RationalMatrixFamilyBounds ≤ d)
    (h_loc_15676 : d ≤ h_le_7867 / 4) (h_le_2263 : separating_coordinates_smul ≤ s) :
    h_loc_20248 * L / 2 + ε * (h_loc_20248 * L) + RationalMatrixFamilyBounds + h_le_7867 * L / 2 + separating_coordinates_smul + ε * separating_coordinates_smul ≤ 2 * h_le_7867 + 2 * s := by
  linarith

theorem prime_power_window_aux_bounds (δ : ℕ) (hδ : 3 ≤ δ) (ε : ℝ) (congruent_one_pow : ε ≤ 1) (s : ℝ) (hs : 1 ≤ s) :
    (1 / 2 + ε) * Real.log (2 ^ (3 * δ) ^ 5) + Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) / 2 +
      (1 + ε) * Real.log s ≤ 2 * (3 * (δ : ℝ)) ^ 7 + 2 * s := by
  have h_le_1512 : (3 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hL : Real.log (2 ^ (3 * δ) ^ 5 : ℝ) = ((3 * (δ : ℝ)) ^ 5) * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have hC : Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) =
      2 * Real.log (10 ^ 4 * (δ : ℝ)) + (3 * (δ : ℝ)) ^ 7 * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have exc_100 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have h_le_6659 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_le_2263 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_le_6161 : 0 ≤ Real.log s := Real.log_nonneg hs
  have h_lt_43 : Real.log (10 ^ 4 * (δ : ℝ)) ≤ 10 ^ 4 * δ :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hu : (9 : ℝ) ≤ 3 * δ := by linarith
  have h_loc_23024 : (9 : ℝ) ^ 6 ≤ (3 * (δ : ℝ)) ^ 6 := pow_le_pow_left₀ (by norm_num) hu 6
  have h_loc_4077 : (3 * (δ : ℝ)) ^ 5 ≤ (3 * (δ : ℝ)) ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_loc_15676 : 10 ^ 4 * (δ : ℝ) ≤ (3 * (δ : ℝ)) ^ 7 / 4 := by
    have h7 : (3 * (δ : ℝ)) ^ 7 = (3 * (δ : ℝ)) ^ 6 * (3 * δ) := by ring
    rw [h7]
    nlinarith
  rw [hL, hC]
  have five_le_prime_1 : 0 ≤ (3 * (δ : ℝ)) ^ 5 := by positivity
  have h_le_1056 : 0 ≤ (3 * (δ : ℝ)) ^ 7 := by positivity
  clear hL hC h_loc_23024
  generalize (3 * (δ : ℝ)) ^ 5 = h_loc_20248 at *
  generalize (3 * (δ : ℝ)) ^ 7 = h_le_7867 at *
  have a1 : ε * (h_loc_20248 * Real.log 2) ≤ h_loc_20248 * Real.log 2 := by
    nlinarith [mul_nonneg five_le_prime_1 h_le_6659.le]
  have a2 : ε * Real.log s ≤ Real.log s := by nlinarith
  have a3 : h_loc_20248 * Real.log 2 ≤ h_le_7867 * (7 / 10) := by nlinarith [mul_le_mul_of_nonneg_right h_loc_4077 h_le_6659.le]
  have le_one_sub_inv_mul : h_le_7867 * Real.log 2 ≤ h_le_7867 * (7 / 10) := mul_le_mul_of_nonneg_left exc_100.le (by positivity)
  have e : (1 / 2 + ε) * (h_loc_20248 * Real.log 2) + (2 * Real.log (10 ^ 4 * (δ : ℝ)) + h_le_7867 * Real.log 2) / 2 +
      (1 + ε) * Real.log s = h_loc_20248 * Real.log 2 / 2 + ε * (h_loc_20248 * Real.log 2) + Real.log (10 ^ 4 * (δ : ℝ)) +
      h_le_7867 * Real.log 2 / 2 + Real.log s + ε * Real.log s := by ring
  rw [e]
  exact weighted_slope_inequality h_loc_20248 h_le_7867 (Real.log 2) s (Real.log s) ε _ _ h_le_1056 a1 a2 a3 le_one_sub_inv_mul h_lt_43 h_loc_15676 h_le_2263

theorem fac_100 (δ r : ℕ) (hδ : 3 ≤ δ) (ε B : ℝ) (hε0 : 0 ≤ ε) (congruent_one_pow : ε ≤ 1) (s : ℝ) (hs : 1 ≤ s)
    (hx hg ld pri_104 : ℝ) (h_diff_61 : 0 ≤ ld) (h_le_1049 : 0 ≤ pri_104) (h_le_8565 : pri_104 ≤ r)
    (h1 : ((δ : ℝ) - 3) * hx + hg ≤ (1 + ε) * (3 * ((δ : ℝ) - 1) ^ 2) * hg +
      pri_104 * ((1 / 2 + ε) * Real.log (2 ^ (3 * δ) ^ 5) + Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) / 2) +
      (1 + ε) * (pri_104 * Real.log s + ld) + B) :
    ((δ : ℝ) - 3) * hx ≤ (3 * ((δ : ℝ) - 1) ^ 2 - 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε) * hg +
      (1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε) * ld + (max B 0 + r * (2 * (3 * (δ : ℝ)) ^ 7 + 2 * s)) := by
  have hX := prime_power_window_aux_bounds δ hδ ε congruent_one_pow s hs
  have h_mem_1528 : 0 ≤ 2 * (3 * (δ : ℝ)) ^ 7 + 2 * s := by positivity
  have bracket_quadratic_form_le := mul_le_mul_of_nonneg_left hX h_le_1049
  have definable_formula_exists_arrays := mul_le_mul_of_nonneg_right h_le_8565 h_mem_1528
  have h_le_1512 : (3 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hsq : (1 : ℝ) ≤ 3 * ((δ : ℝ) - 1) ^ 2 := by nlinarith
  have eva_104 : ε * ld ≤ 3 * ((δ : ℝ) - 1) ^ 2 * ε * ld := by
    have := mul_le_mul_of_nonneg_right hsq (mul_nonneg hε0 h_diff_61)
    linarith
  have definable_exists_finite_coefficient_data : B ≤ max B 0 := le_max_left _ _
  ring_nf at h1 bracket_quadratic_form_le definable_formula_exists_arrays eva_104 ⊢
  linarith

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DedekindNumberField
