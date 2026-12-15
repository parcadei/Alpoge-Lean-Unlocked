module
public import P.ExistsChartForParameterFiber_M91011

@[expose] public section

noncomputable section

namespace w_arith.V.AffineRatioCover.ArithmeticHeights
open NumberField Height Polynomial Module

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_le_one_of_is_integral {z : F} (hz : IsIntegral ℤ z) (w : FinitePlace F) : w z ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal (⟨z, hz⟩ : 𝓞 F)
  rw [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem log_height_le_rank_mul_log {z : F} (hz : IsIntegral ℤ z) {B : ℝ} (hB : 1 ≤ B)
    (wed_100 : ∀ v : InfinitePlace F, v z ≤ B) : logHeight₁ z ≤ finrank ℚ F * Real.log B := by
  have bounded_field_representation_one : ∀ w : FinitePlace F, max (w z) 1 = 1 := fun w => max_eq_right (finite_place_le_one_of_is_integral hz w)
  have hfin : (∏ᶠ w : FinitePlace F, max (w z) 1) = 1 := by simp only [bounded_field_representation_one, finprod_one]
  have h_loc_1904 : (∏ v : InfinitePlace F, max (v z) 1 ^ v.mult) ≤ B ^ finrank ℚ F := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    gcongr with v
    exact max_le (wed_100 v) hB
  have hpos : 0 < ∏ v : InfinitePlace F, max (v z) 1 ^ v.mult :=
    Finset.prod_pos (fun v _ => pow_pos (zero_lt_one.trans_le (le_max_right _ _)) _)
  show Real.log (mulHeight₁ z) ≤ _
  rw [NumberField.mulHeight₁_eq, hfin, mul_one, ← Real.log_pow]
  exact Real.log_le_log hpos h_loc_1904

theorem exists_height_bound_of_root {h : ℚ[X]} (hh : h ≠ 0) :
    ∃ B : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : F), aeval x h = 0 → AbcStatement_1.ht x ≤ B := by
  classical
  set p : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) h with h_arg_135
  have hp : p ≠ 0 := by
    rw [h_arg_135, Ne, IsFractionRing.integerNormalization_eq_zero_iff]
    exact hh
  set a : ℤ := p.leadingCoeff with h_arg_1638
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hp
  set q : ℤ[X] := p.integralNormalization with h_arg_8980
  have hq : q.Monic := monic_integralNormalization hp
  set centralizer_commute_image : ℂ[X] := q.map (algebraMap ℤ ℂ) with h_arg_5003
  have h_loc_1915 : centralizer_commute_image ≠ 0 := (hq.map _).ne_zero
  refine ⟨Real.log (max |(a : ℝ)| 1) + Real.log (max (centralizer_commute_image.cauchyBound : ℝ) 1), ?_⟩
  intro F _ _ x hx
  have hxp : aeval x p = 0 := IsLocalization.integerNormalization_aeval_eq_zero _ h hx
  set y : F := algebraMap ℤ F a * x with h_arg_14383
  have polynomial_descent_of_dehomogenization : aeval y q = 0 :=
    integralNormalization_aeval_eq_zero hxp (fun n hn => by simpa using hn)
  have h_loc_2761 : IsIntegral ℤ y := ⟨q, hq, by rwa [← aeval_def]⟩
  have hy : ∀ v : InfinitePlace F, v y ≤ max (centralizer_commute_image.cauchyBound : ℝ) 1 := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq]
    have he : eval (v.embedding y) centralizer_commute_image = v.embedding (aeval y q) := by
      rw [h_arg_5003, eval_map, aeval_def, hom_eval₂,
        RingHom.ext_int (v.embedding.comp (algebraMap ℤ F)) (algebraMap ℤ ℂ)]
    have scaled_root_bound : centralizer_commute_image.IsRoot (v.embedding y) := by
      show eval _ centralizer_commute_image = 0
      rw [he, polynomial_descent_of_dehomogenization, map_zero]
    have hlt := Polynomial.IsRoot.norm_lt_cauchyBound h_loc_1915 scaled_root_bound
    have hlt' : ‖v.embedding y‖ < (centralizer_commute_image.cauchyBound : ℝ) := by exact_mod_cast hlt
    exact hlt'.le.trans (le_max_left _ _)
  have h_loc_24054 : IsIntegral ℤ (algebraMap ℤ F a) := isIntegral_algebraMap
  have hav : ∀ v : InfinitePlace F, v (algebraMap ℤ F a) ≤ max |(a : ℝ)| 1 := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq]
    simp
  have ha' : algebraMap ℤ F a ≠ 0 := by simpa using ha
  have h_loc_22297 : x = (algebraMap ℤ F a)⁻¹ * y := by
    rw [h_arg_14383, inv_mul_cancel_left₀ ha']
  have h1 := log_height_le_rank_mul_log h_loc_2761 (le_max_right _ _) hy
  have h2 := log_height_le_rank_mul_log h_loc_24054 (le_max_right _ _) hav
  have h3 : logHeight₁ x ≤ logHeight₁ (algebraMap ℤ F a)⁻¹ + logHeight₁ y := by
    rw [h_loc_22297]
    exact logHeight₁_mul_le _ _
  rw [logHeight₁_inv] at h3
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold AbcStatement_1.ht
  rw [div_le_iff₀ hd]
  calc logHeight₁ x ≤ _ := h3
    _ ≤ finrank ℚ F * Real.log (max |(a : ℝ)| 1) + finrank ℚ F * Real.log (max (centralizer_commute_image.cauchyBound : ℝ) 1) :=
        add_le_add h2 h1
    _ = _ := by ring

end w_arith.V.AffineRatioCover.ArithmeticHeights
