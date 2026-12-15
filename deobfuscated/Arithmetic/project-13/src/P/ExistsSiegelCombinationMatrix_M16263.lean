import P.DominatedFunctional_M50448
import P.OneLeLogNormDiscrSum_M29182
import P.ExistsUnitFactorizationAtSimpleRoot_M29223
import P.ScaledDerivativeValuationLe_M87965
import P.FinitePlaceNatCastLeOne_M53991
import P.DeterminantBoundOfColumns_M33876
import P.AddTwoLeMajorant_M41117
import P.AbsAddPowLe_M79485
import Mathlib.NumberTheory.Primorial
import P.ExistsPlanarDistanceRepresentation_M46226
import P.CommonFormallyEtaleHypersurfaceChart_M14641
import P.EvalWeightedHomogeneousScale_M80816
import P.EtaleSolution_M04379
import P.EffectiveFormBoundMono_M41442
import P.EffectiveFormBoundMono_M17151
import P.IsUnitOfSpecializedBlockMatrix_M61438
import P.DegreeCoeffBoundVariable_M64825
import P.EffectiveFormBoundMono_M00463
import P.UniformBoundOfParameterBounds_M04402
import P.EffectiveFormBoundMono_M25236
import P.SpanInsertOnePowMono_M15526
import P.IterateLeSizeAddMul_M30180

namespace w_arith.RelativeForm_1.ParameterFamilyControl

theorem polynomial_height_condition_holds_12 : bihomogeneous_height_condition :=
  siegel_generator_step_of_factorization polynomial_height_condition_holds_5 factorization_condition_holds

theorem absolute_value_field_condition_holds : absolute_value_field_condition := fun absolute_value_extension_estimate dedekind_number_field_data_1 =>
  polynomial_local_reduction place_of_absolute_value place_estimate residue_prime_bound_holds (finite_place_height_bound_of_place_bounds absolute_value_extension_estimate place_estimate) factorial_bad_places_sum_le
      (local_height_comparison_of_absolute_values dedekind_number_field_data_1) (field_estimate_from_dedekind dedekind_number_field_data_1)

theorem absolute_value_of_galois_model : fiber_sum_absolute_value_condition_1 := fun absolute_value_extension_estimate minor exists_finsupp_finite_place_exponents component_divisor row =>
  number_ring_condition_holds minor exists_finsupp_finite_place_exponents row (absolute_value_condition_holds_11 absolute_value_matrix_bound_1 place_of_absolute_value)
      (prime_family_matrix_bound absolute_value_extension_estimate Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests.determinant_bound_of_columns)
    (relative_matrix_bound exists_finsupp_finite_place_exponents log_product_formula scaled_interval_sum) (relative_form_bound exists_finsupp_finite_place_exponents scaled_interval_sum component_divisor) log_factorial_bound_1

end w_arith.RelativeForm_1.ParameterFamilyControl

noncomputable section
namespace w_arith.RelativeForm_1.polynomial_height_condition_37
open NumberField w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.One Real
variable {F : Type} [Field F]

theorem exists_valuation_balancing_exponent (w : AbsoluteValue F ℝ) {u x : F} {W : ℕ} (u0 : u ≠ 0) (hx : x ≠ 0)
    (hu : 0 < -log (w u))
    (h : |log (w x)| ≤ W * -log (w u)) :
    ∃ e : ℤ, e.natAbs ≤ W ∧ w (x / 1 * u ^ (-e)) ≤ 1 ∧ w (1 / x * u ^ (e + 1)) ≤ 1 := by
  have p₁ := w.pos hx
  have p₂ := w.pos u0
  have h₁ := (le_div_iff₀ hu).1 (Int.floor_le (-log (w x) / -log (w u)))
  have h₂ := (div_lt_iff₀ hu).1 (Int.lt_floor_add_one (-log (w x) / -log (w u)))
  generalize ⌊-log (w x) / -log (w u)⌋ = e at h₁ h₂
  have h₃ : (e : ℝ) ≤ W := le_of_mul_le_mul_right (by linarith [(abs_le.1 h).1]) hu
  have h₄ : (-W : ℝ) < e + 1 := lt_of_mul_lt_mul_right (by linarith [(abs_le.1 h).2]) hu.le
  have h₅ : e ≤ W := by exact_mod_cast h₃
  have h₆ : -(W : ℤ) < e + 1 := by exact_mod_cast h₄
  refine ⟨e, by omega, ?_, ?_⟩ <;> rw [← log_nonpos_iff (w.nonneg _), map_mul, map_zpow₀, map_div₀,
      map_one,
    log_mul (by positivity) (by positivity), log_zpow, log_div (by positivity) (by positivity),
        log_one] <;>
    push_cast <;> linarith

variable [NumberField F]

def finite_place_log_abs_norm (w : FinitePlace F) : ℝ := log (Ideal.absNorm w.maximalIdeal.asIdeal)

theorem finite_place_norm_pos (w : FinitePlace F) : 0 < finite_place_log_abs_norm w :=
  log_pos (Nat.one_lt_cast.2 (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))

theorem log_finite_place_eq_neg_order_mul_log_norm (w : FinitePlace F) {x : F} (hx : x ≠ 0) : log (w x) =
    -(order w x * finite_place_log_abs_norm w) := by
  have wed_100 : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
      WithZeroMulInt.toNNReal_neg_apply _ wed_100,
    NNReal.coe_zpow, NNReal.coe_natCast, log_zpow, order, WithZero.toAdd_unzero_eq_log,
        Int.cast_neg, neg_mul, neg_neg,
    finite_place_log_abs_norm]

theorem finite_place_apply_integer_le_one_1 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem finite_prime_value_le_one (w : FinitePlace F) (n : ℤ) : w (n : F) ≤ 1 := by simpa using finite_place_apply_integer_le_one_1 w n

theorem valuation_eq_one_of_primorial (w : FinitePlace F) {W : ℕ} (h : w (primorial W : F) = 1) {e : ℤ}
    (h₀ : e ≠ 0)
    (he : e.natAbs ≤ W) : w (e : F) = 1 := by
  have nat : ∀ m : ℕ, w (m : F) ≤ 1 := fun m => by simpa using finite_prime_value_le_one w m
  have key : ∀ m : ℕ, m ≠ 0 → m ≤ W → w (m : F) = 1 := fun m => by
    induction m using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul p m hp ih =>
      intro h₁ h₂
      have m0 : m ≠ 0 := right_ne_zero_of_mul h₁
      obtain ⟨c, hc⟩ : p ∣ primorial W :=
          Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2
        (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right p m0.bot_lt).trans h₂)), hp⟩)
      rw [hc, Nat.cast_mul, map_mul] at h
      rw [Nat.cast_mul, map_mul, ih m0 ((Nat.le_mul_of_pos_left m hp.pos).trans h₂), mul_one]
      exact le_antisymm (nat p) (h.ge.trans (mul_le_of_le_one_right (apply_nonneg _ _) (nat c)))
  have := key e.natAbs (Int.natAbs_ne_zero.2 h₀) he
  rcases Int.natAbs_eq e with h' | h' <;> rw [h']
  · simpa using this
  · rw [Int.cast_neg, Int.cast_natCast]
    exact (w.1.map_neg _).trans this

theorem finite_support_log_rat_abs (y : F) : (Function.support fun w : FinitePlace F => log (w y)).Finite := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (FinitePlace.hasFiniteMulSupport hy).subset fun w h e =>
        h ((congrArg log e).trans log_one)

theorem log_product_formula_of_mul_support_subset {y : F} (hy : y ≠ 0) (T : Finset (FinitePlace F))
    (h : (Function.support fun w : FinitePlace F => log (w y)) ⊆ T) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v y) + ∑ w ∈ T, log (w y) = 0 :=
  has_negligible_height.log_product_formula_finite_support y hy T fun w hw =>
    eq_one_of_pos_of_log_eq_zero (w.1.pos hy) (by_contra fun e => hw (h e))

theorem sum_abs_log_le_twice_height (y : F) (T : Finset (FinitePlace F)) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * |log (v y)| + ∑ w ∈ T, |log (w y)| ≤
        2 * (Module.finrank ℚ F * AbcStatement_1.ht y) := by
  have one : ∀ t : F, ∑ v : InfinitePlace F, (v.mult : ℝ) * posLog (v t) + ∑ w ∈ T, posLog (w t) ≤
      Height.logHeight₁ t := fun t => by
    classical
    obtain ⟨fin, le⟩ := ArithmeticReduction.number_field_finite_condition_holds F Unit (fun _ => t) (fun _ => ()) fun _ => ()
    rw [finsum_eq_sum_of_support_subset (s := T ∪ fin.toFinset) _ fun w
        h => by simpa using Or.inr (by simpa using h),
      Fintype.sum_unique fun _ : Unit => Height.logHeight₁ t] at le
    exact le_trans (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_left
      fun _ _ _ => posLog_nonneg)) le
  have := add_le_add (one y) (one y⁻¹)
  rw [AbcStatement_1.ht, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]
  simp only [abs_log_eq_posLog_add_posLog_inv, mul_add, Finset.sum_add_distrib]
  simp only [map_inv₀, Height.logHeight₁_inv] at this
  linarith

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} {𝓛 : PointedFieldExtension σ r} {c₀ : 𝓛.γ → F}
  (ε : Fin s ≃ σ) {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) F}

theorem exists_siegel_combination_matrix (h_loc_14065 : EtaleSolution 𝓛 c₀ x V A) (w : AbsoluteValue F ℝ) (infinite_place_bounds_1 : AnalyticLocalSection σ s 𝓛.s r)
    (u : Bool × Bool → Fˣ) (D l' : ℕ)
    {W : ℕ} (change_box_modulus : infinite_place_bounds_1.valuation_weight_bound W) (hu : ∀ b, w (u (b, infinite_place_bounds_1.real)) ≤ 1)
    (hw : if infinite_place_bounds_1.real then w 2 = 2 else IsNonarchimedean w)
    (hk : infinite_place_bounds_1.kind = 1 → w (infinite_place_bounds_1.e infinite_place_bounds_1.i₀) = 1 ∧ ∀ l, w (infinite_place_bounds_1.e l) ≤ 1)
    (hx : ∀ l, w (x l / 1 * (u (false, infinite_place_bounds_1.real) : F) ^ (-infinite_place_bounds_1.e l)) ≤ 1 ∧
      w (1 / x l * (u (false, infinite_place_bounds_1.real) : F) ^ (infinite_place_bounds_1.e l + if infinite_place_bounds_1.kind = 2 then 1 else 0)) ≤ 1)
    (hB : (A.submatrix id infinite_place_bounds_1.B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (infinite_place_bounds_1.B j) = 0) →
      ∀ l, w (u (true, infinite_place_bounds_1.real) * ((ν b + Matrix.vecMul y A) l / x l)) ≤ 1) {O : ℝ}
    (hO : ∀ C : Matrix σ σ F, C.det ≠ 0 →
        (∀ a, ∃ ρ : F, w (u (false, infinite_place_bounds_1.real) * ρ) ≤ 1 ∧ (infinite_place_bounds_1.kind ≠ 1 → ρ = 0) ∧
      ∀ l, w ((C * V) a l / x l - ρ * infinite_place_bounds_1.e l) ≤ 1) → O ≤ -log (w C.det)) :
    ∃ κ : AnalyticLocalSection σ s 𝓛.s r, κ.Regular_1 (indexed_data_of_matrices ε x V A ν) W ∧
      (∀ i, w (exists_factor_cyclic_quotient u κ.real (κ.eval2_pderiv_sum_smul_map (indexed_data_of_matrices ε x V A ν) i)) ≤ 1) ∧
      log (w (exists_factor_cyclic_quotient u κ.real (κ.local_exponent_sum_sub_correction (indexed_data_of_matrices ε x V A ν) D W l'))) + l' * O ≤
        D * log (w (∏ l, x l)) - l' * log (w (∏ i, x (.inl i))) -
          (Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) * log (w (u (true, infinite_place_bounds_1.real))) +
          (infinite_place_bounds_1.coordinate_pow_mem_of_homogeneous_system D W - if infinite_place_bounds_1.kind = 1 then (l' : ℝ) else 0) * -log (w (u (false, infinite_place_bounds_1.real))) := by
  have x0 := h_loc_14065.ne_zero
  have hV : ∀ a b, (indexed_data_of_matrices ε x V A ν).x (.inl (ε b)) * (indexed_data_of_matrices ε x V A ν).V (.inl (ε b)) a =
      if a = b then 1 else 0 :=
    fun a b => (mul_div_cancel₀ _ (x0 _)).trans ((h_loc_14065.dual _ _).trans (by simp))
  have base : infinite_place_bounds_1.exists_valuation_adapted_coordinates (indexed_data_of_matrices ε x V A ν) ≠ 0 := by
    refine ne_of_eq_of_ne ?_ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) =>
      inv_ne_zero (x0 (infinite_place_bounds_1.B i))) hB.1)
    rw [← Matrix.det_transpose, ← Matrix.det_mul_column]
    exact congrArg Matrix.det (Matrix.ext fun i j => div_eq_inv_mul _ _)
  have col : ∀ a c l, (indexed_data_of_matrices ε x V A ν).ν l a + ∑ k, (indexed_data_of_matrices ε x V A ν).A l k * c k =
      (ν a + Matrix.vecMul c A) l / x l := fun a c l => by
    simp only [indexed_data_of_matrices, Pi.add_apply, Matrix.vecMul, dotProduct, add_div, Finset.sum_div]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  obtain ⟨τ, p0, he, C, hC, hρ⟩ := absolute_value_inverse_coordinate_bound w infinite_place_bounds_1 (indexed_data_of_matrices ε x V A ν) ε
      (u (false, infinite_place_bounds_1.real)).ne_zero (hu false)
    (hu true) hV hw hk hx base fun a c h l => by
      rw [col]
      exact hB.2 a c (fun j => (div_eq_zero_iff.1 ((col a c _).symm.trans (h j))).resolve_right
          (x0 _)) l
  refine ⟨{infinite_place_bounds_1 with τ := τ}, ⟨change_box_modulus, base.isUnit, fun i => (p0 i).isUnit⟩, he, ?_⟩
  have h₁ := congrArg log (AnalyticLocalSection.abs_last_coordinate_mul_prod_eq_one {infinite_place_bounds_1 with τ := τ} _ w ε (fun h => (hk h).1) hV)
  have h₂ := congrArg (fun y => log (w y)) hC
  have C0 := right_ne_zero_of_mul_eq_one hC
  have h₃ := hO (C.submatrix ε.symm ε.symm) (by rwa [Matrix.det_submatrix_equiv_self]) fun a => by
    obtain ⟨ρ, ρ₁, ρ₂, h_loc_20279⟩ := hρ (ε.symm a)
    refine ⟨ρ, ρ₁, ρ₂, fun l => (congrArg (fun y => w (y - _)) ?_).trans_le (h_loc_20279 l)⟩
    simp [Matrix.mul_apply, ← ε.sum_comp, Finset.sum_div, indexed_data_of_matrices, mul_div_assoc]
  have inv_product_pos_and_le_inv_mul_pow : (AnalyticLocalSection.split_coordinate_poly {infinite_place_bounds_1 with τ := τ} (s + r) : ℝ) * l' = if infinite_place_bounds_1.kind =
      1 then (l' : ℝ) else 0 := by
    simp [AnalyticLocalSection.split_coordinate_poly]
  have a₁ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 l)
  have a₂ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 (.inl l))
  have a₃ := w.pos (p0 (Fin.last _))
  have a₄ := w.pos (p0 ⟨s, by omega⟩)
  have a₅ := w.pos (u (false, infinite_place_bounds_1.real)).ne_zero
  have a₆ := w.pos (u (true, infinite_place_bounds_1.real)).ne_zero
  have a₇ := w.pos C0
  clear hO hB hx hk hw hu hρ he col base hV change_box_modulus hC
  rw [Matrix.det_submatrix_equiv_self] at h₃
  replace h₁ := (log_mul a₃.ne' a₂.ne').symm.trans (h₁.trans log_one)
  simp only [map_mul, map_zpow₀, map_one, log_one] at h₂
  rw [log_mul (by positivity) a₇.ne', log_mul (by positivity) a₄.ne', log_zpow] at h₂
  change log (w ((∏ l, x l) ^ D * _ ^ l' / _ ^ l' * _ ^ (_ - (infinite_place_bounds_1.coordinate_pow_mem_of_homogeneous_system D W : ℤ)) * _ ^ _)) + _ ≤ _
  rw [← inv_product_pos_and_le_inv_mul_pow, map_mul, map_mul, map_div₀, map_mul, map_pow, map_pow, map_pow, map_zpow₀, map_zpow₀,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_zpow, log_zpow]
  simp only [AnalyticLocalSection.local_exponent_sum_sub_correction]
  push_cast
  linear_combination (l' : ℝ) * h₁ - (l' : ℝ) * h₂ + mul_le_mul_of_nonneg_left h₃
      (Nat.cast_nonneg (α := ℝ) l')

theorem finite_sections_of_bounded_weight (s' W : ℕ) : {κ : AnalyticLocalSection σ s s' r | κ.valuation_weight_bound W}.Finite :=
  (((Set.Finite.pi' fun _ : σ ⊕ Fin r => Set.finite_Icc (-W : ℤ) W).prod
      (Set.finite_univ (α := Fin 3 × Bool × (σ ⊕ Fin r) ×
    (Fin (s + r) ≃ σ ⊕ Fin r) × (Fin s' → σ ⊕ Fin r)))).image
    fun y => ⟨y.2.1, y.2.2.1, y.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2⟩).subset fun κ h =>
      ⟨⟨κ.e, κ.kind, κ.real, κ.i₀, κ.τ, κ.B⟩,
          ⟨fun l => by have := h.1 l; constructor <;> dsimp only <;> omega, trivial⟩, rfl⟩
end

end w_arith.RelativeForm_1.polynomial_height_condition_37

end

namespace w_arith.RelativeForm_1
open ProjectiveImageCriterion Variants_1.PrimeFamilyCompatibility.FiniteIndexData

theorem number_field_evaluation_condition_holds : siegel_generator_step_growth_transfer := fun bounded =>
  arithmetic_height_reduction_1 finite_family_property
    (polynomial_height_reduction_1 (bound_polynomial_image bounded kernel_embedding_estimate) polynomial_coefficients_satisfy_condition polynomial_specialization_condition_holds polynomial_elimination_of_large_degree_bounds
        polynomial_fiber) polynomial_image_condition_holds
    polynomial_fiber (bombieri_lang_height_reduction bounded polynomial_atlas_condition_holds polynomial_coefficient_condition_holds_2 specialized_presentation_tangent_identities polynomial_coefficient_bound_holds_1
        polynomial_specialization_condition_holds) auxiliary_power_growth_holds bounded

end w_arith.RelativeForm_1

noncomputable section
namespace w_arith.RelativeForm_1
open MvPolynomial NumberField Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.One
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error

section
variable {F : Type} [Field F] [NumberField F]

private theorem arithmetic_tuple_bound_mono {σ : Type} {e e' : ℕ} {h h' : ℝ} {t : σ → F}
    (H : bounded_field_coordinates e h t) (he : e ≤ e') (hh : h ≤ h') :
    bounded_field_coordinates e' h' t :=
  let ⟨P, h₁, h₂, h₃, h₄⟩ := H
  ⟨P, h₁, h₂.trans he, fun a => (h₃ a).trans hh, h₄⟩

omit [NumberField F] in
private theorem laurent_option_evaluation {Φ : Type} {v : Φ → F} {b : Bool} {μ : Option (Φ × (Bool × Bool → ℤ))}
    {y : F × F × ℤ × ℤ}
    (h : is_etale_polynomial_presentation v b μ y) (u : Bool × Bool → Fˣ) (h₀ : y.2.1 ≠ 0) : μ.elim 0 (eval_laurent_term_1 v u) =
        exists_factor_cyclic_quotient u b y := by
  refine mul_left_cancel₀ h₀ ((h.spec u).trans ?_)
  rw [exists_factor_cyclic_quotient, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h₀, mul_assoc]
  simp

private theorem coordinate_factor_nonzero {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' W : ℕ}
    {κ : AnalyticLocalSection σ s s' r}
    {z : IndexedCoordinateData (σ ⊕ Fin r) s s' r' F} (h : κ.Regular_1 z W) (hx : ∀ l, z.x l ≠ 0) : ∀ i,
        (κ.eval2_pderiv_sum_smul_map z i).2.1 ≠ 0 := by
  rintro ((((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j))
  exacts [one_ne_zero, one_ne_zero, hx l, one_ne_zero, (h.2.2 _).ne_zero, h.2.1.ne_zero,
      (h.2.2 _).ne_zero, one_ne_zero,
    mul_ne_zero (by split_ifs <;> simp) (h.2.2 _).ne_zero]
end

theorem uniform_height_condition_holds : etale_solution_uniform_height_condition := by
  classical
  rintro local_log_height exists_bihomogeneous_coordinates h_le_3895 h_loc_3106 a G G' ⟨power_growth_bound, up⟩ hM hF F _ _ σ _ _ r 𝓛 c₀ K k δ l y g Q x V A J Λ hr hs
      hk hK hδ hy hl ha hg h_loc_14065
    ⟨γ', _, c', r', ν, h_loc_7326, hc', hr', hq, hN⟩ blo_104 hH h_loc_4271
  obtain ⟨mono, exists_uniform_valuation_bound_of_is_algebraic, add, -⟩ := (exists_bihomogeneous_coordinates a).2.2 G power_growth_bound
  obtain ⟨l', e₁, e₂, e₃, e₄⟩ := exists_bounded_auxiliary_indices hr (by omega : r ≤ K) hk hl
  have lt : l < 2 ^ l := Nat.lt_two_pow_self
  rw [pow_succ] at ha
  have sec := fun γ Φ ψ 𝓜 𝒩 j I => h_loc_3106 σ γ Φ ψ
      (Fintype.card σ) r r' K δ l y l' 𝓛 𝓜 𝒩 j I hr hK hy e₁
  have h_le_4989 : l + 10 * K + 10 ≤ K * 2 ^ l * (l + 10 * K + 10) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have h_le_8770 : K * 2 ^ l * (l + 10 * K + 10) ≤ a ^ 3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  generalize K * 2 ^ l * (l + 10 * K + 10) = W at sec h_le_4989 h_le_8770
  generalize l + 10 * K + 10 = D at sec h_le_4989 e₂ e₃
  have pa : ∀ e ≤ 100, a ^ e ≤ G^[1] g :=
      fun e he => exists_uniform_valuation_bound_of_is_algebraic 0 g a e (by omega) (he.trans (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))
  have K1 : K ≤ G^[1] g := le_trans (by rw [pow_one]; omega) (pa 1 (by norm_num))
  have singleton_height_bound_iff : W ≤ G^[1] g := h_le_8770.trans (pa 3 (by norm_num))
  have n₁ : _ ≤ G^[2] g := (add 1 g K W K1 singleton_height_bound_iff).1
  have n₂ : _ ≤ G^[2] g := (add 1 g (G g) K le_rfl K1).1
  have n₃ : _ ≤ G^[2] g := (add 1 g W W singleton_height_bound_iff singleton_height_bound_iff).1
  have n₄ : _ ≤ G^[3] g := (add 2 g ((W + 1) ^ 2) (K + 1) (by nlinarith) (by omega)).1
  have h_le_2987 : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have h_le_2583 : _ ≤ G^[4] g := (add 3 g _ _ le_rfl le_rfl).1
  have h_le_8423 : G^[4] g ≤ G' g := (mono 4 9 g g (by norm_num) le_rfl).trans (up g)
  have h_le_758 : G^[2] g ≤ G^[3] g := mono 2 3 g g (by norm_num) le_rfl
  clear mono exists_uniform_valuation_bound_of_is_algebraic add pa up
  generalize G^[2] g = g₂ at *
  generalize G^[3] g = g₃ at *
  have h_loc_11639 : 0 ≤ Λ := by
    obtain ⟨-, -, m, -, h, -⟩ := hN
    exact (translated_modular_norm.integer_invariant_nonneg m).trans h
  have H1 : 1 + Λ ≤ height_1 c₀ + Λ := add_le_add
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))) le_rfl
  have E₁ : logarithmic_field_height F ≤ number_field_bound (G' g) F := (local_log_height F).1 ▸ ((local_log_height F).2 1).2.2 _ (by omega)
  have E₃ : number_field_bound g₃ F ≤ number_field_bound (G' g) F := ((local_log_height F).2 g₃).2.2 _ (by omega)
  have E₀ := ((local_log_height F).2 (G' g)).1
  have is_unit_lead_of_sign_blocks : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (height_1 c₀ + Λ + number_field_bound (G' g) F) ≤ J :=
      fun t h => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) blo_104
    exact_mod_cast h.trans ((Nat.mul_le_mul_left _
        (Nat.lt_pow_self (by omega : 1 < Q + 2)).le).trans
      ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))))
  have exi_138 : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (height_1 c₀ + Λ) ≤ J := fun t h =>
    (mul_le_mul_of_nonneg_left (by linarith) t.cast_nonneg).trans (is_unit_lead_of_sign_blocks t h)
  have has_maximal_galois_displacement : Q + 2 ≤ (Q + 2) ^ g₃ := Nat.le_self_pow (by omega) _
  have HJ : height_1 c₀ + Λ ≤ J := by simpa using exi_138 1 (Nat.mul_pos (by omega) (by omega))
  have complex_block_matrix : 0 ≤ J := by linarith
  obtain ⟨u, infinite_place_bounds_1, κ₁, u₁, finite_index_system_data, u₃, u₄, u₅⟩ :=
      h_le_3895 F σ r r' _ K k D W l' 𝓛 c₀ (Fintype.equivFin σ).symm x V A ν J Λ hr hK hk e₂
    h_le_4989 e₃ h_loc_14065 hN ((mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans
      (is_unit_lead_of_sign_blocks _ (le_trans (by rw [mul_assoc, mul_comm (K + 1)]; omega)
          (Nat.le_mul_of_pos_left _ (by omega))))) hH h_loc_4271
  rcases hM F σ γ' _ r r' δ g D W l' 𝓛 c₀ (Fintype.equivFin σ).symm c' x V A ν Λ hs
      (by omega) hr' e₂ h_le_4989 h_le_8770 hg h_loc_7326 hc' hδ h_loc_14065
    hN hq with h | ⟨γ, Φ, ψ, _, _, _, 𝓜, I, c, j, 𝒩, ϑ, v, val, size, sat, hc, lie_representation_subquotient, pt, wed_100, hz, all⟩
  · refine arithmetic_tuple_bound_mono h (by omega) ((le_div_iff₀' (by positivity)).2 ?_)
    have := exi_138 ((Q + 1) * G g) (Nat.mul_le_mul (by omega) (by omega))
    push_cast at this
    linarith
  choose f₀ hf₀ using fun w => all _ (finite_index_system_data _ (.inl ⟨w, rfl⟩))
  choose f₁ hf₁ using fun w => all _ (finite_index_system_data _ (.inr ⟨w, rfl⟩))
  obtain ⟨-, -, rep⟩ := lie_representation_subquotient F c _ ϑ v sat pt
  rw [hz] at rep
  have exists_uniform_residue_bound := fun f i => laurent_option_evaluation ((rep f).2.2 i) u (coordinate_factor_nonzero (rep f).1 h_loc_14065.ne_zero i)
  have local_exponent_sum_sub_correction := fun f => laurent_option_evaluation (rep f).2.1 u (pow_ne_zero _ ((rep f).1.2.2 _).ne_zero)
  have le : G g ≤ g₂ := by omega
  have norm_sq_mul_pow_le_sum_of_squares : ∀ {ι : Type} {P : MvPolynomial ι ℤ}, Bounded_1 (G g) P → Bounded_1 g₂ P := fun h =>
    ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩
  have deg : ∀ {p : ℕ} [Fact p.Prime] {ι : Type}
      {P : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => 2 ^ l + 1},
      P ∈ weight_filtration_1 p _ _ 1 (20 * K * W : ℕ) → P ∈ weight_filtration_1 p _ _ 1 g₂ := fun h =>
    mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 h b hb).trans (Nat.cast_le.2 (by linarith))
  obtain ⟨v₁, v₂, v₃, h_loc_2331, h_arg_4896, h_arg_13626, h_arg_12628⟩ := val
  have cs : 𝓛.s ≤ Fintype.card σ := (Fintype.card_fin _).ge.trans (Fintype.card_le_of_embedding 𝓛.e)
  refine arithmetic_tuple_bound_mono (hF γ Φ _ ψ _ _ 𝓜 I 𝒩.classes (2 ^ l + 1) g₂ Q
      ⟨v₁, v₂, v₃.trans le, norm_sq_mul_pow_le_sum_of_squares h_loc_2331,
    ⟨h_arg_4896.1.trans le, fun i => norm_sq_mul_pow_le_sum_of_squares (h_arg_4896.2 i)⟩, fun f => ⟨(h_arg_13626 f).1.trans le, fun i => norm_sq_mul_pow_le_sum_of_squares ((h_arg_13626 f).2 i)⟩,
        fun b => norm_sq_mul_pow_le_sum_of_squares (h_arg_12628 b)⟩
    ⟨size.1.trans le, fun f i => ⟨(size.2 f i).1.trans le, fun b μ h =>
        ((size.2 f i).2 b μ h).trans le⟩⟩ hs (Nat.succ_pos _)
    (by omega) (fun p _ hp c hc Ω _ _ T Θ v h₁ h₂ => ?_) F J c _ ϑ v u f₀ f₁ ?_ (fun i => ?_) sat pt
    (fun f => (wed_100 f).trans ?_) (fun b => (u₁ b).trans (mul_le_mul_of_nonneg_right ?_ complex_block_matrix))
        (fun w i => ?_) (fun w i => ?_) ?_)
    (by omega) le_rfl
  · obtain ⟨P, P₁, P₂, P₃⟩ := sec γ Φ ψ 𝓜 𝒩 j I lie_representation_subquotient p (by omega) c hc Ω T Θ v h₁ h₂
    exact ⟨P, deg P₁, P₂, fun f => let ⟨R, R₁, R₂⟩ := P₃ f; ⟨R, deg R₁, R₂⟩⟩
  · have := is_unit_lead_of_sign_blocks ((Q + 2) ^ g₃) (Nat.le_mul_of_pos_right _ (by omega))
    rw [h_le_2987]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans this
  · have := exi_138 ((Q + 2) ^ g₃ * G g) (Nat.mul_le_mul_left _ (by omega))
    rw [h_le_2987]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (hc i) (by positivity)).trans (by rwa [← mul_assoc])
  · have h₂ : (G g * (K + 1) : ℝ) ≤ g₂ := by exact_mod_cast (by linarith : G g * (K + 1) ≤ g₂)
    linarith [mul_le_mul_of_nonneg_left (add_le_add HJ hH) (Nat.cast_nonneg (α := ℝ) (G g)),
        mul_le_mul_of_nonneg_right h₂ complex_block_matrix]
  · exact_mod_cast (by omega : 6 * K + 1 ≤ g₂)
  · exact (congrArg w (exists_uniform_residue_bound _ i)).trans_le (hf₀ w ▸ u₃ w i)
  · exact (congrArg w (exists_uniform_residue_bound _ i)).trans_le (hf₁ w ▸ u₄ w i)
  · have e : ∀ f, 𝒩.classes.local_exponent_sum_sub_correction v u f = _ := local_exponent_sum_sub_correction
    have h : Module.finrank ℚ F * J ≤ place_selection_height (𝒩.classes.local_exponent_sum_sub_correction v u) f₀ f₁ := by
      simpa only [place_selection_height, e, hf₀, hf₁] using u₅
    exact h.trans (le_mul_of_one_le_left ((mul_nonneg (Nat.cast_nonneg _) complex_block_matrix).trans h)
        (Nat.one_le_cast.2 (by omega)))

end w_arith.RelativeForm_1

end

noncomputable section
namespace w_arith.RelativeForm_1
open MvPolynomial NumberField w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.One w_arith.One.trace_bound_reduction
  w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

private theorem total_degree_subst_le_2 {γ ι F : Type} [Field F] (c : γ → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  rw [subst, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans
      (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  rcases i with i | i <;> simp

theorem trace_bound_reduction_holds : trace_bound_reduction := by
  intro local_log_height exists_bihomogeneous_coordinates gate F _ _ K k L Q s r 𝓛 c x V A J hk h_le_3510 hs hr hK hs' size h_loc_14065 blo_104 hsum h_loc_4271
  obtain ⟨l, hl⟩ : ∃ l, l = 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) := ⟨_, rfl⟩
  have le : hom_congruence_of_trace_nondegenerate (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ polynomial_degree_bound_3 K k L :=
    (iterate_le_size_add_mul exists_bihomogeneous_coordinates l _ _ (le_trans (by omega) (action_bound_le L K l))).trans
      (tower_monotone (le_trans (Nat.le_add_right _ 2) (hl ▸ uni_113 K k L hk)))
  have gate := gate (2 ^ (l + 1)) F (Fin s) r 𝓛 c K k (2 ^ L) l (2 * L + 4 * K + 40)
      (2 ^ 2 ^ L) Q x V A J 0 hr
    (hs.trans_eq hs'.symm) hk ((congrArg (· + r) (Fintype.card_fin s)).trans_le hK)
    (fun i => (total_degree_subst_le_2 _ _).trans (size.2.2 i).1) (hl ▸ dyadic_arithmetic_bound K k L h_le_3510) hl.ge le_rfl
    size h_loc_14065
  generalize hom_congruence_of_trace_nondegenerate (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) = E at le gate
  generalize 2 ^ 2 ^ polynomial_degree_bound_3 K k L = κ at le blo_104 ⊢
  have exists_theta_mem_mul_with_smul_identity : Function.Surjective 𝓛.e :=
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨𝓛.e.injective, by simp [hs']⟩).2
  have red : ∀ q, Med_100 x A (Fin.elim0 : Matrix (Fin 0) _ F) q :=
      fun q => ⟨fun j => .inl (𝓛.e j), by
    rw [show A.submatrix id (fun j => Sum.inl (𝓛.e j)) = 1 from Matrix.ext fun i j => h_loc_14065.exists_log_in_span i j,
        Matrix.det_one]
    exact one_ne_zero, fun b => b.elim0⟩
  obtain ⟨H, H0, deg, coeffs, ev⟩ := gate
      ⟨Empty, inferInstance, Empty.elim, 0, Fin.elim0, by simp, fun j => j.elim, by simp,
    fun b => b.elim0, fun b => b.elim0, fun z => ⟨z ∘ 𝓛.e, 0, fun i => by
      obtain ⟨j, rfl⟩ := exists_theta_mem_mul_with_smul_identity i
      simp [Matrix.vecMul, dotProduct, h_loc_14065.exists_log_in_span]⟩, 1, one_ne_zero, by
      have : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
      simp [translated_modular_norm.lie_hom_of_commutator, this], fun _ => red _, fun _ => red _⟩ (le_trans (by
      have h₀ : 0 ≤ height_1 c := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
        div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))
      have h₁ := (local_log_height F).2 E
      push_cast
      exact mul_le_mul (pow_le_pow_right₀ (by linarith [Q.cast_nonneg (α := ℝ)]) le)
          (by linarith [h₁.2.2 κ le])
        (by linarith [h₁.1]) (by positivity)) blo_104) hsum h_loc_4271
  refine ⟨rename 𝓛.e H, fun h => H0 (rename_injective _ 𝓛.e.injective (by rwa [map_zero])),
    (totalDegree_rename_le _ _).trans (deg.trans le), fun α => ?_, by rwa [eval_rename]⟩
  obtain ⟨α, rfl⟩ := Finsupp.mapDomain_surjective exists_theta_mem_mul_with_smul_identity α
  rw [coeff_rename_mapDomain _ 𝓛.e.injective]
  exact coeffs α

end w_arith.RelativeForm_1

end
