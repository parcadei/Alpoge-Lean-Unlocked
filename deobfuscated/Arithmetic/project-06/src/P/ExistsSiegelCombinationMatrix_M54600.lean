import Mathlib.NumberTheory.Primorial
import P.ExistsPlanarDistanceRepresentation_M40739
import P.NumberFieldFiniteConditionHolds_M28399
import P.LogProductFormulaFiniteSupport_M36917
import P.EtaleSolution_M27190

noncomputable section
namespace w_arith.RelativeForm_1.polynomial_height_condition_37
open NumberField w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.One Real
variable {F : Type} [Field F]

theorem exists_valuation_balancing_exponent (w : AbsoluteValue F ℝ) {u x : F} {W : ℕ} (u0 : u ≠ 0) (hx : x ≠ 0) (hu : 0 < -log (w u))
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
  refine ⟨e, by omega, ?_, ?_⟩ <;> rw [← log_nonpos_iff (w.nonneg _), map_mul, map_zpow₀, map_div₀, map_one,
    log_mul (by positivity) (by positivity), log_zpow, log_div (by positivity) (by positivity), log_one] <;>
    push_cast <;> linarith

variable [NumberField F]

def finite_place_log_abs_norm (w : FinitePlace F) : ℝ := log (Ideal.absNorm w.maximalIdeal.asIdeal)

theorem finite_place_norm_pos (w : FinitePlace F) : 0 < finite_place_log_abs_norm w :=
  log_pos (Nat.one_lt_cast.2 (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))

theorem log_finite_place_eq_neg_order_mul_log_norm (w : FinitePlace F) {x : F} (hx : x ≠ 0) : log (w x) = -(order w x * finite_place_log_abs_norm w) := by
  have wed_100 : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ wed_100,
    NNReal.coe_zpow, NNReal.coe_natCast, log_zpow, order, WithZero.toAdd_unzero_eq_log, Int.cast_neg, neg_mul, neg_neg,
    finite_place_log_abs_norm]

theorem finite_place_apply_integer_le_one_1 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem finite_prime_value_le_one (w : FinitePlace F) (n : ℤ) : w (n : F) ≤ 1 := by simpa using finite_place_apply_integer_le_one_1 w n

theorem valuation_eq_one_of_primorial (w : FinitePlace F) {W : ℕ} (h : w (primorial W : F) = 1) {e : ℤ} (h₀ : e ≠ 0)
    (he : e.natAbs ≤ W) : w (e : F) = 1 := by
  have nat : ∀ m : ℕ, w (m : F) ≤ 1 := fun m => by simpa using finite_prime_value_le_one w m
  have key : ∀ m : ℕ, m ≠ 0 → m ≤ W → w (m : F) = 1 := fun m => by
    induction m using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul p m hp ih =>
      intro h₁ h₂
      have m0 : m ≠ 0 := right_ne_zero_of_mul h₁
      obtain ⟨c, hc⟩ : p ∣ primorial W := Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2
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
  · exact (FinitePlace.hasFiniteMulSupport hy).subset fun w h e => h ((congrArg log e).trans log_one)

theorem log_product_formula_of_mul_support_subset {y : F} (hy : y ≠ 0) (T : Finset (FinitePlace F))
    (h : (Function.support fun w : FinitePlace F => log (w y)) ⊆ T) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v y) + ∑ w ∈ T, log (w y) = 0 :=
  has_negligible_height.log_product_formula_finite_support y hy T fun w hw =>
    eq_one_of_pos_of_log_eq_zero (w.1.pos hy) (by_contra fun e => hw (h e))

theorem sum_abs_log_le_twice_height (y : F) (T : Finset (FinitePlace F)) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * |log (v y)| + ∑ w ∈ T, |log (w y)| ≤ 2 * (Module.finrank ℚ F * AbcStatement_1.ht y) := by
  have one : ∀ t : F, ∑ v : InfinitePlace F, (v.mult : ℝ) * posLog (v t) + ∑ w ∈ T, posLog (w t) ≤
      Height.logHeight₁ t := fun t => by
    classical
    obtain ⟨fin, le⟩ := ArithmeticReduction.number_field_finite_condition_holds F Unit (fun _ => t) (fun _ => ()) fun _ => ()
    rw [finsum_eq_sum_of_support_subset (s := T ∪ fin.toFinset) _ fun w h => by simpa using Or.inr (by simpa using h),
      Fintype.sum_unique fun _ : Unit => Height.logHeight₁ t] at le
    exact le_trans (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun _ _ _ => posLog_nonneg)) le
  have := add_le_add (one y) (one y⁻¹)
  rw [AbcStatement_1.ht, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]
  simp only [abs_log_eq_posLog_add_posLog_inv, mul_add, Finset.sum_add_distrib]
  simp only [map_inv₀, Height.logHeight₁_inv] at this
  linarith

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} {𝓛 : PointedFieldExtension σ r} {c₀ : 𝓛.γ → F}
  (ε : Fin s ≃ σ) {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F} {ν : Matrix (Fin r') (σ ⊕ Fin r) F}

theorem exists_siegel_combination_matrix (h_loc_14065 : EtaleSolution 𝓛 c₀ x V A) (w : AbsoluteValue F ℝ) (infinite_place_bounds_1 : AnalyticLocalSection σ s 𝓛.s r) (u : Bool × Bool → Fˣ) (D l' : ℕ)
    {W : ℕ} (change_box_modulus : infinite_place_bounds_1.valuation_weight_bound W) (hu : ∀ b, w (u (b, infinite_place_bounds_1.real)) ≤ 1) (hw : if infinite_place_bounds_1.real then w 2 = 2 else IsNonarchimedean w)
    (hk : infinite_place_bounds_1.kind = 1 → w (infinite_place_bounds_1.e infinite_place_bounds_1.i₀) = 1 ∧ ∀ l, w (infinite_place_bounds_1.e l) ≤ 1)
    (hx : ∀ l, w (x l / 1 * (u (false, infinite_place_bounds_1.real) : F) ^ (-infinite_place_bounds_1.e l)) ≤ 1 ∧
      w (1 / x l * (u (false, infinite_place_bounds_1.real) : F) ^ (infinite_place_bounds_1.e l + if infinite_place_bounds_1.kind = 2 then 1 else 0)) ≤ 1)
    (hB : (A.submatrix id infinite_place_bounds_1.B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (infinite_place_bounds_1.B j) = 0) →
      ∀ l, w (u (true, infinite_place_bounds_1.real) * ((ν b + Matrix.vecMul y A) l / x l)) ≤ 1) {O : ℝ}
    (hO : ∀ C : Matrix σ σ F, C.det ≠ 0 → (∀ a, ∃ ρ : F, w (u (false, infinite_place_bounds_1.real) * ρ) ≤ 1 ∧ (infinite_place_bounds_1.kind ≠ 1 → ρ = 0) ∧
      ∀ l, w ((C * V) a l / x l - ρ * infinite_place_bounds_1.e l) ≤ 1) → O ≤ -log (w C.det)) :
    ∃ κ : AnalyticLocalSection σ s 𝓛.s r, κ.Regular_1 (indexed_data_of_matrices ε x V A ν) W ∧
      (∀ i, w (exists_factor_cyclic_quotient u κ.real (κ.eval2_pderiv_sum_smul_map (indexed_data_of_matrices ε x V A ν) i)) ≤ 1) ∧
      log (w (exists_factor_cyclic_quotient u κ.real (κ.local_exponent_sum_sub_correction (indexed_data_of_matrices ε x V A ν) D W l'))) + l' * O ≤
        D * log (w (∏ l, x l)) - l' * log (w (∏ i, x (.inl i))) -
          (Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) * log (w (u (true, infinite_place_bounds_1.real))) +
          (infinite_place_bounds_1.coordinate_pow_mem_of_homogeneous_system D W - if infinite_place_bounds_1.kind = 1 then (l' : ℝ) else 0) * -log (w (u (false, infinite_place_bounds_1.real))) := by
  have x0 := h_loc_14065.ne_zero
  have hV : ∀ a b, (indexed_data_of_matrices ε x V A ν).x (.inl (ε b)) * (indexed_data_of_matrices ε x V A ν).V (.inl (ε b)) a = if a = b then 1 else 0 :=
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
  obtain ⟨τ, p0, he, C, hC, hρ⟩ := absolute_value_inverse_coordinate_bound w infinite_place_bounds_1 (indexed_data_of_matrices ε x V A ν) ε (u (false, infinite_place_bounds_1.real)).ne_zero (hu false)
    (hu true) hV hw hk hx base fun a c h l => by
      rw [col]
      exact hB.2 a c (fun j => (div_eq_zero_iff.1 ((col a c _).symm.trans (h j))).resolve_right (x0 _)) l
  refine ⟨{infinite_place_bounds_1 with τ := τ}, ⟨change_box_modulus, base.isUnit, fun i => (p0 i).isUnit⟩, he, ?_⟩
  have h₁ := congrArg log (AnalyticLocalSection.abs_last_coordinate_mul_prod_eq_one {infinite_place_bounds_1 with τ := τ} _ w ε (fun h => (hk h).1) hV)
  have h₂ := congrArg (fun y => log (w y)) hC
  have C0 := right_ne_zero_of_mul_eq_one hC
  have h₃ := hO (C.submatrix ε.symm ε.symm) (by rwa [Matrix.det_submatrix_equiv_self]) fun a => by
    obtain ⟨ρ, ρ₁, ρ₂, h_loc_20279⟩ := hρ (ε.symm a)
    refine ⟨ρ, ρ₁, ρ₂, fun l => (congrArg (fun y => w (y - _)) ?_).trans_le (h_loc_20279 l)⟩
    simp [Matrix.mul_apply, ← ε.sum_comp, Finset.sum_div, indexed_data_of_matrices, mul_div_assoc]
  have inv_product_pos_and_le_inv_mul_pow : (AnalyticLocalSection.split_coordinate_poly {infinite_place_bounds_1 with τ := τ} (s + r) : ℝ) * l' = if infinite_place_bounds_1.kind = 1 then (l' : ℝ) else 0 := by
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
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_zpow, log_zpow]
  simp only [AnalyticLocalSection.local_exponent_sum_sub_correction]
  push_cast
  linear_combination (l' : ℝ) * h₁ - (l' : ℝ) * h₂ + mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) l')

theorem finite_sections_of_bounded_weight (s' W : ℕ) : {κ : AnalyticLocalSection σ s s' r | κ.valuation_weight_bound W}.Finite :=
  (((Set.Finite.pi' fun _ : σ ⊕ Fin r => Set.finite_Icc (-W : ℤ) W).prod (Set.finite_univ (α := Fin 3 × Bool × (σ ⊕ Fin r) ×
    (Fin (s + r) ≃ σ ⊕ Fin r) × (Fin s' → σ ⊕ Fin r)))).image
    fun y => ⟨y.2.1, y.2.2.1, y.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2⟩).subset fun κ h =>
      ⟨⟨κ.e, κ.kind, κ.real, κ.i₀, κ.τ, κ.B⟩, ⟨fun l => by have := h.1 l; constructor <;> dsimp only <;> omega, trivial⟩, rfl⟩
end

end w_arith.RelativeForm_1.polynomial_height_condition_37
