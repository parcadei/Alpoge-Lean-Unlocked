module
public import P.IntegralDifferentialBasis_M66931
import P.Jump_M35996
import P.EffectiveFormBoundMono_M83746
import P.ValuationComparisonOfLinearForms_M17209

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness w_arith.NumberFieldProjectiveHeights Real

section Value
variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

private theorem place_val_zero : z.val 0 = 0 := by
  rw [lifted_basis_number_field_valuation_condition.val_eq_hom_of_mem z z.A.zero_mem]
  exact map_zero z.φ

private theorem val_100 : z.val 1 = 1 := by
  rw [lifted_basis_number_field_valuation_condition.val_eq_hom_of_mem z z.A.one_mem]
  exact map_one z.φ

private theorem has_value_at_add {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [lifted_basis_number_field_valuation_condition.val_eq_hom_of_mem z ha, lifted_basis_number_field_valuation_condition.val_eq_hom_of_mem z hc, lifted_basis_number_field_valuation_condition.val_eq_hom_of_mem z (z.A.add_mem ha hc)]
  exact map_add z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem val_flip_signs {a : K} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [lifted_basis_number_field_valuation_condition.val_eq_hom_of_mem z ha, lifted_basis_number_field_valuation_condition.val_eq_hom_of_mem z (z.A.neg_mem ha)]
  exact map_neg z.φ ⟨a, ha⟩

private theorem has_value_at_prod {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have h1 : ((∏ i, (⟨f i, hf i⟩ : z.A) : z.A) : K) = ∏ i, f i := by simp
  rw [← h1, lifted_basis_number_field_valuation_condition.val_eq_hom_of_mem z (SetLike.coe_mem _), Subtype.coe_eta, map_prod]
  exact Finset.prod_congr rfl fun i _ => (lifted_basis_number_field_valuation_condition.val_eq_hom_of_mem z (hf i)).symm

private theorem valuation_mul_inverse_eq_one {a : K} (ha : a ∈ z.A) (hai : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a * z.val a⁻¹ = 1 := by
  rw [← lifted_basis_number_field_valuation_condition.residue_congr_mul z ha hai, mul_inv_cancel₀ h0, val_100]

end Value

section Norms
variable (hL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F)
include hL

private theorem place_norm_one : w.norm 1 = 1 := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h := ((hL F).1 w 1 1).1
  rw [one_mul] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

private theorem integral_local_product_estimate (x y : F) : w.norm (x * y) = w.norm x * w.norm y := ((hL F).1 w x y).1

private theorem norm_neg_1 (x : F) : w.norm (-x) = w.norm x := by
  have h1 : w.norm (-1) * w.norm (-1) = 1 := by
    rw [← integral_local_product_estimate hL, neg_mul_neg, one_mul, place_norm_one hL]
  have h0 : 0 ≤ w.norm (-1) := ((hL F).1 w (-1) 0).2.2.1
  have hm : w.norm (-1) = 1 := by nlinarith
  rw [neg_eq_neg_one_mul, integral_local_product_estimate hL, hm, one_mul]

private theorem norm_prod_1 {ι : Type} [Fintype ι] (f : ι → F) : w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  let φ : F →* ℝ := { toFun := w.norm, map_one' := place_norm_one hL w, map_mul' := integral_local_product_estimate hL w }
  exact map_prod φ f Finset.univ

private theorem place_bound_mono_of_dvd_1 {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w N 1).1) ((hL F).2.1 w ⟨m, hm0⟩ 1).1

private theorem place_bound_pow (N : ℕ+) (k : ℕ) : w.bound (N ^ k) = w.bound N ^ k := by
  induction k with
  | zero =>
    have h := ((hL F).2.1 w 1 1).2.1
    have h1 : 1 ≤ w.bound 1 := ((hL F).2.1 w 1 1).1
    rw [mul_one] at h
    rw [pow_zero, pow_zero]
    nlinarith
  | succ k ih => rw [pow_succ, ((hL F).2.1 w _ N).2.1, ih, pow_succ]

private theorem norm_one_add_of_lt_one (h2 : w.bound 2 = 1) {y : F} (hy : w.norm y < 1) : w.norm (1 + y) = 1 := by
  have hu : ∀ a c : F, w.norm (a + c) ≤ max (w.norm a) (w.norm c) := fun a c => by
    have h := ((hL F).1 w a c).2.2.2.2
    rwa [h2, one_mul] at h
  refine le_antisymm ((hu 1 y).trans (by rw [place_norm_one hL]; exact max_le le_rfl hy.le)) ?_
  have h := hu (1 + y) (-y)
  rw [add_neg_cancel_right, place_norm_one hL, norm_neg_1 hL] at h
  rcases le_max_iff.1 h with h' | h'
  · exact h'
  · exact absurd h' (not_le.2 hy)

end Norms

private theorem factorial_pow_dvd_factorial_mul (g k : ℕ) : g.factorial ^ k ∣ (k * g).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem log_le_log_pos {x : ℝ} : log x ≤ log⁺ x := by
  rw [posLog_apply]
  exact le_max_right _ _

private theorem local_height_bounds {F ι : Type} [Field F] [NumberField F] (hL : AbsoluteValueExtensionLaws) (w : Place_1 F) (u : ι → F) :
    0 ≤ local_height_1 w u ∧ local_height_1 w u ≤ w.log_residue_norm := by
  have h0 : 0 ≤ w.log_residue_norm := ((hL F).2.1 w 1 1).2.2.1
  unfold local_height_1
  split_ifs
  · exact ⟨h0, le_rfl⟩
  · exact ⟨le_rfl, h0⟩

private def field_triple {K : Type} [Field K] (x : K) : Fin 3 → K := ![1, 1, -(x⁻¹ ^ 2)]

private def indexed_field_of_independent_coordinates_1 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    FinitelyIndexedField where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

private theorem alg_of_size_selected_inverse {G : ℕ → ℕ} (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : height_index_condition g P T) (l : Fin P.n) (c : Fin 3) :
    Alg_102 (G g) (P.x ∘ T) (P.x (T l))⁻¹ ∧ Alg_102 (G^[2] g) (P.x ∘ T) (DedekindValuations.field_triple_1 (P.x (T l)) c) ∧
      Alg_102 (G^[3] g) (P.x ∘ T) (DedekindValuations.field_triple_1 (P.x (T l)) c)⁻¹ := by
  let E := indexed_field_of_independent_coordinates_1 P T hP.2.1
  have hτ : Alg_102 g E.y (P.x (T l)) := hP.2.2.1 (T l)
  have hA := hS.1 E g _ _ hτ hτ
  have hinv : Alg_102 (G g) E.y (P.x (T l))⁻¹ := hA.2.2.2.1
  have h1 : Alg_102 (G g) E.y (1 : P.K) := by
    have h := hA.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
    rw [Int.cast_one] at h
    exact h
  have h_le_7478 : g ≤ G g := (hG.weight_lt_of_boundary_bound g).le
  have differential_eq : G^[2] g = G (G g) := rfl
  have lift_compatibility_1 : G^[3] g = G (G (G g)) := rfl
  have hu : Alg_102 (G^[2] g) E.y (DedekindValuations.field_triple_1 (P.x (T l)) c) := by
    rw [differential_eq]
    have ha := (hS.1 E (G g) _ _ h1 (lifted_basis_number_field_valuation_condition.alg_111 h_le_7478 hτ)).1
    have hb := (hS.1 E (G g) _ _ h1 hinv).1
    have hc := lifted_basis_number_field_valuation_condition.alg_111 (h_le_7478.trans (hG.weight_lt_of_boundary_bound (G g)).le) hτ
    fin_cases c
    · exact hc
    · exact ha
    · exact hb
  refine ⟨hinv, hu, ?_⟩
  rw [lift_compatibility_1]
  exact (hS.1 E (G^[2] g) _ _ hu hu).2.2.2.1

private theorem exists_field_triple_norm_choice (hL : AbsoluteValueExtensionLaws) {K F : Type} [Field K] [Field F] [NumberField F]
    (z : FieldValuedPoint K F) (w : Place_1 F) (h2 : w.bound 2 = 1) {x : K} (hx : x ∈ z.A) (hxi : x⁻¹ ∈ z.A) (hx0 : x ≠ 0) :
    ∃ c : Fin 3, w.norm (z.val (DedekindValuations.field_triple_1 x c)) = 1 ∧ field_triple x c ∈ z.A ∧
      0 < w.norm (z.val (field_triple x c)) ∧ -log (w.norm (z.val (field_triple x c))) ≤ 2 * log⁺ (w.norm (z.val x)) := by
  have bounded_field_representation_one : w.norm (z.val 1) = 1 := by rw [val_100, place_norm_one hL]
  have mat_106 : 0 ≤ log⁺ (w.norm (z.val x)) := posLog_nonneg
  have hn : w.norm (z.val x) * w.norm (z.val x⁻¹) = 1 := by
    rw [← integral_local_product_estimate hL, valuation_mul_inverse_eq_one z hx hxi hx0, place_norm_one hL]
  rcases lt_trichotomy (w.norm (z.val x)) 1 with h | h | h
  · refine ⟨1, ?_, z.A.one_mem, by rw [show field_triple x 1 = 1 from rfl, bounded_field_representation_one]; norm_num, ?_⟩
    · change w.norm (z.val (1 + x)) = 1
      rw [has_value_at_add z z.A.one_mem hx, val_100]
      exact norm_one_add_of_lt_one hL w h2 h
    · rw [show field_triple x 1 = 1 from rfl, bounded_field_representation_one, log_one]; linarith
  · refine ⟨0, h, z.A.one_mem, by rw [show field_triple x 0 = 1 from rfl, bounded_field_representation_one]; norm_num, ?_⟩
    rw [show field_triple x 0 = 1 from rfl, bounded_field_representation_one, log_one]; linarith
  · have hpos : 0 < w.norm (z.val x) := zero_lt_one.trans h
    have hi : w.norm (z.val x⁻¹) = (w.norm (z.val x))⁻¹ := eq_inv_of_mul_eq_one_right hn
    have intermediate_valuation_condition_holds_2 : w.norm (z.val x⁻¹) < 1 := by rw [hi]; exact inv_lt_one_of_one_lt₀ h
    have hf : field_triple x 2 = -(x⁻¹ * x⁻¹) := by simp [field_triple, sq]
    have pairing_neg_left : w.norm (z.val (field_triple x 2)) = (w.norm (z.val x))⁻¹ * (w.norm (z.val x))⁻¹ := by
      rw [hf, val_flip_signs z (z.A.mul_mem hxi hxi), norm_neg_1 hL, lifted_basis_number_field_valuation_condition.residue_congr_mul z hxi hxi, integral_local_product_estimate hL, hi]
    refine ⟨2, ?_, by rw [hf]; exact z.A.neg_mem (z.A.mul_mem hxi hxi), by rw [pairing_neg_left]; positivity, ?_⟩
    · change w.norm (z.val (1 + x⁻¹)) = 1
      rw [has_value_at_add z z.A.one_mem hxi, val_100]
      exact norm_one_add_of_lt_one hL w h2 intermediate_valuation_condition_holds_2
    · rw [pairing_neg_left, log_mul (inv_ne_zero hpos.ne') (inv_ne_zero hpos.ne'), log_inv]
      have := log_le_log_pos (x := w.norm (z.val x))
      linarith

private theorem field_triple_prod_ratio {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hD : GeometricAuxiliaryHypotheses.admissible_multi_index P T)
    (c : Fin P.n → Fin 3) : P.der_117 (fun l => DedekindValuations.field_triple_1 (P.x (T l)) (c l)) =
      ∏ l, field_triple (P.x (T l)) (c l) * (DedekindValuations.field_triple_1 (P.x (T l)) (c l))⁻¹ := by
  rw [Pair.der_117, ← Matrix.det_diagonal]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  rw [DedekindValuations.deriv_field_triple, hD i j]
  split_ifs with h
  · subst h; simp [field_triple, div_eq_mul_inv]
  · simp

private theorem admissible_multi_index_height_bound (hL : AbsoluteValueExtensionLaws) {G : ℕ → ℕ} (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : height_index_condition g P T) (hD : GeometricAuxiliaryHypotheses.admissible_multi_index P T) {F : Type} [Field F]
    [NumberField F] (z : FieldValuedPoint P.K F) (hz : point_complexity_bound (G^[3] g) (P.x ∘ T) z) (w : Place_1 F) (h2 : w.bound 2 = 1) :
    ∃ u : Fin P.n → P.K, IntegralDifferentialBasis (G^[2] g) P T u ∧ (∀ l, w.norm (z.val (u l)) = 1) ∧
      0 < w.norm (z.val (P.der_117 u)) ∧
        -log (w.norm (z.val (P.der_117 u))) ≤ 2 * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := by
  have h_le_3886 : g ≤ G^[3] g := hG.le_iterate_of_growth 3 g
  have h_le_6558 : G g ≤ G^[3] g := hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl
  have h_le_6317 : G^[2] g ≤ G^[3] g := hG.iterate_le_size_add_mul (by norm_num) le_rfl
  have h_mem_890 : ∀ l, P.x (T l) ∈ z.A := fun l => hz _ (lifted_basis_number_field_valuation_condition.alg_111 h_le_3886 (hP.2.2.1 (T l)))
  have h_mem_561 : ∀ l, (P.x (T l))⁻¹ ∈ z.A := fun l =>
    hz _ (lifted_basis_number_field_valuation_condition.alg_111 h_le_6558 (alg_of_size_selected_inverse hG hS hP l 0).1)
  choose c hc using fun l => exists_field_triple_norm_choice hL z w h2 (h_mem_890 l) (h_mem_561 l) (P.x_ne (T l))
  have log_height_le_of_size_bound := fun l => alg_of_size_selected_inverse hG hS hP l (c l)
  have h_le_5357 : ∀ l, DedekindValuations.field_triple_1 (P.x (T l)) (c l) ∈ z.A := fun l =>
    hz _ (lifted_basis_number_field_valuation_condition.alg_111 h_le_6317 (log_height_le_of_size_bound l).2.1)
  have h_mem_431 : ∀ l, (DedekindValuations.field_triple_1 (P.x (T l)) (c l))⁻¹ ∈ z.A := fun l => hz _ (log_height_le_of_size_bound l).2.2
  have h_loc_12976 : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
  have hu0 : ∀ l, DedekindValuations.field_triple_1 (P.x (T l)) (c l) ≠ 0 := fun l h0 => by
    have h := (hc l).1
    rw [h0, place_val_zero, h_loc_12976] at h
    exact zero_ne_one h
  have hfA : ∀ l, field_triple (P.x (T l)) (c l) * (DedekindValuations.field_triple_1 (P.x (T l)) (c l))⁻¹ ∈ z.A :=
    fun l => z.A.mul_mem (hc l).2.1 (h_mem_431 l)
  have hnorm : w.norm (z.val (P.der_117 fun l => DedekindValuations.field_triple_1 (P.x (T l)) (c l))) =
      ∏ l, w.norm (z.val (field_triple (P.x (T l)) (c l))) := by
    rw [field_triple_prod_ratio hD c, has_value_at_prod z _ hfA, norm_prod_1 hL]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [lifted_basis_number_field_valuation_condition.residue_congr_mul z (hc l).2.1 (h_mem_431 l), integral_local_product_estimate hL]
    have hinv : w.norm (z.val (DedekindValuations.field_triple_1 (P.x (T l)) (c l))) *
        w.norm (z.val (DedekindValuations.field_triple_1 (P.x (T l)) (c l))⁻¹) = 1 := by
      rw [← integral_local_product_estimate hL, valuation_mul_inverse_eq_one z (h_le_5357 l) (h_mem_431 l) (hu0 l), place_norm_one hL]
    rw [(hc l).1, one_mul] at hinv
    rw [hinv, mul_one]
  have hpos : 0 < w.norm (z.val (P.der_117 fun l => DedekindValuations.field_triple_1 (P.x (T l)) (c l))) := by
    rw [hnorm]
    exact Finset.prod_pos fun l _ => (hc l).2.2.1
  refine ⟨fun l => DedekindValuations.field_triple_1 (P.x (T l)) (c l), ⟨fun l => (log_height_le_of_size_bound l).2.1, fun h0 => ?_⟩, fun l => (hc l).1,
    hpos, ?_⟩
  · rw [h0, place_val_zero, h_loc_12976] at hpos
    exact lt_irrefl _ hpos
  · rw [hnorm, log_prod fun l _ => ((hc l).2.2.1).ne', ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => (hc l).2.2.2

private theorem neg_log_le_of_power_bound {β j B₀ B c Q : ℝ} (e : ℕ) (hB₀ : 0 < B₀) (h : 1 ≤ B₀ * (β * j ^ e))
    (hc : e * c + log B₀ ≤ log B + Q) : -log β ≤ e * (log j - c) + log B + Q := by
  have hpos : 0 < B₀ * (β * j ^ e) := zero_lt_one.trans_le h
  have hm : β * j ^ e ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have h0 := log_nonneg h
  rw [log_mul hB₀.ne' hm, log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  rw [mul_sub]
  linarith

private theorem neg_log_le_of_one_le_mul_pow {β j B Q : ℝ} (e : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (h : 1 ≤ β * j ^ e) :
    -log β ≤ e * (log j - 0) + log B + Q := by
  have hm : β * j ^ e ≠ 0 := (zero_lt_one.trans_le h).ne'
  have h0 := log_nonneg h
  rw [log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  rw [sub_zero]
  linarith

private theorem neg_log_le_of_log_pos_bound {β j j₀ B Λ S Q : ℝ} (e L : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (degree_budget : 0 < j₀)
    (h₀ : -log j₀ ≤ 2 * S) (h : exp (L * Λ) * j₀ ≤ j) (h_loc_15676 : log⁺ β⁻¹ + 2 * e * S ≤ e * L * Λ) :
    -log β ≤ e * (log j - 0) + log B + Q := by
  have hl := log_le_log (mul_pos (exp_pos _) degree_budget) h
  rw [log_mul (exp_pos _).ne' degree_budget.ne', log_exp] at hl
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h1 : (e : ℝ) * (L * Λ + log j₀) ≤ e * log j := mul_le_mul_of_nonneg_left hl he
  have h2 : (e : ℝ) * (-log j₀) ≤ e * (2 * S) := mul_le_mul_of_nonneg_left h₀ he
  have h3 : -log β ≤ log⁺ β⁻¹ := by
    rw [← log_inv]
    exact log_le_log_pos
  rw [sub_zero]
  nlinarith

theorem place_number_field_valuation_condition : finite_place_bound_of_valuation_growth := by
  intro hL G G' hG hS h_loc_6093 hR g P T e s t b hreg F _ _ z w hz ht
  obtain ⟨hP, hD, hs, he, htS, h_le_3715, analytic_polynomial_condition_of_special_linear, height_ratio_le⟩ := hreg
  have hlo_168 := hG.1
  have hg : 1 ≤ g := by obtain ⟨j, -⟩ := P.proper; have := j.pos; have := hP.1; omega
  have h_le_5533 : g ≤ G^[2] g := hlo_168.le_iterate_of_growth 2 g
  have h_le_6968 : g + 1 ≤ G^[2] g := by have := hlo_168.add_le_iterate_succ_of_le_iterate_2 2 g; omega
  have h_le_5576 : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have hGG' : G g ≤ G' g := hG.le (i := 1) le_rfl (by norm_num)
  have h3 : G^[3] g ≤ G' g := hG.le le_rfl (by norm_num)
  have hmul : (e + 1) * G (G^[2] g) ≤ G' g := by
    have h1 : e + 1 ≤ G^[3] g := by have := hlo_168.add_le_iterate_succ_of_le_iterate_2 3 g; omega
    exact hG.le (hlo_168.mat_101 h1 h_le_5576.le) (by norm_num)
  have hB1 : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N 1).1
  have h_le_7457 : ∀ {N N' : ℕ+}, (N : ℕ) ∣ N' → log (w.bound N) ≤ log (w.bound N') := fun h =>
    log_le_log (zero_lt_one.trans_le (hB1 _)) (place_bound_mono_of_dvd_1 hL w h)
  have h_le_2994 : log (w.bound (counting_profile_condition_factorial (G g))) ≤ log (w.bound (counting_profile_condition_factorial (G' g))) :=
    h_le_7457 (Nat.factorial_dvd_factorial hGG')
  have h_le_5188 : log (w.bound (counting_profile_condition_factorial (G g))) ≤ log (w.bound (counting_profile_condition_factorial (G (G^[2] g)))) :=
    h_le_7457 (Nat.factorial_dvd_factorial (hlo_168.1 h_le_5533))
  have hNB : (e + 1) * log (w.bound (counting_profile_condition_factorial (G (G^[2] g)))) ≤ log (w.bound (counting_profile_condition_factorial (G' g))) := by
    have h := h_le_7457 (N := counting_profile_condition_factorial (G (G^[2] g)) ^ (e + 1)) (N' := counting_profile_condition_factorial (G' g))
      (by rw [PNat.pow_coe]
          exact (factorial_pow_dvd_factorial_mul (G (G^[2] g)) (e + 1)).trans (Nat.factorial_dvd_factorial hmul))
    rw [place_bound_pow hL, log_pow] at h
    push_cast at h
    exact h
  have h_loc_16784 : 0 ≤ log (w.bound (counting_profile_condition_factorial (G' g))) := log_nonneg (hB1 _)
  have hS0 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have hQ : 0 ≤ (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) :=
    div_nonneg (add_nonneg posLog_nonneg (mul_nonneg (by positivity) hS0)) (by positivity)
  obtain ⟨eval_det_mul_det_mem, i₀, hsA, hme_112, hA⟩ := h_loc_6093 g P T s 1 e t (fun _ => b) hP hD hs hg he htS (fun _ => h_le_3715) ⟨0, analytic_polynomial_condition_of_special_linear⟩
    (fun O hO hc => by obtain ⟨u, -, hu⟩ := height_ratio_le O hO hc; exact ⟨u, 0, hu⟩) F z w
    (fun f hf => hz f (lifted_basis_number_field_valuation_condition.alg_111 hGG' hf)) (fun j => (ht j).trans (hB1 _))
  have hfin : (e : ℝ) * local_height_1 w (z.val ∘ eval_det_mul_det_mem) + log (w.bound (counting_profile_condition_factorial (G g))) ≤
      log (w.bound (counting_profile_condition_factorial (G' g))) +
        (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) →
      ∃ u, IntegralDifferentialBasis (G' g) P T u ∧ -log (w.norm (z.val b)) ≤
        e * (log (w.norm (z.val (P.der_117 u))) - local_height_1 w (z.val ∘ u)) + log (w.bound (counting_profile_condition_factorial (G' g))) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) :=
    fun hc => ⟨eval_det_mul_det_mem, ⟨fun l => lifted_basis_number_field_valuation_condition.alg_111 hGG' (hsA l), hme_112⟩,
      neg_log_le_of_power_bound e (zero_lt_one.trans_le (hB1 _)) hA hc⟩
  have hΛ := local_height_bounds hL w (z.val ∘ eval_det_mul_det_mem)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  cases w with
  | inl v =>
    apply hfin
    have h0 : local_height_1 (Sum.inl v : Place_1 F) (z.val ∘ eval_det_mul_det_mem) = 0 := by simp [local_height_1, Place_1.log_residue_norm]
    rw [h0]
    linarith
  | inr v =>
    by_cases hN : Place_1.bound (.inr v) (counting_profile_condition_factorial (G (G^[2] g))) = 1
    ·
      have h2 : Place_1.bound (.inr v) 2 = 1 := by
        refine le_antisymm ((place_bound_mono_of_dvd_1 hL _ ?_).trans hN.le) (hB1 2)
        show 2 ∣ (G (G^[2] g)).factorial
        exact Nat.dvd_factorial two_pos (by have := hlo_168.weight_lt_of_boundary_bound (G^[2] g); omega)
      obtain ⟨u₀, hF₀, hU₀, hJ₀, h_loc_18033⟩ := admissible_multi_index_height_bound hL hlo_168 hS hP hD z
        (fun f hf => hz f (lifted_basis_number_field_valuation_condition.alg_111 h3 hf)) (.inr v) h2
      have h_loc_21990 : bounded_parameter_specialization (G^[2] g) P T e t b := ⟨lifted_basis_number_field_valuation_condition.pair_bound_mono h_le_5533 hP, hD, hs.trans h_le_5533,
        he.trans h_le_5533, fun j => lifted_basis_number_field_valuation_condition.alg_111 h_le_5533 (htS j), lifted_basis_number_field_valuation_condition.alg_111 h_le_5533 h_le_3715, analytic_polynomial_condition_of_special_linear, height_ratio_le⟩
      obtain ⟨u', hF', hU', exists_linear_derivation_matrix⟩ := hR (G^[2] g) (g + 1) P T e s t b u₀ trivial h_le_6968 h_loc_21990 hF₀ F z v
        (fun f hf => hz f (lifted_basis_number_field_valuation_condition.alg_111 (h_le_5576.le.trans h3) hf)) hN (fun j => ht j) hU₀
      have hc' : local_height_1 (Sum.inr v : Place_1 F) (z.val ∘ u') = 0 := by
        unfold local_height_1
        rw [if_neg]
        rintro ⟨i, hi⟩
        exact hi (hU' i)
      have h_loc_19734 : IntegralDifferentialBasis (G' g) P T u' :=
        ⟨fun l => lifted_basis_number_field_valuation_condition.alg_111 (h_le_5576.le.trans h3) (hF'.1 l), hF'.2⟩
      rcases exists_linear_derivation_matrix with h1 | h1
      · exact ⟨u', h_loc_19734, by rw [hc']; exact neg_log_le_of_one_le_mul_pow e h_loc_16784 hQ h1⟩
      · by_cases h_loc_15676 : log⁺ (Place_1.norm (.inr v) (z.val b))⁻¹ +
            2 * e * ∑ l, log⁺ (Place_1.norm (.inr v) (z.val (P.x (T l)))) ≤
              e * ((g + 1 : ℕ) : ℝ) * Place_1.log_residue_norm (.inr v)
        · exact ⟨u', h_loc_19734, by rw [hc']; exact neg_log_le_of_log_pos_bound e (g + 1) h_loc_16784 hQ hJ₀ h_loc_18033 h1 h_loc_15676⟩
        ·
          apply hfin
          have hg0 : (0 : ℝ) < g + 1 := by positivity
          have h_le_2620 : (e : ℝ) * Place_1.log_residue_norm (.inr v) ≤
              (log⁺ (Place_1.norm (.inr v) (z.val b))⁻¹ +
                2 * e * ∑ l, log⁺ (Place_1.norm (.inr v) (z.val (P.x (T l))))) / (g + 1) := by
            rw [le_div_iff₀ hg0]
            push_cast at h_loc_15676
            nlinarith
          have normalized_weight_parameter_eq := mul_le_mul_of_nonneg_left hΛ.2 he0
          linarith
    ·
      apply hfin
      have exh_100 := ((hL F).2.1 (.inr v) (counting_profile_condition_factorial (G (G^[2] g))) 1).2.2.2 hN
      have normalized_weight_parameter_eq := mul_le_mul_of_nonneg_left (hΛ.2.trans exh_100) he0
      push_cast at hNB
      nlinarith

end w_arith.polynomial_submodule_integrality_condition
