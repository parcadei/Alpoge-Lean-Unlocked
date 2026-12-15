module
public import P.LevelLeOfParameterSubset_M89751
import P.ValuationComparisonOfLinearForms_M17209

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds
open w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness w_arith.NumberFieldProjectiveHeights w_arith.polynomial_submodule_integrality_condition Real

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

private theorem finite_place_one_add_eq_one_1 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {y : F} (hy : v y < 1) :
    v (1 + y) = 1 := by
  refine le_antisymm ((FinitePlace.add_le v 1 y).trans (by rw [map_one]; exact max_le le_rfl hy.le)) ?_
  have h := FinitePlace.add_le v (1 + y) (-y)
  rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h
  rcases le_max_iff.1 h with h' | h'
  · exact h'
  · exact absurd h' (not_le.2 hy)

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

private theorem alg_of_size_selected_inverse {a : ℕ} {G : ℕ → ℕ} (hT : SublatticeShiftAndTailConditions a G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hF : admissible_pair_indices a P T) (hP : height_index_condition g P T) (l : Fin P.n) (c : Fin 3) :
    Alg_102 (G g) (P.x ∘ T) (P.x (T l))⁻¹ ∧ Alg_102 (G^[2] g) (P.x ∘ T) (DedekindValuations.field_triple_1 (P.x (T l)) c) ∧
      Alg_102 (G^[3] g) (P.x ∘ T) (DedekindValuations.field_triple_1 (P.x (T l)) c)⁻¹ := by
  let E : FinitelyIndexedField := ⟨P.K, Fin P.n, P.x ∘ T, hF.1.1⟩
  have hτ : Alg_102 g E.y (P.x (T l)) := hP.2.2.1 (T l)
  have hA := hT.alg_size_arithmetic E g _ _ hτ hτ
  have hinv : Alg_102 (G g) E.y (P.x (T l))⁻¹ := hA.2.2.2.1
  have h1 : Alg_102 (G g) E.y (1 : P.K) := by
    have h := hA.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
    rw [Int.cast_one] at h
    exact h
  have h_le_7478 : g ≤ G g := hT.le_iterate_of_growth 1 g
  have hu : Alg_102 (G^[2] g) E.y (DedekindValuations.field_triple_1 (P.x (T l)) c) := by
    have ha := (hT.alg_size_arithmetic E (G g) _ _ h1 (lifted_basis_number_field_valuation_condition.alg_111 h_le_7478 hτ)).1
    have hb := (hT.alg_size_arithmetic E (G g) _ _ h1 hinv).1
    have hc := lifted_basis_number_field_valuation_condition.alg_111 (hT.le_iterate_of_growth 2 g) hτ
    change Alg_102 (G (G g)) E.y _
    fin_cases c
    · exact hc
    · exact ha
    · exact hb
  refine ⟨hinv, hu, ?_⟩
  change Alg_102 (G (G (G g))) E.y _
  exact (hT.alg_size_arithmetic E (G^[2] g) _ _ hu hu).2.2.2.1

private theorem exists_field_triple_norm_choice {K F : Type} [Field K] [Field F] [NumberField F] (z : FieldValuedPoint K F)
    (v : FinitePlace F) {x : K} (hx : x ∈ z.A) (hxi : x⁻¹ ∈ z.A) (hx0 : x ≠ 0) :
    ∃ c : Fin 3, v (z.val (DedekindValuations.field_triple_1 x c)) = 1 ∧ field_triple x c ∈ z.A ∧
      0 < v (z.val (field_triple x c)) ∧ -log (v (z.val (field_triple x c))) ≤ 2 * log⁺ (v (z.val x)) := by
  have bounded_field_representation_one : v (z.val 1) = 1 := by rw [val_100, map_one]
  have mat_106 : 0 ≤ log⁺ (v (z.val x)) := posLog_nonneg
  have hn : v (z.val x) * v (z.val x⁻¹) = 1 := by
    rw [← map_mul, valuation_mul_inverse_eq_one z hx hxi hx0, map_one]
  rcases lt_trichotomy (v (z.val x)) 1 with h | h | h
  · refine ⟨1, ?_, z.A.one_mem, by rw [show field_triple x 1 = 1 from rfl, bounded_field_representation_one]; norm_num, ?_⟩
    · change v (z.val (1 + x)) = 1
      rw [has_value_at_add z z.A.one_mem hx, val_100]
      exact finite_place_one_add_eq_one_1 v h
    · rw [show field_triple x 1 = 1 from rfl, bounded_field_representation_one, log_one]; linarith
  · refine ⟨0, h, z.A.one_mem, by rw [show field_triple x 0 = 1 from rfl, bounded_field_representation_one]; norm_num, ?_⟩
    rw [show field_triple x 0 = 1 from rfl, bounded_field_representation_one, log_one]; linarith
  · have hpos : 0 < v (z.val x) := zero_lt_one.trans h
    have hi : v (z.val x⁻¹) = (v (z.val x))⁻¹ := eq_inv_of_mul_eq_one_right hn
    have intermediate_valuation_condition_holds_2 : v (z.val x⁻¹) < 1 := by rw [hi]; exact inv_lt_one_of_one_lt₀ h
    have hf : field_triple x 2 = -(x⁻¹ * x⁻¹) := by simp [field_triple, sq]
    have pairing_neg_left : v (z.val (field_triple x 2)) = (v (z.val x))⁻¹ * (v (z.val x))⁻¹ := by
      rw [hf, val_flip_signs z (z.A.mul_mem hxi hxi), map_neg_eq_map, lifted_basis_number_field_valuation_condition.residue_congr_mul z hxi hxi, map_mul, hi]
    refine ⟨2, ?_, by rw [hf]; exact z.A.neg_mem (z.A.mul_mem hxi hxi), by rw [pairing_neg_left]; positivity, ?_⟩
    · change v (z.val (1 + x⁻¹)) = 1
      rw [has_value_at_add z z.A.one_mem hxi, val_100]
      exact finite_place_one_add_eq_one_1 v intermediate_valuation_condition_holds_2
    · rw [pairing_neg_left, log_mul (inv_ne_zero hpos.ne') (inv_ne_zero hpos.ne'), log_inv]
      have := log_le_log_pos (x := v (z.val x))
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

private theorem admissible_multi_index_height_bound {a : ℕ} {G : ℕ → ℕ} (hT : SublatticeShiftAndTailConditions a G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hF : admissible_pair_indices a P T) (hP : height_index_condition g P T) (hD : GeometricAuxiliaryHypotheses.admissible_multi_index P T)
    {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint P.K F) (hz : point_complexity_bound (G^[3] g) (P.x ∘ T) z)
    (v : FinitePlace F) :
    ∃ u : Fin P.n → P.K, IntegralDifferentialBasis (G^[2] g) P T u ∧ (∀ l, v (z.val (u l)) = 1) ∧
      0 < v (z.val (P.der_117 u)) ∧
        -log (v (z.val (P.der_117 u))) ≤ 2 * ∑ l, log⁺ (v (z.val (P.x (T l)))) := by
  have h_le_3886 : g ≤ G^[3] g := hT.le_iterate_of_growth 3 g
  have h_le_6558 : G g ≤ G^[3] g := hT.maj_100 (i := 1) (by norm_num) le_rfl
  have h_le_6317 : G^[2] g ≤ G^[3] g := hT.maj_100 (by norm_num) le_rfl
  have h_mem_890 : ∀ l, P.x (T l) ∈ z.A := fun l => hz _ (lifted_basis_number_field_valuation_condition.alg_111 h_le_3886 (hP.2.2.1 (T l)))
  have h_mem_561 : ∀ l, (P.x (T l))⁻¹ ∈ z.A := fun l =>
    hz _ (lifted_basis_number_field_valuation_condition.alg_111 h_le_6558 (alg_of_size_selected_inverse hT hF hP l 0).1)
  choose c hc using fun l => exists_field_triple_norm_choice z v (h_mem_890 l) (h_mem_561 l) (P.x_ne (T l))
  have log_height_le_of_size_bound := fun l => alg_of_size_selected_inverse hT hF hP l (c l)
  have h_le_5357 : ∀ l, DedekindValuations.field_triple_1 (P.x (T l)) (c l) ∈ z.A := fun l =>
    hz _ (lifted_basis_number_field_valuation_condition.alg_111 h_le_6317 (log_height_le_of_size_bound l).2.1)
  have h_mem_431 : ∀ l, (DedekindValuations.field_triple_1 (P.x (T l)) (c l))⁻¹ ∈ z.A := fun l => hz _ (log_height_le_of_size_bound l).2.2
  have hu0 : ∀ l, DedekindValuations.field_triple_1 (P.x (T l)) (c l) ≠ 0 := fun l h0 => by
    have h := (hc l).1
    rw [h0, place_val_zero, map_zero] at h
    exact zero_ne_one h
  have hfA : ∀ l, field_triple (P.x (T l)) (c l) * (DedekindValuations.field_triple_1 (P.x (T l)) (c l))⁻¹ ∈ z.A :=
    fun l => z.A.mul_mem (hc l).2.1 (h_mem_431 l)
  have hnorm : v (z.val (P.der_117 fun l => DedekindValuations.field_triple_1 (P.x (T l)) (c l))) =
      ∏ l, v (z.val (field_triple (P.x (T l)) (c l))) := by
    rw [field_triple_prod_ratio hD c, has_value_at_prod z _ hfA, map_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [lifted_basis_number_field_valuation_condition.residue_congr_mul z (hc l).2.1 (h_mem_431 l), map_mul]
    have hinv : v (z.val (DedekindValuations.field_triple_1 (P.x (T l)) (c l))) *
        v (z.val (DedekindValuations.field_triple_1 (P.x (T l)) (c l))⁻¹) = 1 := by
      rw [← map_mul, valuation_mul_inverse_eq_one z (h_le_5357 l) (h_mem_431 l) (hu0 l), map_one]
    rw [(hc l).1, one_mul] at hinv
    rw [hinv, mul_one]
  have hpos : 0 < v (z.val (P.der_117 fun l => DedekindValuations.field_triple_1 (P.x (T l)) (c l))) := by
    rw [hnorm]
    exact Finset.prod_pos fun l _ => (hc l).2.2.1
  refine ⟨fun l => DedekindValuations.field_triple_1 (P.x (T l)) (c l), ⟨fun l => (log_height_le_of_size_bound l).2.1, fun h0 => ?_⟩, fun l => (hc l).1,
    hpos, ?_⟩
  · rw [h0, place_val_zero, map_zero] at hpos
    exact lt_irrefl _ hpos
  · rw [hnorm, log_prod fun l _ => ((hc l).2.2.1).ne', ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => (hc l).2.2.2

private theorem neg_log_le_of_product_lower_bound {β j B c Q : ℝ} (e : ℕ) (hB : 0 < B) (h : 1 ≤ B * (β * j ^ e))
    (hc : e * c ≤ e * log B + Q) : -log β ≤ e * (log j - c) + (e + 1) * log B + Q := by
  have hpos : 0 < B * (β * j ^ e) := zero_lt_one.trans_le h
  have hm : β * j ^ e ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have h0 := log_nonneg h
  rw [log_mul hB.ne' hm, log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  linarith

private theorem neg_log_le_of_one_le_mul_pow {β j B Q : ℝ} (e : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (h : 1 ≤ β * j ^ e) :
    -log β ≤ e * (log j - 0) + (e + 1) * log B + Q := by
  have hm : β * j ^ e ≠ 0 := (zero_lt_one.trans_le h).ne'
  have h0 := log_nonneg h
  rw [log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  have h1 : 0 ≤ ((e : ℝ) + 1) * log B := mul_nonneg (by positivity) hB
  linarith

private theorem neg_log_le_of_log_pos_bound {β j j₀ B Λ S Q : ℝ} (e L : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (degree_budget : 0 < j₀)
    (h₀ : -log j₀ ≤ 2 * S) (h : exp (L * Λ) * j₀ ≤ j) (h_loc_15676 : log⁺ β⁻¹ + 2 * e * S ≤ e * L * Λ) :
    -log β ≤ e * (log j - 0) + (e + 1) * log B + Q := by
  have hl := log_le_log (mul_pos (exp_pos _) degree_budget) h
  rw [log_mul (exp_pos _).ne' degree_budget.ne', log_exp] at hl
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h1 : (e : ℝ) * (L * Λ + log j₀) ≤ e * log j := mul_le_mul_of_nonneg_left hl he
  have h2 : (e : ℝ) * (-log j₀) ≤ e * (2 * S) := mul_le_mul_of_nonneg_left h₀ he
  have h3 : -log β ≤ log⁺ β⁻¹ := by
    rw [← log_inv]
    exact log_le_log_pos
  have h4 : 0 ≤ ((e : ℝ) + 1) * log B := mul_nonneg (by positivity) hB
  rw [sub_zero]
  nlinarith

theorem place_number_field_valuation_condition : finite_place_bound_of_valuation_growth := by
  intro hL a G G' hG hLog hR g j s N E P T e r t b hF hreg hs' F _ _ z w hz ht
  obtain ⟨hP, hD, hr, he, htS, h_le_3715, analytic_polynomial_condition_of_special_linear, height_ratio_le⟩ := hreg
  have hT := hG.1
  have h_loc_9611 : G^[j + 3] g ≤ s := (hG.iterate_le_size_add_mul (i := j + 3) (L := j + 1) (by omega) g).trans hs'
  have h_le_2134 : G^[j + 1] (G^[2] g) ≤ s := by rw [← Function.iterate_add_apply]; exact h_loc_9611
  have h3 : G^[3] g ≤ s := (hT.maj_100 (by omega) le_rfl).trans h_loc_9611
  have h1 : G g ≤ s := (hT.maj_100 (i := 1) (j := j + 3) (by omega) le_rfl).trans h_loc_9611
  have hB1 : 1 ≤ w.bound N := ((hL F).2.1 w N 1).1
  have h_loc_16784 : 0 ≤ log (w.bound N) := log_nonneg hB1
  have hS0 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hj0 : (0 : ℝ) < j + 1 := by positivity
  have hQ : 0 ≤ (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1) :=
    div_nonneg (add_nonneg posLog_nonneg (mul_nonneg (by positivity) hS0)) hj0.le
  obtain ⟨eval_det_mul_det_mem, i₀, h_ne_zero_1014, -, -, hA⟩ := hLog g s N E P T e r 1 t (fun _ => b) hF
    ⟨hP, hD, he, htS, fun _ => h_le_3715, ⟨0, analytic_polynomial_condition_of_special_linear⟩, fun O hO hc => by
      obtain ⟨u, -, hu⟩ := height_ratio_le O hO hc
      exact ⟨u, 0, hu⟩⟩ h1 F z w hz ht
  have hfin : (e : ℝ) * local_height_1 w (z.val ∘ eval_det_mul_det_mem) ≤ e * log (w.bound N) +
      (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1) →
      ∃ u, IntegralDifferentialBasis s P T u ∧ -log (w.norm (z.val b)) ≤
        e * (log (w.norm (z.val (P.der_117 u))) - local_height_1 w (z.val ∘ u)) + (e + 1) * log (w.bound N) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1) :=
    fun hc => ⟨eval_det_mul_det_mem, h_ne_zero_1014, neg_log_le_of_product_lower_bound e (zero_lt_one.trans_le hB1) hA hc⟩
  have hΛ := local_height_bounds hL w (z.val ∘ eval_det_mul_det_mem)
  cases w with
  | inl v =>
    apply hfin
    have h0 : local_height_1 (Sum.inl v : Place_1 F) (z.val ∘ eval_det_mul_det_mem) = 0 := by simp [local_height_1, Place_1.log_residue_norm]
    rw [h0, mul_zero]
    exact add_nonneg (mul_nonneg he0 h_loc_16784) hQ
  | inr v =>
    by_cases hN : Place_1.bound (.inr v) N = 1
    ·
      obtain ⟨u₀, hF₀, hU₀, hJ₀, h_loc_18033⟩ := admissible_multi_index_height_bound hT hF hP hD z
        (fun f hf => hz.tangent_finrank_eq_trdeg_of_adjoin_eq_top f (lifted_basis_number_field_valuation_condition.alg_111 h3 hf)) v
      have hg₁ : g ≤ G^[2] g := hT.le_iterate_of_growth 2 g
      have h_loc_21990 : bounded_parameter_specialization (G^[2] g) P T e t b := ⟨lifted_basis_number_field_valuation_condition.pair_bound_mono hg₁ hP, hD, hr.trans hg₁,
        he.trans hg₁, fun i => lifted_basis_number_field_valuation_condition.alg_111 hg₁ (htS i), lifted_basis_number_field_valuation_condition.alg_111 hg₁ h_le_3715, analytic_polynomial_condition_of_special_linear, height_ratio_le⟩
      obtain ⟨u', hF', hU', exists_linear_derivation_matrix⟩ := hR (G^[2] g) (j + 1) s N E P T e r t b u₀ hF h_loc_21990 hF₀ h_le_2134 F z v hz hN
        (fun i => ht i) hU₀
      have hc' : local_height_1 (Sum.inr v : Place_1 F) (z.val ∘ u') = 0 := by
        unfold local_height_1
        rw [if_neg]
        rintro ⟨i, hi⟩
        exact hi (hU' i)
      rcases exists_linear_derivation_matrix with h1 | h1
      · exact ⟨u', hF', by rw [hc']; exact neg_log_le_of_one_le_mul_pow e h_loc_16784 hQ h1⟩
      · by_cases h_loc_15676 : log⁺ (Place_1.norm (.inr v) (z.val b))⁻¹ +
            2 * e * ∑ l, log⁺ (Place_1.norm (.inr v) (z.val (P.x (T l)))) ≤
              e * ((j + 1 : ℕ) : ℝ) * Place_1.log_residue_norm (.inr v)
        · exact ⟨u', hF', by rw [hc']; exact neg_log_le_of_log_pos_bound e (j + 1) h_loc_16784 hQ hJ₀ h_loc_18033 h1 h_loc_15676⟩
        ·
          apply hfin
          have h_le_2620 : (e : ℝ) * Place_1.log_residue_norm (.inr v) ≤
              (log⁺ (Place_1.norm (.inr v) (z.val b))⁻¹ +
                2 * e * ∑ l, log⁺ (Place_1.norm (.inr v) (z.val (P.x (T l))))) / (j + 1) := by
            rw [le_div_iff₀ hj0]
            push_cast at h_loc_15676
            nlinarith
          have normalized_weight_parameter_eq := mul_le_mul_of_nonneg_left hΛ.2 he0
          rw [hN, log_one, mul_zero]
          linarith
    ·
      apply hfin
      have exh_100 := ((hL F).2.1 (.inr v) N 1).2.2.2 hN
      have normalized_weight_parameter_eq := mul_le_mul_of_nonneg_left (hΛ.2.trans exh_100) he0
      linarith

end w_arith.LogarithmicHeights_1
