import P.LogResidueNormNonneg_M89280
import P.FieldRangeLeOfRatiosGenerate_M19092
import P.ResidueMeasureTheorem_M77512

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition BasedComparisonFamily residue_measure_bound residue_measure_concentration_1 residue_measure_condition_1 residue_measure_approximation_1)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

namespace number_field_prime_condition_13

variable {𝒜 : Type}

def update_augmented_indices [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → augmented_index_sum) (t : Finset 𝒜) : 𝒜 → augmented_index_sum :=
  fun α ω => Z α ω + if α ∈ t then f (fun β => Z β ω) α else 0

theorem update_augmented_indices_empty [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → augmented_index_sum) : update_augmented_indices f Z ∅ = Z := by
  funext α ω
  simp [update_augmented_indices]

theorem update_augmented_indices_univ [Fintype 𝒜] [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → augmented_index_sum) :
    update_augmented_indices f Z Finset.univ = cont_diff_at_complex_linear_apply (fun v => v + f v) Z := by
  funext α ω
  simp [update_augmented_indices, cont_diff_at_complex_linear_apply]

theorem update_augmented_indices_of_not_mem [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (eq_zero_of_rat_mul_integral : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → augmented_index_sum) (t : Finset 𝒜) (ω : characteristic_locus) {β : 𝒜} (hβ : β ∉ s) : update_augmented_indices f Z t β ω = Z β ω := by
  simp [update_augmented_indices, eq_zero_of_rat_mul_integral _ β hβ]

theorem update_augmented_indices_insert [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (pairing_sub_left : ∀ α, DependsOn (fun v => f v α) sᶜ) (eq_zero_of_rat_mul_integral : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → augmented_index_sum) {a : 𝒜} {t : Finset 𝒜} (ha : a ∉ t) :
    update_augmented_indices f Z (insert a t) = Function.update (update_augmented_indices f Z t) a
      (fun ω => update_augmented_indices f Z t a ω + f (fun β => update_augmented_indices f Z t β ω) a) := by
  funext α ω
  have key : f (fun β => update_augmented_indices f Z t β ω) a = f (fun β => Z β ω) a :=
    pairing_sub_left a fun β hβ => update_augmented_indices_of_not_mem eq_zero_of_rat_mul_integral Z t ω hβ
  by_cases h : α = a
  · subst h
    simp only [Function.update_self]
    rw [key]
    simp [update_augmented_indices, ha]
  · simp [update_augmented_indices, h]

theorem depends_on_complement_singleton {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (pairing_sub_left : ∀ α, DependsOn (fun v => f v α) sᶜ) (eq_zero_of_rat_mul_integral : ∀ v, ∀ α ∉ s, f v α = 0) (a : 𝒜) :
    DependsOn (fun v => f v a) ({a}ᶜ : Set 𝒜) := by
  by_cases ha : a ∈ s
  · refine (pairing_sub_left a).mono fun β hβ => ?_
    rintro rfl
    exact hβ ha
  · intro v w _
    simp only [eq_zero_of_rat_mul_integral v a ha, eq_zero_of_rat_mul_integral w a ha]

theorem supported_update_preserves_dependence [Fintype 𝒜] [DecidableEq 𝒜] (hAdd : residue_measure_condition_1) {Z : 𝒜 → augmented_index_sum} {z : 𝒜 → ℝ} {x : ℝ}
    (int_109 : CharZeroCoordinateData Z z 0)
    {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (pairing_sub_left : ∀ α, DependsOn (fun v => f v α) sᶜ) (eq_zero_of_rat_mul_integral : ∀ v, ∀ α ∉ s, f v α = 0)
    (height_bound_scaled_monomial : ∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) →
      ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x))
    (t : Finset 𝒜) : CharZeroCoordinateData (update_augmented_indices f Z t) z (t.card * (2 * Real.exp (-x))) := by
  induction t using Finset.induction_on with
  | empty => simpa [update_augmented_indices_empty] using int_109
  | insert a t ha ih =>
    have h := hAdd (update_augmented_indices f Z t) z _ ih a (fun v => f v a)
      (depends_on_complement_singleton pairing_sub_left eq_zero_of_rat_mul_integral a) (Real.exp (z a - x)) fun v wed_100 => height_bound_scaled_monomial v wed_100 a
    rw [← update_augmented_indices_insert pairing_sub_left eq_zero_of_rat_mul_integral Z ha] at h
    have e : 2 * Real.exp (z a - x) / Real.exp (z a) = 2 * Real.exp (-x) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [e, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem auxiliary_product_pow_le_exp {p : ℕ} (hp : 0 < p) {residue_polynomial_1 : ℝ} (h : Real.log p ≤ residue_polynomial_1) (n : ℕ) :
    ((p ^ n : ℕ) : ℝ) ≤ Real.exp (n * residue_polynomial_1) := by
  have h1 : (p : ℝ) ≤ Real.exp residue_polynomial_1 := (Real.log_le_iff_le_exp (by exact_mod_cast hp)).1 h
  rw [Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n

theorem sum_exp_ratio_le [Fintype 𝒜] {z : 𝒜 → ℝ} {x L : ℝ} (hx : ∀ α, x ≤ z α) {q : ℕ}
    (hq : (q : ℝ) ≤ Real.exp L) :
    ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Fintype.card 𝒜 * Real.exp (L - x) := by
  have term : ∀ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Real.exp (L - x) := by
    intro α
    split_ifs
    · positivity
    · calc 2 * (q : ℝ) / Real.exp (z α) ≤ 2 * (q : ℝ) / Real.exp x :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos x)
              (Real.exp_le_exp.2 (hx α))
        _ ≤ 2 * Real.exp L / Real.exp x := by gcongr
        _ = 2 * Real.exp (L - x) := by rw [Real.exp_sub]; ring
  calc ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α))
      ≤ ∑ _α : 𝒜, 2 * Real.exp (L - x) := Finset.sum_le_sum fun α _ => term α
    _ = 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end number_field_prime_condition_13

open number_field_prime_condition_13 in
theorem number_field_prime_compatibility : number_field_prime_compatibility_1 := by
  obtain ⟨-, -, -, -, -, -, hAdd, -, -, -, -, -, -, -, h_loc_5310, h_loc_15135, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h_arg_2756⟩ := w_arith.E.residue_measure_theorem
  intro 𝒜 _ _ Z z x int_109
  refine ⟨fun {A} {n} S hx => ?_, fun s f pairing_sub_left eq_zero_of_rat_mul_integral height_bound_scaled_monomial => ?_⟩
  · intro P hP
    have hp : 0 < (P.1 : ℕ) := P.1.2.pos
    have hR := h_loc_5310 Z z 0 int_109 (fun _ => (P.1 : ℕ) ^ n) fun _ => Nat.one_le_pow _ _ hp
    have hR' : BasedComparisonFamily Z (fun _ => (P.1 : ℕ) ^ n) (2 * Fintype.card 𝒜 * Real.exp (n * S.residue_polynomial_1 - x)) := by
      unfold BasedComparisonFamily at hR ⊢
      refine hR.trans ?_
      rw [zero_add]
      exact sum_exp_ratio_le hx (auxiliary_product_pow_le_exp hp (S.hP P hP).2 n)
    exact h_loc_15135 _ Z _ int_109.1 hR'
  · obtain ⟨g, hg⟩ := h_arg_2756 Z _ z 0 _ int_109 (supported_update_preserves_dependence hAdd int_109 pairing_sub_left eq_zero_of_rat_mul_integral height_bound_scaled_monomial Finset.univ)
    refine ⟨g, ?_⟩
    rw [update_augmented_indices_univ] at hg
    unfold uniform_polynomial_criterion at hg ⊢
    refine hg.trans (le_of_eq ?_)
    rw [Finset.card_univ]
    ring

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end

section

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition
open w_arith.E (exists_computable_theta_level)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

namespace number_field_prime_condition_2

private theorem exp_div_exp_le {a b x : ℝ} (h : a + x ≤ b) :
    Real.exp a / Real.exp b ≤ Real.exp (-x) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)

private theorem measure_abs_gt_exp_eq_zero (z₁ : ℝ) :
    (exists_threshold_for_log_bound z₁).real {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = 0 := by
  rw [exists_threshold_for_log_bound, uniform_on_real_eq_div (Set.finite_Icc _ _)]
  have e :
      Set.Icc (-⌊Real.exp z₁⌋) ⌊Real.exp z₁⌋ ∩ {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]
    rintro ⟨h1, h2⟩
    have h3 : |v| ≤ ⌊Real.exp z₁⌋ := abs_le.2 ⟨h1, h2⟩
    have h4 : ((|v| : ℤ) : ℝ) ≤ (⌊Real.exp z₁⌋ : ℝ) := by exact_mod_cast h3
    rw [Int.cast_abs] at h4
    exact h4.trans (Int.floor_le _)
  rw [e, Set.ncard_empty, Nat.cast_zero, zero_div]

private theorem mul_abs_int_div_le (v : ℤ) {u : ℕ} (hu : 0 < u) :
    (u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + u := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have e := Int.mul_ediv_add_emod v u
  have tendsto_inv_pow_at_top_zero := Int.emod_nonneg v hu'.ne'
  have r1 := Int.emod_lt_of_pos v hu'
  have e' : (u : ℝ) * ((v / (u : ℤ) : ℤ) : ℝ) = v - ((v % (u : ℤ) : ℤ) : ℝ) := by
    have : ((u : ℤ) * (v / (u : ℤ)) : ℤ) = v - v % (u : ℤ) := by omega
    exact_mod_cast this
  have lie_representation_of_not_dvd : (0 : ℝ) ≤ ((v % (u : ℤ) : ℤ) : ℝ) := by exact_mod_cast tendsto_inv_pow_at_top_zero
  have h_loc_1158 : ((v % (u : ℤ) : ℤ) : ℝ) < u := by exact_mod_cast r1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), e']
  calc |(v : ℝ) - ((v % (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + |((v % (u : ℤ) : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ |(v : ℝ)| + u := by rw [abs_of_nonneg lie_representation_of_not_dvd]; linarith

theorem measure_affine_error_le_exp (z z₁ x : ℝ) {u : ℕ} (hu : 0 < u) (hx : 0 ≤ x) (h₁ : Real.log u + x ≤ z₁)
    (h₂ : z₁ + x ≤ z) :
    valuation_bound_weighted_family (((exists_threshold_for_log_bound z₁).prod (exists_threshold_for_log_bound (z - Real.log u))).map fun c => c.1 + (u : ℤ) * c.2) (exists_threshold_for_log_bound z) ≤
      8 * Real.exp (-x) := by
  set p := exists_threshold_for_log_bound (z - Real.log u)
  set q := exists_threshold_for_log_bound z₁ with hq
  have hu1 : 1 ≤ u := hu
  have h_mem_55 : (0 : ℝ) < u := by exact_mod_cast hu
  have hres := is_probability_measure_of_one_le (u := u) (by exact_mod_cast hu1)
  set sh : ℤ × ℤ → ℤ × ℤ := fun c => (c.1 + c.2 / (u : ℤ), c.2) with h_loc_20222
  set pow_100 : ℤ × ℤ → ℤ × ℤ := fun c => (c.1, c.2 % (u : ℤ)) with hrd
  set valuation_det_le_of_span : ℤ × ℤ → ℤ := fun c => (u : ℤ) * c.1 + c.2 with hcb
  have hcomp : ((fun c : ℤ × ℤ => c.1 + (u : ℤ) * c.2) ∘ Prod.swap) = valuation_det_le_of_span ∘ pow_100 ∘ sh := by
    funext c
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, hcb, hrd, h_loc_20222]
    have := Int.mul_ediv_add_emod c.2 u
    linear_combination (-1 : ℤ) * this
  have hswap :
      (q.prod p).map (fun c => c.1 + (u : ℤ) * c.2) = ((p.prod q).map (pow_100 ∘ sh)).map valuation_det_le_of_span := by
    rw [← Measure.prod_swap, Measure.map_map Measurable.of_discrete measurable_swap, hcomp,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hu_le : (u : ℝ) ≤ Real.exp z₁ := by
    rw [← Real.exp_log h_mem_55]
    exact Real.exp_le_exp.2 (by linarith)
  have number_field_polynomial_4 : Real.exp z₁ / Real.exp z ≤ Real.exp (-x) := exp_div_exp_le h₂
  have double_block_equiv_1 : (u : ℝ) / Real.exp z₁ ≤ Real.exp (-x) := by
    rw [← Real.exp_log h_mem_55]
    exact exp_div_exp_le h₁
  have specialize_rename_eq_aeval : (u : ℝ) / Real.exp z ≤ Real.exp (-x) :=
    (div_le_div_of_nonneg_right hu_le (Real.exp_pos z).le).trans number_field_polynomial_4
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (z - Real.log u) = Real.exp z / u := by
    rw [Real.exp_sub, Real.exp_log h_mem_55]
  have hA : valuation_bound_weighted_family ((p.prod q).map sh) (p.prod q) ≤ 4 * Real.exp (-x) := by
    have h := probability_comparison_bound p p q (fun v y => y + v / (u : ℤ)) {v : ℤ | Real.exp z₁ < |(v : ℝ)|}
      (ε := 4 * Real.exp (-x)) (by positivity) fun v wed_100 => ?_
    · rw [hq, measure_abs_gt_exp_eq_zero, add_zero] at h
      exact h
    · simp only [Set.mem_ofPred_eq, not_lt] at wed_100
      refine (translation_distance_le_exp_ratio _ _).trans ?_
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, div_div_eq_mul_div, mul_assoc, mul_comm (|_|) (u : ℝ)]
      have hm := mul_abs_int_div_le v hu
      calc 2 * ((u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)|) / Real.exp z ≤
            2 * (Real.exp z₁ + Real.exp z₁) / Real.exp z := by
            gcongr
            linarith
        _ = 4 * (Real.exp z₁ / Real.exp z) := by ring
        _ ≤ 4 * Real.exp (-x) := by gcongr
  have h_loc_20378 : (p.prod q).map pow_100 = p.prod (q.map fun y => y % (u : ℤ)) := by
    have e := Measure.map_prod_map p q measurable_id
      (Measurable.of_discrete (f := fun y : ℤ => y % (u : ℤ)))
    rw [Measure.map_id] at e
    rw [e]
    rfl
  have hB :
      valuation_bound_weighted_family ((p.prod q).map (pow_100 ∘ sh)) (p.prod (q.map fun y => y % (u : ℤ))) ≤ 4 * Real.exp (-x) := by
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ← h_loc_20378]
    exact (weight_distance_map_le _ _ pow_100).trans hA
  have := probability_integer_pair_measure z hu1
  have hC : valuation_bound_weighted_family (p.prod (q.map fun y => y % (u : ℤ))) (integer_pair_measure z u) ≤ 2 * Real.exp (-x) := by
    refine (measure_distance_prod_le _ _ _ _).trans ?_
    rw [weighted_family_self, zero_add]
    refine (residue_measure_error_le z₁ hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  have hD : valuation_bound_weighted_family ((integer_pair_measure z u).map valuation_det_le_of_span) (exists_threshold_for_log_bound z) ≤ 2 * Real.exp (-x) := by
    refine (mapped_measure_error_le z hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  rw [hswap]
  have hBC := (weight_distance_map_le _ _ valuation_det_le_of_span).trans ((valuation_bound_triangle _ _ _).trans (add_le_add hB hC))
  have := valuation_bound_triangle (((p.prod q).map (pow_100 ∘ sh)).map valuation_det_le_of_span) ((integer_pair_measure z u).map valuation_det_le_of_span) (exists_threshold_for_log_bound z)
  linarith

theorem map_pi_eq_pi_prod {𝒜 : Type} [Fintype 𝒜] (z z₁ : 𝒜 → ℝ) (u : ℕ) :
    (Measure.pi fun i => exists_threshold_for_log_bound (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
        (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) =
      Measure.pi fun α => ((exists_threshold_for_log_bound (z₁ α)).prod (exists_threshold_for_log_bound (z α - Real.log u))).map
        fun c => c.1 + (u : ℤ) * c.2 := by
  have e1 : (Measure.pi fun i => exists_threshold_for_log_bound (Sum.elim z₁ (fun α => z α - Real.log u) i)) =
      ((Measure.pi fun α => exists_threshold_for_log_bound (z₁ α)).prod
        (Measure.pi fun α => exists_threshold_for_log_bound (z α - Real.log u))).map fun c => Sum.elim c.1 c.2 := by
    rw [valuation_extension_hypothesis_4.map_prod_pi_sum]
    congr 1
    funext i
    cases i <;> rfl
  have e2 := (measurePreserving_arrowProdEquivProdArrow ℤ ℤ 𝒜 (fun α => exists_threshold_for_log_bound (z₁ α))
    (fun α => exists_threshold_for_log_bound (z α - Real.log u))).map_eq
  have spe_100 := Measure.pi_map_pi (μ := fun α => (exists_threshold_for_log_bound (z₁ α)).prod (exists_threshold_for_log_bound (z α - Real.log u)))
    (f := fun _ (c : ℤ × ℤ) => c.1 + (u : ℤ) * c.2) fun _ => Measurable.of_discrete.aemeasurable
  rw [e1, ← e2, Measure.map_map Measurable.of_discrete (MeasurableEquiv.measurable _),
    Measure.map_map Measurable.of_discrete
      (Measurable.of_discrete.comp (MeasurableEquiv.measurable _)), ← spe_100]
  rfl

end number_field_prime_condition_2

open number_field_prime_condition_2 in
theorem initial_condition_holds : initial_number_field_prime_condition := by
  intro 𝒜 _ _ Z z z₁ u x hu hx hc hz
  have : IsProbabilityMeasure (exists_computable_theta_level Z) := by
    unfold exists_computable_theta_level
    infer_instance
  refine ⟨fun α => ((hc.1 (.inl α)).exi_114 (hc.1 (.inr α))).comp fun c => c.1 + (u : ℤ) * c.2, ?_⟩
  have h_loc_11455 : exists_computable_theta_level (cont_diff_at_complex_linear_apply (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) Z) =
      (exists_computable_theta_level Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α) := by
    unfold exists_computable_theta_level
    rw [Measure.map_map Measurable.of_discrete (measurable_of_locally_constant_coords hc.1)]
    rfl
  have h0 := (weight_distance_map_le _ _ fun (v : 𝒜 ⊕ 𝒜 → ℤ) α => v (.inl α) + (u : ℤ) * v (.inr α)).trans hc.2
  have h1 := (product_measure_bound_le_sum _ (fun α => exists_threshold_for_log_bound (z α))).trans
    (Finset.sum_le_sum fun α _ => measure_affine_error_le_exp (z α) (z₁ α) x hu hx (hz α).1 (hz α).2)
  rw [← map_pi_eq_pi_prod] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [h_loc_11455]
  have h2 := valuation_bound_triangle ((exists_computable_theta_level Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α))
    ((Measure.pi fun i => exists_threshold_for_log_bound (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
      fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) (Measure.pi fun α => exists_threshold_for_log_bound (z α))
  have h3 : (0 : ℝ) ≤ Fintype.card 𝒜 * Real.exp (-x) := by positivity
  nlinarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum modular_observable_condition)

namespace weighted_subobject_bound

variable {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n)

theorem reciprocal_integral_bound_nonneg : 0 ≤ S.scaled_observable_preserves_invariant_tensors := by
  have := S.exists_bihomogeneous_coordinates.nonneg
  unfold SubobjectIntervalQuotient.scaled_observable_preserves_invariant_tensors
  positivity

theorem weighted_estimate_zero_1 {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {P : A.IntegralFieldRealization}
    (hP : P ∈ S.W) (Z : 𝒜 → augmented_index_sum) {w : σ → 𝒜 → A.Pol_101} (hw : projective_direction_relation P w) (p : ℝ) :
    S.weighted_realization_estimate P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : S.field_range_le_of_ratios_generate w 0 P E = 0 := by
    have h := (S.cont P hP).exists_nonsingular_derivative_matrix.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
    rw [zero_smul, zero_smul'] at h
    exact h
  have h_loc_10644 : A.map_105 P 0 = 0 := by
    have h := A.map_to_residue_field_smul_2 P 0 0
    rwa [zero_smul', zero_smul'] at h
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings, h_loc_10644, dist_self]

end weighted_subobject_bound

open weighted_subobject_bound in
theorem local_condition_holds : weighted_subobject_bound_of_height_transfer := by
  intro h_loc_21951 h_loc_8922 _ h_le_3460 A n S 𝒜 σ _ _ _ _ ι _ Z w a y R D e p m hy hR hD hlo_168
  classical
  have hK := h_loc_21951 S
  have h_loc_5629 : ∀ i, 0 ≤ D i + S.scaled_observable_preserves_invariant_tensors := fun i =>
    add_nonneg ((A.degree_nonneg_of_rank_zero (hy i).1).trans (hy i).2.2) (reciprocal_integral_bound_nonneg S)
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, (D i + S.scaled_observable_preserves_invariant_tensors) ≤ S.auxiliary_matrix_minor := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => h_loc_5629 i).trans hD
  have key : ∀ s : Finset ι, ∃ x, A.ProbabilityAction (s.card * R) (∑ i ∈ s, (D i + S.scaled_observable_preserves_invariant_tensors)) x ∧
      S.hol_101 (m + s.card * S.prime_density_constant) fun P => (projective_direction_relation P w ∧ ∀ i, S.weighted_realization_estimate P Z w (a i) (y i) (e i) p) ∧
        S.weighted_realization_estimate P Z w (∑ i ∈ s, a i) x (∑ i ∈ s, (e i + S.trdeg_of_independent_coordinate_polynomials)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ⟨MaskedCoefficientBounds.type_a_weight_parity_condition.exists_bounded_local_ideal_expansion, by simpa using weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion, by simp [A.degree_zero_1]⟩, ?_⟩
      refine hK.mono hlo_168 (by simp) fun P hP hq => ⟨hq, ?_⟩
      simpa using weighted_estimate_zero_1 S hP Z hq.1 p
    | @insert j s hj ih =>
      obtain ⟨x, ⟨fx, lx, has_deriv_at_linear_exp_action⟩, hx⟩ := ih
      have hcard : s.card * R ≤ S.ThetaAdditionLaw :=
        (Nat.mul_le_mul_right R (Finset.card_le_univ s)).trans hR
      have h_loc_11201 : S.wit_100 x := ⟨fx, lx.mono hcard, has_deriv_at_linear_exp_action.trans (hsub s)⟩
      have bounded_field_representation_one : R ≤ S.ThetaAdditionLaw :=
        (Nat.le_mul_of_pos_left R (Fintype.card_pos_iff.2 ⟨j⟩)).trans hR
      have h_loc_1183 : S.wit_100 (y j) := ⟨(hy j).1, (hy j).2.1.mono bounded_field_representation_one,
        (hy j).2.2.trans ((le_add_of_nonneg_right (reciprocal_integral_bound_nonneg S)).trans
          ((Finset.single_le_sum (fun i _ => h_loc_5629 i) (Finset.mem_univ j)).trans (hsub _)))⟩
      obtain ⟨h_arg_4972, -, trace_bound_of_entry_bounds⟩ := h_loc_8922 S x (y j) h_loc_11201 h_loc_1183
      refine ⟨x ⊞₂ y j, ⟨fx.box (hy j).1, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
        exact lx.box (hy j).2.1
      · rw [Finset.sum_insert hj]
        linarith [(hy j).2.2]
      · refine hK.mono (hK.and hx trace_bound_of_entry_bounds) ?_ fun P hP hq => ⟨hq.1.1, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        have h := (h_le_3460 S P Z w _ x _ p hP hq.1.2).box (a j) (y j) (e j) S.trdeg_of_independent_coordinate_polynomials (hq.1.1.2 j) hq.2.2.1
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j)]
        convert h using 1
        ring
  obtain ⟨x, hx, hrep⟩ := key Finset.univ
  rw [Finset.card_univ] at hx hrep
  exact ⟨x, hx, hK.mono hrep le_rfl fun _ _ hq => hq.2⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm

private theorem height_sub_int_le (hF : log_residue_norm_and_arithmetic_bounds) {F : Type} [Field F] [NumberField F]
    (s : 𝓞 F) {N : ℤ} {H : ℕ} (hN : |N| ≤ H) : lie_hom_of_commutator (s - (N : 𝓞 F)) ≤ lie_hom_of_commutator s + H + 1 := by
  obtain ⟨-, -, -, -, hneg, -, hint, -⟩ := hF (N : 𝓞 F) s
  obtain ⟨-, -, -, log_height_add_le_of_finrank_le, -⟩ := hF s (-(N : 𝓞 F))
  have h_loc_19003 : |(N : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hN
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (H : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp (H : ℝ)]
  have hN' := hint N H (Nat.cast_nonneg H) (h_loc_19003.trans parabolic_lie_automorphism_exp_of_nilpotent_ad)
  rw [sub_eq_add_neg]
  linarith

private theorem int_eq_of_bounded_cast_eq {p H : ℕ} {a b : ℤ} (hp : 2 * H < p) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨evr_100, blm_100⟩ := abs_le.1 hb
  have hlt : |b - a| < (p : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm

theorem number_field_residue_bound : global_condition := by
  intro hM hF A n S k R H N z C s X T hs hH hX hT
  have L := hM S
  obtain ⟨f, g, hfg, hg, h_loc_10644⟩ := S.exists_bihomogeneous_coordinates.has_100.red C
  have h_loc_23798 : (0 : ℝ) ≤ 2 * (k * R) := by positivity
  have hg' : prime_weight_threshold_condition g (2 * (k * R) * X) :=
    ⟨hg.1, fun t => (hg.2 t).trans (mul_le_mul_of_nonneg_left hX h_loc_23798)⟩
  have m1 := L.small_outside_exception hfg hg' S.inv_sq_pos
  have exh_100 : ∀ v, log_residue_norm (s - (N v : A.Pol_101)) ≤ T := fun v =>
    (hF (s - (N v : A.Pol_101)) 0).2.1.trans ((height_sub_int_le hF s (C.le v)).trans hT)
  have dot_product_singleton_words := L.all Finset.univ (2 * T) (fun v P => IsUnit (P.2 (s - (N v : A.Pol_101))))
    fun v _ => L.unit _ T (sub_ne_zero.2 (hs v)) (exh_100 v)
  have ad_cube_apply_eq_ad_apply : S.hol_101 0 fun P : A.IntegralFieldRealization => Function.Injective fun v => (N v : ZMod P.1) :=
    L.of_forall fun P hP v w e =>
      C.inj (int_eq_of_bounded_cast_eq (hH.trans_le (S.hP P hP).1) (C.le v) (C.le w) e)
  refine L.mono (L.and (L.and ad_cube_apply_eq_ad_apply dot_product_singleton_words) m1) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  · rintro P hP ⟨⟨hinj, hunit⟩, hfP⟩
    have hu : ∀ v, IsUnit (P.2 s - (N v : witt_vector_ring P.1)) := fun v => by
      simpa only [map_sub, map_intCast] using hunit v (Finset.mem_univ v)
    refine ⟨hinj, hu, Real.le_sqrt_of_sq_le ?_⟩
    calc _ ≤ 4 * (k * R) * f P := h_loc_10644 P s (hH.trans_le (S.hP P hP).1) hu
      _ ≤ 4 * (k * R) * S.η := mul_le_mul_of_nonneg_left hfP (by positivity)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end
