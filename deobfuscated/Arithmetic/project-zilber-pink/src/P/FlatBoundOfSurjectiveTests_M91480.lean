module
public import P.FinitePolynomialSystemEstimate_M61676
import P.MemBoxOfWeightGap_M66599

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace Ari_102.number_field_zeta_condition.FiniteMeasureSpaces

section projective_valuation_matrix_condition
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]

omit [DiscreteMeasurableSpace β] in
private theorem is_probability_measure_map (p : Measure α) [IsProbabilityMeasure p] (f : α → β) :
    IsProbabilityMeasure (p.map f) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

theorem measure_error_comp {p : Measure α} {q : Measure β} {r : Measure γ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] {f : α → β} {g : β → γ} {ε ε' : ℝ}
    (h : valuation_bound_weighted_family (p.map f) q ≤ ε) (h' : valuation_bound_weighted_family (q.map g) r ≤ ε') : valuation_bound_weighted_family (p.map fun x => g (f x)) r ≤ ε + ε' := by
  have := is_probability_measure_map p f
  have := is_probability_measure_map q g
  have := is_probability_measure_map (p.map f) g
  rw [show p.map (fun x => g (f x)) = (p.map f).map g from
    (Measure.map_map Measurable.of_discrete Measurable.of_discrete).symm]
  exact (valuation_bound_triangle _ (q.map g) _).trans (add_le_add ((weight_distance_map_le _ _ g).trans h) h')

theorem uniform_on_map_injective {A : Set α} (hA : A.Finite) {f : α → β} (hf : Set.InjOn f A) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply Measurable.of_discrete hS, uniform_on_real_eq_div hA,
    uniform_on_real_eq_div (hA.image f), ← Set.image_inter_preimage,
    (hf.mono Set.inter_subset_left).ncard_image, hf.ncard_image]

variable [Countable α] [Countable β] [Countable γ]

omit [Countable γ] in
theorem weighted_bound_prod_left_le (p : Measure α) (p' : Measure γ) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : α → γ) :
    valuation_bound_weighted_family ((p.prod q).map (Prod.map f id)) (p'.prod q) ≤ valuation_bound_weighted_family (p.map f) p' := by
  have := is_probability_measure_map p f
  rw [← Measure.map_prod_map p q Measurable.of_discrete measurable_id, Measure.map_id]
  exact (measure_distance_prod_le _ _ _ _).trans_eq (by rw [weighted_family_self, add_zero])

theorem weighted_bound_prod_right_le (p : Measure α) (q : Measure β) (q' : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure q'] (f : β → γ) :
    valuation_bound_weighted_family ((p.prod q).map (Prod.map id f)) (p.prod q') ≤ valuation_bound_weighted_family (q.map f) q' := by
  have := is_probability_measure_map q f
  rw [← Measure.map_prod_map p q measurable_id Measurable.of_discrete, Measure.map_id]
  exact (measure_distance_prod_le _ _ _ _).trans_eq (by rw [weighted_family_self, zero_add])

theorem prod_map_swap_last (p : Measure α) (q : Measure β) (r : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] :
    (p.prod (q.prod r)).map (fun v => ((v.1, v.2.2), v.2.1)) = (p.prod r).prod q := by
  refine Measure.ext_of_singleton fun ⟨⟨a, c⟩, b⟩ => ?_
  have e : (fun v : α × β × γ => ((v.1, v.2.2), v.2.1)) ⁻¹' {((a, c), b)} = {a} ×ˢ ({b} ×ˢ {c}) := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.mk.injEq]
    tauto
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), e, Measure.prod_prod,
    Measure.prod_prod, ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
    Measure.prod_prod, Measure.prod_prod]
  ring
end projective_valuation_matrix_condition

private theorem abs_int_div_le_exp_add_one {y : ℝ} {a c : ℕ} (hc : 1 ≤ c) {v : ℤ} (wed_100 : |(v : ℝ)| ≤ Real.exp y) :
    |((a * v / c : ℤ) : ℝ)| ≤ a * Real.exp y / c + 1 := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h₁ : (((a * v / c : ℤ)) : ℝ) * c ≤ a * v := by exact_mod_cast Int.ediv_mul_le _ (by omega)
  have h₂ : (a * v : ℝ) < (((a * v / c : ℤ)) + 1) * c := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self _ (by omega)
  have h₃ := abs_le.mp wed_100
  have h₄ : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h₅ := mul_le_mul_of_nonneg_left h₃.1 h₄
  have h₆ := mul_le_mul_of_nonneg_left h₃.2 h₄
  have key : |((a * v / c : ℤ) : ℝ) * c| ≤ a * Real.exp y + c := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [div_add_one hc'.ne', le_div_iff₀ hc']
  rwa [abs_mul, abs_of_pos hc'] at key

theorem map_affine_mod_measure {Q a : ℤ} (hQ : 1 ≤ Q) (ha : IsCoprime Q a) (m : ℤ) :
    (integer_measure Q).map (fun r => (a * r + m) % Q) = integer_measure Q := by
  have hinj : Set.InjOn (fun r => (a * r + m) % Q) (Set.Ico 0 Q) := by
    intro r hr s hs h
    have h₁ : Q ∣ a * (s - r) := by
      have := Int.ModEq.dvd (h : Int.ModEq Q (a * r + m) (a * s + m))
      rwa [show a * s + m - (a * r + m) = a * (s - r) by ring] at this
    have h₂ : r % Q = s % Q := Int.modEq_iff_dvd.mpr (ha.dvd_of_dvd_mul_left h₁)
    rwa [Int.emod_eq_of_lt hr.1 hr.2, Int.emod_eq_of_lt hs.1 hs.2] at h₂
  have hmaps : Set.MapsTo (fun r => (a * r + m) % Q) (Set.Ico 0 Q) (Set.Ico 0 Q) :=
    fun r _ => ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  show (uniformOn (Set.Ico 0 Q)).map _ = uniformOn (Set.Ico 0 Q)
  rw [uniform_on_map_injective (Set.finite_Ico 0 Q) hinj,
    (((Set.finite_Ico 0 Q).injOn_iff_bijOn_of_mapsTo hmaps).mp hinj).image_eq]

theorem mod_reflection_discrepancy_le (p : Measure ℤ) [IsProbabilityMeasure p] {Q : ℤ} (hQ : 1 ≤ Q) (m : ℤ) :
    valuation_bound_weighted_family (p.map fun x => (m - x) % Q) (integer_measure Q) ≤ valuation_bound_weighted_family (p.map fun x => x % Q) (integer_measure Q) := by
  have := is_probability_measure_of_one_le hQ
  have := is_probability_measure_map p fun x => x % Q
  have e : p.map (fun x => (m - x) % Q) = (p.map fun x => x % Q).map fun r => (-1 * r + m) % Q := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1
    funext x
    rw [Function.comp_apply, show -1 * (x % Q) + m = m - x + Q * (x / Q) by
      linarith [Int.mul_ediv_add_emod x Q], Int.add_mul_emod_self_left]
  rw [e]
  conv_lhs => rw [← map_affine_mod_measure hQ isCoprime_one_right.neg_right m]
  exact weight_distance_map_le _ _ _

theorem mod_shear_discrepancy_le (p q : Measure ℤ) [IsProbabilityMeasure p] [IsProbabilityMeasure q] {Q Q' : ℤ} (hQ : 1 ≤ Q)
    (hQ' : 1 ≤ Q') (g : ℤ → ℤ) :
    valuation_bound_weighted_family ((p.prod q).map fun v => (v.1 % Q, (g v.1 - v.2) % Q')) ((integer_measure Q).prod (integer_measure Q')) ≤
      valuation_bound_weighted_family (p.map fun x => x % Q) (integer_measure Q) + valuation_bound_weighted_family (q.map fun x => x % Q') (integer_measure Q') := by
  have := is_probability_measure_of_one_le hQ
  have := is_probability_measure_of_one_le hQ'
  set H : ℤ × ℤ → ℤ × ℤ := fun w => (w.2 % Q, w.1)
  have := is_probability_measure_map (q.prod p) fun c => ((g c.2 - c.1) % Q', c.2)
  have := is_probability_measure_map ((q.prod p).map fun c => ((g c.2 - c.1) % Q', c.2)) H
  have := is_probability_measure_map ((integer_measure Q').prod p) H
  have hS := probability_comparison_bound q (integer_measure Q') p (fun L t => (g L - t) % Q') ∅ (measure_weight_nonneg_1 _ _)
    fun L _ => mod_reflection_discrepancy_le q hQ' (g L)
  rw [measureReal_empty, add_zero] at hS
  have e₁ : (p.prod q).map (fun v => (v.1 % Q, (g v.1 - v.2) % Q')) =
      ((q.prod p).map fun c => ((g c.2 - c.1) % Q', c.2)).map H := by
    rw [← Measure.prod_swap (μ := p) (ν := q), Measure.map_map Measurable.of_discrete
      Measurable.of_discrete, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have e₂ : ((integer_measure Q').prod p).map H = (p.prod (integer_measure Q')).map (Prod.map (· % Q) id) := by
    rw [← Measure.prod_swap (μ := p) (ν := integer_measure Q'), Measure.map_map Measurable.of_discrete
      Measurable.of_discrete]
    rfl
  have h₁ := (weight_distance_map_le _ _ H).trans hS
  have h₂ := weighted_bound_prod_left_le p (integer_measure Q) (integer_measure Q') (· % Q)
  rw [← e₂] at h₂
  rw [e₁]
  linarith [valuation_bound_triangle (((q.prod p).map fun c => ((g c.2 - c.1) % Q', c.2)).map H)
    (((integer_measure Q').prod p).map H) ((integer_measure Q).prod (integer_measure Q'))]

theorem affine_measure_comparison (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    valuation_bound_weighted_family (((exists_threshold_for_log_bound x).prod (exists_threshold_for_log_bound y)).map fun v => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ)))
      ((exists_threshold_for_log_bound (x + Real.log c)).prod (exists_threshold_for_log_bound (y - Real.log c))) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have hc₀ : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have := is_probability_measure_of_one_le hc₀
  have := probability_integer_pair_measure y hc
  set P := (exists_threshold_for_log_bound x).prod (exists_threshold_for_log_bound y)
  set s : ℤ × ℤ → ℤ × ℤ := fun v => (v.1 + a * v.2 / c, v.2) with hs
  have h₁ : valuation_bound_weighted_family (P.map s) P ≤ 2 * (a * Real.exp y / c + 1) / Real.exp x := by
    have := probability_comparison_bound (exists_threshold_for_log_bound x) (exists_threshold_for_log_bound x) (exists_threshold_for_log_bound y) (fun v t => t + a * v / c)
      {v | Real.exp y < |(v : ℝ)|} (ε := 2 * (a * Real.exp y / c + 1) / Real.exp x) (by positivity)
      fun v wed_100 => (translation_distance_le_exp_ratio x _).trans (by gcongr; exact abs_int_div_le_exp_add_one hc (not_lt.mp wed_100))
    rwa [measureReal_def, valuation_extension_hypothesis_4.tail_mass_eq_zero, ENNReal.toReal_zero, add_zero] at this
  set G : ℤ × ℤ → ℤ × ℤ := fun w => (c * w.1 + a * w.2 % c, w.2 / c) with hG
  have h_le_3485 : (fun v : ℤ × ℤ => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ))) = G ∘ s := by
    funext v
    have := Int.mul_ediv_add_emod ((a : ℤ) * v.2) c
    simp only [hG, hs, Function.comp, Prod.mk.injEq, and_true]
    linarith
  set H : ℤ × (ℤ × ℤ) → ℤ × ℤ := fun w => (c * w.1 + a * w.2.2 % c, w.2.1) with hH
  have hGH :
      P.map G = ((exists_threshold_for_log_bound x).prod ((exists_threshold_for_log_bound y).map fun t => (t / (c : ℤ), t % (c : ℤ)))).map H := by
    conv_rhs => rw [← Measure.map_id (μ := exists_threshold_for_log_bound x)]
    rw [Measure.map_prod_map _ _ measurable_id Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1
    funext w
    simp only [hG, hH, Function.comp, Prod.map, id, Prod.mk.injEq, and_true]
    rw [Int.mul_emod, Int.mul_emod (a : ℤ) (w.2 % c), Int.emod_emod]
  set M := (exists_threshold_for_log_bound x).prod (integer_pair_measure y c)
  have h₂ : valuation_bound_weighted_family (P.map G) (M.map H) ≤ 2 * c / Real.exp y := by
    rw [hGH]
    refine ((weight_distance_map_le _ _ _).trans (measure_distance_prod_le _ _ _ _)).trans ?_
    rw [weighted_family_self, zero_add]
    exact quotient_remainder_measure_bound y hc
  have h_le_5751 : M.map H = (((exists_threshold_for_log_bound x).prod (integer_measure c)).map fun w => (c : ℤ) * w.1 + w.2).prod
      (exists_threshold_for_log_bound (y - Real.log c)) := by
    have h_le_562 : ((exists_threshold_for_log_bound x).prod (integer_measure c)).map (fun w => (c : ℤ) * w.1 + a * w.2 % c) =
        ((exists_threshold_for_log_bound x).prod (integer_measure c)).map fun w => (c : ℤ) * w.1 + w.2 := by
      conv_rhs => rw [← map_affine_mod_measure hc₀ (Nat.isCoprime_iff_coprime.mpr hac.symm) 0,
        ← Measure.map_id (μ := exists_threshold_for_log_bound x)]
      rw [Measure.map_prod_map _ _ measurable_id Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      funext w
      simp
    rw [← h_le_562, ← Measure.map_id (μ := exists_threshold_for_log_bound (y - Real.log c)),
      Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, ← prod_map_swap_last,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have h₃ : valuation_bound_weighted_family (M.map H) ((exists_threshold_for_log_bound (x + Real.log c)).prod (exists_threshold_for_log_bound (y - Real.log c))) ≤
      2 * c / Real.exp (x + Real.log c) := by
    rw [h_le_5751]
    refine (measure_distance_prod_le _ _ _ _).trans ?_
    rw [weighted_family_self, add_zero]
    have := mapped_measure_error_le (x + Real.log c) hc
    rwa [show integer_pair_measure (x + Real.log c) c = (exists_threshold_for_log_bound (x + Real.log c - Real.log c)).prod (integer_measure c)
      from rfl, add_sub_cancel_right] at this
  rw [h_le_3485, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  set T := (exists_threshold_for_log_bound (x + Real.log c)).prod (exists_threshold_for_log_bound (y - Real.log c))
  linarith [valuation_bound_triangle ((P.map s).map G) (P.map G) T, valuation_bound_triangle (P.map G) (M.map H) T,
    (weight_distance_map_le _ _ G).trans h₁]

theorem exponential_threshold_estimate (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    valuation_bound_weighted_family (((exists_threshold_for_log_bound x).prod (exists_threshold_for_log_bound y)).map fun v => (c : ℤ) * v.1 + a * v.2) (exists_threshold_for_log_bound (x + Real.log c)) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  refine le_trans (le_of_eq ?_) ((weight_distance_map_le _ _ Prod.fst).trans (affine_measure_comparison x y hc hac))
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete, Measure.map_fst_prod,
    measure_univ, one_smul]
  rfl

theorem residue_pair_measure_bound (x y : ℝ) {u : ℕ} (hu : 1 ≤ u) {Q Q' : ℤ} (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q') :
    valuation_bound_weighted_family (((exists_threshold_for_log_bound x).prod (exists_threshold_for_log_bound y)).map fun v => ((u * v.1 + v.2) % Q, v.1 % Q')) ((integer_measure Q).prod (integer_measure Q')) ≤
      (2 * ((1 : ℕ) * Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 * u / Real.exp (x + Real.log u)) +
        (valuation_bound_weighted_family ((exists_threshold_for_log_bound (x + Real.log u)).map fun t => t % Q) (integer_measure Q) +
          valuation_bound_weighted_family ((exists_threshold_for_log_bound (y - Real.log u)).map fun t => t % Q') (integer_measure Q')) := by
  have := is_probability_measure_of_one_le hQ
  have := is_probability_measure_of_one_le hQ'
  have h_mem_1062 : (u : ℤ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  set F : ℤ × ℤ → ℤ × ℤ := fun v => ((u : ℤ) * v.1 + ((1 : ℕ) : ℤ) * v.2, v.2 / (u : ℤ))
  set R : ℤ × ℤ → ℤ × ℤ := fun w => (w.1 % Q, (w.1 / (u : ℤ) - w.2) % Q')
  have h_loc_21359 : (fun v : ℤ × ℤ => ((u * v.1 + v.2) % Q, v.1 % Q')) = R ∘ F := by
    funext v
    simp only [R, F, Function.comp, Nat.cast_one, one_mul, Prod.mk.injEq, true_and]
    rw [add_comm, Int.add_mul_ediv_left _ _ h_mem_1062]
    ring_nf
  rw [h_loc_21359, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  exact (valuation_bound_triangle _ (((exists_threshold_for_log_bound (x + Real.log u)).prod (exists_threshold_for_log_bound (y - Real.log u))).map R) _).trans
    (add_le_add ((weight_distance_map_le _ _ _).trans (affine_measure_comparison x y hu (Nat.coprime_one_left u)))
      (mod_shear_discrepancy_le _ _ hQ hQ' fun L => L / (u : ℤ)))

section PoleBoundData
variable {κ τ : Type} [Fintype κ] [Fintype τ]

def flat_bound_of_surjective_tests (c : (κ → ℤ × ℤ) × (τ → ℤ)) : κ ⊕ κ ⊕ τ → ℤ :=
  Sum.elim (fun k => (c.1 k).1) (Sum.elim (fun k => (c.1 k).2) c.2)

theorem prod_pi_measure_reindex (μ : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] :
    ((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      flat_bound_of_surjective_tests = Measure.pi μ := by
  refine (Measure.pi_eq fun s _ => ?_).symm
  have hpre : flat_bound_of_surjective_tests ⁻¹' Set.univ.pi s = (Set.univ.pi fun k => s (.inl k) ×ˢ s (.inr (.inl k))) ×ˢ
      Set.univ.pi fun β => s (.inr (.inr β)) := by
    ext c
    simp [flat_bound_of_surjective_tests, Sum.forall, forall_and, and_assoc]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Measure.prod_prod, Finset.prod_mul_distrib, mul_assoc]

theorem product_measure_pushforward (μ ν : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] [∀ s, IsProbabilityMeasure (ν s)]
    (φ : κ → ℤ × ℤ → ℤ × ℤ) (ψ : τ → ℤ → ℤ) :
    valuation_bound_weighted_family ((Measure.pi μ).map fun v =>
             flat_bound_of_surjective_tests (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) (Measure.pi ν) ≤
      ∑ k, valuation_bound_weighted_family (((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)) ((ν (.inl k)).prod (ν (.inr (.inl k)))) +
        ∑ β, valuation_bound_weighted_family ((μ (.inr (.inr β))).map (ψ β)) (ν (.inr (.inr β))) := by
  have e : (Measure.pi μ).map (fun v =>
        flat_bound_of_surjective_tests (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) =
      ((Measure.pi fun k => ((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)).prod
        (Measure.pi fun β => (μ (.inr (.inr β))).map (ψ β))).map flat_bound_of_surjective_tests := by
    rw [← Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
      ← Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
      Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete, ← prod_pi_measure_reindex μ,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  rw [e, ← prod_pi_measure_reindex ν]
  exact (weight_distance_map_le _ _ _).trans ((measure_distance_prod_le _ _ _ _).trans
    (add_le_add (product_measure_bound_le_sum _ _) (product_measure_bound_le_sum _ _)))
end PoleBoundData

end Ari_102.number_field_zeta_condition.FiniteMeasureSpaces
