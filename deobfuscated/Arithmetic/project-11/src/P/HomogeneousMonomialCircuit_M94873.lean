module

public import P.Cone_M68587

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeResidueMeasures
open MetricCone

section WeightedSequenceRelations
variable {ι : Type} {n : ℕ}
def chart_comparison_of_graded_generators (A : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : ℝ≥0 := ∑ j : Fin n, if m ≤ (j : ℕ) then A (l, j) else 0

theorem count_fiber_intersection_bound (A B : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : chart_comparison_of_graded_generators (A + B) l m = chart_comparison_of_graded_generators A l m + chart_comparison_of_graded_generators B l m := by
  simp only [chart_comparison_of_graded_generators, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem entry_le_tail_bound (A : ι × Fin n → ℝ≥0) (l : ι) {m : ℕ} {j : Fin n} (h : m ≤ j) : A (l, j) ≤ chart_comparison_of_graded_generators A l m :=
  (ite_eq_left h).ge.trans (Finset.single_le_sum (f := fun j : Fin n => if m ≤ (j : ℕ) then A (l, j) else 0)
    (fun _ _ => zero_le) (Finset.mem_univ j))
theorem tail_eq_zero_of_vanishing {A : ι × Fin n → ℝ≥0} {l : ι} {m : ℕ} (h : ∀ j : Fin n, m ≤ j → A (l, j) = 0) :
    chart_comparison_of_graded_generators A l m = 0 := Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 (h j)

variable [DecidableEq ι]
theorem tail_bound_single (l₀ : ι) (j₀ : Fin n) (t : ℝ≥0) (l : ι) (m : ℕ) :
    chart_comparison_of_graded_generators (Pi.single (l₀, j₀) t) l m = if l = l₀ ∧ m ≤ j₀ then t else 0 := by
  rw [chart_comparison_of_graded_generators, Finset.sum_eq_single j₀ (fun j _ e => by simp [e]) (by simp)]
  by_cases e : l = l₀ <;> simp [e]

private theorem exists_sub_single {κ : Type} [DecidableEq κ] (A : κ → ℝ≥0) (q : κ) {t : ℝ≥0} (h : t ≤ A q) :
    ∃ A' : κ → ℝ≥0, A = A' + Pi.single q t ∧ A' q = A q - t ∧ ∀ q' ≠ q, A' q' = A q' := by
  refine ⟨Function.update A q (A q - t), funext fun q' => ?_, by simp, fun q' e => by simp [e]⟩
  rcases eq_or_ne q' q with rfl | e
  · simp [tsub_add_cancel_of_le h]
  · simp [e]

variable [Fintype ι]
private def size (A : ι × Fin n → ℝ≥0) : ℕ := (Finset.univ.filter fun q => A q ≠ 0).card
omit [DecidableEq ι] in
private theorem auxiliary_index_card_le {A A' : ι × Fin n → ℝ≥0} {q t} (h : A' q = A q - t) (h' : ∀ q' ≠ q, A' q' = A q') :
    size A' ≤ size A ∧ (A q ≠ 0 → t = A q → size A' < size A) := by
  have sub : (Finset.univ.filter fun q => A' q ≠ 0) ⊆ Finset.univ.filter fun q => A q ≠ 0 :=
    Finset.monotone_filter_right _ fun q' _ hq' e => hq' (by
      rcases eq_or_ne q' q with rfl | ne
      · rw [h, e, zero_tsub]
      · rw [h' q' ne, e])
  exact ⟨Finset.card_le_card sub, fun h0 e => Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset sub).2 ⟨q, by simpa using h0, by simp [h, e]⟩)⟩

theorem coordinate_pair_induction (i : ℕ) {P : (ι × Fin n → ℝ≥0) → (ι × Fin n → ℝ≥0) → Prop}
    (add : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B')) (zero : ∀ B, P 0 B)
    (low : ∀ l (j : Fin n) t, (j : ℕ) < i → P (Pi.single (l, j) t) 0)
    (pair : ∀ l (j j' : Fin n) t, (j : ℕ) ≤ j' + i → P (Pi.single (l, j) t) (Pi.single (l, j') t))
    {A B : ι × Fin n → ℝ≥0} (h : ∀ l m, chart_comparison_of_graded_generators A l (m + i) ≤ chart_comparison_of_graded_generators B l m) : P A B := by
  induction hs : size A + size B using Nat.strong_induction_on generalizing A B with
  | _ N ih =>
  rcases (Finset.univ.filter fun q => A q ≠ 0).eq_empty_or_nonempty with e | ne
  · rw [show A = 0 from funext fun q => by simpa using Finset.filter_eq_empty_iff.1 e (Finset.mem_univ q)]
    exact zero B
  obtain ⟨⟨l, j⟩, hq, max⟩ := Finset.exists_max_image _ (fun q : ι × Fin n => q.2) ne
  replace hq : A (l, j) ≠ 0 := by simpa using hq
  rcases lt_or_ge (j : ℕ) i with hj | hj
  · obtain ⟨A', e, h₁, h₂⟩ := exists_sub_single A (l, j) le_rfl
    have lt := (auxiliary_index_card_le h₁ h₂).2 hq rfl
    have := add _ _ _ _ (ih _ (by omega) (A := A') (B := B) (fun l' m => le_trans ?_ (h l' m)) rfl)
      (low l j (A (l, j)) hj)
    · rwa [← e, add_zero] at this
    · rw [e, count_fiber_intersection_bound]; exact le_self_add
  obtain ⟨j', hj', hB⟩ : ∃ j' : Fin n, (j : ℕ) - i ≤ j' ∧ B (l, j') ≠ 0 := by
    by_contra! none
    have := (entry_le_tail_bound A l (Nat.sub_add_cancel hj).le).trans (h l (j - i))
    exact hq (le_zero_iff.1 (this.trans_eq (tail_eq_zero_of_vanishing none)))
  obtain ⟨A', eA, a₁, a₂⟩ := exists_sub_single A (l, j) (min_le_left _ (B (l, j')))
  obtain ⟨B', eB, b₁, b₂⟩ := exists_sub_single B (l, j') (min_le_right (A (l, j)) _)
  have lt : size A' + size B' < size A + size B := by
    rcases le_total (A (l, j)) (B (l, j')) with hle | hle
    · exact add_lt_add_of_lt_of_le ((auxiliary_index_card_le a₁ a₂).2 hq (min_eq_left hle)) (auxiliary_index_card_le b₁ b₂).1
    · exact add_lt_add_of_le_of_lt (auxiliary_index_card_le a₁ a₂).1 ((auxiliary_index_card_le b₁ b₂).2 hB (min_eq_right hle))
  have := add _ _ _ _ (ih _ (hs ▸ lt) (A := A') (B := B') (fun l' m => ?_) rfl)
    (pair l j j' (min (A (l, j)) (B (l, j'))) (by omega))
  · rwa [← eA, ← eB] at this
  rcases le_or_gt (m + i) j with hm | hm
  · have := h l' m
    generalize min (A (l, j)) (B (l, j')) = t at eA eB
    rw [eA, eB, count_fiber_intersection_bound, count_fiber_intersection_bound, tail_bound_single, tail_bound_single] at this
    simpa only [hm, show m ≤ j' by omega, add_le_add_iff_right] using this
  · refine (tail_eq_zero_of_vanishing fun k hk => ?_).trans_le zero_le
    have hk' : j < k := hm.trans_le hk
    rw [a₂ _ fun e => hk'.ne' (congrArg Prod.snd e)]
    by_contra hA
    exact (max (l', k) (by simpa using hA)).not_gt hk'
end WeightedSequenceRelations

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def HomogeneousMonomialCircuit (κ : ZMod (p ^ n)) (x y : ReductionCompatible W n) : Prop :=
  ∀ E E', siegel_uniformization_1 (exi_114 E E') → x (fun ω => E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem siegel_uniformization_unit_shear {E E' : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E E')) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    siegel_uniformization_1 (exi_114 (fun ω => β * E ω + κ * E' ω) E') := by
  obtain ⟨h, h', ind⟩ := uniform_pair_iff.1 hE
  have := ind.finite_polynomial_system_estimate h fun y => β.mulLeft.trans (Equiv.addRight (κ * y))
  exact uniform_pair_iff.2 ⟨this.1, h', this.2⟩
theorem uniformization_shear_1 {E E' : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E E')) (κ : ZMod (p ^ n)) :
    siegel_uniformization_1 (exi_114 (fun ω => E ω + κ * E' ω) E') := by simpa using siegel_uniformization_unit_shear hE 1 κ

theorem HomogeneousMonomialCircuit.smul {κ : ZMod (p ^ n)} {x y : ReductionCompatible W n} (h : HomogeneousMonomialCircuit κ x y) (t : ℝ≥0) :
    HomogeneousMonomialCircuit κ (fun E => t • x E) fun E => t • y E := fun E E' hE => by rw [← smul_metric_cone_box, h E E' hE, smul_metric_cone_box]
theorem HomogeneousMonomialCircuit.mul {κ : ZMod (p ^ n)} {x y : ReductionCompatible W n} (h : HomogeneousMonomialCircuit κ x y) (χ : ZMod (p ^ n)) : HomogeneousMonomialCircuit (κ * χ) x y := by
  have nat : ∀ m : ℕ, HomogeneousMonomialCircuit (κ * (m : ZMod (p ^ n))) x y := fun m => by
    induction m with
    | zero => exact fun E E' _ => by simp
    | succ m ih =>
      intro E E' hE
      rw [← ih E E' hE, ← h _ E' (uniformization_shear_1 hE (κ * m))]
      simp only [Nat.cast_succ, mul_add, mul_one, add_mul, add_assoc]
  exact ZMod.natCast_zmod_val χ ▸ nat χ.val
theorem HomogeneousMonomialCircuit.congr {κ : ZMod (p ^ n)} {x y x' y' : ReductionCompatible W n} (h : HomogeneousMonomialCircuit κ x y) (hx : ∀ E, siegel_uniformization_1 E → x' E = x E)
    (hy : ∀ E, siegel_uniformization_1 E → y' E = y E) : HomogeneousMonomialCircuit κ x' y' := fun E E' hE => by
  rw [hx _ (uniform_pair_iff.1 (uniformization_shear_1 hE κ)).1, hx _ (uniform_pair_iff.1 hE).1, hy _ (uniform_pair_iff.1 hE).2.1,
    h E E' hE]
theorem monomial_circuit_one_iff_le {x y : ReductionCompatible W n} : HomogeneousMonomialCircuit 1 x y ↔ Le x y := by simp only [HomogeneousMonomialCircuit, Le, one_mul]

theorem prime_power_character_compatibility {l : ℝ} (T : SubobjectIntervalQuotient D n η l) (i : Fin 2) (χ : ZMod (p ^ n)) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    (h : j ≤ j' + i) : HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (T.G j) (T.G j') := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (monomial_circuit_one_iff_le.2 (T.g_mono_of_inseparable_residue_comparison j j' hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    simpa using HomogeneousMonomialCircuit.mul (κ := p) (T.uniformization_compatibility j' hj) χ

variable [W.IsDense] (T : ∀ l : Λ, SubobjectIntervalQuotient D n η l) (h : SeparatedPrimeScales p η Λ)
include h
omit T in
theorem cone_sum_compatibility {T : ∀ l : Λ, SubobjectIntervalQuotient D n η l} {E E' : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E E')) {x x' y y' : W.M.F}
    (hx : x ∈ con_100 T E) (hx' : x' ∈ con_100 T E) (hy : y ∈ con_100 T E') (hy' : y' ∈ con_100 T E') :
    (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := uniform_pair_iff.1 hE
  exact (polar_cone_of_indep ind (polar_and_bounded_of_mem_cone h₁ h hx).1 (polar_and_bounded_of_mem_cone h₁ h hx').1
    (polar_and_bounded_of_mem_cone h₁ h ((additive_pairing_cone T h₁ h).box _ hx _ hx')).1 (polar_and_bounded_of_mem_cone h₁ h hx).2 (polar_and_bounded_of_mem_cone h₁ h hx').2
    (polar_and_bounded_of_mem_cone h₂ h hy).2 (polar_and_bounded_of_mem_cone h₂ h hy').2).2.2.symm

open Classical in
theorem shifted_tail_comparison (i : Fin 2) (χ : ZMod (p ^ n)) {A B : Λ × Fin n → ℝ≥0} (hAB : ∀ l m, chart_comparison_of_graded_generators A l (m + i) ≤ chart_comparison_of_graded_generators B l m) :
    HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (reduction_of_interval_quotients T A) (reduction_of_interval_quotients T B) := by
  have single : ∀ l j t E, siegel_uniformization_1 E → reduction_of_interval_quotients T (Pi.single (l, j) t) E = t • (T l).G (j + 1) E := fun l j t E hE => by
    rw [eval_single_eq_coordinate T hE h (l, j) fun _ e => by simp [e], Pi.single_eq_same]
  refine coordinate_pair_induction (P := fun A B => HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (reduction_of_interval_quotients T A) (reduction_of_interval_quotients T B)) i
    (fun A B A' B' s s' E E' hE => ?_) (fun B E E' _ => by rw [valuation_witness_zero, valuation_witness_zero]) (fun l j t hj => ?_)
    (fun l j j' t hj => ?_) hAB
  · have hle_121 := uniformization_shear_1 hE ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
    have m := convex_combination_mem_unit_interval T
    rw [weierstrass_operator_add T (uniform_pair_iff.1 hle_121).1 h, weierstrass_operator_add T (uniform_pair_iff.1 hE).1 h,
      weierstrass_operator_add T (uniform_pair_iff.1 hE).2.1 h, cone_sum_compatibility h hle_121 (m _ _) (m _ _) (m _ _) (m _ _),
      cone_sum_compatibility h hE (m _ _) (m _ _) (m _ _) (m _ _), s E E' hE, s' E E' hE]
  · exact ((prime_power_character_compatibility (T l) i χ j.2 n.zero_le (by omega)).smul t).congr (single l j t) fun E _ => by
      rw [valuation_witness_zero, (T l).residue_sum_zero_index, MetricCone.smul_zero_1]
  · exact ((prime_power_character_compatibility (T l) i χ j.2 j'.2 (by omega)).smul t).congr (single l j t) (single l j' t)

theorem interval_quotient_le_refl (a : Λ × Fin n → ℝ≥0) : Le (reduction_of_interval_quotients T a) (reduction_of_interval_quotients T a) := by
  simpa [monomial_circuit_one_iff_le] using shifted_tail_comparison T h 0 1 (A := a) fun _ _ => le_rfl

private def frequency_weight (Λ : Finset ℝ) (n : ℕ) (ϱ : ℝ≥0) : Λ × Fin n → ℝ≥0 := fun q => if (q.2 : ℕ) + 1 = n then ϱ else 0

private theorem reduction_frequency_weight (ϱ : ℝ≥0) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    reduction_of_interval_quotients T (frequency_weight Λ n ϱ) E = ϱ • prime_power_fiber_scaling_finset_sum Finset.univ fun l => (T l).G n E := by
  have flat := additive_pairing_cone T hE h
  rw [reduction_of_interval_quotients, flat.sum_character_prod_type fun q => flat.smul _ _ (scaled_lift_mem_polar_and_bounded T E q.1 q.2.2), smul_finset_sum_character]
  refine finset_sum_character_congr_1 fun l _ => ?_
  cases n with
  | zero => rw [(T l).residue_sum_zero_index, MetricCone.smul_zero_1, Finset.univ_eq_empty, sum_character_empty]
  | succ m =>
    rw [flat.sum_character_eq_single (Finset.mem_univ (Fin.last m)) (flat.smul _ _ (scaled_lift_mem_polar_and_bounded T E l (Fin.last m).2))
      fun j _ e => by rw [frequency_weight, ite_eq_right fun e' => e (Fin.ext (by simpa using e')), MetricCone.nnreal_zero_smul]]
    simp [frequency_weight]

theorem interval_reduction_le_smul_valuation (a : Λ × Fin n → ℝ≥0) {ϱ : ℝ≥0} (ha : ∀ l, ∑ j, a (l, j) ≤ ϱ) :
    Le (reduction_of_interval_quotients T a) fun E => ϱ • witt_lift_matrix_condition W E := fun E E' hE => by
  have h₂ := (uniform_pair_iff.1 hE).2.1
  have top : reduction_of_interval_quotients T a (fun ω => E ω + E' ω) ⊞₂ reduction_of_interval_quotients T (frequency_weight Λ n ϱ) E' =
      reduction_of_interval_quotients T a E ⊞₂ reduction_of_interval_quotients T (frequency_weight Λ n ϱ) E' := by
    refine monomial_circuit_one_iff_le.1 ?_ E E' hE
    simpa using shifted_tail_comparison T h 0 1 (A := a) (B := frequency_weight Λ n ϱ) fun l m => by
      rcases le_or_gt n m with hm | hm
      · exact (tail_eq_zero_of_vanishing fun j hj => absurd (j.2.trans_le (hm.trans hj)) (lt_irrefl _)).trans_le zero_le
      · have last := entry_le_tail_bound (frequency_weight Λ n ϱ) l (j := ⟨n - 1, Nat.sub_one_lt hm.ne_zero⟩) (Nat.le_sub_one_of_lt hm)
        rw [frequency_weight, ite_eq_left (Nat.sub_one_add_one hm.ne_zero)] at last
        refine le_trans (Finset.sum_le_sum fun j _ => ?_) ((ha l).trans last)
        split_ifs <;> simp
  have assoc : ∀ L, siegel_uniformization_1 (exi_114 L E') → reduction_of_interval_quotients T a L ⊞₂ ϱ • witt_lift_matrix_condition W E' =
      (reduction_of_interval_quotients T a L ⊞₂ reduction_of_interval_quotients T (frequency_weight Λ n ϱ) E') ⊞₂ ϱ • cutoff_reduction D n η Λ E' := fun L hL => by
    obtain ⟨h₁, -, ind⟩ := uniform_pair_iff.1 hL
    have mem := polar_and_bounded_of_mem_cone h₁ h (convex_combination_mem_unit_interval T L a)
    rw [← sum_components_add_cutoff T h₂ h, smul_metric_cone_box, ← reduction_frequency_weight T h ϱ h₂]
    exact (indep_dist_and_assoc ind mem.1 mem.2 (polar_and_bounded_of_mem_cone h₂ h (convex_combination_mem_unit_interval T E' _)).2
      ((box_cone_and_is_closed_of_bounded_parameters E').1.smul ϱ _ (observable_relation_transfer h₂))).2
  beta_reduce
  rw [assoc E hE, assoc _ (by simpa using uniformization_shear_1 hE 1), top]

end Ari_102.PrimeLocalAnalysis.PrimeResidueMeasures
