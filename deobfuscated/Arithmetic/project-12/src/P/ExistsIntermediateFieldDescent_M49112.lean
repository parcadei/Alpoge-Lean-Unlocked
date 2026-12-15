import P.AlgebraicIndependentOfAdjoinEqTop_M93429

noncomputable section
namespace w_arith.BaseValGeom
open w_arith.PolyValuations Classical
namespace prime_valuation_condition_holds_2

section Star
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
  (H : AnalyticLocalSection l D z c) {a ρ : PadicAlgCl p} (h : SmallRangeSequence c a ρ) (o : Bool)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem decomposed_valuation_log_eq (g : F) : eta_100 (exists_simultaneous_valuation_decomposition H h o g) = eta_100 (H.v a ρ g) := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero]
  · exact (invariant_order_eq H h o hg).2.1

theorem decomposition_order {g : F} (hg : g ≠ 0) {n : ℤ} (hn : EvenHeightInequalities H a ρ o g n) : sum_109 (exists_simultaneous_valuation_decomposition H h o g) = n :=
  (invariant_order_eq H h o hg).2.2.2 n hn

theorem scalar_order_zero (t : K) : sum_109 (exists_simultaneous_valuation_decomposition H h o (ι t)) = 0 := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]; exact coordinates_zero.2
  · exact decomposition_order H h o ((map_ne_zero _).2 ht) (even_height_inequalities_zero H o t)

theorem decomposed_valuation_lt_one {x : F} (hx : H.v a ρ x < 1) : exists_simultaneous_valuation_decomposition H h o x < 1 := by
  by_cases h0 : x = 0
  · rw [h0, map_zero]; exact zero_lt_one
  rw [← map_one (H.v a ρ), valuation_ratio_multiplier_lt H h0 one_ne_zero, map_one, unit_coordinates_zero.1] at hx
  rw [← not_le, lexicographic_weight_comparison one_ne_zero (valuation_ne_zero_of_ne_zero _ h0), decomposed_valuation_log_eq, unit_coordinates_zero.1]
  rintro (h' | h')
  exacts [absurd h' hx.not_gt, absurd h'.1 hx.ne']

theorem valuation_order_zpow (w : Valuation F Γ) {s : F} (hs : s ≠ 0) (n : ℤ) : sum_109 (w (s ^ n)) = n * sum_109 (w s) := by
  induction n using Int.induction_on with
  | zero => simp [unit_coordinates_zero.2]
  | succ n ih =>
    rw [zpow_add_one₀ hs, map_mul, (value_coordinates_mul_2 (valuation_ne_zero_of_ne_zero _ (zpow_ne_zero _ hs)) (valuation_ne_zero_of_ne_zero _ hs)).2, ih]; ring
  | pred n ih =>
    rw [zpow_sub_one₀ hs, map_mul, (value_coordinates_mul_2 (valuation_ne_zero_of_ne_zero _ (zpow_ne_zero _ hs)) (valuation_ne_zero_of_ne_zero _ (inv_ne_zero hs))).2, ih,
      (order_inv_eq_neg_1 w hs).2]; ring

theorem exists_decomposed_residue_lift (g : F) (hg : exists_simultaneous_valuation_decomposition H h o g ≤ 1) : ∃ t : K, exists_simultaneous_valuation_decomposition H h o (g - ι t) < 1 := by
  rcases hg.lt_or_eq with hg | hg
  · exact ⟨0, by simpa using hg⟩
  have symmetric_shear_conjugation : g ≠ 0 := fun e => by simp [e] at hg
  have s0 := lattice_combination_ne_zero H h a
  have subgroup_image_eq_orbit : sum_109 (exists_simultaneous_valuation_decomposition H h o (z - ι a)) ≠ 0 := by
    rw [decomposition_order H h o s0 (linear_factor_directional_order H h o a)]
    have := norm_pos_iff.2 h.2.1
    cases o <;> simp [this]
  have key := algebraic_independent_of_adjoin_eq_top H h (fun g => ∃ (t : K) (n : ℤ) (x : F), t ≠ 0 ∧ exists_simultaneous_valuation_decomposition H h o (x - 1) < 1 ∧
      g = ι t * (z - ι a) ^ n * x) (fun t ht => ⟨t, 0, 1, ht, by simp, by simp⟩) ?_
    (fun x hx => ⟨1, 0, x, one_ne_zero, decomposed_valuation_lt_one H h o (hx a ρ h), by simp⟩) ?_ ?_ g symmetric_shear_conjugation
  · obtain ⟨t, n, x, ht, hx, e⟩ := key
    have t0 : ι t ≠ 0 := (map_ne_zero _).2 ht
    have e1 : exists_simultaneous_valuation_decomposition H h o (ι t) * exists_simultaneous_valuation_decomposition H h o ((z - ι a) ^ n) = 1 := by
      rw [← hg, e, map_mul, map_mul, valuation_eq_one_of_sub_lt_one _ hx, mul_one]
    have e2 := (value_coordinates_mul_2 (valuation_ne_zero_of_ne_zero (exists_simultaneous_valuation_decomposition H h o) t0) (valuation_ne_zero_of_ne_zero (exists_simultaneous_valuation_decomposition H h o) (zpow_ne_zero n s0))).2
    rw [e1, unit_coordinates_zero.2, scalar_order_zero, valuation_order_zpow _ s0, zero_add, eq_comm, mul_eq_zero] at e2
    obtain rfl := e2.resolve_right subgroup_image_eq_orbit
    rw [zpow_zero, map_one, mul_one] at e1
    refine ⟨t, ?_⟩
    rw [e, zpow_zero, mul_one, ← mul_sub_one, map_mul, e1, one_mul]
    exact hx
  · intro α
    rcases lt_trichotomy (exists_simultaneous_valuation_decomposition H h o (ι (a - α))) (exists_simultaneous_valuation_decomposition H h o (z - ι a)) with t | t | t
    · refine ⟨1, 1, 1 + ι (a - α) / (z - ι a), one_ne_zero, ?_, ?_⟩
      · rw [add_sub_cancel_left, map_div₀]
        exact (div_lt_one₀ (zero_lt_iff.2 (valuation_ne_zero_of_ne_zero _ s0))).2 t
      · rw [map_one, one_mul, zpow_one, mul_add, mul_one, mul_div_cancel₀ _ s0, map_sub]; ring
    · exact absurd (t ▸ scalar_order_zero H h o _) subgroup_image_eq_orbit
    · have t0 : ι (a - α) ≠ 0 := fun e => by rw [e, map_zero] at t; exact not_lt_zero' t
      refine ⟨a - α, 0, 1 + (z - ι a) / ι (a - α), (map_ne_zero ι).1 t0, ?_, ?_⟩
      · rw [add_sub_cancel_left, map_div₀]
        exact (div_lt_one₀ (zero_lt_iff.2 (valuation_ne_zero_of_ne_zero _ t0))).2 t
      · rw [zpow_zero, mul_one, mul_add, mul_one, mul_div_cancel₀ _ t0, map_sub]; ring
  · rintro _ _ - - ⟨t, n, x, ht, hx, rfl⟩ ⟨t', n', x', ht', hx', rfl⟩
    refine ⟨t * t', n + n', x * x', mul_ne_zero ht ht', ?_, by rw [map_mul, zpow_add₀ s0]; ring⟩
    have e : x * x' - 1 = x * (x' - 1) + (x - 1) := by ring
    rw [e]
    exact Valuation.map_add_lt _ (by rw [map_mul, valuation_eq_one_of_sub_lt_one _ hx, one_mul]; exact hx') hx
  · rintro _ - ⟨t, n, x, ht, hx, rfl⟩
    have x1 := valuation_eq_one_of_sub_lt_one _ hx
    have x0 : x ≠ 0 := fun e => by simp [e] at x1
    refine ⟨t⁻¹, -n, x⁻¹, inv_ne_zero ht, ?_, by rw [map_inv₀, zpow_neg, mul_inv, mul_inv]⟩
    have e : x⁻¹ - 1 = -((x - 1) / x) := by field_simp; ring
    rw [e, Valuation.map_neg, map_div₀, x1, div_one]
    exact hx

include h in
theorem exists_constant_same_value (g : F) : ∃ t : K, H.v a ρ g = H.v a ρ (ι t) := by
  by_cases symmetric_shear_conjugation : g = 0
  · exact ⟨0, by simp [symmetric_shear_conjugation]⟩
  refine algebraic_independent_of_adjoin_eq_top H h (fun g => ∃ t : K, H.v a ρ g = H.v a ρ (ι t)) (fun t _ => ⟨t, rfl⟩) (fun α => ⟨_, polynomial_residue_estimate H h α⟩)
    (fun x hx => ⟨1, by rw [valuation_eq_one_of_sub_lt_one _ (hx a ρ h), map_one, map_one]⟩) ?_ ?_ g symmetric_shear_conjugation
  · rintro x y - - ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s * t, by rw [map_mul, map_mul, map_mul, hs, ht]⟩
  · rintro x - ⟨s, hs⟩
    exact ⟨s⁻¹, by rw [map_inv₀, map_inv₀, map_inv₀, hs]⟩

variable (pick : PadicAlgCl p → PadicAlgCl p)
  (h1 : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → ‖pick b - b‖ < ‖ρ‖ ∧ (GeneratedFunctionAlgebra c (pick b) ∨ pick b = 0))
  (h2 : ∀ b b', ‖b - b'‖ < ‖ρ‖ → pick b = pick b')

variable (a ρ) in
abbrev DualDerivationBasis : Type := Option {b : PadicAlgCl p // ‖b - a‖ ≤ ‖ρ‖ ∧ pick b = b}
def DualDerivationBasis.matrix_reduction_of_auxiliary_bounds (d : DualDerivationBasis a ρ pick) : K := Option.elim d a (·.1)

include h h1 in
theorem DualDerivationBasis.valuation_bound_of_canonical_data (d : DualDerivationBasis a ρ pick) : SmallRangeSequence c (DualDerivationBasis.matrix_reduction_of_auxiliary_bounds pick d) ρ ∧ ‖a - DualDerivationBasis.matrix_reduction_of_auxiliary_bounds pick d‖ ≤ ‖ρ‖ := by
  rcases d with _ | ⟨b, hb, e⟩
  · exact ⟨h, by simp [DualDerivationBasis.matrix_reduction_of_auxiliary_bounds]⟩
  · have hb' : ‖a - b‖ ≤ ‖ρ‖ := by rwa [norm_sub_rev]
    have hi := (h1 b hb).2
    rw [e] at hi
    exact ⟨⟨hi, h.2.1, h.2.2.1, move h.2.2.2 hb'⟩, hb'⟩

def DualDerivationBasis.exi_145 (b : K) : DualDerivationBasis a ρ pick := if hb : ‖b - a‖ ≤ ‖ρ‖ then
  some ⟨pick b, (exi_200 _ b a).trans (max_le (h1 b hb).1.le hb), h2 _ _ (h1 b hb).1⟩ else none

def DualDerivationBasis.coordinate_weight (d : DualDerivationBasis a ρ pick) : Valuation F Γ := exists_simultaneous_valuation_decomposition H (DualDerivationBasis.valuation_bound_of_canonical_data h pick h1 d).1 (Option.isNone d)

include h2 in
theorem DualDerivationBasis.pol_100 (g : F) (hg : g ≠ 0) : (Function.support fun d => sum_109 (DualDerivationBasis.coordinate_weight H h pick h1 d g)).Finite ∧
    ∑ᶠ d, sum_109 (DualDerivationBasis.coordinate_weight H h pick h1 d g) = 0 := by
  have zero : ∀ g : F, (∀ d, sum_109 (DualDerivationBasis.coordinate_weight H h pick h1 d g) = 0) →
      (Function.support fun d => sum_109 (DualDerivationBasis.coordinate_weight H h pick h1 d g)).Finite ∧ ∑ᶠ d, sum_109 (DualDerivationBasis.coordinate_weight H h pick h1 d g) = 0 :=
    fun g e => by simp [e]
  refine algebraic_independent_of_adjoin_eq_top H h (fun g => (Function.support fun d => sum_109 (DualDerivationBasis.coordinate_weight H h pick h1 d g)).Finite ∧
    ∑ᶠ d, sum_109 (DualDerivationBasis.coordinate_weight H h pick h1 d g) = 0) (fun t _ => zero _ fun d => scalar_order_zero H _ _ t) (fun α => ?_)
    (fun x hx => zero _ fun d => (congrArg sum_109 (valuation_eq_one_of_sub_lt_one (DualDerivationBasis.coordinate_weight H h pick h1 d)
      (decomposed_valuation_lt_one H (DualDerivationBasis.valuation_bound_of_canonical_data h pick h1 d).1 _ (hx _ _ (DualDerivationBasis.valuation_bound_of_canonical_data h pick h1 d).1)))).trans unit_coordinates_zero.2) ?_ ?_ g hg
  · have e : ∀ d, sum_109 (DualDerivationBasis.coordinate_weight H h pick h1 d (z - ι α)) = if Option.isNone d then
        (if ‖α - DualDerivationBasis.matrix_reduction_of_auxiliary_bounds pick d‖ ≤ ‖ρ‖ then -1 else 0) else if ‖α - DualDerivationBasis.matrix_reduction_of_auxiliary_bounds pick d‖ < ‖ρ‖ then 1 else 0 := fun d =>
      decomposition_order H (DualDerivationBasis.valuation_bound_of_canonical_data h pick h1 d).1 _ (lattice_combination_ne_zero H h α) (linear_factor_directional_order H (DualDerivationBasis.valuation_bound_of_canonical_data h pick h1 d).1 _ α)
    by_cases hα : ‖α - a‖ ≤ ‖ρ‖
    · have sub : (Function.support fun d => sum_109 (DualDerivationBasis.coordinate_weight H h pick h1 d (z - ι α))) ⊆
          ({none, DualDerivationBasis.exi_145 pick h1 h2 α} : Finset (DualDerivationBasis a ρ pick)) := by
        rintro (_ | ⟨b, hb, antilinear_part_eq⟩) hd
        · simp
        · have : ‖α - b‖ < ‖ρ‖ := by_contra fun hn => hd ((e _).trans (if_neg hn))
          simp [DualDerivationBasis.exi_145, hα, h2 _ _ this, antilinear_part_eq]
      refine ⟨(Finset.finite_toSet _).subset sub, ?_⟩
      have hp : ‖α - pick α‖ < ‖ρ‖ := by rw [norm_sub_rev]; exact (h1 α hα).1
      rw [finsum_eq_sum_of_support_subset _ sub, Finset.sum_pair (by simp [DualDerivationBasis.exi_145, hα]), e, e]
      simp [DualDerivationBasis.exi_145, DualDerivationBasis.matrix_reduction_of_auxiliary_bounds, hα, hp]
    · refine zero _ ?_
      rintro (_ | ⟨b, hb, antilinear_part_eq⟩)
      · simp [e, DualDerivationBasis.matrix_reduction_of_auxiliary_bounds, hα]
      · have : ¬ ‖α - b‖ < ‖ρ‖ := fun hn => hα ((exi_200 α b a).trans (max_le hn.le hb))
        simp [e, DualDerivationBasis.matrix_reduction_of_auxiliary_bounds, this]
  · rintro x y hx hy ⟨f1, s1⟩ ⟨f2, s2⟩
    have e : (fun d => sum_109 (DualDerivationBasis.coordinate_weight H h pick h1 d (x * y))) =
        fun d => sum_109 (DualDerivationBasis.coordinate_weight H h pick h1 d x) + sum_109 (DualDerivationBasis.coordinate_weight H h pick h1 d y) :=
      funext fun d => by rw [map_mul, (value_coordinates_mul_2 (valuation_ne_zero_of_ne_zero _ hx) (valuation_ne_zero_of_ne_zero _ hy)).2]
    beta_reduce
    rw [e, finsum_add_distrib f1 f2, s1, s2]
    exact ⟨(f1.union f2).subset (Function.support_add _ _), rfl⟩
  · rintro x hx ⟨f1, s1⟩
    have e : (fun d => sum_109 (DualDerivationBasis.coordinate_weight H h pick h1 d x⁻¹)) = fun d => -sum_109 (DualDerivationBasis.coordinate_weight H h pick h1 d x) :=
      funext fun d => (order_inv_eq_neg_1 _ hx).2
    beta_reduce
    rw [e, finsum_neg_distrib, s1]
    exact ⟨f1.subset fun d hd e => hd (by simp only [e, neg_zero]), rfl⟩

theorem DualDerivationBasis.size (d : DualDerivationBasis a ρ pick) (g : F) : eta_100 (DualDerivationBasis.coordinate_weight H h pick h1 d g) = eta_100 (H.v a ρ g) := by
  rw [H.sta_101 a ρ _ ρ h (DualDerivationBasis.valuation_bound_of_canonical_data h pick h1 d).1 rfl (DualDerivationBasis.valuation_bound_of_canonical_data h pick h1 d).2]
  exact decomposed_valuation_log_eq H _ _ g

include h2 in
theorem DualDerivationBasis.exists_lift_of_reduction (g : F) (hg : ∀ d, DualDerivationBasis.coordinate_weight H h pick h1 d g ≤ 1) : ∃ t : K, H.v a ρ (g - ι t) < 1 := by
  obtain ⟨t, ht⟩ : ∃ t : K, DualDerivationBasis.coordinate_weight H h pick h1 none (g - ι t) < 1 := exists_decomposed_residue_lift H _ _ g (hg none)
  refine ⟨t, not_le.1 fun hn => ?_⟩
  have symmetric_shear_conjugation : g - ι t ≠ 0 := fun e => by simp [e] at hn
  have matrix_reduction_of_auxiliary_bounds : ∀ d, DualDerivationBasis.coordinate_weight H h pick h1 d (ι t) ≤ 1 := fun d => by
    have e : ι t = g - (g - ι t) := by ring
    have h0 : DualDerivationBasis.coordinate_weight H h pick h1 none (ι t) ≤ 1 := by
      rw [e]; exact Valuation.map_sub_le _ (hg none) ht.le
    by_cases t0 : ι t = 0
    · simp [t0]
    have o : ∀ d, sum_109 (DualDerivationBasis.coordinate_weight H h pick h1 d (ι t)) = 0 := fun d => scalar_order_zero H _ _ t
    rw [lexicographic_weight_comparison (valuation_ne_zero_of_ne_zero _ t0) one_ne_zero, DualDerivationBasis.size, o] at h0 ⊢
    exact h0
  rw [lexicographic_weight_comparison one_ne_zero (valuation_ne_zero_of_ne_zero _ symmetric_shear_conjugation), unit_coordinates_zero.1] at hn
  rw [← not_le, lexicographic_weight_comparison one_ne_zero (valuation_ne_zero_of_ne_zero _ symmetric_shear_conjugation), unit_coordinates_zero.1, unit_coordinates_zero.2, DualDerivationBasis.size, not_or, not_and, not_le] at ht
  have analytic_at_of_local_condition := (hn.resolve_left ht.1).1
  obtain ⟨f, s⟩ := DualDerivationBasis.pol_100 H h pick h1 h2 _ symmetric_shear_conjugation
  have := single_le_finsum none f fun d => (le_one_iff_order_nonneg_of_log_zero (valuation_ne_zero_of_ne_zero _ symmetric_shear_conjugation) ((DualDerivationBasis.size H h pick h1 d _).trans analytic_at_of_local_condition.symm)).1
    (Valuation.map_sub_le _ (hg d) (matrix_reduction_of_auxiliary_bounds d))
  exact absurd (ht.2 analytic_at_of_local_condition) (not_lt.2 (s ▸ this))

def DualDerivationBasis.star : DirectionalValuationData p K F D where
  Dir := DualDerivationBasis a ρ pick
  wei_121 := H.v a ρ
  w := DualDerivationBasis.coordinate_weight H h pick h1
  δ0 := H.δ a
  δ d := H.δ (DualDerivationBasis.matrix_reduction_of_auxiliary_bounds pick d)
  small := by
    have := valuation_constants_lt_of_norm_lt H.toFermionicVacuumRelations a ρ (s := (p : K)) (t := 1) (by
      rw [padic_norm_prime_1, norm_one]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
    simpa using this
  sum_compl_eq_zero_1 := H.real a ρ
  size := DualDerivationBasis.size H h pick h1
  const d t := scalar_order_zero H _ _ t
  scale := exists_constant_same_value H h
  value d g hg := exists_decomposed_residue_lift H _ _ g hg
  fin g := by
    by_cases symmetric_shear_conjugation : g = 0
    · simp [symmetric_shear_conjugation, coordinates_zero.2]
    · exact (DualDerivationBasis.pol_100 H h pick h1 h2 g symmetric_shear_conjugation).1
  sum g := by
    by_cases symmetric_shear_conjugation : g = 0
    · simp [symmetric_shear_conjugation, coordinates_zero.2]
    · exact (DualDerivationBasis.pol_100 H h pick h1 h2 g symmetric_shear_conjugation).2
  regular := DualDerivationBasis.exists_lift_of_reduction H h pick h1 h2
  mul_vec_projection := H.ap a ρ h
  ap d := weighted_estimate_decomposition H _ _
  compat d := H.compat a _ ρ h (DualDerivationBasis.valuation_bound_of_canonical_data h pick h1 d).1 (DualDerivationBasis.valuation_bound_of_canonical_data h pick h1 d).2
end Star

theorem small_range_sequence_estimate_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : PolynomialReconstructionConditions l D) (j : A.I)
    {a ρ : PadicAlgCl p} (h : SmallRangeSequence (A.c j) a ρ) (pick : PadicAlgCl p → PadicAlgCl p)
    (h1 : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → ‖pick b - b‖ < ‖ρ‖ ∧ (GeneratedFunctionAlgebra (A.c j) (pick b) ∨ pick b = 0))
    (h2 : ∀ b b', ‖b - b'‖ < ‖ρ‖ → pick b = pick b') : Nonempty (DirectionalValuationSection A j a ρ pick) := by
  refine ⟨{
    S := DualDerivationBasis.star (A.H j) h pick h1 h2
    exists_maximal_ideal_of_valuation := DualDerivationBasis.matrix_reduction_of_auxiliary_bounds pick
    top := none
    exi_145 := DualDerivationBasis.exi_145 pick h1 h2
    wei_121 := rfl
    side := fun d => ⟨?_, rfl⟩
    prime_data_eq := rfl
    descent_some_of_mem := fun b hb => by rw [DualDerivationBasis.exi_145, dif_pos hb]; exact ⟨Option.some_ne_none _, rfl⟩
    all := ?_ }⟩
  · have key : RelativeDifferentialPointData A j (DualDerivationBasis.matrix_reduction_of_auxiliary_bounds pick d) ρ (Option.isNone d) (DualDerivationBasis.coordinate_weight (A.H j) h pick h1 d) := fun g hg => by
      obtain ⟨-, e1, e2, -⟩ := invariant_order_eq (A.H j) (DualDerivationBasis.valuation_bound_of_canonical_data h pick h1 d).1 (Option.isNone d) hg
      rw [EvenHeightInequalities, ← e1] at e2
      exact e2
    convert key using 1
    · rcases d with _ | b
      · exact decide_eq_true rfl
      · exact decide_eq_false (Option.some_ne_none _)
    · rfl
  · rintro (_ | ⟨b, hb, e⟩) hd
    · exact absurd rfl hd
    · refine ⟨hb, ?_⟩
      show _ = DualDerivationBasis.exi_145 pick h1 h2 b
      rw [DualDerivationBasis.exi_145, dif_pos hb]
      exact congrArg some (Subtype.ext e.symm)

end prime_valuation_condition_holds_2

end w_arith.BaseValGeom
