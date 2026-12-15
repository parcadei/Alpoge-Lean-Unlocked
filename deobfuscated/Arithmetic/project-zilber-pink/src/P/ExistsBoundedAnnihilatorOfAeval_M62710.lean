module

public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.AevalPreservesCongruence_M00706
import P.IsAlgebraicOfPolynomialRelation_M18057

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace Ari_102.Pri_101.ResidueCoordinateRatios
open Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {a b c d i : ℕ} {k : ℕ →₀ ℤ} {N N' : WeightedIrreducibilityBounds p m} {u v : weighted_polynomial_submodule_of_lattice_pairs p m}
  {s q : ZMod (p ^ (m + 1))}

theorem group_mul_apply (g g' : fib_100 p m) (v : weighted_polynomial_submodule_of_lattice_pairs p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem linearized_chart_equivariant (g : fib_100 p m) (v : weighted_polynomial_submodule_of_lattice_pairs p m) : aeval_preserves_congruence g (map_aeval_eq_zero_of_ker_le v) = map_aeval_eq_zero_of_ker_le (g.1 v) := Pri_101.linearized_chart_equivariant g v

private theorem update_preserves_submodule (h : ∀ v ∈ N, v a • u.erase a ∈ N) : aeval_preserves_congruence (update_index_pair a u) N = N :=
  map_eq_of_mem_iff fun v => ⟨fun wed_100 => by simpa [transvection_apply_1] using N.sub_mem wed_100 (h _ wed_100),
    fun wed_100 => N.add_mem wed_100 (h v wed_100)⟩

theorem updated_index_fixed_of_le (u : weighted_polynomial_submodule_of_lattice_pairs p m) (h : N ≤ hyp 1 a) : aeval_preserves_congruence (update_index_pair a u) N = N :=
  update_preserves_submodule fun v wed_100 => by simp [mem_hyp_one_iff_1.1 (h wed_100)]

theorem update_index_preserves_submodule (h : ∀ v ∈ N, v a • u.erase a ∈ N) : aeval_preserves_congruence (update_index_pair a u) N = N := update_preserves_submodule h

theorem update_preserves_fiber_exponents (h : k b = k a) (q : ZMod (p ^ (m + 1))) :
    fiber_exponent_relation (update_index_pair a (q • lie_preservation_equations b : weighted_polynomial_submodule_of_lattice_pairs p m)) k k :=
  Pri_101.update_preserves_fiber_exponents (mem_weight_space_iff_support.2 fun l hl => by
    rcases eq_or_ne l b with rfl | hb
    · exact absurd h hl
    · simp [Finsupp.erase_apply, Finsupp.single_apply, hb.symm])

theorem integer_weight_of_coefficient_bounds {w : ℤ} (h : N ≤ weighted_bounds_of_coefficients p m k w) : finsupp_integer_weight_compatibility k N := Pri_101.integer_weight_of_coefficient_bounds h

theorem integer_weight_condition_sup (h : finsupp_integer_weight_compatibility k N) (h' : finsupp_integer_weight_compatibility k N') : finsupp_integer_weight_compatibility k (N ⊔ N') :=
  le_antisymm (sup_le (h.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left))
    (h'.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right)))
    (iSup_le fun _ => inf_le_left)

theorem single_satisfies_weight_bound (h : N ≤ hyp 1 a) : finsupp_integer_weight_compatibility (Finsupp.single a 1) N :=
  integer_weight_of_coefficient_bounds (w := 0) fun v wed_100 => mem_weight_space_iff_support.2 fun l hl => by
    have := mem_hyp_one_iff_1.1 (h wed_100)
    by_cases e : a = l <;> simp_all [Finsupp.single_apply]

theorem height_condition_smul_chart (k : ℕ →₀ ℤ) (q : ZMod (p ^ (m + 1))) (a : ℕ) :
    finsupp_integer_weight_compatibility k (map_aeval_eq_zero_of_ker_le (q • lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p m)) :=
  integer_weight_of_coefficient_bounds ((Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ q (Finsupp.single_mem_supported _ _ (rfl : k a = k a))))

theorem chart_sup_of_prime_smul (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : normalized_coordinate_ratio i a b s =
    map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) ^ i • (lie_preservation_equations a + s • lie_preservation_equations b)) ⊔
      map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • lie_preservation_equations b) := by
  simp only [normalized_coordinate_ratio, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem linearized_chart_fg (v : weighted_polynomial_submodule_of_lattice_pairs p m) : (map_aeval_eq_zero_of_ker_le v).FG := Submodule.fg_span_singleton v
theorem normalized_coordinate_ratio_fg (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : (normalized_coordinate_ratio i a b s).FG := (linearized_chart_fg _).sup (linearized_chart_fg _)
theorem other_chart_le_hyperplane (h : v c = 0) : map_aeval_eq_zero_of_ker_le v ≤ hyp 1 c :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp_one_iff_1.2 h)
theorem coordinate_ratio_le_hyp (ha : c ≠ a) (hb : c ≠ b) : normalized_coordinate_ratio i a b s ≤ hyp 1 c :=
  sup_le (other_chart_le_hyperplane (by simp [Finsupp.single_apply, ha.symm, hb.symm]))
    (other_chart_le_hyperplane (by simp [Finsupp.single_apply, hb.symm]))

theorem normalized_ratio_zero_weight (k : ℕ →₀ ℤ) : finsupp_integer_weight_compatibility k (normalized_coordinate_ratio i a b (0 : ZMod (p ^ (m + 1)))) := by
  rw [chart_sup_of_prime_smul, zero_smul, add_zero]
  exact integer_weight_condition_sup (height_condition_smul_chart _ _ _) (height_condition_smul_chart _ _ _)

theorem normalized_ratio_translate (h : a ≠ b) (s q : ZMod (p ^ (m + 1))) :
    aeval_preserves_congruence (update_index_pair a (q • lie_preservation_equations b)) (normalized_coordinate_ratio i a b s) = normalized_coordinate_ratio i a b (s + q) := by
  rw [chart_sup_of_prime_smul, chart_sup_of_prime_smul, transform_sup_1, linearized_chart_equivariant, linearized_chart_equivariant]
  congr 2 <;> simp [transvection_apply_1, Finsupp.erase_single_ne h, Finsupp.single_apply, h, h.symm] <;>
    module

def exi_101 (q : ZMod (p ^ (m + 1))) (c d : ℕ) : WeightedIrreducibilityBounds p m := map_aeval_eq_zero_of_ker_le (q • lie_preservation_equations c) ⊔ map_aeval_eq_zero_of_ker_le (q • lie_preservation_equations d)

theorem annihilator_fg : (exi_101 q c d).FG := (linearized_chart_fg _).sup (linearized_chart_fg _)
theorem integer_weight_annihilator (k : ℕ →₀ ℤ) : finsupp_integer_weight_compatibility k (exi_101 q c d) :=
  integer_weight_condition_sup (height_condition_smul_chart _ _ _) (height_condition_smul_chart _ _ _)
theorem annihilator_le_hyp (hc : a ≠ c) (hd : a ≠ d) : exi_101 q c d ≤ hyp 1 a :=
  sup_le (other_chart_le_hyperplane (by simp [Finsupp.single_apply, hc.symm]))
    (other_chart_le_hyperplane (by simp [Finsupp.single_apply, hd.symm]))
theorem chart_membership_via_linear_combination {w : weighted_polynomial_submodule_of_lattice_pairs p m} :
    w ∈ map_aeval_eq_zero_of_ker_le u ⊔ map_aeval_eq_zero_of_ker_le v ↔ ∃ x y : ZMod (p ^ (m + 1)), x • u + y • v = w := by
  rw [← Submodule.mem_span_pair, Submodule.span_insert]
theorem unit_annihilator_bound : exi_101 q c d ≤ exi_101 1 c d := by
  simp only [exi_101, one_smul]
  exact sup_le_sup (Submodule.span_singleton_smul_le _ _ _) (Submodule.span_singleton_smul_le _ _ _)

theorem mem_annihilator_iff_coordinate_expansion (h : c ≠ d) : v ∈ exi_101 1 c d ↔ v c • lie_preservation_equations c + v d • lie_preservation_equations d = v := by
  rw [exi_101, chart_membership_via_linear_combination]
  refine ⟨?_, fun e => ⟨_, _, by simpa using e⟩⟩
  rintro ⟨x, y, rfl⟩
  simp [Finsupp.single_apply, h, h.symm]

theorem weighted_bound_inf (h : c ≠ d) : IsCompl (exi_101 1 c d : WeightedIrreducibilityBounds p m) (hyp 1 c ⊓ hyp 1 d) := by
  refine ⟨Submodule.disjoint_def.2 fun v wed_100 hv' => ?_,
    codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun v => ?_)⟩
  · obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv'
    rw [← (mem_annihilator_iff_coordinate_expansion h).1 wed_100, mem_hyp_one_iff_1.1 h1, mem_hyp_one_iff_1.1 h2]
    simp
  · refine Submodule.mem_sup.2 ⟨v c • lie_preservation_equations c + v d • lie_preservation_equations d, (mem_annihilator_iff_coordinate_expansion h).2 ?_,
      v - (v c • lie_preservation_equations c + v d • lie_preservation_equations d), Submodule.mem_inf.2 ⟨mem_hyp_one_iff_1.2 ?_, mem_hyp_one_iff_1.2 ?_⟩,
      add_sub_cancel _ _⟩ <;> simp [Finsupp.single_apply, h, h.symm]

theorem homogeneous_base_change_apply (c d i : ℕ) : (exi_101 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d : WeightedIrreducibilityBounds p m) =
    ⨆ l ∈ ({c, d} : Finset ℕ), homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq 1 l) i := by
  rw [Finset.iSup_insert, Finset.iSup_singleton]
  rfl

theorem map_annihilator_eq (h : c ≠ d) : aeval_preserves_congruence (update_index_pair c (lie_preservation_equations d)) (exi_101 q c d) = exi_101 q c d :=
  update_index_preserves_submodule fun v wed_100 => by
    obtain ⟨x, y, rfl⟩ := chart_membership_via_linear_combination.1 wed_100
    refine Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨x, ?_⟩)
    simp [Finsupp.erase_single_ne h, Finsupp.single_apply, h.symm]

structure CoprimeSumHypotheses (a b c d : ℕ) : Prop where
  norm_bound_operator_action : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  eval_eq_zero_of_aeval_eq_zero_of_indep : b ≠ c
  norm_sq_mul_pow_le_sum_of_squares : b ≠ d
  cd : c ≠ d

theorem CoprimeSumHypotheses.symm (h : CoprimeSumHypotheses a b c d) : CoprimeSumHypotheses c d a b :=
  ⟨h.cd, h.ac.symm, h.eval_eq_zero_of_aeval_eq_zero_of_indep.symm, h.ad.symm, h.norm_sq_mul_pow_le_sum_of_squares.symm, h.norm_bound_operator_action⟩
theorem exists_coprime_sum_witnesses (h : a ≠ b) : ∃ c d, CoprimeSumHypotheses a b c d :=
  ⟨a + b + 1, a + b + 2, by constructor <;> omega⟩

private theorem CoprimeSumHypotheses.eval_ne_zero_iff_eventually (h : CoprimeSumHypotheses a b c d) : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    b ≠ a ∧ c ≠ a ∧ d ≠ a ∧ c ≠ b ∧ d ≠ b ∧ d ≠ c := by
  obtain ⟨_, _, _, _, _, _⟩ := h
  omega

def residue_fiber_index (q : ZMod (p ^ (m + 1))) (a b c d : ℕ) : fib_100 p m := update_index_pair c (q • lie_preservation_equations a) * update_index_pair d (q • lie_preservation_equations b)

theorem paired_transvection_apply_1 (h : CoprimeSumHypotheses a b c d) (v : weighted_polynomial_submodule_of_lattice_pairs p m) :
    (residue_fiber_index q a b c d).1 v = v + (v c * q) • lie_preservation_equations a + (v d * q) • lie_preservation_equations b := by
  simp [residue_fiber_index, group_mul_apply, transvection_apply_1, Finsupp.erase_single_ne, Finsupp.single_apply, h.eval_ne_zero_iff_eventually]
  module

theorem update_pair_product (h : CoprimeSumHypotheses a b c d) :
    update_index_pair a (lie_preservation_equations b) * update_index_pair c (lie_preservation_equations d) * residue_fiber_index q a b c d =
      residue_fiber_index q a b c d * (update_index_pair a (lie_preservation_equations b) * update_index_pair c (lie_preservation_equations d)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [group_mul_apply, paired_transvection_apply_1 h, transvection_apply_1, Finsupp.erase_single_ne, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne, smul_eq_mul, mul_one,
    mul_zero, add_zero, h.eval_ne_zero_iff_eventually, ne_eq, not_false_eq_true]
  module

theorem linearized_chart_sup_formula (h : CoprimeSumHypotheses a b c d) :
    aeval_preserves_congruence (residue_fiber_index ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (normalized_coordinate_ratio 0 c d s) =
    map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) ^ i • (lie_preservation_equations a + s • lie_preservation_equations b) + (lie_preservation_equations c + s • lie_preservation_equations d)) ⊔
      map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • lie_preservation_equations b + (p : ZMod (p ^ (m + 1))) • lie_preservation_equations d) := by
  rw [chart_sup_of_prime_smul, transform_sup_1, linearized_chart_equivariant, linearized_chart_equivariant, paired_transvection_apply_1 h, paired_transvection_apply_1 h]
  congr 2 <;> simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, h.eval_ne_zero_iff_eventually, ne_eq,
    not_false_eq_true] <;> module

theorem map_normalized_coordinate_ratio (h : CoprimeSumHypotheses a b c d) :
    ((aeval_preserves_congruence (residue_fiber_index ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (normalized_coordinate_ratio 0 c d s)).map (proj_comp_smul_add c)).map (proj_comp_smul_add d) =
      normalized_coordinate_ratio i a b s := by
  rw [linearized_chart_sup_formula h, chart_sup_of_prime_smul]
  simp only [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3 <;> simp [proj_comp_smul_add, Finsupp.single_apply, h.eval_ne_zero_iff_eventually] <;> module

theorem span_sup_invariant_under_add (h : v ∈ N) : map_aeval_eq_zero_of_ker_le (u + v) ⊔ N = map_aeval_eq_zero_of_ker_le u ⊔ N :=
  le_antisymm
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self u) h)) le_sup_right)
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (by
      simpa using Submodule.sub_mem_sup (Submodule.mem_span_singleton_self (u + v)) h))
      le_sup_right)

theorem coordinate_join_annihilator (h : CoprimeSumHypotheses a b c d) :
    aeval_preserves_congruence (residue_fiber_index ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (normalized_coordinate_ratio 0 c d s) ⊔ exi_101 1 c d =
      normalized_coordinate_ratio i a b s ⊔ exi_101 1 c d := by
  have h1 : lie_preservation_equations c + s • lie_preservation_equations d ∈ exi_101 1 c d := chart_membership_via_linear_combination.2 ⟨1, s, by simp⟩
  have h2 : (p : ZMod (p ^ (m + 1))) • lie_preservation_equations d ∈ exi_101 1 c d :=
    chart_membership_via_linear_combination.2 ⟨0, p, by rw [zero_smul, zero_add]; exact congrArg _ (one_smul _ _)⟩
  rw [linearized_chart_sup_formula h, chart_sup_of_prime_smul, sup_assoc, span_sup_invariant_under_add h2, sup_left_comm, span_sup_invariant_under_add h1, sup_left_comm,
    ← sup_assoc]

theorem prime_pow_dvd_of_mul_eq_zero (hi : i ≤ m + 1) (h : q * (p : ZMod (p ^ (m + 1))) ^ i = 0) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) ∣ q := by
  have : p ^ (m + 1 - i) * p ^ i ∣ q.val * p ^ i := by
    rw [pow_sub_mul_pow p hi]
    exact (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast [ZMod.natCast_zmod_val]; exact h)
  obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_right (pow_pos (Fact.out : p.Prime).pos i) this
  exact ⟨t, by rw [← ZMod.natCast_zmod_val q, ht]; push_cast; rfl⟩

theorem annihilator_prime_power (h : CoprimeSumHypotheses a b c d) (hi : i ≤ m) :
    aeval_preserves_congruence (residue_fiber_index ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (normalized_coordinate_ratio 0 c d s) ⊓ exi_101 1 c d =
      exi_101 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d := by
  have hP : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
    exact_mod_cast ZMod.natCast_self (p ^ (m + 1))
  have hQP : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * (p : ZMod (p ^ (m + 1))) ^ i = 0 := by
    rw [pow_sub_mul_pow _ (by omega), hP]
  have hQ : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) = (p : ZMod (p ^ (m + 1))) ^ (m - i) * p := by
    rw [← pow_succ]; congr 1; omega
  have h2 : (p : ZMod (p ^ (m + 1))) ^ (m - i) * (p : ZMod (p ^ (m + 1))) ^ (i + 1) = 0 := by
    rw [← pow_add, show m - i + (i + 1) = m + 1 by omega, hP]
  rw [linearized_chart_sup_formula h]
  refine le_antisymm ?_ (le_inf (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
    (chart_membership_via_linear_combination.2 ⟨p ^ (m + 1 - i), -(s * p ^ (m - i)), by
      linear_combination (norm := module) hQP • (lie_preservation_equations a + s • lie_preservation_equations b) - h2 • (s • lie_preservation_equations b) +
        hQ • (s • lie_preservation_equations d)⟩))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (chart_membership_via_linear_combination.2 ⟨0, p ^ (m - i), by
      linear_combination (norm := module) h2 • lie_preservation_equations b - hQ • lie_preservation_equations d⟩))) unit_annihilator_bound)
  rintro w ⟨hw, hw'⟩
  obtain ⟨x, y, rfl⟩ := chart_membership_via_linear_combination.1 hw
  have ha := congrArg (· a) ((mem_annihilator_iff_coordinate_expansion h.cd).1 hw')
  have hb := congrArg (· b) ((mem_annihilator_iff_coordinate_expansion h.cd).1 hw')
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, h.eval_ne_zero_iff_eventually, ne_eq,
    not_false_eq_true] at ha hb
  obtain ⟨x', rfl⟩ := prime_pow_dvd_of_mul_eq_zero (by omega) ha.symm
  obtain ⟨z, hz⟩ := prime_pow_dvd_of_mul_eq_zero (i := i)
    (q := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x' * s + y * (p : ZMod (p ^ (m + 1))))
    (by omega) (by linear_combination -hb)
  exact chart_membership_via_linear_combination.2 ⟨x', z, by linear_combination (norm := module) -(hz • lie_preservation_equations d) -
    hz • ((p : ZMod (p ^ (m + 1))) ^ i • lie_preservation_equations b) - hQP • (z • lie_preservation_equations b + x' • lie_preservation_equations a)⟩

theorem unit_annihilator_eq (h : CoprimeSumHypotheses a b c d) : (normalized_coordinate_ratio i a b s ⊔ exi_101 q c d) ⊓ exi_101 1 c d = exi_101 q c d := by
  rw [sup_comm, sup_inf_assoc_of_le _ unit_annihilator_bound, disjoint_iff.1
    ((weighted_bound_inf h.cd).disjoint.symm.mono_left
      (le_inf (coordinate_ratio_le_hyp h.ac.symm h.eval_eq_zero_of_aeval_eq_zero_of_indep.symm) (coordinate_ratio_le_hyp h.ad.symm h.norm_sq_mul_pow_le_sum_of_squares.symm))), sup_bot_eq]

end Ari_102.Pri_101.ResidueCoordinateRatios
