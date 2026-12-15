module

public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.AevalPreservesCongruence_M00706

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace Ari_102.Pri_101.ResidueCoordinateRatios
open Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {a b c d i : ℕ} {k : ℕ →₀ ℤ} {N N' : WeightedIrreducibilityBounds p m} {u v : weighted_polynomial_submodule_of_lattice_pairs p m}
  {s q : ZMod (p ^ (m + 1))}

theorem group_mul_apply (g g' : fib_100 p m) (v : weighted_polynomial_submodule_of_lattice_pairs p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem linearized_chart_equivariant (g : fib_100 p m) (v : weighted_polynomial_submodule_of_lattice_pairs p m) : aeval_preserves_congruence g (map_aeval_eq_zero_of_ker_le v) = map_aeval_eq_zero_of_ker_le (g.1 v) := by
  rw [map_aeval_eq_zero_of_ker_le, map_span_eq_span_image, Set.image_singleton]

theorem update_index_fixes_zero_coordinate (u : weighted_polynomial_submodule_of_lattice_pairs p m) (h : v a = 0) : (update_index_pair a u).1 v = v := by rw [transvection_apply_1, h, zero_smul, add_zero]

theorem updated_index_fixed_of_le (u : weighted_polynomial_submodule_of_lattice_pairs p m) (h : N ≤ hyp 1 a) : aeval_preserves_congruence (update_index_pair a u) N = N := by
  ext v
  refine ⟨?_, fun wed_100 => ⟨v, wed_100, update_index_fixes_zero_coordinate u (mem_hyp_one_iff_1.1 (h wed_100))⟩⟩
  rintro ⟨w, hw, rfl⟩
  exact (update_index_fixes_zero_coordinate u (mem_hyp_one_iff_1.1 (h hw))).symm ▸ hw

theorem update_index_neg_eq_inv (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) : update_index_pair a (-u) = (update_index_pair a u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← update_index_pair_add, neg_add_cancel, update_index_pair_identity])

theorem update_index_preserves_submodule (h : ∀ v ∈ N, v a • u.erase a ∈ N) : aeval_preserves_congruence (update_index_pair a u) N = N := by
  refine le_antisymm ?_ fun v wed_100 => ⟨(update_index_pair a (-u)).1 v, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact N.add_mem hw (h w hw)
  · rw [transvection_apply_1, Finsupp.erase_neg, smul_neg]
    exact N.add_mem wed_100 (N.neg_mem (h v wed_100))
  · change (update_index_pair a u * update_index_pair a (-u)).1 v = v
    rw [update_index_neg_eq_inv, mul_inv_cancel]; rfl

theorem mem_weight_space_iff_support {w : ℤ} : v ∈ weighted_bounds_of_coefficients p m k w ↔ ∀ l, k l ≠ w → v l = 0 := Finsupp.mem_supported' _ _

theorem update_preserves_fiber_exponents (h : k b = k a) (q : ZMod (p ^ (m + 1))) :
    fiber_exponent_relation (update_index_pair a (q • lie_preservation_equations b : weighted_polynomial_submodule_of_lattice_pairs p m)) k k := fun w => by
  refine update_index_preserves_submodule fun v wed_100 => mem_weight_space_iff_support.2 fun l hl => ?_
  by_cases ha : k a = w
  · have : l ≠ b := fun e => hl (by rw [e, h, ha])
    simp [Finsupp.erase_apply, this]
  · simp [mem_weight_space_iff_support.1 wed_100 a ha]

theorem integer_weight_of_coefficient_bounds {w : ℤ} (h : N ≤ weighted_bounds_of_coefficients p m k w) : finsupp_integer_weight_compatibility k N :=
  le_antisymm (le_iSup_of_le w (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem integer_weight_condition_sup (h : finsupp_integer_weight_compatibility k N) (h' : finsupp_integer_weight_compatibility k N') : finsupp_integer_weight_compatibility k (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · exact h.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left)
  · exact h'.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right)

theorem single_satisfies_weight_bound (h : N ≤ hyp 1 a) : finsupp_integer_weight_compatibility (Finsupp.single a 1) N := by
  refine integer_weight_of_coefficient_bounds (w := 0) fun v wed_100 => mem_weight_space_iff_support.2 fun l hl => ?_
  obtain rfl : a = l := by_contra fun e => hl (Finsupp.single_eq_of_ne (Ne.symm e))
  exact mem_hyp_one_iff_1.1 (h wed_100)

theorem height_condition_smul_chart (k : ℕ →₀ ℤ) (q : ZMod (p ^ (m + 1))) (a : ℕ) : finsupp_integer_weight_compatibility k (map_aeval_eq_zero_of_ker_le (q • lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
  refine integer_weight_of_coefficient_bounds (w := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (mem_weight_space_iff_support.2 fun l hl => ?_))
  have : l ≠ a := fun e => hl (by rw [e])
  simp [this]

theorem chart_sup_of_prime_smul (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : normalized_coordinate_ratio i a b s =
    map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) ^ i • (lie_preservation_equations a + s • lie_preservation_equations b)) ⊔ map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • lie_preservation_equations b) := by
  simp only [normalized_coordinate_ratio, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem linearized_chart_fg (v : weighted_polynomial_submodule_of_lattice_pairs p m) : (map_aeval_eq_zero_of_ker_le v).FG := Submodule.fg_span_singleton v
theorem normalized_coordinate_ratio_fg (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : (normalized_coordinate_ratio i a b s).FG := (linearized_chart_fg _).sup (linearized_chart_fg _)
theorem other_chart_le_hyperplane (h : v c = 0) : map_aeval_eq_zero_of_ker_le v ≤ hyp 1 c := (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp_one_iff_1.2 h)
theorem coordinate_ratio_le_hyp (ha : c ≠ a) (hb : c ≠ b) : normalized_coordinate_ratio i a b s ≤ hyp 1 c :=
  sup_le (other_chart_le_hyperplane (by simp [ha, hb])) (other_chart_le_hyperplane (by simp [hb]))

theorem normalized_ratio_zero_weight (k : ℕ →₀ ℤ) : finsupp_integer_weight_compatibility k (normalized_coordinate_ratio i a b (0 : ZMod (p ^ (m + 1)))) := by
  rw [chart_sup_of_prime_smul, zero_smul, add_zero]
  exact integer_weight_condition_sup (height_condition_smul_chart _ _ _) (height_condition_smul_chart _ _ _)

theorem normalized_ratio_translate (h : a ≠ b) (s q : ZMod (p ^ (m + 1))) :
    aeval_preserves_congruence (update_index_pair a (q • lie_preservation_equations b)) (normalized_coordinate_ratio i a b s) = normalized_coordinate_ratio i a b (s + q) := by
  have e : (lie_preservation_equations a + s • lie_preservation_equations b : weighted_polynomial_submodule_of_lattice_pairs p m) a = 1 := by simp [h]
  rw [chart_sup_of_prime_smul, chart_sup_of_prime_smul, transform_sup_1, linearized_chart_equivariant, linearized_chart_equivariant, map_smul, map_smul, update_index_fixes_zero_coordinate (v := lie_preservation_equations b) _ (by simp [h]), transvection_apply_1, e,
    one_smul, Finsupp.erase_of_notMem_support (by simp [h]), add_smul, add_assoc]

def exi_101 (q : ZMod (p ^ (m + 1))) (c d : ℕ) : WeightedIrreducibilityBounds p m := map_aeval_eq_zero_of_ker_le (q • lie_preservation_equations c) ⊔ map_aeval_eq_zero_of_ker_le (q • lie_preservation_equations d)

theorem annihilator_fg : (exi_101 q c d).FG := (linearized_chart_fg _).sup (linearized_chart_fg _)
theorem integer_weight_annihilator (k : ℕ →₀ ℤ) : finsupp_integer_weight_compatibility k (exi_101 q c d) := integer_weight_condition_sup (height_condition_smul_chart _ _ _) (height_condition_smul_chart _ _ _)
theorem annihilator_le_hyp (hc : a ≠ c) (hd : a ≠ d) : exi_101 q c d ≤ hyp 1 a :=
  sup_le (other_chart_le_hyperplane (by simp [hc])) (other_chart_le_hyperplane (by simp [hd]))
theorem chart_membership_via_linear_combination {w : weighted_polynomial_submodule_of_lattice_pairs p m} : w ∈ map_aeval_eq_zero_of_ker_le u ⊔ map_aeval_eq_zero_of_ker_le v ↔ ∃ x y : ZMod (p ^ (m + 1)), x • u + y • v = w := by
  rw [← Submodule.span_insert, Submodule.mem_span_pair]
theorem unit_annihilator_bound : exi_101 q c d ≤ exi_101 1 c d := by
  simp only [exi_101, one_smul]
  exact sup_le_sup (Submodule.span_singleton_smul_le _ _ _) (Submodule.span_singleton_smul_le _ _ _)

theorem mem_annihilator_iff_coordinate_expansion (h : c ≠ d) : v ∈ exi_101 1 c d ↔ v c • lie_preservation_equations c + v d • lie_preservation_equations d = v := by
  simp only [exi_101, one_smul, chart_membership_via_linear_combination]
  refine ⟨?_, fun e => ⟨_, _, e⟩⟩
  rintro ⟨x, y, rfl⟩
  simp [h, h.symm]

theorem weighted_bound_inf (h : c ≠ d) : IsCompl (exi_101 1 c d : WeightedIrreducibilityBounds p m) (hyp 1 c ⊓ hyp 1 d) := by
  refine ⟨Submodule.disjoint_def.2 fun v wed_100 hv' => ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rw [← (mem_annihilator_iff_coordinate_expansion h).1 wed_100, mem_hyp_one_iff_1.1 hv'.1, mem_hyp_one_iff_1.1 hv'.2, zero_smul, zero_smul, add_zero]
  · refine Submodule.mem_sup.2 ⟨v c • lie_preservation_equations c + v d • lie_preservation_equations d, ?_, v - (v c • lie_preservation_equations c + v d • lie_preservation_equations d), ⟨?_, ?_⟩, by abel⟩
    · exact (mem_annihilator_iff_coordinate_expansion h).2 (by simp [h, h.symm])
    · exact mem_hyp_one_iff_1.2 (by simp [h])
    · exact mem_hyp_one_iff_1.2 (by simp [h.symm])

theorem homogeneous_base_change_apply (c d i : ℕ) : (exi_101 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d : WeightedIrreducibilityBounds p m) =
    ⨆ l ∈ ({c, d} : Finset ℕ), homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq 1 l) i := by
  rw [Finset.iSup_insert, Finset.iSup_singleton]; rfl

theorem map_annihilator_eq (h : c ≠ d) : aeval_preserves_congruence (update_index_pair c (lie_preservation_equations d)) (exi_101 q c d) = exi_101 q c d := by
  refine update_index_preserves_submodule fun v wed_100 => ?_
  obtain ⟨x, y, rfl⟩ := chart_membership_via_linear_combination.1 wed_100
  exact chart_membership_via_linear_combination.2 ⟨0, x, by simp [h]⟩

structure CoprimeSumHypotheses (a b c d : ℕ) : Prop where
  norm_bound_operator_action : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  eval_eq_zero_of_aeval_eq_zero_of_indep : b ≠ c
  norm_sq_mul_pow_le_sum_of_squares : b ≠ d
  cd : c ≠ d

theorem CoprimeSumHypotheses.symm (h : CoprimeSumHypotheses a b c d) : CoprimeSumHypotheses c d a b := ⟨h.cd, h.ac.symm, h.eval_eq_zero_of_aeval_eq_zero_of_indep.symm, h.ad.symm, h.norm_sq_mul_pow_le_sum_of_squares.symm, h.norm_bound_operator_action⟩
theorem exists_coprime_sum_witnesses (h : a ≠ b) : ∃ c d, CoprimeSumHypotheses a b c d :=
  ⟨a + b + 1, a + b + 2, h, by omega, by omega, by omega, by omega, by omega⟩

def residue_fiber_index (q : ZMod (p ^ (m + 1))) (a b c d : ℕ) : fib_100 p m := update_index_pair c (q • lie_preservation_equations a) * update_index_pair d (q • lie_preservation_equations b)

theorem paired_transvection_apply_1 (h : CoprimeSumHypotheses a b c d) (v : weighted_polynomial_submodule_of_lattice_pairs p m) :
    (residue_fiber_index q a b c d).1 v = v + (v c * q) • lie_preservation_equations a + (v d * q) • lie_preservation_equations b := by
  obtain ⟨norm_bound_operator_action, ac, ad, eval_eq_zero_of_aeval_eq_zero_of_indep, norm_sq_mul_pow_le_sum_of_squares, cd⟩ := h
  rw [residue_fiber_index, group_mul_apply, transvection_apply_1, transvection_apply_1, Finsupp.erase_of_notMem_support (by simp [norm_sq_mul_pow_le_sum_of_squares.symm]),
    Finsupp.erase_of_notMem_support (by simp [ac.symm])]
  have e : (v + v d • q • lie_preservation_equations b : weighted_polynomial_submodule_of_lattice_pairs p m) c = v c := by simp [eval_eq_zero_of_aeval_eq_zero_of_indep.symm]
  rw [e, mul_smul, mul_smul, add_right_comm]

theorem update_pair_product (h : CoprimeSumHypotheses a b c d) :
    update_index_pair a (lie_preservation_equations b) * update_index_pair c (lie_preservation_equations d) * residue_fiber_index q a b c d = residue_fiber_index q a b c d * (update_index_pair a (lie_preservation_equations b) * update_index_pair c (lie_preservation_equations d)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [group_mul_apply, paired_transvection_apply_1 h, transvection_apply_1]
  obtain ⟨norm_bound_operator_action, ac, ad, eval_eq_zero_of_aeval_eq_zero_of_indep, norm_sq_mul_pow_le_sum_of_squares, cd⟩ := h
  rw [Finsupp.erase_of_notMem_support (f := lie_preservation_equations b) (by simp [norm_bound_operator_action]),
    Finsupp.erase_of_notMem_support (f := lie_preservation_equations d) (by simp [cd])]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, ac, eval_eq_zero_of_aeval_eq_zero_of_indep, norm_sq_mul_pow_le_sum_of_squares, norm_bound_operator_action.symm,
    ad.symm, cd.symm, ite_true, ite_false, smul_eq_mul]
  module

theorem linearized_chart_sup_formula (h : CoprimeSumHypotheses a b c d) : aeval_preserves_congruence (residue_fiber_index ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (normalized_coordinate_ratio 0 c d s) =
    map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) ^ i • (lie_preservation_equations a + s • lie_preservation_equations b) + (lie_preservation_equations c + s • lie_preservation_equations d)) ⊔
      map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • lie_preservation_equations b + (p : ZMod (p ^ (m + 1))) • lie_preservation_equations d) := by
  rw [chart_sup_of_prime_smul, transform_sup_1, linearized_chart_equivariant, linearized_chart_equivariant, paired_transvection_apply_1 h, paired_transvection_apply_1 h]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, h.cd, h.cd.symm, ite_true, ite_false,
    smul_eq_mul]
  congr 2 <;> module

theorem map_normalized_coordinate_ratio (h : CoprimeSumHypotheses a b c d) :
    ((aeval_preserves_congruence (residue_fiber_index ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (normalized_coordinate_ratio 0 c d s)).map (proj_comp_smul_add c)).map (proj_comp_smul_add d) = normalized_coordinate_ratio i a b s := by
  rw [linearized_chart_sup_formula h, chart_sup_of_prime_smul]
  simp only [Submodule.map_sup, map_aeval_eq_zero_of_ker_le, Submodule.map_span, Set.image_singleton]
  obtain ⟨norm_bound_operator_action, ac, ad, eval_eq_zero_of_aeval_eq_zero_of_indep, norm_sq_mul_pow_le_sum_of_squares, cd⟩ := h
  congr 3 <;> simp [proj_comp_smul_add, ac.symm, ad.symm, eval_eq_zero_of_aeval_eq_zero_of_indep.symm, norm_sq_mul_pow_le_sum_of_squares.symm, cd, cd.symm]
  abel

theorem span_sup_invariant_under_add (h : v ∈ N) : map_aeval_eq_zero_of_ker_le (u + v) ⊔ N = map_aeval_eq_zero_of_ker_le u ⊔ N := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) h
  · simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self (u + v)) (N.neg_mem h)

theorem coordinate_join_annihilator (h : CoprimeSumHypotheses a b c d) :
    aeval_preserves_congruence (residue_fiber_index ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (normalized_coordinate_ratio 0 c d s) ⊔ exi_101 1 c d = normalized_coordinate_ratio i a b s ⊔ exi_101 1 c d := by
  rw [linearized_chart_sup_formula h, chart_sup_of_prime_smul, sup_sup_distrib_right, sup_sup_distrib_right (c := exi_101 1 c d), span_sup_invariant_under_add, span_sup_invariant_under_add]
  · exact chart_membership_via_linear_combination.2 ⟨0, p, by simp⟩
  · exact chart_membership_via_linear_combination.2 ⟨1, s, by simp⟩

theorem prime_pow_dvd_of_mul_eq_zero (hi : i ≤ m + 1) (h : q * (p : ZMod (p ^ (m + 1))) ^ i = 0) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) ∣ q := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, rfl⟩ := ZMod.natCast_zmod_surjective q
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← Nat.sub_add_cancel hi, pow_add,
    Nat.mul_dvd_mul_iff_right (pow_pos hp.pos i)] at h
  exact_mod_cast Nat.cast_dvd_cast (α := ZMod (p ^ (m + 1))) h

theorem mixed_pow_eq_zero_of_ideal_pow_eq_bot (hi : i ≤ m + 1) : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * p ^ i = 0 := by
  rw [← pow_add, Nat.sub_add_cancel hi, ← Nat.cast_pow, ZMod.natCast_self]

theorem annihilator_prime_power (h : CoprimeSumHypotheses a b c d) (hi : i ≤ m) :
    aeval_preserves_congruence (residue_fiber_index ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (normalized_coordinate_ratio 0 c d s) ⊓ exi_101 1 c d =
      exi_101 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d := by
  have z := mixed_pow_eq_zero_of_ideal_pow_eq_bot (p := p) (hi.trans m.le_succ)
  have e : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) = p ^ (m - i) * p := by rw [← pow_succ, Nat.sub_add_comm hi]
  rw [linearized_chart_sup_formula h]
  refine le_antisymm ?_ (le_inf (sup_le ?_ ?_) unit_annihilator_bound)
  · rintro v ⟨wed_100, hC⟩
    obtain ⟨x, y, rfl⟩ := chart_membership_via_linear_combination.1 wed_100
    have ha := mem_hyp_one_iff_1.1 (annihilator_le_hyp h.ac h.ad hC)
    have hb := mem_hyp_one_iff_1.1 (annihilator_le_hyp h.eval_eq_zero_of_aeval_eq_zero_of_indep h.norm_sq_mul_pow_le_sum_of_squares hC)
    obtain ⟨norm_bound_operator_action, ac, ad, eval_eq_zero_of_aeval_eq_zero_of_indep, norm_sq_mul_pow_le_sum_of_squares, cd⟩ := h
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, norm_bound_operator_action, norm_bound_operator_action.symm, ac.symm,
      ad.symm, eval_eq_zero_of_aeval_eq_zero_of_indep.symm, norm_sq_mul_pow_le_sum_of_squares.symm, ite_true, ite_false, smul_eq_mul] at ha hb
    have ha' : x * p ^ i = 0 := by linear_combination ha
    have hb' : (x * s + y * p) * p ^ i = 0 := by linear_combination hb
    obtain ⟨x', hx⟩ := prime_pow_dvd_of_mul_eq_zero (hi.trans m.le_succ) ha'
    obtain ⟨y', hy⟩ := prime_pow_dvd_of_mul_eq_zero (hi.trans m.le_succ) hb'
    refine chart_membership_via_linear_combination.2 ⟨x', y', ?_⟩
    linear_combination (norm := module) -hx • lie_preservation_equations c - hy • lie_preservation_equations d - ha' • lie_preservation_equations a - hb' • lie_preservation_equations b
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (chart_membership_via_linear_combination.2 ⟨p ^ (m + 1 - i), -(s * p ^ (m - i)), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm := module) z • lie_preservation_equations a
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (chart_membership_via_linear_combination.2 ⟨0, p ^ (m - i), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm := module) z • lie_preservation_equations b

theorem unit_annihilator_eq (h : CoprimeSumHypotheses a b c d) : (normalized_coordinate_ratio i a b s ⊔ exi_101 q c d) ⊓ exi_101 1 c d = exi_101 q c d := by
  have e : normalized_coordinate_ratio i a b s ⊓ exi_101 1 c d = ⊥ := ((weighted_bound_inf h.cd).disjoint.symm.mono_left
    (le_inf (coordinate_ratio_le_hyp h.ac.symm h.eval_eq_zero_of_aeval_eq_zero_of_indep.symm) (coordinate_ratio_le_hyp h.ad.symm h.norm_sq_mul_pow_le_sum_of_squares.symm))).eq_bot
  rw [sup_comm, sup_inf_assoc_of_le _ unit_annihilator_bound, e, sup_bot_eq]

end Ari_102.Pri_101.ResidueCoordinateRatios
