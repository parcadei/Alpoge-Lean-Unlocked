module

public import P.InvariantSpanningFamily_M53186
public import P.MapAevalEqZeroOfKerLe_M05139

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {j d : ℕ} {g g' : fib_100 p j} {s s' : Finset ℕ} {AnalyticParametrization h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)}

namespace PrimeMeasureTheory_1
theorem effective_bound_of_prime_power_window (p j : ℕ) [hp : Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  hp.out.two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

def exists_multiple_of_eigenvalue_mem : fib_100 p j →* finitary_linear_group (ZMod p) := (exists_surjective_reduction_mod_prime (p := p) (n := j)).choose
theorem reduce_finsupp_commutes (g : fib_100 p j) (a : weighted_polynomial_submodule_of_lattice_pairs p j) : (exists_multiple_of_eigenvalue_mem g).1 (reduce_finsupp_mod_prime a) = reduce_finsupp_mod_prime (g.1 a) :=
  (exists_surjective_reduction_mod_prime (p := p) (n := j)).choose_spec.2.1 g a
theorem exists_common_number_field {h : finitary_linear_group (ZMod p)} (hh : finitary_linear_group.GeneratedFunctionAlgebra h d) : ∃ g : fib_100 p j, exists_multiple_of_eigenvalue_mem g = h ∧ finitary_linear_group.GeneratedFunctionAlgebra g d :=
  (exists_surjective_reduction_mod_prime (p := p) (n := j)).choose_spec.2.2 h d hh

theorem digit_nat_cast (n : ℕ) : admissible_ray_of_local_bounds p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [admissible_ray_of_local_bounds, pow_zero, Nat.div_one, ZMod.val_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero))
theorem reduce_lift_val (x : ZMod p) : admissible_ray_of_local_bounds p 0 (x.val : ZMod (p ^ (j + 1))) = x := by
  rw [digit_nat_cast, ZMod.natCast_zmod_val]
theorem reduce_finsupp_mod_prime_apply (a : weighted_polynomial_submodule_of_lattice_pairs p j) (l : ℕ) : reduce_finsupp_mod_prime a l = admissible_ray_of_local_bounds p 0 (a l) := rfl
theorem reduce_lie_equation (l : ℕ) : reduce_finsupp_mod_prime (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p j) = Finsupp.single l 1 := by
  rw [reduce_finsupp_mod_prime, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p ^ (j + 1))), digit_nat_cast, Nat.cast_one]
theorem reduce_finsupp_mod_prime_add (a b : weighted_polynomial_submodule_of_lattice_pairs p j) : reduce_finsupp_mod_prime (a + b) = reduce_finsupp_mod_prime a + reduce_finsupp_mod_prime b := Finsupp.ext fun _ => residue_digit_zero_add _ _
theorem reduce_finsupp_smul_1 (c : ZMod (p ^ (j + 1))) (a : weighted_polynomial_submodule_of_lattice_pairs p j) : reduce_finsupp_mod_prime (c • a) = admissible_ray_of_local_bounds p 0 c • reduce_finsupp_mod_prime a :=
  Finsupp.ext fun _ => residue_zero_mul _ _
theorem injective_reduce_finsupp_mod_prime : Function.Surjective (reduce_finsupp_mod_prime : weighted_polynomial_submodule_of_lattice_pairs p j → finite_coordinate_space p) := fun v =>
  ⟨v.mapRange (fun x => (x.val : ZMod (p ^ (j + 1)))) (by simp), Finsupp.ext fun l => reduce_lift_val (v l)⟩
theorem reduce_finsupp_mem_span {a : weighted_polynomial_submodule_of_lattice_pairs p j} (h : a.support ⊆ s) : reduce_finsupp_mod_prime a ∈ map_aeval_eq_zero_of_ker_le (ZMod p) s :=
  exists_finite_eval_expansion.2 (Finsupp.support_mapRange.trans h)
theorem reduce_single_eq (g : fib_100 p j) (l : ℕ) : (exists_multiple_of_eigenvalue_mem g).1 (Finsupp.single l 1) = reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g l) := by
  rw [← reduce_finsupp_commutes, reduce_lie_equation]
theorem reduce_fiber_coordinate_ne_zero (g : fib_100 p j) (l : ℕ) : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g l) ≠ 0 := by
  rw [← reduce_single_eq]
  simp
theorem generated_algebra_of_eigenvalue_multiple (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : finitary_linear_group.GeneratedFunctionAlgebra (exists_multiple_of_eigenvalue_mem g) d :=
  ⟨fun l hl => by rw [reduce_single_eq, exists_fraction_of_adjoin_eq, hg.1 l hl, reduce_lie_equation],
    fun l hl => by rw [reduce_single_eq]; exact exists_finite_eval_expansion.1 (reduce_finsupp_mem_span (hg.2 l hl))⟩
theorem absolute_value_bound_mono {d d' : ℕ} (h : d ≤ d') : period_map_absolute_value_bound p d ≤ period_map_absolute_value_bound p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))

theorem invariant_spanning_family_iff : InvariantSpanningFamily g s d AnalyticParametrization ↔
    finitary_linear_group.GeneratedFunctionAlgebra g d ∧ s ⊆ Finset.range d ∧ AnalyticParametrization = (map_aeval_eq_zero_of_ker_le (ZMod p) s).map (exists_multiple_of_eigenvalue_mem g).1.toLinearMap := by
  simp only [InvariantSpanningFamily, linearized_chart_eq_span, Submodule.map_span, Set.image_image, LinearEquiv.coe_coe, reduce_single_eq]
theorem invariant_spanning_family_of_generation (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : InvariantSpanningFamily g (Finset.range d) d (period_map_absolute_value_bound p d) :=
  invariant_spanning_family_iff.2 ⟨hg, subset_rfl, (linearized_chart_map_eq_self (generated_algebra_of_eigenvalue_multiple hg)).symm⟩
theorem empty_invariant_span (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : InvariantSpanningFamily g ∅ d ⊥ := ⟨hg, Finset.empty_subset _, by simp⟩
theorem singleton_generated_family (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {i : ℕ} (hi : i < d) :
    InvariantSpanningFamily g {i} d (Submodule.span (ZMod p) {reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g i)}) := ⟨hg, by simpa using hi, by simp⟩
end PrimeMeasureTheory_1
open PrimeMeasureTheory_1

namespace InvariantSpanningFamily
theorem finrank_eq_card_of_spanning (h : InvariantSpanningFamily g s d AnalyticParametrization) : Module.finrank (ZMod p) AnalyticParametrization = s.card := by
  rw [(invariant_spanning_family_iff.1 h).2.2, LinearEquiv.finrank_map_eq, finrank_scalar_extension]
theorem mono (h : InvariantSpanningFamily g s d AnalyticParametrization) {d' : ℕ} (hd : d ≤ d') : InvariantSpanningFamily g s d' AnalyticParametrization :=
  ⟨generated_function_algebra_mono h.1 hd, h.2.1.trans (Finset.range_mono hd), h.2.2⟩
theorem ana_100 (h : InvariantSpanningFamily g s d AnalyticParametrization) (h' : InvariantSpanningFamily g s' d h_arg_12193) : InvariantSpanningFamily g (s ∪ s') d (AnalyticParametrization ⊔ h_arg_12193) := by
  refine invariant_spanning_family_iff.2 ⟨h.1, Finset.union_subset h.2.1 h'.2.1, ?_⟩
  rw [(invariant_spanning_family_iff.1 h).2.2, (invariant_spanning_family_iff.1 h').2.2, ← Submodule.map_sup, ← Finsupp.supported_union,
    ← Finset.coe_union]
theorem log_quadratic_bound (h : InvariantSpanningFamily g s d AnalyticParametrization) (h' : InvariantSpanningFamily g s' d h_arg_12193) : InvariantSpanningFamily g (s ∩ s') d (AnalyticParametrization ⊓ h_arg_12193) := by
  refine invariant_spanning_family_iff.2 ⟨h.1, Finset.inter_subset_left.trans h.2.1, ?_⟩
  rw [(invariant_spanning_family_iff.1 h).2.2, (invariant_spanning_family_iff.1 h').2.2, ← Submodule.map_inf _ (exists_multiple_of_eigenvalue_mem g).1.injective,
    ← Finsupp.supported_inter, ← Finset.coe_inter]
theorem move (h : InvariantSpanningFamily g s d AnalyticParametrization) (hg : finitary_linear_group.GeneratedFunctionAlgebra g' d) (e : ∀ a, reduce_finsupp_mod_prime a ∈ AnalyticParametrization ↔ reduce_finsupp_mod_prime (g'.1 a) ∈ h_arg_12193) :
    InvariantSpanningFamily (g' * g) s d h_arg_12193 := by
  refine invariant_spanning_family_iff.2 ⟨generated_function_algebra_mul hg h.1, h.2.1, Submodule.ext fun v => ?_⟩
  obtain ⟨a, rfl⟩ := injective_reduce_finsupp_mod_prime (j := j) v
  obtain ⟨a, rfl⟩ := g'.1.surjective a
  rw [← e, (invariant_spanning_family_iff.1 h).2.2, ← reduce_finsupp_commutes, map_mul]
  exact exists_congr fun x => and_congr_right fun _ => (exists_multiple_of_eigenvalue_mem g').1.injective.eq_iff.symm
end InvariantSpanningFamily

theorem invariant_span_union {AnalyticParametrization h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)} {d : ℕ} (h : AnalyticParametrization ≤ period_map_absolute_value_bound p d) (h' : h_arg_12193 ≤ period_map_absolute_value_bound p d) :
    ∃ (g : fib_100 p j) (s s' : Finset ℕ), InvariantSpanningFamily g s d AnalyticParametrization ∧ InvariantSpanningFamily g s' d h_arg_12193 ∧ InvariantSpanningFamily g (s ∪ s') d (AnalyticParametrization ⊔ h_arg_12193) ∧
      InvariantSpanningFamily g (s ∩ s') d (AnalyticParametrization ⊓ h_arg_12193) := by
  obtain ⟨k, s, s', hk, hs, hs', e, e'⟩ := exists_generated_algebra_range h h'
  obtain ⟨g, rfl, hg⟩ := exists_common_number_field (j := j) hk
  have a := invariant_spanning_family_iff.2 ⟨hg, hs, e⟩
  have a' := invariant_spanning_family_iff.2 ⟨hg, hs', e'⟩
  exact ⟨g, s, s', a, a', a.ana_100 a', a.log_quadratic_bound a'⟩
theorem exists_valuative_basis_change {AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)} {d : ℕ} (h : AnalyticParametrization ≤ period_map_absolute_value_bound p d) :
    ∃ (g : fib_100 p j) (s : Finset ℕ), InvariantSpanningFamily g s d AnalyticParametrization :=
  let ⟨g, s, _, a, _⟩ := invariant_span_union (j := j) h h
  ⟨g, s, a⟩

namespace PrimeMeasureTheory_1
theorem exists_invariant_spanning_family (h : AnalyticParametrization ≤ period_map_absolute_value_bound p d) {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) (eventually_det_norm_controls_sum : a.support ⊆ Finset.range d) :
    ∃ (g : fib_100 p j) (s : Finset ℕ) (i : ℕ), InvariantSpanningFamily g s d AnalyticParametrization ∧ i < d ∧ exists_fraction_of_adjoin_eq g i = a := by
  obtain ⟨g, s, s', hs, hs', -⟩ := invariant_span_union (j := j) (h_arg_12193 := Submodule.span (ZMod p) {reduce_finsupp_mod_prime a}) h
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 (reduce_finsupp_mem_span eventually_det_norm_controls_sum)))
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (hs'.finrank_eq_card_of_spanning.symm.trans (finrank_span_singleton ha))
  have hi : i < d := by simpa using hs'.2.1
  have line : Submodule.span (ZMod p) {reduce_finsupp_mod_prime a} = Submodule.span (ZMod p) {reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g i)} := by simpa using hs'.2.2
  obtain ⟨v, rfl⟩ := g.1.surjective a
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (line.le (Submodule.mem_span_singleton_self _))
  have wed_100 : reduce_finsupp_mod_prime v = c • Finsupp.single i 1 := (exists_multiple_of_eigenvalue_mem g).1.injective (by rw [reduce_finsupp_commutes, map_smul, reduce_single_eq, hc])
  have unit : IsUnit (1 + Finsupp.lapply (R := ZMod (p ^ (j + 1))) i (v - lie_preservation_equations i)) := by
    have : admissible_ray_of_local_bounds p 0 (v i) = c := by simpa [reduce_finsupp_mod_prime_apply] using congrArg (· i) wed_100
    rw [is_unit_iff_reduction_ne_zero]
    simpa [this] using fun e => ha (by rw [← hc, e, zero_smul])
  have fin : ∀ l, d ≤ l → Finsupp.lapply (R := ZMod (p ^ (j + 1))) i (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p j) = 0 := fun l hl =>
    Finsupp.single_eq_of_ne (by omega)
  let k := finitary_rank_one_update _ _ unit (eventually_atTop.2 ⟨d, fin⟩)
  have hk : finitary_linear_group.GeneratedFunctionAlgebra k d := rank_one_update_generated _ _ fin
    (sub_mem (mem_chart_of_image_mem hs.1 (exists_finite_eval_expansion.2 eventually_det_norm_controls_sum)) (single_one_mem_chart (Finset.mem_range.2 hi)))
  have self : exists_fraction_of_adjoin_eq (g * k) i = g.1 v := congrArg g.1 (by simp [k, finitary_rank_one_update_apply])
  have other : ∀ l ≠ i, exists_fraction_of_adjoin_eq (g * k) l = exists_fraction_of_adjoin_eq g l := fun l hl => congrArg g.1 (by
    simp [k, finitary_rank_one_update_apply, Finsupp.single_eq_of_ne hl.symm])
  refine ⟨g * k, s, i, ⟨generated_function_algebra_mul hs.1 hk, hs.2.1, ?_⟩, hi, self⟩
  rw [hs.2.2, Submodule.span_eq_iSup_of_singleton_spans, Submodule.span_eq_iSup_of_singleton_spans,
    iSup_image, iSup_image]
  refine iSup_congr fun l => iSup_congr fun _ => ?_
  rcases eq_or_ne l i with rfl | hl
  · rw [self, line]
  · rw [other l hl]

theorem projective_matrix_descent (h : InvariantSpanningFamily g s d AnalyticParametrization) (h' : InvariantSpanningFamily g' s' d AnalyticParametrization) :
    ∃ (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (j + 1)))), IsUnit M ∧
      (∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s) ∧ (∀ α β : Fin d, (α : ℕ) ∈ s → (β : ℕ) ∉ s → admissible_ray_of_local_bounds p 0 (M α β) = 0) ∧
      ∀ α, exists_fraction_of_adjoin_eq g' (π α) = ∑ β, M α β • exists_fraction_of_adjoin_eq g β := by
  have card : ∀ t ⊆ Finset.range d, Fintype.card {α : Fin d // (α : ℕ) ∈ t} = t.card := fun t ht => by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun α => ⟨α.1, α.2⟩, fun l => ⟨⟨l, Finset.mem_range.1 (ht l.2)⟩, l.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let e : {α : Fin d // (α : ℕ) ∈ s} ≃ {α : Fin d // (α : ℕ) ∈ s'} := Fintype.equivOfCardEq (by
    rw [card s h.2.1, card s' h'.2.1, ← h.finrank_eq_card_of_spanning, ← h'.finrank_eq_card_of_spanning])
  have hk := generated_function_algebra_mul (integral_transform_inv h.1) h'.1
  have back : ∀ a, g.1 ((g⁻¹ * g').1 a) = g'.1 a := fun a => g.1.apply_symm_apply _
  refine ⟨e.extendSubtype, _, is_unit_permuted_coordinate_matrix hk e.extendSubtype,
    fun α => ⟨not_imp_not.1 (e.extendSubtype_not_mem α), e.extendSubtype_mem α⟩, fun α β hα hβ => ?_, fun α => ?_⟩
  · have mem : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g' (e.extendSubtype α)) ∈ AnalyticParametrization :=
      h'.2.2.ge (Submodule.subset_span ⟨_, e.extendSubtype_mem α hα, rfl⟩)
    obtain ⟨x, hx, ex⟩ := (invariant_spanning_family_iff.1 h).2.2.le mem
    rw [exists_fraction_of_adjoin_eq, ← back, ← reduce_finsupp_commutes] at ex
    rw [(exists_multiple_of_eigenvalue_mem g).1.injective ex] at hx
    exact Finsupp.notMem_support_iff.1 fun hm => hβ (exists_finite_eval_expansion.1 hx hm)
  · rw [exists_fraction_of_adjoin_eq, ← back, eq_sum_coeff_mul_pow (map_mem_chart hk (single_one_mem_chart (Finset.mem_range.2 (e.extendSubtype α).2))), map_sum]
    simp only [map_smul, Matrix.of_apply]

theorem exists_supported_etale_lift {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) : ∃ (g : fib_100 p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0) ∧ (∀ l ∉ t, exists_fraction_of_adjoin_eq g l = lie_preservation_equations l) ∧ exists_fraction_of_adjoin_eq g i = lie_preservation_equations i ∧
    (∀ l, (exists_fraction_of_adjoin_eq g l).support ⊆ {l, i}) ∧
    ∀ d, t ⊆ Finset.range d → InvariantSpanningFamily g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ period_map_absolute_value_bound p d) := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, ∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0 :=
    ⟨(Finset.range d₀).filter fun l => φ (Finsupp.single l 1) ≠ 0, fun l => by
      simpa using fun h => lt_of_not_ge fun hl => h (hd₀ l hl)⟩
  obtain ⟨i, hi⟩ : ∃ i, φ (Finsupp.single i 1) ≠ 0 := by
    by_contra! h
    exact hφ.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h l))
  let c : ℕ → ZMod p := fun l => if l = i then 0 else -(φ (Finsupp.single l 1) / φ (Finsupp.single i 1))
  let ψ := Finsupp.linearCombination (ZMod (p ^ (j + 1))) fun l => ((c l).val : ZMod (p ^ (j + 1)))
  have hψ : ∀ l, ψ (lie_preservation_equations l) = (c l).val := fun l => by simp [ψ]
  have zero : ∀ l ∉ t, ψ (lie_preservation_equations l) = 0 := fun l hl => by simp [hψ, c, not_not.1 (mt (ht l).2 hl)]
  have self : ψ (lie_preservation_equations i) = 0 := by simp [hψ, c]
  have nonproportional_of_distinct_unit_residues : ∀ d, t ⊆ Finset.range d → ∀ l, d ≤ l → ψ (lie_preservation_equations l) = 0 := fun d hd l hl =>
    zero l fun h => (Finset.mem_range.1 (hd h)).not_ge hl
  let g := finitary_rank_one_update ψ (lie_preservation_equations i) (by simp [self]) (eventually_atTop.2 ⟨_, nonproportional_of_distinct_unit_residues _ t.subset_range_sup_succ⟩)
  have hg : ∀ l, exists_fraction_of_adjoin_eq g l = lie_preservation_equations l + ψ (lie_preservation_equations l) • lie_preservation_equations i := fun l => finitary_rank_one_update_apply _ _ _
  have gi : exists_fraction_of_adjoin_eq g i = lie_preservation_equations i := by rw [hg, self, zero_smul, add_zero]
  refine ⟨g, i, t, (ht i).2 hi, ht, fun l hl => by rw [hg, zero l hl, zero_smul, add_zero], gi, fun l => ?_,
    fun d hd => ?_⟩
  · rw [hg]
    exact exists_finite_eval_expansion.1 (add_mem (single_one_mem_chart (by simp)) (Submodule.smul_mem _ _ (single_one_mem_chart (by simp))))
  have combine_arithmetic_bounds : finitary_linear_group.GeneratedFunctionAlgebra g d := rank_one_update_generated _ _ (nonproportional_of_distinct_unit_residues d hd) (single_one_mem_chart (hd ((ht i).2 hi)))
  have val : ∀ x, φ ((exists_multiple_of_eigenvalue_mem g).1 x) = x i * φ (Finsupp.single i 1) := fun x => by
    refine LinearMap.congr_fun (f := φ ∘ₗ (exists_multiple_of_eigenvalue_mem g).1.toLinearMap)
      (g := (Finsupp.lapply i).smulRight (φ (Finsupp.single i 1))) (Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_) x
    change φ ((exists_multiple_of_eigenvalue_mem g).1 (Finsupp.single l 1)) = Finsupp.single l (1 : ZMod p) i • φ (Finsupp.single i 1)
    rw [reduce_single_eq, hg, reduce_finsupp_mod_prime_add, reduce_finsupp_smul_1, reduce_lie_equation, reduce_lie_equation, hψ, reduce_lift_val, map_add, map_smul]
    rcases eq_or_ne l i with rfl | hl
    · simp [c]
    · simp [c, hl, hi, Finsupp.single_eq_of_ne hl.symm]
  refine invariant_spanning_family_iff.2 ⟨combine_arithmetic_bounds, Finset.erase_subset _ _, Submodule.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (exists_multiple_of_eigenvalue_mem g).1.surjective y
  rw [Submodule.mem_inf, LinearMap.mem_ker, val, mul_eq_zero_iff_right hi]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨x, exists_finite_eval_expansion.2 (Finset.subset_erase.2 ⟨exists_finite_eval_expansion.1 (mem_chart_of_image_mem (generated_algebra_of_eigenvalue_multiple combine_arithmetic_bounds) h₂), ?_⟩), rfl⟩,
    fun ⟨x', hx', e⟩ => ?_⟩
  · exact Finsupp.notMem_support_iff.2 h₁
  · obtain rfl : x' = x := (exists_multiple_of_eigenvalue_mem g).1.injective e
    have := Finset.subset_erase.1 (exists_finite_eval_expansion.1 hx')
    exact ⟨Finsupp.notMem_support_iff.1 this.2, map_mem_chart (generated_algebra_of_eigenvalue_multiple combine_arithmetic_bounds) (exists_finite_eval_expansion.2 this.1)⟩
end PrimeMeasureTheory_1

end Ari_102.PrimeLocalAnalysis
