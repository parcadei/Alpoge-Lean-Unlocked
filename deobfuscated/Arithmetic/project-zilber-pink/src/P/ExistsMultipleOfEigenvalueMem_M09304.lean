module

public import P.InvariantSpanningFamily_M46263

public import P.MapAevalEqZeroOfKerLe_M05139

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1
export _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1 (finitary_rank_one_update finitary_rank_one_update_apply eq_sum_coeff_mul_pow exists_generated_algebra_range finrank_scalar_extension rank_one_update_generated)
export _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1 (integral_transform_inv map_mem_chart generated_function_algebra_mono generated_function_algebra_mul is_unit_permuted_coordinate_matrix linearized_chart_map_eq_self)
export _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1 (exists_finite_eval_expansion single_one_mem_chart map_aeval_eq_zero_of_ker_le linearized_chart_eq_span)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (exists_surjective_reduction_mod_prime)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

variable {p : ℕ} [Fact p.Prime] {j d : ℕ} {g g' : fib_100 p j} {s s' : Finset ℕ}
  {AnalyticParametrization h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)}

namespace PrimeMeasureTheory_1
open _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1

theorem effective_bound_of_prime_power_window (p j : ℕ) [hp : Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  hp.out.two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

def exists_multiple_of_eigenvalue_mem : fib_100 p j →* finitary_linear_group (ZMod p) := (exists_surjective_reduction_mod_prime (p := p) (n := j)).choose

private theorem matrix_bound_of_scale_bounds : Function.Surjective (exists_multiple_of_eigenvalue_mem (p := p) (j := j)) ∧
    (∀ (g : fib_100 p j) a, (exists_multiple_of_eigenvalue_mem g).1 (reduce_finsupp_mod_prime a) = reduce_finsupp_mod_prime (g.1 a)) ∧
    ∀ h m, finitary_linear_group.GeneratedFunctionAlgebra h m → ∃ g : fib_100 p j, exists_multiple_of_eigenvalue_mem g = h ∧ finitary_linear_group.GeneratedFunctionAlgebra g m :=
  (exists_surjective_reduction_mod_prime (p := p) (n := j)).choose_spec

theorem reduce_finsupp_commutes (g : fib_100 p j) (a : weighted_polynomial_submodule_of_lattice_pairs p j) : (exists_multiple_of_eigenvalue_mem g).1 (reduce_finsupp_mod_prime a) = reduce_finsupp_mod_prime (g.1 a) :=
  matrix_bound_of_scale_bounds.2.1 g a

theorem exists_common_number_field {h : finitary_linear_group (ZMod p)} (hh : finitary_linear_group.GeneratedFunctionAlgebra h d) :
    ∃ g : fib_100 p j, exists_multiple_of_eigenvalue_mem g = h ∧ finitary_linear_group.GeneratedFunctionAlgebra g d :=
  matrix_bound_of_scale_bounds.2.2 h d hh

theorem digit_nat_cast (n : ℕ) : admissible_ray_of_local_bounds p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [admissible_ray_of_local_bounds, pow_zero, Nat.div_one, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p j.succ_ne_zero)]

theorem reduce_lift_val (x : ZMod p) : admissible_ray_of_local_bounds p 0 (x.val : ZMod (p ^ (j + 1))) = x := by
  rw [digit_nat_cast, ZMod.natCast_zmod_val]

theorem reduce_finsupp_mod_prime_apply (a : weighted_polynomial_submodule_of_lattice_pairs p j) (l : ℕ) : reduce_finsupp_mod_prime a l = admissible_ray_of_local_bounds p 0 (a l) := rfl

theorem reduce_lie_equation (l : ℕ) : reduce_finsupp_mod_prime (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p j) = Finsupp.single l 1 := by
  ext m; rw [reduce_finsupp_mod_prime_apply, lie_preservation_equations, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  · exact_mod_cast digit_nat_cast (p := p) (j := j) 1
  · exact_mod_cast digit_nat_cast (p := p) (j := j) 0

theorem reduce_finsupp_mod_prime_add (a b : weighted_polynomial_submodule_of_lattice_pairs p j) : reduce_finsupp_mod_prime (a + b) = reduce_finsupp_mod_prime a + reduce_finsupp_mod_prime b := by
  ext l; simp only [reduce_finsupp_mod_prime_apply, Finsupp.add_apply, residue_digit_zero_add]

theorem reduce_finsupp_smul_1 (c : ZMod (p ^ (j + 1))) (a : weighted_polynomial_submodule_of_lattice_pairs p j) :
    reduce_finsupp_mod_prime (c • a) = admissible_ray_of_local_bounds p 0 c • reduce_finsupp_mod_prime a := by
  ext l; simp only [reduce_finsupp_mod_prime_apply, Finsupp.smul_apply, smul_eq_mul, residue_zero_mul]

private theorem reduce_finsupp_sub (a b : weighted_polynomial_submodule_of_lattice_pairs p j) : reduce_finsupp_mod_prime (a - b) = reduce_finsupp_mod_prime a - reduce_finsupp_mod_prime b :=
  eq_sub_of_add_eq (by rw [← reduce_finsupp_mod_prime_add, sub_add_cancel])

theorem injective_reduce_finsupp_mod_prime : Function.Surjective (reduce_finsupp_mod_prime : weighted_polynomial_submodule_of_lattice_pairs p j → finite_coordinate_space p) := fun x =>
  ⟨x.mapRange (fun c => (c.val : ZMod (p ^ (j + 1)))) (by simp), by
    ext l; rw [reduce_finsupp_mod_prime_apply, Finsupp.mapRange_apply, reduce_lift_val]⟩

theorem reduce_finsupp_mem_span {a : weighted_polynomial_submodule_of_lattice_pairs p j} (h : a.support ⊆ s) : reduce_finsupp_mod_prime a ∈ map_aeval_eq_zero_of_ker_le (ZMod p) s :=
  exists_finite_eval_expansion.2 (Finsupp.support_mapRange.trans h)

theorem reduce_single_eq (g : fib_100 p j) (l : ℕ) :
    (exists_multiple_of_eigenvalue_mem g).1 (Finsupp.single l 1) = reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g l) := by
  rw [← reduce_lie_equation, reduce_finsupp_commutes]

theorem reduce_fiber_coordinate_ne_zero (g : fib_100 p j) (l : ℕ) : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g l) ≠ 0 := by
  rw [← reduce_single_eq, LinearEquiv.map_ne_zero_iff]
  exact Finsupp.single_ne_zero.2 one_ne_zero

theorem generated_algebra_of_eigenvalue_multiple (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : finitary_linear_group.GeneratedFunctionAlgebra (exists_multiple_of_eigenvalue_mem g) d := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rw [reduce_single_eq, exists_fraction_of_adjoin_eq, hg.1 l hl, ← lie_preservation_equations, reduce_lie_equation]
  · rw [reduce_single_eq]
    exact Finsupp.support_mapRange.trans (hg.2 l hl)

theorem absolute_value_bound_mono {d d' : ℕ} (h : d ≤ d') : period_map_absolute_value_bound p d ≤ period_map_absolute_value_bound p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))

private theorem linearized_chart_image_eq_map (g : fib_100 p j) (s : Finset ℕ) :
    Submodule.span (ZMod p) ((fun l => reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g l)) '' s) =
      (map_aeval_eq_zero_of_ker_le (ZMod p) s).map (exists_multiple_of_eigenvalue_mem g).1.toLinearMap := by
  rw [linearized_chart_eq_span, Submodule.map_span, Set.image_image]
  exact congrArg _ (Set.image_congr fun l _ => (reduce_single_eq g l).symm)

theorem invariant_spanning_family_iff : InvariantSpanningFamily g s d AnalyticParametrization ↔
    finitary_linear_group.GeneratedFunctionAlgebra g d ∧ s ⊆ Finset.range d ∧ AnalyticParametrization = (map_aeval_eq_zero_of_ker_le (ZMod p) s).map (exists_multiple_of_eigenvalue_mem g).1.toLinearMap := by
  rw [InvariantSpanningFamily, linearized_chart_image_eq_map]

theorem invariant_spanning_family_of_generation (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : InvariantSpanningFamily g (Finset.range d) d (period_map_absolute_value_bound p d) :=
  invariant_spanning_family_iff.2 ⟨hg, subset_rfl, (linearized_chart_map_eq_self (generated_algebra_of_eigenvalue_multiple hg)).symm⟩

theorem empty_invariant_span (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : InvariantSpanningFamily g ∅ d ⊥ :=
  ⟨hg, Finset.empty_subset _, by rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty]⟩

theorem singleton_generated_family (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {i : ℕ} (hi : i < d) :
    InvariantSpanningFamily g {i} d (Submodule.span (ZMod p) {reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g i)}) :=
  ⟨hg, Finset.singleton_subset_iff.2 (Finset.mem_range.2 hi), by
    rw [Finset.coe_singleton, Set.image_singleton]⟩

end PrimeMeasureTheory_1

open PrimeMeasureTheory_1

namespace InvariantSpanningFamily

theorem finrank_eq_card_of_spanning (h : InvariantSpanningFamily g s d AnalyticParametrization) : Module.finrank (ZMod p) AnalyticParametrization = s.card := by
  obtain ⟨-, -, rfl⟩ := invariant_spanning_family_iff.1 h
  rw [LinearEquiv.finrank_map_eq, finrank_scalar_extension]

theorem mono (h : InvariantSpanningFamily g s d AnalyticParametrization) {d' : ℕ} (hd : d ≤ d') : InvariantSpanningFamily g s d' AnalyticParametrization :=
  ⟨generated_function_algebra_mono h.1 hd, h.2.1.trans (Finset.range_mono hd), h.2.2⟩

theorem ana_100 (h : InvariantSpanningFamily g s d AnalyticParametrization) (h' : InvariantSpanningFamily g s' d h_arg_12193) :
    InvariantSpanningFamily g (s ∪ s') d (AnalyticParametrization ⊔ h_arg_12193) :=
  ⟨h.1, Finset.union_subset h.2.1 h'.2.1, by
    rw [h.2.2, h'.2.2, Finset.coe_union, Set.image_union, Submodule.span_union]⟩

theorem log_quadratic_bound (h : InvariantSpanningFamily g s d AnalyticParametrization) (h' : InvariantSpanningFamily g s' d h_arg_12193) :
    InvariantSpanningFamily g (s ∩ s') d (AnalyticParametrization ⊓ h_arg_12193) := by
  obtain ⟨hg, hs, rfl⟩ := invariant_spanning_family_iff.1 h
  obtain ⟨-, -, rfl⟩ := invariant_spanning_family_iff.1 h'
  refine invariant_spanning_family_iff.2 ⟨hg, Finset.inter_subset_left.trans hs, ?_⟩
  rw [← Submodule.map_inf _ (exists_multiple_of_eigenvalue_mem g).1.injective, map_aeval_eq_zero_of_ker_le, map_aeval_eq_zero_of_ker_le, map_aeval_eq_zero_of_ker_le, Finset.coe_inter,
    Finsupp.supported_inter]

theorem move (h : InvariantSpanningFamily g s d AnalyticParametrization) (hg : finitary_linear_group.GeneratedFunctionAlgebra g' d)
    (e : ∀ a, reduce_finsupp_mod_prime a ∈ AnalyticParametrization ↔ reduce_finsupp_mod_prime (g'.1 a) ∈ h_arg_12193) : InvariantSpanningFamily (g' * g) s d h_arg_12193 := by
  refine ⟨generated_function_algebra_mul hg h.1, h.2.1, ?_⟩
  have key : h_arg_12193 = AnalyticParametrization.map (exists_multiple_of_eigenvalue_mem g').1.toLinearMap := by
    ext w
    rw [Submodule.mem_map_equiv]
    obtain ⟨a, ha⟩ := injective_reduce_finsupp_mod_prime (j := j) ((exists_multiple_of_eigenvalue_mem g').1.symm w)
    have hw : w = reduce_finsupp_mod_prime (g'.1 a) := by rw [← reduce_finsupp_commutes, ha, LinearEquiv.apply_symm_apply]
    rw [← ha, e a, hw]
  rw [key, h.2.2, Submodule.map_span, Set.image_image]
  exact congrArg _ (Set.image_congr fun l _ => reduce_finsupp_commutes g' (exists_fraction_of_adjoin_eq g l))

end InvariantSpanningFamily

theorem invariant_span_union {AnalyticParametrization h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)} {d : ℕ} (h : AnalyticParametrization ≤ period_map_absolute_value_bound p d)
    (h' : h_arg_12193 ≤ period_map_absolute_value_bound p d) :
    ∃ (g : fib_100 p j) (s s' : Finset ℕ), InvariantSpanningFamily g s d AnalyticParametrization ∧ InvariantSpanningFamily g s' d h_arg_12193 ∧
      InvariantSpanningFamily g (s ∪ s') d (AnalyticParametrization ⊔ h_arg_12193) ∧ InvariantSpanningFamily g (s ∩ s') d (AnalyticParametrization ⊓ h_arg_12193) := by
  obtain ⟨k, s, s', hk, hs, hs', rfl, rfl⟩ := exists_generated_algebra_range h h'
  obtain ⟨g, rfl, hg⟩ := exists_common_number_field (j := j) hk
  have hA := invariant_spanning_family_iff.2 ⟨hg, hs, rfl⟩; have hA' := invariant_spanning_family_iff.2 ⟨hg, hs', rfl⟩
  exact ⟨g, s, s', hA, hA', hA.ana_100 hA', hA.log_quadratic_bound hA'⟩

theorem exists_valuative_basis_change {AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)} {d : ℕ} (h : AnalyticParametrization ≤ period_map_absolute_value_bound p d) :
    ∃ (g : fib_100 p j) (s : Finset ℕ), InvariantSpanningFamily g s d AnalyticParametrization :=
  let ⟨g, s, _, hA, _⟩ := invariant_span_union (j := j) h h; ⟨g, s, hA⟩

namespace PrimeMeasureTheory_1
open _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1

private theorem finite_dimensional_linear_chart (s : Finset ℕ) : FiniteDimensional (ZMod p) (map_aeval_eq_zero_of_ker_le (ZMod p) s) :=
  Module.Finite.equiv (Finsupp.supportedEquivFinsupp (M := ZMod p) (R := ZMod p) (s : Set ℕ)).symm

attribute [local instance] finite_dimensional_linear_chart

theorem exists_invariant_spanning_family (h : AnalyticParametrization ≤ period_map_absolute_value_bound p d) {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0)
    (eventually_det_norm_controls_sum : a.support ⊆ Finset.range d) :
    ∃ (g : fib_100 p j) (s : Finset ℕ) (i : ℕ), InvariantSpanningFamily g s d AnalyticParametrization ∧ i < d ∧ exists_fraction_of_adjoin_eq g i = a := by
  obtain ⟨g₀, s, s', hA, hA', -, -⟩ :=
    invariant_span_union (j := j) h ((Submodule.span_singleton_le_iff_mem _ _).2 (reduce_finsupp_mem_span eventually_det_norm_controls_sum))
  obtain ⟨i, rfl⟩ : ∃ i, s' = {i} := by
    rw [← Finset.card_eq_one, ← hA'.finrank_eq_card_of_spanning, finrank_span_singleton ha]
  have hi : i < d := Finset.mem_range.1 (hA'.2.1 (Finset.mem_singleton_self i))
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, c • reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g₀ i) = reduce_finsupp_mod_prime a := by
    have h2 := hA'.2.2; rw [Finset.coe_singleton, Set.image_singleton] at h2
    exact Submodule.mem_span_singleton.1 (h2 ▸ Submodule.mem_span_singleton_self _)
  set v : weighted_polynomial_submodule_of_lattice_pairs p j := (g₀⁻¹).1 a with wed_100
  have hav : g₀.1 v = a := g₀.1.apply_symm_apply a
  have hbv : reduce_finsupp_mod_prime v = c • Finsupp.single i 1 := by
    rw [wed_100, ← reduce_finsupp_commutes, ← hc, map_smul, reduce_finsupp_commutes, ← reduce_lie_equation]
    congr 2
    exact g₀.1.symm_apply_apply _
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact ha hc.symm
  have h_loc_18471 : admissible_ray_of_local_bounds p 0 (v i) = c := by simpa [reduce_finsupp_mod_prime_apply] using congrArg (· i) hbv
  set w : weighted_polynomial_submodule_of_lattice_pairs p j := v - lie_preservation_equations i with hw
  set ψ : Module.Dual (ZMod (p ^ (j + 1))) (weighted_polynomial_submodule_of_lattice_pairs p j) := Finsupp.lapply i with h_loc_18013
  have hunit : IsUnit (1 + ψ w) := by
    rw [h_loc_18013, Finsupp.lapply_apply, hw, Finsupp.sub_apply, lie_preservation_equations, Finsupp.single_eq_same,
      add_sub_cancel]
    exact (is_unit_iff_reduction_ne_zero _).2 (h_loc_18471 ▸ hc0)
  have h_ne_zero_999 : ∀ l, l ≠ i → ψ (Finsupp.single l 1) = 0 := fun l hl =>
    Finsupp.single_eq_of_ne (Ne.symm hl)
  have hψ : ∀ᶠ n in Filter.atTop, ψ (Finsupp.single n 1) = 0 :=
    Filter.eventually_atTop.2 ⟨i + 1, fun n hn => h_ne_zero_999 n (by omega)⟩
  have h_loc_18223 : w ∈ map_aeval_eq_zero_of_ker_le (ZMod (p ^ (j + 1))) (Finset.range d) := Submodule.sub_mem _
    (map_mem_chart (integral_transform_inv hA.1) (exists_finite_eval_expansion.2 eventually_det_norm_controls_sum)) (single_one_mem_chart (Finset.mem_range.2 hi))
  set m : fib_100 p j := finitary_rank_one_update ψ w hunit hψ
  have hm : finitary_linear_group.GeneratedFunctionAlgebra m d := rank_one_update_generated hunit hψ (fun l hl => h_ne_zero_999 l (by omega)) h_loc_18223
  have h_le_8669 : ∀ x, m.1 x = x + ψ x • w := finitary_rank_one_update_apply hunit hψ
  have hbw : reduce_finsupp_mod_prime w = (c - 1) • Finsupp.single i 1 := by
    rw [hw, reduce_finsupp_sub, hbv, reduce_lie_equation, sub_smul, one_smul]
  have h_mem_424 : ∀ x ∈ map_aeval_eq_zero_of_ker_le (ZMod p) s, (exists_multiple_of_eigenvalue_mem m).1 x ∈ map_aeval_eq_zero_of_ker_le (ZMod p) s := by
    intro x hx
    obtain ⟨b, rfl⟩ := injective_reduce_finsupp_mod_prime (j := j) x
    rw [reduce_finsupp_commutes, h_le_8669, reduce_finsupp_mod_prime_add, reduce_finsupp_smul_1, hbw]
    refine Submodule.add_mem _ hx ?_
    by_cases his : i ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (single_one_mem_chart his))
    · have pri_105 : reduce_finsupp_mod_prime b i = 0 := Finsupp.notMem_support_iff.1 fun h => his (exists_finite_eval_expansion.1 hx h)
      have : admissible_ray_of_local_bounds p 0 (ψ b) = 0 := by rw [h_loc_18013, Finsupp.lapply_apply, ← reduce_finsupp_mod_prime_apply, pri_105]
      rw [this, zero_smul]; exact Submodule.zero_mem _
  have commuting_matrix_polynomial_relation : (map_aeval_eq_zero_of_ker_le (ZMod p) s).map (exists_multiple_of_eigenvalue_mem m).1.toLinearMap = map_aeval_eq_zero_of_ker_le (ZMod p) s :=
    Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 h_mem_424)
      (by rw [LinearEquiv.finrank_map_eq])
  refine ⟨g₀ * m, s, i, invariant_spanning_family_iff.2 ⟨generated_function_algebra_mul hA.1 hm, hA.2.1, ?_⟩, hi, ?_⟩
  · rw [(invariant_spanning_family_iff.1 hA).2.2]
    conv_lhs => rw [← commuting_matrix_polynomial_relation]
    rw [← Submodule.map_comp, map_mul]
    rfl
  · show g₀.1 (m.1 (lie_preservation_equations i)) = a
    rw [h_le_8669, show ψ (lie_preservation_equations i) = 1 from Finsupp.single_eq_same, one_smul, hw, add_sub_cancel, hav]

private theorem card_filter_fin_mem {d : ℕ} {s : Finset ℕ} (h : s ⊆ Finset.range d) :
    (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s).card = s.card :=
  Finset.card_bij (fun α _ => (α : ℕ)) (fun _ hα => (Finset.mem_filter.1 hα).2)
    (fun _ _ _ _ e => Fin.ext e)
    (fun l hl => ⟨⟨l, Finset.mem_range.1 (h hl)⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩, rfl⟩)

private theorem exists_perm_of_card_eq {d : ℕ} {s s' : Finset ℕ} (h : s ⊆ Finset.range d)
    (h' : s' ⊆ Finset.range d) (hc : s.card = s'.card) :
    ∃ π : Equiv.Perm (Fin d), ∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s := by
  classical
  have e1 : Fintype.card {α : Fin d // (α : ℕ) ∈ s} =
      Fintype.card {α : Fin d // (α : ℕ) ∈ s'} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, card_filter_fin_mem h, card_filter_fin_mem h', hc]
  have e2 : Fintype.card {α : Fin d // ¬(α : ℕ) ∈ s} = Fintype.card {α : Fin d // ¬(α : ℕ) ∈ s'} :=
    by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, e1]
  refine ⟨Equiv.subtypeCongr (Fintype.equivOfCardEq e1) (Fintype.equivOfCardEq e2), fun α => ?_⟩
  by_cases hα : (α : ℕ) ∈ s
  · simpa [Equiv.subtypeCongr, Equiv.sumCompl, hα] using (Fintype.equivOfCardEq e1 ⟨α, hα⟩).2
  · simpa [Equiv.subtypeCongr, Equiv.sumCompl, hα] using (Fintype.equivOfCardEq e2 ⟨α, hα⟩).2

theorem projective_matrix_descent (h : InvariantSpanningFamily g s d AnalyticParametrization) (h' : InvariantSpanningFamily g' s' d AnalyticParametrization) :
    ∃ (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (j + 1)))), IsUnit M ∧
      (∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s) ∧
      (∀ α β : Fin d, (α : ℕ) ∈ s → (β : ℕ) ∉ s → admissible_ray_of_local_bounds p 0 (M α β) = 0) ∧
      ∀ α, exists_fraction_of_adjoin_eq g' (π α) = ∑ β, M α β • exists_fraction_of_adjoin_eq g β := by
  obtain ⟨π, hπ⟩ := exists_perm_of_card_eq h.2.1 h'.2.1 (h.finrank_eq_card_of_spanning.symm.trans h'.finrank_eq_card_of_spanning)
  have hIn : finitary_linear_group.GeneratedFunctionAlgebra (g⁻¹ * g') d := generated_function_algebra_mul (integral_transform_inv h.1) h'.1
  refine ⟨π, _, is_unit_permuted_coordinate_matrix hIn π, hπ, fun α β hα hβ => ?_, fun α => ?_⟩
  · have hmem : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g' (π α)) ∈ AnalyticParametrization :=
      h'.2.2 ▸ Submodule.subset_span ⟨_, Finset.mem_coe.2 ((hπ α).2 hα), rfl⟩
    obtain ⟨y, hy, h_loc_19086⟩ := (invariant_spanning_family_iff.1 h).2.2 ▸ hmem
    have h_loc_10644 : reduce_finsupp_mod_prime ((g⁻¹ * g').1 (Finsupp.single (π α) 1)) = y := by
      show reduce_finsupp_mod_prime ((g⁻¹).1 (exists_fraction_of_adjoin_eq g' (π α))) = y
      rw [← reduce_finsupp_commutes, ← h_loc_19086, LinearEquiv.coe_coe, map_inv]
      exact (exists_multiple_of_eigenvalue_mem g).1.symm_apply_apply y
    show reduce_finsupp_mod_prime ((g⁻¹ * g').1 (Finsupp.single (π α) 1)) β = 0
    rw [h_loc_10644]
    exact Finsupp.notMem_support_iff.1 fun hb => hβ (exists_finite_eval_expansion.1 hy hb)
  · have hx := eq_sum_coeff_mul_pow
      (map_mem_chart hIn (single_one_mem_chart (R := ZMod (p ^ (j + 1))) (Finset.mem_range.2 (π α).2)))
    calc exists_fraction_of_adjoin_eq g' (π α) = g.1 ((g⁻¹ * g').1 (lie_preservation_equations (π α))) := (g.1.apply_symm_apply _).symm
      _ = _ := by
        conv_lhs => rw [hx]
        rw [map_sum]
        exact Finset.sum_congr rfl fun β _ => map_smul _ _ _

theorem exists_supported_etale_lift {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) :
    ∃ (g : fib_100 p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0) ∧ (∀ l ∉ t, exists_fraction_of_adjoin_eq g l = lie_preservation_equations l) ∧ exists_fraction_of_adjoin_eq g i = lie_preservation_equations i ∧
    (∀ l, (exists_fraction_of_adjoin_eq g l).support ⊆ {l, i}) ∧
    ∀ d, t ⊆ Finset.range d →
      InvariantSpanningFamily g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ period_map_absolute_value_bound p d) := by
  classical
  obtain ⟨h_le_170, hfin⟩ := hφ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hfin
  set t := (Finset.range N).filter fun l => φ (Finsupp.single l 1) ≠ 0 with ht
  have hmem : ∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0 := fun l => by
    rw [ht, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨not_le.1 fun hl => h (hN l hl), h⟩⟩
  obtain ⟨i, hi⟩ : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    refine h_le_170 (Finsupp.basisSingleOne.ext fun l => ?_)
    rw [Finsupp.coe_basisSingleOne, LinearMap.zero_apply]
    exact not_not.1 fun h => by simpa [h0] using (hmem l).2 h
  have h_loc_2392 : φ (Finsupp.single i 1) ≠ 0 := (hmem i).1 hi
  set c : ℕ → ZMod (p ^ (j + 1)) := Function.update (fun l =>
    ((-φ (Finsupp.single l 1) / φ (Finsupp.single i 1) : ZMod p).val : ZMod (p ^ (j + 1)))) i 0
  have hci : c i = 0 := Function.update_self ..
  have nonvanishing_on_closed_ball_of_frequently : ∀ l, l ≠ i →
      c l = ((-φ (Finsupp.single l 1) / φ (Finsupp.single i 1) : ZMod p).val : _) :=
    fun l hl => Function.update_of_ne hl ..
  have hc0 : ∀ l, l ∉ t → c l = 0 := fun l hl => by
    rw [nonvanishing_on_closed_ball_of_frequently l fun h => hl (h ▸ hi), not_not.1 (mt (hmem l).2 hl), neg_zero, zero_div,
      ZMod.val_zero, Nat.cast_zero]
  set ψ : Module.Dual (ZMod (p ^ (j + 1))) (weighted_polynomial_submodule_of_lattice_pairs p j) := Finsupp.linearCombination _ c with h_loc_18013
  have hψs : ∀ l, ψ (Finsupp.single l 1) = c l := fun l => by
    rw [h_loc_18013, Finsupp.linearCombination_single, one_smul]
  have hunit : IsUnit (1 + ψ (lie_preservation_equations i)) := by rw [lie_preservation_equations, hψs, hci, add_zero]; exact isUnit_one
  have hψ : ∀ᶠ n in Filter.atTop, ψ (Finsupp.single n 1) = 0 :=
    Filter.eventually_atTop.2 ⟨N, fun n hn => by
      rw [hψs, hc0 n fun h => (hmem n).1 h (hN n hn)]⟩
  set g : fib_100 p j := finitary_rank_one_update ψ (lie_preservation_equations i) hunit hψ
  have hfr : ∀ l, exists_fraction_of_adjoin_eq g l = lie_preservation_equations l + c l • lie_preservation_equations i := fun l => by rw [exists_fraction_of_adjoin_eq, finitary_rank_one_update_apply, lie_preservation_equations, hψs]
  have h_loc_12286 : exists_fraction_of_adjoin_eq g i = lie_preservation_equations i := by rw [hfr, hci, zero_smul, add_zero]
  have hsupp : ∀ l, (exists_fraction_of_adjoin_eq g l).support ⊆ {l, i} := fun l => by
    rw [hfr]
    refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_)
    · exact Finsupp.support_single_subset.trans (by simp)
    · exact Finsupp.support_smul.trans (Finsupp.support_single_subset.trans (by simp))
  refine ⟨g, i, t, hi, hmem, fun l hl => ?_, h_loc_12286, hsupp, fun d htd => ?_⟩
  · rw [hfr, hc0 l hl, zero_smul, add_zero]
  have local_valuation_transfer_of_variable_family : i < d := Finset.mem_range.1 (htd hi)
  have hIn : finitary_linear_group.GeneratedFunctionAlgebra g d := rank_one_update_generated hunit hψ
    (fun l hl => by rw [hψs, hc0 l fun h => by have := Finset.mem_range.1 (htd h); omega])
    (single_one_mem_chart (Finset.mem_range.2 local_valuation_transfer_of_variable_family))
  refine ⟨hIn, Finset.erase_subset _ _, ?_⟩
  have : FiniteDimensional (ZMod p) (period_map_absolute_value_bound p d) := finite_dimensional_linear_chart _
  refine (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).symm
  · rintro _ ⟨l, hl, rfl⟩
    have hl' := Finset.mem_erase.1 (Finset.mem_coe.1 hl)
    refine ⟨?_, reduce_finsupp_mem_span ((hsupp l).trans ?_)⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      dsimp only
      rw [hfr, reduce_finsupp_mod_prime_add, reduce_finsupp_smul_1, reduce_lie_equation, lie_preservation_equations, reduce_lie_equation, nonvanishing_on_closed_ball_of_frequently l hl'.1, reduce_lift_val, map_add,
        map_smul, smul_eq_mul]
      field_simp
      ring
    · simp [Finset.insert_subset_iff, Finset.mem_range.1 hl'.2, local_valuation_transfer_of_variable_family]
  · have hlt : LinearMap.ker φ ⊓ period_map_absolute_value_bound p d < period_map_absolute_value_bound p d := lt_of_le_of_ne inf_le_right fun h =>
      h_loc_2392 (show Finsupp.single i (1 : ZMod p) ∈ LinearMap.ker φ ⊓ period_map_absolute_value_bound p d by
        rw [h]; exact single_one_mem_chart (Finset.mem_range.2 local_valuation_transfer_of_variable_family)).1
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 : Module.finrank (ZMod p) (period_map_absolute_value_bound p d) = d := by
      rw [show period_map_absolute_value_bound p d = map_aeval_eq_zero_of_ker_le (ZMod p) (Finset.range d) from rfl, finrank_scalar_extension, Finset.card_range]
    rw [linearized_chart_image_eq_map, LinearEquiv.finrank_map_eq, finrank_scalar_extension,
      Finset.card_erase_of_mem (Finset.mem_range.2 local_valuation_transfer_of_variable_family), Finset.card_range]
    omega

end PrimeMeasureTheory_1

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
