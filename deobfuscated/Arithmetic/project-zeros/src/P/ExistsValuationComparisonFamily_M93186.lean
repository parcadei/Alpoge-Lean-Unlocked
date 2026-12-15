module
public import P.ExistsUniformIndepResiduePair_M59303
import P.CosetMeasureEqInvIndex_M37204
import P.ExistsAuxiliaryOfOrbitApproximation_M14174

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis
variable {p m : ℕ} (ι : ℕ ↪ ℕ)

abbrev exists_valuation_comparison_family (a : weighted_polynomial_submodule_of_lattice_pairs p m) : characteristic_locus → ZMod (p ^ (m + 1)) := gram_form_eq_quadratic_of_sum _ ι a
def prime_power_residue_function (N : WeightedIrreducibilityBounds p m) : characteristic_locus → N → ZMod (p ^ (m + 1)) := fun ω a => exists_valuation_comparison_family ι a.1 ω

private def witt_polynomial_eval_hom (ω : characteristic_locus) : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := exists_valuation_comparison_family ι a ω
  map_add' a b := congrFun (form_add_period ι a b) ω
  map_smul' c a := congrFun (gram_form_smul ι c a) ω

private def weighted_eval_linear {d : ℕ} (x : Fin d → ZMod (p ^ (m + 1))) :
    weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
  ∑ l : Fin d, x l • Finsupp.lapply (l : ℕ)

private def modular_coordinate_additive_map (N : WeightedIrreducibilityBounds p m) (d : ℕ) :
    (Fin d → ZMod (p ^ (m + 1))) →+ N → ZMod (p ^ (m + 1)) :=
  .mk' (fun x a => weighted_eval_linear x a.1) fun x y => funext fun a => by
    simp [weighted_eval_linear, add_mul, Finset.sum_add_distrib]

variable {ι} [Fact p.Prime] {N N' : WeightedIrreducibilityBounds p m} {g : fib_100 p m} {d : ℕ} {j : Fin d → ℕ}

private theorem two_le_prime_pow_succ : 2 ≤ p ^ (m + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)

private theorem residue_eq_iff_le_eq_locus {ω ω' : characteristic_locus} :
    prime_power_residue_function ι N ω = prime_power_residue_function ι N ω' ↔ N ≤ (witt_polynomial_eval_hom ι ω).eqLocus (witt_polynomial_eval_hom ι ω') :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩,
    fun h => funext fun a => LinearMap.mem_eqLocus.1 (h a.2)⟩

private theorem weighted_eval_eq_of_low (ψ : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1))) {a : weighted_polynomial_submodule_of_lattice_pairs p m}
    (ha : a ∈ low p m d) : weighted_eval_linear (fun l : Fin d => ψ (lie_preservation_equations l)) a = ψ a := by
  rw [low, Finsupp.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [weighted_eval_linear, LinearMap.sum_apply, Finset.sum_eq_single (⟨i, hi⟩ : Fin d)]
    · simp [lie_preservation_equations]
    · intro l _ hl
      simp [show i ≠ l from fun e => hl (Fin.ext e.symm)]
    · simp
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

private theorem mem_weighted_eval_ker_iff {x : Fin d → ZMod (p ^ (m + 1))} :
    x ∈ (modular_coordinate_additive_map N d).ker ↔ ∀ a ∈ N, weighted_eval_linear x a = 0 := by
  simp [AddMonoidHom.mem_ker, modular_coordinate_additive_map, funext_iff]

private theorem modular_coordinate_map_comp (h : N ≤ low p m d) :
    prime_power_residue_function ι N = modular_coordinate_additive_map N d ∘ fun ω (l : Fin d) => exists_geometric_bound_of_generators (p ^ (m + 1)) (ι l) ω := by
  funext ω a
  refine (weighted_eval_eq_of_low (witt_polynomial_eval_hom ι ω) (h a.2)).symm.trans ?_
  exact congrArg (fun x => weighted_eval_linear x a.1) (funext fun l => congrFun (gram_single_eq ι l) ω)

private theorem ker_inf_eq_sup (h : N ≤ low p m d) (h' : N' ≤ low p m d) :
    (modular_coordinate_additive_map (N ⊓ N') d).ker = (modular_coordinate_additive_map N d).ker ⊔ (modular_coordinate_additive_map N' d).ker := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => mem_weighted_eval_ker_iff.2 fun a ha =>
    mem_weighted_eval_ker_iff.1 hx a ha.1) fun x hx => mem_weighted_eval_ker_iff.2 fun a ha => mem_weighted_eval_ker_iff.1 hx a ha.2)
  obtain ⟨ψ, hN, hN'⟩ := ResidueIdeals.exists_auxiliary_of_orbit_approximation (weighted_eval_linear x) (mem_weighted_eval_ker_iff.1 hx)
  have hy : _ ∈ (modular_coordinate_additive_map N' d).ker :=
    mem_weighted_eval_ker_iff.2 fun a ha => (weighted_eval_eq_of_low ψ (h' ha)).trans (hN' a ha)
  have hxy : x - (fun l : Fin d => ψ (lie_preservation_equations l)) ∈ (modular_coordinate_additive_map N d).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    funext a
    exact (hN a a.2).symm.trans (weighted_eval_eq_of_low ψ (h a.2)).symm
  simpa using AddSubgroup.add_mem_sup hxy hy

private theorem prime_power_mul_eq_iff {i : ℕ} (hi : i ≤ m + 1) (x y : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x = (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * y ↔
      dist_le_of_rare_residue_error p i x = dist_le_of_rare_residue_error p i y := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
  rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, dist_le_of_rare_residue_error, dist_le_of_rare_residue_error, ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_eq_natCast_iff]
  have h := Nat.ModEq.mul_left_cancel_iff' (a := x.val) (b := y.val) (m := p ^ i)
    (pow_ne_zero (m + 1 - i) (Fact.out : p.Prime).ne_zero)
  rwa [← pow_add, Nat.sub_add_cancel hi] at h

private theorem residue_eq_iff_coordinate_eq (hj : ∀ l, j l ≤ m + 1) {ω ω' : characteristic_locus} :
    prime_power_residue_function ι (exists_rational_shift_diagonal g j) ω = prime_power_residue_function ι (exists_rational_shift_diagonal g j) ω' ↔
      ∀ l, dist_le_of_rare_residue_error p (j l) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ω) =
        dist_le_of_rare_residue_error p (j l) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ω') := by
  rw [residue_eq_iff_le_eq_locus, exists_rational_shift_diagonal, iSup_le_iff]
  refine forall_congr' fun l => ?_
  rw [homogeneous_gluing_base_change, Submodule.span_singleton_le_iff_mem, LinearMap.mem_eqLocus, map_smul, map_smul]
  exact prime_power_mul_eq_iff (hj l) _ _

theorem comparison_family_action (g : fib_100 p m) (a : weighted_polynomial_submodule_of_lattice_pairs p m) : prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation _ ι g) (exists_valuation_comparison_family ι a) = exists_valuation_comparison_family ι (g.1 a) :=
  residue_coordinate_equivariance ι two_le_prime_pow_succ g a

theorem uniformization_of_basis_images (g : fib_100 p m) (d : ℕ) :
    siegel_uniformization_1 fun ω (l : Fin d) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ω := by
  convert (uniformization_row_sum (q := p ^ (m + 1)) two_le_prime_pow_succ (Fin.valEmbedding.trans ι : Fin d ↪ ℕ)).prime_power_lift_condition_reindex
    (lie_representation_of_adjoint_generation _ ι g) using 1
  funext ω l
  rw [exists_valuation_comparison_family, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq, ← residue_coordinate_equivariance ι two_le_prime_pow_succ]
  exact congrFun (gram_single_eq ι l) _

theorem uniformization_of_residue_condition {a : weighted_polynomial_submodule_of_lattice_pairs p m} (h : matrix_absolute_value_condition_1 a) : siegel_uniformization_1 (exists_valuation_comparison_family ι a) := by
  obtain ⟨g, rfl⟩ := h
  exact (joint_iff_marginals_and_independence.1 (uniformization_of_basis_images g 1)).1 0

theorem residue_measure_prime_power (h : N ≤ low p m d) :
    DependsOn (prime_power_residue_function ι N) (prime_measure_indices (p ^ (m + 1)) ι d : Set prime_measure_index) := by
  intro ω ω' agree
  rw [modular_coordinate_map_comp h]
  refine congrArg (modular_coordinate_additive_map N d) (funext fun l => ?_)
  simp only [exists_geometric_bound_of_generators, agree _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2))]

theorem residue_observable_mono (h : N ≤ N') : observable_relation (prime_power_residue_function ι N) (prime_power_residue_function ι N') :=
  fun _ _ e => residue_eq_iff_le_eq_locus.2 (h.trans (residue_eq_iff_le_eq_locus.1 e))

theorem valuation_comparison_bound (hj : ∀ l, j l ≤ m + 1) :
    observable_relation (prime_power_residue_function ι (exists_rational_shift_diagonal g j)) (fun ω (l : Fin d) => dist_le_of_rare_residue_error p (j l) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ω)) ∧
    observable_relation (fun ω (l : Fin d) => dist_le_of_rare_residue_error p (j l) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ω)) (prime_power_residue_function ι (exists_rational_shift_diagonal g j)) :=
  ⟨fun _ _ e => (residue_eq_iff_coordinate_eq hj).2 (congrFun e),
    fun _ _ e => funext ((residue_eq_iff_coordinate_eq hj).1 e)⟩

private theorem exists_integral_generators (h : N.FG) : ∃ d, N ≤ low p m d := by
  obtain ⟨s, rfl⟩ := h
  refine ⟨s.sup (·.support.sup id) + 1, Submodule.span_le.2 fun a ha l hl => ?_⟩
  exact Nat.lt_add_one_of_le
    ((Finset.le_sup (f := id) hl).trans (Finset.le_sup (f := (·.support.sup id)) ha))

theorem prime_power_inf_measure (h : N.FG) (h' : N'.FG) :
    characteristic_locus_compatibility_1 (prime_power_residue_function ι N) (prime_power_residue_function ι N') (prime_power_residue_function ι (N ⊓ N')) := by
  obtain ⟨d, hd⟩ := exists_integral_generators (h.sup h')
  obtain ⟨hN, hN'⟩ := sup_le_iff.1 hd
  rw [modular_coordinate_map_comp hN, modular_coordinate_map_comp hN', modular_coordinate_map_comp (inf_le_left.trans hN)]
  exact ResidueIdeals.measure_condition_comp (uniformization_row_sum two_le_prime_pow_succ (Fin.valEmbedding.trans ι)) _ _ _
    (ker_inf_eq_sup hN hN')

end Ari_102.Pri_101
