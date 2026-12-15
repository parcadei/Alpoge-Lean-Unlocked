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

private def weighted_eval_linear {d : ℕ} (x : Fin d → ZMod (p ^ (m + 1))) : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
  ∑ l : Fin d, x l • Finsupp.lapply (l : ℕ)

private def modular_coordinate_additive_map (N : WeightedIrreducibilityBounds p m) (d : ℕ) : (Fin d → ZMod (p ^ (m + 1))) →+ N → ZMod (p ^ (m + 1)) :=
  .mk' (fun x a => weighted_eval_linear x a.1) fun x y => funext fun a => by simp [weighted_eval_linear, add_mul, Finset.sum_add_distrib]

variable {ι} [Fact p.Prime] {N N' : WeightedIrreducibilityBounds p m} {g : fib_100 p m} {d : ℕ} {j : Fin d → ℕ}

private theorem two_le_prime_pow_succ : 2 ≤ p ^ (m + 1) := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)

private theorem residue_eq_iff_le_eq_locus {ω ω' : characteristic_locus} : prime_power_residue_function ι N ω = prime_power_residue_function ι N ω' ↔ N ≤ (witt_polynomial_eval_hom ι ω).eqLocus (witt_polynomial_eval_hom ι ω') :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩, fun h => funext fun a => h a.2⟩

private theorem weighted_eval_eq_of_low (ψ : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1))) {a : weighted_polynomial_submodule_of_lattice_pairs p m} (ha : a ∈ low p m d) :
    weighted_eval_linear (fun l : Fin d => ψ (lie_preservation_equations l)) a = ψ a := by
  rw [low, Finsupp.supported_eq_span_single] at ha
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨l, rfl⟩ : ∃ l' : Fin d, (l' : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
  simp [weighted_eval_linear, Finsupp.single_apply, Fin.val_inj]

private theorem mem_weighted_eval_ker_iff {x : Fin d → ZMod (p ^ (m + 1))} : x ∈ (modular_coordinate_additive_map N d).ker ↔ ∀ a ∈ N, weighted_eval_linear x a = 0 :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩, fun h => funext fun a => h a a.2⟩

private theorem modular_coordinate_map_comp (h : N ≤ low p m d) :
    prime_power_residue_function ι N = modular_coordinate_additive_map N d ∘ fun ω (l : Fin d) => exists_geometric_bound_of_generators (p ^ (m + 1)) (ι l) ω := by
  funext ω a
  simp only [← gram_single_eq]
  exact (weighted_eval_eq_of_low (witt_polynomial_eval_hom ι ω) (h a.2)).symm

private theorem ker_inf_eq_sup (h : N ≤ low p m d) (h' : N' ≤ low p m d) :
    (modular_coordinate_additive_map (N ⊓ N') d).ker = (modular_coordinate_additive_map N d).ker ⊔ (modular_coordinate_additive_map N' d).ker := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨ψ, h_arg_6270, h_arg_14717⟩ := ResidueIdeals.exists_auxiliary_of_orbit_approximation (weighted_eval_linear x) (mem_weighted_eval_ker_iff.1 hx)
    refine AddSubgroup.mem_sup.2 ⟨x - fun l : Fin d => ψ (lie_preservation_equations l), ?_, fun l => ψ (lie_preservation_equations l), ?_, sub_add_cancel _ _⟩
    · exact (modular_coordinate_additive_map N d).sub_mem_ker_iff.2 (funext fun a => ((weighted_eval_eq_of_low ψ (h a.2)).trans (h_arg_6270 a a.2)).symm)
    · exact mem_weighted_eval_ker_iff.2 fun a ha => (weighted_eval_eq_of_low ψ (h' ha)).trans (h_arg_14717 a ha)
  · exact mem_weighted_eval_ker_iff.2 fun a ha => mem_weighted_eval_ker_iff.1 hx a ha.1
  · exact mem_weighted_eval_ker_iff.2 fun a ha => mem_weighted_eval_ker_iff.1 hx a ha.2

private theorem prime_power_mul_eq_iff {i : ℕ} (hi : i ≤ m + 1) (x y : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x = (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * y ↔
      dist_le_of_rare_residue_error p i x = dist_le_of_rare_residue_error p i y := by
  have split : p ^ (m + 1) = p ^ (m + 1 - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  have cast : ∀ z : ZMod (p ^ (m + 1)),
      (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * z = (p ^ (m + 1 - i) * z.val : ℕ) := fun z => by simp
  rw [cast, cast, dist_le_of_rare_residue_error, dist_le_of_rare_residue_error, ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
  nth_rw 1 [split]
  exact Nat.ModEq.mul_left_cancel_iff' (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

private theorem residue_eq_iff_coordinate_eq (hj : ∀ l, j l ≤ m + 1) {ω ω' : characteristic_locus} : prime_power_residue_function ι (exists_rational_shift_diagonal g j) ω = prime_power_residue_function ι (exists_rational_shift_diagonal g j) ω' ↔
    ∀ l, dist_le_of_rare_residue_error p (j l) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ω) = dist_le_of_rare_residue_error p (j l) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ω') := by
  rw [residue_eq_iff_le_eq_locus, exists_rational_shift_diagonal, iSup_le_iff]
  refine forall_congr' fun l => ?_
  rw [homogeneous_gluing_base_change, Submodule.span_singleton_le_iff_mem, LinearMap.mem_eqLocus, LinearMap.map_smul, LinearMap.map_smul]
  exact prime_power_mul_eq_iff (hj l) _ _

theorem uniformization_of_basis_images (g : fib_100 p m) (d : ℕ) : siegel_uniformization_1 fun ω (l : Fin d) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ω := by
  convert (uniformization_row_sum (two_le_prime_pow_succ (p := p) (m := m)) (Fin.valEmbedding.trans ι)).prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation _ ι g) using 1
  funext ω l
  rw [exists_valuation_comparison_family, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq, ← residue_coordinate_equivariance ι two_le_prime_pow_succ, gram_single_eq]
  rfl
theorem uniformization_of_residue_condition {a : weighted_polynomial_submodule_of_lattice_pairs p m} (h : matrix_absolute_value_condition_1 a) : siegel_uniformization_1 (exists_valuation_comparison_family ι a) := by
  obtain ⟨g, rfl⟩ := h
  exact (joint_iff_marginals_and_independence.1 (uniformization_of_basis_images g 1)).1 0
theorem residue_measure_prime_power (h : N ≤ low p m d) : DependsOn (prime_power_residue_function ι N) (prime_measure_indices (p ^ (m + 1)) ι d : Set prime_measure_index) :=
  fun _ _ agree => funext fun a => depends_on_of_support_subset_range ι (fun _ hl => Finset.mem_range.2 (h a.2 hl)) agree
theorem residue_observable_mono (h : N ≤ N') : observable_relation (prime_power_residue_function ι N) (prime_power_residue_function ι N') :=
  fun _ _ e => residue_eq_iff_le_eq_locus.2 (h.trans (residue_eq_iff_le_eq_locus.1 e))
theorem valuation_comparison_bound (hj : ∀ l, j l ≤ m + 1) :
    observable_relation (prime_power_residue_function ι (exists_rational_shift_diagonal g j)) (fun ω (l : Fin d) => dist_le_of_rare_residue_error p (j l) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ω)) ∧
    observable_relation (fun ω (l : Fin d) => dist_le_of_rare_residue_error p (j l) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ω)) (prime_power_residue_function ι (exists_rational_shift_diagonal g j)) :=
  ⟨fun _ _ e => (residue_eq_iff_coordinate_eq hj).2 (congrFun e), fun _ _ e => funext ((residue_eq_iff_coordinate_eq hj).1 e)⟩
theorem comparison_family_action (g : fib_100 p m) (a : weighted_polynomial_submodule_of_lattice_pairs p m) : prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation _ ι g) (exists_valuation_comparison_family ι a) = exists_valuation_comparison_family ι (g.1 a) := residue_coordinate_equivariance ι two_le_prime_pow_succ g a
theorem prime_power_inf_measure (h : N.FG) (h' : N'.FG) : characteristic_locus_compatibility_1 (prime_power_residue_function ι N) (prime_power_residue_function ι N') (prime_power_residue_function ι (N ⊓ N')) := by
  obtain ⟨d, hd⟩ := fg_iff_le_low.1 (h.sup h')
  obtain ⟨h_loc_11668, h_loc_18687⟩ := sup_le_iff.1 hd
  rw [modular_coordinate_map_comp h_loc_11668, modular_coordinate_map_comp h_loc_18687, modular_coordinate_map_comp (inf_le_left.trans h_loc_11668)]
  exact ResidueIdeals.measure_condition_comp (uniformization_row_sum two_le_prime_pow_succ (Fin.valEmbedding.trans ι)) _ _ _ (ker_inf_eq_sup h_loc_11668 h_loc_18687)

end Ari_102.Pri_101
