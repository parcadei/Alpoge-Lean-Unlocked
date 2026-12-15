module

public import P.MeasurableSetArithmeticFamily_M59107
public import P.ArithmeticFunctionFamilyOfIntertwining_M61352
import P.AdjointRelationOfTraceSqEq_M12741
import P.CompatiblePairsBoundedSublattice_M38440
import P.SquareIntegrableOfLevelCells_M64333

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → characteristic_locus → ZMod (p ^ n)}

def shear_residue_pairs (z : σ → ℤ) (E : σ × Bool → characteristic_locus → ZMod (p ^ n)) : σ × Bool → characteristic_locus → ZMod (p ^ n)
  | (β, false) => E (β, false) + (z β : ZMod (p ^ n)) • E (β, true)
  | (β, true) => E (β, true)
def paired_coordinate_weights (n : ℕ) (j : σ → ℕ) (s t : σ → ℝ≥0) : (σ × Bool) × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = j q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def analytic_relation_fraction (ζ : number_field_zeta_condition.IndependentSum W n) (j : σ → ℕ) (E : σ × Bool → characteristic_locus → ZMod (p ^ n)) (z : σ → ℤ) (s t : σ → ℝ≥0) : W.M.F :=
  ζ (shear_residue_pairs z E) (paired_coordinate_weights n j s t)
private theorem fraction_eq_paired_weight (z : σ → ℤ) (s t : σ → ℝ≥0) : analytic_relation_fraction ζ j E z s t = ζ (shear_residue_pairs z E) (paired_coordinate_weights n j s t) := rfl

structure ModularDivisibilityData (ζ : number_field_zeta_condition.IndependentSum W n) (κ : ℝ) (j : σ → ℕ) (E : σ × Bool → characteristic_locus → ZMod (p ^ n)) where
  ex : BlockNormalForm ζ κ
  lt : ∀ β, j β < n
  eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 fun ω α => E α ω
  b : ResidueMeasureFamily ζ κ j E

theorem compatible_prime_pair {m : ℕ} {Ω : Fin_101.{0} (padic_matrix_set_transform p)} (X : EquivariantPrimeFamily m Ω κ) : Mri_100.compatible_ring_filtrations (X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 1) (m + 1))) (X.ζ (hyp 1 1)) :=
  gluing_at_succ (p := p) (lie_preservation_equations 1) ▸ (X.exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.zeta_hyperplane_family 1).adj_100 1

section GaloisEquivariantPlaneData
variable {m : ℕ}
private theorem span_singleton_condition (v : weighted_polynomial_submodule_of_lattice_pairs p m) : weighted_bound_condition (.span _ {v} : WeightedIrreducibilityBounds p m) := .inl (Submodule.fg_span_singleton v)
private theorem weighted_bound_at_one (l : ℕ) : weighted_bound_condition (hyp 1 l : WeightedIrreducibilityBounds p m) := .inr (hyp_satisfies_condition 1 l)
private theorem lie_equation_mem_hyperplane {l l' : ℕ} (ne : l ≠ l') : lie_preservation_equations l ∈ (hyp 1 l' : WeightedIrreducibilityBounds p m) :=
  Submodule.subset_span ⟨l, ne, rfl⟩
private theorem lie_span_hyperplane_bound (w : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {lie_preservation_equations 0 + w • lie_preservation_equations 1} : WeightedIrreducibilityBounds p m) (hyp 1 0) := by
  obtain ⟨g, zero, off, -⟩ := exists_diagonal_residue_shift (1 : fib_100 p m) w
  have sta_101 : hyp g 0 = hyp 1 0 := congrArg (Submodule.span _) (Set.image_congr off)
  have := is_compl_span_hyperplane g 0
  rwa [zero, sta_101] at this
end GaloisEquivariantPlaneData

namespace ModularDivisibilityData
variable (d : ModularDivisibilityData ζ κ j E)
def ranked_value_space_of_polynomial_relations (β : σ) (z : ZMod (p ^ (j β + 1))) : Sig_100 W.M := ((d.b.X β).energy_gap_le_perturbed_norm_sq z).map (d.b.eta_100 β)
def exists_conjugate_stabilizer (β : σ) : Sig_100 W.M := Sig_100.map (d.b.eta_100 β) ⟨_, _, compatible_prime_pair (d.b.X β)⟩
structure CellTailIdentities (C : Fin_102 (Ari_100 σ) (W.M.Sub Unit)) : Prop where
  tail_cell_eq_step : ∀ β a, C.cell {ω | a ≤ (ω β).1} = (d.ranked_value_space_of_polynomial_relations β 0).up.step a
  cell_neg_ge_eq_step : ∀ β a, C.cell {ω | a ≤ -(ω β).1} = (d.ranked_value_space_of_polynomial_relations β 0).exi_145.step a
  cell_upper_tail_eq_step : ∀ β a, C.cell {ω | a ≤ (ω β).2} = (d.exists_conjugate_stabilizer β).up.step a
  cell_neg_coord_eq_step : ∀ β a, C.cell {ω | a ≤ -(ω β).2} = (d.exists_conjugate_stabilizer β).exi_145.step a
  the_104 : ∀ S, (∀ β, (d.ranked_value_space_of_polynomial_relations β 0).filtration_pair_compatible_1 S ∧ (d.exists_conjugate_stabilizer β).filtration_pair_compatible_1 S) → C.filtration_pair_compatible_1 S

private abbrev Z (β : σ) (N : WeightedIrreducibilityBounds p (j β)) : W.M.F := induced_element_map (d.b.eta_100 β) ((d.b.X β).ζ N)

private theorem ranked_value_apply (β : σ) (w : ZMod (p ^ (j β + 1))) :
    (d.ranked_value_space_of_polynomial_relations β w).up = d.Z β (.span _ {lie_preservation_equations 0 + w • lie_preservation_equations 1}) := by
  rw [← gluing_at_succ]
  exact congrArg (induced_element_map (d.b.eta_100 β)) ((d.b.X β).base_change_linear_combination w)
private theorem ranked_value_zero (β : σ) : (d.ranked_value_space_of_polynomial_relations β 0).up = d.Z β (.span _ {lie_preservation_equations 0}) := by
  rw [ranked_value_apply, zero_smul, add_zero]
private theorem descent_eq_special_value (β : σ) (w : ZMod (p ^ (j β + 1))) : (d.ranked_value_space_of_polynomial_relations β w).exi_145 = d.Z β (hyp 1 0) := rfl
private theorem conjugate_stabilizer_underlying_space (β : σ) : (d.exists_conjugate_stabilizer β).up = d.Z β (.span _ {lie_preservation_equations 1}) := by
  rw [← gluing_at_succ]
  rfl
private theorem stabilizer_descent_eq_hyperplane (β : σ) : (d.exists_conjugate_stabilizer β).exi_145 = d.Z β (hyp 1 1) := rfl

private theorem weighted_matrix_of_common_level {β : σ} {A A' N : WeightedIrreducibilityBounds p (j β)} (o : Mri_100.compatible_ring_filtrations ((d.b.X β).ζ A) ((d.b.X β).ζ A'))
    (h : Mri_100.weighted_witt_matrix_condition ((d.b.X β).ζ A) ((d.b.X β).ζ A') ((d.b.X β).ζ N)) :
    Mri_100.weighted_witt_matrix_condition (d.Z β A) (d.Z β A') (d.Z β N) := by
  refine ((Fin_101.compatible_pair_map_iff _ _ o).filtration_split_iff _).2 ?_
  rw [Fin_101.pairing_map_map, Fin_101.pairing_map_map]
  exact (o.filtration_split_iff _).1 h

private theorem weighted_matrix_change_level {β β' : σ} (ne : β ≠ β') {A A' : WeightedIrreducibilityBounds p (j β)} {N : WeightedIrreducibilityBounds p (j β')} (hA : weighted_bound_condition A)
    (hA' : weighted_bound_condition A') (hN : weighted_bound_condition N) (o : Mri_100.compatible_ring_filtrations (d.Z β A) (d.Z β A')) :
    Mri_100.weighted_witt_matrix_condition (d.Z β A) (d.Z β A') (d.Z β' N) := by
  refine (o.filtration_split_iff _).2 ?_
  rw [d.b.ske_100 β' β N A ne.symm hN hA, d.b.ske_100 β' β N A' ne.symm hN hA', add_zero]

private theorem weighted_matrix_condition_of_bound {β β' : σ} (ne : β ≠ β') (w : ZMod (p ^ (j β + 1))) {N : WeightedIrreducibilityBounds p (j β')} (hN : weighted_bound_condition N) :
    (d.ranked_value_space_of_polynomial_relations β w).weighted_witt_matrix_condition (d.Z β' N) := by
  have o := (d.ranked_value_space_of_polynomial_relations β w).adj_100
  rw [Sig_100.weighted_witt_matrix_condition, ranked_value_apply, descent_eq_special_value] at *
  exact d.weighted_matrix_change_level ne (span_singleton_condition _) (weighted_bound_at_one 0) hN o

private theorem weighted_matrix_of_one_mem (β : σ) (w : ZMod (p ^ (j β + 1))) {N : WeightedIrreducibilityBounds p (j β)} (hN : weighted_bound_condition N)
    (e : N ≤ hyp 1 0 ∨ lie_preservation_equations 0 + w • lie_preservation_equations 1 ∈ N) : (d.ranked_value_space_of_polynomial_relations β w).weighted_witt_matrix_condition (d.Z β N) := by
  have exists_bihomogeneous_coordinates := (d.b.X β).exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses
  have fg := Submodule.fg_span_singleton (R := ZMod (p ^ (j β + 1))) (lie_preservation_equations 0 + w • lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p (j β))
  rw [Sig_100.weighted_witt_matrix_condition, ranked_value_apply, descent_eq_special_value]
  refine d.weighted_matrix_of_common_level (exists_bihomogeneous_coordinates.adj_100 (.inl fg) (weighted_bound_at_one 0) (lie_span_hyperplane_bound w)) ?_
  rcases e with e | e
  · exact exists_bihomogeneous_coordinates.weighted_condition_of_is_compl fg (hyp_satisfies_condition 1 0) (lie_span_hyperplane_bound w) hN (.inr e)
  · exact exists_bihomogeneous_coordinates.weighted_matrix_of_le_or_le fg (hyp_satisfies_condition 1 0) (lie_span_hyperplane_bound w) hN
      (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 e))

private theorem commute_local_parameter_pow : Mri_100.Pai_100 (fun α : σ × Bool => d.Z α.1 (.span _ {lie_preservation_equations α.2.toNat}))
    fun α => d.Z α.1 (hyp 1 α.2.toNat) := by
  have frame := fun β => (d.b.X β).exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.zeta_hyperplane_family 1
  have adj_100 := fun α : σ × Bool => Fin_101.compatible_pair_map_iff _ (d.b.eta_100 α.1 Unit) ((frame α.1).adj_100 α.2.toNat)
  refine ⟨adj_100, fun ⟨β, b⟩ ⟨β', b'⟩ => ?_⟩
  rcases eq_or_ne β β' with rfl | ne
  · exact ((frame β).the_104 b.toNat b'.toNat).imp (d.weighted_matrix_of_common_level ((frame β).adj_100 _)) (d.weighted_matrix_of_common_level ((frame β).adj_100 _))
  · exact ⟨d.weighted_matrix_change_level ne (span_singleton_condition _) (weighted_bound_at_one _) (span_singleton_condition _) (adj_100 (β, b)),
      d.weighted_matrix_change_level ne (span_singleton_condition _) (weighted_bound_at_one _) (weighted_bound_at_one _) (adj_100 (β, b))⟩

theorem exists_cell_measure_of_steps : ∃ C, d.CellTailIdentities C := by
  obtain ⟨C, coord, the_104⟩ := d.commute_local_parameter_pow.exists_cell_measure_of_steps
  let π : (σ × Bool → ℝ) → Ari_100 σ := fun x β => (x (β, false), x (β, true))
  have mea_102 : Measurable π := by fun_prop
  refine ⟨C.exi_108 π mea_102, fun β a => ?_, fun β a => (coord (β, false) a).2, fun β a => ?_,
    fun β a => (coord (β, true) a).2, fun S hS E hE => the_104 S (fun ⟨β, b⟩ => ?_) _ (mea_102 hE)⟩
  · exact d.ranked_value_zero β ▸ (coord (β, false) a).1
  · exact d.conjugate_stabilizer_underlying_space β ▸ (coord (β, true) a).1
  · have local_derivation_defect_le := hS β
    rw [Sig_100.filtration_pair_compatible_1, Sig_100.filtration_pair_compatible_1, ranked_value_zero, conjugate_stabilizer_underlying_space] at local_derivation_defect_le
    cases b
    exacts [local_derivation_defect_le.1, local_derivation_defect_le.2]
def C : Fin_102 (Ari_100 σ) (W.M.Sub Unit) := d.exists_cell_measure_of_steps.choose
theorem cone_condition : d.CellTailIdentities d.C := d.exists_cell_measure_of_steps.choose_spec

include d in
theorem uniformization_shear_2 (z : σ → ℤ) : siegel_uniformization_1 fun ω α => shear_residue_pairs z E α ω := by
  let finite_polynomial_system_estimate : (σ → ℤ) → (σ × Bool → ZMod (p ^ n)) → σ × Bool → ZMod (p ^ n) := fun z x α =>
    if α.2 then x α else x α + z α.1 * x (α.1, true)
  have inv : ∀ z z' x, z + z' = 0 → finite_polynomial_system_estimate z (finite_polynomial_system_estimate z' x) = x := fun z z' x e => funext fun ⟨β, b⟩ => by
    have : (z β : ZMod (p ^ n)) + z' β = 0 := by rw [← Int.cast_add, ← Pi.add_apply, e, Pi.zero_apply, Int.cast_zero]
    cases b
    · simp only [finite_polynomial_system_estimate, Bool.false_eq_true, ite_false, ite_true]
      linear_combination x (β, true) * this
    · simp [finite_polynomial_system_estimate]
  let e : (σ × Bool → ZMod (p ^ n)) ≃ (σ × Bool → ZMod (p ^ n)) :=
    ⟨finite_polynomial_system_estimate z, finite_polynomial_system_estimate (-z), fun x => inv _ _ x (neg_add_cancel z), fun x => inv _ _ x (add_neg_cancel z)⟩
  convert d.eventually_norm_sub_fderiv_le_second_variable.comp (uniform_fibers_of_equiv e) using 1
  ext ω ⟨β, b⟩
  cases b <;> simp [shear_residue_pairs, e, finite_polynomial_system_estimate]

private theorem relation_fraction_single_1 (z : σ → ℤ) (β : σ) (b : Bool) {s t : σ → ℝ≥0}
    (e : ∀ α : σ × Bool, (if α.2 then t α.1 else s α.1) = if α = (β, b) then 1 else 0) :
    analytic_relation_fraction ζ j E z s t = ζ (fun _ : Unit => shear_residue_pairs z E (β, b)) (Pi.single ((), ⟨j β, d.lt β⟩) 1) := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  let i : Unit ↪ σ × Bool := ⟨fun _ => (β, b), fun _ _ _ => rfl⟩
  rw [fraction_eq_paired_weight, zeta.sub _ i _ (d.uniformization_shear_2 z) fun q hq => ?_]
  · refine congrArg _ (funext fun ⟨⟨⟩, k⟩ => ?_)
    change paired_coordinate_weights n j s t ((β, b), k) = _
    rw [paired_coordinate_weights, e, ite_eq_left rfl]
    simp only [Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, true_and]
  · have ne : q.1 ≠ (β, b) := fun h => hq ⟨(), h.symm⟩
    simp only [paired_coordinate_weights, e, ite_eq_right ne, ite_self]

theorem fraction_single_eval (z : σ → ℤ) (β : σ) : analytic_relation_fraction ζ j E z (Pi.single β 1) 0 = (d.ranked_value_space_of_polynomial_relations β (z β)).up := by
  have line := d.b.residue_index_condition β (z β) ⟨j β, d.lt β⟩ le_rfl
  rw [prime_power_reduction_eq_cast_hom (d.lt β), map_intCast, gluing_at_succ] at line
  rw [d.relation_fraction_single_1 z β false fun ⟨β', b⟩ => by cases b <;> simp [Pi.single_apply], ranked_value_apply]
  exact line.symm
theorem relation_fraction_single (z : σ → ℤ) (β : σ) : analytic_relation_fraction ζ j E z 0 (Pi.single β 1) = (d.exists_conjugate_stabilizer β).up := by
  rw [d.relation_fraction_single_1 z β true fun ⟨β', b⟩ => by cases b <;> simp [Pi.single_apply]]
  exact (d.b.rational_field_element β ⟨j β, d.lt β⟩ le_rfl).symm
include d in
theorem analytic_relation_fraction_add (z : σ → ℤ) (s t s' t' : σ → ℝ≥0) :
    analytic_relation_fraction ζ j E z (s + s') (t + t') = analytic_relation_fraction ζ j E z s t ⊞₂ analytic_relation_fraction ζ j E z s' t' := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [fraction_eq_paired_weight, fraction_eq_paired_weight, fraction_eq_paired_weight, ← zeta.add _ _ _ (d.uniformization_shear_2 z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [paired_coordinate_weights, Pi.add_apply]
  split_ifs <;> simp
include d in
private theorem analytic_relation_smul (z : σ → ℤ) (c : ℝ≥0) (s t : σ → ℝ≥0) :
    analytic_relation_fraction ζ j E z (c • s) (c • t) = c • analytic_relation_fraction ζ j E z s t := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [fraction_eq_paired_weight, fraction_eq_paired_weight, ← zeta.smul _ _ _ (d.uniformization_shear_2 z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [paired_coordinate_weights, Pi.smul_apply]
  split_ifs <;> simp

private theorem relation_induction_on_generators (z : σ → ℤ) {P : (σ → ℝ≥0) → (σ → ℝ≥0) → W.M.F → Prop} (zero : P 0 0 0)
    (add : ∀ s t y s' t' y', P s t y → P s' t' y' → P (s + s') (t + t') (y ⊞₂ y'))
    (left : ∀ β c, P (Pi.single β c) 0 (c • (d.ranked_value_space_of_polynomial_relations β (z β)).up))
    (right : ∀ β c, P 0 (Pi.single β c) (c • (d.exists_conjugate_stabilizer β).up)) (s t : σ → ℝ≥0) : P s t (analytic_relation_fraction ζ j E z s t) := by
  have origin : analytic_relation_fraction ζ j E z 0 0 = 0 := by simpa using d.analytic_relation_smul z 0 0 0
  have sum : ∀ s t s' t', P s t (analytic_relation_fraction ζ j E z s t) → P s' t' (analytic_relation_fraction ζ j E z s' t') →
      P (s + s') (t + t') (analytic_relation_fraction ζ j E z (s + s') (t + t')) := fun s t s' t' h h' =>
    d.analytic_relation_fraction_add z s t s' t' ▸ add _ _ _ _ _ _ h h'
  have left' : P s 0 (analytic_relation_fraction ζ j E z s 0) := by
    induction s using Pi.single_induction with
    | zero => rwa [origin]
    | add s s' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := left β c
      rwa [← d.fraction_single_eval z β, ← d.analytic_relation_smul, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  have right' : P 0 t (analytic_relation_fraction ζ j E z 0 t) := by
    induction t using Pi.single_induction with
    | zero => rwa [origin]
    | add t t' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := right β c
      rwa [← d.relation_fraction_single z β, ← d.analytic_relation_smul, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  simpa only [add_zero, zero_add] using sum _ _ _ _ left' right'

theorem local_affine_relation (β : σ) (w : ZMod (p ^ (j β + 1))) (z : σ → ℤ) {s t : σ → ℝ≥0} (hs : s β = 0) :
    (d.ranked_value_space_of_polynomial_relations β w).weighted_witt_matrix_condition (analytic_relation_fraction ζ j E z s t) := by
  have o := (d.ranked_value_space_of_polynomial_relations β w).adj_100
  refine d.relation_induction_on_generators z (P := fun s _ y => s β = 0 → (d.ranked_value_space_of_polynomial_relations β w).weighted_witt_matrix_condition y) (fun _ => o.weighted_condition_const 0)
    (fun s _ _ s' _ _ h h' e => ?_) (fun β' c e => ?_) (fun β' c _ => o.weighted_matrix_condition_smul_2 ?_ c) s t hs
  · obtain ⟨e₁, e₂⟩ := add_eq_zero.1 e
    exact o.weighted_matrix_condition_add_2 (h e₁) (h' e₂)
  · rcases eq_or_ne β β' with rfl | ne
    · obtain rfl : c = 0 := by simpa using e
      rw [MetricCone.nnreal_zero_smul]
      exact o.weighted_condition_const 0
    · exact o.weighted_matrix_condition_smul_2 (d.ranked_value_apply β' _ ▸ d.weighted_matrix_condition_of_bound ne w (span_singleton_condition _)) c
  · rw [conjugate_stabilizer_underlying_space]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.weighted_matrix_of_one_mem β w (span_singleton_condition _)
        (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 (lie_equation_mem_hyperplane one_ne_zero)))
    · exact d.weighted_matrix_condition_of_bound ne w (span_singleton_condition _)
theorem ranked_value_spaces_compatible {β β' : σ} (h : β ≠ β') (w w') :
    (d.ranked_value_space_of_polynomial_relations β w).weighted_witt_matrix_condition (d.ranked_value_space_of_polynomial_relations β' w').up ∧ (d.ranked_value_space_of_polynomial_relations β w).weighted_witt_matrix_condition (d.ranked_value_space_of_polynomial_relations β' w').exi_145 :=
  ⟨d.ranked_value_apply β' w' ▸ d.weighted_matrix_condition_of_bound h w (span_singleton_condition _), d.weighted_matrix_condition_of_bound h w (weighted_bound_at_one 0)⟩

private theorem exists_coordinate_representatives_1 : ∃ f g : σ → Lp ℝ 2 d.C.ν, ∀ β,
    ((f β =ᵐ[d.C.ν] fun ω => (ω β).1) ∧ d.C.norm_kronecker_eq_mul (f β) = (d.ranked_value_space_of_polynomial_relations β 0).up ∧ d.C.norm_kronecker_eq_mul (-f β) = (d.ranked_value_space_of_polynomial_relations β 0).exi_145) ∧
      (g β =ᵐ[d.C.ν] fun ω => (ω β).2) ∧ d.C.norm_kronecker_eq_mul (g β) = (d.exists_conjugate_stabilizer β).up ∧ d.C.norm_kronecker_eq_mul (-g β) = (d.exists_conjugate_stabilizer β).exi_145 := by
  choose f hf using fun β => ExtendedMeasureBounds.exists_lp_representative_with_opposite_values d.C (g := fun ω => (ω β).1) (by fun_prop)
    fun a => ⟨d.cone_condition.tail_cell_eq_step β a, d.cone_condition.cell_neg_ge_eq_step β a⟩
  choose g hg using fun β => ExtendedMeasureBounds.exists_lp_representative_with_opposite_values d.C (g := fun ω => (ω β).2) (by fun_prop)
    fun a => ⟨d.cone_condition.cell_upper_tail_eq_step β a, d.cone_condition.cell_neg_coord_eq_step β a⟩
  exact ⟨f, g, fun β => ⟨hf β, hg β⟩⟩

private theorem cell_neg_parameter_eq_step (β : σ) (a : ℝ) :
    d.C.cell {ω | a ≤ elliptic_quotient_parameter ω β} = (d.Z β (.span _ {lie_preservation_equations 0} ⊔ .span _ {lie_preservation_equations 1})).step a ∧
      d.C.cell {ω | a ≤ -elliptic_quotient_parameter ω β} = (d.Z β (hyp 1 0 ⊓ hyp 1 1)).step a := by
  obtain ⟨f, g, h⟩ := d.exists_coordinate_representatives_1
  obtain ⟨⟨lie_generators_eq_smul, transform_polynomial_pair, fd⟩, eg, is_unit_det_of_mem_group, g_of_lefschetz_and_symmetric_operators⟩ := h β
  have exists_bihomogeneous_coordinates := (d.b.X β).exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses
  have mea_102 : Measurable fun ω : Ari_100 σ => elliptic_quotient_parameter ω β := (measurable_pi_apply β).comp measurable_quotient_parameter
  have e : ⇑(f β + g β) =ᵐ[d.C.ν] fun ω => elliptic_quotient_parameter ω β := (Lp.coeFn_add _ _).trans (lie_generators_eq_smul.add eg)
  have le : (.span _ {lie_preservation_equations 1} : WeightedIrreducibilityBounds p (j β)) ≤ hyp 1 0 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (lie_equation_mem_hyperplane one_ne_zero)
  have le' : (.span _ {lie_preservation_equations 0} : WeightedIrreducibilityBounds p (j β)) ≤ hyp 1 1 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (lie_equation_mem_hyperplane zero_ne_one)
  constructor
  · rw [← d.C.coordinate_relation_bound _ mea_102 e, d.C.second_derivative_add, transform_polynomial_pair, is_unit_det_of_mem_group, ranked_value_zero, conjugate_stabilizer_underlying_space, ← Fin_101.map_binary_sum,
      exists_bihomogeneous_coordinates.zeta_join_of_disjoint (span_singleton_condition (lie_preservation_equations 0)) (span_singleton_condition _) ((is_compl_span_hyperplane 1 0).disjoint.mono_right le)]
  · rw [← d.C.coordinate_relation_bound _ mea_102.fun_neg ((Lp.coeFn_neg _).trans e.neg), neg_add, d.C.second_derivative_add, fd, g_of_lefschetz_and_symmetric_operators, descent_eq_special_value, stabilizer_descent_eq_hyperplane,
      ← Fin_101.map_binary_sum, exists_bihomogeneous_coordinates.zeta_add_of_codisjoint (weighted_bound_at_one 0) (weighted_bound_at_one 1)
        ((is_compl_span_hyperplane 1 0).codisjoint.symm.mono_right le')]

theorem filtration_compatible_cell (β : σ) (w : ZMod (p ^ (j β + 1))) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    (d.ranked_value_space_of_polynomial_relations β w).filtration_pair_compatible_1 (d.C.cell (elliptic_quotient_parameter ⁻¹' F)) := by
  have energy_gap_le_perturbed_norm_sq : ∀ β', weighted_bound_condition (.span _ {lie_preservation_equations 0} ⊔ .span _ {lie_preservation_equations 1} : WeightedIrreducibilityBounds p (j β')) := fun _ => (span_singleton_condition _).ana_100 (span_singleton_condition _)
  have com_108 : ∀ β', weighted_bound_condition (hyp 1 0 ⊓ hyp 1 1 : WeightedIrreducibilityBounds p (j β')) := fun _ => (weighted_bound_at_one 0).log_quadratic_bound (weighted_bound_at_one 1)
  refine (d.ranked_value_space_of_polynomial_relations β w).adj_100.compatible_pairs_bounded_sublattice.cell_preimage_mem d.C measurable_quotient_parameter (fun β' a => ?_) (fun β' a => ?_) hF
  · rw [(d.cell_neg_parameter_eq_step β' a).1]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.weighted_matrix_of_one_mem β w (energy_gap_le_perturbed_norm_sq β) (.inr (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
        (Submodule.smul_mem _ w (Submodule.mem_span_singleton_self _)))) a
    · exact d.weighted_matrix_condition_of_bound ne w (energy_gap_le_perturbed_norm_sq β') a
  · rw [(d.cell_neg_parameter_eq_step β' a).2]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.weighted_matrix_of_one_mem β w (com_108 β) (.inl inf_le_left) a
    · exact d.weighted_matrix_condition_of_bound ne w (com_108 β') a
theorem step_eq_superlevel_cell (s t : σ → ℝ≥0) (c : ℝ) : (analytic_relation_fraction ζ j E 0 s t).step c = d.C.cell {ω | c ≤ polynomial_expression_bound_map_of_monomials s t ω} := by
  obtain ⟨f, g, h⟩ := d.exists_coordinate_representatives_1
  have level : ∃ u : Lp ℝ 2 d.C.ν, u =ᵐ[d.C.ν] polynomial_expression_bound_map_of_monomials s t ∧ d.C.norm_kronecker_eq_mul u = analytic_relation_fraction ζ j E 0 s t := by
    refine d.relation_induction_on_generators 0 (P := fun s t y => ∃ u : Lp ℝ 2 d.C.ν, u =ᵐ[d.C.ν] polynomial_expression_bound_map_of_monomials s t ∧ d.C.norm_kronecker_eq_mul u = y)
      ⟨0, (Lp.coeFn_zero ..).trans (.of_forall fun ω => by simp [polynomial_expression_bound_map_of_monomials]), d.C.zero_backward_orbit⟩ ?_ (fun β c => ?_)
      (fun β c => ?_) s t
    · rintro s t _ s' t' _ ⟨u, map_partial_sum, rfl⟩ ⟨u', h_loc_10464, rfl⟩
      refine ⟨u + u', ((Lp.coeFn_add _ _).trans (map_partial_sum.add h_loc_10464)).trans (.of_forall fun ω => ?_), d.C.second_derivative_add u u'⟩
      simp only [polynomial_expression_bound_map_of_monomials, Pi.add_apply, NNReal.coe_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun β _ => by ring
    · refine ⟨(c : ℝ) • f β, ?_, by rw [d.C.kronecker_norm_nonneg_smul, (h β).1.2.1, Pi.zero_apply, Int.cast_zero]⟩
      filter_upwards [Lp.coeFn_smul (c : ℝ) (f β), (h β).1.1] with ω e e'
      simp [e, e', polynomial_expression_bound_map_of_monomials, Pi.single_apply, apply_ite NNReal.toReal]
    · refine ⟨(c : ℝ) • g β, ?_, by rw [d.C.kronecker_norm_nonneg_smul, (h β).2.2.1]⟩
      filter_upwards [Lp.coeFn_smul (c : ℝ) (g β), (h β).2.1] with ω e e'
      simp [e, e', polynomial_expression_bound_map_of_monomials, Pi.single_apply, apply_ite NNReal.toReal]
  obtain ⟨u, map_partial_sum, hu⟩ := level
  rw [← hu, d.C.coordinate_relation_bound u (measurable_fraction_generators s t) map_partial_sum]

include d in
private theorem relation_fraction_add_single (z : σ → ℤ) (β : σ) (c : ℤ) {s t : σ → ℝ≥0} (h : s β ≤ t β) :
    analytic_relation_fraction ζ j E (z + Pi.single β c) s t = analytic_relation_fraction ζ j E z s t := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [fraction_eq_paired_weight, fraction_eq_paired_weight, ← zeta.finite_polynomial_system_estimate (shear_residue_pairs z E) _ (β, false) (β, true) 1 c (by simp) isUnit_one (d.uniformization_shear_2 z) fun m => ?_]
  · refine congrArg (ζ · _) (funext fun ⟨β', b⟩ => funext fun ω => ?_)
    cases b
    · rcases eq_or_ne β' β with rfl | ne
      · simp [shear_residue_pairs, add_mul, add_assoc]
      · simp [shear_residue_pairs, ne]
    · simp [shear_residue_pairs]
  · refine Finset.sum_le_sum fun i _ => ?_
    simp only [paired_coordinate_weights, Bool.false_eq_true, ite_false, ite_true]
    split_ifs
    exacts [h, le_rfl, le_rfl]
include d in
theorem exists_base_coordinates_of_galois_stable_line (z : σ → ℤ) {s t : σ → ℝ≥0} (h : s ≤ t) : analytic_relation_fraction ζ j E z s t = analytic_relation_fraction ζ j E 0 s t := by
  have shift : ∀ z', analytic_relation_fraction ζ j E (z' + z) s t = analytic_relation_fraction ζ j E z' s t := by
    induction z using Pi.single_induction with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => exact fun z' => by rw [← add_assoc, h₂, h₁]
    | single β c => exact fun z' => d.relation_fraction_add_single z' β c (h β)
  simpa using shift 0
include d in
theorem move (z : σ → ℤ) : ∃ g : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, eta_100 (g S) = eta_100 S) ∧
    ∀ s t c, g ((analytic_relation_fraction ζ j E 0 s t).step c) = (analytic_relation_fraction ζ j E z s t).step c := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  obtain ⟨g, hg⟩ := conj' (d.uniformization_shear_2 0).1 (d.uniformization_shear_2 z).1 (FiniteMeasureModels.uniformizations_equivalent (d.uniformization_shear_2 0) (d.uniformization_shear_2 z))
  have frame : (fun α => prime_power_lift_condition_reindex g (shear_residue_pairs 0 E α)) = shear_residue_pairs z E := funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  refine ⟨(lattice_action_hom ⟨W.act, W.ratio_multiplier_eq⟩ g).1, W.ratio_multiplier_eq g Unit, fun s t c => ?_⟩
  rw [fraction_eq_paired_weight, fraction_eq_paired_weight, ← frame, ← zeta.modular_action_equivariance _ _ g (d.uniformization_shear_2 0)]
  rfl
end ModularDivisibilityData

end Ari_102.Pri_101.prime_power_bound_condition
