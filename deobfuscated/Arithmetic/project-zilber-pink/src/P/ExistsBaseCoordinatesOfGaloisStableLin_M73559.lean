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
def analytic_relation_fraction (ζ : number_field_zeta_condition.IndependentSum W n) (j : σ → ℕ) (E : σ × Bool → characteristic_locus → ZMod (p ^ n)) (z : σ → ℤ)
    (s t : σ → ℝ≥0) : W.M.F :=
  ζ (shear_residue_pairs z E) (paired_coordinate_weights n j s t)
private theorem fraction_eq_paired_weight (z : σ → ℤ) (s t : σ → ℝ≥0) :
    analytic_relation_fraction ζ j E z s t = ζ (shear_residue_pairs z E) (paired_coordinate_weights n j s t) := rfl
structure ModularDivisibilityData (ζ : number_field_zeta_condition.IndependentSum W n) (κ : ℝ) (j : σ → ℕ) (E : σ × Bool → characteristic_locus → ZMod (p ^ n)) where
  ex : BlockNormalForm ζ κ
  lt : ∀ β, j β < n
  eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 fun ω α => E α ω
  b : ResidueMeasureFamily ζ κ j E

theorem compatible_prime_pair {m : ℕ} {Ω : Fin_101.{0} (padic_matrix_set_transform p)} (X : EquivariantPrimeFamily m Ω κ) :
    Mri_100.compatible_ring_filtrations (X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 1) (m + 1))) (X.ζ (hyp 1 1)) := by
  rw [gluing_at_succ]
  exact (X.exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.zeta_hyperplane_family 1).adj_100 1
section GaloisEquivariantPlaneData
variable {m : ℕ}
private theorem span_singleton_condition (v : weighted_polynomial_submodule_of_lattice_pairs p m) : weighted_bound_condition (.span _ {v} : WeightedIrreducibilityBounds p m) :=
  .inl (Submodule.fg_span_singleton _)
private theorem weighted_bound_at_one (l : ℕ) : weighted_bound_condition (hyp 1 l : WeightedIrreducibilityBounds p m) := .inr (hyp_satisfies_condition 1 l)
private theorem lie_equation_mem_hyperplane {l l' : ℕ} (ne : l ≠ l') : lie_preservation_equations l ∈ (hyp 1 l' : WeightedIrreducibilityBounds p m) :=
  Submodule.subset_span ⟨l, ne, rfl⟩
private theorem lie_span_hyperplane_bound (w : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {lie_preservation_equations 0 + w • lie_preservation_equations 1} : WeightedIrreducibilityBounds p m) (hyp 1 0) := by
  have c : IsCompl (.span _ {lie_preservation_equations 0} : WeightedIrreducibilityBounds p m) (hyp 1 0) := is_compl_span_hyperplane 1 0
  have h1 : w • lie_preservation_equations 1 ∈ (hyp 1 0 : WeightedIrreducibilityBounds p m) := Submodule.smul_mem _ w (lie_equation_mem_hyperplane one_ne_zero)
  refine ⟨Submodule.disjoint_def.2 fun _ wed_100 hv' => ?_, codisjoint_iff.2 (top_unique ?_)⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 wed_100
    have := c.disjoint.le_bot ⟨Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _),
      by simpa using Submodule.sub_mem _ hv' (Submodule.smul_mem _ a h1)⟩
    simp at this; simp [this]
  · rw [← c.sup_eq_top]
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right
    have := Submodule.sub_mem _
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (lie_preservation_equations 0 + w • lie_preservation_equations 1)))
      (Submodule.mem_sup_right (S := (.span _ {lie_preservation_equations 0 + w • lie_preservation_equations 1} : WeightedIrreducibilityBounds p m)) h1)
    simpa using this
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
  change induced_element_map (d.b.eta_100 β) ((d.b.X β).energy_gap_le_perturbed_norm_sq w).up = _
  rw [EquivariantPrimeFamily.base_change_linear_combination, gluing_at_succ]
private theorem ranked_value_zero (β : σ) : (d.ranked_value_space_of_polynomial_relations β 0).up = d.Z β (.span _ {lie_preservation_equations 0}) := by
  simp [ranked_value_apply]
private theorem descent_eq_special_value (β : σ) (w : ZMod (p ^ (j β + 1))) : (d.ranked_value_space_of_polynomial_relations β w).exi_145 = d.Z β (hyp 1 0) := rfl
private theorem conjugate_stabilizer_underlying_space (β : σ) : (d.exists_conjugate_stabilizer β).up = d.Z β (.span _ {lie_preservation_equations 1}) := by
  change induced_element_map (d.b.eta_100 β) ((d.b.X β).ζ (homogeneous_gluing_base_change (lie_preservation_equations 1) (j β + 1))) = _
  rw [gluing_at_succ]
private theorem stabilizer_descent_eq_hyperplane (β : σ) : (d.exists_conjugate_stabilizer β).exi_145 = d.Z β (hyp 1 1) := rfl
private theorem weighted_matrix_of_common_level {β : σ} {A A' N : WeightedIrreducibilityBounds p (j β)} (o : Mri_100.compatible_ring_filtrations ((d.b.X β).ζ A) ((d.b.X β).ζ A'))
    (h : Mri_100.weighted_witt_matrix_condition ((d.b.X β).ζ A) ((d.b.X β).ζ A') ((d.b.X β).ζ N)) :
    Mri_100.weighted_witt_matrix_condition (d.Z β A) (d.Z β A') (d.Z β N) := by
  refine ((Fin_101.compatible_pair_map_iff _ _ o).filtration_split_iff _).2 ?_
  rw [Fin_101.pairing_map_map, Fin_101.pairing_map_map]
  exact (o.filtration_split_iff _).1 h
private theorem weighted_matrix_change_level {β β' : σ} (ne : β ≠ β') {A A' : WeightedIrreducibilityBounds p (j β)} {N : WeightedIrreducibilityBounds p (j β')}
    (hA : weighted_bound_condition A) (hA' : weighted_bound_condition A') (hN : weighted_bound_condition N) (o : Mri_100.compatible_ring_filtrations (d.Z β A) (d.Z β A')) :
    Mri_100.weighted_witt_matrix_condition (d.Z β A) (d.Z β A') (d.Z β' N) := by
  refine (o.filtration_split_iff _).2 ?_
  rw [matrix_family_pairing_comm, d.b.ske_100 β β' A N ne hA hN, matrix_family_pairing_comm, d.b.ske_100 β β' A' N ne hA' hN, add_zero]
private theorem weighted_matrix_condition_of_bound {β β' : σ} (ne : β ≠ β') (w : ZMod (p ^ (j β + 1)))
    {N : WeightedIrreducibilityBounds p (j β')} (hN : weighted_bound_condition N) :
    (d.ranked_value_space_of_polynomial_relations β w).weighted_witt_matrix_condition (d.Z β' N) := by
  exact d.weighted_matrix_change_level ne (span_singleton_condition _) (weighted_bound_at_one 0) hN (d.ranked_value_space_of_polynomial_relations β w).adj_100
private theorem weighted_matrix_of_one_mem (β : σ) (w : ZMod (p ^ (j β + 1))) {N : WeightedIrreducibilityBounds p (j β)} (hN : weighted_bound_condition N)
    (e : N ≤ hyp 1 0 ∨ lie_preservation_equations 0 + w • lie_preservation_equations 1 ∈ N) : (d.ranked_value_space_of_polynomial_relations β w).weighted_witt_matrix_condition (d.Z β N) := by
  have c := lie_span_hyperplane_bound w
  have int_109 := (d.b.X β).exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses
  change Mri_100.weighted_witt_matrix_condition (d.ranked_value_space_of_polynomial_relations β w).up (d.ranked_value_space_of_polynomial_relations β w).exi_145 _
  rw [ranked_value_apply, descent_eq_special_value]
  refine d.weighted_matrix_of_common_level (int_109.adj_100 (span_singleton_condition _) (weighted_bound_at_one 0) c) ?_
  exact e.elim (fun e => int_109.weighted_condition_of_is_compl (Submodule.fg_span_singleton _) (hyp_satisfies_condition 1 0) c hN (.inr e))
    fun e => int_109.weighted_matrix_of_le_or_le (Submodule.fg_span_singleton _) (hyp_satisfies_condition 1 0) c hN
      (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 e))
private theorem commute_local_parameter_pow : Mri_100.Pai_100 (fun α : σ × Bool => d.Z α.1 (.span _ {lie_preservation_equations α.2.toNat}))
    fun α => d.Z α.1 (hyp 1 α.2.toNat) := by
  refine ⟨fun α => Fin_101.compatible_pair_map_iff _ _ (((d.b.X α.1).exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.zeta_hyperplane_family 1).adj_100 _),
    fun ⟨β, b⟩ ⟨β', b'⟩ => ?_⟩
  have k := (d.b.X β).exists_bihomogeneous_coordinates.toNormalizedWeightHypotheses.zeta_hyperplane_family 1
  rcases eq_or_ne β β' with rfl | ne
  · exact ⟨d.weighted_matrix_of_common_level (k.adj_100 b.toNat) (k.the_104 _ b'.toNat).1,
      d.weighted_matrix_of_common_level (k.adj_100 b.toNat) (k.the_104 _ b'.toNat).2⟩
  · have o := Fin_101.compatible_pair_map_iff (d.b.φ β) (d.b.eta_100 β Unit) (k.adj_100 b.toNat)
    exact ⟨d.weighted_matrix_change_level ne (span_singleton_condition _) (weighted_bound_at_one _) (span_singleton_condition _) o,
      d.weighted_matrix_change_level ne (span_singleton_condition _) (weighted_bound_at_one _) (weighted_bound_at_one _) o⟩
theorem exists_cell_measure_of_steps : ∃ C, d.CellTailIdentities C := by
  obtain ⟨C₀, coord, the_104⟩ := d.commute_local_parameter_pow.exists_cell_measure_of_steps
  let π : (σ × Bool → ℝ) → Ari_100 σ := fun q β => (q (β, false), q (β, true))
  have hπ : Measurable π := measurable_pi_iff.2 fun β => by fun_prop
  refine ⟨C₀.exi_108 π hπ, fun β a => ?_, fun β a => (coord (β, false) a).2, fun β a => ?_,
    fun β a => (coord (β, true) a).2, fun S hS E hE => the_104 S (fun ⟨β, b⟩ => ?_) _ (hπ hE)⟩
  · rw [ranked_value_zero]; exact (coord (β, false) a).1
  · rw [conjugate_stabilizer_underlying_space]; exact (coord (β, true) a).1
  · cases b
    exacts [by simpa [Sig_100.filtration_pair_compatible_1, ranked_value_zero, descent_eq_special_value] using (hS β).1,
      by simpa [Sig_100.filtration_pair_compatible_1, conjugate_stabilizer_underlying_space, stabilizer_descent_eq_hyperplane] using (hS β).2]
def C : Fin_102 (Ari_100 σ) (W.M.Sub Unit) := d.exists_cell_measure_of_steps.choose
theorem cone_condition : d.CellTailIdentities d.C := d.exists_cell_measure_of_steps.choose_spec
include d in
theorem uniformization_shear_2 (z : σ → ℤ) : siegel_uniformization_1 fun ω α => shear_residue_pairs z E α ω := by
  let e : (σ × Bool → ZMod (p ^ n)) ≃ _ :=
    { toFun := fun v α => if α.2 then v α else v α + z α.1 * v (α.1, true)
      invFun := fun v α => if α.2 then v α else v α - z α.1 * v (α.1, true)
      left_inv := fun v => funext fun ⟨β, b⟩ => by cases b <;> simp
      right_inv := fun v => funext fun ⟨β, b⟩ => by cases b <;> simp }
  have h : (fun ω α => shear_residue_pairs z E α ω) = fun ω => e (fun α => E α ω) := by
    funext ω ⟨β, b⟩; cases b <;> simp [e, shear_residue_pairs]
  rw [h]
  exact ⟨d.eventually_norm_sub_fderiv_le_second_variable.1.imp fun _ hI _ _ h => congrArg e (hI h), fun c => by
    simp only [Equiv.apply_eq_iff_eq_symm_apply]; exact d.eventually_norm_sub_fderiv_le_second_variable.2 _⟩
private theorem relation_fraction_single_1 (z : σ → ℤ) (β : σ) (b : Bool) {s t : σ → ℝ≥0}
    (e : ∀ α : σ × Bool, (if α.2 then t α.1 else s α.1) = if α = (β, b) then 1 else 0) :
    analytic_relation_fraction ζ j E z s t = ζ (fun _ : Unit => shear_residue_pairs z E (β, b)) (Pi.single ((), ⟨j β, d.lt β⟩) 1) := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  have hw : paired_coordinate_weights n j s t = Pi.single ((β, b), (⟨j β, d.lt β⟩ : Fin n)) 1 := by
    funext ⟨α, i⟩; simp only [paired_coordinate_weights, e]
    by_cases h : α = (β, b) <;> simp [Pi.single_apply, h, Fin.ext_iff]
  rw [fraction_eq_paired_weight, hw]
  refine (hz.sub (shear_residue_pairs z E) ⟨fun _ : Unit => (β, b), fun _ _ _ => rfl⟩ _ (d.uniformization_shear_2 z)
    fun q hq => ?_).trans ?_
  · rw [Pi.single_apply, if_neg]; rintro rfl; exact hq ⟨(), rfl⟩
  · congr 1; funext ⟨⟨⟩, i⟩; simp [Pi.single_apply]; exact if_congr (and_iff_right rfl) rfl rfl
theorem fraction_single_eval (z : σ → ℤ) (β : σ) : analytic_relation_fraction ζ j E z (Pi.single β 1) 0 = (d.ranked_value_space_of_polynomial_relations β (z β)).up := by
  have hr : dist_le_of_rare_residue_error p (j β + 1) ((z β : ℤ) : ZMod (p ^ n)) = ((z β : ℤ) : ZMod (p ^ (j β + 1))) := by
    rw [prime_power_reduction_eq_cast_hom (d.lt β), map_intCast]
  rw [d.relation_fraction_single_1 z β false (s := Pi.single β 1) (t := 0) fun ⟨β', c⟩ => by
    cases c <;> simp [Pi.single_apply], ranked_value_apply, ← gluing_at_succ, ← hr]
  exact (d.b.residue_index_condition β _ ⟨j β, d.lt β⟩ le_rfl).symm
theorem relation_fraction_single (z : σ → ℤ) (β : σ) : analytic_relation_fraction ζ j E z 0 (Pi.single β 1) = (d.exists_conjugate_stabilizer β).up := by
  rw [d.relation_fraction_single_1 z β true (s := 0) (t := Pi.single β 1) fun ⟨β', c⟩ => by
    cases c <;> simp [Pi.single_apply]]
  exact (d.b.rational_field_element β ⟨j β, d.lt β⟩ le_rfl).symm
include d in
theorem analytic_relation_fraction_add (z : σ → ℤ) (s t s' t' : σ → ℝ≥0) :
    analytic_relation_fraction ζ j E z (s + s') (t + t') = analytic_relation_fraction ζ j E z s t ⊞₂ analytic_relation_fraction ζ j E z s' t' := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [fraction_eq_paired_weight]
  rw [← hz.add _ _ _ (d.uniformization_shear_2 z)]
  congr 1
  funext q
  simp only [paired_coordinate_weights, Pi.add_apply]
  split_ifs <;> simp
include d in
private theorem analytic_relation_smul (z : σ → ℤ) (c : ℝ≥0) (s t : σ → ℝ≥0) :
    analytic_relation_fraction ζ j E z (c • s) (c • t) = c • analytic_relation_fraction ζ j E z s t := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [fraction_eq_paired_weight]
  rw [← hz.smul _ _ _ (d.uniformization_shear_2 z)]
  congr 1
  funext q
  simp only [paired_coordinate_weights, Pi.smul_apply]
  split_ifs <;> simp
private theorem relation_induction_on_generators (z : σ → ℤ) {P : (σ → ℝ≥0) → (σ → ℝ≥0) → W.M.F → Prop} (zero : P 0 0 0)
    (add : ∀ s t y s' t' y', P s t y → P s' t' y' → P (s + s') (t + t') (y ⊞₂ y'))
    (left : ∀ β c, P (Pi.single β c) 0 (c • (d.ranked_value_space_of_polynomial_relations β (z β)).up))
    (right : ∀ β c, P 0 (Pi.single β c) (c • (d.exists_conjugate_stabilizer β).up)) (s t : σ → ℝ≥0) :
    P s t (analytic_relation_fraction ζ j E z s t) := by
  have h0 : analytic_relation_fraction ζ j E z 0 0 = 0 := by simpa using d.analytic_relation_smul z 0 0 0
  have k := Finset.sum_induction (s := Finset.univ)
    (fun β => (Pi.single β (s β), Pi.single β (t β)))
    (fun q => P q.1 q.2 (analytic_relation_fraction ζ j E z q.1 q.2))
    (fun a b ha hb => by simpa [d.analytic_relation_fraction_add] using add _ _ _ _ _ _ ha hb) (by simpa [h0] using zero)
    fun β _ => by
      simpa [← Pi.single_smul', ← d.analytic_relation_smul, ← d.analytic_relation_fraction_add, ← d.fraction_single_eval z β, ← d.relation_fraction_single z β]
        using add _ _ _ _ _ _ (left β (s β)) (right β (t β))
  simpa [Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single] using k
theorem local_affine_relation (β : σ) (w : ZMod (p ^ (j β + 1))) (z : σ → ℤ) {s t : σ → ℝ≥0} (hs : s β = 0) :
    (d.ranked_value_space_of_polynomial_relations β w).weighted_witt_matrix_condition (analytic_relation_fraction ζ j E z s t) := by
  have o := (d.ranked_value_space_of_polynomial_relations β w).adj_100
  refine (o.filtration_split_iff _).2 (d.relation_induction_on_generators z
    (P := fun s t y => s β = 0 → MetricCone.HomogeneousEliminationData (d.ranked_value_space_of_polynomial_relations β w).up (d.ranked_value_space_of_polynomial_relations β w).exi_145 y)
    (fun _ => vanishes_iff_of_homogeneous_elimination _ _) (fun s t y s' t' y' h h' e => ?_) (fun β' c e => ?_)
    (fun β' c _ => .smul ?_ c) s t hs)
  · have e' : s β + s' β = 0 := e
    exact MetricCone.HomogeneousEliminationData.box o (h (add_eq_zero.1 e').1) (h' (add_eq_zero.1 e').2)
  · rcases eq_or_ne β β' with rfl | ne
    · simp only [Pi.single_eq_same] at e; subst e; simpa using vanishes_iff_of_homogeneous_elimination _ _
    · exact .smul ((o.filtration_split_iff _).1 (d.weighted_matrix_condition_of_bound ne w (span_singleton_condition _))) c
  · refine (o.filtration_split_iff _).1 ?_
    rw [conjugate_stabilizer_underlying_space]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.weighted_matrix_of_one_mem β w (span_singleton_condition _)
        (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 (lie_equation_mem_hyperplane one_ne_zero)))
    · exact d.weighted_matrix_condition_of_bound ne w (span_singleton_condition _)
theorem ranked_value_spaces_compatible {β β' : σ} (h : β ≠ β') (w w') :
    (d.ranked_value_space_of_polynomial_relations β w).weighted_witt_matrix_condition (d.ranked_value_space_of_polynomial_relations β' w').up ∧ (d.ranked_value_space_of_polynomial_relations β w).weighted_witt_matrix_condition (d.ranked_value_space_of_polynomial_relations β' w').exi_145 := by
  rw [ranked_value_apply, descent_eq_special_value]
  exact ⟨d.weighted_matrix_condition_of_bound h w (span_singleton_condition _), d.weighted_matrix_condition_of_bound h w (weighted_bound_at_one 0)⟩
private theorem exists_coordinate_representatives_1 : ∃ f g : σ → Lp ℝ 2 d.C.ν, ∀ β,
    ((f β =ᵐ[d.C.ν] fun ω => (ω β).1) ∧ d.C.norm_kronecker_eq_mul (f β) = (d.ranked_value_space_of_polynomial_relations β 0).up ∧
      d.C.norm_kronecker_eq_mul (-f β) = (d.ranked_value_space_of_polynomial_relations β 0).exi_145) ∧
      (g β =ᵐ[d.C.ν] fun ω => (ω β).2) ∧ d.C.norm_kronecker_eq_mul (g β) = (d.exists_conjugate_stabilizer β).up ∧
      d.C.norm_kronecker_eq_mul (-g β) = (d.exists_conjugate_stabilizer β).exi_145 := by
  have c := d.cone_condition
  choose f hf using fun β => ExtendedMeasureBounds.exists_lp_representative_with_opposite_values d.C
    ((measurable_pi_apply β).fst) fun a => ⟨c.tail_cell_eq_step β a, c.cell_neg_ge_eq_step β a⟩
  choose g hg using fun β => ExtendedMeasureBounds.exists_lp_representative_with_opposite_values d.C
    ((measurable_pi_apply β).snd) fun a => ⟨c.cell_upper_tail_eq_step β a, c.cell_neg_coord_eq_step β a⟩
  exact ⟨f, g, fun β => ⟨hf β, hg β⟩⟩
private theorem cell_neg_parameter_eq_step (β : σ) (a : ℝ) :
    d.C.cell {ω | a ≤ elliptic_quotient_parameter ω β} = (d.Z β (.span _ {lie_preservation_equations 0} ⊔ .span _ {lie_preservation_equations 1})).step a ∧
      d.C.cell {ω | a ≤ -elliptic_quotient_parameter ω β} = (d.Z β (hyp 1 0 ⊓ hyp 1 1)).step a := by
  obtain ⟨f, g, h⟩ := d.exists_coordinate_representatives_1
  obtain ⟨⟨hf, f1, f2⟩, hg, g1, g2⟩ := h β
  have analytic_comparison_of_trace : Disjoint (.span _ {lie_preservation_equations 0} : WeightedIrreducibilityBounds p (j β)) (.span _ {lie_preservation_equations 1}) :=
    (is_compl_span_hyperplane 1 1).disjoint.symm.mono_left
      ((Submodule.span_singleton_le_iff_mem _ _).2 (lie_equation_mem_hyperplane zero_ne_one))
  have e := (Lp.coeFn_add (f β) (g β)).trans (hf.add hg)
  have m : Measurable fun ω : Ari_100 σ => elliptic_quotient_parameter ω β := (measurable_pi_apply β).comp measurable_quotient_parameter
  refine ⟨(d.C.coordinate_relation_bound _ m e a).symm.trans ?_,
    (d.C.coordinate_relation_bound _ m.neg ((Lp.coeFn_neg _).trans e.neg) a).symm.trans ?_⟩
  · rw [d.C.second_derivative_add, f1, g1, ranked_value_zero, conjugate_stabilizer_underlying_space, ← Fin_101.map_binary_sum,
      (d.b.X β).exists_bihomogeneous_coordinates.zeta_join_of_disjoint (span_singleton_condition _) (span_singleton_condition _) analytic_comparison_of_trace]
  · rw [neg_add, d.C.second_derivative_add, f2, g2, descent_eq_special_value, stabilizer_descent_eq_hyperplane, ← Fin_101.map_binary_sum,
      (d.b.X β).exists_bihomogeneous_coordinates.zeta_add_of_codisjoint (weighted_bound_at_one 0) (weighted_bound_at_one 1)
        ((is_compl_span_hyperplane 1 1).codisjoint.mono_left
          ((Submodule.span_singleton_le_iff_mem _ _).2 (lie_equation_mem_hyperplane one_ne_zero)))]
theorem filtration_compatible_cell (β : σ) (w : ZMod (p ^ (j β + 1))) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    (d.ranked_value_space_of_polynomial_relations β w).filtration_pair_compatible_1 (d.C.cell (elliptic_quotient_parameter ⁻¹' F)) := by
  refine (d.ranked_value_space_of_polynomial_relations β w).adj_100.compatible_pairs_bounded_sublattice.cell_preimage_mem d.C measurable_quotient_parameter (fun β' a => ?_)
    (fun β' a => ?_) hF <;> simp only [d.cell_neg_parameter_eq_step] <;> rcases eq_or_ne β β' with rfl | ne
  exacts [d.weighted_matrix_of_one_mem β w ((span_singleton_condition _).ana_100 (span_singleton_condition _)) (.inr
      (add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))) a,
    d.weighted_matrix_condition_of_bound ne w ((span_singleton_condition _).ana_100 (span_singleton_condition _)) a,
    d.weighted_matrix_of_one_mem β w ((weighted_bound_at_one 0).log_quadratic_bound (weighted_bound_at_one 1)) (.inl inf_le_left) a,
    d.weighted_matrix_condition_of_bound ne w ((weighted_bound_at_one 0).log_quadratic_bound (weighted_bound_at_one 1)) a]
theorem step_eq_superlevel_cell (s t : σ → ℝ≥0) (c : ℝ) :
    (analytic_relation_fraction ζ j E 0 s t).step c = d.C.cell {ω | c ≤ polynomial_expression_bound_map_of_monomials s t ω} := by
  obtain ⟨f, g, h⟩ := d.exists_coordinate_representatives_1
  obtain ⟨F, hF, e⟩ :=
    d.relation_induction_on_generators 0 (P := fun s t y => ∃ F : Lp ℝ 2 d.C.ν, F =ᵐ[d.C.ν] polynomial_expression_bound_map_of_monomials s t ∧ d.C.norm_kronecker_eq_mul F = y)
      ⟨0, (Lp.coeFn_zero ..).trans (.of_forall fun ω => by simp [polynomial_expression_bound_map_of_monomials]), d.C.zero_backward_orbit⟩
      (fun s t y s' t' y' ⟨F, hF, e⟩ ⟨F', hF', e'⟩ => ⟨F + F', (Lp.coeFn_add F F').trans
        ((hF.add hF').trans (.of_forall fun ω => by
          simp only [polynomial_expression_bound_map_of_monomials, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]; ring)),
        by rw [d.C.second_derivative_add, e, e']⟩)
      (fun β c => ⟨(c : ℝ) • f β, (Lp.coeFn_smul _ _).trans (((h β).1.1.const_smul _).trans
        (.of_forall fun ω => by
          rw [polynomial_expression_bound_map_of_monomials, Finset.sum_eq_single β (fun x _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
          simp)), by rw [d.C.kronecker_norm_nonneg_smul, (h β).1.2.1]; simp⟩)
      (fun β c => ⟨(c : ℝ) • g β, (Lp.coeFn_smul _ _).trans (((h β).2.1.const_smul _).trans
        (.of_forall fun ω => by
          rw [polynomial_expression_bound_map_of_monomials, Finset.sum_eq_single β (fun x _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
          simp)), by rw [d.C.kronecker_norm_nonneg_smul, (h β).2.2.1]⟩) s t
  rw [← e, d.C.coordinate_relation_bound F (measurable_fraction_generators s t) hF c]
include d in
private theorem relation_fraction_add_single (z : σ → ℤ) (β : σ) (c : ℤ) {s t : σ → ℝ≥0} (h : s β ≤ t β) :
    analytic_relation_fraction ζ j E (z + Pi.single β c) s t = analytic_relation_fraction ζ j E z s t := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [fraction_eq_paired_weight]
  convert hz.finite_polynomial_system_estimate (shear_residue_pairs z E) (paired_coordinate_weights n j s t) (β, false) (β, true) 1 c (by simp) isUnit_one
    (d.uniformization_shear_2 z)
    (fun m => by
      unfold number_field_zeta_condition.norm_kronecker_eq_mul
      exact Finset.sum_le_sum fun i _ => by simp only [paired_coordinate_weights]; split_ifs <;> simp_all) using 2
  funext ⟨β', b⟩ ω
  rcases eq_or_ne β' β with rfl | ne
  · cases b <;> simp [shear_residue_pairs] <;> ring
  · cases b <;> simp [shear_residue_pairs, ne]
include d in
theorem exists_base_coordinates_of_galois_stable_line (z : σ → ℤ) {s t : σ → ℝ≥0} (h : s ≤ t) : analytic_relation_fraction ζ j E z s t = analytic_relation_fraction ζ j E 0 s t := by
  have key : ∀ T : Finset σ, analytic_relation_fraction ζ j E (∑ β ∈ T, Pi.single β (z β)) s t = analytic_relation_fraction ζ j E 0 s t := by
    intro T
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty]
    | insert β T hβ ih => rw [Finset.sum_insert hβ, add_comm, d.relation_fraction_add_single _ β _ (h β), ih]
  simpa [Finset.univ_sum_single] using key Finset.univ
include d in
theorem move (z : σ → ℤ) : ∃ g : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, eta_100 (g S) = eta_100 S) ∧
    ∀ s t c, g ((analytic_relation_fraction ζ j E 0 s t).step c) = (analytic_relation_fraction ζ j E z s t).step c := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  have u0 := d.uniformization_shear_2 0
  have valuation_map_eq_one_1 := d.uniformization_shear_2 z
  obtain ⟨g, hg⟩ := conj' u0.1 valuation_map_eq_one_1.1 fun c => (u0.2 c).trans (valuation_map_eq_one_1.2 c).symm
  let b : Fin_101.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) W.M := ⟨W.act, W.ratio_multiplier_eq⟩
  refine ⟨(lattice_action_hom b g).1, (lattice_action_hom b g).2, fun s t c => ?_⟩
  change (g • analytic_relation_fraction ζ j E 0 s t).step c = _
  have e : (fun α => prime_power_lift_condition_reindex g (shear_residue_pairs 0 E α)) = shear_residue_pairs z E :=
    funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  rw [fraction_eq_paired_weight, fraction_eq_paired_weight, hz.modular_action_equivariance _ _ g u0, e]
end ModularDivisibilityData

end Ari_102.Pri_101.prime_power_bound_condition
