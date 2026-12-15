module
public import P.WeightedIrreducibilityBounds_M30832
import P.BoxZeroEqTop_M91774

@[expose] public section
open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace Ari_102.Pri_101
open PrimeLocalAnalysis
variable {p m : ℕ}

def low (p m d : ℕ) : WeightedIrreducibilityBounds p m := Finsupp.supported _ _ (Set.Iio d)

def matrix_absolute_value_condition_1 (a : weighted_polynomial_submodule_of_lattice_pairs p m) : Prop := ∃ g : fib_100 p m, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 = a

variable [Fact p.Prime] {A A' N N' C C' : WeightedIrreducibilityBounds p m} {g g' : fib_100 p m} {d : ℕ} {j : Fin d → ℕ}

theorem fg_iff_finite_1 : N.FG ↔ Finite N := by
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.finite_of_finite (ZMod (p ^ (m + 1))), fun _ => Module.Finite.of_finite⟩

theorem fg_iff_le_low : N.FG ↔ ∃ d, N ≤ low p m d := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨d, le⟩ => ?_⟩
  · refine ⟨s.sup (fun a => a.support.sup id) + 1, hs ▸ Submodule.span_le.2 fun a ha l hl => ?_⟩
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := id) hl).trans (Finset.le_sup (f := fun a => a.support.sup id) ha))
  · have : Finite (low p m d) := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp (Set.Iio d)).symm.toEquiv
    exact fg_iff_finite_1.2 (Finite.of_injective _ (Submodule.inclusion_injective le))

theorem FiniteIndexStabilizerSubgroup.not_fg_of_finite_index_stabilizer (h : FiniteIndexStabilizerSubgroup N) : ¬ N.FG := fun fg => by
  obtain ⟨d, le⟩ := fg_iff_le_low.1 fg
  obtain ⟨l, mem, exi_138⟩ := (Eventually.and h (eventually_ge_atTop d)).exists
  have : l ∈ (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m).support := by simpa using PrimeResidue_1.one_ne_zero'
  exact absurd (le mem this) (not_lt.2 exi_138)

theorem FiniteIndexStabilizerSubgroup.mono (h : FiniteIndexStabilizerSubgroup N) (le : N ≤ N') : FiniteIndexStabilizerSubgroup N' := Eventually.mono h fun _ hl => le hl
theorem FiniteIndexStabilizerSubgroup.log_quadratic_bound (h : FiniteIndexStabilizerSubgroup N) (h' : FiniteIndexStabilizerSubgroup N') : FiniteIndexStabilizerSubgroup (N ⊓ N') := h.and h'
theorem finite_index_stabilizer_top : FiniteIndexStabilizerSubgroup (⊤ : WeightedIrreducibilityBounds p m) := .of_forall fun _ => trivial
theorem finite_index_fiber_stabilizer (g : fib_100 p m) (d : ℕ) : FiniteIndexStabilizerSubgroup (nonproportional_of_distinct_unit_residues g d) := by
  filter_upwards [g.2, eventually_ge_atTop d] with l fixed exi_138
  exact Submodule.subset_span ⟨l, exi_138, fixed⟩

theorem hyp_satisfies_condition (g : fib_100 p m) (l : ℕ) : FiniteIndexStabilizerSubgroup (hyp g l) := by
  filter_upwards [g.2, eventually_ne_atTop l] with k fixed ne
  exact Submodule.subset_span ⟨k, ne, fixed⟩

theorem homogeneous_base_change_fg (a : weighted_polynomial_submodule_of_lattice_pairs p m) (i : ℕ) : (homogeneous_gluing_base_change a i).FG := Submodule.fg_span_singleton _
theorem shift_diagonal_fg (g : fib_100 p m) (j : Fin d → ℕ) : (exists_rational_shift_diagonal g j).FG := Submodule.fg_iSup _ fun _ => homogeneous_base_change_fg _ _
theorem low_fg (d : ℕ) : (low p m d).FG := fg_iff_le_low.2 ⟨d, le_rfl⟩
theorem fg_of_le_1 (h : N'.FG) (le : N ≤ N') : N.FG := by
  obtain ⟨d, le'⟩ := fg_iff_le_low.1 h
  exact fg_iff_le_low.2 ⟨d, le.trans le'⟩

theorem weighted_bound_condition.ana_100 (h : weighted_bound_condition N) (h' : weighted_bound_condition N') : weighted_bound_condition (N ⊔ N') := by
  rcases h with h | h
  · exact h'.imp h.sup fun h' => h'.mono le_sup_right
  · exact .inr (h.mono le_sup_left)

theorem weighted_bound_condition.log_quadratic_bound (h : weighted_bound_condition N) (h' : weighted_bound_condition N') : weighted_bound_condition (N ⊓ N') := by
  rcases h with h | h
  · exact .inl (fg_of_le_1 h inf_le_left)
  · exact h'.imp (fun h' => fg_of_le_1 h' inf_le_right) h.log_quadratic_bound

theorem MatrixSplittingConditions.weighted_bound_of_irreducibility (h : MatrixSplittingConditions g N) : weighted_bound_condition N := by
  obtain ⟨d, j, -, rfl | rfl⟩ := h
  · exact .inl (shift_diagonal_fg g j)
  · exact .inr ((finite_index_fiber_stabilizer g d).mono le_sup_right)

theorem fiber_irreducibility_condition.weighted_bound_of_irreducibility {l : ℕ} (h : fiber_irreducibility_condition g l N) : weighted_bound_condition N := h.imp And.left And.left
private theorem lower_space_eq_shifted_diagonal (d : ℕ) : low p m d = exists_rational_shift_diagonal 1 fun _ : Fin d => m + 1 := by
  rw [PrimeResidue_1.full_box_eq_span, low, Finsupp.supported_eq_span_single]
  rfl

private theorem constant_shift_nonproportional (g : fib_100 p m) (d : ℕ) : IsCompl (exists_rational_shift_diagonal g fun _ : Fin d => m + 1) (nonproportional_of_distinct_unit_residues g d) := by
  simpa only [PrimeResidue_1.full_box_eq_span, nonproportional_of_distinct_unit_residues, Set.compl_Iio] using PrimeResidue_1.is_compl_span_image_compl g (Set.Iio d)

private theorem is_compl_low_high (d : ℕ) : IsCompl (low p m d) (nonproportional_of_distinct_unit_residues 1 d) := lower_space_eq_shifted_diagonal (p := p) (m := m) d ▸ constant_shift_nonproportional 1 d

theorem subspace_eq_inf_low_sup_complement (h : ∀ l, d ≤ l → lie_preservation_equations l ∈ C) : C = C ⊓ low p m d ⊔ nonproportional_of_distinct_unit_residues 1 d := by
  have le : nonproportional_of_distinct_unit_residues 1 d ≤ C := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  rw [inf_sup_assoc_of_le _ le, (is_compl_low_high d).sup_eq_top, inf_top_eq]

theorem is_compl_low (d : ℕ) : IsCompl (low p m d) (nonproportional_of_distinct_unit_residues 1 d) :=
  is_compl_low_high d

theorem is_compl_span_hyperplane (g : fib_100 p m) (l : ℕ) : IsCompl (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l}) (hyp g l) := by
  simpa only [hyp, Set.image_singleton] using PrimeResidue_1.is_compl_span_image_compl g {l}

theorem is_compl_diagonal_residue (g : fib_100 p m) (d : ℕ) : IsCompl (exists_rational_shift_diagonal g fun _ : Fin d => m + 1) (nonproportional_of_distinct_unit_residues g d) :=
  constant_shift_nonproportional g d

theorem one_action_eq (N : WeightedIrreducibilityBounds p m) : aeval_preserves_congruence 1 N = N :=
  Submodule.map_id N

theorem paired_matrix_action_mul (g g' : fib_100 p m) (N : WeightedIrreducibilityBounds p m) : aeval_preserves_congruence (g * g') N = aeval_preserves_congruence g (aeval_preserves_congruence g' N) :=
  Submodule.map_comp _ _ N

theorem transform_sup_1 : aeval_preserves_congruence g (N ⊔ N') = aeval_preserves_congruence g N ⊔ aeval_preserves_congruence g N' := Submodule.map_sup _ _ _
theorem action_inf : aeval_preserves_congruence g (N ⊓ N') = aeval_preserves_congruence g N ⊓ aeval_preserves_congruence g N' := Submodule.map_inf _ g.1.injective
theorem move_bot : aeval_preserves_congruence g (⊥ : WeightedIrreducibilityBounds p m) = ⊥ := Submodule.map_bot _

theorem map_span_eq_span_image (s : Set (weighted_polynomial_submodule_of_lattice_pairs p m)) : aeval_preserves_congruence g (.span _ s) = .span _ (g.1 '' s) :=
  Submodule.map_span _ s

theorem congruence_map_fixes_base_change (a : weighted_polynomial_submodule_of_lattice_pairs p m) (i : ℕ) : aeval_preserves_congruence g (homogeneous_gluing_base_change a i) = homogeneous_gluing_base_change (g.1 a) i := by
  rw [homogeneous_gluing_base_change, map_span_eq_span_image, Set.image_singleton, map_smul, homogeneous_gluing_base_change]

theorem shift_diagonal_mul : aeval_preserves_congruence g (exists_rational_shift_diagonal g' j) = exists_rational_shift_diagonal (g * g') j := by
  rw [exists_rational_shift_diagonal, aeval_preserves_congruence, Submodule.map_iSup]
  exact iSup_congr fun l => congruence_map_fixes_base_change _ _

theorem congruence_hyp (l : ℕ) : aeval_preserves_congruence g (hyp g' l) = hyp (g * g') l := by
  rw [hyp, map_span_eq_span_image, ← Set.image_comp]
  rfl

theorem aeval_fg_iff : (aeval_preserves_congruence g N).FG ↔ N.FG := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  rw [← one_action_eq N, ← inv_mul_cancel g, paired_matrix_action_mul]
  exact h.map _

theorem finite_index_transform_iff : FiniteIndexStabilizerSubgroup (aeval_preserves_congruence g N) ↔ FiniteIndexStabilizerSubgroup N := by
  refine eventually_congr (Eventually.mono g.2 fun l fixed => ⟨?_, fun h => ⟨_, h, fixed⟩⟩)
  rintro ⟨a, ha, e⟩
  obtain rfl : a = lie_preservation_equations l := g.1.injective (e.trans fixed.symm)
  exact ha

theorem weighted_bound_condition.aeval_preserves_congruence (h : weighted_bound_condition N) (g : fib_100 p m) : weighted_bound_condition (aeval_preserves_congruence g N) := h.imp aeval_fg_iff.2 finite_index_transform_iff.2

theorem fiber_irreducibility_condition.aeval_preserves_congruence {l : ℕ} (h : fiber_irreducibility_condition g' l N) (g : fib_100 p m) : fiber_irreducibility_condition (g * g') l (aeval_preserves_congruence g N) := by
  refine h.imp (fun h => ⟨aeval_fg_iff.2 h.1, ?_⟩) fun h => ⟨finite_index_transform_iff.2 h.1, _, h.2, rfl⟩
  rw [← congruence_hyp]
  exact Submodule.map_mono h.2

private theorem transform_low_le (h : finitary_linear_group.GeneratedFunctionAlgebra g d) : aeval_preserves_congruence g (low p m d) ≤ low p m d := by
  conv_lhs => rw [low, Finsupp.supported_eq_span_single, map_span_eq_span_image]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩ k hk
  exact Finset.mem_range.1 (h.2 l hl hk)

theorem diagonal_eq_low (g : fib_100 p m) : ∀ᶠ d in atTop,
    aeval_preserves_congruence g (low p m d) = low p m d ∧ nonproportional_of_distinct_unit_residues g d = nonproportional_of_distinct_unit_residues 1 d ∧ (exists_rational_shift_diagonal g fun _ : Fin d => m + 1) = low p m d := by
  filter_upwards [finitary_linear_group.eventually_finitary_condition g, finitary_linear_group.eventually_finitary_condition g⁻¹] with d h h'
  have the_104 : aeval_preserves_congruence g (low p m d) = low p m d := by
    refine le_antisymm (transform_low_le h) ?_
    conv_lhs => rw [← one_action_eq (low p m d), ← mul_inv_cancel g, paired_matrix_action_mul]
    exact Submodule.map_mono (transform_low_le h')
  refine ⟨the_104, congrArg (Submodule.span _) (Set.image_congr h.1), ?_⟩
  rw [← the_104, lower_space_eq_shifted_diagonal, shift_diagonal_mul, mul_one]

theorem gluing_at_succ (a : weighted_polynomial_submodule_of_lattice_pairs p m) : homogeneous_gluing_base_change a (m + 1) = .span _ {a} := by simp [homogeneous_gluing_base_change]
theorem gluing_base_change_zero (a : weighted_polynomial_submodule_of_lattice_pairs p m) : homogeneous_gluing_base_change a 0 = ⊥ := by
  rw [homogeneous_gluing_base_change, PrimeResidue_1.generator_pow_prime_pow_eq_zero (Nat.sub_zero _).ge, zero_smul, Submodule.span_zero_singleton]

theorem base_change_mono (a : weighted_polynomial_submodule_of_lattice_pairs p m) {i i' : ℕ} (h : i ≤ i') : homogeneous_gluing_base_change a i ≤ homogeneous_gluing_base_change a i' := by
  obtain ⟨c, hc⟩ := pow_dvd_pow (p : ZMod (p ^ (m + 1))) (Nat.sub_le_sub_left h (m + 1))
  rw [homogeneous_gluing_base_change, Submodule.span_singleton_le_iff_mem, hc, mul_comm, mul_smul]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

private theorem reduce_basis_vector_ne_zero (g : fib_100 p m) (l : ℕ) : reduce_finsupp_mod_prime (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ≠ 0 := fun zero => by
  have weighted_coordinate_set : (p : ZMod (p ^ (m + 1))) ^ m • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l = 0 := Finsupp.ext fun k => by
    obtain ⟨c, hc⟩ := PrimeResidue_1.reduction_eq_zero_iff_prime_dvd.1 (DFunLike.congr_fun zero k)
    rw [Finsupp.smul_apply, hc, smul_eq_mul, ← mul_assoc, ← pow_succ, PrimeResidue_1.generator_pow_prime_pow_eq_zero le_rfl, zero_mul]
    rfl
  rw [← map_smul, map_eq_zero_iff _ g.1.injective, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at weighted_coordinate_set
  exact PrimeResidue_1.prime_pow_ne_zero_mod_succ le_rfl weighted_coordinate_set

theorem primitive_iff_reduction_ne_zero {a : weighted_polynomial_submodule_of_lattice_pairs p m} : matrix_absolute_value_condition_1 a ↔ reduce_finsupp_mod_prime a ≠ 0 := by
  refine ⟨fun ⟨g, e⟩ => e ▸ reduce_basis_vector_ne_zero g 0, fun h => ?_⟩
  obtain ⟨g, hg⟩ := linear_independent_of_local_matrix (fun _ : Fin 1 => a) (linearIndependent_unique_iff.2 h) Fin.valEmbedding
  exact ⟨g, hg 0⟩

theorem local_fraction_spec (g : fib_100 p m) (l : ℕ) : matrix_absolute_value_condition_1 (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) :=
  primitive_iff_reduction_ne_zero.2 (reduce_basis_vector_ne_zero g l)

set_option linter.unusedVariables false in
theorem mem_box_iff_1 (hj : ∀ l, j l ≤ m + 1) {a : weighted_polynomial_submodule_of_lattice_pairs p m} : a ∈ exists_rational_shift_diagonal g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) ∣ g.1.symm a l) ∧ ∀ l, d ≤ l → g.1.symm a l = 0 := by
  rw [PrimeResidue_1.box_eq_complement_indices, PrimeResidue_1.mem_box_of_weight_gap]
  refine ⟨fun h => ⟨fun l => ?_, fun l hl => ?_⟩, fun h l => ?_⟩
  · simpa only [dite_eq_left l.2] using h l
  · simpa only [dite_eq_right (not_lt.2 hl), PrimeResidue_1.prime_pow_dvd_iff_zero] using h l
  · by_cases hl : l < d
    · simpa only [dite_eq_left hl] using h.1 ⟨l, hl⟩
    · simpa only [dite_eq_right hl, PrimeResidue_1.prime_pow_dvd_iff_zero] using h.2 l (not_lt.1 hl)

theorem diagonal_membership_divisibility (hj : ∀ l, j l ≤ m + 1) {a : weighted_polynomial_submodule_of_lattice_pairs p m} {i : ℕ} (hi : i ≤ m + 1) : homogeneous_gluing_base_change a i ≤ exists_rational_shift_diagonal g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (i - j l) ∣ g.1.symm a l) ∧
      ∀ l, d ≤ l → (p : ZMod (p ^ (m + 1))) ^ i ∣ g.1.symm a l := by
  rw [homogeneous_gluing_base_change, Submodule.span_singleton_le_iff_mem, mem_box_iff_1 hj]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun l => ?_) (forall₂_congr fun l _ => ?_)
  · have := hj l
    rw [PrimeResidue_1.prime_pow_dvd_mul_iff (Nat.sub_le _ _), show m + 1 - j l - (m + 1 - i) = i - j l by omega]
  · rw [← PrimeResidue_1.prime_pow_dvd_iff_zero, PrimeResidue_1.prime_pow_dvd_mul_iff le_rfl, Nat.sub_sub_self hi]

theorem shift_diagonal_extend {d' : ℕ} (h : d ≤ d') :
    exists_rational_shift_diagonal g j = exists_rational_shift_diagonal g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  rw [PrimeResidue_1.box_eq_complement_indices, PrimeResidue_1.box_eq_complement_indices]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · simp [hl]

theorem diagonal_sup_extend {d' : ℕ} (h : d ≤ d') : exists_rational_shift_diagonal g j ⊔ nonproportional_of_distinct_unit_residues g d =
    (exists_rational_shift_diagonal g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else m + 1) ⊔ nonproportional_of_distinct_unit_residues g d' := by
  rw [PrimeResidue_1.box_eq_complement_indices, PrimeResidue_1.box_eq_complement_indices, PrimeResidue_1.box_eq_truncated_box, PrimeResidue_1.box_eq_truncated_box, PrimeResidue_1.box_sup_box, PrimeResidue_1.box_sup_box]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · by_cases hl' : l < d' <;> simp [hl, hl']

theorem diagonal_inf_eq_self (hj : ∀ l, j l ≤ m + 1) :
    (exists_rational_shift_diagonal g j ⊔ nonproportional_of_distinct_unit_residues g d) ⊓ (exists_rational_shift_diagonal g fun _ : Fin d => m + 1) = exists_rational_shift_diagonal g j := by
  have le : exists_rational_shift_diagonal g j ≤ exists_rational_shift_diagonal g fun _ : Fin d => m + 1 := iSup_mono fun l => base_change_mono _ (hj l)
  rw [sup_inf_assoc_of_le _ le, (constant_shift_nonproportional g d).symm.inf_eq_bot, sup_bot_eq]

private theorem prime_local_sup_last (j : Fin (d + 1) → ℕ) :
    exists_rational_shift_diagonal g j = (exists_rational_shift_diagonal g fun l : Fin d => j l.castSucc) ⊔ homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g d) (j (Fin.last d)) := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (iSup_le fun l => ?_) ?_)
  · induction l using Fin.lastCases with
    | last => exact le_sup_right
    | cast l => exact le_sup_of_le_left (le_iSup (fun l : Fin d => homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) (j l.castSucc)) l)
  · exact le_iSup (fun l : Fin (d + 1) => homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) (j l)) l.castSucc
  · exact le_iSup (fun l : Fin (d + 1) => homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) (j l)) (Fin.last d)

private theorem coordinate_span_le_sup (i i' : ℕ) : exists_rational_shift_diagonal g ![i, i'] = homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0) i ⊔ homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1) i' := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  induction l using Fin.cases with
  | zero => exact le_sup_left
  | succ l => exact Subsingleton.elim 0 l ▸ le_sup_right

theorem exists_diagonal_residue_shift (g : fib_100 p m) (s) : ∃ g' : fib_100 p m, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g' 0 = PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 + s • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1 ∧
    (∀ l, l ≠ 0 → PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g' l = PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ∧ fiber_residue_data g s = exists_rational_shift_diagonal g' ![m + 1, m] := by
  obtain ⟨t, zero, off⟩ := PrimeResidue_1.extend_algebraically_independent_coordinates (p := p) (m := m) s
  have zero' : PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (g * t) 0 = PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 + s • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1 := by
    rw [← map_smul, ← map_add, ← zero]
    rfl
  have h_ne_zero_723 : ∀ l, l ≠ 0 → PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (g * t) l = PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l := fun l hl => congrArg g.1 (off l hl)
  refine ⟨g * t, zero', h_ne_zero_723, ?_⟩
  rw [coordinate_span_le_sup, gluing_at_succ, zero', h_ne_zero_723 1 one_ne_zero, homogeneous_gluing_base_change, Nat.add_sub_cancel_left, pow_one, fiber_residue_data, Submodule.span_insert]

theorem span_pair_unimodular (g : fib_100 p m) : (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1} : WeightedIrreducibilityBounds p m) = exists_rational_shift_diagonal g ![m + 1, m + 1] := by
  rw [coordinate_span_le_sup, gluing_at_succ, gluing_at_succ, Submodule.span_insert]

theorem rel_index_ne_zero (h : A.FG ∨ FiniteIndexStabilizerSubgroup N) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  have fin : ∀ A : WeightedIrreducibilityBounds p m, A.FG → N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := fun A hA =>
    have : Finite A.toAddSubgroup := fg_iff_finite_1.1 hA
    AddSubgroup.index_ne_zero_of_finite
  rcases h with h | h
  · exact fin A h
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    have le : nonproportional_of_distinct_unit_residues 1 d ≤ N := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hd l hl)
    have top : low p m d ⊔ N = ⊤ := top_unique ((is_compl_low_high d).sup_eq_top.ge.trans (sup_le_sup_left le _))
    refine fun zero => fin _ (low_fg d) ?_
    rw [← AddSubgroup.relIndex_sup_right, ← Submodule.sup_toAddSubgroup, top]
    exact AddSubgroup.relIndex_eq_zero_of_le_right le_top zero

theorem weighted_pair_bound_zero_of_le (h : A ≤ N) : weighted_pair_bound A N = 0 := by
  rw [weighted_pair_bound, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, Real.logb_one]

theorem weighted_pair_bound_inf (A N : WeightedIrreducibilityBounds p m) : weighted_pair_bound A (A ⊓ N) = weighted_pair_bound A N := by
  rw [weighted_pair_bound, weighted_pair_bound, ← AddSubgroup.inf_relIndex_left A.toAddSubgroup N.toAddSubgroup]
  rfl

theorem weighted_pair_bound_sup_right (A N : WeightedIrreducibilityBounds p m) : weighted_pair_bound (A ⊔ N) N = weighted_pair_bound A N := by
  rw [weighted_pair_bound, weighted_pair_bound, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_right]

theorem relative_bound_add {N'' : WeightedIrreducibilityBounds p m} (h₁ : N'' ≤ N') (h₂ : N' ≤ N) (h : N.FG ∨ FiniteIndexStabilizerSubgroup N'') :
    weighted_pair_bound N N'' = weighted_pair_bound N N' + weighted_pair_bound N' N'' := by
  have mul := AddSubgroup.relIndex_mul_relIndex N''.toAddSubgroup N'.toAddSubgroup N.toAddSubgroup h₁ h₂
  have ne := rel_index_ne_zero h
  rw [← mul, mul_ne_zero_iff] at ne
  rw [weighted_pair_bound, ← mul, Nat.cast_mul, Real.logb_mul (Nat.cast_ne_zero.2 ne.1) (Nat.cast_ne_zero.2 ne.2), add_comm]
  rfl

theorem sup_inf_bound_eq_sum (h : N.FG) (h' : N'.FG) : weighted_pair_bound (N ⊔ N') ⊥ + weighted_pair_bound (N ⊓ N') ⊥ = weighted_pair_bound N ⊥ + weighted_pair_bound N' ⊥ := by
  rw [relative_bound_add bot_le le_sup_right (.inl (h.sup h')), relative_bound_add (N := N) bot_le inf_le_left (.inl h), weighted_pair_bound_sup_right,
    weighted_pair_bound_inf]
  ring

private theorem weighted_pair_bound_bot (g : fib_100 p m) (l : ℕ) {i : ℕ} (hi : i ≤ m + 1) : weighted_pair_bound (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) i) ⊥ = i := by
  have number_field_polynomial_condition_62 : ∀ x : weighted_polynomial_submodule_of_lattice_pairs p m, (Submodule.span (ZMod (p ^ (m + 1))) {x}).toAddSubgroup = .zmultiples x := fun x => by
    refine le_antisymm (fun y hy => ?_) (AddSubgroup.zmultiples_le_of_mem (Submodule.mem_span_singleton_self x))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [Nat.cast_smul_eq_nsmul]
    exact AddSubgroup.nsmul_mem_zmultiples x k
  have inj : Function.Injective (LinearMap.toSpanSingleton (ZMod (p ^ (m + 1))) _ (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l)) := fun c c' e => by
    have : g.1 (c • lie_preservation_equations l) = g.1 (c' • lie_preservation_equations l) := by simpa only [map_smul, LinearMap.toSpanSingleton_apply] using e
    simpa using DFunLike.congr_fun (g.1.injective this) l
  have order := addOrderOf_injective (LinearMap.toSpanSingleton _ _ (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l)).toAddMonoidHom inj
    ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i))
  rw [PrimeResidue_1.add_order_prime_power hi] at order
  have one_lt : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  rw [weighted_pair_bound, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left, homogeneous_gluing_base_change, number_field_polynomial_condition_62, Nat.card_zmultiples]
  erw [order]
  rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one one_lt, mul_one]

theorem weight_pairing_bot_eq_sum (hj : ∀ l, j l ≤ m + 1) : weighted_pair_bound (exists_rational_shift_diagonal g j) ⊥ = ∑ l, (j l : ℝ) := by
  induction d with
  | zero => rw [weighted_pair_bound_zero_of_le (A := exists_rational_shift_diagonal g j) (iSup_le fun l : Fin 0 => l.elim0), Finset.univ_eq_empty, Finset.sum_empty]
  | succ d ih =>
    have low : (exists_rational_shift_diagonal g fun l : Fin d => j l.castSucc) ≤ exists_rational_shift_diagonal g fun _ : Fin d => m + 1 :=
      iSup_mono fun l => base_change_mono _ (hj _)
    have high : homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g d) (j (Fin.last d)) ≤ nonproportional_of_distinct_unit_residues g d :=
      ((base_change_mono _ (hj _)).trans (gluing_at_succ _).le).trans (Submodule.span_mono (by simpa using ⟨d, le_rfl, rfl⟩))
    have sym_101 := sup_inf_bound_eq_sum (shift_diagonal_fg g fun l : Fin d => j l.castSucc) (homogeneous_base_change_fg (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g d) (j (Fin.last d)))
    rw [((constant_shift_nonproportional g d).disjoint.mono low high).eq_bot, weighted_pair_bound_zero_of_le le_rfl, add_zero, ← prime_local_sup_last,
      ih fun l => hj _, weighted_pair_bound_bot g d (hj _)] at sym_101
    rw [sym_101, Fin.sum_univ_castSucc]

theorem weighted_pair_bound_eq_level {a : weighted_polynomial_submodule_of_lattice_pairs p m} (ha : matrix_absolute_value_condition_1 a) {i : ℕ} (hi : i ≤ m + 1) : weighted_pair_bound (homogeneous_gluing_base_change a i) ⊥ = i := by
  obtain ⟨g, rfl⟩ := ha
  exact weighted_pair_bound_bot g 0 hi

theorem complement_pair_bound_identities (h : IsCompl A A') (hN : N = N ⊓ A ⊔ N ⊓ A') :
    weighted_pair_bound N A' = weighted_pair_bound (N ⊓ A) ⊥ ∧ weighted_pair_bound ⊤ (N ⊔ A') = weighted_pair_bound A N := by
  constructor
  · have disjoint_span_image_1 : N ⊓ A ⊓ (N ⊓ A') = ⊥ := (h.disjoint.mono inf_le_right inf_le_right).eq_bot
    rw [← weighted_pair_bound_inf N A']
    conv_lhs => enter [1]; rw [hN]
    rw [weighted_pair_bound_sup_right, ← weighted_pair_bound_inf, disjoint_span_image_1]
  · have top : A ⊔ (N ⊔ A') = ⊤ := top_unique (h.sup_eq_top.ge.trans (sup_le_sup_left le_sup_right _))
    have part : N ⊔ A' = N ⊓ A ⊔ A' := by
      conv_lhs => rw [hN]
      rw [sup_assoc, sup_eq_right.2 (inf_le_right : N ⊓ A' ≤ A')]
    have meet : A ⊓ (N ⊔ A') = A ⊓ N := by
      rw [part, inf_comm, sup_inf_assoc_of_le _ inf_le_right, h.symm.inf_eq_bot, sup_bot_eq, inf_comm]
    rw [← top, weighted_pair_bound_sup_right, ← weighted_pair_bound_inf, meet, weighted_pair_bound_inf]

end Ari_102.Pri_101
