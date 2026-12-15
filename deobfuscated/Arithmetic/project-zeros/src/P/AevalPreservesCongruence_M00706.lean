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

private theorem low_eq_span (d : ℕ) : low p m d = .span _ (lie_preservation_equations '' Set.Iio d) :=
  Finsupp.supported_eq_span_single (ZMod (p ^ (m + 1))) (Set.Iio d)

private theorem lower_space_eq_shifted_diagonal (d : ℕ) : low p m d = exists_rational_shift_diagonal 1 fun _ : Fin d => m + 1 := by
  rw [PrimeResidue_1.full_box_eq_span, low_eq_span]
  rfl

theorem low_fg (d : ℕ) : (low p m d).FG := by
  rw [low_eq_span]
  exact Submodule.fg_span ((Set.finite_Iio d).image _)

theorem fg_of_le_1 (h : N'.FG) (le : N ≤ N') : N.FG := h.of_le le

theorem fg_iff_finite_1 : N.FG ↔ Finite N := by
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.finite_of_finite (ZMod (p ^ (m + 1))), fun _ => Module.Finite.of_finite⟩

theorem fg_iff_le_low : N.FG ↔ ∃ d, N ≤ low p m d := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨d, le⟩ => fg_of_le_1 (low_fg d) le⟩
  refine ⟨(s.biUnion fun a => a.support).sup id + 1, hs ▸ Submodule.span_le.2 fun a ha => ?_⟩
  refine (Finsupp.mem_supported _ _).2 fun l hl => Set.mem_Iio.2 (Nat.lt_succ_of_le ?_)
  exact Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨a, ha, hl⟩)

theorem FiniteIndexStabilizerSubgroup.not_fg_of_finite_index_stabilizer (h : FiniteIndexStabilizerSubgroup N) : ¬ N.FG := fun hN => by
  obtain ⟨d, le⟩ := fg_iff_le_low.1 hN
  obtain ⟨l, hl, hd⟩ := (h.and (eventually_ge_atTop d)).exists
  have := (Finsupp.mem_supported _ _).1 (le hl)
    (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 (show (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) l ≠ 0 by
      simpa using PrimeResidue_1.one_ne_zero' (p := p) (m := m))))
  exact absurd this (by simpa using hd)

theorem FiniteIndexStabilizerSubgroup.mono (h : FiniteIndexStabilizerSubgroup N) (le : N ≤ N') : FiniteIndexStabilizerSubgroup N' := Eventually.mono h fun _ hl => le hl

theorem FiniteIndexStabilizerSubgroup.log_quadratic_bound (h : FiniteIndexStabilizerSubgroup N) (h' : FiniteIndexStabilizerSubgroup N') : FiniteIndexStabilizerSubgroup (N ⊓ N') := (h.and h').mono fun _ hl => hl

theorem finite_index_stabilizer_top : FiniteIndexStabilizerSubgroup (⊤ : WeightedIrreducibilityBounds p m) := Eventually.of_forall fun _ => Submodule.mem_top

private theorem eventually_fraction_eq_lie_data (g : fib_100 p m) : ∀ᶠ l in atTop, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l = lie_preservation_equations l := g.2

theorem finite_index_fiber_stabilizer (g : fib_100 p m) (d : ℕ) : FiniteIndexStabilizerSubgroup (nonproportional_of_distinct_unit_residues g d) := by
  filter_upwards [eventually_fraction_eq_lie_data g, eventually_ge_atTop d] with l h hl
  exact h ▸ Submodule.subset_span ⟨l, hl, rfl⟩

theorem hyp_satisfies_condition (g : fib_100 p m) (l : ℕ) : FiniteIndexStabilizerSubgroup (hyp g l) := by
  filter_upwards [eventually_fraction_eq_lie_data g, eventually_ne_atTop l] with k h hk
  exact h ▸ Submodule.subset_span ⟨k, hk, rfl⟩

theorem homogeneous_base_change_fg (a : weighted_polynomial_submodule_of_lattice_pairs p m) (i : ℕ) : (homogeneous_gluing_base_change a i).FG := Submodule.fg_span_singleton _

theorem shift_diagonal_fg (g : fib_100 p m) (j : Fin d → ℕ) : (exists_rational_shift_diagonal g j).FG :=
  Submodule.fg_iSup _ fun _ => homogeneous_base_change_fg _ _

theorem weighted_bound_condition.ana_100 (h : weighted_bound_condition N) (h' : weighted_bound_condition N') : weighted_bound_condition (N ⊔ N') := by
  rcases h with h | h
  · rcases h' with h' | h'
    · exact Or.inl (h.sup h')
    · exact Or.inr (h'.mono le_sup_right)
  · exact Or.inr (h.mono le_sup_left)

theorem weighted_bound_condition.log_quadratic_bound (h : weighted_bound_condition N) (h' : weighted_bound_condition N') : weighted_bound_condition (N ⊓ N') := by
  rcases h with h | h
  · exact Or.inl (fg_of_le_1 h inf_le_left)
  · rcases h' with h' | h'
    · exact Or.inl (fg_of_le_1 h' inf_le_right)
    · exact Or.inr (h.log_quadratic_bound h')

theorem MatrixSplittingConditions.weighted_bound_of_irreducibility (h : MatrixSplittingConditions g N) : weighted_bound_condition N := by
  obtain ⟨d, j, -, rfl | rfl⟩ := h
  · exact Or.inl (shift_diagonal_fg g j)
  · exact Or.inr ((finite_index_fiber_stabilizer g d).mono le_sup_right)

theorem fiber_irreducibility_condition.weighted_bound_of_irreducibility {l : ℕ} (h : fiber_irreducibility_condition g l N) : weighted_bound_condition N := h.imp And.left And.left

theorem is_compl_diagonal_residue (g : fib_100 p m) (d : ℕ) :
    IsCompl (exists_rational_shift_diagonal g fun _ : Fin d => m + 1) (nonproportional_of_distinct_unit_residues g d) := by
  rw [PrimeResidue_1.full_box_eq_span, nonproportional_of_distinct_unit_residues, ← Set.compl_Iio]
  exact PrimeResidue_1.is_compl_span_image_compl g _

theorem is_compl_low (d : ℕ) : IsCompl (low p m d) (nonproportional_of_distinct_unit_residues 1 d) := by
  rw [lower_space_eq_shifted_diagonal]
  exact is_compl_diagonal_residue 1 d

theorem subspace_eq_inf_low_sup_complement (h : ∀ l, d ≤ l → lie_preservation_equations l ∈ C) : C = C ⊓ low p m d ⊔ nonproportional_of_distinct_unit_residues 1 d := by
  have le : nonproportional_of_distinct_unit_residues 1 d ≤ C := Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h l hl
  rw [inf_sup_assoc_of_le _ le, (is_compl_low d).sup_eq_top, inf_top_eq]

theorem is_compl_span_hyperplane (g : fib_100 p m) (l : ℕ) :
    IsCompl (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l}) (hyp g l) := by
  simpa [Set.image_singleton, hyp] using PrimeResidue_1.is_compl_span_image_compl g {l}

theorem one_action_eq (N : WeightedIrreducibilityBounds p m) : aeval_preserves_congruence 1 N = N := Submodule.map_id N

theorem paired_matrix_action_mul (g g' : fib_100 p m) (N : WeightedIrreducibilityBounds p m) : aeval_preserves_congruence (g * g') N = aeval_preserves_congruence g (aeval_preserves_congruence g' N) :=
  Submodule.map_comp _ _ N

theorem transform_sup_1 : aeval_preserves_congruence g (N ⊔ N') = aeval_preserves_congruence g N ⊔ aeval_preserves_congruence g N' := Submodule.map_sup _ _ _

theorem action_inf : aeval_preserves_congruence g (N ⊓ N') = aeval_preserves_congruence g N ⊓ aeval_preserves_congruence g N' := Submodule.map_inf _ g.1.injective

theorem move_bot : aeval_preserves_congruence g (⊥ : WeightedIrreducibilityBounds p m) = ⊥ := Submodule.map_bot _

theorem map_span_eq_span_image (s : Set (weighted_polynomial_submodule_of_lattice_pairs p m)) : aeval_preserves_congruence g (.span _ s) = .span _ (g.1 '' s) :=
  Submodule.map_span _ _

theorem congruence_map_fixes_base_change (a : weighted_polynomial_submodule_of_lattice_pairs p m) (i : ℕ) : aeval_preserves_congruence g (homogeneous_gluing_base_change a i) = homogeneous_gluing_base_change (g.1 a) i := by
  rw [homogeneous_gluing_base_change, map_span_eq_span_image, Set.image_singleton, homogeneous_gluing_base_change, map_smul]

theorem shift_diagonal_mul : aeval_preserves_congruence g (exists_rational_shift_diagonal g' j) = exists_rational_shift_diagonal (g * g') j := by
  rw [aeval_preserves_congruence, exists_rational_shift_diagonal, Submodule.map_iSup]
  exact iSup_congr fun l => congruence_map_fixes_base_change _ _

theorem congruence_hyp (l : ℕ) : aeval_preserves_congruence g (hyp g' l) = hyp (g * g') l := by
  rw [hyp, map_span_eq_span_image, Set.image_image]
  rfl

private theorem exists_monomial_phase_transform (N : WeightedIrreducibilityBounds p m) : aeval_preserves_congruence g⁻¹ (aeval_preserves_congruence g N) = N := by
  rw [← paired_matrix_action_mul, inv_mul_cancel, one_action_eq]

theorem aeval_fg_iff : (aeval_preserves_congruence g N).FG ↔ N.FG :=
  ⟨fun h => exists_monomial_phase_transform (g := g) N ▸ h.map _, fun h => h.map _⟩

theorem finite_index_transform_iff : FiniteIndexStabilizerSubgroup (aeval_preserves_congruence g N) ↔ FiniteIndexStabilizerSubgroup N := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h, eventually_fraction_eq_lie_data g] with l hl hg
    have := (Submodule.mem_map_equiv _).1 hl
    rwa [g.1.symm_apply_eq.2 hg.symm] at this
  · filter_upwards [h, eventually_fraction_eq_lie_data g] with l hl hg
    exact hg ▸ Submodule.mem_map_of_mem hl

theorem weighted_bound_condition.aeval_preserves_congruence (h : weighted_bound_condition N) (g : fib_100 p m) : weighted_bound_condition (aeval_preserves_congruence g N) := h.imp aeval_fg_iff.2 finite_index_transform_iff.2

theorem fiber_irreducibility_condition.aeval_preserves_congruence {l : ℕ} (h : fiber_irreducibility_condition g' l N) (g : fib_100 p m) : fiber_irreducibility_condition (g * g') l (aeval_preserves_congruence g N) := by
  rcases h with ⟨hf, le⟩ | ⟨hc, mem⟩
  · exact Or.inl ⟨aeval_fg_iff.2 hf, congruence_hyp (g := g) l ▸ Submodule.map_mono le⟩
  · exact Or.inr ⟨finite_index_transform_iff.2 hc, Submodule.mem_map_of_mem mem⟩

private theorem transform_low_le (h : finitary_linear_group.GeneratedFunctionAlgebra g d) : aeval_preserves_congruence g (low p m d) ≤ low p m d := by
  rw [low_eq_span, map_span_eq_span_image, Submodule.span_le, Set.image_image, ← low_eq_span]
  rintro _ ⟨l, hl, rfl⟩
  exact (Finsupp.mem_supported (ZMod (p ^ (m + 1))) _).2 fun k hk =>
    Set.mem_Iio.2 (Finset.mem_range.1 (h.2 l hl (by simpa using hk)))

theorem diagonal_eq_low (g : fib_100 p m) : ∀ᶠ d in atTop,
    aeval_preserves_congruence g (low p m d) = low p m d ∧ nonproportional_of_distinct_unit_residues g d = nonproportional_of_distinct_unit_residues 1 d ∧
      (exists_rational_shift_diagonal g fun _ : Fin d => m + 1) = low p m d := by
  filter_upwards [finitary_linear_group.eventually_finitary_condition g, finitary_linear_group.eventually_finitary_condition g⁻¹] with d h h'
  have keep : aeval_preserves_congruence g (low p m d) = low p m d := le_antisymm (transform_low_le h) <| calc
    low p m d = aeval_preserves_congruence g (aeval_preserves_congruence g⁻¹ (low p m d)) := by rw [← paired_matrix_action_mul, mul_inv_cancel, one_action_eq]
    _ ≤ aeval_preserves_congruence g (low p m d) := Submodule.map_mono (transform_low_le h')
  refine ⟨keep, ?_, ?_⟩
  · rw [nonproportional_of_distinct_unit_residues, nonproportional_of_distinct_unit_residues]
    refine congrArg _ (Set.image_congr fun l hl => ?_)
    exact (h.1 l hl).trans rfl
  · rw [PrimeResidue_1.full_box_eq_span, ← keep, low_eq_span, map_span_eq_span_image, Set.image_image]

theorem gluing_at_succ (a : weighted_polynomial_submodule_of_lattice_pairs p m) : homogeneous_gluing_base_change a (m + 1) = .span _ {a} := by simp [homogeneous_gluing_base_change]

theorem gluing_base_change_zero (a : weighted_polynomial_submodule_of_lattice_pairs p m) : homogeneous_gluing_base_change a 0 = ⊥ := by
  rw [homogeneous_gluing_base_change, Nat.sub_zero, PrimeResidue_1.generator_pow_prime_pow_eq_zero le_rfl, zero_smul, Submodule.span_singleton_eq_bot.2 rfl]

theorem base_change_mono (a : weighted_polynomial_submodule_of_lattice_pairs p m) {i i' : ℕ} (h : i ≤ i') : homogeneous_gluing_base_change a i ≤ homogeneous_gluing_base_change a i' := by
  rw [homogeneous_gluing_base_change, homogeneous_gluing_base_change, Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  exact ⟨(p : ZMod (p ^ (m + 1))) ^ (m + 1 - i - (m + 1 - i')), by
    rw [smul_smul, ← pow_add, Nat.sub_add_cancel (by omega)]⟩

private theorem reduce_basis_vector_ne_zero (g : fib_100 p m) (l : ℕ) : reduce_finsupp_mod_prime (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ≠ 0 := fun h => by
  have hz : (p : ZMod (p ^ (m + 1))) ^ m • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l = 0 := Finsupp.ext fun k => by
    obtain ⟨c, hc⟩ := PrimeResidue_1.reduction_eq_zero_iff_prime_dvd.1 (by simpa [reduce_finsupp_mod_prime] using congrArg (· k) h)
    rw [Finsupp.smul_apply, smul_eq_mul, hc, ← mul_assoc, ← pow_succ, PrimeResidue_1.generator_pow_prime_pow_eq_zero le_rfl,
      zero_mul, Finsupp.zero_apply]
  rw [← map_smul, map_eq_zero_iff _ g.1.injective, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at hz
  exact PrimeResidue_1.prime_pow_ne_zero_mod_succ le_rfl hz

theorem primitive_iff_reduction_ne_zero {a : weighted_polynomial_submodule_of_lattice_pairs p m} : matrix_absolute_value_condition_1 a ↔ reduce_finsupp_mod_prime a ≠ 0 :=
  ⟨fun ⟨g, e⟩ => e ▸ reduce_basis_vector_ne_zero g 0, fun ha => (linear_independent_of_local_matrix ![a]
    (linearIndependent_unique_iff.2 (by simpa using ha)) Fin.valEmbedding).imp fun _ h => h 0⟩

theorem local_fraction_spec (g : fib_100 p m) (l : ℕ) : matrix_absolute_value_condition_1 (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) := primitive_iff_reduction_ne_zero.2 (reduce_basis_vector_ne_zero g l)

set_option linter.unusedVariables false in
theorem mem_box_iff_1 (hj : ∀ l, j l ≤ m + 1) {a : weighted_polynomial_submodule_of_lattice_pairs p m} : a ∈ exists_rational_shift_diagonal g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) ∣ g.1.symm a l) ∧
      ∀ l, d ≤ l → g.1.symm a l = 0 := by
  rw [PrimeResidue_1.box_eq_complement_indices, PrimeResidue_1.mem_box_of_weight_gap]
  refine ⟨fun h => ⟨fun l => by simpa [l.2] using h l, fun l hl => ?_⟩, fun ⟨h, h'⟩ l => ?_⟩
  · exact PrimeResidue_1.prime_pow_dvd_iff_zero.1 (by simpa [not_lt.2 hl] using h l)
  · by_cases hl : l < d
    · simpa [hl] using h ⟨l, hl⟩
    · simp [hl, h' l (not_lt.1 hl)]

theorem diagonal_membership_divisibility (hj : ∀ l, j l ≤ m + 1) {a : weighted_polynomial_submodule_of_lattice_pairs p m} {i : ℕ} (hi : i ≤ m + 1) :
    homogeneous_gluing_base_change a i ≤ exists_rational_shift_diagonal g j ↔
      (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (i - j l) ∣ g.1.symm a l) ∧
        ∀ l, d ≤ l → (p : ZMod (p ^ (m + 1))) ^ i ∣ g.1.symm a l := by
  rw [homogeneous_gluing_base_change, Submodule.span_singleton_le_iff_mem, mem_box_iff_1 hj]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun l => ?_) (forall₂_congr fun l _ => ?_)
  · rw [PrimeResidue_1.prime_pow_dvd_mul_iff (Nat.sub_le _ _), show m + 1 - j l - (m + 1 - i) = i - j l by
      have := hj l; omega]
  · rw [← PrimeResidue_1.prime_pow_dvd_iff_zero, PrimeResidue_1.prime_pow_dvd_mul_iff le_rfl, show m + 1 - (m + 1 - i) = i by omega]

theorem shift_diagonal_extend {d' : ℕ} (h : d ≤ d') :
    exists_rational_shift_diagonal g j = exists_rational_shift_diagonal g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  rw [PrimeResidue_1.box_eq_complement_indices, PrimeResidue_1.box_eq_complement_indices]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d
  · simp [h1, show l < d' by omega]
  · by_cases h2 : l < d' <;> simp [h1, h2]

theorem diagonal_sup_extend {d' : ℕ} (h : d ≤ d') : exists_rational_shift_diagonal g j ⊔ nonproportional_of_distinct_unit_residues g d =
    (exists_rational_shift_diagonal g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else m + 1) ⊔ nonproportional_of_distinct_unit_residues g d' := by
  rw [PrimeResidue_1.box_eq_complement_indices, PrimeResidue_1.box_eq_complement_indices, PrimeResidue_1.box_eq_truncated_box, PrimeResidue_1.box_eq_truncated_box,
    PrimeResidue_1.box_sup_box, PrimeResidue_1.box_sup_box]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d
  · simp [h1, show l < d' by omega]
  · by_cases h2 : l < d' <;> simp [h1, h2]

set_option linter.unusedVariables false in
theorem diagonal_inf_eq_self (hj : ∀ l, j l ≤ m + 1) :
    (exists_rational_shift_diagonal g j ⊔ nonproportional_of_distinct_unit_residues g d) ⊓ (exists_rational_shift_diagonal g fun _ : Fin d => m + 1) = exists_rational_shift_diagonal g j := by
  rw [PrimeResidue_1.box_eq_complement_indices, PrimeResidue_1.box_eq_complement_indices, PrimeResidue_1.box_eq_truncated_box, PrimeResidue_1.box_sup_box, PrimeResidue_1.box_inf]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d <;> simp [h1]

private theorem coordinate_span_le_sup (i i' : ℕ) :
    exists_rational_shift_diagonal g ![i, i'] = homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0) i ⊔ homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1) i' := by
  refine le_antisymm (iSup_le fun l => ?_)
    (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  fin_cases l
  · exact le_sup_left
  · exact le_sup_right

theorem exists_diagonal_residue_shift (g : fib_100 p m) (s) : ∃ g' : fib_100 p m,
    PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g' 0 = PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 + s • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1 ∧
      (∀ l, l ≠ 0 → PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g' l = PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ∧ fiber_residue_data g s = exists_rational_shift_diagonal g' ![m + 1, m] := by
  obtain ⟨t, h0, ht⟩ := PrimeResidue_1.extend_algebraically_independent_coordinates (p := p) (m := m) s
  have e0 : PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (g * t) 0 = PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 + s • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1 := by
    change g.1 (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq t 0) = _
    rw [h0, map_add, map_smul]
  refine ⟨g * t, e0, fun l hl => congrArg g.1 (ht l hl), ?_⟩
  rw [coordinate_span_le_sup, gluing_at_succ, homogeneous_gluing_base_change, e0,
    show PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (g * t) 1 = _ from congrArg g.1 (ht 1 one_ne_zero),
    fiber_residue_data, Submodule.span_insert,
    show m + 1 - m = 1 by omega, pow_one]

theorem span_pair_unimodular (g : fib_100 p m) :
    (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1} : WeightedIrreducibilityBounds p m) = exists_rational_shift_diagonal g ![m + 1, m + 1] := by
  rw [coordinate_span_le_sup, gluing_at_succ, gluing_at_succ, Submodule.span_insert]

private theorem to_add_subgroup_inf (A N : WeightedIrreducibilityBounds p m) :
    (A ⊓ N).toAddSubgroup = A.toAddSubgroup ⊓ N.toAddSubgroup := rfl

private theorem relative_index_ne_zero_of_fg (h : A.FG) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  have : Finite A.toAddSubgroup := fg_iff_finite_1.1 h
  exact AddSubgroup.index_ne_zero_of_finite (H := N.toAddSubgroup.addSubgroupOf A.toAddSubgroup)

theorem rel_index_ne_zero (h : A.FG ∨ FiniteIndexStabilizerSubgroup N) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  rcases h with h | h
  · exact relative_index_ne_zero_of_fg h
  obtain ⟨d, hd⟩ := eventually_atTop.1 h
  have le : nonproportional_of_distinct_unit_residues (1 : fib_100 p m) d ≤ N := Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ hd l hl
  have top : ⊤ ≤ N ⊔ low p m d := by
    rw [← (is_compl_low d).sup_eq_top, sup_comm N]
    exact sup_le_sup_left le _
  have : N.toAddSubgroup.IsFiniteRelIndex (N ⊔ low p m d).toAddSubgroup := ⟨by
    rw [Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_left]
    exact relative_index_ne_zero_of_fg (low_fg d)⟩
  exact (AddSubgroup.isFiniteRelIndex_of_le_right _ (K := A.toAddSubgroup)
    (L := (N ⊔ low p m d).toAddSubgroup) (le_top.trans top)).relIndex_ne_zero

theorem weighted_pair_bound_zero_of_le (h : A ≤ N) : weighted_pair_bound A N = 0 := by
  rw [weighted_pair_bound, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, Real.logb_one]

theorem weighted_pair_bound_inf (A N : WeightedIrreducibilityBounds p m) : weighted_pair_bound A (A ⊓ N) = weighted_pair_bound A N := by
  rw [weighted_pair_bound, weighted_pair_bound, to_add_subgroup_inf, AddSubgroup.inf_relIndex_left]

theorem weighted_pair_bound_sup_right (A N : WeightedIrreducibilityBounds p m) : weighted_pair_bound (A ⊔ N) N = weighted_pair_bound A N := by
  rw [weighted_pair_bound, weighted_pair_bound, Submodule.sup_toAddSubgroup, sup_comm, AddSubgroup.relIndex_sup_left]

private theorem zmod_cast_ne_of_lt_seven {n : ℕ} (h : n ≠ 0) : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h

theorem relative_bound_add {N'' : WeightedIrreducibilityBounds p m} (h₁ : N'' ≤ N') (h₂ : N' ≤ N) (h : N.FG ∨ FiniteIndexStabilizerSubgroup N'') :
    weighted_pair_bound N N'' = weighted_pair_bound N N' + weighted_pair_bound N' N'' := by
  have a := rel_index_ne_zero (A := N') (N := N'') (h.imp (fg_of_le_1 · h₂) id)
  have b := rel_index_ne_zero (A := N) (N := N') (h.imp id (·.mono h₁))
  have e := AddSubgroup.relIndex_mul_relIndex (H := N''.toAddSubgroup) (K := N'.toAddSubgroup)
    (L := N.toAddSubgroup) h₁ h₂
  rw [weighted_pair_bound, weighted_pair_bound, weighted_pair_bound, ← e, Nat.cast_mul,
    Real.logb_mul (zmod_cast_ne_of_lt_seven a) (zmod_cast_ne_of_lt_seven b), add_comm]

private theorem weighted_pair_bot (A : WeightedIrreducibilityBounds p m) : weighted_pair_bound A ⊥ = Real.logb p (Nat.card A) := by
  rw [weighted_pair_bound, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left]
  rfl

theorem sup_inf_bound_eq_sum (h : N.FG) (h' : N'.FG) :
    weighted_pair_bound (N ⊔ N') ⊥ + weighted_pair_bound (N ⊓ N') ⊥ = weighted_pair_bound N ⊥ + weighted_pair_bound N' ⊥ := by
  rw [relative_bound_add (N := N ⊔ N') bot_le le_sup_left (Or.inl (h.sup h')),
    relative_bound_add (N := N') (N' := N ⊓ N') bot_le inf_le_right (Or.inl h'), sup_comm N N', weighted_pair_bound_sup_right,
    inf_comm N N', weighted_pair_bound_inf]
  ring

private theorem weighted_pair_bound_bot (g : fib_100 p m) (l : ℕ) {i : ℕ} (hi : i ≤ m + 1) :
    weighted_pair_bound (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) i) ⊥ = i := by
  have e : (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) i).toAddSubgroup =
      AddSubgroup.zmultiples ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) := by
    refine le_antisymm (fun y hy => ?_)
      (AddSubgroup.zmultiples_le.2 (Submodule.mem_span_singleton_self _))
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨r.val, ?_⟩
    change ((r.val : ℕ) : ℤ) • _ = r • _
    rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))), ZMod.natCast_zmod_val]
  have o : addOrderOf ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) = p ^ i := by
    rw [← PrimeResidue_1.add_order_prime_power (p := p) hi]
    have ex : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l =
        g.1.toLinearMap.toAddMonoidHom
          (Finsupp.singleAddHom l ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i))) := by
      change _ = g.1 (Finsupp.single l _)
      rw [← Finsupp.smul_single_one, map_smul]
    rw [ex, addOrderOf_injective _ g.1.injective,
      addOrderOf_injective _ (Finsupp.single_injective l)]
  rw [weighted_pair_bot]
  change Real.logb p (Nat.card (homogeneous_gluing_base_change _ i).toAddSubgroup) = _
  rw [e, Nat.card_zmultiples, o, Nat.cast_pow,
    Real.logb_pow, Real.logb_self_eq_one (by exact_mod_cast (Fact.out : p.Prime).one_lt), mul_one]

theorem weight_pairing_bot_eq_sum (hj : ∀ l, j l ≤ m + 1) : weighted_pair_bound (exists_rational_shift_diagonal g j) ⊥ = ∑ l, (j l : ℝ) := by
  induction d with
  | zero => rw [show exists_rational_shift_diagonal g j = ⊥ from iSup_of_empty _, weighted_pair_bound_zero_of_le le_rfl]; simp
  | succ d ih =>
    set A := exists_rational_shift_diagonal g fun l : Fin d => j l.castSucc
    set B := homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g d) (j (Fin.last d))
    have e : exists_rational_shift_diagonal g j = A ⊔ B := by
      refine le_antisymm (iSup_le fun l => ?_)
        (sup_le (iSup_le fun l => le_iSup_of_le l.castSucc le_rfl)
          (le_iSup_of_le (Fin.last d) le_rfl))
      refine Fin.lastCases le_sup_right (fun l => le_sup_left.trans' (le_iSup_of_le l le_rfl)) l
    have hA : A ≤ exists_rational_shift_diagonal g fun _ : Fin d => m + 1 := by
      change exists_rational_shift_diagonal g (fun l : Fin d => j l.castSucc) ≤ _
      rw [PrimeResidue_1.box_eq_complement_indices, PrimeResidue_1.box_eq_complement_indices]
      exact PrimeResidue_1.box_antitone fun l => by split_ifs <;> omega
    have disjoint_span_image_1 : A ⊓ B = ⊥ := eq_bot_iff.2 <| (is_compl_diagonal_residue g d).inf_eq_bot ▸ inf_le_inf hA
      ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨d, Set.mem_Ici.2 le_rfl, rfl⟩)))
    have := sup_inf_bound_eq_sum (N := A) (N' := B) (shift_diagonal_fg g _) (homogeneous_base_change_fg _ _)
    rw [← e, disjoint_span_image_1, weighted_pair_bound_zero_of_le le_rfl, add_zero] at this
    rw [this, Fin.sum_univ_castSucc, ← ih fun l => hj _, ← weighted_pair_bound_bot g d (hj _)]

theorem weighted_pair_bound_eq_level {a : weighted_polynomial_submodule_of_lattice_pairs p m} (ha : matrix_absolute_value_condition_1 a) {i : ℕ} (hi : i ≤ m + 1) : weighted_pair_bound (homogeneous_gluing_base_change a i) ⊥ = i := by
  obtain ⟨g, rfl⟩ := ha
  exact weighted_pair_bound_bot g 0 hi

theorem complement_pair_bound_identities (h : IsCompl A A') (hN : N = N ⊓ A ⊔ N ⊓ A') :
    weighted_pair_bound N A' = weighted_pair_bound (N ⊓ A) ⊥ ∧ weighted_pair_bound ⊤ (N ⊔ A') = weighted_pair_bound A N := by
  have disjoint_span_image_1 : N ⊓ A ⊓ (N ⊓ A') = ⊥ := (h.disjoint.mono inf_le_right inf_le_right).eq_bot
  have key : A ⊓ (N ⊔ A') = A ⊓ N := by
    have e : N ⊔ A' = N ⊓ A ⊔ A' := le_antisymm
      (sup_le (hN.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right)
      (sup_le_sup_right inf_le_left _)
    rw [e, inf_comm, sup_inf_assoc_of_le _ inf_le_right, h.symm.inf_eq_bot, sup_bot_eq, inf_comm]
  refine ⟨?_, ?_⟩
  · rw [← weighted_pair_bound_inf N A']
    nth_rw 1 [hN]
    rw [weighted_pair_bound_sup_right, ← weighted_pair_bound_inf, disjoint_span_image_1]
  · rw [← show A ⊔ (N ⊔ A') = ⊤ from top_unique (h.sup_eq_top ▸ sup_le_sup_left le_sup_right A),
      weighted_pair_bound_sup_right, ← weighted_pair_bound_inf, key, weighted_pair_bound_inf]

end Ari_102.Pri_101
