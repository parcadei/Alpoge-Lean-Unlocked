module

public import P.Full_M02596
public import P.ScaleThresholdMul_M04161
import P.PlaneMeasureUpperRectangle_M00392

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace Ari_102.MeasuredSubspaces
open MetricCone Had_100
set_option warn.classDefReducibility false

section WeightedSequenceRelations
variable {N : Type} [SizedAtLeastTwo N] {Q : configuration_space N → Prop} {f : prime_measure_space_type N} {x x' : configuration_space N}

theorem normalized_gap_basis_of_mem (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (DerivationEmbeddingInvariance.exi_114 x x' ϑ).theta_value_entry_nonvanishing Q :=
  ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
theorem radial_contraction_eq_add (h : EquivariantRadialContraction Q f) (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = ϑ + f (DerivationEmbeddingInvariance.exi_114 x' x (-ϑ)) := by
  have r := h.raise (DerivationEmbeddingInvariance.exi_114 x' x (-ϑ)) ϑ (normalized_gap_basis_of_mem hx' hx _)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at r
  rw [add_comm, ← r]
  have v := normalized_gap_basis_of_mem hx' hx (-ϑ)
  have v' := normalized_gap_basis_of_mem hx hx' ϑ
  refine le_antisymm (h.mono _ _ 1 1 (.of fun i j => if i = !j then 1 else 0) ⟨v.1, v.2⟩ v'
    (mul_one 1) (mul_one 1) ?_ ?_) (h.mono _ _ 1 1 (.of fun i j => if i = !j then 1 else 0) v'
      ⟨v.1, v.2⟩ (mul_one 1) (mul_one 1) ?_ ?_)
  all_goals first
    | ext _ j; rw [Matrix.one_mul, Matrix.mul_apply]; cases j <;> simp [DerivationEmbeddingInvariance.exi_114, DerivationEmbeddingInvariance.reweight_theta_relations]
    | intro i j; cases i <;> cases j <;> simp [DerivationEmbeddingInvariance.exi_114, DerivationEmbeddingInvariance.reweight_theta_relations]
variable (f x x') in
def field_tower_derivation_property_of_uniformity (ϑ : ℝ) : ℝ := (f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) - ϑ) + (f (DerivationEmbeddingInvariance.exi_114 x' x ϑ) - ϑ)

private theorem computable_list_map_3 (φ : configuration_space N → configuration_space N) (ϑ : ℝ) :
    (DerivationEmbeddingInvariance.exi_114 x x' ϑ).transform_theta_relations φ = DerivationEmbeddingInvariance.exi_114 (φ x) (φ x') ϑ := by
  unfold DerivationEmbeddingInvariance.transform_theta_relations DerivationEmbeddingInvariance.exi_114
  congr 1
  funext b
  cases b <;> rfl

theorem pair_distance_symm : field_tower_derivation_property_of_uniformity f x x' = field_tower_derivation_property_of_uniformity f x' x :=
  funext fun _ => add_comm _ _
theorem pair_distance_move (h : EquivariantRadialContraction Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (local_residue_space N)}
    (hg : admissible_permutation g) : field_tower_derivation_property_of_uniformity f (x.move g) (x'.move g) = field_tower_derivation_property_of_uniformity f x x' := by
  funext ϑ
  simp only [field_tower_derivation_property_of_uniformity, ← h.move _ g (normalized_gap_basis_of_mem hx hx' ϑ) hg, ← h.move _ g (normalized_gap_basis_of_mem hx' hx ϑ) hg,
    computable_list_map_3]
theorem torsion_criterion_add_invariant (h : EquivariantRadialContraction Q f) (hx : Q x) (hx' : Q x') {I I' : Finset N} (hI : x.FiniteLeftContinuousFiltration I)
    (hI' : x'.FiniteLeftContinuousFiltration I) {w : configuration_space N} (hw : Q w) (hw' : w.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') :
    field_tower_derivation_property_of_uniformity f (x.add w) (x'.add w) = field_tower_derivation_property_of_uniformity f x x' := by
  funext ϑ
  simp only [field_tower_derivation_property_of_uniformity, ← h.context _ I I' w (normalized_gap_basis_of_mem hx hx' ϑ)
      (fun b => by cases b; exacts [hI, hI']) hw hw' hd,
    ← h.context _ I I' w (normalized_gap_basis_of_mem hx' hx ϑ) (fun b => by cases b; exacts [hI', hI]) hw hw' hd,
    computable_list_map_3]
variable [DecidableEq N]

theorem chain_eq_of_comparable_steps (R : ClosedConfigurationModel Q f) (h : EquivariantRadialContraction Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X}
    (hn : n.pt.1 = R.U x) (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) :
    ProjectiveKobayashiChain.exists_monic_annihilator_of_commute n n' ϑ = f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) - ϑ := by
  have p : R.T.exists_uniform_valuation_bound_of_is_algebraic (-ϑ) (R.U x') = (ShiftedValuedLattice.shift ϑ n'.pt).1 := by
    rw [← hn', R.T.matrix_family_identity, neg_neg]
    try rfl
  rw [← R.theta_trace_to_real_eq_sub hx hx' h, ← hn, p, CommensurableSublatticeFamily.rel_eq_of_real,
    ENNReal.toReal_ofReal (Con_101.rel_nonneg _ _)]
  rfl
theorem pair_distance_eq_sum (R : ClosedConfigurationModel Q f) (h : EquivariantRadialContraction Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X}
    (hn : n.pt.1 = R.U x) (hn' : n'.pt.1 = R.U x') :
    field_tower_derivation_property_of_uniformity f x x' = fun ϑ => ProjectiveKobayashiChain.exists_monic_annihilator_of_commute n n' ϑ + ProjectiveKobayashiChain.exists_monic_annihilator_of_commute n' n ϑ := by
  funext ϑ
  simp only [field_tower_derivation_property_of_uniformity, chain_eq_of_comparable_steps R h hx hx' hn hn', chain_eq_of_comparable_steps R h hx' hx hn' hn]
end WeightedSequenceRelations

section InterpolationHypotheses
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L] (F G : ProjectiveKobayashiChain L)
theorem filtration_comparison_nonneg (r : ℝ) : 0 ≤ ProjectiveKobayashiChain.exists_monic_annihilator_of_commute F G r := Con_101.rel_nonneg _ _
theorem comparison_antitone : Antitone (ProjectiveKobayashiChain.exists_monic_annihilator_of_commute F G) :=
  fun _ _ hr => Con_101.rel_antitone_right_1 _ (G.monotone_shift_1 hr)
theorem symmetric_chain_sum :
    dist F G ^ 2 = 2 * ∫ r in Ioi (0 : ℝ), (ProjectiveKobayashiChain.exists_monic_annihilator_of_commute F G r + ProjectiveKobayashiChain.exists_monic_annihilator_of_commute G F r) := by
  rw [ProjectiveKobayashiChain.dist_eq_sqrt_integral, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi
    fun r _ => add_nonneg (filtration_comparison_nonneg F G r) (filtration_comparison_nonneg G F r)))]
end InterpolationHypotheses

section Cube
variable {q : ℕ} {I : Finset prime_measure_index} {x : Bool → configuration_space prime_measure_index}

variable (x) in
def mem_of_coordinate_extension (A : Finset (Fin q)) (s : Fin q → Bool) : configuration_space prime_measure_index :=
  configuration_space.pol_100 A fun i => (x (s i)).nonempty_limit_model_reindex i

variable (I) in
def auxiliary_polynomial_bounds_pow (A : Finset (Fin q)) : Finset prime_measure_index := A.biUnion fun i => I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff i)

private theorem disjoint_index_images {i j : Fin q} (h : i ≠ j) :
    Disjoint (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff i)) (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact h (Fin.ext (prime_measure_index.initial_term_injective e).1.symm)
theorem disjoint_image_union_of_not_mem {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff i)) (auxiliary_polynomial_bounds_pow I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => disjoint_index_images (j := j) fun e => h (e ▸ hj)
theorem coordinate_extension_insert (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    mem_of_coordinate_extension x (insert i A) s = ((x (s i)).nonempty_limit_model_reindex i).add (mem_of_coordinate_extension x A s) :=
  configuration_space.configuration_sum_insert A i _
theorem coordinate_extension_update_of_not_mem {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    mem_of_coordinate_extension x A (Function.update s i b) = mem_of_coordinate_extension x A s := by
  unfold mem_of_coordinate_extension configuration_space.pol_100
  funext t
  have e : ∀ j ∈ A, (x (Function.update s i b j)).nonempty_limit_model_reindex j t = (x (s j)).nonempty_limit_model_reindex j t :=
    fun j hj => by rw [Function.update_of_ne (a := j) (a' := i) fun e => h (e ▸ hj)]
  split_ifs
  exacts [Finset.sup_congr rfl e, Finset.inf_congr rfl e]
variable (hx : ∀ b, (x b).FiniteLeftContinuousFiltration I)
include hx

theorem filtration_auxiliary_bound (A : Finset (Fin q)) (s : Fin q → Bool) : (mem_of_coordinate_extension x A s).FiniteLeftContinuousFiltration (auxiliary_polynomial_bounds_pow I A) :=
  configuration_space.finite_filtration_sum_of_disjoint A _ _ (fun i _ => (hx _).nonempty_limit_model_reindex i) fun _ _ _ _ => disjoint_index_images
variable {f : prime_measure_space_type prime_measure_index} (h : EquivariantRadialContraction configuration_space.EventualResidueModel f)
include h

theorem pair_criterion_reindex (c : ℕ) (b : Bool) :
    field_tower_derivation_property_of_uniformity f ((x b).nonempty_limit_model_reindex c) ((x !b).nonempty_limit_model_reindex c) = field_tower_derivation_property_of_uniformity f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := exists_configuration_permutation c I
  rw [hg _ (hx b), hg _ (hx !b), pair_distance_move h ⟨_, hx b⟩ ⟨_, hx !b⟩ g.2]
  cases b
  exacts [pair_distance_symm, rfl]
theorem pair_distance_flip (s : Fin q → Bool) (i : Fin q) :
    field_tower_derivation_property_of_uniformity f (mem_of_coordinate_extension x Finset.univ s) (mem_of_coordinate_extension x Finset.univ (Function.update s i !s i)) =
      field_tower_derivation_property_of_uniformity f (x true) (x false) := by
  have hi := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), coordinate_extension_insert, coordinate_extension_insert, Function.update_self,
    coordinate_extension_update_of_not_mem hi, torsion_criterion_add_invariant h ⟨_, (hx _).nonempty_limit_model_reindex i⟩ ⟨_, (hx _).nonempty_limit_model_reindex i⟩ ((hx _).nonempty_limit_model_reindex i)
      ((hx _).nonempty_limit_model_reindex i) ⟨_, filtration_auxiliary_bound hx _ s⟩ (filtration_auxiliary_bound hx _ s) (disjoint_image_union_of_not_mem hi)]
  exact pair_criterion_reindex hx h i (s i)
end Cube

section Zero
variable (Z : Full_1) {x x' : configuration_space prime_measure_index}

theorem trace_bound_functional_eq (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) (ϑ : ℝ) :
    Z.J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = ϑ + scale_threshold_1 (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, hc⟩ := Z.normal x x' hx hx'
  have law : Mri_100.theta_add_two_smul (Z.F x) (Z.F x') = plane_measure p q r :=
    Mri_100.measure_ext_upper_orthants fun a b => by rw [Mri_100.measure_upper_rectangle_eq_inf, plane_measure_upper_rectangle, ← hc a b]; rfl
  have hd : dist (Z.F x) (Z.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 := by
    rw [Mri_100.frame_dist_sq_eq_integral, law, plane_measure_variance_difference]
  rw [Z.rep.dyadic_valuation_eq eventual_residue_model_closure Z.model hx hx' ϑ, law, plane_integral_eq_threshold hd]
theorem pair_kernel_eq_scale (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) :
    field_tower_derivation_property_of_uniformity Z.J x x' = fun ϑ => 2 * scale_threshold_1 (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [field_tower_derivation_property_of_uniformity, trace_bound_functional_eq Z hx hx', trace_bound_functional_eq Z hx' hx, dist_comm]
  ring
theorem dist_add_sq_of_disjoint {I I' : Finset prime_measure_index} {y y' : configuration_space prime_measure_index} (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I)
    (hy : y.FiniteLeftContinuousFiltration I') (hy' : y'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') :
    dist (Z.F (x.add y)) (Z.F (x'.add y')) ^ 2 =
      dist (Z.F x) (Z.F x') ^ 2 + dist (Z.F y) (Z.F y') ^ 2 := by
  rw [Z.add I I' x y hx hy hd, Z.add I I' x' y' hx' hy' hd]
  exact Fin_101.Indep.dist_orthogonal_sum_sq (Z.prod.alg_100 hd) (int_102.generated_sublattice_closed _) (int_102.generated_sublattice_closed _) Z.rep.mass
    (fun a => .gen ⟨x, a, ⟨I, hx⟩, hx, rfl⟩) (fun a => .gen ⟨y, a, ⟨I', hy⟩, hy, rfl⟩)
    (fun a => .gen ⟨x', a, ⟨I, hx'⟩, hx', rfl⟩) (fun a => .gen ⟨y', a, ⟨I', hy'⟩, hy', rfl⟩)
    ((Z.rep.projection_coloring_eq eventual_residue_model_closure Z.model ⟨I, hx⟩).1.trans
      (Z.rep.projection_coloring_eq eventual_residue_model_closure Z.model ⟨I, hx'⟩).1.symm)
theorem dist_sq_eq_integral (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) : IntegrableOn (field_tower_derivation_property_of_uniformity Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, field_tower_derivation_property_of_uniformity Z.J x x' ϑ :=
  Z.rep.dist_sq_eq_symm_integral eventual_residue_model_closure Z.model hx hx'
theorem dist_sq_complement_eq_card_mul {q : ℕ} {I : Finset prime_measure_index} {x : Bool → configuration_space prime_measure_index} (hx : ∀ b, (x b).FiniteLeftContinuousFiltration I)
    (A : Finset (Fin q)) (s : Fin q → Bool) :
    dist (Z.F (mem_of_coordinate_extension x A s)) (Z.F (mem_of_coordinate_extension x A fun i => !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [mem_of_coordinate_extension, configuration_space.filtration_sum_empty]
  | insert i A hi ih =>
    simp only [coordinate_extension_insert]
    rw [dist_add_sq_of_disjoint Z ((hx (s i)).nonempty_limit_model_reindex i) ((hx !s i).nonempty_limit_model_reindex i) (filtration_auxiliary_bound hx A s)
      (filtration_auxiliary_bound hx A _) (disjoint_image_union_of_not_mem hi), ih,
      (dist_sq_eq_integral Z ⟨_, (hx (s i)).nonempty_limit_model_reindex i⟩ ⟨_, (hx !s i).nonempty_limit_model_reindex i⟩).2,
      pair_criterion_reindex hx Z.model.exists_bihomogeneous_coordinates i (s i), ← (dist_sq_eq_integral Z ⟨_, hx true⟩ ⟨_, hx false⟩).2,
      Finset.card_insert_of_notMem hi]
    push_cast
    ring
end Zero

section Prime
variable (Z : Full_1) {ℓ : ℕ} (hℓ : ℓ.Prime) {x x' : configuration_space prime_measure_index}
include hℓ

theorem log_mul_gap_le_of_normalized_gap_basis {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : DerivationEmbeddingInvariance prime_measure_index ρ κ}
    (hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel) {C : ℝ} (hC : ∀ sh w, SupportedStochasticMatrix s.v sh w → int_real_matrix_pairing s.v w ≤ C) :
    Real.log ℓ * (Z.J s - Z.Δ ℓ s) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.prime_family_compatible_of_local.star s hs {ℓ}
    (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  linarith [hC sh w hw]
theorem pair_distance_sub_two_le (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) (ϑ : ℝ) :
    field_tower_derivation_property_of_uniformity Z.J x x' ϑ - 2 ≤ field_tower_derivation_property_of_uniformity (Z.Δ ℓ) x x' ϑ := by
  have c := fun (y y' : configuration_space prime_measure_index) (hy : y.EventualResidueModel) (hy' : y'.EventualResidueModel) =>
    log_mul_gap_le_of_normalized_gap_basis Z hℓ (normalized_gap_basis_of_mem hy hy' ϑ) (C := Real.log 2) fun sh w hw => by
      have row := hw.row ()
      simp only [Fintype.sum_bool] at row
      have exists_uniform_residue_bound := Real.binEntropy_le_log_two (p := w () true)
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← row, add_sub_cancel_left] at exists_uniform_residue_bound
      simpa [int_real_matrix_pairing, DerivationEmbeddingInvariance.exi_114, Fintype.sum_bool, Finset.univ_unique] using exists_uniform_residue_bound
  have two : Real.log 2 ≤ Real.log ℓ := Real.log_le_log two_pos (by exact_mod_cast hℓ.two_le)
  have h_le_5 : 0 < Real.log ℓ := (Real.log_pos one_lt_two).trans_le two
  have := c x x' hx hx'
  have := c x' x hx' hx
  simp only [field_tower_derivation_property_of_uniformity]
  nlinarith
variable (R : ClosedConfigurationModel configuration_space.EventualResidueModel (Z.Δ ℓ))
include R

theorem dist_sq_integral_nonneg_kernel : ∃ n : {x : configuration_space prime_measure_index // x.EventualResidueModel} → R.T.X, ∀ x x',
    IntegrableOn (field_tower_derivation_property_of_uniformity (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧ Antitone (field_tower_derivation_property_of_uniformity (Z.Δ ℓ) x.1 x'.1) ∧
      (∀ ϑ, 0 ≤ field_tower_derivation_property_of_uniformity (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
        dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, field_tower_derivation_property_of_uniformity (Z.Δ ℓ) x.1 x'.1 ϑ := by
  choose pt exists_ad_nilpotent_eigenvector_of_row_pairings using fun y : {x : configuration_space prime_measure_index // x.EventualResidueModel} =>
    R.projective_sequence_ultrafilter_bound eventual_residue_model_closure Z.model (Z.model.dominated_functional_of_prime hℓ) y.2
  refine ⟨pt, fun y y' => ?_⟩
  rw [pair_distance_eq_sum R (Z.model.prime_family_compatible_of_local.exists_bihomogeneous_coordinates ℓ hℓ) y.2 y'.2 (exists_ad_nilpotent_eigenvector_of_row_pairings y).1 (exists_ad_nilpotent_eigenvector_of_row_pairings y').1]
  exact ⟨(ProjectiveKobayashiChain.integrable_on_positive_ray _ _).add (ProjectiveKobayashiChain.integrable_on_positive_ray _ _),
    (comparison_antitone _ _).add (comparison_antitone _ _), fun _ => add_nonneg (filtration_comparison_nonneg _ _ _)
      (filtration_comparison_nonneg _ _ _), symmetric_chain_sum _ _⟩
theorem integral_pair_distance_le {I : Finset prime_measure_index} {x : Bool → configuration_space prime_measure_index} (hx : ∀ b, (x b).FiniteLeftContinuousFiltration I) :
    ∫ ϑ in Ioi 0, field_tower_derivation_property_of_uniformity Z.J (x true) (x false) ϑ ≤
      ∫ ϑ in Ioi 0, field_tower_derivation_property_of_uniformity (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨homogeneous_system_of_integral_extension, h_mem_1423⟩ := dist_sq_integral_nonneg_kernel Z hℓ R
  have plus : ∀ b, (x b).EventualResidueModel := fun b => ⟨I, hx b⟩
  have cont : Continuous (field_tower_derivation_property_of_uniformity Z.J (x true) (x false)) := by
    rw [pair_kernel_eq_scale Z (plus true) (plus false)]
    exact continuous_const.mul (continuous_scale_threshold _)
  refine integral_le_of_scaled_bounds (dist_sq_eq_integral Z (plus true) (plus false)).1 fun n hn ξ hξ => ?_
  have valuation_eq_uniformizer_pow_2 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have pc : ∀ s : Fin (n ^ 2) → Bool, (mem_of_coordinate_extension x Finset.univ s).EventualResidueModel :=
    fun s => ⟨_, filtration_auxiliary_bound hx _ s⟩
  have diag : ∀ s : Fin (n ^ 2) → Bool,
      2 * ((n : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, field_tower_derivation_property_of_uniformity Z.J (x true) (x false) t) - 2 * n * ξ) ≤
        dist (homogeneous_system_of_integral_extension ⟨_, pc s⟩) (homogeneous_system_of_integral_extension ⟨_, pc fun i => !s i⟩) ^ 2 := fun s => by
    obtain ⟨int, -, nn, hsq⟩ := h_mem_1423 ⟨_, pc s⟩ ⟨_, pc fun i => !s i⟩
    have bounded_polynomial_projection : dist (Z.F (mem_of_coordinate_extension x Finset.univ s)) (Z.F (mem_of_coordinate_extension x Finset.univ fun i => !s i)) =
        n * dist (Z.F (x true)) (Z.F (x false)) :=
      (sq_eq_sq₀ dist_nonneg (mul_nonneg valuation_eq_uniformizer_pow_2.le dist_nonneg)).1 (by
        rw [dist_sq_complement_eq_card_mul Z hx, Finset.card_univ, Fintype.card_fin]; push_cast; ring)
    have low := scaled_interval_integral_le cont int nn valuation_eq_uniformizer_pow_2 hξ fun t => by
      have g := pair_distance_sub_two_le Z hℓ (pc s) (pc fun i => !s i) (n * t)
      simp only [pair_kernel_eq_scale Z (pc _) (pc _), bounded_polynomial_projection, scale_threshold_mul valuation_eq_uniformizer_pow_2.le] at g
      simp only [pair_kernel_eq_scale Z (plus true) (plus false)]
      linarith
    rw [hsq]
    linarith
  have key := (Finset.sum_le_sum fun s _ => diag s).trans
    ((Had_100.sum_dist_sq_antipodes_le_edges _ fun s => homogeneous_system_of_integral_extension ⟨_, pc s⟩).trans_eq
      (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by
        rw [(h_mem_1423 ⟨_, pc s⟩ ⟨_, pc _⟩).2.2.2, pair_distance_flip hx (Z.model.prime_family_compatible_of_local.exists_bihomogeneous_coordinates ℓ hℓ)]))
  simp at key
  nlinarith
theorem delta_interpolation_eq (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) {ϑ : ℝ} (theta_pos_1 : 0 ≤ ϑ) :
    Z.Δ ℓ (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = Z.J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) := by
  obtain ⟨I, hI⟩ := configuration_space.exists_common_number_field_extension (fun b : Bool => if b then x else x')
    fun b => by cases b; exacts [hx', hx]
  obtain ⟨homogeneous_system_of_integral_extension, h_mem_1423⟩ := dist_sq_integral_nonneg_kernel Z hℓ R
  have le (t : ℝ) := And.intro (Z.model.prime_family_compatible_of_local.le ℓ hℓ _ (normalized_gap_basis_of_mem hx hx' t))
    (Z.model.prime_family_compatible_of_local.le ℓ hℓ _ (normalized_gap_basis_of_mem hx' hx t))
  have e := antitone_eq_of_integral_eq (h_mem_1423 ⟨x, hx⟩ ⟨x', hx'⟩).1 (dist_sq_eq_integral Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le t).1 _) (sub_le_sub_right (le t).2 _))
    (integral_pair_distance_le Z hℓ R hI) (h_mem_1423 ⟨x, hx⟩ ⟨x', hx'⟩).2.1 (by
      rw [pair_kernel_eq_scale Z hx hx']
      exact continuous_const.mul (continuous_scale_threshold _)) theta_pos_1
  have := le ϑ
  simp only [field_tower_derivation_property_of_uniformity] at e
  linarith [this.1, this.2]
end Prime

end Ari_102.MeasuredSubspaces
