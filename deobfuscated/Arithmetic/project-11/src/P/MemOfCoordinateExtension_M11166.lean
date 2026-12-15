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
  have le : ∀ {x x' : configuration_space N}, Q x → Q x' → ∀ ϑ, f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) ≤ ϑ + f (DerivationEmbeddingInvariance.exi_114 x' x (-ϑ)) :=
    fun {x x'} hx hx' ϑ => by
      have wed_100 := normalized_gap_basis_of_mem hx' hx (-ϑ)
      have raise := h.raise _ ϑ wed_100
      rw [Fintype.card_unit, Nat.cast_one, one_mul, add_comm] at raise
      rw [← raise]
      refine h.mono _ _ 1 1 (Matrix.of fun b b' => if b = b' then 0 else 1) ⟨wed_100.1, wed_100.2⟩ (normalized_gap_basis_of_mem hx hx' ϑ)
        (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ ?_
      · ext _ b
        rw [Matrix.one_mul, Matrix.mul_apply]
        cases b <;> simp [DerivationEmbeddingInvariance.exi_114, DerivationEmbeddingInvariance.reweight_theta_relations]
      · rintro (_ | _) (_ | _) <;> simp [DerivationEmbeddingInvariance.exi_114, DerivationEmbeddingInvariance.reweight_theta_relations]
  have back := le hx' hx (-ϑ)
  rw [neg_neg] at back
  linarith [le hx hx' ϑ]

variable (f x x') in
def field_tower_derivation_property_of_uniformity (ϑ : ℝ) : ℝ := (f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) - ϑ) + (f (DerivationEmbeddingInvariance.exi_114 x' x ϑ) - ϑ)

theorem pair_distance_symm : field_tower_derivation_property_of_uniformity f x x' = field_tower_derivation_property_of_uniformity f x' x := funext fun _ => add_comm _ _

theorem pair_distance_move (h : EquivariantRadialContraction Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (local_residue_space N)} (hg : admissible_permutation g) :
    field_tower_derivation_property_of_uniformity f (x.move g) (x'.move g) = field_tower_derivation_property_of_uniformity f x x' := by
  have e : ∀ {x x' : configuration_space N}, Q x → Q x' → ∀ ϑ, f (DerivationEmbeddingInvariance.exi_114 (x.move g) (x'.move g) ϑ) = f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) :=
    fun hx hx' ϑ => by
      rw [← h.move _ g (normalized_gap_basis_of_mem hx hx' ϑ) hg]
      simp only [DerivationEmbeddingInvariance.exi_114, DerivationEmbeddingInvariance.transform_theta_relations, apply_ite (configuration_space.move g)]
  funext ϑ
  rw [field_tower_derivation_property_of_uniformity, e hx hx', e hx' hx, field_tower_derivation_property_of_uniformity]

theorem torsion_criterion_add_invariant (h : EquivariantRadialContraction Q f) (hx : Q x) (hx' : Q x') {I I' : Finset N} (hI : x.FiniteLeftContinuousFiltration I) (hI' : x'.FiniteLeftContinuousFiltration I)
    {w : configuration_space N} (hw : Q w) (hw' : w.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') : field_tower_derivation_property_of_uniformity f (x.add w) (x'.add w) = field_tower_derivation_property_of_uniformity f x x' := by
  have e : ∀ {x x' : configuration_space N}, Q x → Q x' → x.FiniteLeftContinuousFiltration I → x'.FiniteLeftContinuousFiltration I → ∀ ϑ,
      f (DerivationEmbeddingInvariance.exi_114 (x.add w) (x'.add w) ϑ) = f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) := fun hx hx' hI hI' ϑ => by
    rw [← h.context _ I I' w (normalized_gap_basis_of_mem hx hx' ϑ) (fun b => by cases b; exacts [hI, hI']) hw hw' hd]
    simp only [DerivationEmbeddingInvariance.exi_114, DerivationEmbeddingInvariance.transform_theta_relations, apply_ite fun y : configuration_space N => y.add w]
  funext ϑ
  rw [field_tower_derivation_property_of_uniformity, e hx hx' hI hI', e hx' hx hI' hI, field_tower_derivation_property_of_uniformity]

variable [DecidableEq N]

theorem chain_eq_of_comparable_steps (R : ClosedConfigurationModel Q f) (h : EquivariantRadialContraction Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) : ProjectiveKobayashiChain.exists_monic_annihilator_of_commute n n' ϑ = f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) - ϑ := by
  have shift : (ShiftedValuedLattice.shift ϑ n'.pt).1 = R.T.exists_uniform_valuation_bound_of_is_algebraic (-ϑ) n'.pt.1 := by
    rw [R.T.matrix_family_identity, neg_neg]
    rfl
  have idx := Closed_1.chart_density_sub n.pt.2 (n.pt ⊓ ShiftedValuedLattice.shift ϑ n'.pt).2
  rw [Closed_1.exists_common_coordinate_indexing, Sublattice.coe_inf, R.T.rel_inf_right, R.T.ree_100 inf_le_left, ENNReal.toReal_zero, sub_zero] at idx
  rw [← R.theta_trace_to_real_eq_sub hx hx' h, ← hn, ← hn', ← shift, idx]
  rfl

theorem pair_distance_eq_sum (R : ClosedConfigurationModel Q f) (h : EquivariantRadialContraction Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') : field_tower_derivation_property_of_uniformity f x x' = fun ϑ => ProjectiveKobayashiChain.exists_monic_annihilator_of_commute n n' ϑ + ProjectiveKobayashiChain.exists_monic_annihilator_of_commute n' n ϑ :=
  funext fun ϑ => by rw [chain_eq_of_comparable_steps R h hx hx' hn hn', chain_eq_of_comparable_steps R h hx' hx hn' hn, field_tower_derivation_property_of_uniformity]
end WeightedSequenceRelations

section InterpolationHypotheses
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L] (F G : ProjectiveKobayashiChain L)
theorem filtration_comparison_nonneg (r : ℝ) : 0 ≤ ProjectiveKobayashiChain.exists_monic_annihilator_of_commute F G r := Con_101.rel_nonneg _ _
theorem comparison_antitone : Antitone (ProjectiveKobayashiChain.exists_monic_annihilator_of_commute F G) := fun _ _ h => Con_101.rel_antitone_right_1 _ (G.monotone_shift_1 h)
theorem symmetric_chain_sum : dist F G ^ 2 = 2 * ∫ r in Ioi (0 : ℝ), (ProjectiveKobayashiChain.exists_monic_annihilator_of_commute F G r + ProjectiveKobayashiChain.exists_monic_annihilator_of_commute G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (filtration_comparison_nonneg F G r) (filtration_comparison_nonneg G F r)))
end InterpolationHypotheses

section Cube
variable {q : ℕ} {I : Finset prime_measure_index} {x : Bool → configuration_space prime_measure_index}

variable (x) in
def mem_of_coordinate_extension (A : Finset (Fin q)) (s : Fin q → Bool) : configuration_space prime_measure_index := configuration_space.pol_100 A fun i => (x (s i)).nonempty_limit_model_reindex i

variable (I) in
def auxiliary_polynomial_bounds_pow (A : Finset (Fin q)) : Finset prime_measure_index := A.biUnion fun i => I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff i)

private theorem disjoint_index_images {i j : Fin q} (h : i ≠ j) : Disjoint (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff i)) (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact h (Fin.ext (prime_measure_index.initial_term_injective e).1).symm

theorem disjoint_image_union_of_not_mem {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff i)) (auxiliary_polynomial_bounds_pow I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hj => disjoint_index_images fun e => h (e ▸ hj)

theorem coordinate_extension_insert (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    mem_of_coordinate_extension x (insert i A) s = ((x (s i)).nonempty_limit_model_reindex i).add (mem_of_coordinate_extension x A s) := configuration_space.configuration_sum_insert A i _

theorem coordinate_extension_update_of_not_mem {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    mem_of_coordinate_extension x A (Function.update s i b) = mem_of_coordinate_extension x A s := by
  have e : ∀ t, ∀ j ∈ A, (x (Function.update s i b j)).nonempty_limit_model_reindex j t = (x (s j)).nonempty_limit_model_reindex j t := fun t j hj => by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj h)]
  funext t
  simp only [mem_of_coordinate_extension, configuration_space.pol_100, Finset.sup_congr rfl (e t), Finset.inf_congr rfl (e t)]

variable (hx : ∀ b, (x b).FiniteLeftContinuousFiltration I)
include hx

theorem filtration_auxiliary_bound (A : Finset (Fin q)) (s : Fin q → Bool) : (mem_of_coordinate_extension x A s).FiniteLeftContinuousFiltration (auxiliary_polynomial_bounds_pow I A) :=
  configuration_space.finite_filtration_sum_of_disjoint A _ _ (fun _ _ => (hx _).nonempty_limit_model_reindex _) fun _ _ _ _ => disjoint_index_images

variable {f : prime_measure_space_type prime_measure_index} (h : EquivariantRadialContraction configuration_space.EventualResidueModel f)
include h

theorem pair_criterion_reindex (c : ℕ) (b : Bool) : field_tower_derivation_property_of_uniformity f ((x b).nonempty_limit_model_reindex c) ((x !b).nonempty_limit_model_reindex c) = field_tower_derivation_property_of_uniformity f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := exists_configuration_permutation c I
  rw [hg _ (hx _), hg _ (hx _), pair_distance_move h ⟨I, hx _⟩ ⟨I, hx _⟩ g.2]
  cases b
  exacts [pair_distance_symm, rfl]

theorem pair_distance_flip (s : Fin q → Bool) (i : Fin q) :
    field_tower_derivation_property_of_uniformity f (mem_of_coordinate_extension x Finset.univ s) (mem_of_coordinate_extension x Finset.univ (Function.update s i !s i)) = field_tower_derivation_property_of_uniformity f (x true) (x false) := by
  have out := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), coordinate_extension_insert, coordinate_extension_insert, coordinate_extension_update_of_not_mem out, Function.update_self,
    torsion_criterion_add_invariant h ⟨_, (hx _).nonempty_limit_model_reindex _⟩ ⟨_, (hx _).nonempty_limit_model_reindex _⟩ ((hx _).nonempty_limit_model_reindex _) ((hx _).nonempty_limit_model_reindex _) ⟨_, filtration_auxiliary_bound hx _ s⟩
      (filtration_auxiliary_bound hx _ s) (disjoint_image_union_of_not_mem out), pair_criterion_reindex hx h]
end Cube

section Zero
variable (Z : Full_1) {x x' : configuration_space prime_measure_index}

theorem trace_bound_functional_eq (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) (ϑ : ℝ) :
    Z.J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = ϑ + scale_threshold_1 (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, h⟩ := Z.normal x x' hx hx'
  have law : Mri_100.theta_add_two_smul (Z.F x) (Z.F x') = plane_measure p q r :=
    Mri_100.joint_measure_eq_of_upper_rectangles _ _ fun a b => (plane_measure_upper_rectangle p q r a b).trans (h a b).symm
  rw [Z.rep.dyadic_valuation_eq eventual_residue_model_closure Z.model hx hx', law, plane_integral_eq_threshold]
  rw [Mri_100.frame_dist_sq_eq_integral, law, plane_measure_variance_difference]

theorem pair_kernel_eq_scale (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) :
    field_tower_derivation_property_of_uniformity Z.J x x' = fun ϑ => 2 * scale_threshold_1 (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [field_tower_derivation_property_of_uniformity, trace_bound_functional_eq Z hx hx', trace_bound_functional_eq Z hx' hx, dist_comm (Z.F x')]
  ring

theorem dist_add_sq_of_disjoint {I I' : Finset prime_measure_index} {y y' : configuration_space prime_measure_index} (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I) (hy : y.FiniteLeftContinuousFiltration I')
    (hy' : y'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') : dist (Z.F (x.add y)) (Z.F (x'.add y')) ^ 2 =
      dist (Z.F x) (Z.F x') ^ 2 + dist (Z.F y) (Z.F y') ^ 2 := by
  have step : ∀ {A : Finset prime_measure_index} {z : configuration_space prime_measure_index}, z.FiniteLeftContinuousFiltration A → ∀ a,
      int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel Z.F A) Unit ((Z.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [Z.add _ _ _ _ hx hy hd, Z.add _ _ _ _ hx' hy' hd]
  exact Fin_101.Indep.dist_orthogonal_sum_sq (Z.prod.alg_100 hd) (int_102.generated_sublattice_closed _) (int_102.generated_sublattice_closed _) Z.rep.mass (step hx) (step hy)
    (step hx') (step hy') ((Z.rep.projection_coloring_eq eventual_residue_model_closure Z.model ⟨I, hx⟩).1.trans
      (Z.rep.projection_coloring_eq eventual_residue_model_closure Z.model ⟨I, hx'⟩).1.symm)

theorem dist_sq_eq_integral (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) : IntegrableOn (field_tower_derivation_property_of_uniformity Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, field_tower_derivation_property_of_uniformity Z.J x x' ϑ := Z.rep.dist_sq_eq_symm_integral eventual_residue_model_closure Z.model hx hx'

theorem dist_sq_complement_eq_card_mul {q : ℕ} {I : Finset prime_measure_index} {x : Bool → configuration_space prime_measure_index} (hx : ∀ b, (x b).FiniteLeftContinuousFiltration I) (A : Finset (Fin q))
    (s : Fin q → Bool) : dist (Z.F (mem_of_coordinate_extension x A s)) (Z.F (mem_of_coordinate_extension x A fun i => !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [mem_of_coordinate_extension, configuration_space.filtration_sum_empty]
  | insert i A hi ih =>
    rw [coordinate_extension_insert, coordinate_extension_insert, dist_add_sq_of_disjoint Z ((hx _).nonempty_limit_model_reindex _) ((hx _).nonempty_limit_model_reindex _) (filtration_auxiliary_bound hx _ _) (filtration_auxiliary_bound hx _ _)
      (disjoint_image_union_of_not_mem hi), ih, (dist_sq_eq_integral Z ⟨_, (hx _).nonempty_limit_model_reindex _⟩ ⟨_, (hx _).nonempty_limit_model_reindex _⟩).2,
      pair_criterion_reindex hx Z.model.exists_bihomogeneous_coordinates, ← (dist_sq_eq_integral Z ⟨_, hx _⟩ ⟨_, hx _⟩).2, Finset.card_insert_of_notMem hi]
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
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.prime_family_compatible_of_local.star s hs {ℓ} (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  exact le.trans (add_le_add (hC sh w hw) le_rfl)

theorem pair_distance_sub_two_le (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) (ϑ : ℝ) : field_tower_derivation_property_of_uniformity Z.J x x' ϑ - 2 ≤ field_tower_derivation_property_of_uniformity (Z.Δ ℓ) x x' ϑ := by
  have one : ∀ {x x' : configuration_space prime_measure_index}, x.EventualResidueModel → x'.EventualResidueModel → Z.J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) - Z.Δ ℓ (DerivationEmbeddingInvariance.exi_114 x x' ϑ) ≤ 1 :=
    fun hx hx' => by
      have two : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
      refine le_of_mul_le_mul_left ?_ (Real.log_pos (one_lt_two.trans_le two))
      rw [mul_one]
      exact (log_mul_gap_le_of_normalized_gap_basis Z hℓ (normalized_gap_basis_of_mem hx hx' ϑ) fun _ _ => binary_pairing_le_log_two).trans (Real.log_le_log two_pos two)
  rw [field_tower_derivation_property_of_uniformity, field_tower_derivation_property_of_uniformity]
  linarith [one hx hx', one hx' hx]

variable (R : ClosedConfigurationModel configuration_space.EventualResidueModel (Z.Δ ℓ))
include R

theorem dist_sq_integral_nonneg_kernel : ∃ n : {x : configuration_space prime_measure_index // x.EventualResidueModel} → R.T.X, ∀ x x', IntegrableOn (field_tower_derivation_property_of_uniformity (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧
    Antitone (field_tower_derivation_property_of_uniformity (Z.Δ ℓ) x.1 x'.1) ∧ (∀ ϑ, 0 ≤ field_tower_derivation_property_of_uniformity (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
      dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, field_tower_derivation_property_of_uniformity (Z.Δ ℓ) x.1 x'.1 ϑ := by
  have hf := Z.model.dominated_functional_of_prime hℓ
  choose n hn _ using fun x : {x : configuration_space prime_measure_index // x.EventualResidueModel} => R.projective_sequence_ultrafilter_bound eventual_residue_model_closure Z.model hf x.2
  refine ⟨n, fun x x' => ?_⟩
  rw [pair_distance_eq_sum R hf.exists_bihomogeneous_coordinates x.2 x'.2 (hn x) (hn x')]
  exact ⟨(ProjectiveKobayashiChain.integrable_on_positive_ray _ _).add (ProjectiveKobayashiChain.integrable_on_positive_ray _ _), (comparison_antitone _ _).add (comparison_antitone _ _),
    fun _ => add_nonneg (filtration_comparison_nonneg _ _ _) (filtration_comparison_nonneg _ _ _), symmetric_chain_sum _ _⟩

theorem integral_pair_distance_le {I : Finset prime_measure_index} {x : Bool → configuration_space prime_measure_index} (hx : ∀ b, (x b).FiniteLeftContinuousFiltration I) :
    ∫ ϑ in Ioi 0, field_tower_derivation_property_of_uniformity Z.J (x true) (x false) ϑ ≤ ∫ ϑ in Ioi 0, field_tower_derivation_property_of_uniformity (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨n, hn⟩ := dist_sq_integral_nonneg_kernel Z hℓ R
  have plus : ∀ b, (x b).EventualResidueModel := fun b => ⟨I, hx b⟩
  refine integral_le_of_scaled_bounds (dist_sq_eq_integral Z (plus _) (plus _)).1 fun k hk ξ hξ => ?_
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  let y : (Fin (k ^ 2) → Bool) → {x : configuration_space prime_measure_index // x.EventualResidueModel} :=
    fun s => ⟨mem_of_coordinate_extension x Finset.univ s, _, filtration_auxiliary_bound hx _ s⟩
  have diag : ∀ s, 2 * ((k : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, field_tower_derivation_property_of_uniformity Z.J (x true) (x false) t) - 2 * k * ξ) ≤
      dist (n (y s)) (n (y fun i => !s i)) ^ 2 := fun s => by
    obtain ⟨int, -, nonneg, e⟩ := hn (y s) (y fun i => !s i)
    have dist : dist (Z.F (y s)) (Z.F (y fun i => !s i)) = k * dist (Z.F (x true)) (Z.F (x false)) := by
      rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_complement_eq_card_mul Z hx, mul_pow]
      simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (scaled_interval_integral_le ?_ int nonneg pos hξ fun t => ?_) zero_le_two
    · exact pair_kernel_eq_scale Z (plus _) (plus _) ▸ (continuous_scale_threshold _).const_mul 2
    · refine le_of_eq_of_le ?_ (pair_distance_sub_two_le Z hℓ (y s).2 (y _).2 _)
      simp only [pair_kernel_eq_scale Z (plus _) (plus _), pair_kernel_eq_scale Z (y _).2 (y _).2, dist, scale_threshold_mul pos.le]
      ring
  have edge : ∀ s i, dist (n (y s)) (n (y (Function.update s i !s i))) ^ 2 =
      2 * ∫ ϑ in Ioi 0, field_tower_derivation_property_of_uniformity (Z.Δ ℓ) (x true) (x false) ϑ := fun s i => by
    rw [(hn _ _).2.2.2, pair_distance_flip hx (Z.model.prime_family_compatible_of_local.exists_bihomogeneous_coordinates ℓ hℓ)]
  have mem_of_coordinate_extension := (Finset.sum_le_sum fun s _ => diag s).trans (sum_dist_sq_antipodes_le_edges (k ^ 2) fun s => n (y s))
  simp only [edge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at mem_of_coordinate_extension
  linarith [le_of_mul_le_mul_left mem_of_coordinate_extension (Nat.cast_pos.2 Fintype.card_pos)]

theorem delta_interpolation_eq (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) {ϑ : ℝ} (theta_pos_1 : 0 ≤ ϑ) :
    Z.Δ ℓ (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = Z.J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) := by
  have le : ∀ {x x' : configuration_space prime_measure_index}, x.EventualResidueModel → x'.EventualResidueModel → ∀ ϑ, Z.Δ ℓ (DerivationEmbeddingInvariance.exi_114 x x' ϑ) ≤ Z.J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) :=
    fun hx hx' ϑ => Z.model.prime_family_compatible_of_local.le ℓ hℓ _ (normalized_gap_basis_of_mem hx hx' ϑ)
  obtain ⟨I, hI⟩ := configuration_space.exists_common_number_field_extension (fun b => bif b then x else x') fun b => by cases b; exacts [hx', hx]
  obtain ⟨n, hn⟩ := dist_sq_integral_nonneg_kernel Z hℓ R
  obtain ⟨int, anti, -⟩ := hn ⟨x, hx⟩ ⟨x', hx'⟩
  have e := antitone_eq_of_integral_eq int (dist_sq_eq_integral Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le hx hx' t) t) (sub_le_sub_right (le hx' hx t) t))
    (integral_pair_distance_le Z hℓ R hI) anti (pair_kernel_eq_scale Z hx hx' ▸ (continuous_scale_threshold _).const_mul 2) theta_pos_1
  rw [field_tower_derivation_property_of_uniformity, field_tower_derivation_property_of_uniformity] at e
  linarith [le hx hx' ϑ, le hx' hx ϑ]
end Prime

end Ari_102.MeasuredSubspaces
