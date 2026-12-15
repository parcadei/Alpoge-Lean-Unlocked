import P.ThetaCompatibilityOfEvenLevel_M63157
import P.ValuationExtensionEstimate_M21490

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix finite_scale_index.L finite_scale_index.indexed_polynomial_row finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.Top.U Module Filter Topology finite_scale_index.fib_100
open finite_scale_index.E.comm_ring_condition hiding map_matrix_ad map_matrix_mul_vec_1
open scoped finite_scale_index.E.comm_ring_condition
open E (Equ_100 compatible_group_actions rational_matrix_point_condition complex_linear_map_of_rational)
variable {l : ℕ} [Fact l.Prime] {n m r : ℕ} {L : IntegralLieBracket n}
abbrev homogeneous_frobenius_lift (l : ℕ) [Fact l.Prime] (A : InvolutionPreservingRepresentation m n ℤ) : InvolutionPreservingRepresentation m n ℚ_[l] := A.map Int.cast
def coordinate_transform_condition (x : ℕ → InvolutionPreservingRepresentation m n ℤ) (a : InvolutionPreservingRepresentation m n ℚ_[l]) : Prop := Tendsto (fun j => homogeneous_frobenius_lift l (x j)) atTop (𝓝 a)
theorem derivation_finset_prod (j : ℕ) : 0 < l ^ j := pow_pos (Fact.out : l.Prime).pos j
theorem frobenius_lift_mul (A : InvolutionPreservingRepresentation m n ℤ) (B : InvolutionPreservingRepresentation n r ℤ) : homogeneous_frobenius_lift l (A * B) = homogeneous_frobenius_lift l A * homogeneous_frobenius_lift l B := Matrix.map_mul (f := Int.castRingHom ℚ_[l])
theorem frobenius_lift_one : homogeneous_frobenius_lift l (1 : transform_compatible n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem rational_matrix_cast_eq_frobenius_lift (A : InvolutionPreservingRepresentation m n ℤ) : minpoly_eq_of_monic_irreducible ℚ_[l] (A.map (Int.cast : ℤ → ℚ)) = homogeneous_frobenius_lift l A := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem norm_frobenius_entry_le_one (A : InvolutionPreservingRepresentation m n ℤ) (i j) : ‖homogeneous_frobenius_lift l A i j‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one _ _
theorem lattice_congruence_iff_entry_norm_bound {j : ℕ} {A B : InvolutionPreservingRepresentation m n ℤ} : ConjugatePeriodLattice (l ^ j) A B ↔ ∀ p q, ‖(homogeneous_frobenius_lift l A - homogeneous_frobenius_lift l B) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  forall₂_congr fun p q => by
    rw [show (homogeneous_frobenius_lift l A - homogeneous_frobenius_lift l B) p q = ((A - B) p q : ℤ) from (Int.cast_sub _ _).symm, Nat.cast_pow]
    refine ⟨fun ⟨c, e⟩ => ?_, exists_monic_division_degree_bound⟩
    rw [e, Int.cast_mul, norm_mul, Int.cast_pow, norm_pow, Int.cast_natCast]
    exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_intCast_le_one _ _)
variable {x x' : ℕ → InvolutionPreservingRepresentation m n ℤ} {a b : InvolutionPreservingRepresentation m n ℚ_[l]}
theorem exists_uniform_residue_bound {f : ℕ → InvolutionPreservingRepresentation m n ℚ_[l]} (h : Tendsto f atTop (𝓝 a)) (p q) : Tendsto (fun j => f j p q) atTop (𝓝 (a p q)) :=
  tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) q
theorem tensor_sum_mem_of_mul_left {K : Type} [NormedField K] {f : ℕ → InvolutionPreservingRepresentation m n K} {g : ℕ → InvolutionPreservingRepresentation n r K} {a : InvolutionPreservingRepresentation m n K} {b : InvolutionPreservingRepresentation n r K} (h : Tendsto f atTop (𝓝 a))
    (h' : Tendsto g atTop (𝓝 b)) : Tendsto (fun j => f j * g j) atTop (𝓝 (a * b)) :=
  tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => by
    simp only [Matrix.mul_apply]
    exact tendsto_finset_sum _ fun i _ =>
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) i).mul (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h' i) q)
theorem tendsto_matrix_mul_vec {K : Type} [NormedField K] {f : ℕ → InvolutionPreservingRepresentation m n K} {a : InvolutionPreservingRepresentation m n K} (h : Tendsto f atTop (𝓝 a)) (v : complex_coordinate_condition n K) :
    Tendsto (fun j => f j *ᵥ v) atTop (𝓝 (a *ᵥ v)) :=
  tendsto_pi_nhds.2 fun p => by
    simp only [mulVec, dotProduct]
    exact tendsto_finset_sum _ fun i _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) i).mul_const _
theorem coordinate_transform_condition.const (A : InvolutionPreservingRepresentation m n ℤ) : coordinate_transform_condition (fun _ => A) (homogeneous_frobenius_lift l A) := tendsto_const_nhds
theorem coordinate_transform_condition.mul {y : ℕ → InvolutionPreservingRepresentation n r ℤ} {c : InvolutionPreservingRepresentation n r ℚ_[l]} (h : coordinate_transform_condition x a) (h' : coordinate_transform_condition y c) : coordinate_transform_condition (fun j => x j * y j) (a * c) :=
  (tensor_sum_mem_of_mul_left h h').congr fun _ => (frobenius_lift_mul _ _).symm
theorem coordinate_transform_condition.eq (h : coordinate_transform_condition x a) (h' : coordinate_transform_condition x' b) (c : ∀ j, ConjugatePeriodLattice (l ^ j) (x j) (x' j)) : a = b := sub_eq_zero.1 (Matrix.ext fun p q =>
  norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' (exists_uniform_residue_bound (h.sub h') p q).norm definable_coordinate_bounds fun j => lattice_congruence_iff_entry_norm_bound.1 (c j) p q))
theorem coordinate_transform_condition.mab_100 (h : coordinate_transform_condition x a) {A : InvolutionPreservingRepresentation m n ℤ} {j : ℕ} (c : ∀ i ≥ j, ConjugatePeriodLattice (l ^ j) (x i) A) (p q) :
    ‖(a - homogeneous_frobenius_lift l A) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  le_of_tendsto (exists_uniform_residue_bound (h.sub_const _) p q).norm (eventually_atTop.2 ⟨j, fun i u => lattice_congruence_iff_entry_norm_bound.1 (c i u) p q⟩)
theorem coordinate_transform_condition.norm_sq_mul_pow_le_sum_of_squares (h : coordinate_transform_condition x a) (p q) : ‖a p q‖ ≤ 1 := le_of_tendsto' (exists_uniform_residue_bound h p q).norm fun _ => norm_frobenius_entry_le_one _ p q
theorem exists_coordinate_representation (c : ∀ j, ConjugatePeriodLattice (l ^ j) (x j) (x (j + 1))) : ∃ a : InvolutionPreservingRepresentation m n ℚ_[l], coordinate_transform_condition x a := by
  choose a e using fun p q => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ 1 (intertwine_and_conjugate_hom (l := l))
    (f := fun j => homogeneous_frobenius_lift l (x j) p q) fun j => by rw [dist_eq_norm, one_mul]; exact lattice_congruence_iff_entry_norm_bound.1 (c j) p q)
  exact ⟨Matrix.of a, tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 (e p)⟩
theorem congruent_of_successive_congruences (c : ∀ j, ConjugatePeriodLattice (l ^ j) (x j) (x (j + 1))) (j : ℕ) : ∀ i ≥ j, ConjugatePeriodLattice (l ^ j) (x i) (x j) := fun i u => by
  induction i, u using Nat.le_induction with
  | base => exact conjugate_period_lattice_refl
  | succ i u ih => exact conjugate_period_lattice_trans (is_symm_congr (conjugate_period_lattice_of_dvd_1 (pow_dvd_pow l u) (c i))) ih
theorem matrix_relation_combine {K : Type} [NormedField K] : Continuous (ad L K) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
theorem coordinate_transform_condition.rational_matrix_bound_base {x : ℕ → transform_compatible n ℤ} {g : transform_compatible n ℚ_[l]} (h : coordinate_transform_condition x g)
    (c : ∀ j a, ConjugatePeriodLattice (l ^ j) (x j * ad L ℤ a) (ad L ℤ (x j *ᵥ a) * x j)) : SurjectiveParabolicLieEndomorphism L g := fun y => by
  have e : ∀ i, g * matrix_to_derivation_polynomial L ℚ_[l] (Pi.single i 1) = matrix_to_derivation_polynomial L ℚ_[l] (g *ᵥ Pi.single i 1) * g := fun i => by
    have s : Int.castRingHom ℚ_[l] ∘ Pi.single i 1 = Pi.single i 1 :=
      funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]
    have := (h.mul (.const _)).eq (coordinate_transform_condition.mul (a := ad L ℚ_[l] (g *ᵥ Pi.single i 1)) (((matrix_relation_combine.tendsto _).comp (tendsto_matrix_mul_vec h _)).congr fun j =>
      ((map_matrix_ad (Int.castRingHom ℚ_[l]) (x j *ᵥ Pi.single i 1)).trans (by rw [map_matrix_mul_vec_1, s]; rfl)).symm) h) fun j => c j (Pi.single i 1)
    rwa [show homogeneous_frobenius_lift l (ad L ℤ (Pi.single i 1)) = _ from map_matrix_ad (Int.castRingHom ℚ_[l]) (Pi.single i 1), s] at this
  rw [ad_eq_structure_matrix, ad_eq_structure_matrix, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem submodule_is_closed {K : Type} [NormedField K] (V : Submodule K (complex_coordinate_condition n K)) : IsClosed (V : Set (complex_coordinate_condition n K)) := by
  rw [show (V : Set (complex_coordinate_condition n K)) = ⋂ φ ∈ V.dualAnnihilator, φ ⁻¹' {0} from Set.ext fun v => by
    rw [Set.mem_iInter₂]; exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V v).symm]
  exact isClosed_biInter fun φ _ => isClosed_singleton.preimage φ.continuous_on_pi
theorem mul_vec_mem_of_fixed_mod_submodule {K : Type} [NormedField K] {V : Submodule K (complex_coordinate_condition n K)} {t : ℕ → K} {g : ℕ → transform_compatible n K} {A : transform_compatible n K}
    (h : Tendsto (fun j => t j • (g j - 1)) atTop (𝓝 A)) {v : complex_coordinate_condition n K} (k : ∀ j, g j *ᵥ v - v ∈ V) : A *ᵥ v ∈ V :=
  (submodule_is_closed V).mem_of_tendsto (tendsto_matrix_mul_vec h v) (.of_forall fun j => by
    rw [smul_mulVec, sub_mulVec, one_mulVec]; exact V.smul_mem _ (k j))

section
variable {g s s' : transform_compatible n ℚ_[l]} {a v : complex_coordinate_condition n ℚ_[l]} {V : polynomial_base n ℚ_[l]}
theorem mem_generated_space_of_invariant (h : RationalMatrixFamilyBounds L g a) (k : ∀ v ∈ V, g *ᵥ v ∈ V) : a ∈ exists_spanning_field_generators L V := lie_compatible_iff_le_normalizer.2 fun v u => h.elim fun _ h => mul_vec_mem_of_fixed_mod_submodule h.2 fun j =>
  sub_mem (the_104 (S := {g}) (fun _ e => e ▸ k) (pow_mem (Algebra.self_mem_adjoin_singleton _ g) _) v u) u
theorem ad_eq_zero_of_fixed (h : RationalMatrixFamilyBounds L g a) (k : g *ᵥ v = v) : ad L ℚ_[l] a *ᵥ v = 0 :=
  h.elim fun _ h => mul_vec_mem_of_fixed_mod_submodule (V := ⊥) h.2 fun j => sub_eq_zero.2 (fixed_ideal_epsilon_pow k _)
theorem matrix_bounds_mul_both (h : RationalMatrixFamilyBounds L g a) (p : SurjectiveParabolicLieEndomorphism L s) (i : s * s' = 1) : RationalMatrixFamilyBounds L (s * g * s') (s *ᵥ a) := h.imp fun m h => ⟨h.1, by
  rw [p.adjoint_matrix_eq i]
  refine (tensor_sum_mem_of_mul_left (tensor_sum_mem_of_mul_left tendsto_const_nhds h.2) tendsto_const_nhds).congr fun j => ?_
  rw [conjugate_pow_3 i (mul_eq_one_comm.1 i), mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, i]⟩
theorem matrix_bounds_of_pow {k : ℕ} (z : 0 < k) (h : RationalMatrixFamilyBounds L (g ^ k) a) : RationalMatrixFamilyBounds L g a :=
  h.elim fun m h => ⟨k * m, Nat.mul_pos z h.1, by simpa only [← pow_mul, mul_assoc] using h.2⟩
theorem exists_restricted_matrix_bounds {L₁ : IntegralLieBracket m} {J} (p : J ∈ homogeneous_system_of_integral_extension L₁) {φ : InvolutionPreservingRepresentation n m ℚ_[l]} {ψ : InvolutionPreservingRepresentation m n ℚ_[l]} (i : ψ * φ = 1) {g₁ : transform_compatible m ℚ_[l]} (q : SurjectiveParabolicLieEndomorphism L₁ g₁) (e : g * φ = φ * g₁)
    (h : RationalMatrixFamilyBounds L g a) : ∃ a₁, RationalMatrixFamilyBounds L₁ g₁ a₁ ∧ ad L ℚ_[l] a * φ = φ * ad L₁ ℚ_[l] a₁ := by
  obtain ⟨k, z, h⟩ := h
  have e1 : ∀ (t : ℚ_[l]) j, t • (g ^ j - 1) * φ = φ * t • (g₁ ^ j - 1) := fun t j => by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    congr 2
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have h1 := (tensor_sum_mem_of_mul_left h (tendsto_const_nhds (x := φ))).congr fun j => e1 _ _
  have h2 := (tensor_sum_mem_of_mul_left (tendsto_const_nhds (x := ψ)) h1).congr fun j => (Matrix.mul_assoc _ _ _).symm.trans (by rw [i, Matrix.one_mul])
  obtain ⟨a₁, e2⟩ := E.ContinuousPrimeFamilies.aev_100 p _ _ _ (fun j => ⟨pow_ne_zero j analytic_at_of_local_condition, by
    rw [smul_inv_smul₀ (pow_ne_zero j analytic_at_of_local_condition), add_sub_cancel]; exact parabolic_lie_automorphism_pow q _⟩) weight_lt_of_forall_direction_lt h2
  rw [e2] at h2
  exact ⟨a₁, ⟨k, z, h2⟩, tendsto_nhds_unique h1 (tensor_sum_mem_of_mul_left tendsto_const_nhds h2)⟩
theorem mem_matrix_subgroup_of_mutual_congruence (p : SurjectiveParabolicLieEndomorphism L g) (i : s * g = 1) (b : recursive_degree_bound_1 1 g) (b' : recursive_degree_bound_1 1 s) : local_bracket_compatibility L g :=
  ⟨⟨.of_mul_eq_one _ (mul_eq_one_comm.1 i), p⟩, b, by rwa [inv_eq_left_inv i]⟩
theorem cubic_ne_zero_on_polydisc {j : ℕ} (h : ∀ p q, ‖(g - 1) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ (j + 2)) : rational_matrix_point_condition (l : ℝ)⁻¹ g 1 := fun p q =>
  (h p q).trans_lt ((pow_lt_self_of_lt_one₀ tendsto_inv_pow_at_top_zero intertwine_and_conjugate_hom (by omega)).trans_eq Padic.norm_p)
end

variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {k k' : Equ_100} {y y' : complex_coordinate_condition D.n ℝ} {σ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ} {g g' : transform_compatible D.n ℚ_[l]}
theorem exists_two_point_test_function (h : C.GaloisLevelCompatibility σ y y' u) : ∃ g : transform_compatible D.n ℚ_[l], TwoPointTestFunction u g :=
  exists_coordinate_representation fun j => (C.wf _ _ _ _ h).2.2.2.1 _ _ (derivation_finset_prod _) (pow_dvd_pow l j.le_succ)
theorem norm_sub_frobenius_lift_le (h : C.GaloisLevelCompatibility σ y y' u) (t : TwoPointTestFunction u g) {j N : ℕ} (z : 0 < N) (d : l ^ j ∣ N) {A} (c : ConjugatePeriodLattice N (u N) A) (p q) :
    ‖(g - homogeneous_frobenius_lift l A) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  have w := (C.wf _ _ _ _ h).2.2.2.1
  coordinate_transform_condition.mab_100 t (fun i e => conjugate_period_lattice_trans (is_symm_congr (w _ _ (derivation_finset_prod i) (pow_dvd_pow l e))) (conjugate_period_lattice_trans (w _ _ z d) (conjugate_period_lattice_of_dvd_1 d c))) p q
theorem galois_level_compatibility_pow_succ (h : C.GaloisLevelCompatibility σ y y u) (i : ℕ) : C.GaloisLevelCompatibility (σ ^ (i + 1)) y y fun N => u N ^ (i + 1) := by
  induction i with
  | zero => simpa using h
  | succ i ih => simp only [pow_succ _ (i + 1)]; exact C.mul _ _ _ _ _ _ _ h ih
variable (l C k y) in
def eventual_transform_set : Set (transform_compatible D.n ℚ_[l]) := {g | ∃ u, compatible_group_actions C k y u ∧ TwoPointTestFunction u g}
theorem one_mem_eventual_transform (h : y ∈ D.X) : 1 ∈ eventual_transform_set l C k y := ⟨fun _ => 1, ⟨_, fun _ _ => rfl, (C.one y h y _).2 ⟨1, one_mem _,
  ((congrArg (· *ᵥ y) matrix_lift_one).trans (one_mulVec y)).symm, fun _ _ => conjugate_period_lattice_refl⟩⟩, frobenius_lift_one (l := l) ▸ coordinate_transform_condition.const 1⟩
theorem eventual_transform_mul (h : g ∈ eventual_transform_set l C k y) (h' : g' ∈ eventual_transform_set l C k y) : g * g' ∈ eventual_transform_set l C k y := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := h
  obtain ⟨u', ⟨σ', a', b'⟩, c'⟩ := h'
  exact ⟨_, ⟨_, fun z w => (congrArg σ (a' z w)).trans (a z w), C.mul _ _ _ _ _ _ _ b' b⟩, coordinate_transform_condition.mul c c'⟩
theorem eventual_transform_exists_left_inv (h : g ∈ eventual_transform_set l C k y) : ∃ g' ∈ eventual_transform_set l C k y, g' * g = 1 := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := h
  obtain ⟨u', b', e⟩ := C.inv _ _ _ _ b
  obtain ⟨g', c'⟩ := exists_two_point_test_function (l := l) b'
  exact ⟨g', ⟨u', ⟨_, fun z w => σ.symm_apply_eq.2 (a z w).symm, b'⟩, c'⟩,
    ((coordinate_transform_condition.mul c' c).eq (.const 1) fun j => e _ (derivation_finset_prod j)).trans frobenius_lift_one⟩
theorem parabolic_of_mem_eventual_transform (h : g ∈ eventual_transform_set l C k y) : SurjectiveParabolicLieEndomorphism D.L g :=
  let ⟨_, ⟨_, _, b⟩, c⟩ := h
  coordinate_transform_condition.rational_matrix_bound_base c fun j a => ((C.wf _ _ _ _ b).2.2.2.2 _ (derivation_finset_prod j) a).1
theorem local_bracket_of_eventual_transform (h : g ∈ eventual_transform_set l C k y) : local_bracket_compatibility D.L g :=
  let ⟨_, ⟨_, _, c'⟩, i⟩ := eventual_transform_exists_left_inv h
  mem_matrix_subgroup_of_mutual_congruence (parabolic_of_mem_eventual_transform h) i (coordinate_transform_condition.norm_sq_mul_pow_le_sum_of_squares h.choose_spec.2) (coordinate_transform_condition.norm_sq_mul_pow_le_sum_of_squares c')
theorem exists_shifted_power_bound (e : k ≤ k') (h : g ∈ eventual_transform_set l C k' y) : g ∈ eventual_transform_set l C k y :=
  let ⟨u, ⟨σ, a, b⟩, c⟩ := h
  ⟨u, ⟨σ, fun z w => a z (e w), b⟩, c⟩
theorem exists_pow_mem_transform (f : FiniteDimensional ℚ k') (h : g ∈ eventual_transform_set l C k y) : ∃ m, 0 < m ∧ g ^ m ∈ eventual_transform_set l C k' y := by
  obtain ⟨u, ⟨σ, -, b⟩, c⟩ := h
  obtain ⟨i, j, d, e⟩ : ∃ i j : ℕ, i < j ∧ ∀ z ∈ k', (σ ^ i) z = (σ ^ j) z := by
    obtain ⟨i, j, d, e⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ => (σ ^ i).toRingHom.toRatAlgHom.comp k'.val
    have e' : ∀ z ∈ k', (σ ^ i) z = (σ ^ j) z := fun z w => DFunLike.congr_fun e ⟨z, w⟩
    exact d.lt_or_gt.elim (fun d => ⟨i, j, d, e'⟩) fun d => ⟨j, i, d, fun z w => (e' z w).symm⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt d
  refine ⟨m + 1, m.succ_pos, _, ⟨_, fun z w => (σ ^ i).injective ?_, galois_level_compatibility_pow_succ b m⟩, ?_⟩
  · rw [e z w, add_assoc, pow_add σ i]; rfl
  · clear d e
    induction m with
    | zero => simpa using c
    | succ m ih => simp only [pow_succ _ (m + 1)]; exact coordinate_transform_condition.mul ih c
theorem exists_integral_commuting_multiple {ω : transform_compatible D.n ℚ} (h : ω ∈ W.matrix_sequence_congruence D) : ∃ (d : ℕ) (z : transform_compatible D.n ℤ), 0 < d ∧ fib_100.pairing_condition_of_abs_det_le z = (d : ℚ) • ω ∧
    ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z := by
  obtain ⟨d, z, -, p, e, -⟩ := exists_common_positive_denominator ω ω
  refine ⟨d, z, p, e, fun x => Matrix.map_injective (Int.castRingHom ℚ).injective_int ?_⟩
  simp only [Matrix.map_mul, map_matrix_ad]
  rw [show z.map (Int.castRingHom ℚ) = _ from e, smul_mul_assoc, mul_smul_comm, h]
theorem exists_linear_map_of_smul_add {x : ℕ → transform_compatible D.n ℤ} (c : coordinate_transform_condition x g) (h : ∀ z : transform_compatible D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ j, ConjugatePeriodLattice (l ^ j) (x j * z) (z * x j)) : ParameterIdentities D g := fun ω w => by
  obtain ⟨d, z, p, e, q⟩ := exists_integral_commuting_multiple w
  have := (c.mul (.const z)).eq ((coordinate_transform_condition.const z).mul c) (h z q)
  rw [← rational_matrix_cast_eq_frobenius_lift, show z.map _ = _ from e, show minpoly_eq_of_monic_irreducible ℚ_[l] _ = _ from complexify_matrix_rat_smul _ ω, smul_mul_assoc, mul_smul_comm] at this
  exact smul_right_injective _ (by simpa using p.ne') this
theorem parameter_identities_of_eventual_transform (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) (h : g ∈ eventual_transform_set l C k y) : ParameterIdentities D g :=
  let ⟨_, ⟨_, _, b⟩, c⟩ := h
  exists_linear_map_of_smul_add c fun z q j => tendsto_padic_of_pow_dvd_sub D C _ _ _ _ b z q _ (derivation_finset_prod j)
theorem coordinate_transform_condition.on (h : coordinate_transform_condition x a) (h' : coordinate_transform_condition x' b) {U : RootCorootAxioms n} (c : ∀ A, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A ∈ U → ∀ j i, ((l ^ j : ℕ) : ℤ) ∣ (x j *ᵥ A - x' j *ᵥ A) i)
    {t : complex_coordinate_condition n ℚ} (m : t ∈ U) : a *ᵥ coordinate_lift_mul_vec t = b *ᵥ coordinate_lift_mul_vec t := by
  obtain ⟨d, A, -, p, e1, -⟩ := exists_common_denominator_pair t t
  have e2 : (fun i => (A i : ℚ_[l])) = (d : ℚ_[l]) • coordinate_lift_mul_vec t := funext fun i => by
    simpa [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, coordinate_lift_mul_vec] using congrArg (Rat.cast : ℚ → ℚ_[l]) (congrFun e1 i)
  have := (h.mul (.const (replicateCol (Fin 1) A))).eq (h'.mul (.const (replicateCol (Fin 1) A))) fun j i _ =>
    c A (e1 ▸ U.smul_mem _ m) j i
  have spe_100 : (a *ᵥ fun i => (A i : ℚ_[l])) = b *ᵥ fun i => (A i : ℚ_[l]) := funext fun i => congrFun₂ this i 0
  rw [e2, mulVec_smul, mulVec_smul] at spe_100
  exact smul_right_injective _ (by simpa using p.ne') spe_100
theorem mul_coordinate_lift_eq_self (t1 : polynomial_family_property_1) (h : g ∈ eventual_transform_set l C k y) {U : RootCorootAxioms D.n} (e : ∀ t ∈ U, centralizes_rational_vector D y t) {t : complex_coordinate_condition D.n ℚ} (m : t ∈ U) :
    g *ᵥ coordinate_lift_mul_vec t = coordinate_lift_mul_vec t := by
  obtain ⟨u, ⟨σ, -, b⟩, c⟩ := h
  have := coordinate_transform_condition.on c (.const 1) (fun A q j i => by rw [one_mulVec]; exact t1 D C σ y u b A (e _ q) _ i (derivation_finset_prod j)) m
  rwa [frobenius_lift_one, one_mulVec] at this
theorem retract_le_of_generators_mem {V : polynomial_base D.n ℚ_[l]} (h : ∀ ω ∈ W.matrix_sequence_congruence D, ∀ g ∈ eventual_transform_set l C k y, ∀ a, RationalMatrixFamilyBounds D.L g a → complex_linear_map_of_rational ω *ᵥ a ∈ V) : exists_simple_lie_retract l C k y ≤ V :=
  Submodule.span_le.2 fun _ ⟨ω, w, u, g, a, p, q, s, e⟩ => e ▸ h ω w g ⟨u, p, q⟩ a s
theorem corrected_derivative_mem {ω a} (w : ω ∈ W.matrix_sequence_congruence D) (h : g ∈ eventual_transform_set l C k y) (s : RationalMatrixFamilyBounds D.L g a) : complex_linear_map_of_rational ω *ᵥ a ∈ exists_simple_lie_retract l C k y :=
  let ⟨u, p, q⟩ := h
  Submodule.subset_span ⟨ω, w, u, g, a, p, q, s, rfl⟩
theorem lie_mem' {a} (h : g ∈ eventual_transform_set l C k y) (s : RationalMatrixFamilyBounds D.L g a) : a ∈ exists_simple_lie_retract l C k y := by
  have := corrected_derivative_mem (chain_matrix_conditions_iff_descends.1 (one_mem (eval_two_relation_of_algebraic_coefficients D.L ℚ))) h s
  rwa [show complex_linear_map_of_rational 1 = 1 from matrix_invariant_one, one_mulVec] at this
theorem rational_action_mem_retract {ω} (w : ω ∈ W.matrix_sequence_congruence D) : ∀ a ∈ exists_simple_lie_retract l C k y, complex_linear_map_of_rational ω *ᵥ a ∈ exists_simple_lie_retract l C k y :=
  retract_le_of_generators_mem (V := (exists_simple_lie_retract l C k y).comap (complex_linear_map_of_rational ω).mulVecLin) fun ω' w' g h a s => by
    have := corrected_derivative_mem (chain_matrix_conditions_iff_descends.1 (mul_mem (chain_matrix_conditions_iff_descends.2 w) (chain_matrix_conditions_iff_descends.2 w'))) h s
    rwa [show complex_linear_map_of_rational _ = _ from map_rational_matrix_mul_1 _ _, ← mulVec_mulVec] at this
theorem mul_vec_mem_lie_retract (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) (h : g ∈ eventual_transform_set l C k y) : ∀ a ∈ exists_simple_lie_retract l C k y, g *ᵥ a ∈ exists_simple_lie_retract l C k y :=
  retract_le_of_generators_mem (V := (exists_simple_lie_retract l C k y).comap g.mulVecLin) fun ω w g₁ h₁ a s => by
    obtain ⟨g', m, i⟩ := eventual_transform_exists_left_inv h
    have := corrected_derivative_mem w (eventual_transform_mul (eventual_transform_mul h h₁) m) (matrix_bounds_mul_both s (parabolic_of_mem_eventual_transform h) (mul_eq_one_comm.1 i))
    rwa [mulVec_mulVec, ← parameter_identities_of_eventual_transform tendsto_padic_of_pow_dvd_sub h ω w, ← mulVec_mulVec] at this
theorem lie_retract_le_spanning_closure (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) : exists_simple_lie_retract l C k y ≤ exists_spanning_field_generators D.L (exists_simple_lie_retract l C k y) := retract_le_of_generators_mem fun ω w g h a s => lie_compatible_iff_le_normalizer.2 fun b m => by
  rw [show ad D.L _ (complex_linear_map_of_rational ω *ᵥ a) *ᵥ b = _ from centroid_ad_apply (special_dimension_map_mem (chain_matrix_conditions_iff_descends.2 w)) a b]
  exact lie_compatible_iff_le_normalizer.1 (mem_generated_space_of_invariant s (mul_vec_mem_lie_retract tendsto_padic_of_pow_dvd_sub h)) _ (rational_action_mem_retract w b m)
theorem simple_lie_retract_mono (eta_100 : polynomial_relation_condition_18) (f : FiniteDimensional ℚ k') : exists_simple_lie_retract l C k y ≤ exists_simple_lie_retract l C k' y := retract_le_of_generators_mem fun ω w g h a s => by
  obtain ⟨m, z, h'⟩ := exists_pow_mem_transform f h
  obtain ⟨a', s'⟩ := (eta_100 _ D.L l _ ⟨_, D.mem⟩ (local_bracket_of_eventual_transform h')).1
  obtain ⟨q, -, rfl⟩ := ((eta_100 _ D.L l _ ⟨_, D.mem⟩ (local_bracket_of_eventual_transform h)).2 a' (matrix_bounds_of_pow z s')).2.1 a s
  rw [mulVec_smul]
  exact Submodule.smul_mem _ _ (corrected_derivative_mem w h' s')
theorem entry_sub_one_norm_le {j : ℕ} (h : ∀ u, compatible_group_actions C k y u → ∃ N, 0 < N ∧ l ^ j ∣ N ∧ ConjugatePeriodLattice N (u N) 1) (m : g ∈ eventual_transform_set l C k y) (p q) :
    ‖(g - 1) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := m
  obtain ⟨N, z, d, e⟩ := h u ⟨σ, a, b⟩
  exact frobenius_lift_one (l := l) ▸ norm_sub_frobenius_lift_le b c z d e p q

omit [Fact l.Prime]
theorem valuation_le_one_of_aut (h : C.GeneratedFunctionAlgebra k y) (l : k ≤ k') (f : FiniteDimensional ℚ k') : C.GeneratedFunctionAlgebra k' y :=
  ⟨h.1, f, l h.2.2.1, fun i j => l (h.2.2.2 i j)⟩
theorem norm_embedding_le_mul_height_of_ne_zero {η η' : ℝ} (h : C.arithmetic_point_condition k y η) (e : η ≤ η') : C.arithmetic_point_condition k y η' :=
  ⟨h.1.trans e, h.2.imp fun _ h => ⟨h.1, fun i => ⟨(h.2 i).1, (h.2 i).2.1, fun σ => ((h.2 i).2.2 σ).trans (Real.exp_le_exp.2 e)⟩⟩⟩
theorem exists_arithmetic_point (h : C.GeneratedFunctionAlgebra k y) : ∃ η, C.arithmetic_point_condition k y η := by
  obtain ⟨j, a : C.θ 3 y j ≠ 0⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h.1)
  have := h.2.1
  choose m c z e using fun i => E.bivariate_degree_condition.exists_integer_multiple_bounded_integral (x := C.θ 3 y i / C.θ 3 y j)
    ((Algebra.IsAlgebraic.isAlgebraic (⟨_, h.2.2.2 i j⟩ : k)).algHom k.val)
  have M0 : ((∏ i, m i : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => z i)
  refine ⟨‖((∏ i, m i : ℤ) : ℂ)‖ + ∑ i, c i, by positivity, (∏ i, m i : ℤ) / C.θ 3 y j, div_ne_zero M0 a, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine ⟨mul_mem (intCast_mem k _) (h.2.2.2 i j), ?_, fun σ => ?_⟩
  · obtain ⟨d, e1⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [e1, mul_comm (m i), Int.cast_mul, mul_assoc]
    exact (isIntegral_algebraMap (x := d)).mul (e i).1
  · have e1 := (e i).2 σ
    rw [map_mul, norm_mul, map_intCast] at e1 ⊢
    rw [Real.exp_add]
    refine mul_le_mul ((le_add_of_nonneg_right one_pos.le).trans (Real.add_one_le_exp _)) (((le_mul_of_one_le_left (norm_nonneg _) ?_).trans
      e1).trans (Real.exp_le_exp.2 (Nat.cast_le.2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))))
      (norm_nonneg _) (Real.exp_pos _).le
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (z i)
theorem matrix_action_mem_of_maps_le {M : ℕ} {γ : matrix_transformation_group D.n} (m : γ ∈ D.norm_kronecker_eq_mul M) (h : y ∈ D.X) : arithmeticAction_1 γ y ∈ D.X :=
  (((canonical_heights D M).1 γ).1 m).1.2.le ⟨y, h, rfl⟩
theorem arithmetic_point_action {γ : matrix_transformation_group D.n} (m : γ ∈ D.norm_kronecker_eq_mul 3) (h : C.GeneratedFunctionAlgebra k y) {η} (h' : C.arithmetic_point_condition k y η) :
    C.GeneratedFunctionAlgebra k (arithmeticAction_1 γ y) ∧ C.arithmetic_point_condition k (arithmeticAction_1 γ y) η := by
  obtain ⟨s, z, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y h.1 _ (matrix_action_mem_of_maps_le m h.1)).2 ⟨γ, m, rfl⟩
  obtain ⟨p, t, z', q⟩ := h'
  refine ⟨⟨matrix_action_mem_of_maps_le m h.1, h.2.1, h.2.2.1, fun i j => ?_⟩, p, t / s, div_ne_zero z' z, fun i => ?_⟩
  · rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ z]
    exact h.2.2.2 i j
  · rw [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ z]
    exact q i
end finite_scale_index.E7
