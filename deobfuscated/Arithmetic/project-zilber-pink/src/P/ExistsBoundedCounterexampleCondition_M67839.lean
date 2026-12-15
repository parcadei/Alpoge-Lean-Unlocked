import P.MRingComplexityFiltration_M25505
import P.ExistsUniformAdjointResidualBound_M70619
import P.AevalPreservesCongruence_M95820
import P.ExistsExponentialCountingParameters_M64142
import P.RationalAndLocalMatrixData_M24257

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.cross_ratios_in_subfield
open Matrix Filter Topology finite_scale_index.L finite_scale_index.fib_100
open SiegelGeometry (HomogeneousEliminationData)
variable {n m k : ℕ} {L : IntegralLieBracket n}

section
variable {R S : Type} [CommRing R] [CommRing S]
theorem map_matrix_ad (f : R →+* S) (x : complex_coordinate_condition n R) : (ad L R x).map f = ad L S (f ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem map_matrix_mul_vec_1 (f : R →+* S) (A : InvolutionPreservingRepresentation m n R) (x : complex_coordinate_condition n R) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) := funext (f.map_mulVec A x)
theorem lie_automorphism_of_intertwines_int {g : transform_compatible n R} (h : ∀ a : complex_coordinate_condition n ℤ, g * ad L R (Int.castRingHom R ∘ a) = ad L R (g *ᵥ (Int.castRingHom R ∘ a)) * g) : SurjectiveParabolicLieEndomorphism L g :=
  LinearMap.congr_fun (f := (LinearMap.mulLeft R g).comp (matrix_to_derivation_polynomial L R)) (g := (LinearMap.mulRight R g).comp ((matrix_to_derivation_polynomial L R).comp g.mulVecLin))
    ((Pi.basisFun R _).ext fun i => by
      rw [Pi.basisFun_apply, show (Pi.single i 1 : complex_coordinate_condition n R) = Int.castRingHom R ∘ Pi.single i 1 from funext fun j => by
        simp [Pi.single_apply]]
      exact h _)
theorem map_ad_intertwining (f : R →+* S) {g : transform_compatible n R} (h : SurjectiveParabolicLieEndomorphism L g) : SurjectiveParabolicLieEndomorphism L (g.map f) := lie_automorphism_of_intertwines_int fun a => by
  have := congrArg (·.map f) (h (Int.castRingHom R ∘ a))
  simp only [Matrix.map_mul, map_matrix_ad, map_matrix_mul_vec_1] at this
  rwa [show f ∘ Int.castRingHom R ∘ a = Int.castRingHom S ∘ a from funext fun _ => map_intCast f _] at this
theorem bounded_ratio_multiplier_of_joint_hypotheses (f : R →+* S) (i : Function.Injective f) {g : transform_compatible n R} (h : SurjectiveParabolicLieEndomorphism L (g.map f)) : SurjectiveParabolicLieEndomorphism L g := fun x =>
  Matrix.map_injective i (by simpa only [Matrix.map_mul, map_matrix_ad, map_matrix_mul_vec_1] using h (f ∘ x))
end

theorem coordinate_map_mul_vec (A : InvolutionPreservingRepresentation m n ℤ) (B : InvolutionPreservingRepresentation n k ℤ) : pairing_condition_of_abs_det_le (A * B) = pairing_condition_of_abs_det_le A * pairing_condition_of_abs_det_le B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_transform_mul_1 (A : InvolutionPreservingRepresentation m n ℚ) (B : InvolutionPreservingRepresentation n k ℚ) : exists_positive_trace_ratio (A * B) = exists_positive_trace_ratio A * exists_positive_trace_ratio B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem abs_val_eq_one_of_valuation_eq_one {α : transform_compatible n ℚ} (h : α.rank = n) : IsUnit α.det := (isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1
  (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun ℚ).symm))))
theorem integer_bound_of_canonical_heights (lv : F.CanonicalHeights_1) : prime_polynomial_condition_25 := fun D => by
  refine ⟨fun g ⟨⟨w, e⟩, a⟩ y u v => ?_, fun γ g y u e => congrArg Subtype.val (analytic_on_complex_ball.P.exists_embedding_transcendental_image lv dvd_rfl u ⟨γ, g⟩ e)⟩
  have d := congrArg det (SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration a (e ▸ w.mul_inv))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (killing_det_ne_zero D.mem), ← Int.cast_det] at d
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det g).2 (IsUnit.of_mul_eq_one _ (by exact_mod_cast d))
  have z := bounded_ratio_multiplier_of_joint_hypotheses (Int.castRingHom ℚ) Int.cast_injective a
  have k : ∀ γ : matrix_transformation_group D.n, SurjectiveParabolicLieEndomorphism D.L γ.1 → ∀ y ∈ D.X, arithmeticAction_1 γ y ∈ D.X → arithmeticAction_1 γ '' D.X ⊆ D.X := fun γ a y u v =>
    ((isPreconnected_connectedComponentIn.image _ (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨y, u, rfl⟩ (Set.forall_mem_image.2 fun _ t => (map_ad_intertwining (Int.castRingHom ℝ) a).homogeneous_system_of_integral_extension (lift_mul_inv_and_inv_mul γ).1
        (connectedComponentIn_subset _ _ t))).trans (connectedComponentIn_eq v).ge
  replace v : arithmeticAction_1 γ y ∈ D.X := local_approximation_bound.action_matrix_mul_vec γ ▸ v
  exact ⟨γ, RationalBoxApproximation.mem_unit_bound_of_transformation lv ⟨z, (k γ z y u v).antisymm fun x t => ⟨_, k γ⁻¹ (z.exi_104 γ.mul_inv) _ v ((inverse_action_action γ y).symm ▸ u) ⟨x, t, rfl⟩,
    inverse_action_action γ⁻¹ x⟩⟩, rfl⟩

variable {ℓ : ℕ} [p : Fact ℓ.Prime] {a b : ℤ} {g g' : InvolutionPreservingRepresentation m n ℚ_[ℓ]}
abbrev homogeneous_frobenius_lift (ℓ : ℕ) [Fact ℓ.Prime] (A : InvolutionPreservingRepresentation m n ℤ) : InvolutionPreservingRepresentation m n ℚ_[ℓ] := A.map (Int.castRingHom ℚ_[ℓ])
theorem exists_quartic_decomposition : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 p.out.one_lt
theorem derivation_finset_prod (j : ℕ) : 0 < ℓ ^ j := pow_pos p.out.pos j
theorem Isr_100.mono (h : Isr_100 ℓ a g) (l : b ≤ a) : Isr_100 ℓ b g := fun i k => (h i k).trans (zpow_le_zpow_right₀ exists_quartic_decomposition.le (neg_le_neg l))
theorem Isr_100.add (h : Isr_100 ℓ a g) (h' : Isr_100 ℓ a g') : Isr_100 ℓ a (g + g') := fun i k =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i k) (h' i k))
theorem Isr_100.exi_106 (h : Isr_100 ℓ a g) : Isr_100 ℓ a (-g) := fun i k => (norm_neg _).trans_le (h i k)
theorem Isr_100.pol_100 {ι : Type} {s : Finset ι} {f : ι → InvolutionPreservingRepresentation m n ℚ_[ℓ]} (h : ∀ x ∈ s, Isr_100 ℓ a (f x)) : Isr_100 ℓ a (∑ x ∈ s, f x) :=
  Finset.sum_induction f _ (fun _ _ => Isr_100.add) (fun _ _ => norm_zero.trans_le (by positivity)) h
theorem Isr_100.mul {w : InvolutionPreservingRepresentation n k ℚ_[ℓ]} (h : Isr_100 ℓ a g) (h' : Isr_100 ℓ b w) : Isr_100 ℓ (a + b) (g * w) := fun i k => by
  rw [mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul, neg_add, zpow_add₀ (one_pos.trans exists_quartic_decomposition).ne']
  exact mul_le_mul (h i j) (h' j k) (norm_nonneg _) (by positivity)
theorem Isr_100.smul (h : Isr_100 ℓ a g) (b : ℤ) : Isr_100 ℓ (b + a) ((ℓ : ℚ_[ℓ]) ^ b • g) := fun i k => by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Padic.norm_p_zpow, neg_add, zpow_add₀ (one_pos.trans exists_quartic_decomposition).ne']
  exact mul_le_mul_of_nonneg_left (h i k) (by positivity)
theorem frobenius_lift_relative_derivation (A : InvolutionPreservingRepresentation m n ℤ) : Isr_100 ℓ 0 (homogeneous_frobenius_lift ℓ A) := fun i k => (Padic.norm_int_le_one _).trans_eq (by simp)
theorem integer_matrix_entry_relative_derivation {A B : InvolutionPreservingRepresentation m n ℤ} {j : ℕ} : ConjugatePeriodLattice (ℓ ^ j) A B ↔ Isr_100 ℓ j (homogeneous_frobenius_lift ℓ A - homogeneous_frobenius_lift ℓ B) := forall₂_congr fun i k => by
  rw [Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd, Matrix.sub_apply, Int.cast_sub]
  rfl
theorem Isr_100.exi_110 {c : ℤ} {g : InvolutionPreservingRepresentation m n ℚ_[ℓ]} (h : Isr_100 ℓ c g) (x : complex_coordinate_condition n ℚ_[ℓ]) : ‖g *ᵥ x‖ ≤ (ℓ : ℝ) ^ (-c) * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
      (norm_mul _ _).trans_le (mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) (by positivity))
theorem frobenius_lift_eq_scaled_map {A : InvolutionPreservingRepresentation m n ℤ} {α : InvolutionPreservingRepresentation m n ℚ} {e : ℕ} (h : pairing_condition_of_abs_det_le A = (ℓ ^ e : ℚ) • α) :
    homogeneous_frobenius_lift ℓ A = (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α.map (Rat.castHom ℚ_[ℓ]) := Matrix.ext fun i j => by
  simpa using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun₂ h i j)
theorem exists_iterate_stable_prime_subset : Tendsto (fun j : ℕ => (ℓ : ℝ) ^ (-(j : ℤ))) atTop (𝓝 0) := by
  simp only [_root_.zpow_neg, zpow_natCast]
  exact (tendsto_pow_atTop_atTop_of_one_lt (exists_quartic_decomposition (ℓ := ℓ))).inv_tendsto_atTop
theorem relative_derivations_tendsto_zero {x : ℕ → InvolutionPreservingRepresentation m n ℚ_[ℓ]} (h : ∀ j : ℕ, Isr_100 ℓ j (x j)) : Tendsto x atTop (𝓝 0) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => squeeze_zero_norm (fun j => h j i k) exists_iterate_stable_prime_subset
theorem exists_four_smul_of_congruence (g : InvolutionPreservingRepresentation m n ℚ_[ℓ]) : ∀ᶠ c : ℕ in atTop, Isr_100 ℓ (-c) g := eventually_all.2 fun i => eventually_all.2 fun k => by
  simpa only [neg_neg, zpow_natCast] using (tendsto_pow_atTop_atTop_of_one_lt (exists_quartic_decomposition (ℓ := ℓ))).eventually_ge_atTop ‖g i k‖
variable {u u' : ℕ → transform_compatible n ℤ} {h h' : transform_compatible n ℚ_[ℓ]}
theorem frobenius_difference_derivation (t : TwoPointTestFunction ℓ u h) (j : ℕ) : Isr_100 ℓ j (h - homogeneous_frobenius_lift ℓ (u (ℓ ^ j))) := t j
theorem tendsto_frobenius_lift (t : TwoPointTestFunction ℓ u h) : Tendsto (fun j => homogeneous_frobenius_lift ℓ (u (ℓ ^ j))) atTop (𝓝 h) := by
  simpa using (relative_derivations_tendsto_zero (frobenius_difference_derivation t)).const_sub h
theorem tendsto_prime_power_subsequence (c : representation_sequence_condition u) : ∃! h, TwoPointTestFunction ℓ u h := by
  have d : ∀ j j' : ℕ, j ≤ j' → Isr_100 ℓ j (homogeneous_frobenius_lift ℓ (u (ℓ ^ j')) - homogeneous_frobenius_lift ℓ (u (ℓ ^ j))) := fun j j' l =>
    integer_matrix_entry_relative_derivation.1 (is_symm_congr (c _ _ (derivation_finset_prod j') (pow_dvd_pow ℓ l)))
  choose h t using fun i k => cauchySeq_tendsto_of_complete (u := fun j => (u (ℓ ^ j) i k : ℚ_[ℓ])) (cauchySeq_of_le_tendsto_0' _
    (fun j j' l => (dist_eq_norm' _ _).trans_le (d j j' l i k)) exists_iterate_stable_prime_subset)
  exact existsUnique_of_exists_of_unique ⟨of h, fun j i k => le_of_tendsto ((t i k).sub_const _).norm
    ((eventually_ge_atTop j).mono fun j' l => d j j' l i k)⟩ fun _ _ a b => tendsto_nhds_unique (tendsto_frobenius_lift a) (tendsto_frobenius_lift b)
theorem frobenius_lift_one : homogeneous_frobenius_lift ℓ (1 : transform_compatible n ℤ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem relative_derivation_of_two_point_test (t : TwoPointTestFunction ℓ u h) : Isr_100 ℓ 0 h := by
  have := (frobenius_difference_derivation t 0).add (frobenius_lift_relative_derivation (u (ℓ ^ 0)))
  rwa [sub_add_cancel] at this
theorem relative_derivation_of_sub_one (t : TwoPointTestFunction ℓ u h) {j : ℕ} (c : ConjugatePeriodLattice (ℓ ^ j) (u (ℓ ^ j)) 1) : Isr_100 ℓ j (h - 1) := by
  have := (frobenius_difference_derivation t j).add (integer_matrix_entry_relative_derivation.1 c)
  rwa [sub_add_sub_cancel, frobenius_lift_one] at this
theorem two_point_test_function_mul (t : TwoPointTestFunction ℓ u h) (t' : TwoPointTestFunction ℓ u' h') : TwoPointTestFunction ℓ (fun N => u' N * u N) (h' * h) := fun j => by
  have := (((frobenius_difference_derivation t' j).mul (relative_derivation_of_two_point_test t)).mono (add_zero _).ge).add (((frobenius_lift_relative_derivation (u' (ℓ ^ j))).mul (frobenius_difference_derivation t j)).mono (zero_add _).ge)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel, ← Matrix.map_mul] at this
  exact this
theorem padic_limit_eq_of_congruent {v : ℕ → transform_compatible m ℤ} {w : transform_compatible m ℚ_[ℓ]} {A B : InvolutionPreservingRepresentation m n ℤ} (t : TwoPointTestFunction ℓ u h) (t' : TwoPointTestFunction ℓ v w)
    (c : ∀ N, 0 < N → ConjugatePeriodLattice N (v N * A) (B * u N)) : w * homogeneous_frobenius_lift ℓ A = homogeneous_frobenius_lift ℓ B * h := sub_eq_zero.1 (tendsto_nhds_unique
  (((Continuous.tendsto (f := fun q : transform_compatible m ℚ_[ℓ] × transform_compatible n ℚ_[ℓ] => q.1 * homogeneous_frobenius_lift ℓ A - homogeneous_frobenius_lift ℓ B * q.2) (by fun_prop) (w, h)).comp
    ((tendsto_frobenius_lift t').prodMk_nhds (tendsto_frobenius_lift t)))) (relative_derivations_tendsto_zero fun j => by
      have := integer_matrix_entry_relative_derivation.1 (c _ (derivation_finset_prod (ℓ := ℓ) j))
      simp only [Matrix.map_mul] at this
      exact this))
theorem two_point_test_of_period_lattices (c : ∀ N, 0 < N → ConjugatePeriodLattice N (u N) 1) : TwoPointTestFunction ℓ u 1 := fun j => by
  have := integer_matrix_entry_relative_derivation.1 (is_symm_congr (c _ (derivation_finset_prod (ℓ := ℓ) j)))
  rw [frobenius_lift_one] at this
  exact this

theorem homogeneous_elimination_of_fixed_field {ι : Type} {x : ι → ℂ} (x0 : x ≠ 0) {σ : ℂ ≃+* ℂ} (f : ∀ i j, σ (x i / x j) = x i / x j) : HomogeneousEliminationData x fun i => σ (x i) := by
  obtain ⟨j, (a : x j ≠ 0)⟩ := Function.ne_iff.1 x0
  have b := (map_ne_zero σ).2 a
  exact ⟨σ (x j) / x j, div_ne_zero b a, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← f, map_div₀, div_mul_cancel₀ _ b]⟩
theorem rel_index_bound_and_finite_cover (lv : F.CanonicalHeights_1) (first_factor_relation_of_product : polynomial_family_property_1) (S : DerivationEmbeddingInvariance) : even_theta_relations_condition_5 S := fun D ℓ _ y m => by
  classical
  generalize S.C D = C
  have co : ∀ {σ u}, C.GaloisLevelCompatibility σ y y u → representation_sequence_condition u := fun t => (C.wf _ _ _ _ t).2.2.2.1
  refine ⟨fun σ u t => ⟨tendsto_prime_power_subsequence (co t), fun u' t' N q => ?_⟩, fun M q => ?_, fun s => ⟨⟨⟨C.lie_representation_of_adjoint_generation ℓ s y, ?_⟩, .refl ℂ, fun _ => 1, fun _ _ => rfl,
    (C.one y m _ _).2 ⟨1, one_mem _, (local_approximation_bound.one_matrix_action y).symm, fun _ _ => conjugate_period_lattice_refl⟩, two_point_test_of_period_lattices fun _ _ => conjugate_period_lattice_refl⟩, rfl, ?_⟩⟩
  · obtain ⟨w, a, b⟩ := C.inv _ _ _ _ t
    obtain ⟨γ, c, d, e⟩ := (C.one y m _ _).1 (σ.symm_trans_self ▸ C.mul _ _ _ _ _ _ _ a t')
    obtain rfl := (integer_bound_of_canonical_heights lv D).2 γ c y m d.symm
    have t1 := conjugate_period_lattice_mul (e N q) (conjugate_period_lattice_refl (A := u N))
    have t2 := conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := u' N)) (b N q)
    simp only [Units.val_one, one_mul, mul_one, mul_assoc] at t1 t2
    exact conjugate_period_lattice_trans (is_symm_congr t1) t2
  · have q' : 0 < 3 * M := by omega
    have B := (C.base _ q' (dvd_mul_right 3 M)).1
    refine ⟨insert (C.ζ (3 * M)) (Finset.univ.image fun p : _ × _ => C.θ (3 * M) y p.1 / C.θ (3 * M) y p.2), fun σ f => ?_⟩
    obtain ⟨a, b⟩ := C.ex _ σ q' (dvd_mul_right 3 M) (f _ (Finset.mem_insert_self _ _))
    obtain ⟨y', u, c, d⟩ := a y m
    obtain ⟨γ, i, rfl⟩ := (B.sep y m y' (b _ _ _ c d).2.1).1 (WeightedAutomorphyFactor.div_eq_of_homogeneous_elimination_1 (homogeneous_elimination_of_fixed_field (B.model.ne y m) fun i j =>
      f _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))) (b _ _ _ c d).2.2)
    have e := ((local_matrix_mul_vec_mem D (graded_matrix_ring C) _ _ _ _ c).2.2.1 _ (inv_mem (generated_le_of_subset (dvd_mul_right 3 M) i))).1
    rw [inverse_action_action] at e
    exact ⟨_, e, conjugate_period_lattice_trans (co e _ _ q' (dvd_mul_left M 3)) (conjugate_period_lattice_of_dvd_1 (dvd_mul_left M 3)
      (by simpa using conjugate_period_lattice_mul (((lv D _).1 _).1 (inv_mem i)).2 d))⟩
  · rintro _ _ ⟨σ, u, a, b, c⟩ ⟨σ', u', a', b', c'⟩
    exact ⟨_, _, fun z i => (congrArg σ (a' z i)).trans (a z i), C.mul _ _ _ _ _ _ _ b' b, two_point_test_function_mul c' c⟩
  · rintro g ⟨σ, u, a, b, c⟩
    obtain ⟨w, d, e⟩ := C.inv _ _ _ _ b
    obtain ⟨g', f, -⟩ := tendsto_prime_power_subsequence (ℓ := ℓ) (co d)
    have o := (tendsto_prime_power_subsequence ((co d).mul (co b))).unique (two_point_test_function_mul c f) (two_point_test_of_period_lattices e)
    refine ⟨⟨IsUnit.of_mul_eq_one_right _ o, lie_automorphism_of_intertwines_int fun x => sub_eq_zero.1 (tendsto_nhds_unique ((Continuous.tendsto
      (f := fun q : transform_compatible D.n ℚ_[ℓ] => q * ad D.L _ (Int.castRingHom _ ∘ x) - ad D.L _ (q *ᵥ (Int.castRingHom _ ∘ x)) * q)
        (by unfold ad; fun_prop) g).comp (tendsto_frobenius_lift c)) (relative_derivations_tendsto_zero fun j => by
          have := integer_matrix_entry_relative_derivation.1 ((C.wf _ _ _ _ b).2.2.2.2 _ (derivation_finset_prod (ℓ := ℓ) j) x).1
          simp only [Matrix.map_mul, map_matrix_ad, map_matrix_mul_vec_1] at this
          exact this))⟩, relative_derivation_of_two_point_test c,
      ⟨g', ⟨_, _, fun z i => σ.symm_apply_eq.2 (a z i).symm, d, f⟩, o⟩, fun x i => ?_⟩
    obtain ⟨r, A, -, tendsto_inv_pow_at_top_zero, j, -⟩ := exists_common_denominator_pair x x
    have := padic_limit_eq_of_congruent (A := replicateCol (Fin 1) A) (B := replicateCol (Fin 1) A) (two_point_test_of_period_lattices (u := fun _ => 1) fun _ _ => conjugate_period_lattice_refl) c fun N q k _ => by
      rw [Matrix.mul_one]
      refine first_factor_relation_of_product D C σ y u b A ?_ N k q
      rw [j, show cartier_operator_of_perfect_field ((r : ℚ) • x) = (r : ℝ) • cartier_operator_of_perfect_field x from funext fun _ => by simp [cartier_operator_of_perfect_field], mulVec_smul, show _ *ᵥ cartier_operator_of_perfect_field x = 0 from i, smul_zero]
    have z : (r : ℚ_[ℓ]) • (fun i => (x i : ℚ_[ℓ])) = fun i => (A i : ℚ_[ℓ]) := funext fun k => by
      simpa [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero] using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun j k).symm
    refine smul_right_injective _ (Nat.cast_ne_zero.2 tendsto_inv_pow_at_top_zero.ne' : (r : ℚ_[ℓ]) ≠ 0) ?_
    simp only [← mulVec_smul, z]
    rw [Matrix.mul_one] at this
    exact funext fun k => congrFun₂ this k 0

end finite_scale_index.cross_ratios_in_subfield
