import P.FiniteRelationWitnesses_M03304
import P.DefinableFormulaBlockMatrixData_M25579
import P.ExistsUniformAdjointResidualBound_M70619
import P.MatrixReductionOfAuxiliaryBounds_M17970

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.weight_submonoid.E
open Matrix finite_scale_index.IsHypersurfacePresentation finite_scale_index.H finite_scale_index.fib_100 finite_scale_index.Z.Ari_100
open finite_scale_index.L (lift_mul_eq_lift_add matrix_lift_one lift_mul_inv_and_inv_mul)

theorem bounded_generated_family_transfer {M P A : Type} [Monoid M] [Group P] [Finite P] [Monoid A] (π : M →* P) (ρ : M →* A) (k : ∀ u, π u = 1 → ρ u = 1) :
    ∃ (G : Subgroup P) (red : G →* A), (∀ g ∈ G, ∃ u, π u = g) ∧ ∀ u, ∃ g : G, g.1 = π u ∧ red g = ρ u := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.card_pos (α := P)).ne'
  have p : ∀ u, π (u ^ e) = (π u)⁻¹ := fun u => eq_inv_of_mul_eq_one_left (by rw [map_pow, ← pow_succ, ← he, pow_card_eq_one'])
  have w : ∀ u v, π u = π v → ρ u = ρ v := fun u v h => by
    rw [← mul_one (ρ u), ← k (u ^ e * v) (by rw [map_mul, p, h, inv_mul_cancel]), ← map_mul, ← mul_assoc, map_mul,
      k (u * u ^ e) (by rw [map_mul, p, mul_inv_cancel]), one_mul]
  let G : Subgroup P := ⟨MonoidHom.mrange π, fun ⟨u, h⟩ => ⟨u ^ e, h ▸ p u⟩⟩
  choose s hs using fun g : G => show ∃ u, π u = g from g.2
  exact ⟨G, ⟨⟨fun g => ρ (s g), k _ (hs 1)⟩, fun a b => (w _ _ (by rw [map_mul, hs, hs, hs]; rfl)).trans (map_mul ρ _ _)⟩,
    fun _ => id, fun u => ⟨⟨_, u, rfl⟩, rfl, w _ _ (hs _)⟩⟩

variable {D : IsHypersurfacePresentation} {q N : ℕ} {α β α' β' : transform_compatible D.n ℚ} {w w' s s' v A B : transform_compatible D.n ℤ} {δ : matrix_transformation_group D.n}
abbrev matrix_map_mul_1 (n q : ℕ) : transform_compatible n ℤ →+* transform_compatible n (ZMod q) := (Int.castRingHom (ZMod q)).mapMatrix
variable (q) in
def PairedRepresentationBounds (s : transform_compatible D.n ℤ) : Prop := ConjugatePeriodLattice 3 s 1 ∧ IsUnit (matrix_map_mul_1 _ q s)
variable (q) in
def frame_kernel_comparison (w : transform_compatible D.n ℤ) (α β : transform_compatible D.n ℚ) : Prop := ∃ s, PairedRepresentationBounds q s ∧ β * finite_type_countable_fibre_relations _ w = finite_type_countable_fibre_relations _ s * α
theorem PairedRepresentationBounds.mul (h : PairedRepresentationBounds q s) (h' : PairedRepresentationBounds q s') : PairedRepresentationBounds q (s * s') :=
  ⟨by simpa only [mul_one] using conjugate_period_lattice_mul h.1 h'.1, map_mul (matrix_map_mul_1 _ q) s s' ▸ h.2.mul h'.2⟩
theorem paired_bounds_of_level_mem (h : δ ∈ D.norm_kronecker_eq_mul 3) : PairedRepresentationBounds q δ.1 := ⟨exists_entry_sub_one_eq_mul h, δ.isUnit.map _⟩
theorem eventually_distance_bound_of_rationality (h : IsUnit (matrix_map_mul_1 _ q s)) : IsCoprime s.det q := ((ZMod.coe_int_isUnit_iff_isCoprime _ q).1
  ((Int.castRingHom (ZMod q)).map_det s ▸ (isUnit_iff_isUnit_det _).1 h :)).symm
theorem frame_kernel_comparison.tendsto_of_flat_valuation_transfer : frame_kernel_comparison q 1 α α := ⟨_, paired_bounds_of_level_mem (one_mem _), by simp⟩
theorem frame_kernel_comparison.mul (h : frame_kernel_comparison q w' β β') (h' : frame_kernel_comparison q w α β) : frame_kernel_comparison q (w' * w) α β' :=
  let ⟨_, a, e⟩ := h
  let ⟨_, b, f⟩ := h'
  ⟨_, a.mul b, by rw [map_mul, map_mul, ← mul_assoc, e, mul_assoc, f, mul_assoc]⟩
theorem frame_kernel_comparison.left (h : frame_kernel_comparison q w α β) (a : δ ∈ D.norm_kronecker_eq_mul 3) : frame_kernel_comparison q w α (inv_height_bound_iff_mul_mem δ * β) :=
  one_mul w ▸ frame_kernel_comparison.mul ⟨_, paired_bounds_of_level_mem a, by rw [map_one, mul_one]; rfl⟩ h
theorem exists_uniform_adjoint_residual_bound (h : DomainScaleBound D q α) : α⁻¹ * α = 1 := nonsing_inv_mul _ (is_unit_det_of_ordered_family_iso h.1.1)

theorem sta_101 (h : DomainScaleBound D q α) (h' : DomainScaleBound D q β) (a : PairedRepresentationBounds q s) (b : PairedRepresentationBounds q s')
    (e : β * α⁻¹ * finite_type_countable_fibre_relations _ s = finite_type_countable_fibre_relations _ s' ∨ finite_type_countable_fibre_relations _ s * (β * α⁻¹) = finite_type_countable_fibre_relations _ s') : ∃ δ ∈ D.norm_kronecker_eq_mul 3, β = inv_height_bound_iff_mul_mem δ * α := by
  obtain ⟨x, y, k⟩ := (eventually_distance_bound_of_rationality a.2).mul_right (eventually_distance_bound_of_rationality a.2)
  have i := mul_mem (smul_mem_of_den_dvd h'.1.2) (smul_mem_of_den_dvd h.2.1.2)
  have j : s.det • (β * α⁻¹) ∈ matrix_degree_condition_1 _ := e.elim (fun e => ⟨s' * s.adjugate, by
    rw [map_mul, ← e, mul_assoc _ (finite_type_countable_fibre_relations _ s), ← map_mul, mul_adjugate, map_zsmul, map_one, mul_smul_comm, mul_one]⟩)
    fun e => ⟨s.adjugate * s', by
      rw [map_mul, ← e, ← mul_assoc, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mul_assoc, one_mul]⟩
  rw [smul_mul_smul_comm, ← natCast_zsmul, Nat.cast_mul] at i
  obtain ⟨d, hd⟩ := add_mem (zsmul_mem j x) (zsmul_mem i y)
  rw [smul_smul, smul_smul, ← add_smul, k, one_smul] at hd
  rw [← hd, ← map_mul, ← map_mul] at e
  obtain ⟨S, c, f⟩ := congruent_one_of_intertwining (conjugate_period_lattice_trans (A := d) (e.elim (fun e => matrix_transfer_injective e ▸ by
    simpa only [mul_one] using conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := d)) (is_symm_congr a.1)) fun e => matrix_transfer_injective e ▸ by
      simpa only [one_mul] using conjugate_period_lattice_mul (is_symm_congr a.1) (conjugate_period_lattice_refl (A := d))) b.1)
  obtain ⟨δ, g, e⟩ := exists_witness_of_equiv_pullbacks (ordered_family_iso_mul_1 h'.1.1 h.2.1.1) c (hd.symm.trans f)
  exact ⟨δ, g, by rw [e, mul_assoc, exists_uniform_adjoint_residual_bound h, mul_one]⟩
theorem frame_kernel_comparison.exists_level_three_translate (r : frame_kernel_comparison q w α β) (r' : frame_kernel_comparison q w α' β) (h : DomainScaleBound D q α) (h' : DomainScaleBound D q α') : ∃ δ ∈ D.norm_kronecker_eq_mul 3, α' = inv_height_bound_iff_mul_mem δ * α :=
  let ⟨_, a, e⟩ := r
  let ⟨_, b, f⟩ := r'
  sta_101 h h' b a (.inr (by rw [← mul_assoc, ← f, e, mul_assoc, mul_eq_one_comm.1 (exists_uniform_adjoint_residual_bound h), mul_one]))
variable (q0 : 0 < q)
include q0
theorem lift (h : DomainScaleBound D q α) (a : finite_type_countable_fibre_relations _ A = q • α) (b : finite_type_countable_fibre_relations _ B = q • β) (g : PairedRepresentationBounds q v) (c : ConjugatePeriodLattice (3 * q ^ 3) (B * w) (v * A)) :
    frame_kernel_comparison q w α β := by
  obtain ⟨_, ⟨t, rfl⟩, e⟩ := substitution_sub_one_radius.1 c
  obtain ⟨A', a'⟩ := smul_mem_of_den_dvd h.2.1.2
  have k : ConjugatePeriodLattice (3 * q) (v + (3 * q) • (t * A')) v := substitution_sub_one_radius.2 ⟨_, ⟨t * A', rfl⟩, by rw [map_add, map_nsmul]⟩
  refine ⟨_, ⟨conjugate_period_lattice_trans (conjugate_period_lattice_of_dvd_1 (dvd_mul_right 3 q) k) g.1, (congrArg IsUnit (local_conjugacy_of_period_lattice.1 (conjugate_period_lattice_of_dvd_1 (dvd_mul_left q 3) k))).mpr g.2⟩,
    eq_of_nsmul_eq_of_pos q0 ?_⟩
  rw [← smul_mul_assoc, ← b, ← map_mul, e]
  simp only [map_mul, a, map_add, map_nsmul, a', add_mul, smul_add, mul_smul_comm, smul_mul_assoc, mul_assoc (finite_type_countable_fibre_relations _ t), exists_uniform_adjoint_residual_bound h,
    mul_one, smul_smul]
  congr 2
  ring
theorem snd (r : frame_kernel_comparison q w α β) (r' : frame_kernel_comparison q w' α β') (c : ConjugatePeriodLattice (3 * q ^ 3) w w') (k : DomainScaleBound D q α) (h : DomainScaleBound D q β) (h' : DomainScaleBound D q β') :
    ∃ δ ∈ D.norm_kronecker_eq_mul 3, β' = inv_height_bound_iff_mul_mem δ * β := by
  obtain ⟨A, a⟩ := smul_mem_of_den_dvd k.1.2
  obtain ⟨B, b⟩ := smul_mem_of_den_dvd h'.1.2
  obtain ⟨s, g, e⟩ := r'
  have E : finite_type_countable_fibre_relations _ (B * w') = finite_type_countable_fibre_relations _ (s * A) := by rw [map_mul, map_mul, a, b, smul_mul_assoc, e, mul_smul_comm]
  obtain ⟨s', g', e'⟩ := lift q0 k a b g (matrix_transfer_injective E ▸ conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := B)) c :)
  obtain ⟨s, g, e⟩ := r
  refine sta_101 h h' g g' (.inl (((isUnit_iff_isUnit_det α).2 (is_unit_det_of_ordered_family_iso k.1.1)).mul_right_cancel ?_))
  rw [mul_assoc, ← e, ← e', mul_assoc, ← mul_assoc β⁻¹, exists_uniform_adjoint_residual_bound h, one_mul]
theorem elliptic_relation_descent {ι : Type} (f : ι → transform_compatible D.n ℤ) (h : ∀ a b, ConjugatePeriodLattice (3 * q ^ 3) (f a) (f b) → a = b) :
    Finite ι ∧ Nat.card ι ≤ (3 * q ^ 3) ^ D.n ^ 2 := by
  have : NeZero (3 * q ^ 3) := ⟨by positivity⟩
  have i : Function.Injective fun a => matrix_map_mul_1 _ (3 * q ^ 3) (f a) := fun a b e => h a b (local_conjugacy_of_period_lattice.2 e)
  exact ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans_eq (by
    rw [transform_compatible, Matrix, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, pow_two])⟩
theorem exists_theta_addition_numerator {𝒜 : Set (transform_compatible D.n ℚ)} (h : ∀ α ∈ 𝒜, DomainScaleBound D q α) : ∃ (k : ℕ) (a : Fin k → transform_compatible D.n ℚ), k ≤ (3 * q ^ 3) ^ D.n ^ 2 ∧
    (∀ ω, a ω ∈ 𝒜) ∧ (∀ ω ω', (∃ δ ∈ D.norm_kronecker_eq_mul 3, a ω' = inv_height_bound_iff_mul_mem δ * a ω) → ω = ω') ∧ ∀ β ∈ 𝒜, ∃ ω, ∃ δ ∈ D.norm_kronecker_eq_mul 3, a ω = inv_height_bound_iff_mul_mem δ * β := by
  let s : Setoid 𝒜 := ⟨fun α β => frame_kernel_comparison q 1 α.1 β.1, fun _ => .tendsto_of_flat_valuation_transfer, fun {α β} r =>
    let ⟨_, a, e⟩ := frame_kernel_comparison.exists_level_three_translate .tendsto_of_flat_valuation_transfer r (h _ β.2) (h _ α.2); e ▸ frame_kernel_comparison.tendsto_of_flat_valuation_transfer.left a, fun r r' => one_mul (1 : transform_compatible D.n ℤ) ▸ r'.mul r⟩
  choose A hA using fun α : 𝒜 => smul_mem_of_den_dvd (h _ α.2).1.2
  obtain ⟨f, l⟩ := elliptic_relation_descent q0 (fun ω : Quotient s => A ω.out) fun a b c => Quotient.out_equiv_out.1
    (lift q0 (h _ a.out.2) (hA _) (hA _) (paired_bounds_of_level_mem (one_mem _)) (by simpa using is_symm_congr c))
  let e := (Finite.equivFin (Quotient s)).symm
  exact ⟨_, fun ω => (e ω).out.1, l, fun ω => (e ω).out.2, fun ω ω' ⟨_, a, k⟩ => e.injective (Quotient.out_equiv_out.1
    ((congrArg (frame_kernel_comparison q 1 _) k).mpr (frame_kernel_comparison.tendsto_of_flat_valuation_transfer.left a))), fun β b => ⟨e.symm ⟦⟨β, b⟩⟧, frame_kernel_comparison.exists_level_three_translate .tendsto_of_flat_valuation_transfer (by
      simp only [Equiv.apply_symm_apply]; exact Quotient.mk_out (s := s) ⟨β, b⟩) (h β b) (h _ (e _).out.2)⟩⟩
omit q0

theorem factorial_cardinality_bound (weighted_monomial_mem : tagged_matrix_inverse_separation_condition) (c2 : F.card_common_zeros_le_of_not_dvd) : analytic_parameter_condition_3 := fun D q q0 => by
  classical
  obtain ⟨k, a, a1, a2, -, le_one_sub_inv_mul⟩ := exists_theta_addition_numerator q0 (𝒜 := {α | DomainScaleBound D q α}) fun _ => id
  obtain ⟨⟨U, -, u1, mem_subfield_of_algebraic_sequence⟩, -⟩ := weighted_monomial_mem D
  have m : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : D.analytic_sequence_of_auxiliary_hypotheses U D.y₀ = D.X := Set.ext fun y => and_iff_left_of_imp fun h => sub_mem (mem_subfield_of_algebraic_sequence y h).2.1 (mem_subfield_of_algebraic_sequence _ m).2.1
  refine ⟨Finset.univ.image a, Finset.card_image_le.trans ((Finset.card_fin k).trans_le a1), Finset.forall_mem_image.2
    fun ω _ => a2 ω, fun α h => ⟨?_, fun γ g => ⟨⟨ordered_family_iso_mul_1 h.1.1 (congruence_subgroup_decomposition g), denominator_dvd_of_integral_smul q0 ?_⟩, ⟨ordered_family_iso_inv (ordered_family_iso_mul_1 h.1.1 (congruence_subgroup_decomposition g)),
      denominator_dvd_of_integral_smul q0 ?_⟩, fun z k => ?_⟩⟩⟩
  · obtain ⟨ω, δ, b, e⟩ := le_one_sub_inv_mul α h
    exact ⟨_, Finset.mem_image_of_mem a (Finset.mem_univ ω), δ⁻¹, inv_mem b, by
      rw [e, ← mul_assoc, inv_height_bound_iff_mul_mem, inv_height_bound_iff_mul_mem, (lift_mul_inv_and_inv_mul δ).2, one_mul]⟩
  · exact smul_mul_assoc q α _ ▸ mul_mem (smul_mem_of_den_dvd h.1.2) ⟨_, rfl⟩
  · rw [Matrix.mul_inv_rev, ← mul_smul_comm, inv_eq_right_inv (A := inv_height_bound_iff_mul_mem γ) (lift_mul_inv_and_inv_mul γ).1]
    exact mul_mem ⟨_, rfl⟩ (smul_mem_of_den_dvd h.2.1.2)
  rw [← mulVec_mulVec, (c2 D U _ γ g (mem_subfield_of_algebraic_sequence _ m).1 (e.symm ▸ (analytic_derivative_condition_6.algebraic_adjoin_of_dimension_gap g).2)).2 z ((u1 z).2 k), h.2.2 z k]

theorem level_correspondence_compatibility_1 : multivariate_polynomial_valuation_condition := fun D C σ x x' u y y' v α β q m m' l i h => by
  obtain ⟨u', w, -⟩ := (local_matrix_mul_vec_mem D (graded_matrix_ring C) σ x x' u m).1
  obtain ⟨v', w', -⟩ := (local_matrix_mul_vec_mem D (graded_matrix_ring C) σ y y' v m').1
  rw [scaled_compatibility_iff_intertwines w.c w'.c] at l
  have z : ∀ {u v' : ℕ → transform_compatible D.n ℤ} {α β}, representation_sequence_condition u → representation_sequence_condition v' → rational_matrix_bound_base u * map_mod_principal α * rational_matrix_bound_base v' = map_mod_principal β → (∀ i j, (α i j).den ∣ q) →
      ∀ i j, (β i j).den ∣ q := fun {u v' α β} c c' e d => q.eq_zero_or_pos.elim (fun k _ _ => k ▸ dvd_zero _) fun q0 => by
    obtain ⟨A, a⟩ := smul_mem_of_den_dvd d
    exact denominator_dvd_of_integral_smul q0 ((exists_integral_matrix_lift ((c.mul (.const A)).mul c') (by
      rw [surjective_intertwiner_comp_automorphism, surjective_intertwiner_comp_automorphism, parabolic_lie_automorphism_transform, show pairing_condition_of_abs_det_le A = _ from a, map_nsmul, map_nsmul, mul_smul_comm, smul_mul_assoc, e])).imp
        fun _ => Eq.symm)
  have f : ∀ {x x' u}, C.GaloisLevelCompatibility σ x x' u → ∀ a, (∀ x ∈ D.X, centralizes_rational_vector D x a) → rational_matrix_bound_base u *ᵥ skew_adjoint_of_hermitian_contraction a = skew_adjoint_of_hermitian_contraction a := fun m a k =>
    let ⟨d, A, _, p, e, _⟩ := exists_common_denominator_pair a a
    (mul_vec_skew_adjoint_eq (C.wf _ _ _ _ m).2.2.2.1).1 ⟨d, A, A, p, e, e, fun N p => ((C.wf _ _ _ _ m).2.2.2.2 N p A).2 fun x b => by
      rw [e, show cartier_operator_of_perfect_field ((d : ℚ) • a) = (d : ℝ) • cartier_operator_of_perfect_field a from funext fun i => by simp [cartier_operator_of_perfect_field], mulVec_smul, k x b, smul_zero]⟩
  refine ⟨⟨i, z w'.c w.symm.c (by rw [l, mul_assoc, w.i, mul_one]) h.1.2⟩, ⟨ordered_family_iso_inv i, z w.c w'.symm.c ?_ h.2.1.2⟩,
    fun a k => modulus_inj ?_⟩
  · rw [← one_mul (rational_matrix_bound_base u), ← map_rat_matrix_one, ← nonsing_inv_mul _ (is_unit_det_of_ordered_family_iso i), map_mod_principal_mul, mul_assoc (map_mod_principal β⁻¹), ← l, mul_assoc (map_mod_principal β⁻¹),
      mul_assoc (rational_matrix_bound_base v), ← map_mod_principal_mul, mul_eq_one_comm.1 (exists_uniform_adjoint_residual_bound h), map_rat_matrix_one, mul_one, mul_assoc, w'.i, mul_one]
  rw [← skew_adjoint_equivariant, ← f m a k, mulVec_mulVec, ← l, ← mulVec_mulVec, skew_adjoint_equivariant, h.2.2 a k, f m' a k, f m a k]

theorem scaled_pair_sum : coefficient_valuation_condition_3 := fun D C ζ l q j Y 𝒜 m b h => by
  obtain ⟨q0, lq, hY⟩ := h.exists_monic_division_degree_bound
  obtain ⟨k, a, a1, a2, a3, le_one_sub_inv_mul⟩ := exists_theta_addition_numerator q0 fun α i => (h.den α i).1
  have d := fun ω => (h.den _ (a2 ω)).1
  have is_compatible_lie_extension : 0 < 3 * q ^ 3 := by positivity
  have h_loc_7062 : q ∣ 3 * q ^ 3 := (dvd_pow_self q three_ne_zero).mul_left 3
  let M : Submonoid (transform_compatible D.n ℤ × Equiv.Perm (Fin k)) :=
    { carrier := {p | PairedRepresentationBounds q p.1 ∧ (∀ z, ConjugatePeriodLattice q (p.1 * ad D.L ℤ z) (ad D.L ℤ (p.1 *ᵥ z) * p.1) ∧
        ((∀ x ∈ D.X, centralizes_rational_vector D x (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z)) → ∀ i, (q : ℤ) ∣ (p.1 *ᵥ z - z) i)) ∧ ∀ ω, frame_kernel_comparison q p.1 (a ω) (a (p.2 ω))}
      one_mem' := ⟨paired_bounds_of_level_mem (one_mem _), fun z => ⟨by simpa using conjugate_period_lattice_refl, fun _ i => by simp⟩, fun _ => .tendsto_of_flat_valuation_transfer⟩
      mul_mem' := fun {p p'} r r' => ⟨r.1.mul r'.1, fun z => ⟨by
        have := conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := p.1)) (r'.2.1 z).1
        rw [← mul_assoc, ← mul_assoc] at this
        simpa only [mul_assoc, mulVec_mulVec, Prod.fst_mul] using conjugate_period_lattice_trans this (conjugate_period_lattice_mul (r.2.1 _).1 conjugate_period_lattice_refl), fun c i => by
        have := dvd_add (analytic_derivative_condition_6.dvd_mul_vec_of_dvd_entries_1 p.1 ((r'.2.1 z).2 c) i) ((r.2.1 z).2 c i)
        rwa [← Pi.add_apply, mulVec_sub, sub_add_sub_cancel, mulVec_mulVec] at this⟩, fun ω => (r.2.2 _).mul (r'.2.2 ω)⟩ }
  have g_of_lefschetz_and_symmetric_operators : ∀ {σ x x' u}, C.GaloisLevelCompatibility σ x x' u → PairedRepresentationBounds q (u (3 * q ^ 3)) := fun m =>
    let ⟨_, _, c⟩ := C.inv _ _ _ _ m
    ⟨conjugate_period_lattice_trans (is_symm_congr ((C.wf _ _ _ _ m).2.2.2.1 3 _ is_compatible_lie_extension (dvd_mul_right _ _))) (C.wf _ _ _ _ m).2.2.1, .of_mul_eq_one _
      ((map_mul (matrix_map_mul_1 _ q) _ _).symm.trans ((local_conjugacy_of_period_lattice.1 (conjugate_period_lattice_of_dvd_1 h_loc_7062 (reverse_mul_congruent_one (c _ is_compatible_lie_extension)))).trans (map_one (matrix_map_mul_1 _ q))))⟩
  obtain ⟨G, red, g1, g2⟩ := bounded_generated_family_transfer ((MonoidHom.snd _ _).comp M.subtype) (((matrix_map_mul_1 D.n l).toMonoidHom.comp (.fst _ _)).comp M.subtype)
    fun p e => (local_conjugacy_of_period_lattice.1 (h.core p.1.1 (eventually_distance_bound_of_rationality p.2.1.2) (fun z => (p.2.2.1 z).1) (fun z => (p.2.2.1 z).2) fun α i => by
      obtain ⟨ω, δ, c, f⟩ := le_one_sub_inv_mul α i
      obtain ⟨s, -, r⟩ := p.2.2.2 ω
      rw [show p.1.2 = 1 from e, Equiv.Perm.one_apply, f] at r
      refine ⟨δ⁻¹.1 * s * δ.1, show α * finite_type_countable_fibre_relations _ _ = finite_type_countable_fibre_relations _ _ * α from ?_⟩
      rw [map_mul, map_mul, mul_assoc, mul_assoc, ← show _ = finite_type_countable_fibre_relations _ s * (finite_type_countable_fibre_relations _ δ.1 * α) from r, ← mul_assoc, ← mul_assoc,
        show finite_type_countable_fibre_relations _ δ⁻¹.1 * inv_height_bound_iff_mul_mem δ = 1 from (lift_mul_inv_and_inv_mul δ).2, one_mul])).trans (map_one (matrix_map_mul_1 _ l))
  have paired_splitting_comparison : ∀ {w w'} {π π' : Equiv.Perm (Fin k)}, (w, π) ∈ M → (w', π') ∈ M → ConjugatePeriodLattice (3 * q ^ 3) w w' → π = π' := fun r r' c =>
    Equiv.ext fun ω => a3 _ _ (snd q0 (r.2.2 ω) (r'.2.2 ω) c (d _) (d _) (d _))
  have mk : ∀ {σ x x' u} (P : Fin k → Fin k → Prop), C.GaloisLevelCompatibility σ x x' u → (∀ ω, ∃ ω', frame_kernel_comparison q (u (3 * q ^ 3)) (a ω) (a ω') ∧ P ω ω') →
      ∃ g : G, (u (3 * q ^ 3), g.1) ∈ M ∧ red g = pow_100 l (u l) ∧ ∀ ω, P ω (g.1 ω) := fun {_ _ _ u} P m e => by
    choose f f1 f2 using e
    have r : (u (3 * q ^ 3), Equiv.ofBijective f (Finite.injective_iff_bijective.1 fun ω ω' e =>
        a3 _ _ ((f1 ω).exists_level_three_translate (e ▸ f1 ω') (d _) (d _)))) ∈ M := ⟨g_of_lefschetz_and_symmetric_operators m, fun z => ((C.wf _ _ _ _ m).2.2.2.2 _ is_compatible_lie_extension z).imp (conjugate_period_lattice_of_dvd_1 h_loc_7062)
      fun c k i => (Int.natCast_dvd_natCast.2 h_loc_7062).trans (c k i), f1⟩
    obtain ⟨g, e, e'⟩ := g2 ⟨_, r⟩
    exact ⟨g, e ▸ r, e'.trans (local_conjugacy_of_period_lattice.1 ((C.wf _ _ _ _ m).2.2.2.1 l _ is_compatible_lie_extension (lq.trans h_loc_7062))).symm, e ▸ f2⟩
  choose ι ist_101 ite_101 ite_102 using fun γ : D.norm_kronecker_eq_mul 3 => mk (fun ω ω' => ∃ δ ∈ D.norm_kronecker_eq_mul 3, a ω' * inv_height_bound_iff_mul_mem γ.1 = inv_height_bound_iff_mul_mem δ * a ω)
    ((graded_matrix_ring C).one' (mem_connectedComponentIn D.mem) γ.2) fun ω => by
      obtain ⟨ω', δ, c, e⟩ := le_one_sub_inv_mul _ (h.eventually_analytic_orbit_relation _ (a2 ω) _ (inv_mem γ.2)).1
      replace e : a ω' * inv_height_bound_iff_mul_mem γ.1 = inv_height_bound_iff_mul_mem δ * a ω := by
        rw [e, mul_assoc, mul_assoc, show inv_height_bound_iff_mul_mem γ.1⁻¹ * inv_height_bound_iff_mul_mem γ.1 = 1 from (lift_mul_inv_and_inv_mul γ.1).2, mul_one]
      exact ⟨ω', ⟨_, paired_bounds_of_level_mem c, e⟩, δ, c, e⟩
  choose t ht using fun g : G => g1 g g.2
  obtain ⟨p, p1, p2⟩ := h.small
  refine ⟨⟨k, j, G, red, .mk' ι fun γ δ => Subtype.ext (paired_splitting_comparison (ist_101 _) (M.mul_mem (ist_101 γ) (ist_101 δ)) conjugate_period_lattice_refl), fun x p => b (a p.2) p.1 x,
    ⟨a1.trans hY, (elliptic_relation_descent q0 (fun g => (t g).1.1) fun g g' c => Subtype.ext ((ht g).symm.trans ((paired_splitting_comparison (t g).2 (t g').2 c).trans
      (ht g')))).2.trans hY⟩, fun p => (h.den _ (a2 _)).2 _, ite_101, fun γ x c z ω i => ?_, fun σ x x' u c m => ?_,
    fun i => ⟨p, p1, fun x c z s => p2 _ (a2 _) i x c z _⟩, fun x c ω ω' e => a3 _ _ (h.sep _ (a2 _) _ (a2 _) x c e)⟩⟩
  · obtain ⟨δ, f, e⟩ := ite_102 γ ω
    have := ((h.eventually_analytic_orbit_relation _ (a2 ((ι γ).1 ω)) _ γ.2).2 z x c).2 i
    rwa [e, ((h.eventually_analytic_orbit_relation _ (a2 ω) δ f).2 z x c).1] at this
  refine (mk (fun ω ω' => ∀ i z, σ (b (a ω) z x / C.θ 3 x i ^ j) = b (a ω') z x' / C.θ 3 x' i ^ j) m fun ω => ?_).imp
    fun g r => ⟨r.2.1, fun i z ω => r.2.2 ω i z⟩
  obtain ⟨β, f, ⟨y, y', v, m', e⟩, r⟩ := h.exists_independent_descent σ x x' u c m _ (a2 ω)
  obtain ⟨ω', δ, f', e'⟩ := le_one_sub_inv_mul β f
  obtain ⟨A, hA⟩ := smul_mem_of_den_dvd (d ω).1.2
  obtain ⟨B, hB⟩ := smul_mem_of_den_dvd (h.den β f).1.1.2
  have c1 := (C.wf _ _ _ _ m).2.2.2.1
  have c2 := (C.wf _ _ _ _ m').2.2.2.1
  refine ⟨ω', e' ▸ (lift q0 (d ω) hA hB (g_of_lefschetz_and_symmetric_operators m') (is_symm_congr ((lattice_congruence_iff_reduction_eq c1 c2).2 ?_ _ is_compatible_lie_extension))).left f', fun i z => ?_⟩
  · rw [show pairing_condition_of_abs_det_le A = _ from hA, show pairing_condition_of_abs_det_le B = _ from hB, map_nsmul, map_nsmul, mul_smul_comm, smul_mul_assoc, (scaled_compatibility_iff_intertwines c1 c2).1 e]
  rw [r, e', ((h.eventually_analytic_orbit_relation β f δ f').2 z x' (C.wf _ _ _ _ m).2.1).1]

end finite_scale_index.weight_submonoid.E
