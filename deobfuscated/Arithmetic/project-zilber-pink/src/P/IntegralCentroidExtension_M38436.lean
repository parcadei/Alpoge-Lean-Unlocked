import P.FieldRangeLeOfRatiosGenerate_M49966
import P.IsTranscendenceBasisSumElim_M34773
import P.TendstoOfFlatValuationTransfer_M61722

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.lie_matrix_subgroup.LocalArithmetic
open Matrix finite_scale_index.L finite_scale_index.IsHypersurfacePresentation finite_scale_index.H finite_scale_index.lie_matrix_subgroup.Ab
open finite_scale_index.local_approximation_bound (derivation_residue_set_mono_1)
open ArithmeticMatrix (hypersurface_transform_relation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n l : ℕ} {D : IsHypersurfacePresentation} {G : Type} [Group G] {ρ : Bool → G →* D.norm_kronecker_eq_mul 3} {𝒯 : Set (Bool → complex_coordinate_condition D.n ℝ)} {Λ : Set (transform_compatible D.n ℤ)}
  {U V W : RootCorootAxioms D.n} {x y : complex_coordinate_condition D.n ℝ} {v w : transform_compatible D.n ℤ}

theorem smooth_bilinear_compact_bound {E : Type} [AddCommGroup E] [Module ℚ E] (B : complex_coordinate_condition n ℚ →ₗ[ℚ] complex_coordinate_condition n ℚ →ₗ[ℚ] E) (a M : transform_compatible n ℚ) :
    ∑ i, ∑ j, (a * M * aᵀ) i j • B (Pi.single i 1) (Pi.single j 1) = ∑ k, ∑ l, M k l • B (a *ᵥ Pi.single k 1) (a *ᵥ Pi.single l 1) := by
  have e : ∀ k, a *ᵥ Pi.single k 1 = ∑ i, a i k • (Pi.single i 1 : complex_coordinate_condition n ℚ) := fun k => by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  have s : ∀ f : Fin n → Fin n → Fin n → Fin n → E, ∑ i, ∑ j, ∑ l, ∑ k, f i j l k = ∑ k, ∑ l, ∑ j, ∑ i, f i j l k := fun f =>
    calc _ = ∑ p : (Fin n × Fin n) × Fin n × Fin n, f p.1.1 p.1.2 p.2.1 p.2.2 := by simp only [Fintype.sum_prod_type]
      _ = _ := by simp only [Fintype.sum_prod_type_right]
  simp only [e, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul, mul_apply, transpose_apply,
    Finset.sum_mul, Finset.sum_smul]
  rw [s]
  simp only [mul_comm, mul_left_comm]
theorem conjugation_preserves_integrality (α : D.norm_kronecker_eq_mul 3) (h : hypersurface_transform_relation D y v w) : hypersurface_transform_relation D (arithmeticAction_1 α.1 y) (α.1.1 * v * α.1⁻¹.1) (α.1.1 * w * α.1⁻¹.1) := by
  obtain ⟨V, N, p, q, t, pr, e⟩ := h
  have weighted_projectors_mul_inverse := Int_100.algebraic_adjoin_of_dimension_gap α
  refine ⟨_, N, _, q, (Int_100.lie_compatible_arithmetic_action α t.1).2.2 t, homogeneous_metric_conjugate weighted_projectors_mul_inverse pr, ?_⟩
  have m : ∀ u : transform_compatible D.n ℤ, (α.1.1 * u * α.1⁻¹.1).map (Int.cast : ℤ → ℚ) = exists_congruent_lift_of_small_coordinates ℚ α.1 * u.map Int.cast * exists_congruent_lift_of_small_coordinates ℚ α.1⁻¹ := fun u =>
    (Matrix.map_mul (f := Int.castRingHom ℚ)).trans (congrArg (· * _) (Matrix.map_mul (f := Int.castRingHom ℚ)))
  have i := (lift_mul_inv_and_inv_mul (R := ℚ) α.1).2
  have u := (killing_det_ne_zero (R := ℚ) D.mem).isUnit
  have k : exists_congruent_lift_of_small_coordinates ℚ α.1⁻¹ * (scaled_mul_mem_filtration D.L ℚ)⁻¹ = (scaled_mul_mem_filtration D.L ℚ)⁻¹ * (exists_congruent_lift_of_small_coordinates ℚ α.1)ᵀ := by
    linear_combination (norm := noncomm_ring) -(scaled_mul_mem_filtration D.L ℚ)⁻¹ * transpose_mul_form_mul_eq_1 (R := ℚ) weighted_projectors_mul_inverse * exists_congruent_lift_of_small_coordinates ℚ α.1⁻¹ * (scaled_mul_mem_filtration D.L ℚ)⁻¹ -
      nonsing_inv_mul _ u * exists_congruent_lift_of_small_coordinates ℚ α.1⁻¹ * (scaled_mul_mem_filtration D.L ℚ)⁻¹ + (scaled_mul_mem_filtration D.L ℚ)⁻¹ * (exists_congruent_lift_of_small_coordinates ℚ α.1)ᵀ * scaled_mul_mem_filtration D.L ℚ * (lift_mul_inv_and_inv_mul (R := ℚ) α.1).1 * (scaled_mul_mem_filtration D.L ℚ)⁻¹ +
      (scaled_mul_mem_filtration D.L ℚ)⁻¹ * (exists_congruent_lift_of_small_coordinates ℚ α.1)ᵀ * mul_nonsing_inv _ u
  rw [m, m, m, e, mul_assoc _ (exists_congruent_lift_of_small_coordinates ℚ α.1⁻¹), k, ← mul_assoc, mul_assoc _ (p.map _), mul_smul_comm, smul_mul_assoc]
  generalize v.map (Int.cast : ℤ → ℚ) = z
  refine congrArg _ (Eq.trans ?_ (smooth_bilinear_compact_bound (LinearMap.mk₂ ℚ (fun a b => ⁅matrix_to_derivation_polynomial D.L ℚ a, ⁅matrix_to_derivation_polynomial D.L ℚ b, exists_congruent_lift_of_small_coordinates ℚ α.1 * z * exists_congruent_lift_of_small_coordinates ℚ α.1⁻¹⁆⁆)
    (by simp) (by simp) (by simp) (by simp)) _ _).symm)
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
  change _ = ⁅ad D.L ℚ _, ⁅ad D.L ℚ _, _⁆⁆
  have j : ∀ A, exists_congruent_lift_of_small_coordinates ℚ α.1⁻¹ * (exists_congruent_lift_of_small_coordinates ℚ α.1 * A) = A := fun A => by rw [← mul_assoc, i, one_mul]
  simp only [congruent_lift_transformation weighted_projectors_mul_inverse, Ring.lie_def, mul_sub, sub_mul, mul_assoc, j]

def TorsionActionCompatibility (C : Set (transform_compatible n ℤ)) (l : ℕ) (P : transform_compatible n ℤ → Prop) : Prop :=
  (∀ w, P w) ∨ ∃ K : Submodule (ZMod l) (transform_compatible n (ZMod l)), (∃ w ∈ C, pow_100 l w ∉ K) ∧ ∀ w, pow_100 l w ∉ K → P w
theorem projection_of_general_position {ι : Type} [Fintype ι] {C : Set (transform_compatible n ℤ)} {P : ι → transform_compatible n ℤ → Prop} (hl : l.Prime) (c : Fintype.card ι < l)
    (h : ∀ i, TorsionActionCompatibility C l (P i)) : ∃ w ∈ Submodule.span ℤ C, ∀ i, P i w := by
  classical
  have := Fact.mk hl
  choose K a b using fun i : {i // ¬ ∀ w, P i w} => (h i).resolve_left i.2
  obtain ⟨u, -, m⟩ := Set.exists_of_ssubset (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ
    (fun i => (K i).comap (Submodule.span (ZMod l) (pow_100 l '' C)).subtype) (fun i e => (a i).elim fun w k =>
      k.2 (Submodule.eq_top_iff'.1 e ⟨_, Submodule.subset_span ⟨w, k.1, rfl⟩⟩)) (by
        rw [ENat.card_eq_coe_fintype_card, ZMod.card]
        exact_mod_cast (Fintype.card_subtype_le _).trans_lt c))
  obtain ⟨w, k, e⟩ : ∃ w ∈ Submodule.span ℤ C, pow_100 l w = u.1 := Submodule.span_induction
    (p := fun u _ => ∃ w ∈ Submodule.span ℤ C, pow_100 l w = u) (by rintro _ ⟨w, k, e⟩; exact ⟨w, Submodule.subset_span k, e⟩)
    ⟨0, zero_mem _, by ext; simp⟩ (fun _ _ _ _ ⟨w, k, e⟩ ⟨w', k', e'⟩ => ⟨_, add_mem k k', by rw [← e, ← e']; ext; simp⟩)
    (fun s _ _ ⟨w, k, e⟩ => ⟨_, Submodule.smul_mem _ (s.cast : ℤ) k, by
      rw [← e]; ext; simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, ZMod.intCast_cast, ZMod.cast_id', id]⟩) u.2
  exact ⟨w, k, fun i => by_contra fun q => q (b ⟨i, fun z => q (z w)⟩ w fun z => m
    (Set.mem_biUnion (Finset.mem_univ (⟨i, fun z => q (z w)⟩ : {i // ¬ ∀ w, P i w})) (show u.1 ∈ _ from e ▸ z)))⟩
theorem torsion_action_imp {C : Set (transform_compatible n ℤ)} {P : transform_compatible n ℤ → Prop} {q : Prop} (h : q → TorsionActionCompatibility C l P) : TorsionActionCompatibility C l fun w => q → P w := by
  by_cases k : q
  exacts [Or.imp (fun a w _ => a w) (fun ⟨K, a, b⟩ => ⟨K, a, fun w m _ => b w m⟩) (h k), .inl fun _ a => absurd a k]
theorem torsion_action_compatibility_conjugate (α : D.norm_kronecker_eq_mul 3) {P P' : transform_compatible D.n ℤ → Prop} (k : ∀ w, P (α.1.1 * w * α.1⁻¹.1) → P' w)
    (h : TorsionActionCompatibility {w | hypersurface_transform_relation D (arithmeticAction_1 α.1 y) (α.1.1 * v * α.1⁻¹.1) w} l P) : TorsionActionCompatibility {w | hypersurface_transform_relation D y v w} l P' := by
  refine h.imp (fun a w => k w (a _)) fun ⟨K, ⟨w, a, b⟩, c⟩ => ⟨K.comap (LinearMap.mulRight _ (pow_100 l α.1⁻¹.1) ∘ₗ
    LinearMap.mulLeft _ (pow_100 l α.1.1)), ⟨α.1⁻¹.1 * w * α.1.1, ?_, fun m => b ?_⟩, fun w m => k w (c _ (by rwa [Int_100.reduce_matrix_mul_1, Int_100.reduce_matrix_mul_1]))⟩
  · have := conjugation_preserves_integrality α⁻¹ a
    rw [Subgroup.coe_inv, Int_100.inverse_action_action, inv_inv] at this
    simpa only [Set.mem_ofPred_eq, mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] using this
  · have : pow_100 l α.1.1 * pow_100 l (α.1⁻¹.1 * w * α.1.1) * pow_100 l α.1⁻¹.1 ∈ K := m
    simpa only [← Int_100.reduce_matrix_mul_1, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] using this

def Int_101 (Λ : Set (transform_compatible D.n ℤ)) (a : complex_coordinate_condition D.n ℝ) : Prop := ∀ z : transform_compatible D.n ℝ, (∀ u ∈ real_span_of_lattice Λ, Commute u z) → DomainScaleBound a a z = 0
theorem exists_field_containing_roots {z : transform_compatible D.n ℝ} (h : ∀ u ∈ Λ, Commute (etale_solution_span_pow u) z) : ∀ u ∈ real_span_of_lattice Λ, Commute u z := fun u m =>
  sub_eq_zero.1 (map_span_mem_of_generators (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z) ⊥ (fun u k => sub_eq_zero.2 (h u k)) u m)
theorem exists_root_data_of_centroid (Λ : Set (transform_compatible D.n ℤ)) : ∃ W : RootCorootAxioms D.n, ∀ a, a ∈ derivation_residue_set W ↔ Int_101 Λ a := by
  have f : ∀ (φ : ℝ →ₗ[ℚ] ℚ) (A : transform_compatible D.n ℝ) (z : transform_compatible D.n ℚ), (A * exists_positive_trace_ratio z).map φ = A.map φ * z ∧ (exists_positive_trace_ratio z * A).map φ = z * A.map φ :=
    fun φ A z => by
      constructor <;> ext <;> simp only [exists_positive_trace_ratio, mul_apply, map_apply, map_sum] <;> refine Finset.sum_congr rfl fun k _ => ?_
      · rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
      · rw [← Rat.smul_def, map_smul, smul_eq_mul]
  have t : ∀ u : transform_compatible D.n ℤ, etale_solution_span_pow u = exists_positive_trace_ratio (u.map Int.cast) := fun u => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  refine ⟨⨅ (z : transform_compatible D.n ℚ) (_ : ∀ u ∈ Λ, Commute (u.map Int.cast) z),
    LinearMap.eqLocus (LinearMap.mulRight ℚ z ∘ₗ matrix_to_derivation_polynomial D.L ℚ) (LinearMap.mulLeft ℚ z ∘ₗ matrix_to_derivation_polynomial D.L ℚ), fun a => ⟨fun m z c => ?_, fun h => ?_⟩⟩
  · refine sub_eq_zero.2 ((mul_vec_mem_of_generators (W := LinearMap.eqLocus (LinearMap.mulRight ℝ z ∘ₗ matrix_to_derivation_polynomial D.L ℝ) (LinearMap.mulLeft ℝ z ∘ₗ matrix_to_derivation_polynomial D.L ℝ))).2
      (fun b k => ?_) m)
    change ad D.L ℝ _ * z = z * ad D.L ℝ _
    rw [ad_rat_cast_2]
    refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
    have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 k (z.map φ)) fun u q =>
      (f φ z _).2.symm.trans ((congrArg (·.map φ) (t u ▸ (c _ (mem_generated_submodule q)).eq)).trans (f φ z _).1)
    rw [map_sub, sub_eq_zero]
    exact congrFun₂ ((f φ z _).2.trans (Eq.trans this (f φ z _).1.symm)) i j
  · refine mem_real_span_of_rational_duals.2 fun φ => (Submodule.mem_iInf _).2 fun z => (Submodule.mem_iInf _).2 fun c => ?_
    have e : (ad D.L ℝ a).map φ = ad D.L ℚ (φ ∘ a) := by
      ext; simp [ad, Matrix.sum_apply, mul_comm (a _), ← zsmul_eq_mul, mul_comm (φ _)]
    have := congrArg (·.map φ) (sub_eq_zero.1 (h (exists_positive_trace_ratio z) (exists_field_containing_roots fun u q => by
      rw [t]; exact (matrix_transform_mul_1 _ _).symm.trans ((congrArg exists_positive_trace_ratio (c u q).eq).trans (matrix_transform_mul_1 _ _)))))
    exact show ad D.L ℚ (φ ∘ a) * z = z * ad D.L ℚ (φ ∘ a) from e ▸ (f φ _ z).1.symm.trans (Eq.trans this (f φ _ z).2)
theorem Int_101.ad (st : Stab (DomainScaleBound y y) Λ) (h : Int_101 Λ x) : Int_101 Λ (ad D.L ℝ y *ᵥ x) := fun z c => by
  have a := h z c
  have b := h (DomainScaleBound y y z) fun u m => by
    have p := (c u m).eq
    have q := (c _ (st u m)).eq
    rw [domain_scale_eq_ad_sub] at q ⊢
    change _ * _ = _ * _
    linear_combination (norm := noncomm_ring) finite_scale_index.ad D.L ℝ y * p - p * finite_scale_index.ad D.L ℝ y - q
  simp only [domain_scale_eq_ad_sub, ad_mul_vec_eq_commutator] at a b ⊢
  linear_combination (norm := noncomm_ring) finite_scale_index.ad D.L ℝ y * a - a * finite_scale_index.ad D.L ℝ y - b
def ValuationPullbackBounds (𝒯 : Set (Bool → complex_coordinate_condition D.n ℝ)) (v : transform_compatible D.n ℤ) (y : complex_coordinate_condition D.n ℝ) : Prop := ∃ V W, D.ultrafilter_bounded V y ∧ V ≠ ⊥ ∧ V ≤ W ∧ derivation_residue_set W ⊓ D.pp y ≤ derivation_residue_set V ∧
  (∀ t ∈ 𝒯, D.lie_subspace_compatible W (t false)) ∧ ∀ a ∈ derivation_residue_set V, DomainScaleBound a a (etale_solution_span_pow v) = 0
theorem siegel_lattice_integrality (lv : F.CanonicalHeights_1) (F : Inv_100 ρ 𝒯) {s} (hs : s ∈ 𝒯) (i : PositiveTraceInvolution (ρ false) (ρ false) Λ) (st : Stab (DomainScaleBound (s false) (s false)) Λ)
    (t : D.ultrafilter_bounded V (s false)) (e : ∀ a ∈ D.pp (s false), a ∈ derivation_residue_set V ↔ Int_101 Λ a) (b : Int_101 Λ x) (ne : ad D.L ℝ (s false) *ᵥ x ≠ 0)
    (z : ∀ a ∈ derivation_residue_set V, DomainScaleBound a a (etale_solution_span_pow v) = 0) : ValuationPullbackBounds 𝒯 v (s false) := by
  obtain ⟨W, m⟩ := exists_root_data_of_centroid Λ
  have exists_subst_hom_preserving_constant : D.Sub W := fun a p a' p' => mem_residue_set_iff.1 ((m _).2 fun z c => by
    have u := (m _).1 (rational_cast_mem_real_span p) z c
    have u' := (m _).1 (rational_cast_mem_real_span p') z c
    rw [← real_ad_rat]
    simp only [domain_scale_eq_ad_sub, ad_mul_vec_eq_commutator] at u u' ⊢
    linear_combination (norm := noncomm_ring) ad D.L ℝ (cartier_operator_of_perfect_field a) * u' + u * ad D.L ℝ (cartier_operator_of_perfect_field a') - ad D.L ℝ (cartier_operator_of_perfect_field a') * u - u' * ad D.L ℝ (cartier_operator_of_perfect_field a))
  have k := @ad_difference_mem_residue_set _ _ _ _ _ lv F W fun γ a p => mem_residue_set_iff.1 (by
    rw [local_approximation_bound.map_mul_vec_eq_mul_vec_map_1, local_approximation_bound.action_matrix_mul_vec]
    refine (m _).2 fun z c => ?_
    have g := m768693 (ρ false γ)
    have g' := res_100 (ρ false γ)
    have := (m _).1 (rational_cast_mem_real_span p) (etale_solution_span_pow (ρ false γ)⁻¹.1.1 * z * etale_solution_span_pow (ρ false γ).1.1) fun u q => by
      have := (c _ (lattice_span_mul_mem (i γ) u q)).eq
      change _ * _ = _ * _
      generalize etale_solution_span_pow (ρ false γ).1.1 = A, etale_solution_span_pow (ρ false γ)⁻¹.1.1 = B at *
      linear_combination (norm := noncomm_ring) B * this * A - g' * u * B * z * A + B * z * A * u * g'
    rw [domain_scale_eq_ad_sub] at this ⊢
    rw [adjoint_action_conjugation lv]
    generalize etale_solution_span_pow (ρ false γ).1.1 = A, etale_solution_span_pow (ρ false γ)⁻¹.1.1 = B, ad D.L ℝ (cartier_operator_of_perfect_field a) = X at *
    linear_combination (norm := noncomm_ring) A * this * B - A * X * B * z * g + g * z * A * X * B)
  refine ⟨V, W, t, fun h0 => ne ?_, t.2 W exists_subst_hom_preserving_constant fun a p => (m a).2 ((e a p.2).1 p.1), fun a p => (e a p.2).2 ((m a).1 p.1),
    fun τ hτ => ⟨(F.mem τ hτ).1 _, exists_subst_hom_preserving_constant, fun a p => ?_⟩, z⟩
  · refine (mul_vec_mem_of_generators (U := V) (W := ⊥)).2 (fun w k => ?_) ((e _ ⟨_, rfl⟩).2 (b.ad st))
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · rw [← sub_add_cancel (τ false) (s false), ad_add_3, add_mulVec]
    exact add_mem (k hτ hs (rational_cast_mem_real_span p)) ((m _).2 (((m _).1 (rational_cast_mem_real_span p)).ad st))

end finite_scale_index.lie_matrix_subgroup.LocalArithmetic
