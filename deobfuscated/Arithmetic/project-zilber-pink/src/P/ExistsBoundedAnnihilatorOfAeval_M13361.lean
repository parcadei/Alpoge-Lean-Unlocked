import P.EmbeddingWeightHypotheses_M35156
import P.ExistsGeometricBoundOfGenerators_M57893
import P.NaturalScalarFamilyCondition_M31695

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArithmeticMatrix.L
open Matrix Module finite_scale_index finite_scale_index.L
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
open fib_100 (thi_100 block_diagonal_adjoint)
variable {D D' E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}

section
variable {α β : Type} {x : complex_coordinate_condition D.n α} {x' : complex_coordinate_condition D'.n α}
theorem projection_eq_sub_sum (a) : thi_100 e x x' (e a) = Sum.elim x x' a := by simp only [thi_100, Function.comp_apply, Equiv.symm_apply_apply]
theorem frame_matrix_inl (a) : thi_100 e x x' (e (.inl a)) = x a := projection_eq_sub_sum _
theorem frame_right_apply (a) : thi_100 e x x' (e (.inr a)) = x' a := projection_eq_sub_sum _
variable (e) in
theorem exists_frame_coordinates (u : complex_coordinate_condition E.n α) : ∃ x x', u = thi_100 e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), funext fun i => by
    obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [frame_matrix_inl, frame_right_apply]⟩
theorem integral_realization_map_1 (f : α → β) : f ∘ thi_100 e x x' = thi_100 e (f ∘ x) (f ∘ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Function.comp_apply, frame_matrix_inl, frame_right_apply]
theorem realization_forall (P : α → Prop) : (∀ i, P (thi_100 e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  e.surjective.forall.trans (by simp only [Sum.forall, frame_matrix_inl, frame_right_apply])
end
section
variable {R : Type} [CommRing R] {x : complex_coordinate_condition D.n R} {x' : complex_coordinate_condition D'.n R} {A : transform_compatible D.n R} {B : transform_compatible D'.n R}
theorem frame_matrix_eq_zero_iff : thi_100 e x x' = 0 ↔ x = 0 ∧ x' = 0 :=
  funext_iff.trans ((realization_forall (· = 0)).trans (and_congr funext_iff funext_iff).symm)
theorem block_diagonal_adjoint_apply (a b) : block_diagonal_adjoint e A B (e a) (e b) = fromBlocks A 0 0 B a b := by
  simp only [block_diagonal_adjoint, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem block_diagonal_mul_vec_1 : block_diagonal_adjoint e A B *ᵥ thi_100 e x x' = thi_100 e (A *ᵥ x) (B *ᵥ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, frame_matrix_inl, frame_right_apply, block_diagonal_adjoint_apply, Fintype.sum_sum_type] <;> simp
end
end

section
variable {D D' : IsHypersurfacePresentation} {f : Fin D'.n → Fin D.n} {U U' : RootCorootAxioms D.n} {V : RootCorootAxioms D'.n} {y y' y'' w : complex_coordinate_condition D.n ℝ}
def FiniteRelationWitnesses (D D' : IsHypersurfacePresentation) (f : Fin D'.n → Fin D.n) : Prop :=
  ∀ (R : Type) [CommRing R] (a b : complex_coordinate_condition D.n R), (ad D.L R a *ᵥ b) ∘ f = ad D'.L R (a ∘ f) *ᵥ (b ∘ f)
def bilinear_operation_bound {n n' : ℕ} (f : Fin n' → Fin n) (V : RootCorootAxioms n') : RootCorootAxioms n := V.comap (LinearMap.funLeft ℚ ℚ f)
theorem mem_pullback_iff_comp : w ∈ derivation_residue_set (bilinear_operation_bound f V) ↔ w ∘ f ∈ derivation_residue_set V := by
  simp only [mem_real_span_of_rational_duals]; rfl
theorem FiniteRelationWitnesses.fg_adjoin_and_is_transcendence_basis (h : FiniteRelationWitnesses D D' f) (s : D'.Sub V) : D.Sub (bilinear_operation_bound f V) := fun a u b v => by
  show (ad D.L ℚ a *ᵥ b) ∘ f ∈ V
  rw [h]; exact s _ u _ v
theorem FiniteRelationWitnesses.exists_spanning_field_generators (h : FiniteRelationWitnesses D D' f) (hy : y ∈ D.X) (s : D'.lie_subspace_compatible V (y ∘ f)) : D.lie_subspace_compatible (bilinear_operation_bound f V) y :=
  ⟨hy, h.fg_adjoin_and_is_transcendence_basis s.2.1, fun a u => mem_pullback_iff_comp.2 (by rw [h]; exact s.2.2 _ u)⟩
theorem FiniteRelationWitnesses.pp (h : FiniteRelationWitnesses D D' f) (u : w ∈ D.pp y) : w ∘ f ∈ D'.pp (y ∘ f) := by
  obtain ⟨z, rfl⟩ := u
  exact ⟨z ∘ f, (h ℝ y z).symm⟩
theorem FiniteRelationWitnesses.subobject_of_weighted_submodule (h : FiniteRelationWitnesses D D' f) (hy : y ∘ f ∈ D'.X) : D.subobject_of_weighted_submodule y ≤ bilinear_operation_bound f (D'.subobject_of_weighted_submodule (y ∘ f)) :=
  sInf_le ⟨h.fg_adjoin_and_is_transcendence_basis (small_range_sequence_of_det hy).2.1, mem_pullback_iff_comp.2 (small_range_sequence_of_det hy).2.2⟩
theorem sandwiched_adjoint_mem (h : ∀ w ∈ derivation_residue_set U, w ∈ D.pp y → w ∈ derivation_residue_set U') : D.dyadic_quadratic_valuation_bound U y ≤ D.dyadic_quadratic_valuation_bound U' y :=
  Nat.div_le_div_right (Submodule.finrank_mono fun w u => ⟨h w u.1 u.2, u.2⟩)
theorem dyadic_bound_mono (h : U ≤ U') : D.dyadic_quadratic_valuation_bound U y ≤ D.dyadic_quadratic_valuation_bound U' y := sandwiched_adjoint_mem fun _ u _ => derivation_residue_set_le_iff.2 h u
theorem eq_zero_of_mem_bot_residue {n : ℕ} : derivation_residue_set (⊥ : RootCorootAxioms n) = ⊥ := le_bot_iff.1 (mul_vec_mem_of_generators.2 fun x u => by
  rw [(Submodule.mem_bot _).1 u]; exact funext fun _ => Rat.cast_zero)
theorem quadratic_valuation_bot : D.dyadic_quadratic_valuation_bound ⊥ y = 0 := by rw [IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, eq_zero_of_mem_bot_residue, bot_inf_eq, finrank_bot]
theorem bot_lie_subspace_properties (h : y ∈ D.X) : D.lie_subspace_compatible ⊥ y := ⟨h, fun x _ z u => by rw [(Submodule.mem_bot _).1 u, mulVec_zero]; exact zero_mem _,
  fun x u => by rw [(Submodule.mem_bot _).1 (eq_zero_of_mem_bot_residue.le (rational_cast_mem_real_span u)), mulVec_zero]; exact zero_mem _⟩
theorem dyadic_valuation_bound_eq_zero (h : ∀ w ∈ derivation_residue_set U, w ∈ D.pp y → w = 0) : D.dyadic_quadratic_valuation_bound U y = 0 :=
  Nat.le_zero.1 ((sandwiched_adjoint_mem fun w u v => by rw [h w u v]; exact zero_mem _).trans quadratic_valuation_bot.le)
theorem mem_residue_of_mem_period_space (h : D.lie_subspace_compatible U y) (h' : D.lie_subspace_compatible U' y) (s : U ≤ U') (m : D.dyadic_quadratic_valuation_bound U' y ≤ D.dyadic_quadratic_valuation_bound U y) (u : w ∈ derivation_residue_set U') (v : w ∈ D.pp y) : w ∈ derivation_residue_set U :=
  ((Submodule.eq_of_le_of_finrank_le (inf_le_inf_right (D.pp y) (derivation_residue_set_le_iff.2 s)) (by rw [finrank_residue_inf_plane h, finrank_residue_inf_plane h']; omega)).ge ⟨u, v⟩).1
theorem auxiliary_set_mono (h : U ≤ U') : D.analytic_sequence_of_auxiliary_hypotheses U y ⊆ D.analytic_sequence_of_auxiliary_hypotheses U' y := fun _ u => ⟨u.1, derivation_residue_set_le_iff.2 h u.2⟩
theorem auxiliary_fiber_mem_symm (h : y ∈ D.X) (u : y' ∈ D.analytic_sequence_of_auxiliary_hypotheses U y) : y ∈ D.analytic_sequence_of_auxiliary_hypotheses U y' := ⟨h, by simpa using neg_mem u.2⟩

theorem valuation_bound_le_dimension_add (x : LieHeightHypotheses) (h : D.lie_subspace_compatible U y) (u : y' ∈ D.analytic_sequence_of_auxiliary_hypotheses U y) :
    D.sd y' + D.dyadic_quadratic_valuation_bound (U ⊓ D.subobject_of_weighted_submodule y) y = D.sd y + D.dyadic_quadratic_valuation_bound (U ⊓ D.subobject_of_weighted_submodule y') y' := by
  obtain ⟨h', m⟩ := (x.polynomial_continuity_2 D U y h).1 y' u
  have k : ∀ z, D.lie_subspace_compatible U z → D.SmallRangeSequence (U ⊔ D.subobject_of_weighted_submodule z) z ∧ D.dyadic_quadratic_valuation_bound (U ⊔ D.subobject_of_weighted_submodule z) z + D.dyadic_quadratic_valuation_bound (U ⊓ D.subobject_of_weighted_submodule z) z = D.sd z + D.dyadic_quadratic_valuation_bound U z := fun z hz => by
    obtain ⟨a, b⟩ := (x.polynomial_matrix_data_5 D U z).2 hz
    refine ⟨a, ?_⟩
    rw [← b, ← (x.count_le_succ_height_mul_pi D _ z (lie_subspace_compatible_inf hz (lie_compatible_of_small_range (small_range_sequence_of_det hz.1)))).2.2.2.2.2.2.1, IsHypersurfacePresentation.slice, map_inf_eq_inf, inf_inf_distrib_right]
    rfl
  have s : ∀ z z', D.lie_subspace_compatible U z → z' ∈ D.analytic_sequence_of_auxiliary_hypotheses U z → U ⊔ D.subobject_of_weighted_submodule z' ≤ U ⊔ D.subobject_of_weighted_submodule z := fun z z' a b => sup_le le_sup_left
    (sInf_le ⟨(k z a).1.2.1, by simpa using add_mem (derivation_residue_set_le_iff.2 le_sup_left b.2) (k z a).1.2.2⟩)
  have e := le_antisymm (s _ _ h u) (s _ _ h' (auxiliary_fiber_mem_symm h.1 u))
  have e' := ((x.polynomial_continuity_2 D _ y (lie_compatible_of_small_range (k y h).1)).1 y' (auxiliary_set_mono le_sup_left u)).2
  have shifted_commutator_sandwich_eq_zero := (k y h).2
  have mul_106 := (k y' h').2
  rw [e] at mul_106
  omega
theorem ad_kernel_pairing_eq_zero {t} (h : y ∈ D.X) (p : fib_100.ComplexVectorPairData D U t y) : D.SmallRangeSequence (LinearMap.ker (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)).mulVecLin) y ∧
    D.dyadic_quadratic_valuation_bound (U ⊓ LinearMap.ker (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)).mulVecLin) y = 0 := by
  refine ⟨⟨h, fun a u b v => ?_, mem_real_span_of_rational_duals.2 fun φ => ?_⟩, dyadic_valuation_bound_eq_zero fun w u v => ?_⟩
  · have u' : ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ a = 0 := u
    have v' : ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ b = 0 := v
    have := congrArg (· *ᵥ b) (ad_mul_vec_eq_commutator (L := D.L) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) a)
    simp only [u', ad_zero_2, zero_mulVec, sub_mulVec, ← mulVec_mulVec, v', mulVec_zero, sub_zero] at this
    exact this.symm
  · show ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ _ = 0
    rw [ad_mul_vec_eq_neg_swap, ← linear_map_ad_mul_vec, show ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0 from p.2 _ p.1 (ad_mul_vec_self_1 _), neg_eq_zero]
    exact funext fun _ => φ.map_zero
  · have : ad D.L ℝ y *ᵥ w = 0 := ad_mem_of_mem_derivation_residue (W := ⊥) (U := U ⊓ _) (fun a s => p.2 a s.1 (by rw [ad_mul_vec_eq_neg_swap, neg_eq_zero]; exact s.2)) w u
    rw [← neg_eq_zero, ← ad_sq_eq_neg h v, this, mulVec_zero]
theorem quadratic_bound_inf_eq_zero {t} (h : y ∈ D.X) (p : fib_100.ComplexVectorPairData D U t y) : D.dyadic_quadratic_valuation_bound (U ⊓ D.subobject_of_weighted_submodule y) y = 0 :=
  Nat.le_zero.1 ((dyadic_bound_mono (inf_le_inf_left _ (sInf_le (ad_kernel_pairing_eq_zero h p).1.2))).trans (ad_kernel_pairing_eq_zero h p).2.le)
theorem fiber_point_unique (x : LieHeightHypotheses) {t} (h : D.lie_subspace_compatible U y) (u : y' ∈ D.analytic_sequence_of_auxiliary_hypotheses U y) (p : fib_100.ComplexVectorPairData D U t y) (p' : fib_100.ComplexVectorPairData D U t y') : y' = y := by
  obtain ⟨a, m⟩ := ad_kernel_pairing_eq_zero h.1 p
  have := ((x.polynomial_continuity_2 D ⊥ y (bot_lie_subspace_properties h.1)).2.1 _ (lie_subspace_compatible_inf h (lie_compatible_of_small_range a)) (auxiliary_set_mono bot_le)).2 (m.trans quadratic_valuation_bot.symm).le
  exact sub_eq_zero.1 (eq_zero_of_mem_bot_residue.le (this.ge ⟨u.1, derivation_residue_inf.ge ⟨u.2, sub_mem (ad_kernel_pairing_eq_zero u.1 p').1.2.2 a.2.2⟩⟩).2)
theorem quadratic_bound_inf_le {s : Fin D.n → Fin D'.n} (h : FiniteRelationWitnesses D D' f) (h' : FiniteRelationWitnesses D' D s) (e : ∀ i, f (s i) = i) (hy : y ∈ D.X) (hy' : y ∘ f ∈ D'.X) :
    D'.dyadic_quadratic_valuation_bound (V ⊓ D'.subobject_of_weighted_submodule (y ∘ f)) (y ∘ f) = D.dyadic_quadratic_valuation_bound (bilinear_operation_bound f V ⊓ D.subobject_of_weighted_submodule y) y := by
  have c : ∀ {R : Type} (a : complex_coordinate_condition D.n R), (a ∘ f) ∘ s = a := fun a => funext fun i => congrArg a (e i)
  have m : D'.subobject_of_weighted_submodule (y ∘ f) ≤ LinearMap.eqLocus (LinearMap.funLeft ℚ ℚ (s ∘ f)) LinearMap.id := sInf_le ⟨fun a u b v => by
    have u' : (a ∘ s) ∘ f = a := u
    have v' : (b ∘ s) ∘ f = b := v
    show ((ad D'.L ℚ a *ᵥ b) ∘ s) ∘ f = ad D'.L ℚ a *ᵥ b
    rw [h', h, u', v'], mem_real_span_of_rational_duals.2 fun φ => congrArg (· ∘ f) (c (φ ∘ y))⟩
  have m' : derivation_residue_set (D'.subobject_of_weighted_submodule (y ∘ f)) ≤ LinearMap.eqLocus (LinearMap.funLeft ℝ ℝ (s ∘ f)) LinearMap.id :=
    mul_vec_mem_of_generators.2 fun a u => congrArg cartier_operator_of_perfect_field (m u)
  have k : (derivation_residue_set (bilinear_operation_bound f V ⊓ D.subobject_of_weighted_submodule y) ⊓ D.pp y).map (LinearMap.funLeft ℝ ℝ f) = derivation_residue_set (V ⊓ D'.subobject_of_weighted_submodule (y ∘ f)) ⊓ D'.pp (y ∘ f) := by
    rw [derivation_residue_inf, derivation_residue_inf]
    refine le_antisymm ?_ fun w ⟨⟨u, v⟩, p⟩ => ?_
    · rintro _ ⟨w, ⟨⟨u, v⟩, p⟩, rfl⟩
      exact ⟨⟨(mem_pullback_iff_comp (f := f)).1 u, (mem_pullback_iff_comp (f := f)).1 (derivation_residue_set_le_iff.2 (h.subobject_of_weighted_submodule hy') v)⟩, h.pp p⟩
    · have q : (w ∘ s) ∘ f = w := m' v
      have v' := mem_pullback_iff_comp.1 (derivation_residue_set_le_iff.2 (h'.subobject_of_weighted_submodule (by rwa [c])) v)
      have p' := h'.pp p
      rw [c] at v' p'
      exact ⟨w ∘ s, ⟨⟨mem_pullback_iff_comp.2 (by rwa [q]), v'⟩, p'⟩, q⟩
  rw [IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, ← k, ← (Submodule.equivMapOfInjective _ (fun a b u => by
    rw [← c a, ← c b]; exact congrArg (· ∘ s) u) _).finrank_eq]
variable {E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem block_projection_1 {R : Type} (a : complex_coordinate_condition D.n R) (b : complex_coordinate_condition D'.n R) : fib_100.thi_100 e a b ∘ (e ∘ .inl) = a := funext frame_matrix_inl
theorem project_tail_blocks {R : Type} (a : complex_coordinate_condition D.n R) (b : complex_coordinate_condition D'.n R) : fib_100.thi_100 e a b ∘ (e ∘ .inr) = b := funext frame_right_apply
theorem finite_witnesses_inl (h : fib_100.analytic_polynomial_principle e) : FiniteRelationWitnesses E D (e ∘ .inl) := fun R _ a b => by
  obtain ⟨a, a', rfl⟩ := exists_frame_coordinates e a
  obtain ⟨b, b', rfl⟩ := exists_frame_coordinates e b
  rw [h.1, block_diagonal_mul_vec_1, block_projection_1, block_projection_1, block_projection_1]
theorem finite_witnesses_comp_inr (h : fib_100.analytic_polynomial_principle e) : FiniteRelationWitnesses E D' (e ∘ .inr) := fun R _ a b => by
  obtain ⟨a, a', rfl⟩ := exists_frame_coordinates e a
  obtain ⟨b, b', rfl⟩ := exists_frame_coordinates e b
  rw [h.1, block_diagonal_mul_vec_1, project_tail_blocks, project_tail_blocks, project_tail_blocks]
theorem finite_relations_of_frame_change {f : Fin D.n → Fin D'.n} (h : fib_100.analytic_polynomial_principle e) (h' : FiniteRelationWitnesses D' D f) : FiniteRelationWitnesses D' E (fib_100.thi_100 e f id) := fun R _ a b => by
  rw [integral_realization_map_1, integral_realization_map_1, integral_realization_map_1, h.1, block_diagonal_mul_vec_1, h']; rfl
theorem eq_zero_of_sum_restrictions {w : complex_coordinate_condition E.n ℝ} (a : w ∘ (e ∘ .inl) = 0) (b : w ∘ (e ∘ .inr) = 0) : w = 0 := by
  obtain ⟨u, v, rfl⟩ := exists_frame_coordinates e w
  exact frame_matrix_eq_zero_iff.2 ⟨(block_projection_1 u v).symm.trans a, (project_tail_blocks u v).symm.trans b⟩
end
theorem function_algebra_obstruction {n a b : ℕ} {W : Submodule ℝ (complex_coordinate_condition n ℝ)} {W₁ : Submodule ℝ (complex_coordinate_condition a ℝ)} {W₂ : Submodule ℝ (complex_coordinate_condition b ℝ)} (f₁ : complex_coordinate_condition n ℝ →ₗ[ℝ] complex_coordinate_condition a ℝ)
    (f₂ : complex_coordinate_condition n ℝ →ₗ[ℝ] complex_coordinate_condition b ℝ) (h : ∀ w ∈ W, f₁ w ∈ W₁) (h' : ∀ w ∈ W, f₁ w = 0 → f₂ w ∈ W₂ ∧ (f₂ w = 0 → w = 0)) :
    finrank ℝ W ≤ finrank ℝ W₁ + finrank ℝ W₂ := by
  rw [← (f₁.restrict h).finrank_range_add_finrank_ker]
  refine add_le_add (Submodule.finrank_le _) (LinearMap.finrank_le_finrank_of_injective (f := (f₂ ∘ₗ W.subtype ∘ₗ
    (LinearMap.ker (f₁.restrict h)).subtype).codRestrict W₂ fun w => (h' _ w.1.2 (congrArg Subtype.val w.2)).1) ?_)
  exact (injective_iff_map_eq_zero _).2 fun w u => Subtype.ext (Subtype.ext
    ((h' _ w.1.2 (congrArg Subtype.val w.2)).2 (congrArg Subtype.val u)))

section
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation PlaceSpecialization upper_half_plane_condition_1 RationalAndLocalMatrixData exi_130 upper_half_plane_action)
open is_admissible_matrix (rational_block_condition algebraic_descent_of_valuation_tests bounded_aeval_of_common_denominator ad_sq_sub_two_i_smul_ad_eq_zero analytic_composition_bound ana_101 quotient_curve_label local_component_lifting theta_coordinate_value_pow_four_transform bounded_doubled_coordinates elliptic_quotient_parameter is_semisimple_ad_of_commuting extend_matrix_subspace)
variable {g r : ℕ} {A A' : upper_half_plane_relation (g + r) ℚ} {𝔩 𝔨 : SiegelGeometry.Lie (g + r)} {𝔥 : SiegelGeometry.Lie g} {T T' : WittCoordinateLift (g + r)} {𝔲 h_arg_533 : is_admissible_matrix.Sub r}
def o153732 (g r : ℕ) : SiegelGeometry.Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | rational_block_condition A ∧ algebraic_descent_of_valuation_tests A = 0}
def exi_138 (r : ℕ) (𝔥 : SiegelGeometry.Lie g) : SiegelGeometry.Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | rational_block_condition A ∧ algebraic_descent_of_valuation_tests A ∈ 𝔥}
def exi_101 (𝔩 : SiegelGeometry.Lie (g + r)) : SiegelGeometry.Lie g := LieSubalgebra.lieSpan ℚ _ (algebraic_descent_of_valuation_tests '' (𝔩 : Set (upper_half_plane_relation (g + r) ℚ)))
theorem annihilator_bound_mono_2 (h : 𝔩 ≤ 𝔨) : exi_101 𝔩 ≤ exi_101 𝔨 := LieSubalgebra.lieSpan_mono (Set.image_mono h)
theorem value_eq_of_sub_lt : o153732 g r = exi_138 r ⊥ := by simp only [o153732, exi_138, LieSubalgebra.mem_bot]
theorem quadratic_bound_bot_eq_zero (τ : WittCoordinateLift g) : SiegelGeometry.dyadic_quadratic_valuation_bound ⊥ τ = 0 := by
  have : SiegelGeometry.derivation_residue_set (⊥ : SiegelGeometry.Lie g) = ⊥ := Submodule.span_eq_bot.2 (by
    rintro _ ⟨A, u, rfl⟩
    rw [(LieSubalgebra.mem_bot _).1 u]; exact Matrix.map_zero _ Rat.cast_zero)
  rw [SiegelGeometry.dyadic_quadratic_valuation_bound, this, bot_inf_eq, finrank_bot]
variable (a : EmbeddingWeightHypotheses)
include a
theorem theta_elimination_iff : rational_block_condition A ↔ ∃ c b v S, PlaceSpecialization b ∧ S.IsSymm ∧ A = bounded_aeval_of_common_denominator c b v S :=
  ⟨fun ⟨u, c, v⟩ => ⟨-c, ((a.l.scalar_field_condition g r).2.1 ℚ A (-c)).1 ⟨u, by simpa using v⟩⟩, fun ⟨c, u⟩ =>
    let k := ((a.l.scalar_field_condition g r).2.1 ℚ A c).2 u; ⟨k.1, -c, k.2⟩⟩
theorem recover_common_denominator_parameter (c : ℚ) b (v : is_admissible_matrix.is_projective_tensor_power g r ℚ) S : algebraic_descent_of_valuation_tests (bounded_aeval_of_common_denominator c b v S) = b := ((a.l.scalar_field_condition g r).1 ℚ c c c b b v v S S).2.2.1
theorem descent_mul_eq (h : rational_block_condition A) : PlaceSpecialization (algebraic_descent_of_valuation_tests A) := by
  obtain ⟨c, b, v, S, u, -, rfl⟩ := (theta_elimination_iff a).1 h
  rwa [recover_common_denominator_parameter a]
theorem descent_lie_bracket (h : rational_block_condition A) (h' : rational_block_condition A') : algebraic_descent_of_valuation_tests ⁅A, A'⁆ = ⁅algebraic_descent_of_valuation_tests A, algebraic_descent_of_valuation_tests A'⁆ := by
  obtain ⟨c, b, v, S, u, -, rfl⟩ := (theta_elimination_iff a).1 h
  obtain ⟨c', b', v', S', u', -, rfl⟩ := (theta_elimination_iff a).1 h'
  rw [Ring.lie_def, ((a.l.scalar_field_condition g r).1 ℚ c c' c b b' v v' S S').2.2.2.2 u u', recover_common_denominator_parameter a, recover_common_denominator_parameter a, recover_common_denominator_parameter a, Ring.lie_def]
theorem inverse_minor_bound_iff : A ∈ exi_138 r 𝔥 ↔ rational_block_condition A ∧ algebraic_descent_of_valuation_tests A ∈ 𝔥 := by
  obtain ⟨𝔭, p, -⟩ := (a.l.module_condition_1 g r).2.1
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  simp only [exi_138, ← p] at h ⊢
  exact (LieSubalgebra.lieSpan_le (K := ⟨⟨⟨⟨{A | A ∈ 𝔭 ∧ algebraic_descent_of_valuation_tests A ∈ 𝔥}, fun u v => ⟨add_mem u.1 v.1, add_mem u.2 v.2⟩⟩,
    zero_mem _, zero_mem 𝔥⟩, fun c _ u => ⟨𝔭.smul_mem c u.1, 𝔥.smul_mem c u.2⟩⟩, fun u v => ⟨𝔭.lie_mem u.1 v.1, by
      rw [descent_lie_bracket a ((p _).1 u.1) ((p _).1 v.1)]; exact 𝔥.lie_mem u.2 v.2⟩⟩)).2 subset_rfl h
theorem mem_lie_iff_value_tests : A ∈ o153732 g r ↔ rational_block_condition A ∧ algebraic_descent_of_valuation_tests A = 0 := by rw [value_eq_of_sub_lt, inverse_minor_bound_iff a, LieSubalgebra.mem_bot]
theorem common_denominator_congruence (p : ∀ A ∈ 𝔩, rational_block_condition A) {b} : b ∈ exi_101 𝔩 ↔ ∃ A ∈ 𝔩, algebraic_descent_of_valuation_tests A = b := by
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  exact (LieSubalgebra.lieSpan_le (K := ⟨⟨⟨⟨algebraic_descent_of_valuation_tests '' (𝔩 : Set (upper_half_plane_relation (g + r) ℚ)), by
    rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩; exact ⟨A + B, add_mem u v, rfl⟩⟩, 0, zero_mem _, rfl⟩, by
    rintro c _ ⟨A, u, rfl⟩; exact ⟨c • A, 𝔩.smul_mem c u, rfl⟩⟩, by
    rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩; exact ⟨⁅A, B⁆, 𝔩.lie_mem u v, descent_lie_bracket a (p _ u) (p _ v)⟩⟩)).2 subset_rfl h
theorem upper_half_plane_of_block_condition (p : ∀ A ∈ 𝔩, rational_block_condition A) : upper_half_plane_condition_1 (exi_101 𝔩) := fun b h => by
  obtain ⟨A, u, rfl⟩ := (common_denominator_congruence a p).1 h
  exact descent_mul_eq a (p A u)
theorem orbit_count_le_card_sl : o153732 g r ≤ exi_138 r 𝔥 := fun _ h => (inverse_minor_bound_iff a).2 ⟨((mem_lie_iff_value_tests a).1 h).1, ((mem_lie_iff_value_tests a).1 h).2 ▸ zero_mem _⟩
theorem finite_place_sub_le_bound (p : ∀ A ∈ 𝔩, rational_block_condition A) : 𝔩 ≤ exi_138 r (exi_101 𝔩) := fun A h => (inverse_minor_bound_iff a).2 ⟨p A h, (common_denominator_congruence a p).2 ⟨A, h, rfl⟩⟩
theorem lie_subspace_lift_bound (p : ∀ A ∈ 𝔩, rational_block_condition A) : o153732 g r ⊔ 𝔩 = exi_138 r (exi_101 𝔩) := le_antisymm (sup_le (orbit_count_le_card_sl a) (finite_place_sub_le_bound a p)) fun A h => by
  obtain ⟨B, u, e⟩ := (common_denominator_congruence a p).1 ((inverse_minor_bound_iff a).1 h).2
  rw [← sub_add_cancel A B]
  exact add_mem (le_sup_left (α := SiegelGeometry.Lie (g + r)) ((mem_lie_iff_value_tests a).2 ⟨((inverse_minor_bound_iff a).1 (sub_mem h (finite_place_sub_le_bound a p u))).1, sub_eq_zero.2 e.symm⟩))
    (le_sup_right (α := SiegelGeometry.Lie (g + r)) u)
theorem mem_normalizer_of_rational_block (h : rational_block_condition A) : A ∈ (o153732 g r).normalizer := (LieSubalgebra.mem_normalizer_iff _ _).2 fun B u => by
  obtain ⟨u, v⟩ := (mem_lie_iff_value_tests a).1 u
  refine (mem_lie_iff_value_tests a).2 ⟨((inverse_minor_bound_iff a (𝔥 := ⊤)).1 (LieSubalgebra.lie_mem _ ((inverse_minor_bound_iff a).2 ⟨h, trivial⟩) ((inverse_minor_bound_iff a).2 ⟨u, trivial⟩))).1, ?_⟩
  rw [descent_lie_bracket a h u, v, lie_zero]
theorem lie_subspace_compatible_of_mem_1 (h : T ∈ theta_coordinate_value_pow_four_transform g r) : is_admissible_matrix.lie_subspace_compatible (o153732 g r) T :=
  let k := (a.l.module_condition_1 g r).2.2 T h
  (k.2.2.2.1 _ fun _ u => ((mem_lie_iff_value_tests a).1 u).1).2 fun A u => mem_normalizer_of_rational_block a (k.1.2.1 A u)
theorem quotient_label_mem : quotient_curve_label g r ∈ o153732 g r :=
  (mem_lie_iff_value_tests a).2 ⟨(theta_elimination_iff a).2 ⟨1, 0, 0, 0, by simp [PlaceSpecialization], isSymm_zero, rfl⟩, recover_common_denominator_parameter a _ _ _ _⟩
theorem inf_preserves_matrix_invariants (p : ∀ A ∈ 𝔩, rational_block_condition A) : analytic_composition_bound (𝔩 ⊓ o153732 g r) = analytic_composition_bound 𝔩 ∧ ana_101 (𝔩 ⊓ o153732 g r) = ana_101 𝔩 := by
  have : ∀ v S, bounded_aeval_of_common_denominator 0 0 v S ∈ 𝔩 ⊓ o153732 g r ↔ bounded_aeval_of_common_denominator 0 0 v S ∈ 𝔩 := fun v S => ⟨fun u => u.1, fun u => ⟨u, (mem_lie_iff_value_tests a).2 ⟨p _ u, recover_common_denominator_parameter a _ _ _ _⟩⟩⟩
  simp only [analytic_composition_bound, ana_101, this, and_self]
theorem adjoint_kernel_le_annihilator : ad_sq_sub_two_i_smul_ad_eq_zero 𝔩 ≤ exi_101 𝔩 := LieSubalgebra.lieSpan_mono fun _ u => ⟨_, u, recover_common_denominator_parameter a _ _ _ _⟩
theorem annihilator_le_subalgebra : exi_101 (exi_138 r 𝔥) ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨A, u, rfl⟩; exact ((inverse_minor_bound_iff a).1 u).2)
theorem lie_subspace_lift_retract (h : upper_half_plane_condition_1 𝔥) : ad_sq_sub_two_i_smul_ad_eq_zero (exi_138 r 𝔥) = 𝔥 := le_antisymm ((adjoint_kernel_le_annihilator a).trans (annihilator_le_subalgebra a)) fun b u => LieSubalgebra.subset_lieSpan
  ((inverse_minor_bound_iff a).2 ⟨(theta_elimination_iff a).2 ⟨0, b, 0, 0, h b u, isSymm_zero, rfl⟩, by rwa [recover_common_denominator_parameter a]⟩)
theorem lie_subspace_compatible_inf_1 (h : is_admissible_matrix.lie_subspace_compatible 𝔩 T) (h' : is_admissible_matrix.lie_subspace_compatible 𝔨 T) : is_admissible_matrix.lie_subspace_compatible (𝔩 ⊓ 𝔨) T := ((a.l.analytic_continuity_2 g r 𝔩 T h).2.2.2.1 𝔨 h').1
theorem lifted_component_compatible (h : is_admissible_matrix.lie_subspace_compatible 𝔩 T) (w : quotient_curve_label g r ∈ 𝔩.normalizer) :
    SiegelGeometry.lie_subspace_compatible (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) (local_component_lifting T) ∧ is_admissible_matrix.dyadic_quadratic_valuation_bound 𝔩 T = is_admissible_matrix.dyadic_quadratic_valuation_bound (𝔩 ⊓ o153732 g r) T + SiegelGeometry.dyadic_quadratic_valuation_bound (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) (local_component_lifting T) := by
  obtain ⟨-, shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := a.l.analytic_continuity_19 g r T h.1
  obtain ⟨t, -, -, k⟩ := mul_106 𝔩 h.2.1 w
  have n := lie_subspace_compatible_inf_1 a h (lie_subspace_compatible_of_mem_1 a h.1)
  have e := ((mul_106 _ n.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun B u =>
    ⟨(LieSubalgebra.mem_normalizer_iff _ _).1 w B u.1, LieSubalgebra.lie_mem _ (quotient_label_mem a) u.2⟩)).2.2.2 n).2.2
  have z : ad_sq_sub_two_i_smul_ad_eq_zero (𝔩 ⊓ o153732 g r) = ⊥ := le_bot_iff.1 ((adjoint_kernel_le_annihilator a).trans ((annihilator_bound_mono_2 (inf_le_right.trans (orbit_count_le_card_sl a))).trans (annihilator_le_subalgebra a)))
  rw [z, quadratic_bound_bot_eq_zero, (inf_preserves_matrix_invariants a h.2.1).1, (inf_preserves_matrix_invariants a h.2.1).2] at e
  have := (k h).2.2
  exact ⟨((shifted_commutator_sandwich_eq_zero _ _ _ t).2.1 (k h).1).1, by omega⟩
theorem lifted_component_mem_iff (s : upper_half_plane_condition_1 𝔥) (h : T ∈ theta_coordinate_value_pow_four_transform g r) : (is_admissible_matrix.SmallRangeSequence (exi_138 r 𝔥) T ↔ SiegelGeometry.SmallRangeSequence 𝔥 (local_component_lifting T)) ∧
    (is_admissible_matrix.lie_subspace_compatible (exi_138 r 𝔥) T → ∀ T' ∈ theta_coordinate_value_pow_four_transform g r, T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (exi_138 r 𝔥) T ↔ local_component_lifting T' ∈ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔥 (local_component_lifting T)) := by
  have q : ∀ 𝔩 : SiegelGeometry.Lie (g + r), (∀ A ∈ 𝔩, rational_block_condition A) → o153732 g r ≤ 𝔩 → ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
      (is_admissible_matrix.SmallRangeSequence 𝔩 T ↔ SiegelGeometry.SmallRangeSequence (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) (local_component_lifting T) ∧ elliptic_quotient_parameter T ∈ extend_matrix_subspace ℝ (analytic_composition_bound (o153732 g r)) ∧ is_semisimple_ad_of_commuting T ∈ extend_matrix_subspace ℂ (ana_101 (o153732 g r))) ∧ (is_admissible_matrix.lie_subspace_compatible 𝔩 T → is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T =
        {T' ∈ theta_coordinate_value_pow_four_transform g r | local_component_lifting T' ∈ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) (local_component_lifting T) ∧ elliptic_quotient_parameter T' - elliptic_quotient_parameter T ∈ extend_matrix_subspace ℝ (analytic_composition_bound (o153732 g r)) ∧ is_semisimple_ad_of_commuting T' - is_semisimple_ad_of_commuting T ∈ extend_matrix_subspace ℂ (ana_101 (o153732 g r))}) := by
    intro 𝔩 p s T h
    obtain ⟨-, shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := a.l.analytic_continuity_19 g r T h
    obtain ⟨t, -, e, k⟩ := mul_106 𝔩 p (𝔩.le_normalizer (s (quotient_label_mem a)))
    rw [← inf_eq_right.2 s, (inf_preserves_matrix_invariants a p).1, (inf_preserves_matrix_invariants a p).2, ← (shifted_commutator_sandwich_eq_zero _ _ _ t).1, ← e (s (quotient_label_mem a))]
    exact ⟨Iff.rfl, fun n => (k n).2.1⟩
  obtain ⟨𝔭, p, v⟩ := (a.l.module_condition_1 g r).2.1
  have v' := fun T h => ((q 𝔭 (fun A => (p A).1) (fun A u => (p A).2 ((mem_lie_iff_value_tests a).1 u).1) T h).1.1 (v T h).1).2
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := q (exi_138 r 𝔥) (fun A u => ((inverse_minor_bound_iff a).1 u).1) (orbit_count_le_card_sl a) T h
  rw [lie_subspace_lift_retract a s] at bracket_quadratic_form_le definable_formula_exists_arrays
  refine ⟨bracket_quadratic_form_le.trans (and_iff_left (v' T h)), fun n T' h' => ?_⟩
  rw [definable_formula_exists_arrays n]
  exact ⟨fun u => u.2.1, fun u => ⟨h', u, sub_mem (v' T' h').1 (v' T h).1, sub_mem (v' T' h').2 (v' T h).2⟩⟩
theorem analytic_sequence_of_component (h : T ∈ theta_coordinate_value_pow_four_transform g r) (h' : T' ∈ theta_coordinate_value_pow_four_transform g r) (e : local_component_lifting T' = local_component_lifting T) : T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (o153732 g r) T := by
  have n := lie_subspace_compatible_of_mem_1 a h
  rw [value_eq_of_sub_lt] at n ⊢
  exact ((lifted_component_mem_iff a (fun b u => by simp [(LieSubalgebra.mem_bot _).1 u, PlaceSpecialization]) h).2 n T' h').2 ⟨h'.2, by simp [e]⟩
theorem lie_subspace_compatible_lift (h : is_admissible_matrix.lie_subspace_compatible 𝔩 T) : SiegelGeometry.lie_subspace_compatible (exi_101 𝔩) (local_component_lifting T) ∧ is_admissible_matrix.dyadic_quadratic_valuation_bound 𝔩 T = is_admissible_matrix.dyadic_quadratic_valuation_bound (𝔩 ⊓ o153732 g r) T + SiegelGeometry.dyadic_quadratic_valuation_bound (exi_101 𝔩) (local_component_lifting T) ∧
    ∀ T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T, local_component_lifting T' ∈ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses (exi_101 𝔩) (local_component_lifting T) := by
  have s := upper_half_plane_of_block_condition a h.2.1
  obtain ⟨n, e⟩ := ((a.l.analytic_continuity_2 g r _ T (lie_subspace_compatible_of_mem_1 a h.1)).2.2.2.1 𝔩 h).2.2.2.2 fun A u => mem_normalizer_of_rational_block a (h.2.1 A u)
  rw [lie_subspace_lift_bound a h.2.1] at n e
  obtain ⟨n', e'⟩ := lifted_component_compatible a n (LieSubalgebra.le_normalizer _ (orbit_count_le_card_sl a (quotient_label_mem a)))
  rw [lie_subspace_lift_retract a s] at n' e'
  rw [inf_eq_right.2 (orbit_count_le_card_sl a)] at e'
  rw [inf_comm] at e
  exact ⟨n', by omega, fun T' u => ((lifted_component_mem_iff a s h.1).2 n T' u.1).1 (is_admissible_matrix.auxiliary_set_mono (finite_place_sub_le_bound a h.2.1) T u)⟩
theorem exists_orthogonal_matrix_splitting (p : ∀ A ∈ bounded_doubled_coordinates g 𝔲, rational_block_condition A) : bounded_doubled_coordinates g 𝔲 ≤ o153732 g r ∧ is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲 := by
  have k := (a.l.scalar_field_condition g r).2.2.1 𝔲
  refine ⟨fun A u => (mem_lie_iff_value_tests a).2 ⟨p A u, ?_⟩, fun S u => ?_⟩
  · obtain ⟨S, -, rfl⟩ := (k A).1 u
    exact recover_common_denominator_parameter a _ _ _ _
  · obtain ⟨c, b, v, S', -, s, e⟩ := (theta_elimination_iff a).1 (p _ ((k _).2 ⟨S, u, rfl⟩))
    rwa [(((a.l.scalar_field_condition g r).1 ℚ _ _ c _ _ _ _ _ _).2.1.1 e).2.2.2]
theorem lifted_component_subobject (s : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲) (h : T ∈ theta_coordinate_value_pow_four_transform g r) : exi_101 (is_admissible_matrix.witt_lie_lift 𝔲 T) = SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T) := by
  obtain ⟨-, k, -, -, -, k'⟩ := (a.l.module_condition_1 g r).2.2 T h
  obtain ⟨m, n, -⟩ := k' 𝔲 s
  obtain ⟨l, l'⟩ := (a.G.f.exponential_coordinates_2 g).2.2.2.2 (local_component_lifting T) h.2
  exact le_antisymm ((annihilator_bound_mono_2 (sup_le (k _ ((lifted_component_mem_iff a l.2.1 h).1.2 l).2.2) ((exists_orthogonal_matrix_splitting a n.2.1).1.trans (orbit_count_le_card_sl a)))).trans (annihilator_le_subalgebra a))
    (l' _ ((lifted_component_mem_iff a (upper_half_plane_of_block_condition a m.2.1) h).1.1 (m.up (finite_place_sub_le_bound a m.2.1) fun A u => ((inverse_minor_bound_iff a).1 u).1)).2.2)
theorem lift (h : T ∈ theta_coordinate_value_pow_four_transform g r) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    ∃ T', local_component_lifting T' = τ ∧ ∀ 𝔩, is_admissible_matrix.lie_subspace_compatible 𝔩 T → τ ∈ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses (exi_101 𝔩) (local_component_lifting T) → T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T := by
  obtain ⟨v, s, auxiliary_polynomial_substitution_1, w⟩ := (a.l.analytic_continuity_19 g r T h).1
  obtain ⟨g1, -, g2⟩ := (a.l.group_field_condition g r).1 ℚ
  obtain ⟨c1, c2, -⟩ := a.l.continuous_group_condition g r
  have q : is_admissible_matrix.map_matrix_projector_formulas (is_admissible_matrix.rel_index_bound_and_finite_cover 1 v s) := (g1 _).2 ⟨1, one_mem _, v, s, auxiliary_polynomial_substitution_1, rfl⟩
  have pc : ∀ A, rational_block_condition A → algebraic_descent_of_valuation_tests (is_admissible_matrix.rel_index_bound_and_finite_cover 1 v s * A * (is_admissible_matrix.rel_index_bound_and_finite_cover 1 v s)⁻¹) = algebraic_descent_of_valuation_tests A := fun A u => by
    obtain ⟨c, b, v', S, u', -, rfl⟩ := (theta_elimination_iff a).1 u
    rw [(g2 1 (one_mem _) v s).2.2 c b v' S u', mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det q.1), recover_common_denominator_parameter a,
      recover_common_denominator_parameter a, inv_one, mul_one, one_mul]
  have ta : ∀ X ∈ theta_coordinate_value_pow_four_transform g r, local_component_lifting (upper_half_plane_action (is_admissible_matrix.rel_index_bound_and_finite_cover 1 v s) X) = local_component_lifting X := fun X u => by
    have m := ((a.l.analytic_matrix_condition_20 g r X u).2.2.2 _ q).1
    have e := (c2 (local_component_lifting X) u.2 (elliptic_quotient_parameter X) _ (c1 X u).2.1).2.2.2.2 1 (one_mem _) v s auxiliary_polynomial_substitution_1
    rw [show is_admissible_matrix.field_range_le_of_ratios_generate _ _ _ = X from (c1 X u).1, ((a.G.f.matrix_nondegenerate g).2.2.1 _).1] at e
    rw [e]
    ext i j
    simp [local_component_lifting, is_admissible_matrix.field_range_le_of_ratios_generate]
  generalize is_admissible_matrix.rel_index_bound_and_finite_cover 1 v s = α at q pc ta w
  obtain ⟨q', -, -, t⟩ := a.l.analytic_matrix_condition_3 g r α q
  have d := SymplecticGroup.symplectic_det q.1
  have m := ((a.l.analytic_matrix_condition_20 g r T h).2.2.2 _ q).1
  obtain ⟨m', e1, e2, spe_100, -⟩ := c2 τ hτ (elliptic_quotient_parameter (upper_half_plane_action α T)) _ (c1 _ m).2.1
  obtain ⟨m'', -, mu⟩ := (a.l.analytic_matrix_condition_20 g r _ m').2.2.2 _ q'
  refine ⟨_, by rw [← ta _ m'', ← mu α q, mul_nonsing_inv _ d, ((a.G.f.matrix_nondegenerate _).2.2.1 _).1, e1], fun 𝔩 n u => ?_⟩
  obtain ⟨h_arg_6425, c⟩ := (a.G.f.siegel_group_condition _ α q.1).1 𝔩
  obtain ⟨t1, -, t2, -⟩ := (t 𝔩 h_arg_6425 c).2.2 T h
  have n' := t1 n
  have w' := (((a.l.module_condition_1 g r).2.2 _ m).2.2.2.1 h_arg_6425 n'.2.1).1 n' w
  obtain ⟨n0, d0⟩ := lifted_component_compatible a n' w'
  obtain ⟨n1, d1, -⟩ := lie_subspace_compatible_lift a n'
  have local_congruence_of_intertwining : ∀ {𝔞 𝔟 : SiegelGeometry.Lie g} τ, 𝔞 ≤ 𝔟 → SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔞 τ ⊆ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔟 τ := fun τ s _ u => ⟨u.1, Submodule.span_mono (Set.image_mono s) u.2⟩
  have e := (((a.G.f.siegel_polynomial_continuity g _ _ n0).2.2.2.1 _ n1).2 (local_congruence_of_intertwining _ (adjoint_kernel_le_annihilator a))).2 (by omega)
  have : is_admissible_matrix.field_range_le_of_ratios_generate τ (elliptic_quotient_parameter (upper_half_plane_action α T)) (is_semisimple_ad_of_commuting (upper_half_plane_action α T)) ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses h_arg_6425 (upper_half_plane_action α T) := by
    rw [(((a.l.analytic_continuity_19 g r _ m).2.2.1 h_arg_6425 n'.2.1 w').2.2.2 n').2.1, e, ta T h]
    refine ⟨m', e1.symm ▸ local_congruence_of_intertwining _ (LieSubalgebra.lieSpan_mono ?_) u, by simp [e2], by simp [spe_100]⟩
    rintro _ ⟨A, s, rfl⟩
    exact ⟨_, (c A).1 s, pc A (n.2.1 A s)⟩
  obtain ⟨X, u, e⟩ := t2.ge this
  rwa [← e, ← ((a.l.analytic_matrix_condition_20 g r X u.1).2.2.2 _ q).2.2 _ q', nonsing_inv_mul _ d, ((a.G.f.matrix_nondegenerate _).2.2.1 _).1]
theorem witt_lie_lift_apply (h : is_admissible_matrix.lie_subspace_compatible 𝔩 T) (w : T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T) (u : bounded_doubled_coordinates g 𝔲 ≤ 𝔩) (u' : bounded_doubled_coordinates g h_arg_533 ≤ 𝔩) :
    is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift h_arg_533 T') T' + is_admissible_matrix.dyadic_quadratic_valuation_bound (𝔩 ⊓ is_admissible_matrix.witt_lie_lift 𝔲 T) T = is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift 𝔲 T) T + is_admissible_matrix.dyadic_quadratic_valuation_bound (𝔩 ⊓ is_admissible_matrix.witt_lie_lift h_arg_533 T') T' := by
  obtain ⟨h', e, m⟩ := (a.l.analytic_continuity_2 g r 𝔩 T h).2.1 T' w
  have k : ∀ 𝔲 T, is_admissible_matrix.lie_subspace_compatible 𝔩 T → bounded_doubled_coordinates g 𝔲 ≤ 𝔩 → is_admissible_matrix.SmallRangeSequence (𝔩 ⊔ is_admissible_matrix.witt_lie_lift 𝔲 T) T ∧
      is_admissible_matrix.dyadic_quadratic_valuation_bound (𝔩 ⊔ is_admissible_matrix.witt_lie_lift 𝔲 T) T + is_admissible_matrix.dyadic_quadratic_valuation_bound (𝔩 ⊓ is_admissible_matrix.witt_lie_lift 𝔲 T) T = is_admissible_matrix.dyadic_quadratic_valuation_bound 𝔩 T + is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift 𝔲 T) T := fun 𝔲 T h u => by
    obtain ⟨-, -, -, k, -, k'⟩ := (a.l.module_condition_1 g r).2.2 T h.1
    have m := (k' 𝔲 (exists_orthogonal_matrix_splitting a fun A s => h.2.1 A (u s)).2).1
    have := ((a.l.analytic_continuity_2 g r 𝔩 T h).2.2.2.1 _ (m.exists_spanning_field_generators a.l)).2.2.2.2 (sup_le ((k 𝔩 h.2.1).1 h) (u.trans 𝔩.le_normalizer))
    exact ⟨m.up le_sup_right this.1.2.1, this.2⟩
  obtain ⟨b, shifted_commutator_sandwich_eq_zero⟩ := k 𝔲 T h u
  obtain ⟨b', mul_106⟩ := k h_arg_533 T' h' u'
  have c := b.mem_auxiliary_sequence_of_small_range.1 (is_admissible_matrix.auxiliary_set_mono le_sup_left _ w)
  have c' := b'.mem_auxiliary_sequence_of_small_range.1 (is_admissible_matrix.auxiliary_set_mono le_sup_left _ (e.ge (is_admissible_matrix.mem_analytic_sequence_of_transform 𝔩 h.1)))
  rw [show 𝔩 ⊔ is_admissible_matrix.witt_lie_lift h_arg_533 T' = 𝔩 ⊔ is_admissible_matrix.witt_lie_lift 𝔲 T from le_antisymm (sup_le le_sup_left (sup_le (c.transform_subobject_le_lie a.l) (u'.trans le_sup_left)))
    (sup_le le_sup_left (sup_le (c'.transform_subobject_le_lie a.l) (u.trans le_sup_left))), b.twice_valuation_bound_eq_lift_add_finrank a.l c] at mul_106
  omega
end

section
open SiegelGeometry (WittCoordinateLift)
open is_admissible_matrix (rational_block_condition local_component_lifting theta_coordinate_value_pow_four_transform bounded_doubled_coordinates)
open PeriodDomainRepresentation
variable {g r : ℕ} {B : PeriodDomainRepresentation g} {𝔩 𝔨 : SiegelGeometry.Lie (g + r)} {T T' : WittCoordinateLift (g + r)} {𝔲 h_arg_533 : is_admissible_matrix.Sub r} {l k : B.L r} {x z : B.P r}
def det_rename_update_eq_update_row (B : PeriodDomainRepresentation g) (𝔩 : SiegelGeometry.Lie (g + r)) : RootCorootAxioms B.LieDirectSumDecomposition.n := (exi_101 𝔩).toSubmodule.comap B.ρ
def affine_lie_morphism_of_torsion_fixed (l : B.L r) : RootCorootAxioms B.E.n := l.2 ⊓ bilinear_operation_bound (B.e ∘ .inl) (det_rename_update_eq_update_row B l.1)
theorem matrix_subspace_mono_1 (h : 𝔩 ≤ 𝔨) : det_rename_update_eq_update_row B 𝔩 ≤ det_rename_update_eq_update_row B 𝔨 := fun _ u => annihilator_bound_mono_2 h u
theorem affine_lie_morphism_mono_1 (h : l ≤ k) : affine_lie_morphism_of_torsion_fixed l ≤ affine_lie_morphism_of_torsion_fixed k := inf_le_inf h.2 fun _ u => matrix_subspace_mono_1 h.1 u
theorem lie_filtration_coordinate : B.image_kernel_factorizations x ∘ (B.e ∘ .inl) = B.π (local_component_lifting x.1) := block_projection_1 _ _
theorem indexed_comap_inf_mem (h : T ∈ theta_coordinate_value_pow_four_transform g r) : B.π (local_component_lifting T) ∈ B.LieDirectSumDecomposition.X := B.real_bound_of_theta_relations.2.2.2.2.1.mapsTo h.2
theorem image_mem_iff_of_transform (h : x ∈ B.X r) : B.image_kernel_factorizations x ∈ B.E.X := (B.prod_map_permuted_ratio.2.1 _ _).2 ⟨indexed_comap_inf_mem h.1, h.2⟩
theorem mem_of_image_kernel (h : x.1 ∈ theta_coordinate_value_pow_four_transform g r) (h' : B.image_kernel_factorizations x ∈ B.E.X) : x ∈ B.X r := ⟨h, ((B.prod_map_permuted_ratio.2.1 _ _).1 h').2⟩
variable (a : EmbeddingWeightHypotheses)
include a
theorem twice_valuation_bound_eq_lift_add_finrank (p : ∀ A ∈ l.1, rational_block_condition A) : dyadic_quadratic_valuation_bound l x = is_admissible_matrix.dyadic_quadratic_valuation_bound (l.1 ⊓ o153732 g r) x.1 + B.E.dyadic_quadratic_valuation_bound (affine_lie_morphism_of_torsion_fixed l) (B.image_kernel_factorizations x) := by
  rw [dyadic_quadratic_valuation_bound, affine_lie_morphism_of_torsion_fixed, ← Submodule.span_eq (bilinear_operation_bound _ _)]
  exact congrArg (fun S => _ + B.E.dyadic_quadratic_valuation_bound (l.2 ⊓ Submodule.span ℚ S) (B.image_kernel_factorizations x)) (Set.ext fun _ => (common_denominator_congruence a p).symm)
theorem valuation_bound_eq_of_restriction (h : is_admissible_matrix.lie_subspace_compatible 𝔩 T) (w : T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T) : is_admissible_matrix.dyadic_quadratic_valuation_bound (𝔩 ⊓ o153732 g r) T' = is_admissible_matrix.dyadic_quadratic_valuation_bound (𝔩 ⊓ o153732 g r) T := by
  obtain ⟨h', -, m⟩ := (a.l.analytic_continuity_2 g r 𝔩 T h).2.1 T' w
  obtain ⟨n, e, s⟩ := lie_subspace_compatible_lift a h
  have e' := (lie_subspace_compatible_lift a h').2.1
  have := ((a.G.f.siegel_polynomial_continuity g _ _ n).2.1 _ (s T' w)).2.2
  omega
theorem witt_lift_sequence (s : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲) (h : T ∈ theta_coordinate_value_pow_four_transform g r) : is_admissible_matrix.SmallRangeSequence (is_admissible_matrix.witt_lie_lift 𝔲 T) T := (((a.l.module_condition_1 g r).2.2 T h).2.2.2.2.2 𝔲 s).1
theorem analytic_set_eq_inter (h : lie_subspace_compatible l x) (h' : lie_subspace_compatible k x) : lie_subspace_compatible (l ⊓ k) x ∧ analytic_sequence_of_auxiliary_hypotheses (l ⊓ k) x = analytic_sequence_of_auxiliary_hypotheses l x ∩ analytic_sequence_of_auxiliary_hypotheses k x := by
  obtain ⟨n, e, -⟩ := (a.l.analytic_continuity_2 g r _ _ h.1).2.2.2.1 _ h'.1
  exact ⟨⟨n, lie_subspace_compatible_inf h.2 h'.2⟩, Set.ext fun z => ⟨fun u => ⟨⟨(e.le u.1).1, auxiliary_set_mono inf_le_left u.2⟩, (e.le u.1).2,
    auxiliary_set_mono inf_le_right u.2⟩, fun u => ⟨e.ge ⟨u.1.1, u.2.1⟩, u.1.2.1, derivation_residue_inf.ge ⟨u.1.2.2, u.2.2.2⟩⟩⟩⟩
variable (d : form_zero_locus_characterization)
include d
theorem lie_compatibility_and_bound_decomposition (h : is_admissible_matrix.lie_subspace_compatible 𝔩 T) : B.LieDirectSumDecomposition.lie_subspace_compatible (det_rename_update_eq_update_row B 𝔩) (B.π (local_component_lifting T)) ∧
    is_admissible_matrix.dyadic_quadratic_valuation_bound 𝔩 T = is_admissible_matrix.dyadic_quadratic_valuation_bound (𝔩 ⊓ o153732 g r) T + B.LieDirectSumDecomposition.dyadic_quadratic_valuation_bound (det_rename_update_eq_update_row B 𝔩) (B.π (local_component_lifting T)) ∧
    ∀ T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T, B.π (local_component_lifting T') ∈ B.LieDirectSumDecomposition.analytic_sequence_of_auxiliary_hypotheses (det_rename_update_eq_update_row B 𝔩) (B.π (local_component_lifting T)) := by
  obtain ⟨n, e, s⟩ := lie_subspace_compatible_lift a h
  obtain ⟨d1, d2, d3⟩ := ((d g _ _ _ B.real_bound_of_theta_relations).2 _ n.1).2 _ n.2.1
  exact ⟨d1.1 n, e.trans (congrArg _ d3), fun T' u => d2.le ⟨_, s T' u, rfl⟩⟩
theorem orthogonal_splitting_projection_mem (s : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲) (h : T ∈ theta_coordinate_value_pow_four_transform g r) : det_rename_update_eq_update_row B (is_admissible_matrix.witt_lie_lift 𝔲 T) = B.LieDirectSumDecomposition.subobject_of_weighted_submodule (B.π (local_component_lifting T)) := by
  rw [det_rename_update_eq_update_row, lifted_component_subobject a s h, ((d g _ _ _ B.real_bound_of_theta_relations).2 (local_component_lifting T) h.2).1]
theorem mem_analytic_sequence_of_period_eq (h : T ∈ theta_coordinate_value_pow_four_transform g r) {y} (hy : y ∈ B.LieDirectSumDecomposition.X) :
    ∃ T', B.π (local_component_lifting T') = y ∧ ∀ 𝔩, is_admissible_matrix.lie_subspace_compatible 𝔩 T → y ∈ B.LieDirectSumDecomposition.analytic_sequence_of_auxiliary_hypotheses (det_rename_update_eq_update_row B 𝔩) (B.π (local_component_lifting T)) → T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T := by
  obtain ⟨τ, s, rfl⟩ := B.real_bound_of_theta_relations.2.2.2.2.1.surjOn hy
  obtain ⟨T', rfl, k⟩ := lift a h s
  refine ⟨T', rfl, fun 𝔩 n u => k 𝔩 n ?_⟩
  obtain ⟨τ, v, e⟩ := (((d g _ _ _ B.real_bound_of_theta_relations).2 (local_component_lifting T) h.2).2 _ (upper_half_plane_of_block_condition a n.2.1)).2.1.ge u
  rwa [← B.real_bound_of_theta_relations.2.2.2.2.1.injOn v.1 s e]
theorem exists_kernel_factorization_preimage (h : lie_subspace_compatible l x) : B.E.lie_subspace_compatible (affine_lie_morphism_of_torsion_fixed l) (B.image_kernel_factorizations x) ∧ (∀ z ∈ analytic_sequence_of_auxiliary_hypotheses l x, B.image_kernel_factorizations z ∈ B.E.analytic_sequence_of_auxiliary_hypotheses (affine_lie_morphism_of_torsion_fixed l) (B.image_kernel_factorizations x)) ∧
    ∀ y ∈ B.E.analytic_sequence_of_auxiliary_hypotheses (affine_lie_morphism_of_torsion_fixed l) (B.image_kernel_factorizations x), ∃ z ∈ analytic_sequence_of_auxiliary_hypotheses l x, B.image_kernel_factorizations z = y := by
  obtain ⟨n, -, s⟩ := lie_compatibility_and_bound_decomposition (B := B) a d h.1
  refine ⟨lie_subspace_compatible_inf h.2 ((finite_witnesses_inl B.prod_map_permuted_ratio).exists_spanning_field_generators h.2.1 (by rwa [lie_filtration_coordinate])), fun z u => ⟨u.2.1, derivation_residue_inf.ge ⟨u.2.2, mem_pullback_iff_comp.2 ?_⟩⟩, fun y u => ?_⟩
  · rw [Pi.sub_comp, lie_filtration_coordinate, lie_filtration_coordinate]; exact (s _ u.1).2
  · obtain ⟨y, y', rfl⟩ := exists_frame_coordinates B.e y
    have v := ((B.prod_map_permuted_ratio.2.1 _ _).1 u.1).1
    obtain ⟨T', rfl, k⟩ := mem_analytic_sequence_of_period_eq a d h.1.1 v
    have w := mem_pullback_iff_comp.1 (derivation_residue_inf.le u.2).2
    rw [Pi.sub_comp, lie_filtration_coordinate, block_projection_1] at w
    exact ⟨(T', y'), ⟨k _ h.1 ⟨v, w⟩, auxiliary_set_mono inf_le_left u⟩, rfl⟩
theorem lie_lift_dimension_estimate (s : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲) (h : x ∈ B.X r) : dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 x) x = is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift 𝔲 x.1 ⊓ o153732 g r) x.1 + B.E.sd (B.image_kernel_factorizations x) := by
  have := (finite_witnesses_inl B.prod_map_permuted_ratio).subobject_of_weighted_submodule (y := B.image_kernel_factorizations x) (lie_filtration_coordinate (x := x) ▸ indexed_comap_inf_mem h.1)
  rw [lie_filtration_coordinate, ← orthogonal_splitting_projection_mem a d s h.1] at this
  rw [twice_valuation_bound_eq_lift_add_finrank a (witt_lift_sequence a s h.1).2.1, show affine_lie_morphism_of_torsion_fixed (witt_lie_lift 𝔲 x) = B.E.subobject_of_weighted_submodule (B.image_kernel_factorizations x) from inf_eq_left.2 this]
  rfl
variable (y : LieHeightHypotheses)
include y
theorem projection_lift_compatible (h : is_admissible_matrix.lie_subspace_compatible 𝔩 T) (h' : is_admissible_matrix.lie_subspace_compatible 𝔨 T) :
    B.LieDirectSumDecomposition.dyadic_quadratic_valuation_bound (det_rename_update_eq_update_row B (𝔩 ⊓ 𝔨)) (B.π (local_component_lifting T)) = B.LieDirectSumDecomposition.dyadic_quadratic_valuation_bound (det_rename_update_eq_update_row B 𝔩 ⊓ det_rename_update_eq_update_row B 𝔨) (B.π (local_component_lifting T)) := by
  obtain ⟨n, e, -⟩ := (a.l.analytic_continuity_2 g r _ _ h).2.2.2.1 _ h'
  obtain ⟨n', -, s⟩ := lie_compatibility_and_bound_decomposition (B := B) a d n
  refine le_antisymm (dyadic_bound_mono (le_inf (matrix_subspace_mono_1 inf_le_left) (matrix_subspace_mono_1 inf_le_right)))
    ((y.polynomial_continuity_2 _ _ _ (lie_subspace_compatible_inf (lie_compatibility_and_bound_decomposition a d h).1 (lie_compatibility_and_bound_decomposition a d h').1)).2.1 _ n' fun v u => ?_).1
  obtain ⟨T', rfl, k⟩ := mem_analytic_sequence_of_period_eq a d h.1 u.1
  exact s T' (e.ge ⟨k _ h (auxiliary_set_mono inf_le_left u), k _ h' (auxiliary_set_mono inf_le_right u)⟩)
theorem dyadic_bound_on_intersection (h : is_admissible_matrix.lie_subspace_compatible 𝔩 T) (s : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲) : is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift 𝔲 T) T = is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift 𝔲 T ⊓ o153732 g r) T + B.LieDirectSumDecomposition.sd (B.π (local_component_lifting T)) ∧
    is_admissible_matrix.dyadic_quadratic_valuation_bound (𝔩 ⊓ is_admissible_matrix.witt_lie_lift 𝔲 T) T = is_admissible_matrix.dyadic_quadratic_valuation_bound (𝔩 ⊓ is_admissible_matrix.witt_lie_lift 𝔲 T ⊓ o153732 g r) T + B.LieDirectSumDecomposition.dyadic_quadratic_valuation_bound (det_rename_update_eq_update_row B 𝔩 ⊓ B.LieDirectSumDecomposition.subobject_of_weighted_submodule (B.π (local_component_lifting T))) (B.π (local_component_lifting T)) := by
  have m := (witt_lift_sequence a s h.1).exists_spanning_field_generators a.l
  rw [IsHypersurfacePresentation.sd, ← orthogonal_splitting_projection_mem a d s h.1, ← projection_lift_compatible a d y h m]
  exact ⟨(lie_compatibility_and_bound_decomposition a d m).2.1, (lie_compatibility_and_bound_decomposition a d (lie_subspace_compatible_inf_1 a h m)).2.1⟩
theorem valuation_bound_inf_1 (B : PeriodDomainRepresentation g) (h : is_admissible_matrix.lie_subspace_compatible 𝔩 T) (w : T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T) (u : bounded_doubled_coordinates g 𝔲 ≤ 𝔩) (u' : bounded_doubled_coordinates g h_arg_533 ≤ 𝔩) :
    is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift h_arg_533 T' ⊓ o153732 g r) T' + is_admissible_matrix.dyadic_quadratic_valuation_bound (𝔩 ⊓ is_admissible_matrix.witt_lie_lift 𝔲 T ⊓ o153732 g r) T =
      is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift 𝔲 T ⊓ o153732 g r) T + is_admissible_matrix.dyadic_quadratic_valuation_bound (𝔩 ⊓ is_admissible_matrix.witt_lie_lift h_arg_533 T' ⊓ o153732 g r) T' := by
  obtain ⟨n, -, s⟩ := lie_compatibility_and_bound_decomposition (B := B) a d h
  have e1 := witt_lie_lift_apply a h w u u'
  have e2 := valuation_bound_le_dimension_add y n (s T' w)
  have spe_100 := dyadic_bound_on_intersection (B := B) a d y h (exists_orthogonal_matrix_splitting a fun A v => h.2.1 A (u v)).2
  have finite_prime_condition_of_max_valuation_diff := dyadic_bound_on_intersection (B := B) a d y ((a.l.analytic_continuity_2 g r 𝔩 T h).2.1 T' w).1 (exists_orthogonal_matrix_splitting a fun A v => h.2.1 A (u' v)).2
  omega
end
open PeriodDomainRepresentation

theorem analytic_of_height_hypotheses_1 (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (d : form_zero_locus_characterization) : analytic_regularity_hypothesis_3 := fun g r B => by
  refine ⟨fun 𝔲 s x h => ?_, fun l x => ⟨fun h => ⟨⟨h.1.exists_spanning_field_generators a.l, lie_compatible_of_small_range h.2⟩, fun z => and_congr h.1.mem_auxiliary_sequence_of_small_range
    ⟨fun u => ⟨u.1, h.2.2.1, by simpa using add_mem u.2 h.2.2.2⟩, fun u => ⟨u.1, sub_mem u.2.2 h.2.2.2⟩⟩⟩, fun h =>
    ⟨⟨is_admissible_matrix.mem_analytic_sequence_of_transform _ h.1.1, h.2.1, by simp⟩, fun z u => mem_of_image_kernel u.1.1 u.2.1, fun z u => ?_, fun k h' => ?_⟩⟩⟩
  · obtain ⟨m, n, e, -⟩ := ((a.l.module_condition_1 g r).2.2 _ h.1).2.2.2.2.2 𝔲 s
    refine ⟨⟨m, small_range_sequence_of_det (image_mem_iff_of_transform h)⟩, ⟨n, bot_lie_subspace_properties (image_mem_iff_of_transform h)⟩, ?_, ?_⟩
    · rw [twice_valuation_bound_eq_lift_add_finrank a n.2.1, affine_lie_morphism_of_torsion_fixed, bot_inf_eq, quadratic_valuation_bot, inf_eq_left.2 (exists_orthogonal_matrix_splitting a n.2.1).1]; exact e
    · rw [lie_lift_dimension_estimate a d s h, (lie_subspace_compatible_lift a (m.exists_spanning_field_generators a.l)).2.1, lifted_component_subobject a s h.1, SiegelGeometry.sd]; omega
  · obtain ⟨n, e, -⟩ := (a.l.analytic_continuity_2 g r _ _ h.1).2.1 _ u.1
    obtain ⟨f1, f2, -⟩ := exists_kernel_factorization_preimage a d h
    have m := ((y.polynomial_continuity_2 _ _ _ f1).1 _ (f2 z u)).2
    have m' := valuation_bound_eq_of_restriction a h.1 u.1
    refine ⟨⟨n, ((y.polynomial_continuity_2 _ _ _ h.2).1 _ u.2).1⟩, Set.ext fun w => and_congr (by rw [e]) (and_congr_right fun _ =>
      ⟨fun v => by simpa using add_mem v u.2.2, fun v => by simpa using sub_mem v u.2.2⟩),
      by rw [twice_valuation_bound_eq_lift_add_finrank a h.1.2.1, twice_valuation_bound_eq_lift_add_finrank a h.1.2.1, m, m'], fun 𝔲 v => ?_⟩
    have s := (exists_orthogonal_matrix_splitting a fun A t => h.1.2.1 A (v t)).2
    rw [lie_lift_dimension_estimate a d s (mem_of_image_kernel u.1.1 u.2.1), lie_lift_dimension_estimate a d s (mem_of_image_kernel h.1.1 h.2.1), twice_valuation_bound_eq_lift_add_finrank a h.1.2.1,
      twice_valuation_bound_eq_lift_add_finrank a (l := l ⊓ witt_lie_lift 𝔲 x) fun A t => h.1.2.1 A t.1]
    have e1 : _ + is_admissible_matrix.dyadic_quadratic_valuation_bound ((l ⊓ witt_lie_lift 𝔲 x).1 ⊓ o153732 g r) x.1 = _ := valuation_bound_inf_1 a d y B h.1 u.1 v v
    have e2 := valuation_bound_le_dimension_add y f1 (f2 z u)
    have spe_100 := is_admissible_matrix.dyadic_bound_mono (inf_le_inf_right (o153732 g r) (inf_le_left (a := l.1) (b := is_admissible_matrix.witt_lie_lift 𝔲 z.1))) z.1
    have finite_prime_condition_of_max_valuation_diff := dyadic_bound_mono (y := B.image_kernel_factorizations z) (inf_le_left (a := affine_lie_morphism_of_torsion_fixed l) (b := B.E.subobject_of_weighted_submodule (B.image_kernel_factorizations z)))
    have integral_polynomial_hypothesis_of_aux_conditions : B.E.dyadic_quadratic_valuation_bound (affine_lie_morphism_of_torsion_fixed (l ⊓ witt_lie_lift 𝔲 x)) (B.image_kernel_factorizations x) ≤ B.E.dyadic_quadratic_valuation_bound (affine_lie_morphism_of_torsion_fixed l ⊓ B.E.subobject_of_weighted_submodule (B.image_kernel_factorizations x)) (B.image_kernel_factorizations x) :=
      dyadic_bound_mono (le_inf (affine_lie_morphism_mono_1 inf_le_left) fun _ t => t.1.2)
    omega
  · obtain ⟨n, e⟩ := analytic_set_eq_inter a h h'
    obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_kernel_factorization_preimage a d h
    obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := exists_kernel_factorization_preimage a d n
    have e1 : is_admissible_matrix.dyadic_quadratic_valuation_bound ((l ⊓ k).1 ⊓ o153732 g r) x.1 ≤ _ := is_admissible_matrix.dyadic_bound_mono (inf_le_inf_right (o153732 g r) (inf_le_left (a := l.1) (b := k.1))) x.1
    have e2 := dyadic_bound_mono (y := B.image_kernel_factorizations x) (affine_lie_morphism_mono_1 (inf_le_left (a := l) (b := k)))
    have q : ∀ T, is_admissible_matrix.lie_subspace_compatible l.1 T → is_admissible_matrix.lie_subspace_compatible k.1 T → (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses l.1 T ∩ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (o153732 g r) T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses k.1 T ↔
        is_admissible_matrix.dyadic_quadratic_valuation_bound (l.1 ⊓ o153732 g r) T ≤ is_admissible_matrix.dyadic_quadratic_valuation_bound ((l ⊓ k).1 ⊓ o153732 g r) T) := fun T s t => by
      obtain ⟨s', e, -⟩ := (a.l.analytic_continuity_2 g r _ _ s).2.2.2.1 _ (lie_subspace_compatible_of_mem_1 a s.1)
      rw [← e, ((a.l.analytic_continuity_2 g r _ _ s').2.2.2.1 _ t).2.2.2.1, inf_right_comm]; rfl
    rw [twice_valuation_bound_eq_lift_add_finrank a h.1.2.1, twice_valuation_bound_eq_lift_add_finrank a n.1.2.1]
    refine ⟨n, e, by omega, fun s => add_le_add ((q _ h.1 h'.1).1 fun T u => (@s (T, x.2) ⟨u.1, ?_⟩).1)
      ((y.polynomial_continuity_2 _ _ _ f1).2.1 _ g1 fun v u => ?_).1, fun s z u => ?_⟩
    · have := ((lie_compatibility_and_bound_decomposition (B := B) a d (lie_subspace_compatible_of_mem_1 a h.1.1)).2.2 T u.2).2
      rw [show det_rename_update_eq_update_row B (o153732 g r) = ⊥ from le_bot_iff.1 fun b t => B.real_bound_of_theta_relations.1 (((LieSubalgebra.mem_bot _).1
        (annihilator_le_subalgebra a (annihilator_bound_mono_2 (orbit_count_le_card_sl a) t))).trans B.ρ.map_zero.symm), eq_zero_of_mem_bot_residue] at this
      rw [show B.image_kernel_factorizations (T, x.2) = B.image_kernel_factorizations x from congrArg (fib_100.thi_100 B.e · x.2) (sub_eq_zero.1 this)]
      exact ⟨h.2.1, by simp⟩
    · obtain ⟨z, t, rfl⟩ := map_ring_bifiltration_exp_mul_exp v u
      exact g2 z (e.ge ⟨t, s t⟩)
    · have v := (((y.polynomial_continuity_2 _ _ _ g1).2.1 _ f1 (auxiliary_set_mono (affine_lie_morphism_mono_1 inf_le_left))).2 (by omega)).ge (f2 z u)
      obtain ⟨w, t, c⟩ := lift_compatibility_of_intertwining _ v
      obtain ⟨t1, t2⟩ := e.le t
      obtain ⟨n1, c1, -⟩ := (a.l.analytic_continuity_2 g r _ _ h.1).2.1 _ t1.1
      obtain ⟨power_growth_estimate_of_le_pow, c2, -⟩ := (a.l.analytic_continuity_2 g r _ _ h'.1).2.1 _ t2.1
      refine ⟨c2.le ((q _ n1 power_growth_estimate_of_le_pow).2 (by rw [valuation_bound_eq_of_restriction a h.1 t1.1, valuation_bound_eq_of_restriction a n.1 t.1]; omega) ⟨c1.ge u.1, analytic_sequence_of_component a t.1.1 u.1.1
        (B.real_bound_of_theta_relations.2.2.2.2.1.injOn u.1.1.2 t.1.1.2 ?_)⟩), c ▸ t2.2⟩
      exact lie_filtration_coordinate.symm.trans (c ▸ lie_filtration_coordinate)

theorem analytic_bound_of_weights (a : EmbeddingWeightHypotheses) (d : form_zero_locus_characterization) : dyadic_bound_prod_subadditivity := fun g r B l x k h e => by
  have e' : ∀ w, w ∈ derivation_residue_set k ↔ fib_100.thi_100 B.e 0 w ∈ derivation_residue_set l.2 := fun w => by
    simp only [mem_real_span_of_rational_duals, e, integral_realization_map_1, show ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ (0 : complex_coordinate_condition B.LieDirectSumDecomposition.n ℝ) = 0 from fun φ => funext fun _ => φ.map_zero]
  have n : B.D.lie_subspace_compatible k x.2 := ⟨(mem_of_image_kernel h.1.1 h.2.1).2, fun b u c v => (e _).2 (by
    simpa only [B.prod_map_permuted_ratio.1, block_diagonal_mul_vec_1, mulVec_zero] using h.2.2.1 _ ((e b).1 u) _ ((e c).1 v)), fun b u => (e' _).2 (by
    simpa only [image_kernel_factorizations, B.prod_map_permuted_ratio.1, block_diagonal_mul_vec_1, mulVec_zero] using ad_mem_of_mem_derivation_residue h.2.2.2 _ ((e' _).1 (rational_cast_mem_real_span u)))⟩
  obtain ⟨n', m, -⟩ := lie_compatibility_and_bound_decomposition (B := B) a d h.1
  have := function_algebra_obstruction (W := derivation_residue_set (affine_lie_morphism_of_torsion_fixed l) ⊓ B.E.pp (B.image_kernel_factorizations x)) (W₁ := derivation_residue_set (det_rename_update_eq_update_row B l.1) ⊓ B.LieDirectSumDecomposition.pp (B.π (is_admissible_matrix.local_component_lifting x.1))) (W₂ := derivation_residue_set k ⊓ B.D.pp x.2)
    (LinearMap.funLeft ℝ ℝ (B.e ∘ .inl)) (LinearMap.funLeft ℝ ℝ (B.e ∘ .inr))
    (fun w u => ⟨(mem_pullback_iff_comp (w := w)).1 (derivation_residue_inf.le u.1).2, lie_filtration_coordinate (x := x) ▸ (finite_witnesses_inl B.prod_map_permuted_ratio).pp u.2⟩) fun w u v => ⟨by
      obtain ⟨b, c, rfl⟩ := exists_frame_coordinates B.e w
      obtain rfl : b = 0 := (block_projection_1 b c).symm.trans v
      have := (finite_witnesses_comp_inr B.prod_map_permuted_ratio).pp u.2
      rw [image_kernel_factorizations, project_tail_blocks, project_tail_blocks] at this
      show fib_100.thi_100 B.e 0 c ∘ (B.e ∘ .inr) ∈ _
      rw [project_tail_blocks]; exact ⟨(e' c).2 (derivation_residue_inf.le u.1).1, this⟩, eq_zero_of_sum_restrictions v⟩
  rw [finrank_residue_inf_plane (exists_kernel_factorization_preimage a d h).1, finrank_residue_inf_plane n', finrank_residue_inf_plane n] at this
  exact ⟨n, by rw [twice_valuation_bound_eq_lift_add_finrank a h.1.2.1]; omega⟩

theorem analytic_polynomial_of_lie_height (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) : polynomial_analytic_regularity := fun g r B => by
  obtain ⟨m1, dot_product_singleton_words, -⟩ := a.l.coordinate_polynomial_5 g r
  refine ⟨fun l x h => ?_, fun P c₀ c N p => ?_⟩
  · obtain ⟨N, u⟩ := m1 l.1
    obtain ⟨N', v⟩ := (y.count_le_succ_height_mul_pi _ _ _ h.2).1
    exact ⟨max N N', is_admissible_matrix.homogeneous_bound_prod_pow u (le_max_left _ _), N', le_max_right _ _, v⟩
  · obtain ⟨𝒩, f, k⟩ := dot_product_singleton_words c N p
    refine ⟨𝒩 ×ˢ ⋃ N' ∈ Set.Iic N, {U | B.E.subalgebra_compatibility U N' ∧ ∃ y, B.E.CompatibleValuationFamily P c y ∧ B.E.lie_subspace_compatible U y},
      f.prod ((Set.finite_Iic N).biUnion fun N' _ => y.find _ P c N' p), fun l x u ⟨s, N', s', t⟩ => ?_⟩
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := k l.1 x.1 u.1 s
    refine ⟨fun h => ⟨shifted_commutator_sandwich_eq_zero h.1, Set.mem_biUnion s' ⟨t, _, u.2.2, lie_compatible_of_small_range h.2⟩⟩, fun h => ?_⟩
    obtain ⟨𝔩, v1, v2, v3, le_mul_pow_succ_of_div_le⟩ := mul_106 h.1
    exact ⟨(𝔩, l.2), ⟨v1, Set.mem_biUnion s' ⟨t, _, u.2.2, h.2⟩⟩, v2, rfl, ⟨v3, h.2⟩, le_mul_pow_succ_of_div_le⟩

theorem module_condition_of_polynomial_relation (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (d : form_zero_locus_characterization) : uniform_second_coordinate_uniqueness := by
  rintro g r B E' e' h l 𝔮 h_arg_4013 𝔲 admissible_subobject t x ⟨T', y'⟩ s u q ⟨n, w, q', w', p⟩
  change complex_coordinate_condition B.E.n ℝ at y'
  dsimp only at w q' w' p
  have power_growth_estimate_of_le_pow := ((y.polynomial_continuity_2 _ _ _ n.2).1 _ w').1
  have determinant_product_equations_of_fintype := quadratic_bound_inf_eq_zero w'.1 p
  refine ⟨?_, (valuation_bound_le_dimension_add y n.2 w').trans (by rw [determinant_product_equations_of_fintype, add_zero]), fun x'' v =>
    fiber_point_unique y power_growth_estimate_of_le_pow ⟨v.2.2.2.1.1, by simpa using sub_mem v.2.2.2.1.2 w'.2⟩ p v.2.2.2.2⟩
  have u₁ := s.le.2.2.2.trans inf_le_right
  obtain ⟨c₁, s₁⟩ := exists_orthogonal_matrix_splitting a fun A v => n.1.2.1 A (u₁ v)
  have s₀ := (exists_orthogonal_matrix_splitting a fun A v => n.1.2.1 A (u v)).2
  have n1 := ((a.l.analytic_continuity_2 g r _ _ n.1).2.1 _ w).1
  have m := (witt_lift_sequence a s₀ n.1.1).exists_spanning_field_generators a.l
  obtain ⟨p1, -, p2⟩ := lie_compatibility_and_bound_decomposition (B := B) a d n.1
  have e1 := (a.l.modular_compatibility_1 g r _ _ _ _ _ _ _ s u q w q').1
  have e2 := witt_lie_lift_apply a n.1 w u u₁
  have spe_100 : _ + is_admissible_matrix.dyadic_quadratic_valuation_bound ((l ⊓ witt_lie_lift 𝔲 x).1 ⊓ o153732 g r) x.1 = _ := valuation_bound_inf_1 a d y B n.1 w u u₁
  have finite_prime_condition_of_max_valuation_diff := (dyadic_bound_on_intersection (B := B) a d y n1 s₁).2
  have integral_polynomial_hypothesis_of_aux_conditions : _ ≤ is_admissible_matrix.dyadic_quadratic_valuation_bound (l.1 ⊓ is_admissible_matrix.witt_lie_lift admissible_subobject T' ⊓ o153732 g r) T' := (((a.l.module_condition_1 g r).2.2 _ w.1).2.2.2.2.2 _ s₁).2.2.1.ge.trans
    (is_admissible_matrix.dyadic_bound_mono (le_inf (le_inf u₁ le_sup_right) c₁) T')
  have G : B.image_kernel_factorizations x ∘ fib_100.thi_100 e' (B.e ∘ .inl) id = fib_100.thi_100 e' (B.π (is_admissible_matrix.local_component_lifting x.1)) (B.image_kernel_factorizations x) := by rw [integral_realization_map_1, lie_filtration_coordinate]; rfl
  have extend_with_witnesses := (h.2.1 _ _).2 ⟨p1.1, n.2.1⟩
  have G2 := (h.2.1 _ _).2 ⟨indexed_comap_inf_mem w.1, w'.1⟩
  have transfer_invariant_valuation_predicate := fun V => quadratic_bound_inf_le (V := V) (finite_relations_of_frame_change h (finite_witnesses_inl B.prod_map_permuted_ratio)) (finite_witnesses_comp_inr h) (fun i => frame_right_apply i) n.2.1 (G ▸ extend_with_witnesses)
  rw [G] at transfer_invariant_valuation_predicate
  have eval_zero_combination_eq_sq := valuation_bound_le_dimension_add y (lie_subspace_compatible_inf ((finite_witnesses_inl h).exists_spanning_field_generators extend_with_witnesses (by rwa [block_projection_1])) ((finite_witnesses_comp_inr h).exists_spanning_field_generators extend_with_witnesses (by rw [project_tail_blocks]; exact n.2)))
    ⟨G2, derivation_residue_inf.ge ⟨mem_pullback_iff_comp.2 (by rw [Pi.sub_comp, block_projection_1, block_projection_1]; exact (p2 _ w).2), mem_pullback_iff_comp.2 (by rw [Pi.sub_comp, project_tail_blocks, project_tail_blocks]; exact w'.2)⟩⟩
  have h_loc_14860 : E'.sd (fib_100.thi_100 e' (B.π (is_admissible_matrix.local_component_lifting x.1)) (B.image_kernel_factorizations x)) = B.E.sd (B.image_kernel_factorizations x) := by
    simpa only [IsHypersurfacePresentation.sd, bilinear_operation_bound, Submodule.comap_top, top_inf_eq] using transfer_invariant_valuation_predicate ⊤
  rw [transfer_invariant_valuation_predicate, h_loc_14860, dyadic_valuation_bound_eq_zero (y := fib_100.thi_100 e' (B.π (is_admissible_matrix.local_component_lifting T')) y') fun v b c => by
    obtain ⟨b, b'⟩ := derivation_residue_inf.le b
    have evr_100 := mem_pullback_iff_comp.1 (derivation_residue_set_le_iff.2 ((finite_witnesses_inl h).subobject_of_weighted_submodule (by rw [block_projection_1]; exact indexed_comap_inf_mem w.1)) b')
    have blm_100 := mem_pullback_iff_comp.1 (derivation_residue_set_le_iff.2 ((finite_witnesses_comp_inr h).subobject_of_weighted_submodule (by rw [project_tail_blocks]; exact w'.1)) b')
    have c1 := (finite_witnesses_inl h).pp c
    have c2 := (finite_witnesses_comp_inr h).pp c
    rw [block_projection_1] at evr_100 c1
    rw [project_tail_blocks] at blm_100 c2
    exact eq_zero_of_sum_restrictions (eq_zero_of_mem_bot_residue.le (mem_residue_of_mem_period_space (bot_lie_subspace_properties (indexed_comap_inf_mem w.1)) (lie_subspace_compatible_inf (lie_compatibility_and_bound_decomposition a d n1).1 (lie_compatible_of_small_range (small_range_sequence_of_det (indexed_comap_inf_mem w.1)))) bot_le
      (by omega) (derivation_residue_inf.ge ⟨mem_pullback_iff_comp.1 (derivation_residue_inf.le b).1, evr_100⟩) c1)) (eq_zero_of_mem_bot_residue.le (mem_residue_of_mem_period_space (bot_lie_subspace_properties w'.1)
      (lie_subspace_compatible_inf power_growth_estimate_of_le_pow (lie_compatible_of_small_range (small_range_sequence_of_det w'.1))) bot_le (by omega) (derivation_residue_inf.ge ⟨mem_pullback_iff_comp.1 (derivation_residue_inf.le b).2, blm_100⟩) c2)),
    show bilinear_operation_bound (fib_100.thi_100 e' (B.e ∘ .inl) id) (bilinear_operation_bound (e' ∘ .inl) (det_rename_update_eq_update_row B l.1) ⊓ bilinear_operation_bound (e' ∘ .inr) l.2) = affine_lie_morphism_of_torsion_fixed l from Submodule.ext fun b => by
      show (b ∘ fib_100.thi_100 e' (B.e ∘ .inl) id) ∘ (e' ∘ .inl) ∈ det_rename_update_eq_update_row B l.1 ∧ (b ∘ fib_100.thi_100 e' (B.e ∘ .inl) id) ∘ (e' ∘ .inr) ∈ l.2 ↔ _
      rw [integral_realization_map_1, block_projection_1, project_tail_blocks]; exact and_comm] at eval_zero_combination_eq_sq
  have differential_control_of_integrality : B.E.dyadic_quadratic_valuation_bound (affine_lie_morphism_of_torsion_fixed (l ⊓ witt_lie_lift 𝔲 x)) (B.image_kernel_factorizations x) = B.E.dyadic_quadratic_valuation_bound (affine_lie_morphism_of_torsion_fixed l ⊓ B.E.subobject_of_weighted_submodule (B.image_kernel_factorizations x)) (B.image_kernel_factorizations x) := by
    refine le_antisymm (dyadic_bound_mono (le_inf (affine_lie_morphism_mono_1 inf_le_left) fun _ t => t.1.2)) (sandwiched_adjoint_mem fun v b c => ?_)
    obtain ⟨b, b'⟩ := derivation_residue_inf.le b
    have evr_100 := mem_pullback_iff_comp.1 (derivation_residue_set_le_iff.2 ((finite_witnesses_inl B.prod_map_permuted_ratio).subobject_of_weighted_submodule (by rw [lie_filtration_coordinate]; exact p1.1)) b')
    have c1 := (finite_witnesses_inl B.prod_map_permuted_ratio).pp c
    rw [lie_filtration_coordinate] at evr_100 c1
    rw [← orthogonal_splitting_projection_mem a d s₀ n.1.1] at evr_100
    exact derivation_residue_inf.ge ⟨derivation_residue_inf.ge ⟨(derivation_residue_inf.le b).1, b'⟩, mem_pullback_iff_comp.2 (mem_residue_of_mem_period_space (lie_compatibility_and_bound_decomposition a d (lie_subspace_compatible_inf_1 a n.1 m)).1 (lie_subspace_compatible_inf p1 (lie_compatibility_and_bound_decomposition a d m).1)
      (le_inf (matrix_subspace_mono_1 inf_le_left) (matrix_subspace_mono_1 inf_le_right)) (projection_lift_compatible a d y n.1 m).ge (derivation_residue_inf.ge ⟨mem_pullback_iff_comp.1 (derivation_residue_inf.le b).2, evr_100⟩) c1)⟩
  have field_condition_of_matrix_valuation : dyadic_quadratic_valuation_bound (B := B.up h) (witt_lie_lift admissible_subobject (T', y')) (T', y') = is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift admissible_subobject T' ⊓ o153732 g r) T' + E'.sd (fib_100.thi_100 e' (B.π (is_admissible_matrix.local_component_lifting T')) y') :=
    lie_lift_dimension_estimate (B := B.up h) a d s₁ ⟨w.1, w'.1⟩
  rw [field_condition_of_matrix_valuation, lie_lift_dimension_estimate a d s₀ (mem_of_image_kernel n.1.1 n.2.1), twice_valuation_bound_eq_lift_add_finrank a (l := l ⊓ witt_lie_lift 𝔲 x) fun A t => n.1.2.1 A t.1]
  omega
end ArithmeticMatrix.L
