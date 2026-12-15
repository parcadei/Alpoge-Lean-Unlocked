import P.AdditionFormulaDerivatives_M31180

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.prime_bound_condition_1
open Matrix Finset finite_scale_index.has_prescribed_valuation_exponents finite_scale_index.L finite_scale_index.BinaryPolynomial_1.A Polynomial
open RankedValueSpace (root_coordinate_condition_2)
open RankedValueSpace.H (polynomial_relation_of_integral quadratic_form_eq_neg_trace thi_100)
open E (Equ_100)
section
variable {n m : ℕ} {R : Type} [Field R] [CharZero R] {L : IntegralLieBracket n} {L' : IntegralLieBracket m} {v : complex_coordinate_condition n R}
abbrev map_mod_principal (R : Type) [Field R] [CharZero R] (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) R := A.map (Rat.castHom R)
theorem exists_ring_hom_extension_of_integral_2 (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ v = 0) : v = 0 :=
  _root_.funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h φ) i
theorem map_sum_mul_of_mem_subfield (φ : R →ₗ[ℚ] ℚ) (A : Matrix (Fin m) (Fin n) ℚ) (v : complex_coordinate_condition n R) : φ ∘ (map_mod_principal R A *ᵥ v) = A *ᵥ (φ ∘ v) := _root_.funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem map_ad_mul_vec_3 (φ : R →ₗ[ℚ] ℚ) (v : complex_coordinate_condition n R) (a : complex_coordinate_condition n ℚ) : φ ∘ (ad L R v *ᵥ eigenvalue_valuation_eq_of_integral_left_mul R a) = ad L ℚ (φ ∘ v) *ᵥ a := by
  rw [ad_mul_vec_eq_neg_swap, ad_mul_vec_eq_neg_swap _ a, ← map_sum_mul_of_mem_subfield, map_mod_principal, valuation_bound_of_canonical_data]
  exact _root_.funext fun _ => map_neg φ _
theorem reduction_mul_vec (A : Matrix (Fin m) (Fin n) ℚ) (a : complex_coordinate_condition n ℚ) : map_mod_principal R A *ᵥ eigenvalue_valuation_eq_of_integral_left_mul R a = eigenvalue_valuation_eq_of_integral_left_mul R (A *ᵥ a) := (ring_hom_comp_mul_vec (Rat.castHom R) A a).symm
theorem evaluation_extension_eq {A B : Matrix (Fin m) (Fin n) R} (h : ∀ a, A *ᵥ eigenvalue_valuation_eq_of_integral_left_mul R a = B *ᵥ eigenvalue_valuation_eq_of_integral_left_mul R a) : A = B := Matrix.ext fun i j => by
  simpa [mulVec, dotProduct, eigenvalue_valuation_eq_of_integral_left_mul, Pi.single_apply, apply_ite] using congrFun (h (Pi.single j 1)) i
theorem valuation_eigenvalue_add (a b : complex_coordinate_condition n ℚ) : eigenvalue_valuation_eq_of_integral_left_mul R (a + b) = eigenvalue_valuation_eq_of_integral_left_mul R a + eigenvalue_valuation_eq_of_integral_left_mul R b := _root_.funext fun _ => Rat.cast_add _ _
theorem lie_map_intertwines_adjoint {α : Matrix (Fin m) (Fin n) ℚ} (h : ∀ x, α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α) (v : complex_coordinate_condition n R) :
    map_mod_principal R α * ad L R v = ad L' R (map_mod_principal R α *ᵥ v) * map_mod_principal R α := evaluation_extension_eq fun a => sub_eq_zero.1 (exists_ring_hom_extension_of_integral_2 fun φ => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, reduction_mul_vec, show ∀ a b : complex_coordinate_condition m R, φ ∘ (a - b) = φ ∘ a - φ ∘ b from fun _ _ =>
    _root_.funext fun _ => map_sub φ _ _, map_sum_mul_of_mem_subfield, map_ad_mul_vec_3, map_ad_mul_vec_3, map_sum_mul_of_mem_subfield, mulVec_mulVec, h, mulVec_mulVec, sub_self])
theorem valuation_div_lt_one_iff (v : complex_coordinate_condition n R) : ∃ ω : complex_coordinate_condition n R →ₗ[R] R, v ≠ 0 → ∀ t s, ad L R t *ᵥ v = s • v → ω t = s := by
  by_cases h : v = 0
  · exact ⟨0, fun k => (k h).elim⟩
  obtain ⟨j, k⟩ := Function.ne_iff.1 h
  exact ⟨(v j)⁻¹ • LinearMap.proj j ∘ₗ (-(ad L R v).mulVecLin), fun _ t s e => by
    show (v j)⁻¹ * (-(ad L R v *ᵥ t)) j = s
    rw [← ad_mul_vec_eq_neg_swap, e, Pi.smul_apply, smul_eq_mul, mul_comm, mul_inv_cancel_right₀ k]⟩
end
variable {D D' : IsHypersurfacePresentation} {U V 𝔱 : RootCorootAxioms D.n} {x y : complex_coordinate_condition D.n ℝ} {δ : transform_compatible D.n ℚ} {v w : complex_coordinate_condition D.n ℂ}
theorem denominator_matrices_commute (h : U ≤ D.exists_common_valuation_denominator V) : V ≤ D.exists_common_valuation_denominator U := fun a p => mem_matrix_centralizer_iff.2 fun b q => by rw [ad_mul_vec_eq_neg_swap, mem_matrix_centralizer_iff.1 (h q) a p, neg_zero]
theorem sup_le_denominator_closure (a : U ≤ D.exists_common_valuation_denominator U) (b : V ≤ D.exists_common_valuation_denominator V) (c : U ≤ D.exists_common_valuation_denominator V) : U ⊔ V ≤ D.exists_common_valuation_denominator (U ⊔ V) :=
  sup_le (denominator_matrices_commute (sup_le a (denominator_matrices_commute c))) (denominator_matrices_commute (sup_le c b))
theorem common_denominator_subobject : D.Sub (D.exists_common_valuation_denominator U) := fun a p b q => mem_matrix_centralizer_iff.2 fun c r => by
  rw [exists_section_derivative_matrix, mem_matrix_centralizer_iff.1 p c r, mem_matrix_centralizer_iff.1 q c r, ad_zero_2, zero_mulVec, mulVec_zero, add_zero]
theorem mem_complexification_mono (h : U ≤ V) : exists_uniform_bound_of_small_sq_integral U ≤ exists_uniform_bound_of_small_sq_integral V := fun _ p => mem_cell_iff_scaled_bounds.2 fun φ => h (mem_cell_iff_scaled_bounds.1 p φ)
theorem complexification_mem_extended_subspace {a} (h : a ∈ U) : eigenvalue_valuation_eq_of_integral_left_mul ℂ a ∈ exists_uniform_bound_of_small_sq_integral U := Submodule.subset_span ⟨a, h, rfl⟩
theorem mem_sup_iff_sub_mem : exists_uniform_bound_of_small_sq_integral (U ⊔ V) ≤ exists_uniform_bound_of_small_sq_integral U ⊔ exists_uniform_bound_of_small_sq_integral V := linear_map_mem_of_span fun _ h => by
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 h
  exact valuation_eigenvalue_add (R := ℂ) a b ▸ Submodule.add_mem_sup (complexification_mem_extended_subspace p) (complexification_mem_extended_subspace q)
theorem adjoint_vanishes_on_orthogonal (h : U ≤ D.exists_common_valuation_denominator V) (a : v ∈ exists_uniform_bound_of_small_sq_integral V) (b : w ∈ exists_uniform_bound_of_small_sq_integral U) : ad D.L ℂ v *ᵥ w = 0 :=
  linear_map_mem_of_span (W := LinearMap.ker (ad D.L ℂ v).mulVecLin) (fun c p => exists_ring_hom_extension_of_integral_2 fun φ => (map_ad_mul_vec_3 φ v c).trans (mem_matrix_centralizer_iff.1 (h p) _ (mem_cell_iff_scaled_bounds.1 a φ))) b
theorem commute_of_linear_images (h : ad D.L ℂ v *ᵥ w = 0) : Commute (ad D.L ℂ v) (ad D.L ℂ w) := sub_eq_zero.1 (by rw [← ad_mul_vec_eq_commutator, h, ad_zero_2])
theorem compatible_lattice_action_lift (h : D.aev_100 U = ⊥) : U ≤ D.exists_common_valuation_denominator U := fun a p => mem_matrix_centralizer_iff.2 fun b q => h.le (Submodule.subset_span ⟨b, q, a, p, rfl⟩)
theorem exists_field_containing_roots (mt : root_coordinate_condition_2 D 𝔱 x) : D.complex_matrix_function_condition x :=
  have l : D.subobject_of_weighted_submodule x ≤ 𝔱 := sInf_le mt.1.2
  ⟨mt.1.1, Submodule.span_eq_bot.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact (mt.2 b).1 (l q) a (l p))⟩
def matrix_point_compatibility (x : complex_coordinate_condition D.n ℝ) (W : WeightedIrreducibilityBounds D.n ℂ) : Prop := W ≤ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x) ∧ ∀ (ι : Type) [Fintype ι] (m : ι → ℚ) (w : ι → complex_coordinate_condition D.n ℂ)
  (ω : ι → complex_coordinate_condition D.n ℂ →ₗ[ℂ] ℂ), (∀ i, m i ≠ 0 → w i ≠ 0 ∧ ∀ z ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x), ad D.L ℂ z *ᵥ w i = ω i z • w i) →
    W ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω i) → exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x) ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω i)
theorem matrix_compatibility_of_analytic {W} (c : D.complex_matrix_function_condition x) (h : weighted_coordinate_condition x W) : matrix_point_compatibility x W := ⟨h.1, fun ι _ m w ω a b z p => by
  let e := (Fintype.equivFin {i // m i ≠ 0}).symm
  obtain ⟨d, A, -, d0, q, -⟩ := fib_100.exists_common_denominator_pair (fun j => m (e j)) (fun j => m (e j))
  have k : ∀ z, ∑ j, A j * ω (e j) z = d * (∑ i, (m i : ℂ) • ω i) z := fun z => by
    rw [LinearMap.sum_apply, mul_sum]
    refine Fintype.sum_of_injective (fun j => (e j).1) (Subtype.val_injective.comp e.injective) _ _ (fun i r => ?_) fun j => ?_
    · simp [show m i = 0 from by_contra fun s => r ⟨e.symm ⟨i, s⟩, by simp⟩]
    · have : (A j : ℂ) = d * m (e j) := by exact_mod_cast (congrFun q j : (A j : ℚ) = d * m (e j))
      rw [this, mul_assoc]; rfl
  have finite_type_countable_fibre_relations : adjoint_conjugate_bracket_coordinates x = D.subobject_of_weighted_submodule x := inf_eq_left.2 (compatible_lattice_action_lift c.2)
  have := h.2 _ A _ _ (fun j => finite_type_countable_fibre_relations ▸ a _ (e j).2) (fun z p => by
    rw [k, sup_le b (linear_map_mem_of_span fun a r => by rw [c.2.le r]; exact (_root_.funext fun _ => Rat.cast_zero : eigenvalue_valuation_eq_of_integral_left_mul ℂ 0 = 0) ▸ zero_mem _) p.2, mul_zero]) z (finite_type_countable_fibre_relations ▸ p)
  exact (mul_eq_zero.1 ((k z).symm.trans this)).resolve_left (Nat.cast_ne_zero.2 d0.ne')⟩
theorem both {l : ℕ} [Fact l.Prime] (eta_100 : polynomial_relation_condition_18) (P : PadicComplexValuation l) (integral_base_of_positive_level : fib_100.multivariate_polynomial_condition_29) (fin : complex_family_condition) {C : D.LevelIndexedCoordinateFamily} {C' : D'.LevelIndexedCoordinateFamily} {k k' : Equ_100} {y'}
    (h : C.GeneratedFunctionAlgebra k y) (h' : C'.GeneratedFunctionAlgebra k' y') {W} (H : ∀ σ g X g' X', PlaneCurveParametrizationData C y σ g X → PlaneCurveParametrizationData C' y' σ g' X' → P.j ∘ X' ∈ lie_residual_commutes C' k' y' P → P.j ∘ X ∈ W) :
    lie_residual_commutes C k y P ≤ W := by
  obtain ⟨E, f, a, b⟩ := deep eta_100 P integral_base_of_positive_level fin h'
  have := h.2.1
  rw [← residual_independent_of_field eta_100 P (le_sup_left : k ≤ k ⊔ E)]
  refine parametrization_le_iff.2 fun σ g X s r => ?_
  obtain ⟨g', X', r'⟩ := b σ fun c p => s c ((le_sup_right : E ≤ k ⊔ E) p)
  exact H σ g X g' X' r r' (parametrization_le_iff.1 le_rfl σ g' X' (fun c p => s c ((le_sup_right : E ≤ k ⊔ E) (a p))) r')
def IsScaledOrthogonalProjection (π : transform_compatible D.n ℂ) : Prop := π * π = π ∧ ∀ σ : InvariantTensorStabilizer, (π.map σ)ᵀ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * (π.map σ).map (starRingEnd ℂ)
theorem valuation_comparison_of_linear_forms (sep : integer_polynomial_root_and_separation_bounds) (weighted_projectors_mul_inverse : field_extension_polynomial_condition) (mt : root_coordinate_condition_2 D 𝔱 x) : ∃ (S : Finset ℂ) (f : ℂ → transform_compatible D.n ℂ) (ω : ℂ → complex_coordinate_condition D.n ℂ →ₗ[ℂ] ℂ) (r : ℂ → ℕ),
    ∑ b ∈ S, f b = 1 ∧ (∀ b ∈ S, f b ≠ 0 ∧ 0 < r b ∧ (f b).trace = r b ∧ ∀ t ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ad D.L ℂ t * f b = ω b t • f b ∧
      f b * ad D.L ℂ t = ω b t • f b) ∧ ∀ T ⊆ S, IsScaledOrthogonalProjection (∑ b ∈ T, f b) ∧ ∀ Z, (∀ b ∈ T, ∀ c ∈ S, c ∉ T → ∃ t ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ω b t ≠ ω c t ∧
        Commute Z (ad D.L ℂ t)) → Commute (∑ b ∈ T, f b) Z := by
  obtain ⟨δ, sp, -⟩ := sep D 𝔱 x mt
  obtain ⟨ω, _, hω⟩ := tor mt sp
  have K := RankedValueSpace.H.spectral_condition_of_separable_minpoly sp.2.2.1
  have fx : ∀ (R : Type) [Field R] [CharZero R] (t : complex_coordinate_condition D.n R), (∀ φ : R →ₗ[ℚ] ℚ, φ ∘ t ∈ 𝔱) → map_mod_principal R δ *ᵥ t = t := fun R _ _ t p =>
    sub_eq_zero.1 (exists_ring_hom_extension_of_integral_2 fun φ => (_root_.funext fun _ => map_sub φ _ _ : _ = φ ∘ _ - φ ∘ t).trans (by
      rw [map_sum_mul_of_mem_subfield, sp.1.2.2 _ (p φ), sub_self]))
  have nm := (weighted_projectors_mul_inverse D x mt.1.1 δ sp.1.1.1 sp.1.2.1 (fx ℝ x (mem_real_span_of_rational_duals.1 mt.1.2.2))).2.2.1
  have hm : SurjectiveParabolicLieEndomorphism D.L (quadratic_form_eq_neg_trace ℂ δ) := lie_map_intertwines_adjoint sp.1.1.1
  have e1 : ∀ b, quadratic_form_eq_neg_trace ℂ δ * thi_100 (polynomial_relation_of_integral δ) δ b = b • thi_100 (polynomial_relation_of_integral δ) δ b := fun b => Matrix.ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, K.isolate_weight_component, smul_mulVec]
  have e2 : ∀ b ∈ polynomial_relation_of_integral δ, ∀ c ∈ polynomial_relation_of_integral δ, thi_100 (polynomial_relation_of_integral δ) δ b * thi_100 (polynomial_relation_of_integral δ) δ c = if b = c then thi_100 (polynomial_relation_of_integral δ) δ c else 0 := fun b p c q =>
    Matrix.ext_iff_mulVec.2 fun v => by
      rw [← mulVec_mulVec]
      split_ifs with s
      · exact RankedValueSpace.H.projector_mul_eigenvector p (s ▸ K.isolate_weight_component _ v)
      · exact (RankedValueSpace.H.polynomial_mul_vec_eigenvector (K.isolate_weight_component c v) _).trans (by
          rw [coe_aeval_eq_eval, show eval c _ = 0 from Lagrange.eval_basis_of_ne (v := id) s q, zero_smul, zero_mulVec])
  have spe_100 : ∀ b ∈ polynomial_relation_of_integral δ, ∀ t ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ad D.L ℂ t * thi_100 (polynomial_relation_of_integral δ) δ b = ω b t • thi_100 (polynomial_relation_of_integral δ) δ b ∧
      thi_100 (polynomial_relation_of_integral δ) δ b * ad D.L ℂ t = ω b t • thi_100 (polynomial_relation_of_integral δ) δ b := fun b p t q => by
    have c : Commute (ad D.L ℂ t) (thi_100 (polynomial_relation_of_integral δ) δ b) := Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℂ _)
      ((hm t).trans (by rw [show quadratic_form_eq_neg_trace ℂ δ *ᵥ t = t from fx ℂ t (mem_cell_iff_scaled_bounds.1 q)])).symm
    rw [← c.eq, and_self]
    exact Matrix.ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, (hω b p).1 t q _ (K.isolate_weight_component b v), smul_mulVec]
  have cut : ∀ {p q : ℂ → transform_compatible D.n ℂ} {Z : transform_compatible D.n ℂ}, ∑ b ∈ polynomial_relation_of_integral δ, p b = 1 → ∑ b ∈ polynomial_relation_of_integral δ, q b = 1 → ∀ T ⊆ polynomial_relation_of_integral δ,
      (∀ b ∈ T, ∀ c ∈ polynomial_relation_of_integral δ, c ∉ T → p b * Z * q c = 0 ∧ p c * Z * q b = 0) → (∑ b ∈ T, p b) * Z = Z * ∑ b ∈ T, q b :=
    fun {p q Z} a a' T s h => by
      rw [← mul_one (_ * Z), ← a', ← sum_sdiff s, mul_add, ← one_mul (Z * _), ← a, ← sum_sdiff s, add_mul, ← mul_assoc, ← mul_assoc,
        add_left_inj, sum_mul _ _ Z, sum_mul _ _ Z, sum_mul_sum, sum_mul_sum, sum_eq_zero fun b u => sum_eq_zero fun c w =>
          (h b u c (mem_sdiff.1 w).1 (mem_sdiff.1 w).2).1, sum_eq_zero fun c w => sum_eq_zero fun b u =>
          (h b u c (mem_sdiff.1 w).1 (mem_sdiff.1 w).2).2]
  have z0 : ∀ {a b : ℂ} {Y : transform_compatible D.n ℂ}, a ≠ b → a • Y = b • Y → Y = 0 := fun n e => by_contra fun h => n (smul_left_injective ℂ h e)
  refine ⟨polynomial_relation_of_integral δ, _, ω, fun b => Module.finrank ℂ (LinearMap.range (toLin' (thi_100 (polynomial_relation_of_integral δ) δ b))), K.tendsto_of_flat_valuation_transfer, fun b p => ?_, fun T s =>
    ⟨⟨?_, fun σ => ?_⟩, fun Z h => cut K.tendsto_of_flat_valuation_transfer K.tendsto_of_flat_valuation_transfer T s fun b p c q n => ?_⟩⟩
  · obtain ⟨v, v0, e⟩ := RankedValueSpace.H.exists_trace_eigenvector p
    have i := RankedValueSpace.H.projector_mul_eigenvector p e
    refine ⟨fun z => v0 (by rw [← i, z, zero_mulVec]), Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, v, i⟩, fun z =>
      v0 (congrArg Subtype.val z)⟩, ?_, spe_100 b p⟩
    rw [← trace_toLin'_eq]
    exact (LinearMap.IsIdempotentElem.isProj_range _ ((toLin'_mul _ _).symm.trans (by rw [e2 b p b p, if_pos rfl]))).trace
  · rw [sum_mul_sum]
    exact sum_congr rfl fun b p => (sum_congr rfl fun c q => e2 b (s p) c (s q)).trans (by rw [sum_ite_eq, if_pos p])
  · have mp : ∀ τ : ℂ →+* ℂ, ∑ b ∈ polynomial_relation_of_integral δ, τ.mapMatrix (thi_100 (polynomial_relation_of_integral δ) δ b) = 1 ∧ ∀ b, quadratic_form_eq_neg_trace ℂ δ * τ.mapMatrix (thi_100 (polynomial_relation_of_integral δ) δ b) =
        τ b • τ.mapMatrix (thi_100 (polynomial_relation_of_integral δ) δ b) := fun τ => ⟨by rw [← map_sum, K.tendsto_of_flat_valuation_transfer, map_one], fun b => by
      rw [← show τ.mapMatrix (quadratic_form_eq_neg_trace ℂ δ) = quadratic_form_eq_neg_trace ℂ δ from Matrix.ext fun _ _ => map_ratCast τ _, ← map_mul, e1]
      exact Matrix.ext fun _ _ => map_mul τ _ _⟩
    obtain ⟨a1, a2⟩ := mp σ
    obtain ⟨evr_100, blm_100⟩ := mp ((starRingEnd ℂ).comp σ)
    have o := hm.scaled_mul_mem_filtration (g' := quadratic_form_eq_neg_trace ℂ δ⁻¹) (by rw [← map_mul, mul_nonsing_inv _ sp.1.2.1.isUnit, map_one])
    have k : ∀ b, ∀ c ∈ polynomial_relation_of_integral δ, b ≠ c → ((σ : ℂ →+* ℂ).mapMatrix (thi_100 (polynomial_relation_of_integral δ) δ b))ᵀ * scaled_mul_mem_filtration D.L ℂ *
        ((starRingEnd ℂ).comp σ).mapMatrix (thi_100 (polynomial_relation_of_integral δ) δ c) = 0 := fun b c q n => z0 (σ.injective.ne n) (by
      have u : σ c * starRingEnd ℂ (σ c) = 1 := by rw [Complex.mul_conj', nm _ (factorization_residue_coordinates σ (theta_eq_iff_mem_orbit.1 q))]; simp
      conv_rhs => rw [← o, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, a2, blm_100, transpose_smul, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      rw [show σ c * ((starRingEnd ℂ).comp σ) c = 1 from u, one_smul, smul_mul_assoc]; rfl)
    have := cut (p := fun b => ((σ : ℂ →+* ℂ).mapMatrix (thi_100 (polynomial_relation_of_integral δ) δ b))ᵀ) (by rw [← transpose_sum, a1, transpose_one]) evr_100 T s
      fun b p c q n => ⟨k b c q fun e => n (e ▸ p), k c b (s p) fun e => n (e ▸ p)⟩
    rwa [← transpose_sum, ← map_sum, ← map_sum] at this
  · obtain ⟨t, m, d, z⟩ := h b p c q n
    have k : ∀ b ∈ polynomial_relation_of_integral δ, ∀ c ∈ polynomial_relation_of_integral δ, ω b t ≠ ω c t → thi_100 (polynomial_relation_of_integral δ) δ b * Z * thi_100 (polynomial_relation_of_integral δ) δ c = 0 := fun b p c q d => z0 d (by
      rw [← mul_smul_comm (ω c t), ← (spe_100 c q t m).1, ← mul_assoc, mul_assoc _ Z (ad D.L ℂ t), z.eq, ← mul_assoc, (spe_100 b p t m).2,
        smul_mul_assoc, smul_mul_assoc])
    exact ⟨k b (s p) c q d, k c q b (s p) d.symm⟩

end finite_scale_index.BinaryPolynomial_1.prime_bound_condition_1
