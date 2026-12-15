import P.ExistsBoundedCounterexampleCondition_M46449
import P.BoundedLatticePairs_M92253
import P.IsolateWeightComponent_M46480
import P.HomogeneousMemSpanOfDegreeGt_M69156

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.MinimalPolynomialReduction
open Matrix finite_scale_index.LT finite_scale_index.LT.A finite_scale_index.L Complex Submodule finite_scale_index.integral_matrix_polynomial_bound.AbsoluteValueExtension
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv Gal_100 root_coroot_compatibility ContainsSpecialLinear_1)

section
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V] (β : Module.Basis I ℂ V) {f : V →ₗ[ℂ] V} {χ : I → ℂ} {y : V} {j : I}
theorem co (h : ∀ k, f (β k) = χ k • β k) (y : V) (k : I) : β.repr (f y) k = χ k * β.repr y k := by
  classical
  exact LinearMap.congr_fun (β.ext (f₁ := β.coord k ∘ₗ f) (f₂ := χ k • β.coord k) fun i => by
    by_cases d : i = k <;> simp [h, d]) y
theorem coefficient_eq_mul_exp (h : ∀ k, f (β k) = χ k • β k) {l : ℂ} (e : f y = l • y) (d : β.repr y j ≠ 0) : χ j = l :=
  mul_right_cancel₀ d (by rw [← co β h, e]; simp)
theorem exists_independent_subfamily_span_eq {N : Submodule ℂ V} (h : ∀ k, k ≠ j → ∃ (f : V →ₗ[ℂ] V) (χ : I → ℂ), (∀ k, f (β k) = χ k • β k) ∧ χ j ≠ χ k ∧ ∀ y ∈ N, f y ∈ N)
    (m : y ∈ N) (d : β.repr y j ≠ 0) : β j ∈ N := by
  classical
  obtain ⟨y, m, d, e⟩ : ∃ y ∈ N, β.repr y j ≠ 0 ∧ ∀ k ∈ Finset.univ.erase j, k ≠ j → β.repr y k = 0 := by
    induction Finset.univ.erase j using Finset.induction with
    | empty => exact ⟨y, m, d, nofun⟩
    | insert i s _ ih =>
      obtain ⟨y, m, d, e⟩ := ih
      obtain rfl | z := eq_or_ne i j
      · exact ⟨y, m, d, (Finset.forall_mem_insert _ _ _).2 ⟨fun a => (a rfl).elim, e⟩⟩
      obtain ⟨f, χ, a, b, c⟩ := h i z
      have t : ∀ k, β.repr (f y - χ i • y) k = (χ k - χ i) * β.repr y k := fun k => by simp [co β a, sub_mul]
      exact ⟨_, sub_mem (c y m) (smul_mem _ (χ i) m), t j ▸ mul_ne_zero (sub_ne_zero.2 b) d, (Finset.forall_mem_insert _ _ _).2
        ⟨fun _ => by rw [t, sub_self, zero_mul], fun k u w => by rw [t, e k u w, mul_zero]⟩⟩
  rw [← β.sum_repr y, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ z => by
    rw [e k (by simp [z]) z, zero_smul]] at m
  exact (smul_mem_iff _ d).1 m
end
variable {D : IsHypersurfacePresentation} {c : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n} {x : complex_coordinate_condition D.n ℂ}
section
variable (h : D.SmallRangeSequence 𝔱 c) (a : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0)
include a
theorem bilinear_form_eq_zero_on_subspace {y} (u : x ∈ exists_uniform_bound_of_small_sq_integral 𝔱) (w : y ∈ exists_uniform_bound_of_small_sq_integral 𝔱) : B D.L x y = 0 := commutator_mem_scalar_extension (V := ⊥) (fun u d w e => by
  rw [← bilinear_form_transform, (a u).1 d w e]; exact funext fun _ => Rat.cast_zero) u w
theorem mem_span_of_orthogonality (k : ∀ t ∈ 𝔱, B D.L (A.intermediate_field_of_polynomial_hypotheses t) x = 0) : x ∈ exists_uniform_bound_of_small_sq_integral 𝔱 := mem_cell_iff_scaled_bounds.2 fun φ => (a _).2 fun t u => by
  rw [ad_mul_vec_eq_neg_swap, ← linear_map_mul_vec, ← ad_complexification_1, show ad D.L ℂ (rational_to_complex_linear _ t) *ᵥ x = 0 from k t u, neg_eq_zero]; exact funext fun _ => φ.map_zero
include h
open LieAlgebra in
theorem exists_diagonalizing_matrix : ∃ (I : Type) (_ : Fintype I) (β : Module.Basis I ℂ (complex_coordinate_condition D.n ℂ)) (χ : exists_uniform_bound_of_small_sq_integral 𝔱 → I → ℂ), (∀ t k, B D.L t.1 (β k) = χ t k • β k) ∧
    ∀ j, β j ∈ exists_uniform_bound_of_small_sq_integral 𝔱 ∨ ∀ k, k ≠ j → ∃ t, χ t j ≠ χ t k := by
  classical
  letI := mul_mem_both D.L ℂ
  letI := la D.L ℂ
  have := integral_system_member_spec D.L ℂ D.mem
  let H : LieSubalgebra ℂ (complex_coordinate_condition D.n ℂ) := { exists_uniform_bound_of_small_sq_integral 𝔱 with lie_mem' := fun u w => (congrArg (· ∈ exists_uniform_bound_of_small_sq_integral 𝔱) (bilinear_form_eq_zero_on_subspace a u w)).mpr (zero_mem _) }
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (bilinear_form_eq_zero_on_subspace a x.2 y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => mem_span_of_orthogonality a fun t u =>
    (ad_kernel_stable (l := 0) (t := cartier_operator_of_perfect_field t) (connectedComponentIn_subset _ _ h.1) (block_map_injective ((coordinates_ad_mul_vec _ _).trans ((bilinear_form_eq_zero_on_subspace a (root_coordinate_mem.2 h.2.2)
      (mem_image_subspace_iff.2 u)).trans (funext fun _ => rfl))))).2 (bilinear_form_eq_zero_on_subspace a (mem_image_subspace_iff.2 u) ((H.mem_normalizer_iff' y).1 m _ (mem_image_subspace_iff.2 u))))
    H.le_normalizer⟩
  have : IsAddTorsionFree (complex_coordinate_condition D.n ℂ) := .of_isTorsionFree ℂ _
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (Basis ι H) :=
    ⟨_, inferInstance, (exists_basis_of_base (IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  obtain ⟨I, _, β, w, hw⟩ := exists_orbit_chart_basis b
  refine ⟨I, inferInstance, β, fun t k => ∑ i, w k i * b.baseSupp i t, hw.isolate_weight_component, fun j => (em (w j = 0)).imp (hw.tor j) fun z k d => ?_⟩
  obtain ⟨i, e⟩ := Function.ne_iff.1 fun e => d (hw.inj j k e z).symm
  obtain ⟨t, u⟩ := exists_prescribed_base_coordinates b (Pi.single i 1)
  exact ⟨t, by simpa [u, Pi.single_apply] using e⟩
end
theorem partial_derivative_relations : repeated_block_matrix := fun D c 𝔱 ⟨h, a, _⟩ => by
  obtain ⟨I, _, β, χ, e, s⟩ := exists_diagonalizing_matrix h a
  have m : D.subobject_of_weighted_submodule c ≤ 𝔱 := sInf_le h.2
  have y := root_coordinate_mem.2 h.2.2
  refine ⟨⟨h.1, span_eq_bot.2 (by rintro _ ⟨u, d, w, f, rfl⟩; exact (a u).1 (m d) w (m f))⟩, ?_, ?_⟩
  · suffices k : ∀ U U', root_coroot_compatibility c 𝔱 U → root_coroot_compatibility c 𝔱 U' → {j | β j ∈ exists_uniform_bound_of_small_sq_integral U} = {j | β j ∈ exists_uniform_bound_of_small_sq_integral U'} → U ≤ U' from
      Set.Finite.of_finite_image (f := fun U => {j | β j ∈ exists_uniform_bound_of_small_sq_integral U}) (Set.toFinite _) fun U u U' u' q =>
        (k U U' u u' q).antisymm (k U' U u' u q.symm)
    refine fun U U' u u' q => u.1.2 U' u'.1.1.2.1 fun w b => ?_
    rw [← neg_mem_iff, ← ad_sq_eq_neg h.1 b.2, ← root_coordinate_mem, coordinates_ad_mul_vec]
    refine mem_comap.1 (normalized_relation_descent β fun j d => mem_comap.2 ((s j).elim (fun z => bilinear_form_eq_zero_on_subspace a y z ▸ zero_mem _) fun z => ?_))
    exact e ⟨_, y⟩ j ▸ smul_mem _ _ (q.le (exists_independent_subfamily_span_eq β (fun k f => (z k f).elim fun t g => ⟨_, _, e t, g, fun _ => commutator_mem_scalar_extension
      (fun r r' w w' => bilinear_form_transform (L := D.L) r w ▸ mem_image_subspace_iff.2 (u.2.1 r r' w w')) t.2⟩) (root_coordinate_mem.2 (ad_mem_of_mem_derivation_residue u.1.1.2.2 w b.1)) d))
  obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_fun_fin_finrank_span_eq ℂ {z : complex_coordinate_condition D.n ℂ | (∀ j, IsAlgebraic ℚ (z j)) ∧
    (∀ h ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ z = l • z) ∧ ∀ g : transform_compatible D.n ℂ, SurjectiveParabolicLieEndomorphism D.L g → (∀ h ∈ exists_uniform_bound_of_small_sq_integral 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ z = l • z}
  generalize hG : {z : complex_coordinate_condition D.n ℂ | _} = G at f f1 f2 map_ring_bifiltration_exp_mul_exp
  have t : ⊤ ≤ span ℂ G := fun y _ => normalized_relation_descent β fun j _ => (s j).elim (fun z => linear_map_mem_of_span.2 (fun u d => subset_span (hG.le
    ⟨fun _ => isAlgebraic_rat ℚ _, fun t b => ⟨0, (bilinear_form_eq_zero_on_subspace a b (mem_image_subspace_iff.2 d)).trans (zero_smul _ _).symm⟩,
      fun g _ b => ⟨1, (b _ (mem_image_subspace_iff.2 d)).trans (one_smul _ _).symm⟩⟩)) z) fun z => by
    have l : ∀ y, (∀ t : exists_uniform_bound_of_small_sq_integral 𝔱, B D.L t.1 y = χ t j • y) → ∃ r : ℂ, r • β j = y := fun y b => mem_span_singleton.1
      (normalized_relation_descent β fun k d => by_contra fun q => (z k fun o => q (o ▸ mem_span_singleton_self _)).elim fun t g =>
        g (coefficient_eq_mul_exp β (e t) (b t) d).symm)
    obtain ⟨y, frame_residual, mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_local_modular_solution (E := algebraicClosure ℚ ℂ) (β.ne_zero j)
    obtain ⟨r, rfl⟩ := l y fun t => by
      have := linear_map_mem_of_span (V := LinearMap.eqLocus ((B D.L).flip y) ((β.coord j ∘ₗ (B D.L).flip (β j)).smulRight y)).2 (fun u d => by
        have o := e ⟨_, mem_image_subspace_iff.2 d⟩ j
        have := y2 (ad D.L ℂ (A.intermediate_field_of_polynomial_hypotheses u) - χ ⟨_, mem_image_subspace_iff.2 d⟩ j • 1) (fun i k => sub_mem (ad_entry_mem_1 (fun _ => SubfieldClass.ratCast_mem _ _) i k)
          (mul_mem (mem_algebraicClosure_iff.2 ⟨_, (charpoly_monic _).ne_zero, (ev u).2 ⟨_, β.ne_zero j, o⟩⟩) (by
            by_cases q : i = k <;> simp [one_apply, q]))) (by rw [sub_mulVec, smul_mulVec, one_mulVec]; exact sub_eq_zero.2 o)
        rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, ← bracket_eq_ad_mul_vec_1] at this
        simpa [show B D.L (A.intermediate_field_of_polynomial_hypotheses u) (β j) = _ from o] using this) t.2
      simpa [e] using this
    refine (smul_mem_iff _ (left_ne_zero_of_smul frame_residual)).1 (subset_span (hG.le ⟨fun k => mem_algebraicClosure_iff.1 (mixed_anticommutator_eq_scaled_delta k), fun t b =>
      ⟨_, by rw [mulVec_smul, ← bracket_eq_ad_mul_vec_1, e ⟨t, b⟩, smul_comm]⟩, fun g g1 g2 => (l (g *ᵥ β j) fun t => ?_).imp fun q o => by
        rw [mulVec_smul, ← o, smul_comm]⟩))
    rw [← mulVec_smul, ← e, bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, g1.exists_integral_commutator_expansion, g2 _ t.2]
  subst hG
  refine ⟨(Module.Basis.mk map_ring_bifiltration_exp_mul_exp (t.trans f2.ge)).reindex (finCongr (by rw [eq_top_iff.2 t, finrank_top, Module.finrank_fin_fun])),
    fun i => ?_, fun i => ?_⟩ <;> rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exacts [(f1 _).1, (f1 _).2]

variable {α β : transform_compatible D.n ℚ} {d d' p m : ℕ}
theorem is_integral_adjoin_iff_monic_eval_eq_zero {n : ℕ} {A : transform_compatible n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B : transform_compatible n ℤ, B.map (Int.castRingHom ℚ) = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast _)⟩
theorem den_mul_matrix_eq_one (h : ∀ i j, (d * α i j).den = 1) (h' : ∀ i j, (d' * β i j).den = 1) : ∀ i j, ((d * d' : ℕ) * (α * β) i j).den = 1 :=
  let ⟨a, e⟩ := is_integral_adjoin_iff_monic_eval_eq_zero.1 h; let ⟨b, e'⟩ := is_integral_adjoin_iff_monic_eval_eq_zero.1 h'
  is_integral_adjoin_iff_monic_eval_eq_zero.2 ⟨a * b, by rw [Matrix.map_mul, e, e', smul_mul_smul_comm, Nat.cast_mul]⟩
theorem homogenize_mul_2 (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) := ⟨SurjectiveParabolicLieEndomorphism.mul h.1 h'.1, fun y a => by
  change exists_positive_trace_ratio (α * β) *ᵥ y ∈ _
  rw [matrix_transform_mul_1, ← mulVec_mulVec]
  exact h.2 _ (h'.2 y a)⟩
theorem weighted_pullback_comp (h : WeightedPullbackData D D d α) (h' : WeightedPullbackData D D d' β) : WeightedPullbackData D D (d * d') (α * β) :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; let ⟨a', b', γ', e', f', g', i'⟩ := h'
  ⟨mul_pos a a', homogenize_mul_2 b b', γ' * γ, homogenize_mul_2 e' e, by rw [mul_assoc, ← mul_assoc γ, f, one_mul, f'],
    by rw [mul_assoc, ← mul_assoc β, g', one_mul, g], fun k l => ⟨den_mul_matrix_eq_one (fun k l => (i k l).1) (fun k l => (i' k l).1) k l,
      mul_comm d' d ▸ den_mul_matrix_eq_one (fun k l => (i' l k).2) (fun k l => (i l k).2) l k⟩⟩
theorem transfer_equiv_mul (h : Eqv p m α 1) (h' : Eqv p m β 1) : Eqv p m (α * β) 1 := by
  obtain ⟨⟨k, A, e⟩, k', A', e'⟩ := And.intro h h'
  refine ⟨k + k', (p : ℤ) ^ k' • A + (p : ℤ) ^ k • A' + (m : ℤ) • (A * A'), ?_⟩
  have : integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le ((p : ℤ) ^ k' • A + (p : ℤ) ^ k • A' + (m : ℤ) • (A * A')) =
      (p : ℚ) ^ k' • integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le A + (p : ℚ) ^ k • integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le A' + (m : ℚ) • (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le A * integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le A') := by
    ext i j
    simp only [map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_apply]; push_cast; rfl
  rw [this, smul_add, smul_add, smul_smul (m : ℚ) m, ← smul_mul_smul_comm, smul_comm (m : ℚ), smul_comm (m : ℚ), ← e, ← e',
    smul_mul_smul_comm, smul_smul, smul_smul, mul_comm (_ ^ k'), ← pow_add, ← smul_add, ← smul_add]
  congr 1; noncomm_ring
theorem small (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (v : PadicComplexValuation p) (pp : p.Prime) {k : ℕ} {A : transform_compatible D.n ℤ} (e : integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le A = (p : ℚ) ^ k • α)
    (h : ∀ b, analytic_polynomial_data_condition_1.IntegralMatrixHypotheses (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α) b → b ∈ v.V ∧ ‖b‖ < 1) {b} (o : analytic_polynomial_data_condition_1.IntegralMatrixHypotheses (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α) b) : b = 0 := by_contra fun z => by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℂ, ∀ a, a ∈ T ↔ a ≠ 0 ∧ analytic_polynomial_data_condition_1.IntegralMatrixHypotheses (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α) a :=
    ⟨((minpoly ℚ α).rootSet_finite ℂ).toFinset.erase 0, fun _ => by simp [analytic_polynomial_data_condition_1.mem_eval_image_iff]⟩
  have w : ∀ σ : LT.A.InvariantTensorStabilizer, ∀ a ∈ T, σ a ∈ T := fun σ a m => let ⟨a0, y, frame_residual, u⟩ := (hT a).1 m
    (hT _).2 ⟨(map_ne_zero σ).2 a0, S σ y, stabilizer_map_ne_zero frame_residual, (Top.U.exists_combined_theta_data σ y).symm.trans ((congrArg (S σ) u).trans (map_smul_semilinear _ _ _))⟩
  obtain ⟨q, hq⟩ := fixed_of_rational_approximation a2 (c := ∏ a ∈ T, a) fun σ => (map_prod σ _ _).trans (Finset.prod_equiv σ.toEquiv
    (fun a => ⟨w σ a, fun m => σ.symm_apply_apply a ▸ w σ.symm _ m⟩) fun _ _ => rfl)
  have d := analytic_polynomial_data_condition_1.factorial_mul_entry_integral (q := p) (hq ▸ prod_mem fun a m => let ⟨_, y, frame_residual, u⟩ := (hT a).1 m
    ⟨k, analytic_polynomial_data_condition_1.valuation_sum_monomials_le_one (A := A) ⟨y, frame_residual, by
      rw [mul_smul, ← u, ← smul_mulVec]
      exact congrArg (· *ᵥ y) (Matrix.ext fun i j => by simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j))⟩⟩)
    (pp.coprime_iff_not_dvd.2 fun ⟨s, u⟩ => pp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes q.reduced (Int.natCast_dvd.1
      (analytic_polynomial_data_condition_1.val_100 v.V pp v.lt (by
        rw [show (q.num : ℂ) = p * (s * q) by rw [← mul_assoc, ← Nat.cast_mul, ← u]; exact_mod_cast q.den_mul_eq_num.symm, map_mul]
        exact (mul_le_of_le_one_right' ((v.V.valuation_le_one_iff _).2 (mul_mem (natCast_mem _ s)
          (hq ▸ prod_mem fun a m => (h a ((hT a).1 m).2).1)))).trans_lt v.lt))) ⟨s, u⟩)).symm
  rw [← Rat.coe_int_num_of_den_eq_one d, Rat.cast_intCast] at hq
  have := Finset.prod_induction_nonempty (fun a => a) (‖·‖ < 1) (fun a a' u u' => (norm_mul a a').trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg a) u u'.le)) ⟨b, (hT b).2 ⟨z, o⟩⟩ fun a m => (h a ((hT a).1 m).2).2
  rw [← hq, norm_intCast] at this
  exact Finset.prod_ne_zero_iff.2 (fun a m => ((hT a).1 m).1)
    (hq.symm.trans (Int.cast_eq_zero.2 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))))
theorem exists_adjoin_coeffs_of_valuation_cover (h : c ∈ D.X) (g : SurjectiveParabolicLieEndomorphism D.L α) (i : α * β = 1) {l s : ℂ} (x0 : x ≠ 0) (e : integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α *ᵥ x = l • x)
    (f : B D.L (block_mem_lie_algebra_iff c) x = s • x) : ‖l‖ = 1 := by_contra fun z => by
  have k : ∀ (y : complex_coordinate_condition D.n ℂ) (l' : ℂ), integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α *ᵥ y = l' • y → ‖l'‖ = ‖l‖ → x ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ y = 0 := fun y l' e' q => by_contra fun d => by
    have := congrArg (fun M => x ⬝ᵥ M *ᵥ y) (SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration (g := integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α) (g' := integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses β) (Top.U.rectangular_matrix_condition.derivation_valuation_bound_mono ℂ g)
      ((Top.U.map_rational_matrix_mul_1 _ _).symm.trans (i ▸ Top.U.matrix_invariant_one)))
    simp only [← mulVec_mulVec] at this
    rw [dotProduct_mulVec x, vecMul_transpose, e, e', mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
      mul_eq_right₀ d] at this
    have := congrArg norm this
    rw [norm_mul, q, norm_one] at this
    exact z (by nlinarith [norm_nonneg l])
  have a : x ∈ span ℂ {x, S A.exists_alg_equiv_of_fixed_values x} ∧ S A.exists_alg_equiv_of_fixed_values x ∈ span ℂ {x, S A.exists_alg_equiv_of_fixed_values x} := ⟨subset_span (.inl rfl), subset_span (.inr rfl)⟩
  refine x0 (faithful_killing_representation (L := D.L) (J := c) (W := span ℂ {x, S A.exists_alg_equiv_of_fixed_values x}) (connectedComponentIn_subset _ _ h) (fun w b => ?_) (fun w b => ?_)
    x a.1 fun w b => ?_) <;> obtain ⟨r, r', rfl⟩ := mem_span_pair.1 b
  · rw [map_add, map_smul_semilinear, map_smul_semilinear, subspace_image_involution]
    exact add_mem (smul_mem _ _ a.2) (smul_mem _ _ a.1)
  · rw [map_add, map_smul, map_smul, f, ← scalar_action_fixes_real, ← action_map_binary_operation, f, map_smul_semilinear]
    exact add_mem (smul_mem _ _ (smul_mem _ _ a.1)) (smul_mem _ _ (smul_mem _ _ a.2))
  · rw [mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, k x l e rfl, k (S A.exists_alg_equiv_of_fixed_values x) _
      ((Top.U.exists_combined_theta_data A.exists_alg_equiv_of_fixed_values x).symm.trans ((congrArg (S A.exists_alg_equiv_of_fixed_values) e).trans (map_smul_semilinear _ _ _))) (norm_star l), smul_zero, smul_zero, add_zero]
theorem prime_complex_bound_of_height (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) : orbit_data_product_and_uniqueness := fun D c 𝔱 b => by
  obtain ⟨-, -, e, -, he⟩ := partial_derivative_relations D c 𝔱 b
  have le : span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set 𝔱 : Set (complex_coordinate_condition D.n ℝ))) ≤ exists_uniform_bound_of_small_sq_integral 𝔱 := span_le.2 (Set.image_subset_iff.2 fun _ => root_coordinate_mem.2)
  refine ⟨⟨smul_mem _ _ (subset_span ⟨c, b.1.2.2, rfl⟩), fun x l x0 q => ?_⟩, fun p v m h h' δ δ' pp projection_eq_of_bracket_eq_zero c1 c2 t t' => ?_⟩
  · rw [ad_smul_of_comm_ring, smul_mulVec, ← eq_inv_smul_iff₀ I_ne_zero, smul_smul] at q
    obtain ⟨k, -, u⟩ := isolate_weight_component (connectedComponentIn_subset _ _ b.1.1) x0 q
    exact ⟨-k, by rw [inv_mul_eq_iff_eq_mul₀ I_ne_zero, ← mul_assoc, I_mul_I] at u; simp [u]⟩
  have k : ∀ {h δ}, has_scaled_derivative_denominators 𝔱 h → Gal_100 v 𝔱 m h δ → ∃ (κ : _ → ℤ) (l : _ → ℂ), (∀ i, ad D.L ℂ h *ᵥ e i = (κ i : ℂ) • e i) ∧
      (∀ i, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ *ᵥ e i = l i • e i) ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ κ i := fun {h δ} c1 t => by
    choose s hs using fun i => (he i).1 h (le c1.1)
    choose κ hκ using fun i => c1.2 _ _ (e.ne_zero i) (hs i)
    choose l hl using fun i => (he i).2 (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ) (Top.U.rectangular_matrix_condition.derivation_valuation_bound_mono ℂ t.1.choose_spec.2.1.1) fun w u =>
      linear_map_mem_of_span (V := LinearMap.eqLocus (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ).mulVecLin .id).2 (fun a o => (Top.U.rat_matrix_mul_vec_scalar_extension δ a).trans (congrArg _ (t.2.1 a o))) u
    exact ⟨κ, l, fun i => hκ i ▸ hs i, hl, fun i => t.2.2.2 _ _ _ (e.ne_zero i) (hκ i ▸ hs i) (hl i)⟩
  obtain ⟨⟨κ, l, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩, κ', l', k1', ad_inclusion_eq, h_arg_11510⟩ := And.intro (k c1 t) (k c2 t')
  have p0 : v.V.valuation p ≠ 0 := (map_ne_zero _).2 (Nat.cast_ne_zero.2 pp.ne_zero)
  have ex : ∀ x : complex_coordinate_condition D.n ℂ, x ≠ 0 → ∃ i, e.repr x i ≠ 0 := fun x x0 => Finsupp.ne_iff.1 (e.repr.map_ne_zero_iff.2 x0)
  obtain ⟨⟨⟨j, t1⟩, t2, matrix_submodule_bound_combined, -⟩, ⟨j', h_loc_9356⟩, h_loc_18714, h_loc_17035, -⟩ := And.intro t t'
  refine ⟨⟨⟨j + j', pow_add p j j' ▸ weighted_pullback_comp t1 h_loc_9356⟩, fun a o => by rw [← mulVec_mulVec, h_loc_18714 a o, t2 a o], transfer_equiv_mul matrix_submodule_bound_combined h_loc_17035,
    fun x r s x0 q q' => ?_⟩, ?_⟩
  · obtain ⟨i, d⟩ := ex x x0
    have a1 := coefficient_eq_mul_exp e (f := (ad D.L ℂ (h + h')).mulVecLin) (χ := fun i => (κ i + κ' i : ℤ)) (fun i => by
      rw [mulVecLin_apply, ad_add_3, add_mulVec, shifted_commutator_sandwich_eq_zero, k1', Int.cast_add, add_smul]) q d
    have a2 := coefficient_eq_mul_exp e (f := (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (δ * δ')).mulVecLin) (χ := fun i => l' i * l i) (fun i => by
      rw [mulVecLin_apply, show integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (δ * δ') = integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ' from Top.U.map_rational_matrix_mul_1 _ _, ← mulVec_mulVec, ad_inclusion_eq, mulVec_smul, mul_106,
        smul_smul]) q' d
    rw [← a2, ← Int.cast_injective a1, map_mul, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, h_arg_11510, zpow_add₀ p0, mul_comm]
  rintro ⟨m, rfl⟩ rfl
  obtain rfl : κ = κ' := funext fun i => Int.cast_injective (smul_left_injective ℂ (e.ne_zero i) ((shifted_commutator_sandwich_eq_zero i).symm.trans (k1' i)))
  choose s hs using fun i => (he i).1 _ (root_coordinate_mem.2 b.1.2.2)
  obtain ⟨⟨-, g, β, -, ist_101, ite_101, ite_102⟩, -, g', β', -, -, h_integrable_82, -⟩ := And.intro t1 h_loc_9356
  have u := fun i => exists_adjoin_coeffs_of_valuation_cover b.1.1 g.1 ite_101 (e.ne_zero i) (mul_106 i) (hs i)
  have u' := fun i => exists_adjoin_coeffs_of_valuation_cover b.1.1 g'.1 h_integrable_82 (e.ne_zero i) (ad_inclusion_eq i) (hs i)
  have analytic_at_of_local_condition : ∀ i, l i ≠ 0 := fun i => norm_ne_zero_iff.1 ((u i).trans_ne one_ne_zero)
  have q : ∀ i, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses ((3 : ℚ)⁻¹ • (β * (δ' - δ))) *ᵥ e i = ((3 : ℂ)⁻¹ * (l' i / l i - 1)) • e i := fun i => by
    have := congrArg (Top.U.minpoly_eq_of_monic_irreducible ℂ β *ᵥ ·) (show Top.U.minpoly_eq_of_monic_irreducible ℂ δ *ᵥ _ = _ from mul_106 i)
    simp only [mulVec_mulVec, ← Top.U.map_rational_matrix_mul_1, ist_101, Top.U.matrix_invariant_one, one_mulVec, mulVec_smul] at this
    rw [show integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses ((3 : ℚ)⁻¹ • (β * (δ' - δ))) = (3 : ℂ)⁻¹ • (Top.U.minpoly_eq_of_monic_irreducible ℂ β * (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ' - integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ)) from Matrix.ext fun i j => by
      simp [mul_apply, Top.U.minpoly_eq_of_monic_irreducible], smul_mulVec, ← mulVec_mulVec, sub_mulVec, mul_106, ad_inclusion_eq, ← sub_smul, mulVec_smul,
      (eq_inv_smul_iff₀ (analytic_at_of_local_condition i)).2 this.symm, smul_smul, smul_smul, mul_assoc, ← div_eq_mul_inv, sub_div, div_self (analytic_at_of_local_condition i)]
  obtain ⟨⟨r, A, eA⟩, ⟨r', A', iterate_le_growth_bound⟩, C, assemble_modular_levels⟩ := And.intro matrix_submodule_bound_combined (And.intro h_loc_17035 (is_integral_adjoin_iff_monic_eval_eq_zero.1 fun i j => (ite_102 j i).2))
  have z := fun i => small a2 v pp (k := j + (r + r')) (A := C * ((m : ℤ) • ((p : ℤ) ^ r • A' - (p : ℤ) ^ r' • A))) (by
    have : integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le (C * ((m : ℤ) • ((p : ℤ) ^ r • A' - (p : ℤ) ^ r' • A))) = C.map (Int.castRingHom ℚ) *
        ((3 : ℚ)⁻¹ • ((p : ℚ) ^ r • ((3 * m : ℕ) : ℚ) • integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le A' - (p : ℚ) ^ r' • ((3 * m : ℕ) : ℚ) • integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le A)) := by
      refine (Matrix.map_mul (f := Int.castRingHom ℚ)).trans (congrArg _ (Matrix.ext fun i j => ?_))
      simp only [map_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, eq_intCast]; push_cast; ring
    rw [this, assemble_modular_levels, ← eA, ← iterate_le_growth_bound, smul_smul, smul_smul, mul_comm (_ ^ r'), ← smul_sub, sub_sub_sub_cancel_right, smul_smul,
      smul_mul_smul_comm, smul_smul]
    congr 1; push_cast; ring) (fun a ⟨x, x0, o⟩ => by
      obtain ⟨i, d⟩ := ex x x0
      rw [← coefficient_eq_mul_exp e (f := mulVecLin _) q o d]
      refine ⟨mul_mem ((v.V.valuation_le_one_iff _).1 ?_) (sub_mem ((v.V.valuation_le_one_iff _).1 ?_) (one_mem _)), ?_⟩
      · rw [map_inv₀]
        exact inv_le_one_of_one_le₀ (not_lt.1 fun w => projection_eq_of_bracket_eq_zero ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1
          (Int.natCast_dvd_natCast.1 (analytic_polynomial_data_condition_1.val_100 v.V pp v.lt (by exact_mod_cast w)))))
      · rw [map_div₀, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, h_arg_11510, div_self (zpow_ne_zero _ p0)]
      · have := norm_sub_le (l' i / l i) 1
        rw [norm_div, u, u', norm_one] at this
        rw [norm_mul, norm_inv, Complex.norm_ofNat]; linarith) ⟨_, e.ne_zero i, q i⟩
  have : (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ).mulVecLin = (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ').mulVecLin := e.ext fun i => by
    rw [mulVecLin_apply, mulVecLin_apply, mul_106, ad_inclusion_eq, (div_eq_one_iff_eq (a := l' i) (analytic_at_of_local_condition i)).1 (by simpa [sub_eq_zero] using z i)]
  exact map_injective Rat.cast_injective (ext_iff_mulVec.2 (LinearMap.congr_fun this))
end finite_scale_index.ValuationLinearAlgebra.MinimalPolynomialReduction
