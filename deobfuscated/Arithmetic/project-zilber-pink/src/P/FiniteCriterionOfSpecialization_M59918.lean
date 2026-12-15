import P.HomogeneousQuotientSpanEqIff_M98873

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.descends_to_subfield
open Matrix Module finite_scale_index.L finite_scale_index.IsHypersurfacePresentation
open SiegelGeometry (HomogeneousEliminationData)

variable {D : IsHypersurfacePresentation} {u u' : ℕ → transform_compatible D.n ℤ} {y : complex_coordinate_condition D.n ℝ}

theorem killing_pairing_eq_zero {U : RootCorootAxioms D.n} {r : complex_coordinate_condition D.n ℚ} (o : ∀ a ∈ U, killing_pairing_ne_zero D r a = 0) {w : complex_coordinate_condition D.n ℝ} (hw : w ∈ derivation_residue_set U) :
    killing_pairing_ne_zero D (cartier_operator_of_perfect_field r) w = 0 := by
  have z := local_approximation_bound.map_mem_of_generators_mem (Matrix.toLinearMap₂' ℝ (scaled_mul_mem_filtration D.L ℝ) (cartier_operator_of_perfect_field r)) ⊥ (fun a ha => by
    rw [Matrix.toLinearMap₂'_apply', local_approximation_bound.real_cast_bilinear_form, show _ ⬝ᵥ _ = _ from o a ha]; simp) hw
  rwa [Matrix.toLinearMap₂'_apply', Submodule.mem_bot] at z

theorem finite_criterion_of_specialization (m0 : integer_exponent_data) (transcendence_basis_specialization_step : multivariate_polynomial_analytic_hypothesis) (hk : siegel_uniformization_of_galois_compatibility) (el : number_field_elimination_condition) : adjoint_span_continuity_condition := by
  intro D T σ y y' u a pa m h
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨α, Q, a1, a2, a3, le_one_sub_inv_mul⟩ := el D y (T.wf _ _ _ _ m).1 a h
  obtain ⟨β, -, blm_100, def_100, -⟩ := hk D D T T σ α y y' y' u u pa a1 m (a2.symm ▸ m)
  obtain ⟨a', c1, c2⟩ := (transcendence_basis_specialization_step D u u' w).2.2.1 a _ (le_one_sub_inv_mul ▸ (transcendence_basis_specialization_step D u u' w).2.2.2 α β Q blm_100)
  refine ⟨a', ?_, c1⟩
  obtain ⟨Q', rfl⟩ := Polynomial.dvd_iff_isRoot.2 a3
  have e : exists_positive_trace_ratio (β - 1) = exists_positive_trace_ratio β - 1 := (map_sub (Rat.castHom ℝ).mapMatrix β 1).trans (by rw [map_one]; rfl)
  rw [centralizes_rational_vector, ad_mul_vec_eq_neg_swap, ad_rat_cast_2, ← c2, mul_comm, map_mul, matrix_transform_mul_1, ← mulVec_mulVec, map_sub, Polynomial.aeval_X, map_one, map_one, e,
    sub_mulVec, one_mulVec, ← def_100, sub_self, mulVec_zero, neg_zero]

theorem analytic_polynomial_estimate_holds : analytic_polynomial_estimate_1 := by
  intro map_ring_bifiltration_exp_mul_exp m0 transcendence_basis_specialization_step sp pc finite_criterion_of_specialization D C σ y u m
  obtain ⟨u', w, -⟩ := (m0 D (graded_matrix_ring C) σ y y u m).1
  obtain ⟨hy, -, triple_sub_one_mul_eq_zero, -⟩ := C.wf _ _ _ _ m
  have l1 := (transcendence_basis_specialization_step D u u' w).1
  let c : complex_coordinate_condition D.n ℤ →+ complex_coordinate_condition D.n ℚ := (Int.castAddHom ℚ).compLeft _
  let A := (D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y)).toAddSubgroup.comap c
  choose ρ r1 r2 using fun a : A => show ∃ b : A, ProjectiveBoxChart u (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a.1) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b.1) ∧
      ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a.1 - b.1) i by
    obtain ⟨a', h1, h2⟩ := finite_criterion_of_specialization D (graded_matrix_ring C) σ y y u _ (pc D D C C) m ((mem_iff_centralizes hy).1 a.2)
    obtain ⟨b, rfl, h3⟩ := (l1 _ _ h2).2.2.2.2.2 a.1 rfl
    exact ⟨⟨b, (mem_iff_centralizes hy).2 h1⟩, h2, h3⟩
  have key := map_ring_bifiltration_exp_mul_exp A (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => -killing_pairing_ne_zero D a.1 b.1) fun b b' => by
      rw [← neg_add, killing_pairing_ne_zero, killing_pairing_ne_zero, killing_pairing_ne_zero, ← dotProduct_add, ← mulVec_add]; rfl) fun a a' => AddMonoidHom.ext fun b =>
        show -killing_pairing_ne_zero D (a.1 + a'.1) b.1 = -killing_pairing_ne_zero D a.1 b.1 + -killing_pairing_ne_zero D a'.1 b.1 by rw [killing_pairing_ne_zero, add_dotProduct, neg_add]; rfl) ρ
    (fun a b => congrArg Neg.neg (scaled_pairing_comm (L := D.L) a.1 b.1)) (fun a ne => neg_pos.2 (not_le.1 fun e => ne (Subtype.ext (funext fun i => by
      have := ((sp D).2 y hy).2.1 (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a.1)) ((mem_iff_centralizes hy).1 a.2) (by
        rw [killing_pairing_ne_zero, local_approximation_bound.real_cast_bilinear_form, show _ ⬝ᵥ _ = _ from killing_pairing_int_cast a.1 a.1]; exact_mod_cast e)
      simpa [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero] using congrFun this i)))) (fun a b => congrArg Neg.neg (by
      have := ((l1 _ _ (r1 a)).2.2.1 _ _ (r1 b)).2.2.1
      rw [killing_pairing_int_cast, killing_pairing_int_cast] at this
      exact_mod_cast this.symm)) fun a => by
      have e : ∀ i, (3 : ℤ) ∣ ((ρ a).1 - a.1) i := fun i => by
        rw [show (ρ a).1 - a.1 = (u 3 - 1) *ᵥ a.1 - (u 3 *ᵥ a.1 - (ρ a).1) by rw [sub_mulVec, one_mulVec]; abel]
        refine dvd_sub ?_ (r2 a 3 three_pos i)
        rw [mulVec, dotProduct]
        exact Finset.dvd_sum fun j _ => (triple_sub_one_mul_eq_zero i j).mul_right _
      choose b hb using e
      replace hb : (ρ a - a).1 = 3 • b := funext fun i => (hb i).trans (nsmul_eq_mul 3 _).symm
      have : c (ρ a - a).1 ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) := (ρ a - a).2
      rw [hb, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, Submodule.smul_mem_iff _ (by norm_num)] at this
      exact ⟨⟨b, this⟩, Subtype.ext hb⟩
  intro a ha N i hN
  have := r2 ⟨a, (mem_iff_centralizes hy).2 ha⟩ N hN i
  rwa [key] at this

theorem split {U : RootCorootAxioms D.n} (h : D.lie_subspace_compatible U y) (a : complex_coordinate_condition D.n ℚ) : ∃ b ∈ U, ∀ x ∈ U, killing_pairing_ne_zero D (a - b) x = 0 := by
  have e : ∀ z, z ∈ (toBilin' (scaled_mul_mem_filtration D.L ℚ)).orthogonal U → ∀ x ∈ U, killing_pairing_ne_zero D z x = 0 := fun z hz x hx =>
    (scaled_pairing_comm z x).trans ((toBilin'_apply' _ x z).symm.trans (hz x hx))
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (scaled_mul_mem_filtration D.L ℚ)) (W := U) fun x z h => by
    rwa [toBilin'_apply', scaled_pairing_comm, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun z a b => local_approximation_bound.eq_zero_of_residue_pairings h a (e z b))
  obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := a)))
  exact ⟨b, hb, (add_sub_cancel_left b z).symm ▸ e z hz⟩

theorem mem_centralizer_iff_forall_mul_comm : D.aev_100 (D.subobject_of_weighted_submodule y) = ⊥ ↔ D.subobject_of_weighted_submodule y ≤ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) :=
  Submodule.span_eq_bot.trans ⟨fun h a ha => mem_matrix_centralizer_iff.2 fun x hx => h _ ⟨x, hx, a, ha, rfl⟩,
    fun h _ ⟨x, hx, a, ha, e⟩ => e ▸ mem_matrix_centralizer_iff.1 (h ha) x hx⟩
theorem derivation_space_le {U : RootCorootAxioms D.n} : U ≤ D.exists_common_valuation_denominator (D.exists_common_valuation_denominator U) := fun a ha => mem_matrix_centralizer_iff.2 fun x hx => by
  rw [ad_mul_vec_eq_neg_swap, mem_matrix_centralizer_iff.1 hx a ha, neg_zero]

theorem analytic_polynomial_extension_holds_1 : analytic_polynomial_extension_1 := by
  intro m0 k transcendence_basis_specialization_step sp pc finite_criterion_of_specialization rc D C σ y y' u m ⟨hy, cm⟩
  obtain ⟨u', w, m', -⟩ := (m0 D (graded_matrix_ring C) σ y y' u m).1
  have hy' := (C.wf _ _ _ _ m).2.1
  have w' := lie_congruences_symm w
  rw [mem_centralizer_iff_forall_mul_comm] at cm
  have h1 : ∀ a ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y), ∃ a' ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y'), ProjectiveBoxChart u a a' := fun a h =>
    (finite_criterion_of_specialization D (graded_matrix_ring C) σ y y' u a (pc D D C C) m ((mem_iff_centralizes hy).1 h)).imp fun _ e => ⟨(mem_iff_centralizes hy').2 e.1, e.2⟩
  have h2 : ∀ a ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y'), ∃ a' ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y), ProjectiveBoxChart u' a a' := fun a h =>
    (finite_criterion_of_specialization D (graded_matrix_ring C) _ y' y u' a (pc D D C C) m' ((mem_iff_centralizes hy').1 h)).imp fun _ e => ⟨(mem_iff_centralizes hy).2 e.1, e.2⟩
  have c1 := (transcendence_basis_specialization_step D u u' w).2.1 _ _ h1
  have c2 := (k D u' u w' _ _ ((transcendence_basis_specialization_step D u' u w').2.1 _ _ h2)).2.2.2.1
  have r1 := (k D u' u w' _ _ (k D u u' w _ _ c1).2.2.2.1).1
  have r2 := (k D u u' w _ _ ((k D u u' w _ _ c2).2.1 _ _ c1).1).1
  rw [inf_of_le_left (show D.exists_common_valuation_denominator (D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y)) ≤ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) from fun z hz => mem_matrix_centralizer_iff.2 fun x hx =>
    mem_matrix_centralizer_iff.1 hz x (cm hx))] at r2
  have valuation_le_of_map_le := derivation_space_le.trans ((Submodule.eq_of_le_of_finrank_le inf_le_left (r1.trans r2)).ge.trans inf_le_right)
  refine ⟨⟨hy', mem_centralizer_iff_forall_mul_comm.2 valuation_le_of_map_le⟩, (transcendence_basis_specialization_step D u u' w).2.1 _ _ fun a ha => ?_⟩
  obtain ⟨a', a1, a2⟩ := h1 a (cm ha)
  obtain ⟨s, s1, s2⟩ := split (lie_compatible_of_small_range (small_range_sequence_of_det hy')) a'
  have evr_100 := sub_mem a1 (valuation_le_of_map_le s1)
  obtain ⟨b, blm_100, def_100⟩ := h2 _ evr_100
  replace def_100 := ((transcendence_basis_specialization_step D u' u w').1 _ _ def_100).1
  have e1 := rc D C σ y y' u _ _ m ((mem_iff_centralizes hy).1 blm_100) def_100
  rw [show killing_pairing_ne_zero D y' (cartier_operator_of_perfect_field (a' - s)) = 0 from (scaled_pairing_comm _ _).trans (killing_pairing_eq_zero s2 (small_range_sequence_of_det hy').2.2), Complex.ofReal_zero, mul_zero,
    map_eq_zero, mul_eq_zero_iff_left Complex.I_ne_zero, Complex.ofReal_eq_zero] at e1
  have l : D.subobject_of_weighted_submodule y ≤ D.subobject_of_weighted_submodule y ⊓ LinearMap.ker (toBilin' (scaled_mul_mem_filtration D.L ℚ) b) := sInf_le ⟨fun x hx z hz => by
    rw [mem_matrix_centralizer_iff.1 (cm hz.1) x hx.1]; exact zero_mem _, derivation_residue_inf.ge ⟨(small_range_sequence_of_det hy).2.2, mem_real_span_of_rational_duals.2 fun φ => by
      have := congrArg φ ((scaled_pairing_comm _ _).trans e1)
      rw [LinearMap.mem_ker, toBilin'_apply', ← map_zero φ, ← this]
      simp only [dotProduct, mulVec, map_sum, cartier_operator_of_perfect_field, scaled_mul_mem_filtration, of_apply, ← Rat.smul_def, ← zsmul_eq_mul, map_smul, map_zsmul,
        Function.comp, smul_eq_mul]⟩⟩
  have e2 : killing_pairing_ne_zero D b a = 0 := (toBilin'_apply' _ b a).symm.trans (l ha).2
  rw [(((transcendence_basis_specialization_step D u u' w).1 _ _ def_100).2.2.1 _ _ a2).2.2.1] at e2
  have spe_100 := ((sp D).2 y' hy').2.1 _ ((mem_iff_centralizes hy').1 evr_100) (by
    rw [killing_pairing_ne_zero, local_approximation_bound.real_cast_bilinear_form, mulVec_sub, dotProduct_sub, show _ ⬝ᵥ _ = _ from e2, show _ ⬝ᵥ _ = _ from s2 s s1]; simp)
  obtain rfl : a' = s := sub_eq_zero.1 (funext fun i => Rat.cast_eq_zero.1 (congrFun spe_100 i))
  exact ⟨_, s1, a2⟩

end finite_scale_index.fib_100.descends_to_subfield
