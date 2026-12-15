module
public import P.NumberFieldValuationHypothesis_M82260
public import P.OneMatrixAction_M60378
public import P.AevalSmulOfIsHomogeneous_M00284
public import P.MapRationalMulVec_M35821
public import P.IterateEquivEqHomPow_M79528
public import P.ExistsSolutionOverBase_M59297
public import P.ExistsConjugateCompanionOfTraceZero_M45346

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.finite_place_condition_3
open MvPolynomial

section
variable (S : SmoothHomogeneousPresentation) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

def conj (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a))
    (D : Derivation S.E L L) : Derivation S.E L L where
  toFun x := s (D (s.symm x))
  map_add' x y := by simp
  map_smul' c x := by
    have hc : s.symm (algebraMap S.E L c) = algebraMap S.E L (σ.symm c) := by
      apply s.injective
      rw [hs, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    simp only [Algebra.smul_def, map_mul, hc, RingHom.id_apply]
    rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, hs, RingEquiv.apply_symm_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
      RingEquiv.apply_symm_apply]

theorem conj_apply_1 (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a))
    (D : Derivation S.E L L) (x : L) : conj S s σ hs D x = s (D (s.symm x)) := rfl

theorem conj_surjective (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a)) :
    Function.Surjective (conj S s σ hs) := by
  have hs' : ∀ a, s.symm (algebraMap S.E L a) = algebraMap S.E L (σ.symm a) := fun a => by
    apply s.injective
    rw [hs, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  intro D
  refine ⟨conj S s.symm σ.symm hs' D, ?_⟩
  ext x
  simp [conj_apply_1]

theorem derivation_extension_compatibility (D : Derivation S.E L L) (P : S.G.FieldValuedPoint L) (a : Fin S.ω.g) :
    S.point_derivation_coordinate D P a = ∑ l, aeval (P.homogeneous_point_coordinates S.homogeneous) (S.ω.c a (P.exists_chart_for_parameter_fiber S.homogeneous) l) *
      D (P.homogeneous_point_coordinates S.homogeneous l) := by
  simp only [SmoothHomogeneousPresentation.point_derivation_coordinate]
  rw [S.G.sum_assignment_terms S.homogeneous a _ (P.homogeneous_coordinates_compatible S.homogeneous).2 (P.homogeneous_coordinates_compatible S.homogeneous).1]
  rfl

theorem point_derivation_coordinate_add (D D' : Derivation S.E L L) (P : S.G.FieldValuedPoint L) :
    S.point_derivation_coordinate (D + D') P = S.point_derivation_coordinate D P + S.point_derivation_coordinate D' P := by
  funext a
  simp only [derivation_extension_compatibility, Pi.add_apply, Derivation.coe_add, mul_add, Finset.sum_add_distrib]

theorem point_derivation_coordinate_smul (c : L) (D : Derivation S.E L L) (P : S.G.FieldValuedPoint L) :
    S.point_derivation_coordinate (c • D) P = c • S.point_derivation_coordinate D P := by
  funext a
  simp only [derivation_extension_compatibility, Pi.smul_apply, Derivation.coe_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

def derivation_coordinates_3 (P : S.G.FieldValuedPoint L) : Derivation S.E L L →ₗ[L] (Fin S.ω.g → L) where
  toFun D := S.point_derivation_coordinate D P
  map_add' D D' := point_derivation_coordinate_add S D D' P
  map_smul' c D := point_derivation_coordinate_smul S c D P

theorem conjugate_point_derivation_coordinate (s : L ≃ₐ[S.k] L) (σ : S.E ≃+* S.E)
    (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a)) (D : Derivation S.E L L) (Q : S.G.FieldValuedPoint L)
    (a : Fin S.ω.g) :
    S.point_derivation_coordinate (conj S s.toRingEquiv σ hs D) (S.G.map S.homogeneous (s : L →ₐ[S.k] L) Q) a =
      s (S.point_derivation_coordinate D Q a) := by
  simp only [SmoothHomogeneousPresentation.point_derivation_coordinate]
  exact S.G.base_change_of_compatible_maps S.homogeneous (s : L →ₐ[S.k] L) a _ _ (fun t => by
    simp [conj_apply_1]) Q

end

theorem ring_equiv_pow_apply {E : Type} [Field E] (σ : E ≃+* E) (j : ℕ) (a : E) : (σ ^ j) a = σ^[j] a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih => rw [pow_succ, Function.iterate_succ_apply, ← ih]; rfl

theorem arithmetic_action_preserves_membership (S : SmoothHomogeneousPresentation) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (P : S.G.FieldValuedPoint K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E))
    (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.binary_witt_polynomials P ↔ S.arithmeticAction_1 τ p ∈ S.binary_witt_polynomials P) {σ : S.E ≃ₐ[S.k] S.E} (hσ : σ ∈ Γ)
    (b : S.G.FieldValuedPoint S.E) : b ∈ S.point_subgroup P ↔ S.arithmeticAction_1 σ b ∈ S.point_subgroup P := by
  have hinv : ∀ τ ∈ Γ, ∀ b, b ∈ S.point_subgroup P → S.arithmeticAction_1 τ b ∈ S.point_subgroup P := by
    intro τ hτ b hb
    rw [S.mem_point_subgroup_iff] at hb ⊢
    intro p hp
    have h1 : S.arithmeticAction_1 τ (S.arithmeticAction_1 τ⁻¹ p) = p := by
      rw [← Module.End.mul_apply, ← S.matrix_mul_action_eq_comp_apply, mul_inv_cancel, S.one_matrix_action, Module.End.one_apply]
    have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
    rw [← h1, ← map_add]
    exact (hΓ τ hτ _).1 h2
  refine ⟨hinv σ hσ b, fun h => ?_⟩
  have := hinv σ⁻¹ (inv_mem hσ) _ h
  rwa [← Module.End.mul_apply, ← S.matrix_mul_action_eq_comp_apply, inv_mul_cancel, S.one_matrix_action, Module.End.one_apply] at this

theorem finite_place_condition_29 : finite_place_condition_3 := by
  intro h_arg_1447 hSub h_loc_17145 h_arg_13460 h_loc_16952 h_loc_3734 S K _ _ _ _ P hP
  classical
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  obtain ⟨F₀, hF₀, h_arg_1664, -⟩ := h_arg_1447 S K P
  obtain ⟨m, p, e, lam, -, hN, homogeneous_pred⟩ := S.exists_span_description_at_point P
  set C : Set S.E := Set.range fun bounded_aeval_int : Fin p × Fin S.ω.g => lam bounded_aeval_int.1 bounded_aeval_int.2 with hC
  haveI : Finite C := Set.finite_range _ |>.to_subtype
  haveI : FiniteDimensional S.k (IntermediateField.adjoin S.k C) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨F₀ ⊔ IntermediateField.adjoin S.k C, inferInstance, ?_⟩
  intro σ hσ Φ hΦ A hA h_loc_11534
  have h_loc_48 : ∀ x ∈ F₀ ⊔ IntermediateField.adjoin S.k C, σ x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ
  have h_le_6533 : σ ∈ F₀.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => h_loc_48 x (le_sup_left (a := F₀) hx)
  have h_loc_22615 : ∀ b a, σ (lam b a) = lam b a := fun b a =>
    h_loc_48 _ (le_sup_right (a := F₀) (IntermediateField.subset_adjoin S.k C ⟨(b, a), rfl⟩))
  have hstab := arithmetic_action_preserves_membership S P _ h_arg_1664 h_le_6533
  obtain ⟨Ψ, hn, h0, hΨ⟩ := exists_integral_polynomial_relation (S.arithmeticAction_1 σ) (S.point_subgroup P) hstab hΦ
  obtain ⟨𝒰, h_arg_1606, h_arg_4621⟩ := exists_ultrafilter_on_points S P hA.2
  obtain ⟨L, _, _, _, _, g, γ, hgs, hg, hγ, hloc, h_ne_zero_788⟩ := h_loc_16952 S (S.G.FieldValuedPoint S.E) 𝒰
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap S.E L).injective
  obtain ⟨s, hsg, h_loc_1605⟩ := h_ne_zero_788 σ
  have h_le_329 : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a) := by
    intro a
    have := hsg (algebraMap S.E _ a)
    rw [AlgHom.commutes] at this
    have h2 : (fun i => σ ((algebraMap S.E (S.G.FieldValuedPoint S.E → S.E)) a i)) = algebraMap S.E _ (σ a) := by
      funext i
      simp
    rw [this, h2, AlgHom.commutes]
  have hz := fun t {q} {e} (hq : MvPolynomial.IsHomogeneous q e) => ultrafilter_point_transfer S 𝒰 g hg γ hγ t hq
  set ξ := γ id with hξ
  have h_loc_17812 : P.Specialises_1 S.E ξ := by
    intro q e hq h0
    rw [hz id hq]
    filter_upwards [h_arg_1606] with t ht
    exact hA.1 ht q e hq h0
  have h_loc_5188 : ξ.Specialises_1 S.E P := by
    intro q e hq h0
    by_contra eva_108
    rw [hz id hq] at h0
    obtain ⟨t, h1, h2⟩ := (h0.and (h_arg_4621 q e hq eva_108)).exists
    exact h2 h1
  have h_loc_17519 : ∀ B ∈ 𝒰, S.point_specialization_condition (A ∩ B) P := by
    intro B hB q e hq h0
    refine h_loc_5188 q e hq ((hz id hq).2 ?_)
    filter_upwards [Filter.inter_mem h_arg_1606 hB] with t ht
    exact h0 t ht
  have nonvanishing_on_closed_ball_of_frequently : ∀ (u : S.G.FieldValuedPoint S.E → S.G.FieldValuedPoint S.E) (X : Set (S.G.FieldValuedPoint S.E)), (∀ᶠ t in (𝒰 : Filter _), u t ∈ X) →
      S.point_specialization_condition X (γ u) := by
    intro u X hu q e hq h0
    rw [hz u hq]
    filter_upwards [hu] with t ht using h0 _ ht
  obtain ⟨f, h_mem_1235⟩ := SmoothHomogeneousPresentation.projective_polynomial_condition.exists_algebra_hom_on_generated_subalgebra S hP h_loc_17812 h_loc_5188
  let h_loc_1642 : ℕ → S.G.FieldValuedPoint L := fun i => γ fun t => (S.arithmeticAction_1 σ ^ i) t
  have hlt_103 : h_loc_1642 0 = ξ := by
    simp only [h_loc_1642, pow_zero, Module.End.one_apply]
    rfl
  have h_loc_22427 : ∀ i, S.G.map S.homogeneous (s : L →ₐ[S.k] L) (h_loc_1642 i) = h_loc_1642 (i + 1) := by
    intro i
    simp only [h_loc_1642]
    rw [h_loc_1605]
    congr 1
    funext t
    rw [pow_succ', Module.End.mul_apply]
  have h_loc_5765 : ∀ b (v : Fin S.ω.g → S.E), (∃ D, S.point_derivation_coordinate D P = fun a => algebraMap S.E K (v a)) →
      ∑ a, lam b a * v a = 0 := by
    intro b v wed_100
    have h1 := (hN v).1 wed_100
    have := (homogeneous_pred S.E v).2 (by simpa using h1) b
    simpa [smul_eq_mul] using this
  have hrel : ∀ (D : Derivation S.E L L) b, ∑ i ∈ Finset.range (Ψ.natDegree + 1),
      (Ψ.coeff i : L) * ∑ a, lam b a • S.point_derivation_coordinate D (h_loc_1642 i) a = 0 := by
    intro D b
    have h_loc_19099 : S.point_specialization_condition (S.point_subgroup P : Set _) (γ fun t => Polynomial.aeval (S.arithmeticAction_1 σ) Ψ t) :=
      nonvanishing_on_closed_ball_of_frequently _ _ (by filter_upwards [h_arg_1606] with t ht using hΨ t (h_loc_11534 t ht))
    have dependent_of_height_axioms := h_loc_17145 S K L P _ hP h_loc_19099 (lam b) (h_loc_5765 b) D
    have hsum : (γ fun t => Polynomial.aeval (S.arithmeticAction_1 σ) Ψ t) =
        ∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • h_loc_1642 i := by
      have : (fun t => Polynomial.aeval (S.arithmeticAction_1 σ) Ψ t) =
          ∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • fun t => (S.arithmeticAction_1 σ ^ i) t := by
        funext t
        simp [Polynomial.aeval_eq_sum_range, Finset.sum_apply, LinearMap.sum_apply]
      rw [this, map_sum]
      simp only [map_zsmul, h_loc_1642]
    rw [hsum] at dependent_of_height_axioms
    have wed_100 : ∀ a, S.point_derivation_coordinate D (∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • h_loc_1642 i) a =
        ∑ i ∈ Finset.range (Ψ.natDegree + 1), (Ψ.coeff i : L) * S.point_derivation_coordinate D (h_loc_1642 i) a := by
      intro a
      simp only [SmoothHomogeneousPresentation.point_derivation_coordinate, map_sum, map_zsmul, zsmul_eq_mul]
    simp only [wed_100, Finset.smul_sum, Finset.mul_sum] at dependent_of_height_axioms ⊢
    rw [Finset.sum_comm] at dependent_of_height_axioms
    rw [← dependent_of_height_axioms]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [Algebra.smul_def]
    ring
  let W : Derivation S.E L L →ₗ[L] (Fin Ψ.natDegree × Fin p → L) :=
    { toFun := fun D ib => ∑ a, lam ib.2 a • S.point_derivation_coordinate D (h_loc_1642 ib.1) a
      map_add' := fun D D' => by
        funext ib
        simp only [point_derivation_coordinate_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c D => by
        funext ib
        simp only [point_derivation_coordinate_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring }
  set projective_family_weight_2 : L ≃+* L := s.toRingEquiv with h_lt_54
  set σR : S.E ≃+* S.E := σ.toRingEquiv with h_loc_7330
  have h_loc_11244 : ∀ a, projective_family_weight_2 (algebraMap S.E L a) = algebraMap S.E L (σR a) := h_le_329
  have h_loc_744 : ∀ b a (x : L), s (lam b a • x) = lam b a • s x := by
    intro b a x
    rw [Algebra.smul_def, map_mul, h_le_329, h_loc_22615, ← Algebra.smul_def]
  have hvs : ∀ D i a, s (S.point_derivation_coordinate D (h_loc_1642 i) a) = S.point_derivation_coordinate (conj S projective_family_weight_2 σR h_loc_11244 D) (h_loc_1642 (i + 1)) a := by
    intro D i a
    rw [← h_loc_22427, conjugate_point_derivation_coordinate S s σR h_le_329]
  have exists_square_parameter_configuration : ∀ D, (fun ib => s (W D ib)) =
      ((exists_conjugate_companion_of_trace_zero Ψ p).map (algebraMap ℚ L)).mulVec (W (conj S projective_family_weight_2 σR h_loc_11244 D)) := by
    intro D
    funext ib
    rw [companion_matrix_mul_vec_apply]
    simp only [W, LinearMap.coe_mk, AddHom.coe_mk, map_sum, h_loc_744, hvs]
    split_ifs with h
    · rfl
    · have hi : (ib.1 : ℕ) + 1 = Ψ.natDegree := by omega
      have hr := hrel (conj S projective_family_weight_2 σR h_loc_11244 D) ib.2
      rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range (fun i => (Ψ.coeff i : L) *
        ∑ a, lam ib.2 a • S.point_derivation_coordinate (conj S projective_family_weight_2 σR h_loc_11244 D) (h_loc_1642 i) a), Polynomial.coeff_natDegree] at hr
      have hlead : (Ψ.leadingCoeff : L) ≠ 0 := by
        have : Ψ ≠ 0 := by
          rintro rfl
          simp at hn
        exact_mod_cast Polynomial.leadingCoeff_ne_zero.2 this
      rw [hi, eq_div_iff hlead]
      linear_combination hr
  have hT : ∀ v ∈ LinearMap.range W, ∃ u ∈ LinearMap.range W,
      (fun i => projective_family_weight_2 (v i)) = ((exists_conjugate_companion_of_trace_zero Ψ p).map (algebraMap ℚ L)).mulVec u := by
    rintro v ⟨D, rfl⟩
    exact ⟨W (conj S projective_family_weight_2 σR h_loc_11244 D), ⟨_, rfl⟩, exists_square_parameter_configuration D⟩
  have h_loc_22525 : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ σR^[j] a = a := fun a => exists_pos_iterate_eq_of_algebraic σ a
  have hE := h_loc_3734 S.E σR (fun a => by
    obtain ⟨j, hj, h⟩ := h_loc_22525 a
    exact ⟨j, hj, by rw [ring_equiv_pow_apply]; exact h⟩) (Fin Ψ.natDegree × Fin p) (exists_conjugate_companion_of_trace_zero Ψ p)
    (is_unit_of_constant_coeff_ne_zero p h0)
  obtain ⟨j, hj, h_loc_10535⟩ := exists_semilinear_invariant_subspace σR (exists_conjugate_companion_of_trace_zero Ψ p) hE 𝒰 g hgs hg projective_family_weight_2 hsg
  obtain ⟨Y, h_le_6454, h_le_5311⟩ := h_arg_13460 S L Ψ.natDegree p (fun i => h_loc_1642 i) lam
  have h_mem_2058 : ∀ y ∈ Y, projective_family_weight_2^[j] y = y := by
    intro y hy
    rw [← ring_equiv_pow_apply]
    refine h_le_6454 (projective_family_weight_2 ^ j) (fun D => ?_) y hy
    obtain ⟨D', hD'⟩ := h_loc_10535 _ hT (W D) ⟨D, rfl⟩
    refine ⟨D', ?_⟩
    funext i
    rw [ring_equiv_pow_apply]
    exact (congrFun hD' i).symm
  have h_loc_3813 : ∀ (D : Derivation S.E L L) (v : Fin p → S.E),
      (∀ b, ∑ a, lam b a • S.point_derivation_coordinate D ξ a = algebraMap S.E L (v b)) → ∀ b, v b = 0 := by
    intro D v wed_100 b
    obtain ⟨u', hu'⟩ := exists_solution_over_base lam v (S.point_derivation_coordinate D ξ) wed_100
    have hk : ∀ b, ∑ a, lam b a • (fun a => S.point_derivation_coordinate D ξ a - algebraMap S.E L (u' a)) a = 0 := by
      intro b
      have h1 : ∑ a, lam b a • algebraMap S.E L (u' a) = algebraMap S.E L (v b) := by
        rw [← hu' b, map_sum]
        simp only [Algebra.smul_def, map_mul]
      simp only [smul_sub, Finset.sum_sub_distrib, wed_100 b, h1, sub_self]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 ((homogeneous_pred L _).1 hk)
    have lie_bracket_eq_zero_of_ne : ∀ i, ∃ h_loc_19502 : Derivation S.E L L, S.point_derivation_coordinate h_loc_19502 ξ = fun a => algebraMap S.E L (e i a) := by
      intro i
      rw [← h_mem_1235]
      exact (S.homogeneous_eval_iff_derivation f P (e i)).2 ((hN (e i)).2 (Submodule.subset_span ⟨i, rfl⟩))
    choose h_loc_19502 h_loc_20039 using lie_bracket_eq_zero_of_ne
    have hconst : S.point_derivation_coordinate (D - ∑ i, c i • h_loc_19502 i) (S.G.map S.homogeneous (f.restrictScalars S.k) P) =
        fun a => algebraMap S.E L (u' a) := by
      rw [h_mem_1235]
      change derivation_coordinates_3 S ξ (D - ∑ i, c i • h_loc_19502 i) = _
      rw [map_sub, map_sum]
      simp only [map_smul]
      change S.point_derivation_coordinate D ξ - ∑ i, c i • S.point_derivation_coordinate (h_loc_19502 i) ξ = _
      simp only [h_loc_20039]
      rw [hc]
      funext a
      simp
    have h_loc_22953 := (hN u').1 ((S.homogeneous_eval_iff_derivation f P u').1 ⟨_, hconst⟩)
    have := (homogeneous_pred S.E u').2 (by simpa using h_loc_22953) b
    rw [← hu' b]
    simpa [smul_eq_mul] using this
  have hpos : 0 < Ψ.natDegree := hn
  let i0 : Fin Ψ.natDegree := ⟨0, hpos⟩
  have hμ : ∀ b, ∀ v : Fin Ψ.natDegree × Fin p → S.E, (∃ D, W D = fun i => algebraMap S.E L (v i)) →
      ∑ i, (fun i' => if i' = (i0, b) then (1 : S.E) else 0) i * v i = 0 := by
    rintro b v ⟨D, hD⟩
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine h_loc_3813 D (fun b' => v (i0, b')) (fun b' => ?_) b
    have := congrFun hD (i0, b')
    change ∑ a, lam b' a • S.point_derivation_coordinate D (h_loc_1642 0) a = _ at this
    rwa [hlt_103] at this
  choose ScaleDominates tb yb halg hrep using fun b => h_le_5311 _ (hμ b)
  have hw0 : ∀ b D, ∑ i, (fun i' => if i' = (i0, b) then (1 : S.E) else 0) i • W D i =
      ∑ a, lam b a • S.point_derivation_coordinate D ξ a := by
    intro b D
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change ∑ a, lam b a • S.point_derivation_coordinate D (h_loc_1642 0) a = _
    rw [hlt_103]
  have hr : ∀ b D, ∑ a, lam b a • S.point_derivation_coordinate D ξ a = ∑ k, tb b k * D (yb b k) :=
    fun b D => (hw0 b D).symm.trans (hrep b D)
  let Z : Finset L := Finset.univ.biUnion fun b => Finset.univ.image (tb b) ∪ Finset.univ.image (yb b)
  obtain ⟨J, blo_104, h_loc_24945⟩ := conjugation_finite_set_bound σR h_loc_22525 projective_family_weight_2 h_loc_11244 Y hj h_mem_2058 Z (by
    intro z hz
    simp only [Z, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨b, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ := hz
    · exact (halg b k).1
    · exact (halg b k).2)
  have ht : ∀ b k, projective_family_weight_2^[J] (tb b k) = tb b k := fun b k => h_loc_24945 _ (Finset.mem_biUnion.2
    ⟨b, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have hy : ∀ b k, projective_family_weight_2^[J] (yb b k) = yb b k := fun b k => h_loc_24945 _ (Finset.mem_biUnion.2
    ⟨b, Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have h_loc_11490 : ∀ (J : ℕ) (D : Derivation S.E L L) a,
      S.point_derivation_coordinate ((conj S projective_family_weight_2 σR h_loc_11244)^[J] D) (h_loc_1642 J) a = projective_family_weight_2^[J] (S.point_derivation_coordinate D ξ a) := by
    intro J
    induction J with
    | zero => intro D a; simp [hlt_103]
    | succ J ih =>
      intro D a
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, ← hvs]
      rfl
  have h_loc_24870 : ∀ (J : ℕ) (D : Derivation S.E L L) x,
      ((conj S projective_family_weight_2 σR h_loc_11244)^[J] D) (projective_family_weight_2^[J] x) = projective_family_weight_2^[J] (D x) := by
    intro J
    induction J with
    | zero => intro D x; rfl
    | succ J ih =>
      intro D x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', conj_apply_1,
        RingEquiv.symm_apply_apply, ih]
  have h_loc_13024 : ∀ (J : ℕ) b a (x : L), projective_family_weight_2^[J] (lam b a • x) = lam b a • projective_family_weight_2^[J] x := by
    intro J b a
    induction J with
    | zero => intro x; rfl
    | succ J ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact h_loc_744 b a _
  have hfin : ∀ b (D' : Derivation S.E L L),
      ∑ a, lam b a • S.point_derivation_coordinate D' (h_loc_1642 J) a = ∑ a, lam b a • S.point_derivation_coordinate D' ξ a := by
    intro b D'
    obtain ⟨D, rfl⟩ := (conj_surjective S projective_family_weight_2 σR h_loc_11244).iterate J D'
    have e1 : ∑ a, lam b a • S.point_derivation_coordinate ((conj S projective_family_weight_2 σR h_loc_11244)^[J] D) (h_loc_1642 J) a =
        (projective_family_weight_2 ^ J) (∑ a, lam b a • S.point_derivation_coordinate D ξ a) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [h_loc_11490, ring_equiv_pow_apply, h_loc_13024]
    rw [e1, hr b D, hr b, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ring_equiv_pow_apply, ring_equiv_pow_apply, ht, ← h_loc_24870, hy]
  set δ := γ fun t => (S.arithmeticAction_1 σ ^ J) t - t with hδ
  have prime_measure_eq_3 : δ = h_loc_1642 J - ξ := by
    rw [hδ, ← map_sub]
    rfl
  have h_ne_zero_893 : S.ThetaRelationEmbedding P δ := by
    intro h_loc_24045 h_lt_96 D
    obtain ⟨c, hc⟩ := exists_linear_combination_of_kernel_inclusion lam h_loc_24045 (fun v wed_100 => h_lt_96 v ((hN v).2 (by
      have := (homogeneous_pred S.E v).1 (fun b => by simpa [smul_eq_mul] using wed_100 b)
      simpa using this)))
    have hsub : ∀ a, S.point_derivation_coordinate D (h_loc_1642 J - ξ) a = S.point_derivation_coordinate D (h_loc_1642 J) a - S.point_derivation_coordinate D ξ a := fun a => by
      simp only [SmoothHomogeneousPresentation.point_derivation_coordinate, map_sub]
    have key : ∀ Z : Fin S.ω.g → L, ∑ a, (∑ b, c b • lam b) a • Z a = ∑ b, c b • ∑ a, lam b a • Z a := by
      intro Z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm
    rw [prime_measure_eq_3, hc, key]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [hsub, smul_sub, Finset.sum_sub_distrib, hfin b D, sub_self, smul_zero]
  have h_loc_14725 := hSub S K L P δ hP h_ne_zero_893
  obtain ⟨t₀, ht₀⟩ := (hloc fun t => (S.arithmeticAction_1 σ ^ J) t - t).exists
  refine ⟨J, (S.arithmeticAction_1 σ ^ J) t₀ - t₀, blo_104, fun t ht => hA.1 ht.1, ?_⟩
  intro q e hq h0
  exact h_loc_17519 _ (hloc fun t => (S.arithmeticAction_1 σ ^ J) t - t) q e hq fun x hx => h0 x ⟨hx.1, h_loc_14725 _ hx.2 _ ht₀⟩

end Corollaries_1.LogCotangent_1.finite_place_condition_3
