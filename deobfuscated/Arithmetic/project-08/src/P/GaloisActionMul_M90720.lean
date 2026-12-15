module
public import P.RootTranslationCondition_M10717

@[expose] public section

noncomputable section

namespace Corollaries_1.zilber_pink_conjecture_1

open Corollaries_1 Module Matrix
open scoped Classical

namespace exists_galois_stable_torsion_basis

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
  {e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W}

private theorem galois_action_mul_2 (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_representation_space W) :
    galois_action_on_points W (σ * τ) P = galois_action_on_points W σ (galois_action_on_points W τ P) := by
  cases P <;> rfl

private theorem galois_action_one (P : weierstrass_representation_space W) : galois_action_on_points W 1 P = P := by
  cases P <;> rfl

private theorem galois_action_mem_range (he : torsion_basis_condition_1 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    galois_action_on_points W σ (e v) ∈ e.range := by
  refine he.2 _ ?_
  have wed_100 : p • v = 0 := by
    ext i
    simp
  rw [← map_nsmul, ← map_nsmul, wed_100, map_zero, map_zero]

private def torsion_galois_action (he : torsion_basis_condition_1 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : Fin 2 → ZMod p :=
  Classical.choose (AddMonoidHom.mem_range.mp (galois_action_mem_range he σ v))

private theorem galois_action_on_torsion_2 (he : torsion_basis_condition_1 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : e (torsion_galois_action he σ v) = galois_action_on_points W σ (e v) :=
  Classical.choose_spec (AddMonoidHom.mem_range.mp (galois_action_mem_range he σ v))

private def torsion_galois_add_hom (he : torsion_basis_condition_1 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) where
  toFun := torsion_galois_action he σ
  map_zero' := he.1 (by rw [galois_action_on_torsion_2, map_zero, map_zero])
  map_add' v w := he.1 (by rw [map_add, galois_action_on_torsion_2, galois_action_on_torsion_2, galois_action_on_torsion_2, map_add, map_add])

private def weierstrass_endomorphism_matrix (he : torsion_basis_condition_1 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  LinearMap.toMatrix' ((torsion_galois_add_hom he σ).toZModLinearMap p)

private theorem galois_matrix_mul_vec (he : torsion_basis_condition_1 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : e (weierstrass_endomorphism_matrix he σ *ᵥ v) = galois_action_on_points W σ (e v) := by
  rw [weierstrass_endomorphism_matrix, LinearMap.toMatrix'_mulVec]
  exact galois_action_on_torsion_2 he σ v

private theorem zmod_matrix_ext_of_mul_vec_eq {A B : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : ∀ v, A *ᵥ v = B *ᵥ v) :
    A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private def torsion_action_matrix_hom (he : torsion_basis_condition_1 W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun := weierstrass_endomorphism_matrix he
  map_one' := zmod_matrix_ext_of_mul_vec_eq fun v => he.1 (by rw [galois_matrix_mul_vec, galois_action_one, one_mulVec])
  map_mul' σ τ := zmod_matrix_ext_of_mul_vec_eq fun v => he.1 (by
    rw [galois_matrix_mul_vec, ← mulVec_mulVec, galois_matrix_mul_vec, galois_matrix_mul_vec, galois_action_mul_2])

private def torsion_galois_representation_2 (he : torsion_basis_condition_1 W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p) :=
  (torsion_action_matrix_hom he).toHomUnits

private theorem torsion_galois_action_apply (he : torsion_basis_condition_1 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : galois_action_on_points W σ (e v) = e ((torsion_galois_representation_2 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) :=
  (galois_matrix_mul_vec he σ v).symm


private def affine_point_coordinates_1 : weierstrass_representation_space W → Set (AlgebraicClosure F)
  | .zero => ∅
  | .some x y _ => {x, y}

private theorem finite_affine_point_coordinates (P : weierstrass_representation_space W) : (affine_point_coordinates_1 P).Finite := by
  cases P <;> simp [affine_point_coordinates_1]

private theorem galois_point_eq_of_fixes_coords (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_representation_space W)
    (h : ∀ z ∈ affine_point_coordinates_1 P, σ z = z) : galois_action_on_points W σ P = P := by
  cases P with
  | zero => rfl
  | some x y hxy =>
    simp only [affine_point_coordinates_1, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at h
    simp [galois_action_on_points, WeierstrassCurve.Affine.Point.map_some, h.1, h.2]

private def torsion_field (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) : IntermediateField F (AlgebraicClosure F) :=
  IntermediateField.adjoin F (⋃ v, affine_point_coordinates_1 (e v))

private theorem finite_dimensional_torsion_field : FiniteDimensional F (torsion_field e) := by
  have : Finite (⋃ v, affine_point_coordinates_1 (e v)) := (Set.finite_iUnion fun v => finite_affine_point_coordinates _).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

private theorem fixing_subgroup_le_torsion_ker (he : torsion_basis_condition_1 W p e) :
    (torsion_field e).fixingSubgroup ≤ (torsion_galois_representation_2 he).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker]
  ext1
  refine zmod_matrix_ext_of_mul_vec_eq fun v => he.1 ?_
  rw [← torsion_galois_action_apply he, Units.val_one, one_mulVec]
  refine galois_point_eq_of_fixes_coords σ _ fun z hz => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ z ?_
  exact IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨v, hz⟩)

private theorem is_open_torsion_comap (he : torsion_basis_condition_1 W p e) (H : Subgroup (GL (Fin 2) (ZMod p))) :
    IsOpen (H.comap (torsion_galois_representation_2 he) : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) := by
  have := finite_dimensional_torsion_field (e := e)
  refine Subgroup.isOpen_mono ?_ (IntermediateField.fixingSubgroup_isOpen (torsion_field e))
  refine (fixing_subgroup_le_torsion_ker he).trans fun σ hσ => ?_
  rw [Subgroup.mem_comap, (MonoidHom.mem_ker).1 hσ]
  exact H.one_mem

private theorem exists_field_of_fixed_elements [NumberField F]
    (S : Subgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (hS : IsOpen (S : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))) (h0 : S.index ≠ 0) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ finrank F K ≤ S.index ∧
      K.fixingSubgroup ≤ S := by
  set K := IntermediateField.fixedField S
  have hK : K.fixingSubgroup = S :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨S, Subgroup.isClosed_of_isOpen S hS⟩
  have hfd : FiniteDimensional F K := (InfiniteGalois.isOpen_iff_finite K).1 (by rw [hK]; exact hS)
  refine ⟨K, hfd, ?_, hK.le⟩
  have : S.FiniteIndex := ⟨h0⟩
  rw [← AlgHom.card F K (AlgebraicClosure F), Fintype.card_eq_nat_card]
  refine Nat.card_le_card_of_surjective (Quotient.lift (s := QuotientGroup.leftRel S)
    (fun σ => (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp K.val) ?_) ?_
  · intro σ τ hστ
    have hmem : σ⁻¹ * τ ∈ K.fixingSubgroup := hK ▸ QuotientGroup.leftRel_apply.mp hστ
    ext x
    have hx := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hmem x x.2
    calc σ x = σ ((σ⁻¹ * τ) x) := by rw [hx]
      _ = τ x := by simp [AlgEquiv.mul_apply]
  · intro φ
    refine ⟨QuotientGroup.mk (AlgEquiv.ofBijective (φ.liftNormal (AlgebraicClosure F))
      (AlgHom.normal_bijective F _ _ _)), ?_⟩
    ext x
    exact φ.liftNormal_commutes (AlgebraicClosure F) x

private theorem torsion_representation_image [NumberField F] (he : torsion_basis_condition_1 W p e)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (hA : matrix_subset_condition A) (H : Subgroup (GL (Fin 2) (ZMod p)))
    (hH : ∀ σ, torsion_galois_representation_2 he σ ∈ H → (torsion_galois_representation_2 he σ : Matrix (Fin 2) (Fin 2) (ZMod p))ᵀ ∈ A)
    (h0 : H.relIndex (torsion_galois_representation_2 he).range ≠ 0) (h_le_2297 : H.relIndex (torsion_galois_representation_2 he).range ≤ 60) :
    ∃ (K : IntermediateField F (AlgebraicClosure F)) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
      FiniteDimensional F K ∧ finrank F K ≤ 60 ∧ matrix_subset_condition A ∧
      ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, galois_action_on_points W σ (e a) = e (a ᵥ* g) := by
  rw [← Subgroup.index_comap] at h0 h_le_2297
  obtain ⟨K, hfd, exists_weighted_homogeneous_monic_relation, hK⟩ := exists_field_of_fixed_elements _ (is_open_torsion_comap he H) h0
  refine ⟨K, A, hfd, exists_weighted_homogeneous_monic_relation.trans h_le_2297, hA, fun σ hσ => ⟨_, hH σ (hK hσ), ?_, fun a => ?_⟩⟩
  · rw [Matrix.isUnit_iff_isUnit_det, det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact Units.isUnit _
  · rw [vecMul_transpose]
    exact torsion_galois_action_apply he σ a

private theorem commuting_matrix_eq_linear_combination_1 {J M : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : zmod_two_by_two_matrix_condition J)
    (h : M * J = J * M) : ∃ s t : ZMod p, M = s • 1 + t • J := by
  obtain ⟨trace_bound_of_entry_bounds, hsq⟩ := blo_104
  rw [trace_fin_two] at trace_bound_of_entry_bounds
  have hb : J 0 1 ≠ 0 := by
    intro hb
    apply hsq (J 0 0)
    rw [det_fin_two, hb]
    linear_combination J 0 0 * trace_bound_of_entry_bounds
  have h_loc_19828 := congrFun (congrFun h 0) 0
  have hei_103 := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h_loc_19828 hei_103
  set t := M 0 1 / J 0 1
  have ht : t * J 0 1 = M 0 1 := div_mul_cancel₀ _ hb
  refine ⟨M 0 0 - t * J 0 0, t, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp [ht]
  · simp
    apply mul_right_cancel₀ hb
    linear_combination (-1 : ZMod p) * h_loc_19828 - J 1 0 * ht
  · simp
    apply mul_right_cancel₀ hb
    linear_combination (-1 : ZMod p) * hei_103 + (J 0 0 - J 1 1) * ht

private theorem kernel_vector_eq_smul {N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hN : N ≠ 0)
    {v w : Fin 2 → ZMod p} (height_cons_one_le_sum : v ≠ 0) (wed_100 : N *ᵥ v = 0) (hw : N *ᵥ w = 0) : ∃ c : ZMod p, w = c • v := by
  obtain ⟨i, hi⟩ : ∃ i, N i 0 ≠ 0 ∨ N i 1 ≠ 0 := by
    by_contra! h
    exact hN (Matrix.ext fun i j => by fin_cases j <;> simp [(h i).1, (h i).2])
  have is_analytic_over_of_involution_preserving := congrFun wed_100 i
  have signed_coordinate_entry_1 := congrFun hw i
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at is_analytic_over_of_involution_preserving signed_coordinate_entry_1
  have hD : v 0 * w 1 - v 1 * w 0 = 0 := by
    rcases hi with hi | hi
    · apply mul_left_cancel₀ hi
      linear_combination w 1 * is_analytic_over_of_involution_preserving - v 1 * signed_coordinate_entry_1
    · apply mul_left_cancel₀ hi
      linear_combination v 0 * signed_coordinate_entry_1 - w 0 * is_analytic_over_of_involution_preserving
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => height_cons_one_le_sum (by ext k; fin_cases k <;> simp [h0, h1])
    have hw0 : v 1 * w 0 = 0 := by linear_combination -hD + w 1 * h0
    refine ⟨w 1 / v 1, ?_⟩
    ext k
    fin_cases k
    · simp [h0, (mul_eq_zero.1 hw0).resolve_left h1]
    · simp [div_mul_cancel₀ _ h1]
  · refine ⟨w 0 / v 0, ?_⟩
    ext k
    fin_cases k
    · simp [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]
      linear_combination hD

private theorem exists_common_invariant_line (hp2 : (2 : ZMod p) ≠ 0) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (trace_bound_of_entry_bounds : J.trace = 0) (dif_105 : J.det ≠ 0) {a : ZMod p} (ha : a ^ 2 + J.det = 0) :
    ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ M : Matrix (Fin 2) (Fin 2) (ZMod p), M * J = J * M →
      ∃ c : ZMod p, M *ᵥ v = c • v := by
  rw [trace_fin_two] at trace_bound_of_entry_bounds
  set N := J - a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))
  have hN : N ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    simp [N] at h0 h1
    have h2 : 2 * a = 0 := by linear_combination trace_bound_of_entry_bounds - h0 - h1
    have ha0 : a = 0 := (mul_eq_zero.1 h2).resolve_left hp2
    exact dif_105 (by linear_combination ha - a * ha0)
  have h_le_4383 : N.det = 0 := by
    rw [det_fin_two] at ha ⊢
    simp [N]
    linear_combination ha - a * trace_bound_of_entry_bounds
  obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h_le_4383
  refine ⟨v, height_cons_one_le_sum, fun M hM => ?_⟩
  obtain ⟨c, hc⟩ := kernel_vector_eq_smul hN height_cons_one_le_sum wed_100 (w := M *ᵥ v) (by
    have hNM : N * M = M * N := by
      simp only [N, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hM]
    rw [mulVec_mulVec, hNM, ← mulVec_mulVec, wed_100, mulVec_zero])
  exact ⟨c, hc⟩

private theorem not_commute_and_anticommute (hp2 : (2 : ZMod p) ≠ 0) {J g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (blo_104 : J.det ≠ 0) (hg : g.det ≠ 0) (h1 : g * J = J * g) (h2 : g * J = -(J * g)) : False := by
  have h : (2 : ZMod p) • (J * g) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (h1 ▸ h2)
  have hz := congrArg det ((smul_eq_zero.mp h).resolve_left hp2)
  rw [det_mul, Matrix.det_zero] at hz
  exact mul_ne_zero blo_104 hg hz

end exists_galois_stable_torsion_basis

open exists_galois_stable_torsion_basis in
theorem exists_stable_torsion_basis : exists_galois_stable_torsion_basis := by
  intro h_arg_12723 h_arg_5294 F _ _ W p _ e five_le_prime_1 he h_loc_15676
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h_loc_18850 : ∀ σ, (torsion_galois_representation_2 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := fun σ =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero
  by_cases h_loc_3522 : p ∣ Nat.card (torsion_galois_representation_2 he).range
  · rcases h_arg_12723 p _ h_loc_3522 with ⟨v, height_cons_one_le_sum, wed_100⟩ | special_linear
    · refine torsion_representation_image he (residue_matrix_fiber v) (Or.inl ⟨v, height_cons_one_le_sum, rfl⟩) ⊤ (fun σ _ => ?_) (by simp) (by simp)
      obtain ⟨c, hc⟩ := wed_100 _ ⟨σ, rfl⟩
      exact ⟨c, by rw [vecMul_transpose, hc]⟩
    · exfalso
      refine h_loc_15676 ⟨e, he, fun g => ?_⟩
      obtain ⟨σ, hσ⟩ := special_linear g
      exact ⟨σ, fun v => by rw [torsion_galois_action_apply he, hσ]; rfl⟩
  · rcases h_arg_5294 p _ five_le_prime_1 h_loc_3522 with ⟨J, trace_bound_of_entry_bounds, dif_105, blo_104⟩ | ⟨hidx, -⟩
    · set h_loc_22690 := Matrix.GeneralLinearGroup.mkOfDetNeZero J dif_105
      set H := Subgroup.centralizer {h_loc_22690}
      have hcomm : ∀ σ, (torsion_galois_representation_2 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * torsion_galois_representation_2 he σ ∨
          (torsion_galois_representation_2 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * torsion_galois_representation_2 he σ) :=
        fun σ => blo_104 _ ⟨σ, rfl⟩
      have h_loc_3793 : (h_loc_22690 : Matrix (Fin 2) (Fin 2) (ZMod p)) = J := rfl
      have hmem : ∀ σ, torsion_galois_representation_2 he σ ∈ H ↔
          (torsion_galois_representation_2 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * torsion_galois_representation_2 he σ := by
        intro σ
        rw [Subgroup.mem_centralizer_singleton_iff, Units.ext_iff, Units.val_mul, Units.val_mul, h_loc_3793]
      have hidx : (H.comap (torsion_galois_representation_2 he)).index ≤ 2 ∧ (H.comap (torsion_galois_representation_2 he)).index ≠ 0 := by
        by_cases szp_100 : ∀ σ, σ ∈ H.comap (torsion_galois_representation_2 he)
        · rw [(Subgroup.eq_top_iff' _).2 szp_100, Subgroup.index_top]
          omega
        · push Not at szp_100
          obtain ⟨σ₀, h_ne_zero_819⟩ := szp_100
          rw [Subgroup.mem_comap, hmem] at h_ne_zero_819
          have hY := (hcomm σ₀).resolve_left h_ne_zero_819
          have h2 : (H.comap (torsion_galois_representation_2 he)).index = 2 := by
            refine Subgroup.index_eq_two_iff.2 ⟨σ₀, fun b => ?_⟩
            simp only [Subgroup.mem_comap, hmem]
            rw [map_mul, Units.val_mul]
            set X := (torsion_galois_representation_2 he b : Matrix (Fin 2) (Fin 2) (ZMod p))
            set Y := (torsion_galois_representation_2 he σ₀ : Matrix (Fin 2) (Fin 2) (ZMod p))
            have hXY : (X * Y).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero (h_loc_18850 b) (h_loc_18850 σ₀)
            rcases hcomm b with hX | hX
            · have hP : X * Y * J = -(J * (X * Y)) := by
                rw [mul_assoc, hY, mul_neg, ← mul_assoc, hX, mul_assoc]
              exact Or.inr ⟨hX, fun h => not_commute_and_anticommute hp2 dif_105 hXY h hP⟩
            · have hP : X * Y * J = J * (X * Y) := by
                rw [mul_assoc, hY, mul_neg, ← mul_assoc, hX, neg_mul, neg_neg, mul_assoc]
              exact Or.inl ⟨hP, fun h => not_commute_and_anticommute hp2 dif_105 (h_loc_18850 b) h hX⟩
          omega
      rw [Subgroup.index_comap] at hidx
      by_cases hs : ∃ a : ZMod p, a ^ 2 + J.det = 0
      · obtain ⟨a, ha⟩ := hs
        obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := exists_common_invariant_line hp2 trace_bound_of_entry_bounds dif_105 ha
        refine torsion_representation_image he (residue_matrix_fiber v) (Or.inl ⟨v, height_cons_one_le_sum, rfl⟩) H (fun σ hσ => ?_) hidx.2
          (by omega)
        obtain ⟨c, hc⟩ := wed_100 _ ((hmem σ).1 hσ)
        exact ⟨c, by rw [vecMul_transpose, hc]⟩
      · push Not at hs
        have h_exists_25 : zmod_two_by_two_matrix_condition J := ⟨trace_bound_of_entry_bounds, hs⟩
        have hJt : zmod_two_by_two_matrix_condition Jᵀ := ⟨by rwa [trace_transpose], by simpa [det_transpose] using hs⟩
        refine torsion_representation_image he (matrix_orbit Jᵀ) (Or.inr ⟨Jᵀ, hJt, rfl⟩) H (fun σ hσ => ?_) hidx.2
          (by omega)
        obtain ⟨s, t, hst⟩ := commuting_matrix_eq_linear_combination_1 h_exists_25 ((hmem σ).1 hσ)
        exact ⟨s, t, by rw [hst, transpose_add, transpose_smul, transpose_one, transpose_smul]⟩
    · have height_cons_one_le_sum : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
      refine torsion_representation_image he (residue_matrix_fiber ![1, 0]) (Or.inl ⟨_,               height_cons_one_le_sum, rfl⟩) (Subgroup.center _)
        (fun σ hσ => ?_) (by omega) (by omega)
      obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hσ
      refine ⟨c, ?_⟩
      rw [vecMul_transpose, ← hc]
      ext i
      fin_cases i <;> simp

end Corollaries_1.zilber_pink_conjecture_1
