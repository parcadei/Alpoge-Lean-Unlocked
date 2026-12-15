import Mathlib
import P.RootPairingTrichotomy_M88794
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

variable {g : ℕ}

private def upper_half_plane_transform (R : Type) [CommRing R] (γ : GermExpressionBound g) : upper_half_plane_relation g R → upper_half_plane_relation g R :=
  fun b => period_relation_action R γ b - b

private def rational_period_endomorphisms (R : Type) [Field R] [CharZero R] (Γ : Subgroup (GermExpressionBound g)) :
    Submodule ℚ (upper_half_plane_relation g R → upper_half_plane_relation g R) :=
  Submodule.span ℚ (upper_half_plane_transform R '' (Γ : Set (GermExpressionBound g)))

private def rational_period_action (R : Type) [Field R] [CharZero R] (a : upper_half_plane_relation g ℚ) : upper_half_plane_relation g R → upper_half_plane_relation g R :=
  fun b => a.map (Rat.cast : ℚ → R) * b - b * a.map (Rat.cast : ℚ → R)

private lemma map_rat_cast_eq_map_matrix (R : Type) [Field R] [CharZero R] (a : upper_half_plane_relation g ℚ) :
    a.map (Rat.cast : ℚ → R) = (Rat.castHom R).mapMatrix a := rfl

private lemma integral_matrix_mul (R : Type) [CommRing R] (γ δ : GermExpressionBound g) :
    integral_matrix_over_ring R (γ * δ) = integral_matrix_over_ring R γ * integral_matrix_over_ring R δ := by
  show (γ.1 * δ.1).map (Int.castRingHom R) = γ.1.map (Int.castRingHom R) * δ.1.map (Int.castRingHom R)
  exact Matrix.map_mul

private lemma period_relation_action_mul (R : Type) [CommRing R] (γ δ : GermExpressionBound g) (b : upper_half_plane_relation g R) :
    period_relation_action R (γ * δ) b = period_relation_action R γ (period_relation_action R δ b) := by
  simp only [period_relation_action, _root_.mul_inv_rev, integral_matrix_mul, Matrix.mul_assoc]

private lemma period_relation_action_add (R : Type) [CommRing R] (γ : GermExpressionBound g) (x y : upper_half_plane_relation g R) :
    period_relation_action R γ (x + y) = period_relation_action R γ x + period_relation_action R γ y := by
  simp only [period_relation_action, Matrix.mul_add, Matrix.add_mul]

private lemma period_relation_action_smul (R : Type) [Field R] [CharZero R] (γ : GermExpressionBound g) (q : ℚ) (x : upper_half_plane_relation g R) :
    period_relation_action R γ (q • x) = q • period_relation_action R γ x := by
  simp only [period_relation_action, ← Rat.cast_smul_eq_qsmul R, Matrix.mul_smul, Matrix.smul_mul]

private lemma action_difference_comp (R : Type) [CommRing R] (γ δ : GermExpressionBound g) :
    upper_half_plane_transform R γ ∘ upper_half_plane_transform R δ = upper_half_plane_transform R (γ * δ) - upper_half_plane_transform R γ - upper_half_plane_transform R δ := by
  funext b
  simp only [Function.comp_apply, Pi.sub_apply, upper_half_plane_transform, period_relation_action_mul]
  rw [show period_relation_action R γ (period_relation_action R δ b - b) = period_relation_action R γ (period_relation_action R δ b) - period_relation_action R γ b by
    simp only [period_relation_action, Matrix.mul_sub, Matrix.sub_mul]]
  abel

private lemma comp_mem_submodule (R : Type) [Field R] [CharZero R] (Γ : Subgroup (GermExpressionBound g))
    {f h : upper_half_plane_relation g R → upper_half_plane_relation g R} (hf : f ∈ rational_period_endomorphisms R Γ) (hh : h ∈ rational_period_endomorphisms R Γ) :
    f ∘ h ∈ rational_period_endomorphisms R Γ := by
  have generator : ∀ γ ∈ Γ, upper_half_plane_transform R γ ∘ h ∈ rational_period_endomorphisms R Γ := by
    intro γ hγ
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨δ, hδ, rfl⟩ := hx
      rw [action_difference_comp]
      exact sub_mem (sub_mem (Submodule.subset_span ⟨_, Γ.mul_mem hγ hδ, rfl⟩)
        (Submodule.subset_span ⟨_, hγ, rfl⟩)) (Submodule.subset_span ⟨_, hδ, rfl⟩)
    | zero =>
      have house_zero_2 : upper_half_plane_transform R γ ∘ (0 : upper_half_plane_relation g R → upper_half_plane_relation g R) = 0 := by
        funext b
        simp [upper_half_plane_transform, period_relation_action]
      rw [house_zero_2]
      exact zero_mem _
    | add x y _ _ hx hy =>
      have log_height_add_le_of_finrank_le : upper_half_plane_transform R γ ∘ (x + y) = upper_half_plane_transform R γ ∘ x + upper_half_plane_transform R γ ∘ y := by
        funext b
        simp only [Function.comp_apply, Pi.add_apply, upper_half_plane_transform, period_relation_action_add]
        abel
      rw [log_height_add_le_of_finrank_le]
      exact add_mem hx hy
    | smul q x _ hx =>
      have aeval_smul_of_homogeneous_2 : upper_half_plane_transform R γ ∘ (q • x) = q • (upper_half_plane_transform R γ ∘ x) := by
        funext b
        simp only [Function.comp_apply, Pi.smul_apply, upper_half_plane_transform, period_relation_action_smul, smul_sub]
      rw [aeval_smul_of_homogeneous_2]
      exact Submodule.smul_mem _ q hx
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, hγ, rfl⟩ := hx
    exact generator γ hγ
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul q x _ hx => exact Submodule.smul_mem _ q hx

private lemma rat_matrix_mem_span_iff (R : Type) [Field R] [CharZero R] (Γ : Subgroup (GermExpressionBound g)) (a : upper_half_plane_relation g ℚ) :
    germ_subgroup_condition_1 R Γ a ↔ rational_period_action R a ∈ rational_period_endomorphisms R Γ := by
  constructor
  · rintro ⟨s, c, hs, h⟩
    have hsum : rational_period_action R a = ∑ γ ∈ s, c γ • upper_half_plane_transform R γ := by
      funext b
      rw [Finset.sum_apply]
      refine (h b).trans (Finset.sum_congr rfl fun γ _ => ?_)
      rw [Pi.smul_apply, Rat.cast_smul_eq_qsmul R]
      rfl
    rw [hsum]
    exact Submodule.sum_mem _ fun γ hγ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hs γ hγ, rfl⟩)
  · intro h
    obtain ⟨l, hl, h_le_2154⟩ := (Finsupp.mem_span_image_iff_linearCombination ℚ).1 h
    refine ⟨l.support, l, fun γ hγ => (Finsupp.mem_supported ℚ l).1 hl (Finset.mem_coe.2 hγ),
      fun b => ?_⟩
    have hb := congrFun h_le_2154 b
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at hb
    refine hb.symm.trans (Finset.sum_congr rfl fun γ _ => ?_)
    rw [Pi.smul_apply, Rat.cast_smul_eq_qsmul R]
    rfl

private lemma infinitesimal_action_add (R : Type) [Field R] [CharZero R] (a a' : upper_half_plane_relation g ℚ) :
    rational_period_action R (a + a') = rational_period_action R a + rational_period_action R a' := by
  funext b
  simp only [rational_period_action, map_rat_cast_eq_map_matrix, map_add, Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
  abel

private lemma infinitesimal_action_smul (R : Type) [Field R] [CharZero R] (q : ℚ) (a : upper_half_plane_relation g ℚ) :
    rational_period_action R (q • a) = q • rational_period_action R a := by
  have hcast : (q • a).map (Rat.cast : ℚ → R) = (q : R) • a.map (Rat.cast : ℚ → R) := by
    ext i j
    simp
  funext b
  simp only [rational_period_action, hcast, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    Rat.cast_smul_eq_qsmul R]

private lemma infinitesimal_action_commutator (R : Type) [Field R] [CharZero R] (a a' : upper_half_plane_relation g ℚ) :
    rational_period_action R (a * a' - a' * a) =
      rational_period_action R a ∘ rational_period_action R a' - rational_period_action R a' ∘ rational_period_action R a := by
  funext b
  simp only [rational_period_action, map_rat_cast_eq_map_matrix, map_sub, map_mul, Function.comp_apply, Pi.sub_apply]
  noncomm_ring

private lemma upper_half_plane_condition_commutator {a a' : upper_half_plane_relation g ℚ} (ha : upper_half_plane_condition_1 a) (ha' : upper_half_plane_condition_1 a') :
    upper_half_plane_condition_1 (a * a' - a' * a) := by
  unfold upper_half_plane_condition_1 at *
  have left : aᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * a) := eq_neg_of_add_eq_zero_left ha
  have right : a'ᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * a') := eq_neg_of_add_eq_zero_left ha'
  rw [transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, left, right, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, right, left]
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_sub, Matrix.mul_assoc]
  abel

private def period_lie_subalgebra (Γ : Subgroup (GermExpressionBound g)) : LieSubalgebra ℚ (upper_half_plane_relation g ℚ) where
  carrier := {a | upper_half_plane_condition_1 a ∧ germ_subgroup_condition_1 ℚ Γ a}
  add_mem' := by
    rintro a a' ⟨ha, hs⟩ ⟨ha', hs'⟩
    refine ⟨?_, ?_⟩
    · unfold upper_half_plane_condition_1 at *
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add,
        show aᵀ * J (Fin g) ℚ + a'ᵀ * J (Fin g) ℚ + (J (Fin g) ℚ * a + J (Fin g) ℚ * a') =
          (aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * a) + (a'ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * a') by abel,
        ha, ha', add_zero]
    · rw [rat_matrix_mem_span_iff] at *
      rw [infinitesimal_action_add]
      exact add_mem hs hs'
  zero_mem' := by
    refine ⟨by simp [upper_half_plane_condition_1], ?_⟩
    rw [rat_matrix_mem_span_iff]
    have house_zero_2 : rational_period_action ℚ (0 : upper_half_plane_relation g ℚ) = 0 := by
      funext b
      simp [rational_period_action]
    rw [house_zero_2]
    exact zero_mem _
  smul_mem' := by
    rintro q a ⟨ha, hs⟩
    refine ⟨?_, ?_⟩
    · unfold upper_half_plane_condition_1 at *
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ha, smul_zero]
    · rw [rat_matrix_mem_span_iff] at *
      rw [infinitesimal_action_smul]
      exact Submodule.smul_mem _ q hs
  lie_mem' := by
    rintro a a' ⟨ha, hs⟩ ⟨ha', hs'⟩
    rw [Ring.lie_def]
    refine ⟨upper_half_plane_condition_commutator ha ha', ?_⟩
    rw [rat_matrix_mem_span_iff] at *
    rw [infinitesimal_action_commutator]
    exact sub_mem (comp_mem_submodule ℚ Γ hs hs') (comp_mem_submodule ℚ Γ hs' hs)

private lemma period_relation_action_rat_cast (R : Type) [Field R] [CharZero R] (γ : GermExpressionBound g) (b : upper_half_plane_relation g ℚ) :
    (period_relation_action ℚ γ b).map (Rat.cast : ℚ → R) = period_relation_action R γ (b.map (Rat.cast : ℚ → R)) := by
  have commuting_matrix_polynomial_relation : ∀ δ : GermExpressionBound g, (integral_matrix_over_ring ℚ δ).map (Rat.cast : ℚ → R) = integral_matrix_over_ring R δ := by
    intro δ
    ext i j
    simp [integral_matrix_over_ring]
  simp only [period_relation_action, map_rat_cast_eq_map_matrix, map_mul] at commuting_matrix_polynomial_relation ⊢
  rw [commuting_matrix_polynomial_relation, commuting_matrix_polynomial_relation]

private lemma base_change_of_rational_condition (R : Type) [Field R] [CharZero R] (Γ : Subgroup (GermExpressionBound g)) (a : upper_half_plane_relation g ℚ)
    (h : germ_subgroup_condition_1 ℚ Γ a) : germ_subgroup_condition_1 R Γ a := by
  obtain ⟨s, c, hs, hq⟩ := h
  refine ⟨s, c, hs, fun b => ?_⟩
  set A := a.map (Rat.cast : ℚ → R)
  let F : upper_half_plane_relation g R →ₗ[R] upper_half_plane_relation g R := LinearMap.mulLeft R A - LinearMap.mulRight R A -
    ∑ γ ∈ s, (c γ : R) • (LinearMap.mulLeft R (integral_matrix_over_ring R γ) ∘ₗ LinearMap.mulRight R (integral_matrix_over_ring R γ⁻¹) -
      LinearMap.id)
  have hF : ∀ x, F x = A * x - x * A - ∑ γ ∈ s, (c γ : R) • (period_relation_action R γ x - x) := by
    intro x
    simp [F, period_relation_action, LinearMap.sum_apply, Matrix.mul_assoc]
  have hunit : ∀ i j, F (single i j 1) = 0 := by
    intro i j
    have hq' := congrArg (Rat.castHom R).mapMatrix (hq (single i j 1))
    have homogeneous_component_eq_self_1 : (Rat.castHom ℚ).mapMatrix a = a := by
      ext k l
      simp
    have h_loc_6107 : (Rat.castHom R).mapMatrix (single i j (1 : ℚ)) = single i j 1 := by
      ext k l
      simp only [RingHom.mapMatrix_apply, single_apply, Matrix.map_apply]
      split_ifs <;> simp
    have aeval_smul_of_homogeneous_2 : ∀ (q : ℚ) (M : upper_half_plane_relation g ℚ),
        (Rat.castHom R).mapMatrix (q • M) = (q : R) • (Rat.castHom R).mapMatrix M := by
      intro q M
      ext k l
      simp
    have hconj : ∀ (γ : GermExpressionBound g) (M : upper_half_plane_relation g ℚ),
        (Rat.castHom R).mapMatrix (period_relation_action ℚ γ M) = period_relation_action R γ ((Rat.castHom R).mapMatrix M) :=
      fun γ M => period_relation_action_rat_cast R γ M
    simp only [map_rat_cast_eq_map_matrix, map_sub, map_mul, map_sum, homogeneous_component_eq_self_1, Rat.cast_id, aeval_smul_of_homogeneous_2, hconj,
      h_loc_6107] at hq'
    rw [hF, sub_eq_zero]
    exact hq'
  have house_zero_2 : F b = 0 := by
    rw [Matrix.matrix_eq_sum_single b, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show single i j (b i j) = b i j • single i j (1 : R) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, hunit, smul_zero]
  rw [hF] at house_zero_2
  exact sub_eq_zero.1 house_zero_2

theorem matrix_submodule_continuity : germ_subgroup_scalar_extension := by
  intro g Γ
  exact ⟨⟨period_lie_subalgebra Γ, fun a => Iff.rfl⟩,
    fun a ha => ⟨base_change_of_rational_condition ℝ Γ a ha, base_change_of_rational_condition ℂ Γ a ha⟩⟩

end SiegelGeometry.holds_for_admissible_forms
