import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_condition_of_submodule

open Module IntermediateField

theorem bound (hE : plane_point_data) {M : ProjectiveImageCriterion} (Γ : DifferentialMatrixModel M) (ψ : M.K) (Z : LocalGermData Γ ψ)
    (hψ : Transcendental M.F ψ) (m : ℕ) (f : Γ.V) (hf : f.1 ∈ bounded_degree_values M.F ψ m) :
    Γ.ρ f ∈ exists_tangent_submodule M.extended_coordinate_values (fun Q => Γ.ρ (Z.t Q)) m := by
  refine Submodule.subset_span ?_
  intro Q hQ
  obtain ⟨hg, heq⟩ := Z.germ Q hQ
  have h1 := ((hE M Γ Q (Z.A Q) ψ hg hψ).2 _ heq).2.1 m f.1 f.2 hf
  have h2 : Γ.ρ (Z.t Q ^ m * f) ∈ (Q : Set Γ.L) := by
    rw [← hg.image]
    exact ⟨_, by simpa using h1, rfl⟩
  simpa [map_mul, map_pow] using h2

theorem le (hD : SubspaceDegree) {M : ProjectiveImageCriterion} (Γ : DifferentialMatrixModel M) (ψ : M.K) (Z : LocalGermData Γ ψ)
    (hψ : Transcendental M.F ψ) :
    ∑ Q ∈ Z.S, finrank_quotient_eq_index M.extended_coordinate_values Q (Γ.ρ (Z.t Q)) ≤ finrank M.F⟮ψ⟯ M.K := by
  have over_object : ∀ Q ∈ Z.S, Over M.extended_coordinate_values Q := Z.divisor.1
  have h := hD M Z.S (fun _ => Γ) (fun Q => Q.1) (fun Q => Z.A Q.1) ψ
    (fun Q => (Z.germ Q.1 (over_object Q.1 Q.2)).1) ?_ hψ (fun Q => Z.t Q.1)
    (fun Q => (Z.germ Q.1 (over_object Q.1 Q.2)).2)
  · rwa [Finset.sum_coe_sort Z.S (fun Q => finrank_quotient_eq_index M.extended_coordinate_values Q (Γ.ρ (Z.t Q)))] at h
  · intro Q Q' h
    apply Subtype.ext
    have hQ := (Z.germ Q.1 (over_object Q.1 Q.2)).1.image
    have hQ' := (Z.germ Q'.1 (over_object Q'.1 Q'.2)).1.image
    have h' : Z.A Q.1 = Z.A Q'.1 := h
    rw [h'] at hQ
    exact SetLike.coe_injective (hQ.symm.trans hQ')

theorem finrank_le_sum_local_contributions (h_arg_5730 : ArithmeticProductHypotheses) (h_loc_3615 : torus_action_condition) (hG : counting_profile_condition) (hP : power_and_bounded_value_degree_bounds)
    (h_loc_8050 : DifferentialCoordinateSystem) (hE : plane_point_data) (h_loc_4534 : exists_image_submodule_same_finrank) {M : ProjectiveImageCriterion} (Γ : DifferentialMatrixModel M) (ψ : M.K)
    (Z : LocalGermData Γ ψ) (hψ : Transcendental M.F ψ) :
    finrank M.F⟮ψ⟯ M.K ≤ ∑ Q ∈ Z.S, finrank_quotient_eq_index M.extended_coordinate_values Q (Γ.ρ (Z.t Q)) := by
  have bounded_field_representation_one : sharp_mordell_conjecture M.F M.K := M.function.1
  have hfin : FiniteDimensional M.F⟮ψ⟯ M.K := (h_loc_3615 M.F M.K bounded_field_representation_one).1 ψ hψ
  obtain ⟨c, hc⟩ := h_arg_5730.slope M.F M.K ψ hψ hfin
  obtain ⟨c', hc'⟩ := hG M.extended_coordinate_values Γ.L (h_loc_8050 M Γ).2.1
  have key : ∀ m : ℕ, (m * finrank M.F⟮ψ⟯ M.K : ℤ) - c ≤
      c' + m * ∑ Q ∈ Z.S, finrank_quotient_eq_index M.extended_coordinate_values Q (Γ.ρ (Z.t Q)) := by
    intro m
    have hfd : FiniteDimensional M.F (bounded_degree_values M.F ψ m) := (hP M.F M.K bounded_field_representation_one ψ m hψ).1
    obtain ⟨E', h_arg_14781, h_arg_204⟩ := h_loc_4534 M Γ (bounded_degree_values M.F ψ m) hfd
    obtain ⟨h_arg_4014, hsle⟩ := hc' (fun Q => Γ.ρ (Z.t Q)) Z.S m Z.divisor
    have hle : E' ≤ exists_tangent_submodule M.extended_coordinate_values (fun Q => Γ.ρ (Z.t Q)) m := by
      intro y hy
      have hy' : y ∈ (E' : Set Γ.L) := hy
      rw [h_arg_14781] at hy'
      obtain ⟨f, hf, rfl⟩ := hy'
      exact bound hE Γ ψ Z hψ m f hf
    have h1 := Submodule.finrank_mono hle
    have h3 : (finrank M.F (bounded_degree_values M.F ψ m) : ℤ) ≤
        c' + m * ∑ Q ∈ Z.S, finrank_quotient_eq_index M.extended_coordinate_values Q (Γ.ρ (Z.t Q)) := by
      exact_mod_cast h_arg_204 ▸ h1.trans hsle
    have h2 := (abs_le.mp (hc m)).1
    linarith
  by_contra hlt
  rw [not_le] at hlt
  set d := ∑ Q ∈ Z.S, finrank_quotient_eq_index M.extended_coordinate_values Q (Γ.ρ (Z.t Q))
  set n := finrank M.F⟮ψ⟯ M.K
  have hm := key (c.toNat + c' + 1)
  have hc0 : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  have hmul : ((c.toNat + c' + 1 : ℕ) : ℤ) * (d + 1) ≤ (c.toNat + c' + 1 : ℕ) * n := by
    exact_mod_cast Nat.mul_le_mul_left _ hlt
  push_cast at hm hmul
  nlinarith

end field_condition_of_submodule

theorem field_condition_of_submodule : field_element_condition := by
  intro h_arg_5730 h_loc_3615 hG hP h_loc_8050 hE hD h_loc_4534 M Γ ψ Z hψ
  exact ⟨le_antisymm (field_condition_of_submodule.le hD Γ ψ Z hψ)
      (field_condition_of_submodule.finrank_le_sum_local_contributions h_arg_5730 h_loc_3615 hG hP h_loc_8050 hE h_loc_4534 Γ ψ Z hψ),
    fun m f hf => field_condition_of_submodule.bound hE Γ ψ Z hψ m f hf⟩

end w_arith.SmoothCurve_1
