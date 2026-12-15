import P.NumberFieldCoordinateConditions_M09847

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

namespace absolute_height_field_bound_holds

variable {F K : Type} [Field F] [Algebra F base_field] [Field K] [Algebra base_field K] {n : ℕ}
  (C : GaloisEquivariantPlaneData F K n)

theorem lie_representation_zsmul (γ : base_field ≃ₐ[F] base_field) (a : base_field) (φ : K) : C.ρ γ (a • φ) = γ a • C.ρ γ φ := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, C.map_aeval_eq_aeval_map_of_compatible]

theorem cartier_image_smul {φ : K} (z : F) (h : C.cartier_image_condition F φ) : C.cartier_image_condition F (up z • φ) := by
  intro γ hγ
  rw [lie_representation_zsmul, hγ, h γ hγ]

theorem cartier_image_mul {a b : K} (ha : C.cartier_image_condition F a) (hb : C.cartier_image_condition F b) : C.cartier_image_condition F (a * b) := by
  intro γ hγ
  rw [map_mul, ha γ hγ, hb γ hγ]

theorem cartier_image_condition_sub {a b : K} (ha : C.cartier_image_condition F a) (hb : C.cartier_image_condition F b) : C.cartier_image_condition F (a - b) := by
  intro γ hγ
  rw [map_sub, ha γ hγ, hb γ hγ]

theorem cartier_image_condition_sum {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, C.cartier_image_condition F (f i)) :
    C.cartier_image_condition F (∑ i ∈ s, f i) := by
  intro γ hγ
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi γ hγ

theorem valuation_up_le_one [NumberField F] {v : AbsoluteValue base_field ℝ} {l : FinitePlace F} (wed_100 : UniformSectionFrameBounds v l)
    {a : F} (ha : l a ≤ 1) : v (up a) ≤ 1 := by
  obtain ⟨-, t, ht, hvt⟩ := wed_100
  rw [hvt]
  exact Real.rpow_le_one (by positivity) ha ht.le

end absolute_height_field_bound_holds

theorem absolute_height_field_bound_holds : absolute_height_field_bound := by
  intro hP hR F K _ _ _ _ _ _ n C X g ν n₀ n₁ G q v l hx wed_100 hG η hη
  obtain ⟨hD, -, hind⟩ := hR F K n C
  obtain ⟨⟨m, c, p, hp, rfl⟩, h_loc_13417⟩ := hη
  have hw : ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∀ j, C.cartier_image_condition F (G w j) := hG
  have h_le_4187 : ∀ i, C.cartier_image_condition F (p i) := by
    intro i
    obtain ⟨i', hi'⟩ := (hp i).1
    rw [← hi']
    exact hw 2 (by simp [homogeneous_elimination_estimate]) i'
  have h_loc_23339 : ∀ j, C.cartier_image_condition F (G (2 * n₀ + n₁ - 1) j) := hw _ (by simp [homogeneous_elimination_estimate])
  have h2 := h_loc_13417
  choose M d φ hφ hsum using h2
  have h_loc_12318 : ∀ j k, C.cartier_image_condition F (φ j k) := by
    intro j k
    rcases (hφ j k).1 with ((⟨i, i', l', h⟩ | ⟨i, l', -, h⟩) | ⟨i, h⟩) <;>
      first | rw [h] | rw [← h]
    · have h0 := hw n₀ (by simp [homogeneous_elimination_estimate])
      have hD' : ∀ a, C.cartier_image_condition F a → C.cartier_image_condition F (X.D a) := fun a ha γ hγ => by
        rw [hD X hx γ a, ha γ hγ]
      exact absolute_height_field_bound_holds.cartier_image_mul C (absolute_height_field_bound_holds.cartier_image_condition_sub C
        (absolute_height_field_bound_holds.cartier_image_mul C (h0 i) (hD' _ (h0 i')))
        (absolute_height_field_bound_holds.cartier_image_mul C (h0 i') (hD' _ (h0 i)))) (hw n₁ (by simp [homogeneous_elimination_estimate]) l')
    · exact absolute_height_field_bound_holds.cartier_image_mul C (hw 2 (by simp [homogeneous_elimination_estimate]) i) (h_loc_23339 l')
    · exact absolute_height_field_bound_holds.cartier_image_smul C q (hw _ (by simp [homogeneous_elimination_estimate]) i)
  let x : (Fin m ⊕ Σ j : Fin (dim g (2 * n₀ + n₁ - 1)), Fin (M j)) → base_field :=
    Sum.elim c fun jacobian_matrix_identity => d jacobian_matrix_identity.1 jacobian_matrix_identity.2
  have hx1 : ∀ i, v (x i) ≤ 1 := by
    rintro (i | ⟨j, k⟩)
    · exact (hp i).2
    · exact (hφ j k).2
  obtain ⟨N, β, z, hβ, noe_100, hxs⟩ := hP.flat F v l wed_100 _ x hx1
  have height_linear_forms_le : ∀ r i, v (up (z r i)) ≤ 1 := fun r i => absolute_height_field_bound_holds.valuation_up_le_one wed_100 ((noe_100 r).2 i)
  let η' : Fin N → K := fun r => ∑ i, up (z r (.inl i)) • p i
  let χ : Fin N → Fin (dim g (2 * n₀ + n₁ - 1)) → K := fun r j =>
    ∑ k, up (z r (.inr ⟨j, k⟩)) • φ j k
  have h_le_3226 : ∀ r, C.cartier_image_condition F (η' r) := fun r =>
    absolute_height_field_bound_holds.cartier_image_condition_sum C _ _ fun i _ => absolute_height_field_bound_holds.cartier_image_smul C _ (h_le_4187 i)
  have h_loc_4446 : ∀ r j, C.cartier_image_condition F (χ r j) := fun r j =>
    absolute_height_field_bound_holds.cartier_image_condition_sum C _ _ fun k _ => absolute_height_field_bound_holds.cartier_image_smul C _ (h_loc_12318 j k)
  have h_loc_6097 : ∑ i, c i • p i = ∑ r, β r • η' r := by
    have hc : ∀ i, c i = ∑ r, β r * up (z r (.inl i)) := fun i => hxs (.inl i)
    simp only [η', Finset.smul_sum, smul_smul, hc, Finset.sum_smul]
    exact Finset.sum_comm
  have h_loc_19576 : ∀ j, (∑ i, c i • p i) * G (2 * n₀ + n₁ - 1) j = ∑ r, β r • χ r j := by
    intro j
    have hd : ∀ k, d j k = ∑ r, β r * up (z r (.inr ⟨j, k⟩)) := fun k => hxs (.inr ⟨j, k⟩)
    rw [hsum j]
    simp only [χ, Finset.smul_sum, smul_smul, hd, Finset.sum_smul]
    exact Finset.sum_comm
  have house_zero_2 : ∀ j r, η' r * G (2 * n₀ + n₁ - 1) j = χ r j := by
    intro j
    have h0 : ∑ r, β r • (η' r * G (2 * n₀ + n₁ - 1) j - χ r j) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← h_loc_19576 j, h_loc_6097, Finset.sum_mul, smul_mul_assoc]
      exact sub_self _
    intro r
    exact sub_eq_zero.mp (hind N β _ hβ (fun r => absolute_height_field_bound_holds.cartier_image_condition_sub C
      (absolute_height_field_bound_holds.cartier_image_mul C (h_le_3226 r) (h_loc_23339 j)) (h_loc_4446 r j)) h0 r)
  refine ⟨N, β, η', fun r => ⟨⟨⟨⟨m, _, p, fun i => ⟨(hp i).1, height_linear_forms_le r (.inl i)⟩, rfl⟩, fun j => ?_⟩,
    h_le_3226 r⟩, (noe_100 r).1⟩, h_loc_6097⟩
  exact ⟨M j, _, φ j, fun k => ⟨(hφ j k).1, height_linear_forms_le r (.inr ⟨j, k⟩)⟩, house_zero_2 j r⟩

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
