module
public import P.AevalPairMem_M32837

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core MvPolynomial MvPolynomialEvaluation_1

private theorem point_condition_rename_inr {ι : Type} {X b n : ℕ} (hX : 2 ≤ X) (hb : b ≤ n) {P : MvPolynomial ι ℤ}
    (h : projective_point_field_condition X b P) : projective_point_field_condition X n (rename (Sum.inr : ι → Empty ⊕ ι) P) := by
  classical
  refine ⟨(totalDegree_rename_le _ _).trans (h.1.trans hb), le_trans (le_of_eq ?_)
    (h.2.trans (Nat.pow_le_pow_right (by omega) hb))⟩
  rw [coefficient_height, coefficient_height, support_rename_of_injective Sum.inr_injective,
    Finset.sum_image fun _ _ _ _ e => Finsupp.mapDomain_injective Sum.inr_injective e]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain _ Sum.inr_injective]

private theorem polynomial_condition_map_inr {ι : Type} {X b n : ℕ} (hX : 2 ≤ X) (hb : b ≤ n)
    {q : Polynomial (MvPolynomial ι ℤ)} (h : bounded_integral_polynomial X b q) :
    bounded_integral_polynomial X n (q.map (rename (Sum.inr : ι → Empty ⊕ ι)).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans (h.1.trans hb), fun k => by
    rw [Polynomial.coeff_map]
    exact point_condition_rename_inr hX hb (h.2 k)⟩

private theorem integral_coordinate_subring_condition {s d X b : ℕ} {K : extension_index s} {𝒟 : CoordinateDerivations K} {ζ : K} {x : Fin d → K}
    {S : Finset (Frame d s)} (𝒯 : RootedPolynomialTree 𝒟 (eval_tensor_density ζ x) X b S) (h0 : ∀ φ, 𝒯.theta_coordinate_products φ ≠ 0) {A : Type}
    [CommRing A] {Γ : Subring (K × A)} (hΓ : product_subring_condition Γ) {T : Fin s → A} {v : frame_family_type d s S → A}
    (hT : ∀ i, (extension_index_element K i, T i) ∈ Γ) (wed_100 : ∀ φ, (𝒯.theta_coordinate_products φ, v φ) ∈ Γ) :
    (∀ φ, v φ * v (!φ.1, φ.2) = 1) ∧ (∀ i, v (matrix_index_equiv 𝒯.root i) = T i) ∧ v (frame_component 𝒯.root 2) = ∏ i, T i ∧
    ∀ β ≠ 𝒯.root, ∀ y : Option (Fin s) → A, y none = v (matrix_index_equiv (𝒯.par β) (𝒯.pos β)) →
      (∀ i, y (some i) = v (matrix_index_equiv β i)) → aeval y (𝒯.P β) = 0 ∧
      v (frame_component β 0) * aeval y (pderiv none (𝒯.P β)) = 1 ∧
      v (frame_component β 1) * aeval y (pderiv (some (𝒯.pos β)) (𝒯.P β)) = 1 ∧
      v (frame_component β 2) * v (matrix_index_equiv (𝒯.par β) (𝒯.pos β)) * v (frame_component β 1) =
        -(v (frame_component (𝒯.par β) 2) * v (matrix_index_equiv β (𝒯.pos β)) * v (frame_component β 0)) := by
  have eq : ∀ {a a' : K} {c c' : A}, (a, c) ∈ Γ → (a', c') ∈ Γ → a = a' → c = c' :=
    fun h h' e => graph_right_unique hΓ h (e ▸ h')
  have mul : ∀ {a a' : K} {c c' : A}, (a, c) ∈ Γ → (a', c') ∈ Γ → (a * a', c * c') ∈ Γ := fun h h' => Γ.mul_mem h h'
  have one : ((1 : K), (1 : A)) ∈ Γ := Γ.one_mem
  have fr : ∀ (β : S) i, (optional_coordinate (eval_tensor_density ζ x) β.1 i, v (matrix_index_equiv β i)) ∈ Γ := fun β i => by
    have e : 𝒯.theta_coordinate_products (matrix_index_equiv β i) = optional_coordinate (eval_tensor_density ζ x) β.1 i := by
      unfold matrix_index_equiv optional_coordinate
      cases β.1 i <;> rfl
    exact e ▸ wed_100 _
  have normalized_coordinate_ratio : ∀ β : S, ((∏ i, optional_coordinate (eval_tensor_density ζ x) β.1 i) / 𝒟.det (optional_coordinate (eval_tensor_density ζ x) β.1),
    v (frame_component β 2)) ∈ Γ := fun β => wed_100 (frame_component β 2)
  have definable_coordinate_bounds : optional_coordinate (eval_tensor_density ζ x) 𝒯.root.1 = extension_index_element K := by
    rw [𝒯.leading_term_eq_neg_sum_of_root_1]
    rfl
  refine ⟨?_, fun i => eq (fr _ i) (hT i) (congrFun definable_coordinate_bounds i), ?_, fun β hβ y frame_residual mixed_anticommutator_eq_scaled_delta => ?_⟩
  · rintro ⟨_ | _, φ⟩
    · exact eq (mul (wed_100 _) (wed_100 _)) one (mul_inv_cancel₀ (h0 (false, φ)))
    · exact eq (mul (wed_100 _) (wed_100 _)) one (inv_mul_cancel₀ (h0 (false, φ)))
  · have h1 := aeval_pair_mem hT (∏ i, MvPolynomial.X i)
    simp only [map_prod, aeval_X] at h1
    have h2 : (Matrix.of fun a i => 𝒟.D i (extension_index_element K a)) = 1 := Matrix.ext fun a i => by
      rw [Matrix.of_apply, 𝒟.coord, Matrix.one_apply]
      exact if_congr eq_comm rfl rfl
    exact eq (normalized_coordinate_ratio _) h1 (by rw [definable_coordinate_bounds, CoordinateDerivations.det, h2, Matrix.det_one, div_one])
  obtain ⟨-, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := 𝒯.edge β hβ
  have p1 : optional_coordinate (eval_tensor_density ζ x) (𝒯.par β).1 (𝒯.pos β) = extension_index_element K (𝒯.pos β) := by
    rw [optional_coordinate, e1, Function.update_self]
    rfl
  have p2 : ∏ i ∈ Finset.univ.erase (𝒯.pos β), optional_coordinate (eval_tensor_density ζ x) (𝒯.par β).1 i =
      ∏ i ∈ Finset.univ.erase (𝒯.pos β), optional_coordinate (eval_tensor_density ζ x) β.1 i := Finset.prod_congr rfl fun i hi => by
    rw [optional_coordinate, optional_coordinate, e1, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have arg : ∀ o, (orbit_coordinate_vector (eval_tensor_density ζ x) β.1 (𝒯.pos β) o, y o) ∈ Γ := by
    rintro (_ | i)
    · have := fr (𝒯.par β) (𝒯.pos β)
      rwa [p1, ← frame_residual] at this
    · exact mixed_anticommutator_eq_scaled_delta i ▸ fr β i
  have u0 : (field_transform_2 (aeval (orbit_coordinate_vector (eval_tensor_density ζ x) β.1 (𝒯.pos β)) (pderiv none (𝒯.P β)))⁻¹, v (frame_component β 0)) ∈ Γ :=
    wed_100 (frame_component β 0)
  have u1 : (field_transform_2 (aeval (orbit_coordinate_vector (eval_tensor_density ζ x) β.1 (𝒯.pos β)) (pderiv (some (𝒯.pos β)) (𝒯.P β)))⁻¹,
    v (frame_component β 1)) ∈ Γ := wed_100 (frame_component β 1)
  rw [field_transform_2, if_neg (inv_ne_zero spe_100)] at u0
  rw [field_transform_2, if_neg (inv_ne_zero finite_prime_condition_of_max_valuation_diff)] at u1
  refine ⟨hΓ _ (e2 ▸ aeval_pair_mem arg _), eq (mul u0 (aeval_pair_mem arg _)) one (inv_mul_cancel₀ spe_100),
    eq (mul u1 (aeval_pair_mem arg _)) one (inv_mul_cancel₀ finite_prime_condition_of_max_valuation_diff),
    eq (mul (mul (normalized_coordinate_ratio β) (fr _ _)) u1) (Γ.neg_mem (mul (mul (normalized_coordinate_ratio _) (fr β _)) u0)) ?_⟩
  have d1 := (𝒯.interpolation_bound_of_height β).1
  show _ = -(_ : K)
  rw [eq_div_of_mul_eq spe_100 integral_polynomial_hypothesis_of_aux_conditions, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (𝒯.pos β)),
    ← Finset.mul_prod_erase _ (optional_coordinate (eval_tensor_density ζ x) (𝒯.par β).1) (Finset.mem_univ (𝒯.pos β)), p2]
  field_simp

theorem finite_coordinate_condition : intermediate_field_bound_condition_5 := by
  intro X b₁ b₂ n s d Θ 𝒟 ζ x S 𝒯 R hX h₁ h₂ h0
  refine ⟨{
    dl := rename .inr R.dl
    W := (minpoly (integral_parameter_space s) Θ).map (rename .inr).toRingHom
    el := fun φ => (R.el φ).map (rename .inr).toRingHom
    mp := fun φ => (minpoly (integral_parameter_space s) (Polynomial.aeval Θ (R.el φ))).map (rename .inr).toRingHom
    inv := fun φ => (!φ.1, φ.2)
    fr := matrix_index_equiv
    root := 𝒯.root
    par := 𝒯.par
    rk := fun β => (Finset.univ.filter fun i => β.1 i ≠ none).card
    pos := 𝒯.pos
    P := fun β => rename .inr (𝒯.P β)
    u := fun β => frame_component β 0
    u' := fun β => frame_component β 1
    normalized_coordinate_ratio := fun β => frame_component β 2
    monic := ⟨(minpoly.monic (integralClosure.isIntegral _)).map _,
      fun _ => (minpoly.monic (integralClosure.isIntegral _)).map _⟩
    algebraic_of_affine_coordinates := fun β => (Finset.card_le_univ _).trans (Fintype.card_fin s).le
    adjoin_bound_of_root := by simp [𝒯.leading_term_eq_neg_sum_of_root_1]
    step := fun β hβ => ?_ }, ⟨point_condition_rename_inr hX h₂ R.small.1, polynomial_condition_map_inr hX h₂ R.small.2.2.1,
      fun φ => ⟨polynomial_condition_map_inr hX h₂ (R.small.2.2.2 φ).1, polynomial_condition_map_inr hX h₂ (R.small.2.2.2 φ).2⟩,
      fun β => point_condition_rename_inr hX h₁ (𝒯.interpolation_bound_of_height β).2⟩, ?_, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  · obtain ⟨e0, e1, -⟩ := 𝒯.edge β hβ
    refine ⟨Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨𝒯.pos β, by simpa using e0, by simp [e1]⟩),
      fun i hi => by rw [matrix_index_equiv, matrix_index_equiv, e1, Function.update_of_ne hi]⟩
    rcases eq_or_ne i (𝒯.pos β) with rfl | h
    · simpa using e0
    · simpa [e1, h] using hi
  · intro A _ T ϑ v a1 a2 a3
    simp only [normalized_residue_rename_inr, residue_weighted_rename_inr, Polynomial.derivative_map, pderiv_rename Sum.inr_injective] at a1 a2 a3 ⊢
    obtain ⟨c1, c2, -⟩ := R.spec A T ϑ v a1 a2 a3
    obtain ⟨Γ, hΓ, hT, wed_100⟩ := specialize_of_unit_and_root R a1 a2 a3
    obtain ⟨ist_101, ite_101, ite_102, fou_104⟩ := integral_coordinate_subring_condition 𝒯 h0 hΓ hT wed_100
    exact ⟨c1, fun φ => ⟨ist_101 φ, c2 φ⟩, ite_101, ite_102, fun β hβ => fou_104 β hβ _ rfl fun _ => rfl⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
