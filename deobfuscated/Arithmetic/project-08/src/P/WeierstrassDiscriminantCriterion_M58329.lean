module
public import P.RepresentationSumOperator_M78556

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open AbcStatement_1 Corollaries_1 NumberField Real Module UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

namespace weierstrass_height_of_local_bounds

private def field_cardinality_bound (m : ℕ) : ℕ := 2 ^ m

private lemma twenty_le_field_bound_1 (m : ℕ) (h : 5 ≤ m) : 20 ≤ field_cardinality_bound m :=
  (by norm_num : 20 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma twenty_le_degree_bound : 20 ≤ weierstrass_degree_bound_1 := twenty_le_field_bound_1 (2 ^ 160) (by norm_num)

private lemma representation_sum_operator_const_mul {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    representation_sum_operator ρ S (fun y => c * φ y) x = c * representation_sum_operator ρ S φ x := by
  simp only [representation_sum_operator, tensor_action_1, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma representation_sum_mul_right {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    representation_sum_operator ρ S (fun y => φ y * c) x = representation_sum_operator ρ S φ x * c := by
  simp only [representation_sum_operator, tensor_action_1, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end weierstrass_height_of_local_bounds

open weierstrass_height_of_local_bounds in
theorem weierstrass_discriminant_criterion : weierstrass_height_of_local_bounds := by
  intro h_loc_3740 h_arg_11806 h_arg_8867 h_arg_9998 h_arg_9679 h_arg_3723 h_arg_8267 h_arg_1838 h_le_7493 hMod hInt h_arg_4026 h_arg_12541
    F _ _ W p n s k _ κ ρ H ι τ μ f ζ hΔ h_le_2507 hType hκ hρ hμ hf hζ h_loc_19729 eva_108
  have h_le_6587 : 20 ≤ p := twenty_le_degree_bound.trans h_le_2507
  obtain ⟨L, _, _, _, h_loc_17680, z, hcyc, h_loc_2985, hz⟩ := h_loc_3740 F p ρ H ι f ζ hρ hζ h_loc_19729
  have h_loc_24996 : (fun y => ι (f y)) = fun y => μ ^ k * torsion_coordinate_value κ s τ y := funext hf
  have h_loc_18213 : torsion_orbit_expression W p s k κ ρ (Finset.univ.filter (· ∈ H)) z := by
    refine ⟨h_loc_17680, τ, μ, ?_, fun x => ?_⟩
    · rw [h_loc_2985, h_loc_2985]
      exact hμ
    · rw [hz x, h_loc_24996, representation_sum_operator_const_mul]
  obtain ⟨x, hx⟩ : ∃ x, representation_sum_operator ρ (Finset.univ.filter (· ∈ H)) (period_coordinate_value κ τ) x ≠ 0 := by
    by_contra h
    push Not at h
    exact eva_108 (funext h)
  have hzx : z x ≠ 0 := by
    intro h0
    have h1 := hz x
    rw [h0, map_zero, h_loc_24996, representation_sum_operator_const_mul] at h1
    have h2 : representation_sum_operator ρ (Finset.univ.filter (· ∈ H)) (torsion_coordinate_value κ s τ) x =
        representation_sum_operator ρ (Finset.univ.filter (· ∈ H)) (period_coordinate_value κ τ) x * ModularForm.eta τ ^ s :=
      representation_sum_mul_right ρ _ _ _ x
    rw [h2] at h1
    exact mul_ne_zero (pow_ne_zero _ hμ.1) (mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)))
      h1.symm
  have filtered_interpolant := h_arg_8867 hInt (h_arg_11806 hMod (h_arg_9679 hMod))
  have finite_point_modification := h_arg_9998 hMod h_arg_4026 h_arg_12541 (h_arg_9679 hMod) h_arg_3723 h_arg_8267 h_arg_1838 h_le_7493
  exact ⟨L, inferInstance, inferInstance, inferInstance, z x, hcyc, hzx,
    fun w => filtered_interpolant F W p n s k κ ρ _ L z hΔ h_le_6587 hType hκ hρ hcyc h_loc_18213 w x,
    fun σ => finite_point_modification F W p n s k κ ρ _ L z hΔ h_le_2507 hType hκ hρ h_loc_18213 σ x⟩

end w_arith.Variants_1.is_surjective_mod_prime
