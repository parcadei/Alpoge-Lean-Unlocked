module
public import P.ConjugateEntryNormBound_M69478

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open AbcStatement_1 Corollaries_1 NumberField Real Module UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

namespace modular_polynomial_of_local_curve_bounds

private def field_cardinality_bound (m : ℕ) : ℕ := 2 ^ m

private lemma twenty_le_field_bound_1 (m : ℕ) (h : 5 ≤ m) : 20 ≤ field_cardinality_bound m :=
  (by norm_num : 20 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma twenty_le_degree_bound : 20 ≤ weierstrass_degree_bound_1 := twenty_le_field_bound_1 (2 ^ 160) (by norm_num)

private lemma exists_odd_complement_mod_eight {p : ℕ} (hp : p % 2 = 1) :
    ∃ n : ℕ, (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p := by
  rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) with h | h | h | h
  · exact ⟨7, by omega, by omega⟩
  · exact ⟨13, by omega, by omega⟩
  · exact ⟨19, by omega, by omega⟩
  · exact ⟨1, by omega, by omega⟩

private lemma representation_transform_mul_const {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    representation_transform ρ J (fun y => φ y * c) x = representation_transform ρ J φ x * c := by
  simp only [representation_transform, tensor_action_1, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end modular_polynomial_of_local_curve_bounds

open modular_polynomial_of_local_curve_bounds in
theorem weierstrass_local_condition_holds : modular_polynomial_of_local_curve_bounds := by
  intro h_arg_11292 h_loc_3740 h_arg_8867 h_arg_9998 h_arg_11806 h_arg_9679 h_arg_3723 h_arg_8267 h_arg_1838 h_le_7493 h_loc_24298 h_arg_8610 hMod hInt h_arg_4026 h_arg_12541
    h_loc_22745 h_arg_2590 h_loc_24474 h_arg_10631 F _ _ W p hΔ hp h_le_2507 exists_weighted_homogeneous_monic_relation hN
  have : Fact p.Prime := ⟨hp⟩
  have h_le_6587 : 20 ≤ p := twenty_le_degree_bound.trans h_le_2507
  have hodd : p % 2 = 1 := by
    rcases Nat.even_or_odd p with he | ho
    · rcases hp.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.mp he) with h' | h' <;> omega
    · exact Nat.odd_iff.mp ho
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  obtain ⟨n, hn, h_le_6519⟩ := exists_odd_complement_mod_eight hodd
  set k : ℕ := if p % 3 = 2 then 2 else 10 with hk
  set s : ℕ := if p % 3 = 2 then 1 else 17 with hs
  have hType : torsion_bound_condition_1 p n s k := by
    refine ⟨hn, h_le_6519, ?_⟩
    by_cases h : p % 3 = 2
    · exact Or.inl ⟨h, by simp [hs, h], by simp [hk, h]⟩
    · exact Or.inr ⟨by omega, by simp [hs, h], by simp [hk, h]⟩
  obtain ⟨κ, hκ⟩ := h_loc_24298 n hn
  obtain ⟨ρ, hρ⟩ := h_arg_8610 p (by omega)
  rcases h_arg_11292 h_arg_2590 h_loc_24474 h_arg_10631 h_arg_12541 hMod F W p n s k κ ρ hΔ h_le_2507 exists_weighted_homogeneous_monic_relation hN hType hκ hρ with
    h_loc_18716 | ⟨ι, τ, μ, -, hμ, eva_108⟩
  · exact Or.inl h_loc_18716
  right
  obtain ⟨J, L, _, _, _, h_loc_17680, z, hcyc, blo_104, h_loc_2985, hz⟩ :=
    h_loc_3740 h_loc_22745 F W p n s k κ ρ ι τ μ hΔ h_le_6587 hType hκ hρ hμ hN
  have h_loc_18213 : torsion_fiber_expression W p s k κ ρ J z := by
    refine ⟨h_loc_17680, τ, μ, ?_, hz⟩
    rw [h_loc_2985, h_loc_2985]
    exact hμ
  obtain ⟨x, hx⟩ : ∃ x, representation_transform ρ J (period_coordinate_value κ τ) x ≠ 0 := by
    by_contra h
    push Not at h
    exact eva_108 J blo_104 (funext h)
  have hzx : z x ≠ 0 := by
    intro h0
    have h1 := hz x
    rw [h0, map_zero] at h1
    have h2 : representation_transform ρ J (torsion_coordinate_value κ s τ) x = representation_transform ρ J (period_coordinate_value κ τ) x * ModularForm.eta τ ^ s :=
      representation_transform_mul_const ρ J _ _ x
    rw [h2] at h1
    exact mul_ne_zero (pow_ne_zero _ hμ.1) (mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)))
      h1.symm
  have filtered_interpolant := h_arg_8867 hInt (h_arg_11806 hMod (h_arg_9679 hMod))
  have finite_point_modification := h_arg_9998 hMod h_arg_4026 h_arg_12541 (h_arg_9679 hMod) h_arg_3723 h_arg_8267 h_arg_1838 h_le_7493
  exact ⟨L, inferInstance, inferInstance, inferInstance, z x, hcyc, hzx,
    fun w => filtered_interpolant F W p n s k κ ρ J L z hΔ h_le_6587 hType hκ hρ hcyc h_loc_18213 w x,
    fun σ => finite_point_modification F W p n s k κ ρ J L z hΔ h_le_2507 hType hκ hρ h_loc_18213 σ x⟩

end w_arith.Variants_1.is_surjective_mod_prime
