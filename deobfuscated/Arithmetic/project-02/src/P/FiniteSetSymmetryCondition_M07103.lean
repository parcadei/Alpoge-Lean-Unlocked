import P.ModelLiftingPrinciples_M40020

namespace w_arith.PolynomialLinearAlgebra_1.Order

open Equiv Filter

private def directional_automorphisms (d : ℕ) : Subgroup (MulAut (DirectionalValuationData d)) where
  carrier := {φ | φ (card_le_of_derivative_lower_bound Finset.univ) = card_le_of_derivative_lower_bound Finset.univ ∧ ∀ g, set_pow_induction_1 (φ g) = set_pow_induction_1 g}
  mul_mem' := by
    rintro φ ψ ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    exact ⟨by simp [MulAut.mul_apply, h₁, h₃], fun g => by simp [MulAut.mul_apply, h₂, h₄]⟩
  one_mem' := ⟨rfl, fun _ => rfl⟩
  inv_mem' := by
    rintro φ ⟨h₁, h₂⟩
    refine ⟨?_, fun g => ?_⟩
    · conv_lhs => rw [← h₁]
      exact MulAut.inv_apply_self _ φ _
    · rw [← h₂ (φ⁻¹ g), MulAut.apply_inv_self]

private def finite_index_space (d : ℕ) : Type :=
  {g : DirectionalValuationData d // g ∉ Subgroup.zpowers (card_le_of_derivative_lower_bound (d := d) Finset.univ)}

private lemma directional_estimate_of_not_mem_zpowers {d : ℕ} {φ : MulAut (DirectionalValuationData d)} (hφ : φ ∈ directional_automorphisms d)
    {g : DirectionalValuationData d} (hg : g ∉ Subgroup.zpowers (card_le_of_derivative_lower_bound (d := d) Finset.univ)) :
    φ g ∉ Subgroup.zpowers (card_le_of_derivative_lower_bound (d := d) Finset.univ) := by
  rintro ⟨k, hk⟩
  apply hg
  refine ⟨k, ?_⟩
  have h₁ : φ⁻¹ (card_le_of_derivative_lower_bound Finset.univ) = card_le_of_derivative_lower_bound Finset.univ :=
    ((directional_automorphisms d).inv_mem hφ).1
  simp only at hk ⊢
  rw [← MulAut.inv_apply_self _ φ g, ← hk, map_zpow, h₁]

@[instance_reducible] private def finite_set_action (d : ℕ) : MulAction (directional_automorphisms d) (finite_index_space d) where
  smul φ t := ⟨φ.1 t.1, directional_estimate_of_not_mem_zpowers φ.2 t.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] finite_set_action

private lemma smul_eq_conjugation {d : ℕ} (φ : directional_automorphisms d) (t : finite_index_space d) : (φ • t).1 = φ.1 t.1 :=
  rfl

private lemma conjugate_not_mem_zpowers {d : ℕ} {g : DirectionalValuationData d} (k : ℤ)
    (hg : g ∉ Subgroup.zpowers (card_le_of_derivative_lower_bound (d := d) Finset.univ)) :
    (card_le_of_derivative_lower_bound Finset.univ) ^ k * g * (card_le_of_derivative_lower_bound Finset.univ) ^ (-k) ∉
      Subgroup.zpowers (card_le_of_derivative_lower_bound (d := d) Finset.univ) := by
  intro h
  apply hg
  have hδ : ∀ m : ℤ, (card_le_of_derivative_lower_bound (d := d) Finset.univ) ^ m ∈ Subgroup.zpowers (card_le_of_derivative_lower_bound Finset.univ) :=
    fun m => Subgroup.zpow_mem_zpowers _ m
  have := Subgroup.mul_mem _ (Subgroup.mul_mem _ (hδ (-k)) h) (hδ k)
  simpa [mul_assoc, ← zpow_add] using this

private def finite_set_permutation (d : ℕ) : Perm (finite_index_space d) where
  toFun t := ⟨(card_le_of_derivative_lower_bound Finset.univ)⁻¹ * t.1 * card_le_of_derivative_lower_bound Finset.univ, by
    simpa using conjugate_not_mem_zpowers (-1) t.2⟩
  invFun t := ⟨card_le_of_derivative_lower_bound Finset.univ * t.1 * (card_le_of_derivative_lower_bound Finset.univ)⁻¹, by
    simpa using conjugate_not_mem_zpowers 1 t.2⟩
  left_inv t := Subtype.ext (by simp [mul_assoc])
  right_inv t := Subtype.ext (by simp [mul_assoc])

private def witt_column_lift (d : ℕ) (intermediate_field_matrix_2 : initial_segment_factorization_and_nonpowers) : finite_index_space (d + 2) :=
  ⟨card_le_of_derivative_lower_bound {0}, (intermediate_field_matrix_2 (d + 2) {0}).1 (Finset.singleton_nonempty 0) (by
    intro h
    have : (1 : Fin (d + 2)) ∈ ({0} : Finset (Fin (d + 2))) := h ▸ Finset.mem_univ _
    simp at this)⟩

private noncomputable def directional_transform (d : ℕ) (intermediate_field_matrix_2 : initial_segment_factorization_and_nonpowers) (g : DirectionalValuationData (d + 2)) : finite_index_space (d + 2) :=
  if h : g ∈ Subgroup.zpowers (card_le_of_derivative_lower_bound (d := d + 2) Finset.univ) then witt_column_lift d intermediate_field_matrix_2 else ⟨g, h⟩

private lemma nonmem_cyclic_subgroup_bound {d : ℕ} {intermediate_field_matrix_2 : initial_segment_factorization_and_nonpowers} {g : DirectionalValuationData (d + 2)}
    (hg : g ∉ Subgroup.zpowers (card_le_of_derivative_lower_bound (d := d + 2) Finset.univ)) : (directional_transform d intermediate_field_matrix_2 g).1 = g := by
  simp [directional_transform, hg]

private lemma map_perm_ne_univ {d : ℕ} {P : Finset (Fin d)} (hP : P ≠ Finset.univ) (π : Perm (Fin d)) :
    P.map π.toEmbedding ≠ Finset.univ := by
  intro h
  apply hP
  rw [← Finset.card_eq_iff_eq_univ] at h ⊢
  simpa using h

private lemma compl_map_perm {d : ℕ} (P : Finset (Fin d)) (π : Perm (Fin d)) :
    (P.map π.toEmbedding)ᶜ = Pᶜ.map π.toEmbedding := by
  ext x
  simp [Finset.mem_map_equiv]

theorem finite_set_symmetry_condition : core_elimination_criterion := by
  intro hW hC intermediate_field_matrix_2 hL hR d
  obtain ⟨c, hc, hcz, h_loc_9882⟩ := hW (DirectionalValuationData (d + 2)) set_pow_induction_1 (card_le_of_derivative_lower_bound Finset.univ) (hC d)
  obtain ⟨lift, hmul, h_linIndep_17, h_arg_1319⟩ := hL (d + 2)
  obtain ⟨N, hN, hsep⟩ := hR (d + 2)
  have hfix : ∀ π : Perm (Fin (d + 2)), lift π ∈ directional_automorphisms (d + 2) := fun π =>
    ⟨by simpa [Finset.map_univ_equiv] using h_arg_1319 π Finset.univ (by simp), h_linIndep_17 π⟩
  have hnp : ∀ P : Finset (Fin (d + 2)), P.Nonempty → P ≠ Finset.univ →
      card_le_of_derivative_lower_bound P ∉ Subgroup.zpowers (card_le_of_derivative_lower_bound (d := d + 2) Finset.univ) := fun P h₁ h₂ =>
    (intermediate_field_matrix_2 (d + 2) P).1 h₁ h₂
  have h_loc_21419 : ∀ P : Finset (Fin (d + 2)), P.Nonempty → P ≠ Finset.univ →
      (card_le_of_derivative_lower_bound Pᶜ)⁻¹ * card_le_of_derivative_lower_bound Finset.univ ∉ Subgroup.zpowers (card_le_of_derivative_lower_bound (d := d + 2) Finset.univ) := by
    intro P h₁ h₂ h
    refine hnp Pᶜ ((Finset.compl_ne_univ_iff_nonempty Pᶜ).1 (by rwa [compl_compl])) (Finset.compl_ne_univ_iff_nonempty _ |>.2 h₁) ?_
    have := Subgroup.mul_mem _ (Subgroup.mem_zpowers (card_le_of_derivative_lower_bound (d := d + 2) Finset.univ))
      (Subgroup.inv_mem _ h)
    simpa using this
  refine ⟨{
    G := directional_automorphisms (d + 2)
    N := fun j => (N j).comap (directional_automorphisms (d + 2)).subtype
    residual := ⟨fun j => ⟨(hN j).1.comap _, by have := (hN j).2; infer_instance⟩,
      fun g hg => (hsep g.1 fun h => hg (Subtype.ext h)).mono fun j hj h => hj h⟩
    T := finite_index_space (d + 2)
    c := c
    norm_data := hc
    map_int_smul := fun g s t => h_loc_9882 g.1 g.2.1 g.2.2 s t _ _ rfl rfl
    z := finite_set_permutation (d + 2)
    eval_smul_coordinate := fun g t => Subtype.ext (by
      change _ * _ * _ = g.1 (_ * _ * _)
      simp [map_mul, map_inv, g.2.1, smul_eq_conjugation])
    pair_witness_eq := fun s t => hcz s t _ rfl
    lift := fun π => ⟨lift π, hfix π⟩
    lift_mul := fun π π' h => Subtype.ext (hmul π π' h)
    low := fun P => directional_transform d intermediate_field_matrix_2 (card_le_of_derivative_lower_bound P)
    high := fun P => directional_transform d intermediate_field_matrix_2 ((card_le_of_derivative_lower_bound Pᶜ)⁻¹ * card_le_of_derivative_lower_bound Finset.univ)
    subtype_ext_eq := fun P h₁ h₂ => ⟨fun π hπ => Subtype.ext ?_, fun π hπ => Subtype.ext ?_,
      fun h => Subtype.ext ?_, fun h => Subtype.ext ?_⟩ }⟩
  · have hm := hnp _ (h₁.map) (map_perm_ne_univ h₂ π)
    change lift π (directional_transform d intermediate_field_matrix_2 (card_le_of_derivative_lower_bound P)).1 = _
    rw [nonmem_cyclic_subgroup_bound (hnp P h₁ h₂), nonmem_cyclic_subgroup_bound hm, h_arg_1319 π P hπ]
  · have hm := h_loc_21419 _ (h₁.map) (map_perm_ne_univ h₂ π)
    change lift π (directional_transform d intermediate_field_matrix_2 _).1 = _
    rw [nonmem_cyclic_subgroup_bound (h_loc_21419 P h₁ h₂), nonmem_cyclic_subgroup_bound hm, map_mul, map_inv, (hfix π).1,
      compl_map_perm, h_arg_1319 π Pᶜ (fun p hp q hq hlt => by
        simp only [Finset.mem_compl, not_not] at hp hq
        exact hπ q hq p hp hlt)]
  · have hs := (intermediate_field_matrix_2 (d + 2) Pᶜ).2 (fun p hp q hq => by
      simp only [Finset.mem_compl, not_not] at hp hq
      exact h q hq p hp)
    rw [nonmem_cyclic_subgroup_bound (h_loc_21419 P h₁ h₂), nonmem_cyclic_subgroup_bound (hnp P h₁ h₂), hs, compl_compl]
    group
  · have hs := (intermediate_field_matrix_2 (d + 2) P).2 h
    change _ = (card_le_of_derivative_lower_bound Finset.univ)⁻¹ * (directional_transform d intermediate_field_matrix_2 (card_le_of_derivative_lower_bound P)).1 * card_le_of_derivative_lower_bound Finset.univ
    rw [nonmem_cyclic_subgroup_bound (h_loc_21419 P h₁ h₂), nonmem_cyclic_subgroup_bound (hnp P h₁ h₂), hs]
    group

end w_arith.PolynomialLinearAlgebra_1.Order
