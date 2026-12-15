import P.ModelLiftingPrinciples_M40020

namespace w_arith.PolynomialLinearAlgebra_1.Order

open Equiv

variable {d : ℕ}

private lemma gen_mul_self (i : Fin d) : gen i * gen i = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma gen_mul_gen_mul (i : Fin d) (g : DirectionalValuationData d) : gen i * (gen i * g) = g := by
  rw [← mul_assoc, gen_mul_self, one_mul]

private lemma generator_inv (i : Fin d) : (gen i)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_right (gen_mul_self i)

private lemma empty_word_weight : exists_eventual_affine_exponent ([] : List (Fin d)) = 1 := rfl

private lemma iterated_derivation_fin_cons (x : Fin d) (l : List (Fin d)) : exists_eventual_affine_exponent (x :: l) = gen x * exists_eventual_affine_exponent l := by
  simp [exists_eventual_affine_exponent]

private lemma list_product_append (l l' : List (Fin d)) : exists_eventual_affine_exponent (l ++ l') = exists_eventual_affine_exponent l * exists_eventual_affine_exponent l' := by
  simp [exists_eventual_affine_exponent]

private def sign_twist_hom (f : Fin d → DirectionalValuationData d) (hf : ∀ i, f i * f i = 1) : DirectionalValuationData d →* DirectionalValuationData d :=
  PresentedGroup.toGroup (f := f) (by rintro _ ⟨i, rfl⟩; simpa using hf i)

private lemma lift_gen_1 (f : Fin d → DirectionalValuationData d) (hf : ∀ i, f i * f i = 1) (i : Fin d) :
    sign_twist_hom f hf (gen i) = f i :=
  PresentedGroup.toGroup.of _

private lemma lift_unique_1 {φ ψ : DirectionalValuationData d →* DirectionalValuationData d} (h : ∀ i, φ (gen i) = ψ (gen i)) : φ = ψ :=
  PresentedGroup.ext h

private lemma map_generator_word_eq_self (φ : MulAut (DirectionalValuationData d)) (l : List (Fin d)) (h : ∀ x ∈ l, φ (gen x) = gen x) :
    φ (exists_eventual_affine_exponent l) = exists_eventual_affine_exponent l := by
  induction l with
  | nil => simp [empty_word_weight]
  | cons x l ih =>
    rw [iterated_derivation_fin_cons, map_mul, h x (by simp), ih fun y hy => h y (by simp [hy])]

private lemma fin_range_split_adjacent {a b : Fin d} (hab : (b : ℕ) = a + 1) :
    ∃ l₁ l₂ : List (Fin d), List.finRange d = l₁ ++ a :: b :: l₂ ∧ (∀ x ∈ l₁, x < a) ∧
      ∀ y ∈ l₂, b < y := by
  have hb := b.isLt
  obtain ⟨l₁, l₂, e⟩ : ∃ l₁ l₂, List.finRange d = l₁ ++ a :: b :: l₂ := by
    have e := (List.take_append_drop a (List.finRange d)).symm
    rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; omega),
      List.drop_eq_getElem_cons (by simp only [List.length_finRange]; omega)] at e
    have h₁ : (List.finRange d)[(a : ℕ)]'(by simp only [List.length_finRange]; omega) = a :=
      Fin.ext (by simp)
    have h₂ : (List.finRange d)[(a : ℕ) + 1]'(by simp only [List.length_finRange]; omega) = b :=
      Fin.ext (by simp [hab])
    simp only [h₁, h₂] at e
    exact ⟨_, _, e⟩
  have hp := List.pairwise_lt_finRange d
  rw [e] at hp
  simp only [List.pairwise_append, List.pairwise_cons] at hp
  exact ⟨l₁, l₂, e, fun x hx => hp.2.2 x hx a (by simp), fun y hy => hp.2.1.2.1 y hy⟩

private def coordinate_direction_data (a b i : Fin d) : DirectionalValuationData d :=
  if i = a then gen b else if i = b then gen b * gen a * gen b else gen i

private def directional_generator (a b i : Fin d) : DirectionalValuationData d :=
  if i = a then gen a * gen b * gen a else if i = b then gen a else gen i

private lemma conjugate_gen_sq_eq_one (x y : Fin d) : gen x * gen y * gen x * (gen x * gen y * gen x) = 1 := by
  simp only [mul_assoc, gen_mul_gen_mul, gen_mul_self]

private lemma coordinate_sign_mul_self (a b i : Fin d) :
    coordinate_direction_data a b i * coordinate_direction_data a b i = 1 := by
  unfold coordinate_direction_data; split_ifs <;> simp only [gen_mul_self, conjugate_gen_sq_eq_one]

private lemma swap_sign_mul_self (a b i : Fin d) :
    directional_generator a b i * directional_generator a b i = 1 := by
  unfold directional_generator; split_ifs <;> simp only [gen_mul_self, conjugate_gen_sq_eq_one]

private lemma ne_of_adjacent {a b : Fin d} (hab : (b : ℕ) = a + 1) : a ≠ b := fun h => by
  rw [h] at hab; omega

private lemma lt_of_succ_eq {a b : Fin d} (hab : (b : ℕ) = a + 1) : a < b :=
  Fin.lt_def.2 (by omega)

private lemma exists_coordinate_automorphism_of_adjacent {a b : Fin d} (hab : (b : ℕ) = a + 1) : ∃ φ, is_coordinate_automorphism a b φ := by
  have eva_108 := ne_of_adjacent hab
  let f := sign_twist_hom (coordinate_direction_data a b) (coordinate_sign_mul_self a b)
  let g := sign_twist_hom (directional_generator a b) (swap_sign_mul_self a b)
  have hf : ∀ i, f (gen i) = coordinate_direction_data a b i := lift_gen_1 _ _
  have hg : ∀ i, g (gen i) = directional_generator a b i := lift_gen_1 _ _
  have hgf : g.comp f = MonoidHom.id _ := lift_unique_1 fun i => by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hf, coordinate_direction_data]
    split_ifs with h₁ h₂
    · simp [hg, directional_generator, eva_108.symm, h₁]
    · simp [hg, directional_generator, eva_108.symm, h₂, mul_assoc, gen_mul_gen_mul, gen_mul_self]
    · simp [hg, directional_generator, h₁, h₂]
  have hfg : f.comp g = MonoidHom.id _ := lift_unique_1 fun i => by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hg, directional_generator]
    split_ifs with h₁ h₂
    · simp [hf, coordinate_direction_data, eva_108.symm, h₁, mul_assoc, gen_mul_gen_mul, gen_mul_self]
    · simp [hf, coordinate_direction_data, h₂]
    · simp [hf, coordinate_direction_data, h₁, h₂]
  refine ⟨f.toMulEquiv g hgf hfg, hab, ?_, ?_, ?_⟩
  · show f (gen a) = _
    simp [hf, coordinate_direction_data]
  · show f (gen b) = _
    simp [hf, coordinate_direction_data, eva_108.symm]
  · intro i h₁ h₂
    show f (gen i) = _
    simp [hf, coordinate_direction_data, h₁, h₂]

private lemma generator_product_split {l₁ l₂ : List (Fin d)} {a b : Fin d}
    (e : List.finRange d = l₁ ++ a :: b :: l₂) (P : Finset (Fin d)) :
    card_le_of_derivative_lower_bound P = exists_eventual_affine_exponent (l₁.filter (· ∈ P)) *
      ((if a ∈ P then gen a else 1) * ((if b ∈ P then gen b else 1) * exists_eventual_affine_exponent (l₂.filter (· ∈ P)))) := by
  rw [card_le_of_derivative_lower_bound, e, List.filter_append, list_product_append, List.filter_cons, List.filter_cons]
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P <;> simp [ha, hb, iterated_derivation_fin_cons]

private lemma mem_map_swap_iff {a b x : Fin d} {P : Finset (Fin d)} :
    x ∈ P.map (swap a b).toEmbedding ↔ swap a b x ∈ P := by
  simp [Finset.mem_map_equiv]

private lemma swap_map_finset_action {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (DirectionalValuationData d)}
    (hφ : is_coordinate_automorphism a b φ) (P : Finset (Fin d)) (hP : b ∈ P → a ∈ P) :
    φ (card_le_of_derivative_lower_bound P) = card_le_of_derivative_lower_bound (P.map (swap a b).toEmbedding) := by
  obtain ⟨l₁, l₂, e, h₁, h₂⟩ := fin_range_split_adjacent hab
  have hlt := lt_of_succ_eq hab
  have phi_apply_ne_zero : ∀ x ∈ l₁, x ≠ a ∧ x ≠ b := fun x hx => ⟨(h₁ x hx).ne, ((h₁ x hx).trans hlt).ne⟩
  have psi_apply_ne_zero : ∀ y ∈ l₂, y ≠ a ∧ y ≠ b := fun y hy => ⟨(hlt.trans (h₂ y hy)).ne', (h₂ y hy).ne'⟩
  have fix : ∀ l : List (Fin d), (∀ x ∈ l, x ≠ a ∧ x ≠ b) → ∀ Q : Finset (Fin d),
      φ (exists_eventual_affine_exponent (l.filter (· ∈ Q))) = exists_eventual_affine_exponent (l.filter (· ∈ Q)) := fun l hl Q =>
    map_generator_word_eq_self φ _ fun x hx => hφ.2.2.2 x (hl x (List.mem_of_mem_filter hx)).1
      (hl x (List.mem_of_mem_filter hx)).2
  have sta_101 : ∀ l : List (Fin d), (∀ x ∈ l, x ≠ a ∧ x ≠ b) →
      l.filter (· ∈ P.map (swap a b).toEmbedding) = l.filter (· ∈ P) := fun l hl =>
    List.filter_congr fun x hx => by
      simp [swap_apply_of_ne_of_ne (hl x hx).1 (hl x hx).2]
  rw [generator_product_split e, generator_product_split e, map_mul, map_mul, map_mul, fix l₁ phi_apply_ne_zero,
    fix l₂ psi_apply_ne_zero, sta_101 l₁ phi_apply_ne_zero, sta_101 l₂ psi_apply_ne_zero]
  simp only [mem_map_swap_iff, swap_apply_left, swap_apply_right]
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P
  · simp [ha, hb, hφ.2.1, hφ.2.2.1, mul_assoc, gen_mul_gen_mul]
  · simp [ha, hb, hφ.2.1]
  · exact absurd (hP hb) ha
  · simp [ha, hb]

private lemma swap_mul_inv_apply (a b : Fin d) (π : Perm (Fin d)) (q : Fin d) :
    (swap a b * π)⁻¹ q = π⁻¹ (swap a b q) := by
  rw [mul_inv_rev, swap_inv, Perm.mul_apply]

private lemma adjacent_swap_lt_iff {a b c q : Fin d} (hab : (b : ℕ) = a + 1) (hc : c ≠ b)
    (hq : ¬(c = a ∧ q = a)) : swap a b c < q ↔ c < swap a b q := by
  rw [swap_apply_def, swap_apply_def]
  split_ifs <;> simp only [Fin.lt_def, ← Fin.val_inj, not_and] at * <;> omega

private lemma inversion_set_swap_of_ne {a b : Fin d} (hab : (b : ℕ) = a + 1) {π : Perm (Fin d)}
    (hπ : π⁻¹ a < π⁻¹ b) {p : Fin d} (hp : π p ≠ b) :
    ({q | (swap a b * π) p < q ∧ (swap a b * π)⁻¹ q < p} : Finset (Fin d)) =
      ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)).map (swap a b).toEmbedding := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_map_swap_iff, Perm.mul_apply,
    swap_mul_inv_apply]
  refine and_congr_left fun hq => adjacent_swap_lt_iff hab hp fun h => ?_
  have hpa : p = π⁻¹ a := by rw [← h.1]; simp
  rw [h.2, swap_apply_left, hpa] at hq
  exact lt_asymm hπ hq

private lemma inversion_product_swap {a b : Fin d} (hab : (b : ℕ) = a + 1) {π : Perm (Fin d)}
    (hπ : π⁻¹ a < π⁻¹ b) {p : Fin d} (hp : π p = b) :
    card_le_of_derivative_lower_bound ({q | (swap a b * π) p < q ∧ (swap a b * π)⁻¹ q < p} : Finset (Fin d)) =
      gen b * card_le_of_derivative_lower_bound (({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)).map (swap a b).toEmbedding) := by
  obtain ⟨l₁, l₂, e, h₁, h₂⟩ := fin_range_split_adjacent hab
  have hlt := lt_of_succ_eq hab
  have hpb : p = π⁻¹ b := by rw [← hp]; simp
  have hap : π⁻¹ a < p := hpb ▸ hπ
  rw [generator_product_split e, generator_product_split e]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_map_swap_iff, Perm.mul_apply,
    swap_mul_inv_apply, hp, swap_apply_left, swap_apply_right, lt_irrefl, false_and, ite_false,
    hlt.not_gt, ← hpb, hap, hlt, and_self, ite_true, one_mul]
  have e₁ : l₁.filter (fun x => decide (a < x ∧ π⁻¹ (swap a b x) < p)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx h => ((h₁ x hx).not_gt (of_decide_eq_true h).1)
  have e₂ : l₁.filter (fun x => decide (b < swap a b x ∧ π⁻¹ (swap a b x) < p)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx h => by
      rw [swap_apply_of_ne_of_ne (h₁ x hx).ne ((h₁ x hx).trans hlt).ne] at h
      exact ((h₁ x hx).trans hlt).not_gt (of_decide_eq_true h).1
  have e₃ : l₂.filter (fun x => decide (a < x ∧ π⁻¹ (swap a b x) < p)) =
      l₂.filter (fun x => decide (b < swap a b x ∧ π⁻¹ (swap a b x) < p)) :=
    List.filter_congr fun y hy => by
      rw [swap_apply_of_ne_of_ne (hlt.trans (h₂ y hy)).ne' (h₂ y hy).ne']
      simp [h₂ y hy, hlt.trans (h₂ y hy)]
  rw [e₁, e₂, e₃, empty_word_weight, one_mul, one_mul]

private lemma compatible_reduction_lift_swap {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (DirectionalValuationData d)}
    (hφ : is_coordinate_automorphism a b φ) {π : Perm (Fin d)} {ψ : MulAut (DirectionalValuationData d)} (hπ : π⁻¹ a < π⁻¹ b)
    (hψ : CompatibleReductionLift π ψ) : CompatibleReductionLift (swap a b * π) (φ * ψ) := by
  intro p
  have hS : b ∈ ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)) →
      a ∈ ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨h₁, h₂⟩
    have h₃ := hπ.trans h₂
    have hpa : π p ≠ a := fun h => by
      rw [← h] at h₃; simp at h₃
    refine ⟨?_, h₃⟩
    have := Fin.val_ne_of_ne hpa
    rw [Fin.lt_def] at h₁ ⊢
    omega
  rw [MulAut.mul_apply, hψ p, map_mul, map_mul, map_inv, swap_map_finset_action hab hφ _ hS]
  by_cases hp : π p = b
  · rw [inversion_product_swap hab hπ hp, Perm.mul_apply, hp, swap_apply_right, hφ.2.2.1, mul_inv_rev,
      generator_inv]
    simp only [mul_assoc]
  · rw [inversion_set_swap_of_ne hab hπ hp, Perm.mul_apply]
    by_cases ha : π p = a
    · rw [ha, swap_apply_left, hφ.2.1]
    · rw [swap_apply_of_ne_of_ne ha hp, hφ.2.2.2 _ ha hp]

theorem finite_group_index_bound : finite_norm_condition := fun _ _ _ =>
  ⟨exists_coordinate_automorphism_of_adjacent, fun _ hφ => ⟨swap_map_finset_action hφ.1 hφ, fun _ _ hπ hψ => compatible_reduction_lift_swap hφ.1 hφ hπ hψ⟩⟩

end w_arith.PolynomialLinearAlgebra_1.Order
