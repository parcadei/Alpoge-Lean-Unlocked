module
public import P.ValuationBoundHypothesis_M32602

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.subfield_valuation_compatibility
open scoped NNReal Pointwise

section Sums
variable {L E F : Type} [Field L] [Field E] [Field F] (c : L →+* F) (ψ : E →+* F) (u : Valuation L ℝ≥0)
  (w : Valuation E ℝ≥0)

private def valuation_domain : Set F := {x | ∃ α β, u α ≤ 1 ∧ w β ≤ 1 ∧ c α * ψ β = x}

private def valuation_ideal_set : Set F := {x | ∃ α β, u α ≤ 1 ∧ w β ≤ 1 ∧ (u α < 1 ∨ w β < 1) ∧ c α * ψ β = x}

private theorem valuation_ideal_mul_subset : valuation_domain c ψ u w * valuation_domain c ψ u w ⊆ valuation_domain c ψ u w := by
  rintro _ ⟨_, ⟨α, β, hα, hβ, rfl⟩, _, ⟨α', β', hα', hβ', rfl⟩, rfl⟩
  refine ⟨α * α', β * β', ?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_le_one' hα hα'
  · rw [map_mul]; exact mul_le_one' hβ hβ'
  · simp only [map_mul]; ring

private theorem auxiliary_valuation_ideal_mul_subset :
    valuation_domain c ψ u w * valuation_ideal_set c ψ u w ⊆ valuation_ideal_set c ψ u w := by
  rintro _ ⟨_, ⟨α, β, hα, hβ, rfl⟩, _, ⟨α', β', hα', hβ', hs, rfl⟩, rfl⟩
  refine ⟨α * α', β * β', ?_, ?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_le_one' hα hα'
  · rw [map_mul]; exact mul_le_one' hβ hβ'
  · rw [map_mul, map_mul]
    rcases hs with hs | hs
    · exact Or.inl (lt_of_le_of_lt (mul_le_of_le_one_left zero_le hα) hs)
    · exact Or.inr (lt_of_le_of_lt (mul_le_of_le_one_left zero_le hβ) hs)
  · simp only [map_mul]; ring

private theorem neg_mem_valuation_closure {x : F} (hx : x ∈ AddSubmonoid.closure (valuation_domain c ψ u w)) :
    -x ∈ AddSubmonoid.closure (valuation_domain c ψ u w) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨α, β, hα, hβ, rfl⟩ := hx
    exact AddSubmonoid.subset_closure ⟨-α, β, by rwa [Valuation.map_neg], hβ, by simp⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [neg_add]
    exact add_mem hx hy

private def valuation_domain_closure_subring : Subring F where
  carrier := AddSubmonoid.closure (valuation_domain c ψ u w)
  mul_mem' {x y} hx hy := AddSubmonoid.closure_mono (valuation_ideal_mul_subset c ψ u w)
    (by rw [← AddSubmonoid.closure_mul_closure]; exact AddSubmonoid.mul_mem_mul hx hy)
  one_mem' := AddSubmonoid.subset_closure ⟨1, 1, by simp, by simp, by simp⟩
  add_mem' := add_mem
  zero_mem' := zero_mem _
  neg_mem' := neg_mem_valuation_closure c ψ u w

private def valuation_kernel_ideal : Ideal (valuation_domain_closure_subring c ψ u w) where
  carrier := {x | (x : F) ∈ AddSubmonoid.closure (valuation_ideal_set c ψ u w)}
  add_mem' {x y} hx hy := show (x : F) + y ∈ AddSubmonoid.closure (valuation_ideal_set c ψ u w) from add_mem hx hy
  zero_mem' := show (0 : F) ∈ AddSubmonoid.closure (valuation_ideal_set c ψ u w) from zero_mem _
  smul_mem' r x hx := show (r : F) * x ∈ AddSubmonoid.closure (valuation_ideal_set c ψ u w) from
    AddSubmonoid.closure_mono (auxiliary_valuation_ideal_mul_subset c ψ u w)
      (by rw [← AddSubmonoid.closure_mul_closure]; exact AddSubmonoid.mul_mem_mul r.2 hx)

private theorem exists_bounded_product_sum {x : F} (hx : x ∈ AddSubmonoid.closure (valuation_ideal_set c ψ u w)) :
    ∃ (n : ℕ) (α : Fin n → L) (β : Fin n → E), (∀ i, u (α i) ≤ 1 ∧ w (β i) ≤ 1) ∧
      (∀ i, u (α i) < 1 ∨ w (β i) < 1) ∧ ∑ i, c (α i) * ψ (β i) = x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨α, β, hα, hβ, hs, rfl⟩ := hx
    exact ⟨1, fun _ => α, fun _ => β, fun _ => ⟨hα, hβ⟩, fun _ => hs, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, α, β, h1, h2, rfl⟩ := hx
    obtain ⟨m, α', β', h_loc_21736, h2', rfl⟩ := hy
    refine ⟨n + m, Fin.append α α', Fin.append β β', fun i => ?_, fun i => ?_, ?_⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [h1, h_loc_21736]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [h2, h2']
    · simp [Fin.sum_univ_add]

end Sums

public theorem valuation_restriction_of_ideal : valuation_bound_hypothesis → real_valuation_condition := by
  intro hS K L E F _ _ _ _ a b c ψ u w hcomp halg h_loc_19329
  classical
  have hI : valuation_kernel_ideal c ψ u w ≠ ⊤ := by
    intro h
    have h1 : (1 : valuation_domain_closure_subring c ψ u w) ∈ valuation_kernel_ideal c ψ u w := h ▸ Submodule.mem_top
    obtain ⟨n, α, β, h_loc_21736, h2', hsum⟩ := exists_bounded_product_sum c ψ u w
      (show (1 : F) ∈ AddSubmonoid.closure (valuation_ideal_set c ψ u w) from h1)
    exact hS K L E F a b c ψ u w hcomp halg h_loc_19329 n α β h_loc_21736 h2' hsum
  obtain ⟨O, h_loc_7295, hnon⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have h_mem_2405 : ∀ y, u y ≤ 1 → c y ∈ O := fun y hy =>
    h_loc_7295 (AddSubmonoid.subset_closure ⟨y, 1, hy, by simp, by simp⟩)
  have h_mem_1367 : ∀ e, w e ≤ 1 → ψ e ∈ O := fun e he =>
    h_loc_7295 (AddSubmonoid.subset_closure ⟨1, e, by simp, he, by simp⟩)
  have h_loc_18716 : ∀ x, x ∈ AddSubmonoid.closure (valuation_ideal_set c ψ u w) →
      x ∈ AddSubmonoid.closure (valuation_domain c ψ u w) → x ∈ O.nonunits := fun x hx hA => by
    have h : x ∈ (valuation_domain_closure_subring c ψ u w).subtype '' (valuation_kernel_ideal c ψ u w : Set (valuation_domain_closure_subring c ψ u w)) :=
      ⟨⟨x, hA⟩, hx, rfl⟩
    exact hnon h
  have h_mem_1798 : ∀ y, u y < 1 → c y ∈ O.nonunits := fun y hy =>
    h_loc_18716 _ (AddSubmonoid.subset_closure ⟨y, 1, hy.le, by simp, Or.inl hy, by simp⟩)
      (AddSubmonoid.subset_closure ⟨y, 1, hy.le, by simp, by simp⟩)
  have h_mem_501 : ∀ e, w e < 1 → ψ e ∈ O.nonunits := fun e he =>
    h_loc_18716 _ (AddSubmonoid.subset_closure ⟨1, e, by simp, he.le, Or.inr he, by simp⟩)
      (AddSubmonoid.subset_closure ⟨1, e, by simp, he.le, by simp⟩)
  refine ⟨O, fun y => ⟨fun hy => ?_, h_mem_2405 y⟩, fun e => ⟨fun he => ?_, h_mem_1367 e⟩⟩
  · by_contra hlt
    push_neg at hlt
    have hy0 : y ≠ 0 := by rintro rfl; simp at hlt
    have hinv := h_mem_1798 y⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hlt)
    rw [map_inv₀] at hinv
    exact (O.inv_mem_nonunits_iff.mp hinv).resolve_left ((map_ne_zero c).2 hy0) hy
  · by_contra hlt
    push_neg at hlt
    have he0 : e ≠ 0 := by rintro rfl; simp at hlt
    have hinv := h_mem_501 e⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hlt)
    rw [map_inv₀] at hinv
    exact (O.inv_mem_nonunits_iff.mp hinv).resolve_left ((map_ne_zero ψ).2 he0) he

end w_arith.AbelianHeights_1.Dual.subfield_valuation_compatibility
