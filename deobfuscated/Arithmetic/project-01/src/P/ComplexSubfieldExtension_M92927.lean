module
public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1
open scoped NNReal

namespace ValuationExtension_8

section Push

variable {F : Type} [Field F] (ι : F →+* ℂ) (w : Valuation F ℝ≥0)

open Classical in
def complex_valuation_1 (y : ℂ) : ℝ≥0 := if h : ∃ a, ι a = y then w h.choose else 0

theorem extended_valuation_apply (a : F) : complex_valuation_1 ι w (ι a) = w a := by
  unfold complex_valuation_1
  split_ifs with h
  · rw [ι.injective h.choose_spec]
  · exact absurd ⟨a, rfl⟩ h

end Push

variable {E : Type} [Field E] (j : E →+* ℂ) (u : Valuation E ℝ≥0)

structure ComplexSubfieldExtension where
  K : Subfield ℂ
  f : ℂ → ℝ≥0
  image_mem_field : ∀ x, j x ∈ K
  comp_apply_1 : ∀ x, f (j x) = u x
  eq_zero_of_ne_nonzero : f 0 = 0
  mul_selected_image_eq_one : f 1 = 1
  is_form_mul : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x * f y
  is_form_add : ∀ x ∈ K, ∀ y ∈ K, f (x + y) ≤ max (f x) (f y)

namespace ComplexSubfieldExtension

variable {j u}

instance : Preorder (ComplexSubfieldExtension j u) where
  le a b := a.K ≤ b.K ∧ ∀ x ∈ a.K, a.f x = b.f x
  le_refl _ := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, fun x hx => (hab.2 x hx).trans (hbc.2 x (hab.1 hx))⟩

def induced_real_valuation (a : ComplexSubfieldExtension j u) : Valuation a.K ℝ≥0 where
  toFun x := a.f x
  map_zero' := a.eq_zero_of_ne_nonzero
  map_one' := a.mul_selected_image_eq_one
  map_mul' x y := a.is_form_mul x x.2 y y.2
  map_add_le_max' x y := a.is_form_add x x.2 y y.2

theorem induced_valuation_apply (a : ComplexSubfieldExtension j u) (x : a.K) : a.induced_real_valuation x = a.f x := rfl

variable (j u) in
def complex_extension_of_embedding {F : Type} [Field F] (ι : F →+* ℂ) (w : Valuation F ℝ≥0) (hj : ∀ x, ∃ a, ι a = j x)
    (hw : ∀ a x, ι a = j x → w a = u x) : ComplexSubfieldExtension j u where
  K := ι.fieldRange
  f := complex_valuation_1 ι w
  image_mem_field x := ι.mem_fieldRange.mpr (hj x)
  comp_apply_1 x := by
    obtain ⟨a, ha⟩ := hj x
    rw [← ha, extended_valuation_apply]
    exact hw a x ha
  eq_zero_of_ne_nonzero := by rw [← map_zero ι, extended_valuation_apply, map_zero]
  mul_selected_image_eq_one := by rw [← map_one ι, extended_valuation_apply, map_one]
  is_form_mul x hx y hy := by
    obtain ⟨a, rfl⟩ := ι.mem_fieldRange.mp hx
    obtain ⟨b, rfl⟩ := ι.mem_fieldRange.mp hy
    rw [← map_mul, extended_valuation_apply, extended_valuation_apply, extended_valuation_apply, map_mul]
  is_form_add x hx y hy := by
    obtain ⟨a, rfl⟩ := ι.mem_fieldRange.mp hx
    obtain ⟨b, rfl⟩ := ι.mem_fieldRange.mp hy
    rw [← map_add, extended_valuation_apply, extended_valuation_apply, extended_valuation_apply]
    exact w.map_add a b

section Chain

variable (c : Set (ComplexSubfieldExtension j u)) (hc : IsChain (· ≤ ·) c) (eva_108 : c.Nonempty)

open Classical in
def complex_valuation (y : ℂ) : ℝ≥0 := if h : ∃ a ∈ c, y ∈ a.K then h.choose.f y else 0

include hc

theorem chain_extension_apply {a : ComplexSubfieldExtension j u} (ha : a ∈ c) {y : ℂ} (hy : y ∈ a.K) : complex_valuation c y = a.f y := by
  unfold complex_valuation
  split_ifs with h
  swap
  · exact absurd ⟨a, ha, hy⟩ h
  obtain ⟨hb, hyb⟩ := h.choose_spec
  rcases hc.total hb ha with hba | hab
  · exact hba.2 y hyb
  · exact (hab.2 y hy).symm

theorem chain_contains_pair {a b : ComplexSubfieldExtension j u} (ha : a ∈ c) (hb : b ∈ c) {x y : ℂ} (hx : x ∈ a.K)
    (hy : y ∈ b.K) : ∃ d ∈ c, x ∈ d.K ∧ y ∈ d.K := by
  rcases hc.total ha hb with hab | hba
  · exact ⟨b, hb, hab.1 hx, hy⟩
  · exact ⟨a, ha, hx, hba.1 hy⟩

include eva_108

theorem mem_isup_field_iff {y : ℂ} : y ∈ ⨆ a : c, a.1.K ↔ ∃ a ∈ c, y ∈ a.K := by
  have := eva_108.to_subtype
  rw [Subfield.mem_iSup_of_directed]
  · exact ⟨fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
  · intro a b
    rcases hc.total a.2 b.2 with hab | hba
    · exact ⟨b, hab.1, le_rfl⟩
    · exact ⟨a, le_rfl, hba.1⟩

def chain_union_extension : ComplexSubfieldExtension j u where
  K := ⨆ a : c, a.1.K
  f := complex_valuation c
  image_mem_field x := by
    obtain ⟨a, ha⟩ := eva_108
    exact (mem_isup_field_iff c hc ⟨a, ha⟩).mpr ⟨a, ha, a.image_mem_field x⟩
  comp_apply_1 x := by
    obtain ⟨a, ha⟩ := eva_108
    rw [chain_extension_apply c hc ha (a.image_mem_field x), a.comp_apply_1]
  eq_zero_of_ne_nonzero := by
    obtain ⟨a, ha⟩ := eva_108
    rw [chain_extension_apply c hc ha a.K.zero_mem, a.eq_zero_of_ne_nonzero]
  mul_selected_image_eq_one := by
    obtain ⟨a, ha⟩ := eva_108
    rw [chain_extension_apply c hc ha a.K.one_mem, a.mul_selected_image_eq_one]
  is_form_mul x hx y hy := by
    obtain ⟨a, ha, hxa⟩ := (mem_isup_field_iff c hc eva_108).mp hx
    obtain ⟨b, hb, hyb⟩ := (mem_isup_field_iff c hc eva_108).mp hy
    obtain ⟨d, hd, hxd, h_loc_14963⟩ := chain_contains_pair c hc ha hb hxa hyb
    rw [chain_extension_apply c hc hd (d.K.mul_mem hxd h_loc_14963), chain_extension_apply c hc hd hxd, chain_extension_apply c hc hd h_loc_14963]
    exact d.is_form_mul x hxd y h_loc_14963
  is_form_add x hx y hy := by
    obtain ⟨a, ha, hxa⟩ := (mem_isup_field_iff c hc eva_108).mp hx
    obtain ⟨b, hb, hyb⟩ := (mem_isup_field_iff c hc eva_108).mp hy
    obtain ⟨d, hd, hxd, h_loc_14963⟩ := chain_contains_pair c hc ha hb hxa hyb
    rw [chain_extension_apply c hc hd (d.K.add_mem hxd h_loc_14963), chain_extension_apply c hc hd hxd, chain_extension_apply c hc hd h_loc_14963]
    exact d.is_form_add x hxd y h_loc_14963

theorem le_chain_extension {a : ComplexSubfieldExtension j u} (ha : a ∈ c) : a ≤ chain_union_extension c hc eva_108 :=
  ⟨fun _ hy => (mem_isup_field_iff c hc eva_108).mpr ⟨a, ha, hy⟩, fun _ hy => (chain_extension_apply c hc ha hy).symm⟩

end Chain

theorem valuation_adjoin_restrict (k : WittHomogeneityHypotheses) (a : ComplexSubfieldExtension j u) (z : ℂ) :
    ∃ w : Valuation (IntermediateField.adjoin a.K {z}) ℝ≥0,
      ∀ x, w (algebraMap a.K (IntermediateField.adjoin a.K {z}) x) = a.induced_real_valuation x := by
  by_cases hz : IsAlgebraic a.K z
  · have := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
    exact k.dual_valuation_polynomial _ _ a.induced_real_valuation
  · let t : IntermediateField.adjoin a.K {z} := ⟨z, IntermediateField.mem_adjoin_simple_self a.K z⟩
    have hind : AlgebraicIndependent a.K fun _ : Fin 1 => t :=
      algebraicIndependent_unique_type_iff.mpr fun h => hz (h.algHom (IntermediateField.adjoin a.K {z}).val)
    have htop : IntermediateField.adjoin a.K (Set.range fun _ : Fin 1 => t) = ⊤ := by
      rw [Set.range_const]
      exact (IntermediateField.lift_inj _ _).mp
        (by rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top])
    obtain ⟨w, hw⟩ := k.dual_analytic_derivative_bound _ _ 1 _ a.induced_real_valuation hind htop
    refine ⟨w, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · classical
      have := hw (MvPolynomial.C x)
      rw [MvPolynomial.aeval_C, MvPolynomial.support_C] at this
      simpa [hx] using this

theorem exists_extension_containing (k : WittHomogeneityHypotheses) (a : ComplexSubfieldExtension j u) (z : ℂ) : ∃ b, a ≤ b ∧ z ∈ b.K := by
  obtain ⟨w, hw⟩ := valuation_adjoin_restrict k a z
  let L := IntermediateField.adjoin a.K {z}
  have is_unit_of_matrix_base_change (y : ℂ) (hy : y ∈ a.K) : algebraMap L ℂ (algebraMap a.K L ⟨y, hy⟩) = y := rfl
  refine ⟨complex_extension_of_embedding j u (algebraMap L ℂ) w (fun x => ⟨_, is_unit_of_matrix_base_change _ (a.image_mem_field x)⟩) fun b x hb => ?_, ⟨fun y hy =>
    (algebraMap L ℂ).mem_fieldRange.mpr ⟨_, is_unit_of_matrix_base_change y hy⟩, fun y hy => ?_⟩,
    (algebraMap L ℂ).mem_fieldRange.mpr ⟨⟨z, IntermediateField.mem_adjoin_simple_self a.K z⟩, rfl⟩⟩
  · rw [(algebraMap L ℂ).injective (hb.trans (is_unit_of_matrix_base_change _ (a.image_mem_field x)).symm), hw, induced_valuation_apply, a.comp_apply_1]
  · change a.f y = complex_valuation_1 (algebraMap L ℂ) w (algebraMap L ℂ (algebraMap a.K L ⟨y, hy⟩))
    rw [extended_valuation_apply, hw, induced_valuation_apply]

end ComplexSubfieldExtension

end ValuationExtension_8

open ValuationExtension_8 in
theorem valuation_extension_of_witt : WittHomogeneityHypotheses → exists_complex_valuation_extension_1 := by
  intro k E _ j u
  have : Nonempty (ComplexSubfieldExtension j u) :=
    ⟨ComplexSubfieldExtension.complex_extension_of_embedding j u j u (fun x => ⟨x, rfl⟩) fun a x h => by rw [j.injective h]⟩
  obtain ⟨m, hm⟩ := zorn_le_nonempty (α := ComplexSubfieldExtension j u) fun c hc eva_108 =>
    ⟨ComplexSubfieldExtension.chain_union_extension c hc eva_108, fun _ ha => ComplexSubfieldExtension.le_chain_extension c hc eva_108 ha⟩
  have szp_100 (z : ℂ) : z ∈ m.K := by
    obtain ⟨b, hmb, hz⟩ := ComplexSubfieldExtension.exists_extension_containing k m z
    exact (hm hmb).1 hz
  exact ⟨{ toFun := m.f
           map_zero' := m.eq_zero_of_ne_nonzero
           map_one' := m.mul_selected_image_eq_one
           map_mul' := fun x y => m.is_form_mul x (szp_100 x) y (szp_100 y)
           map_add_le_max' := fun x y => m.is_form_add x (szp_100 x) y (szp_100 y) }, m.comp_apply_1⟩

end w_arith.AbelianHeights_1.RelativeForm_1
