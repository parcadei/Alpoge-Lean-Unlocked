module
public import P.ExistsCommonLineOfSingularMatrix_M71282

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Corollaries_1 AbcStatement_1 NumberField Module Matrix
open scoped MatrixGroups Classical

private def matrix_stabilizer {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Subgroup (GL (Fin 2) (ZMod p)) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * g}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at *
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  one_mem' := by simp
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at *
    calc ((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J
        = (g⁻¹ : GL (Fin 2) (ZMod p)) * J * (g * (g⁻¹ : GL (Fin 2) (ZMod p))) := by
          rw [Units.mul_inv, mul_one]
      _ = (g⁻¹ : GL (Fin 2) (ZMod p)) * (g * J) * (g⁻¹ : GL (Fin 2) (ZMod p)) := by
          rw [hg]; simp only [mul_assoc]
      _ = J * (g⁻¹ : GL (Fin 2) (ZMod p)) := by
          simp only [← mul_assoc]; rw [Units.inv_mul, one_mul]

private lemma rel_index_le_two_of_coset_condition {M : Type*} [Group M] {H K : Subgroup M}
    (h : ∀ x ∈ K, ∀ y ∈ K, x ∉ H → y ∉ H → x⁻¹ * y ∈ H) : H.relIndex K ≤ 2 := by
  have exists_square_parameter_configuration : ∀ a b : K, (a : M) ∈ H → (b : M) ∈ H → (a : M)⁻¹ * b ∈ H :=
    fun a b ha hb => mul_mem (inv_mem ha) hb
  let f : K ⧸ H.subgroupOf K → Bool := Quotient.lift (fun x : K => decide ((x : M) ∈ H)) (by
    intro a b hab
    have hab' : (a : M)⁻¹ * b ∈ H := by
      have := QuotientGroup.leftRel_apply.mp hab
      simpa [Subgroup.mem_subgroupOf] using this
    simp only [decide_eq_decide]
    constructor
    · intro ha
      have := mul_mem ha hab'
      simpa using this
    · intro hb
      have := mul_mem hb (inv_mem hab')
      simpa using this)
  have hf : Function.Injective f := by
    intro q₁ q₂ hq
    induction q₁ using QuotientGroup.induction_on with | H a => ?_
    induction q₂ using QuotientGroup.induction_on with | H b => ?_
    have hq' : decide ((a : M) ∈ H) = decide ((b : M) ∈ H) := hq
    simp only [decide_eq_decide] at hq'
    apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_subgroupOf]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    by_cases ha : (a : M) ∈ H
    · exact exists_square_parameter_configuration a b ha (hq'.mp ha)
    · exact h a a.2 b b.2 ha (fun hb => ha (hq'.mpr hb))
  calc H.relIndex K = Nat.card (K ⧸ H.subgroupOf K) := rfl
    _ ≤ Nat.card Bool := Nat.card_le_card_of_injective f hf
    _ = 2 := by simp

private lemma inv_mul_mem_centralizer_of_anticommute {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {x y : GL (Fin 2) (ZMod p)}
    (hx : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * x))
    (hy : (y : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * y)) :
    x⁻¹ * y ∈ matrix_stabilizer J := by
  show (((x⁻¹ * y : GL (Fin 2) (ZMod p))) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * (x⁻¹ * y : GL (Fin 2) (ZMod p))
  have hx' : J * (x : Matrix (Fin 2) (Fin 2) (ZMod p)) = -((x : Matrix (Fin 2) (Fin 2) (ZMod p)) * J) := by
    rw [hx, neg_neg]
  have hxi : ((x⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J =
      -(J * (x⁻¹ : GL (Fin 2) (ZMod p))) := by
    calc ((x⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J
        = (x⁻¹ : GL (Fin 2) (ZMod p)) * J * (x * (x⁻¹ : GL (Fin 2) (ZMod p))) := by
          rw [Units.mul_inv, mul_one]
      _ = (x⁻¹ : GL (Fin 2) (ZMod p)) * (J * x) * (x⁻¹ : GL (Fin 2) (ZMod p)) := by
          simp only [mul_assoc]
      _ = -(((x⁻¹ : GL (Fin 2) (ZMod p)) * x) * J * (x⁻¹ : GL (Fin 2) (ZMod p))) := by
          rw [hx']; simp only [Matrix.mul_neg, Matrix.neg_mul, mul_assoc]
      _ = -(J * (x⁻¹ : GL (Fin 2) (ZMod p))) := by
          rw [Units.inv_mul, one_mul]
  rw [Units.val_mul, mul_assoc, hy, Matrix.mul_neg, ← mul_assoc, hxi, Matrix.neg_mul, neg_neg,
    mul_assoc]

theorem matrix_group_trace_zero_dichotomy (hT : serre_uniformity_question_2) (hD : prime_to_char_gl_two_subgroup_dichotomy) {p : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (G : Subgroup (GL (Fin 2) (ZMod p))) :
    (∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ G) ∨
      (∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 ∧ (∀ a : ZMod p, a ^ 2 + J.det ≠ 0) ∧
        ∀ g ∈ G, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * g ∨ (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * g)) ∨
      ∃ (H : Subgroup (GL (Fin 2) (ZMod p))) (v : Fin 2 → ZMod p), v ≠ 0 ∧ H.relIndex G ≤ 60 ∧
        ∀ g ∈ H, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v := by
  by_cases height_ratio_le : p ∣ Nat.card G
  · rcases hT p G height_ratio_le with ⟨v, wed_100, hfix⟩ | special_linear
    · exact Or.inr (Or.inr ⟨G, v, wed_100, by rw [Subgroup.relIndex_self]; norm_num, hfix⟩)
    · exact Or.inl special_linear
  · rcases hD p G hp height_ratio_le with ⟨J, trace_bound_of_entry_bounds, dif_105, blo_104⟩ | ⟨hidx, -⟩
    · by_cases hns : ∀ a : ZMod p, a ^ 2 + J.det ≠ 0
      · exact Or.inr (Or.inl ⟨J, trace_bound_of_entry_bounds, hns, blo_104⟩)
      · push Not at hns
        obtain ⟨a, ha⟩ := hns
        obtain ⟨v, wed_100, hfix⟩ := exists_common_line_of_singular_matrix (by omega) trace_bound_of_entry_bounds dif_105 ha
        refine Or.inr (Or.inr ⟨matrix_stabilizer J, v, wed_100, ?_, fun g hg => hfix _ hg⟩)
        refine (rel_index_le_two_of_coset_condition fun x h_loc_22605 y h_loc_24887 hx hy => ?_).trans (by norm_num)
        have hx' : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * x) :=
          (blo_104 x h_loc_22605).resolve_left hx
        have hy' : (y : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * y) :=
          (blo_104 y h_loc_24887).resolve_left hy
        exact inv_mul_mem_centralizer_of_anticommute hx' hy'
    · refine Or.inr (Or.inr ⟨Subgroup.center (GL (Fin 2) (ZMod p)), Pi.single 0 1, ?_, ?_, ?_⟩)
      · intro h
        have := congrFun h 0
        simp at this
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
        omega
      · intro g hg
        obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hg
        refine ⟨c, ?_⟩
        rw [← hc]
        ext i
        simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

end Corollaries_1.SubspaceDegree
