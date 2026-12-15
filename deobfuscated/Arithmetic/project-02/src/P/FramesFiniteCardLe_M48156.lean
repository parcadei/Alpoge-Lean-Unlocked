module
public import P.AbsoluteValueExtensionLaws_M72557
public import P.EffectiveFormBoundMono_M83746
public import P.EffectiveFormBoundMono_M14027

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.valuation_product_condition_2
open AbcStatement_1 NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.NumberFieldProjectiveHeights

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

def frames (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Set (Fin P.n → P.K) :=
  {u | (∀ i, Alg_102 g (P.x ∘ T) (u i)) ∧ P.der_117 u ≠ 0}

private theorem height_index_le_succ (hP : height_index_condition g P T) : P.n ≤ g + 1 := by
  have hT : Function.Injective T := Function.Injective.of_comp hP.2.1.injective
  have h := Fintype.card_le_of_injective T hT
  simp only [Fintype.card_fin] at h
  have := hP.1
  omega

private theorem point_val_ne_zero_of_inv_mem {F : Type} [Field F] (z : FieldValuedPoint P.K F) {a : P.K} (ha : a ∈ z.A)
    (hai : a⁻¹ ∈ z.A) (h : a ≠ 0) : z.val a ≠ 0 := by
  intro h0
  have h1 : z.val (1 : P.K) = 1 := by
    rw [lifted_basis_number_field_valuation_condition.val_eq_hom_of_mem z z.A.one_mem]
    exact map_one z.φ
  have hm := lifted_basis_number_field_valuation_condition.residue_congr_mul z ha hai
  rw [mul_inv_cancel₀ h, h1, h0, zero_mul] at hm
  exact one_ne_zero hm

theorem frames_finite_card_le (hG : Num_100 G) (hC : adapted_basis_valuation_condition G) (hP : height_index_condition g P T) :
    (frames g P T).Finite ∧ (frames g P T).ncard ≤ G (g + 1) ^ (g + 1) := by
  classical
  have hn := height_index_le_succ hP
  have h_loc_8648 : {f : P.K | Alg_102 (g + 1) (P.x ∘ T) f}.Finite ∧
      {f : P.K | Alg_102 (g + 1) (P.x ∘ T) f}.ncard ≤ G (g + 1) :=
    hC (bombieri_lang_height_condition_4.indexed_field_of_independent_coordinates P T hP.2.1) (g + 1)
      (by change Fintype.card (Fin P.n) ≤ g + 1; rw [Fintype.card_fin]; exact hn)
  obtain ⟨hfin, hcard⟩ := h_loc_8648
  have hsub : frames g P T ⊆ (Fintype.piFinset fun _ : Fin P.n => hfin.toFinset : Set (Fin P.n → P.K)) := by
    intro u hu
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Set.Finite.mem_toFinset]
    exact lifted_basis_number_field_valuation_condition.alg_111 (Nat.le_succ g) (hu.1 i)
  refine ⟨(Finset.finite_toSet _).subset hsub, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have htc : hfin.toFinset.card ≤ G (g + 1) := by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard
  have hpos : 0 < G (g + 1) := lt_of_lt_of_le (by omega) (lifted_basis_number_field_valuation_condition.add_two_le_majorant_1 hG (g + 1))
  exact (Nat.pow_le_pow_left htc _).trans (Nat.pow_le_pow_right hpos hn)

theorem quotient_size_of_algebraic_size (hS : Pol_100.EquivariantRadialContraction G) (hP : height_index_condition g P T) {f : P.K}
    (hf : Alg_102 g (P.x ∘ T) f) : Quo_100 (G (g + 1)) P.x f := by
  have hn := height_index_le_succ hP
  have hM := hP.1
  refine hS.2.2.2.2.1 (bombieri_lang_height_condition_4.indexed_field_of_independent_coordinates P T hP.2.1) (g + 1) (Fin (P.M + 1)) P.x f
    ⟨?_, ?_, fun l => lifted_basis_number_field_valuation_condition.alg_111 (Nat.le_succ g) (hP.2.2.1 l)⟩
    (lifted_basis_number_field_valuation_condition.alg_111 (Nat.le_succ g) hf) ?_
  · change Fintype.card (Fin P.n) ≤ g + 1
    rw [Fintype.card_fin]
    exact hn
  · rw [Fintype.card_fin]
    omega
  · change f ∈ IntermediateField.adjoin ℚ (Set.range P.x)
    rw [P.integral_comparison_eq]
    exact IntermediateField.mem_top

theorem point_complexity_of_coordinate_change (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) (hP : height_index_condition g P T) (hD : GeometricAuxiliaryHypotheses.admissible_multi_index P T)
    {u : Fin P.n → P.K} (hu : u ∈ frames g P T) {F : Type} [Field F] (z : FieldValuedPoint P.K F)
    (hz : point_complexity_bound (G^[7] (g + 1)) (P.x ∘ T) z) : (∀ i, z.val (u i) ≠ 0) ∧ z.val (P.der_117 u) ≠ 0 := by
  have hg : g ≤ G (g + 1) := by have := lifted_basis_number_field_valuation_condition.add_two_le_majorant_1 hG (g + 1); omega
  have hu' : ∀ l, Quo_100 (G (g + 1)) P.x (u l) := fun l => quotient_size_of_algebraic_size hS hP (hu.1 l)
  have hlo_122 := bombieri_lang_height_condition_4.coordinate_algebraic_size_bound hG hS (lifted_basis_number_field_valuation_condition.pair_bound_mono hg hP) hD u hu'
  have house_zero_2 : ∀ l, u l ≠ 0 := by
    intro l hl
    apply hu.2
    refine Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_
    simp [hl]
  refine ⟨fun l => point_val_ne_zero_of_inv_mem z (hz _ (hlo_122.2.2.1 l).1) (hz _ (hlo_122.2.2.1 l).2) (house_zero_2 l), ?_⟩
  have hj := hlo_122.2.2.2.1 id id
  rw [Function.comp_id] at hj
  exact point_val_ne_zero_of_inv_mem z (hz _ hj.1) (hz _ hj.2.1) hu.2

end w_arith.MonotoneChainCompleteness.valuation_product_condition_2
