import P.WeightedNormMulLe_M91932

noncomputable section
namespace w_arith.witt_homogeneous_certificate.derivation_place_condition
open Finset V V.ValuationIntegralityCriterion PolynomialAbsoluteValues MatrixFrames

namespace local_field_condition_of_absolute_value_bound

variable (S : System)

open Classical in
theorem abs_jacobian_minor_eq_prod {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (Λ : Set (S.σ ⊕ S.ν)) (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) (I J : S.σ → S.σ ⊕ S.ν) :
    abv (jacobian_minor Λ x v I J) =
      abv (row_100 S v I) * ∏ t, if I t ∈ Λ then abv (x (J t)) / abv (x (I t)) else 1 := by
  rw [jacobian_minor, row_100, map_mul, map_prod]
  congr 1
  refine prod_congr rfl fun t _ => ?_
  split_ifs <;> simp [map_div₀]

end local_field_condition_of_absolute_value_bound

open local_field_condition_of_absolute_value_bound in
theorem matrix_absolute_value_comparison : local_field_condition_of_absolute_value_bound := by
  intro hW S Λ lead hl F _ x v h hN hΛ abv κ h_le_1469 hκ
  classical
  have hbl : ∀ B, ∃ b : S.σ ⊕ S.ν, (∃ s, S.β (.inl s) = B) →
      S.β b = B ∧ ∀ l, S.β l = B → abv (x l) ≤ abv (x b) := by
    intro B
    by_cases hB : ∃ s, S.β (.inl s) = B
    · obtain ⟨s, hs⟩ := hB
      obtain ⟨b, hb, hmax⟩ := exists_max_image (univ.filter fun l => S.β l = B) (fun l => abv (x l))
        ⟨.inl s, by simp [hs]⟩
      exact ⟨b, fun _ => ⟨(mem_filter.mp hb).2, fun l hl' => hmax l (by simp [hl'])⟩⟩
    · exact ⟨.inl (lead B), fun h' => absurd h' hB⟩
  choose block_diagonal_adjoint hbl using hbl
  have hb : ∀ s, S.β (block_diagonal_adjoint (S.β (.inl s))) = S.β (.inl s) := fun s => (hbl _ ⟨s, rfl⟩).1
  have hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (block_diagonal_adjoint (S.β (.inl s)))) :=
    fun s => (hbl _ ⟨s, rfl⟩).2
  have hxb : ∀ s, x (block_diagonal_adjoint (S.β (.inl s))) ≠ 0 := fun s h0 => by
    have h1 := hmax s (.inl (lead (S.β (.inl s)))) (hl s)
    rw [hN.2 s, map_one, h0, map_zero] at h1
    linarith
  obtain ⟨I, hI, hlead, h_loc_16466⟩ := hW S Λ F x v h hΛ lead abv κ h_le_1469 hκ block_diagonal_adjoint hb hmax hxb
  have h_loc_10126 : ∀ t l, S.β l = S.β (.inl t) → 0 < weighted_norm_mul_le S Λ abv x block_diagonal_adjoint l := by
    intro t l hlt
    unfold weighted_norm_mul_le
    split_ifs with h_loc_9020
    · exact abv.pos (hΛ l h_loc_9020)
    · rw [hlt]
      exact abv.pos (hxb t)
  have h_loc_13875 : ∀ K : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (K t) = S.β (.inl t)) →
      0 < ∏ t, weighted_norm_mul_le S Λ abv x block_diagonal_adjoint (K t) := fun K hK => prod_pos fun t _ => h_loc_10126 t (K t) (hK t)
  have local_valuation_transfer_of_variable_family : row_100 S v Sum.inl = 1 := by
    rw [row_100]
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [h.2.2.1, Matrix.one_apply]
  have hI0 : row_100 S v I ≠ 0 := by
    intro h0
    have h1 := h_loc_16466 Sum.inl fun _ => rfl
    rw [local_valuation_transfer_of_variable_family, h0, map_one, map_zero, one_mul, mul_zero, zero_mul] at h1
    exact absurd h1 (not_le.mpr (h_loc_13875 I hI))
  refine ⟨block_diagonal_adjoint, I, hI, hb, fun t => hmax t (I t) (hI t), hxb, fun s => ?_, fun c hc0 hu => ?_⟩
  · apply le_antisymm
    · exact le_ciSup (f := fun l : {l // S.β l = S.β (.inl s)} => abv (x l)) (Finite.bddAbove_range _)
        ⟨block_diagonal_adjoint (S.β (.inl s)), hb s⟩
    · exact Real.iSup_le (fun l => hmax s l.1 l.2) (abv.nonneg _)
  have hfac : row_100 S v I = (∏ s, x (block_diagonal_adjoint (S.β (.inl s)))) * (∏ t, S.triple_frame_value lead x (block_diagonal_adjoint, I, c) t) *
      S.evaluate_indexed_coordinates lead x v (block_diagonal_adjoint, I, c) := splitting_frame_compatibility S h hl hN (block_diagonal_adjoint, I, c) hI hlead hxb hu
  refine ⟨fun h_loc_16021 => hI0 (by rw [hfac, h_loc_16021, mul_zero]), fun I' J' hI' hJ' => ?_⟩
  have h_loc_5349 : ∀ t, S.β (I' t) = S.β (.inl t) := fun t => congrFun hI' t
  have h_loc_24582 : ∀ t, S.β (J' t) = S.β (.inl t) := fun t => congrFun hJ' t
  have hP0 : 0 ≤ ∏ s, abv (x (block_diagonal_adjoint (S.β (.inl s)))) := prod_nonneg fun s _ => abv.nonneg _
  have hB : (∏ t, if I' t ∈ Λ then abv (x (J' t)) / abv (x (I' t)) else 1) ≤
      ∏ t, abv (x (block_diagonal_adjoint (S.β (.inl t)))) / weighted_norm_mul_le S Λ abv x block_diagonal_adjoint (I' t) := by
    refine prod_le_prod₀ (fun t _ => ?_) (fun t _ => ?_)
    · split_ifs <;> positivity
    · unfold weighted_norm_mul_le
      split_ifs with h1
      · gcongr
        exact hmax t (J' t) (h_loc_24582 t)
      · rw [h_loc_5349 t, div_self (abv.pos (hxb t)).ne']
  have hlo_102 : (∏ t : S.IndependentTriple lead, abv (S.triple_frame_value lead x (block_diagonal_adjoint, I, c) t)) *
      ∏ t, abv (x (block_diagonal_adjoint (S.β (.inl t)))) / weighted_norm_mul_le S Λ abv x block_diagonal_adjoint (I t) =
      ∏ t : S.IndependentTriple lead, if I t.1 ∈ Λ then 1 else abv (S.triple_frame_value lead x (block_diagonal_adjoint, I, c) t) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun t => lead (S.β (.inl t)) ≠ t),
      prod_eq_one (s := univ) (f := fun t : {t // ¬lead (S.β (.inl t)) ≠ t} => _) fun t _ => ?_, mul_one,
      ← prod_mul_distrib]
    · refine prod_congr rfl fun t _ => ?_
      unfold weighted_norm_mul_le
      by_cases h_loc_24784 : I t.1 ∈ Λ
      · have hct : c t.1 = 0 := hc0 t h_loc_24784
        have hxI : x (I t.1) ≠ 0 := hΛ _ h_loc_24784
        simp only [h_loc_24784, ite_true, System.triple_frame_value, hct, Fin.val_zero, Nat.cast_zero, add_zero, map_div₀]
        field_simp [(abv.pos hxI).ne', (abv.pos (hxb t.1)).ne']
      · simp only [h_loc_24784, ite_false, hI t.1, div_self (abv.pos (hxb t.1)).ne', mul_one]
    · have ht : lead (S.β (.inl t.1)) = t.1 := not_not.mp t.2
      unfold weighted_norm_mul_le
      rw [hlead t.1 ht, hb t.1]
      split_ifs <;> exact div_self (abv.pos (hxb t.1)).ne'
  have hC := h_loc_16466 I' h_loc_5349
  calc abv (jacobian_minor Λ x v I' J')
      = abv (row_100 S v I') * ∏ t, if I' t ∈ Λ then abv (x (J' t)) / abv (x (I' t)) else 1 :=
        abs_jacobian_minor_eq_prod S abv Λ x v I' J'
    _ ≤ abv (row_100 S v I') * ∏ t, abv (x (block_diagonal_adjoint (S.β (.inl t)))) / weighted_norm_mul_le S Λ abv x block_diagonal_adjoint (I' t) :=
        mul_le_mul_of_nonneg_left hB (abv.nonneg _)
    _ = abv (row_100 S v I') * (∏ t, abv (x (block_diagonal_adjoint (S.β (.inl t))))) / ∏ t, weighted_norm_mul_le S Λ abv x block_diagonal_adjoint (I' t) := by
        rw [prod_div_distrib, mul_div_assoc]
    _ ≤ κ ^ Fintype.card S.σ * abv (row_100 S v I) * (∏ t, abv (x (block_diagonal_adjoint (S.β (.inl t))))) /
          ∏ t, weighted_norm_mul_le S Λ abv x block_diagonal_adjoint (I t) := by
        rw [div_le_div_iff₀ (h_loc_13875 I' h_loc_5349) (h_loc_13875 I hI)]
        calc abv (row_100 S v I') * (∏ t, abv (x (block_diagonal_adjoint (S.β (.inl t))))) * ∏ t, weighted_norm_mul_le S Λ abv x block_diagonal_adjoint (I t)
            = (abv (row_100 S v I') * ∏ t, weighted_norm_mul_le S Λ abv x block_diagonal_adjoint (I t)) * ∏ t, abv (x (block_diagonal_adjoint (S.β (.inl t)))) := by
              ring
          _ ≤ (κ ^ Fintype.card S.σ * abv (row_100 S v I) * ∏ t, weighted_norm_mul_le S Λ abv x block_diagonal_adjoint (I' t)) *
                ∏ t, abv (x (block_diagonal_adjoint (S.β (.inl t)))) := mul_le_mul_of_nonneg_right hC hP0
          _ = _ := by ring
    _ = κ ^ Fintype.card S.σ * ((∏ s, abv (x (block_diagonal_adjoint (S.β (.inl s))))) *
          ((∏ t : S.IndependentTriple lead, abv (S.triple_frame_value lead x (block_diagonal_adjoint, I, c) t)) *
            ∏ t, abv (x (block_diagonal_adjoint (S.β (.inl t)))) / weighted_norm_mul_le S Λ abv x block_diagonal_adjoint (I t)) *
          abv (S.evaluate_indexed_coordinates lead x v (block_diagonal_adjoint, I, c))) := by
        rw [hfac, map_mul, map_mul, map_prod, map_prod, prod_div_distrib]
        ring
    _ = _ := by rw [hlo_102]

end w_arith.witt_homogeneous_certificate.derivation_place_condition
