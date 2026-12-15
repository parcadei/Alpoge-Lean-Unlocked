import P.PolynomialAtlasHypotheses_M88753

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.scalar_extension_property
open Set

theorem algebraic_sup_closure_iff_adjoin (K : Subfield ℂ) (S : Set ℂ) (t : ℂ) :
    IsAlgebraic ↥(K ⊔ Subfield.closure S) t ↔ IsAlgebraic (Algebra.adjoin K S) t := by
  have e : K ⊔ Subfield.closure S = (IntermediateField.adjoin K S).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union,
      show range (algebraMap K ℂ) = K from Subtype.range_coe, Subfield.closure_eq]
  rw [e]
  exact IntermediateField.isAlgebraic_adjoin_iff

abbrev valuation_matrix_aeval (K : Subfield ℂ) : Matroid ℂ := AlgebraicIndependent.matroid K ℂ

theorem mem_closure_iff_is_algebraic {K : Subfield ℂ} {S : Set ℂ} {t : ℂ} :
    t ∈ (valuation_matrix_aeval K).closure S ↔ IsAlgebraic ↥(K ⊔ Subfield.closure S) t := by
  rw [algebraic_sup_closure_iff_adjoin, AlgebraicIndependent.matroid_closure_eq]
  rfl

theorem is_algebraic_of_subalgebra_inclusion {K L : Subfield ℂ} (h : K ≤ L) {t : ℂ} (ht : IsAlgebraic K t) : IsAlgebraic L t :=
  ht.ringHom_of_comp_eq (Subfield.inclusion h) (RingHom.id ℂ) (Subfield.inclusion h).injective rfl

theorem rank_insert_eq_of_mem_closure (M : Matroid ℂ) {T : Set ℂ} {e : ℂ} (h : e ∈ M.closure T) : M.eRk (insert e T) = M.eRk T := by
  rw [← M.eRk_closure_eq, Matroid.closure_insert_eq_of_mem_closure h, M.eRk_closure_eq]

theorem algebraic_coordinate_comparison (K : Subfield ℂ) (S : Set ℂ) {T : Set ℂ} (hT : T.Finite) :
    (valuation_matrix_aeval K).eRk (S ∪ T) = (valuation_matrix_aeval K).eRk S + (valuation_matrix_aeval (K ⊔ Subfield.closure S)).eRk T := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simp
  | @insert e T _ _ ih =>
    have k : e ∈ (valuation_matrix_aeval K).closure (S ∪ T) ↔ e ∈ (valuation_matrix_aeval (K ⊔ Subfield.closure S)).closure T := by
      rw [mem_closure_iff_is_algebraic, mem_closure_iff_is_algebraic, Subfield.closure_union, sup_assoc]
    rw [union_insert]
    by_cases h : e ∈ (valuation_matrix_aeval K).closure (S ∪ T)
    · rw [rank_insert_eq_of_mem_closure _ h, rank_insert_eq_of_mem_closure _ (k.1 h), ih]
    · rw [Matroid.eRk_insert_eq_add_one ⟨mem_univ e, h⟩, Matroid.eRk_insert_eq_add_one ⟨mem_univ e, fun c => h (k.2 c)⟩, ih,
        add_assoc]

theorem valuation_rank_antitone {K L : Subfield ℂ} (hL : K ≤ L) {T : Set ℂ} (hT : T.Finite) : (valuation_matrix_aeval L).eRk T ≤ (valuation_matrix_aeval K).eRk T := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simp
  | @insert e T _ _ ih =>
    by_cases h : e ∈ (valuation_matrix_aeval K).closure T
    · rwa [rank_insert_eq_of_mem_closure _ h, rank_insert_eq_of_mem_closure _ (mem_closure_iff_is_algebraic.2 (is_algebraic_of_subalgebra_inclusion (sup_le_sup_right hL _) (mem_closure_iff_is_algebraic.1 h)))]
    · rw [Matroid.eRk_insert_eq_add_one ⟨mem_univ e, h⟩]
      exact (Matroid.eRk_insert_le_add_one _ e T).trans (add_le_add ih le_rfl)

theorem erank_eq_zero_iff_algebraic {K : Subfield ℂ} {T : Set ℂ} : (valuation_matrix_aeval K).eRk T = 0 ↔ ∀ t ∈ T, IsAlgebraic K t := by
  rw [Matroid.eRk_eq_zero_iff (subset_univ T), ← Matroid.closure_empty]
  refine forall₂_congr fun t _ => ?_
  rw [mem_closure_iff_is_algebraic, Subfield.closure_empty, sup_bot_eq]

theorem erank_range_ge_iff_algebraic_independent {κ : Type} (K : Subfield ℂ) (z : κ → ℂ) (n : ℕ) :
    (n : ℕ∞) ≤ (valuation_matrix_aeval K).eRk (range z) ↔ ∃ j : Fin n → κ, AlgebraicIndependent K fun i => z (j i) := by
  rw [Matroid.le_eRk_iff]
  constructor
  · rintro ⟨I, h1, h2, h3⟩
    obtain ⟨m, f, f1, rfl⟩ := (finite_of_encard_eq_coe h3).fin_param
    obtain rfl : m = n := by simpa [f1.encard_range] using h3
    choose j hj using fun i => h1 (mem_range_self i)
    exact ⟨j, by simpa only [hj] using (algebraicIndependent_subtype_range f1).1 h2⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, range_comp_subset_range j z, hj.to_subtype_range, hj.injective.encard_range.trans (by simp)⟩

def definable_coordinate_bounds {κ : Type} (x : κ → ℂ) : Set ℂ := {t | ∃ c₀ c, t = x c / x c₀}

variable {κ : Type} [Fintype κ] (K : Subfield ℂ) {x : κ → ℂ}

theorem finite_coordinate_estimates (x : κ → ℂ) : (definable_coordinate_bounds x).Finite :=
  (finite_range fun p : κ × κ => x p.2 / x p.1).subset fun _ ⟨a, b, h⟩ => ⟨(a, b), h.symm⟩

omit [Fintype κ] in
theorem complex_structure_expansion {c₀ : κ} (h : x c₀ ≠ 0) : (valuation_matrix_aeval K).eRk (definable_coordinate_bounds x) = (valuation_matrix_aeval K).eRk (range fun c => x c / x c₀) := by
  refine le_antisymm (((valuation_matrix_aeval K).eRk_mono ?_).trans_eq ((valuation_matrix_aeval K).eRk_closure_eq _))
    ((valuation_matrix_aeval K).eRk_mono fun _ ⟨c, e⟩ => ⟨c₀, c, e.symm⟩)
  rintro _ ⟨a, b, rfl⟩
  have m : ∀ c, x c / x c₀ ∈ K ⊔ Subfield.closure (range fun c => x c / x c₀) :=
    fun c => (le_sup_right : _ ≤ K ⊔ _) (Subfield.subset_closure ⟨c, rfl⟩)
  rw [mem_closure_iff_is_algebraic, ← div_div_div_cancel_right₀ h]
  exact isAlgebraic_algebraMap (⟨_, div_mem (m b) (m a)⟩ : ↥(K ⊔ Subfield.closure (range fun c => x c / x c₀)))

theorem span_image_injective_comp (hx : x ≠ 0) : (exi_111 K x : ℕ∞) = (valuation_matrix_aeval K).eRk (definable_coordinate_bounds x) := by
  obtain ⟨c₀, h⟩ := Function.ne_iff.1 hx
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (((valuation_matrix_aeval K).eRk_le_encard _).trans_lt (finite_coordinate_estimates x).encard_lt_top).ne
  rw [← hN, Nat.cast_inj]
  refine IsGreatest.csSup_eq ⟨⟨c₀, (erank_range_ge_iff_algebraic_independent K (fun c => x c / x c₀) N).1 (hN.trans (complex_structure_expansion K h)).le⟩, ?_⟩
  rintro n ⟨c, hj⟩
  exact Nat.cast_le.1 ((((erank_range_ge_iff_algebraic_independent K (fun a => x a / x c) n).2 hj).trans
    ((valuation_matrix_aeval K).eRk_mono (show _ ⊆ definable_coordinate_bounds x from fun _ ⟨a, e⟩ => ⟨c, a, e.symm⟩))).trans_eq hN.symm)

theorem weierstrass_rational_function_1 : weierstrass_rational_function_3 := by
  intro κ κ' _ _ K x y hx hy
  refine ⟨fun c₀ h n => ?_, Nat.cast_injective (R := ℕ∞) ?_, ?_, fun L hL => ?_⟩
  · rw [← erank_range_ge_iff_algebraic_independent K fun c => x c / x c₀, ← complex_structure_expansion K h, ← span_image_injective_comp K hx, Nat.cast_le]
  · simp only [Nat.cast_add, span_image_injective_comp _ hx, span_image_injective_comp _ hy]
    exact (algebraic_coordinate_comparison K _ (finite_coordinate_estimates y)).symm.trans (union_comm _ _ ▸ algebraic_coordinate_comparison K _ (finite_coordinate_estimates x))
  · rw [← Nat.cast_eq_zero (R := ℕ∞), span_image_injective_comp _ hy, erank_eq_zero_iff_algebraic]
    exact ⟨fun h _ ⟨a, b, e⟩ => e ▸ h a b, fun h a b => h _ ⟨a, b, rfl⟩⟩
  · have h1 : exi_111 L x ≤ exi_111 K x := Nat.cast_le.1 ((span_image_injective_comp L hx).trans_le ((valuation_rank_antitone hL (finite_coordinate_estimates x)).trans_eq (span_image_injective_comp K hx).symm))
    refine ⟨h1, fun h => le_antisymm h1 (Nat.cast_le.1 ((span_image_injective_comp K hx).trans_le (le_trans ?_ (span_image_injective_comp L hx).ge)))⟩
    have e := algebraic_coordinate_comparison K L (finite_coordinate_estimates x)
    rw [erank_eq_zero_iff_algebraic.2 h, zero_add, Subfield.closure_eq, sup_eq_right.2 hL] at e
    exact ((valuation_matrix_aeval K).eRk_mono subset_union_right).trans_eq e

end is_admissible_matrix.scalar_extension_property
