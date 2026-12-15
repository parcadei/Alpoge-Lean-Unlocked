import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_lifting_condition_holds_3

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem uniform_extension_finset_forall {t : Ω}
    (hA : ∀ p q : AbsoluteValueExtensionPoint L t → Prop, uniform_extension_property p → uniform_extension_property q → uniform_extension_property fun b => p b ∧ q b)
    {J : Type} (s : Finset J) (p : J → AbsoluteValueExtensionPoint L t → Prop) (hp : ∀ j ∈ s, uniform_extension_property (p j)) :
    uniform_extension_property fun b => ∀ j ∈ s, p j b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ j hj => by simp at hj⟩
  | @insert j s hj ih =>
    obtain ⟨a, ha, h⟩ := hA _ _ (hp j (Finset.mem_insert_self j s))
      (ih fun j' hj' => hp j' (Finset.mem_insert_of_mem hj'))
    refine ⟨a, ha, fun b hb j' hj' => ?_⟩
    rcases Finset.mem_insert.1 hj' with rfl | hj'
    · exact (h b hb).1
    · exact (h b hb).2 j' hj'

theorem conjugate_coordinate_ne_zero (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro hc
  have h := X.hD
  rw [hc, Derivation.map_algebraMap] at h
  exact zero_ne_one h

theorem not_integral_presentation_constant (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (c : Ω) :
    ¬IntegralValuationPresentation b w (algebraMap Ω F c) := by
  intro h
  have h' := (h c).2
  rw [sub_self, map_zero] at h'
  exact (zero_lt_one.trans_le (le_max_left 1 (b c))).ne' h'.symm

theorem alg_100 (X : Frame Ω F) : LinearIndependent Ω ![(1 : F), X.x] := by
  rw [LinearIndependent.pair_iff]
  intro s u finite_family_of_valuation_bound
  by_cases hu : u = 0
  · subst hu
    simp only [Algebra.smul_def, map_zero, zero_mul, add_zero, mul_one] at finite_family_of_valuation_bound
    exact ⟨(map_eq_zero_iff _ (algebraMap Ω F).injective).1 finite_family_of_valuation_bound, rfl⟩
  · exfalso
    apply conjugate_coordinate_ne_zero X (-(s / u))
    have hu' : algebraMap Ω F u ≠ 0 := (map_ne_zero _).2 hu
    simp only [Algebra.smul_def, mul_one] at finite_family_of_valuation_bound
    rw [map_neg, map_div₀]
    field_simp
    linear_combination finite_family_of_valuation_bound

theorem isup_pair_one_eq_max (f : Fin 2 → ℝ≥0) : Finset.univ.sup f = f 0 ⊔ f 1 := by
  rw [Fin.univ_succ]
  simp

theorem integral_presentation_of_valued_pair (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (x : F)
    (h : valued_family_condition b w ![(1 : F), x]) : IntegralValuationPresentation b w x := by
  intro c
  have h1 := h ![c, 0]
  have h2 := h ![-c, 1]
  rw [isup_pair_one_eq_max] at h1 h2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
    mul_one, map_zero, zero_mul, add_zero, map_neg, map_one, one_mul, Valuation.map_neg] at h1 h2
  refine ⟨by simpa using h1, ?_⟩
  rw [sub_eq_neg_add, h2, sup_comm]

end valuation_lifting_condition_holds_3

theorem valuation_lifting_condition_holds_3 : valuation_lifting_condition_8 := by
  intro k h_loc_7295 h_loc_22875 L Ω F _ _ _ _ _ _ t h X Φ
  classical
  have hA := (k.valuation_matrix_of_block_normal_form h).both
  set B : Finset Ω := insert 0 (insert 1 (X.K.support.image fun y => y.val X.x)) with h_arg_4920
  have h_loc_22019 : ((0 : Ω), (1 : Ω)) ∈ B.offDiag := by
    simp [B, Finset.mem_offDiag]
  have h_exists_12 : B.offDiag.Nonempty := ⟨_, h_loc_22019⟩
  have h_loc_2301 : ∀ y : Place_1 Ω F, y.finrank_le_sum_local_contributions 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B := fun y _ hy => by
    simp only [B, Finset.mem_insert, Finset.mem_image, Finsupp.mem_support_iff]
    exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
  have exists_chain_preimage := k.place_finset_condition L Ω F t h X.x B
  have hon : uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∀ u ∈ Φ, ∀ w, IntegralValuationPresentation b.1 w u → IntegralValuationPresentation b.1 w X.x := by
    refine valuation_lifting_condition_holds_3.uniform_extension_finset_forall hA Φ (fun u b => ∀ w, IntegralValuationPresentation b.1 w u → IntegralValuationPresentation b.1 w X.x)
      fun u _ => ?_
    by_cases hu : ∃ c, u = algebraMap Ω F c
    · obtain ⟨c, rfl⟩ := hu
      exact ⟨1, one_ne_zero, fun b _ w hw => absurd hw (valuation_lifting_condition_holds_3.not_integral_presentation_constant _ _ c)⟩
    · obtain ⟨a, ha, hh⟩ := h_loc_7295 L Ω F t h u 2 ![1, X.x] (fun c hc => hu ⟨c, hc⟩) (valuation_lifting_condition_holds_3.alg_100 X)
      exact ⟨a, ha, fun b hb w hw => valuation_lifting_condition_holds_3.integral_presentation_of_valued_pair _ _ _ (hh b hb w hw)⟩
  obtain ⟨a, ha, hh⟩ := hA _ _ exists_chain_preimage hon
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨hfl, hgu⟩ := hh b hb
  obtain ⟨S, M, hM, wed_100, ind_103⟩ := k.tree L Ω F b.1 (k.alg_closed_extension_of_trivial_reduction h b) X B h_exists_12 h_loc_2301
  have h_loc_9241 : ∀ w, IntegralValuationPresentation b.1 w X.x ↔ ∃ i, M.v i = w := fun w => by
    rw [wed_100 w]
    constructor
    · intro hw
      exact ⟨_, h_loc_22019, (hfl _ h_loc_22019 w).2 hw⟩
    · rintro ⟨π, hπ, hw⟩
      exact (hfl π hπ w).1 hw
  have hno : ∀ β : S.monodromy_comparison_condition, S.adj_100 β = β := by
    intro β
    by_contra eva_108
    have hβ : β ∈ S.filtration_data_of_injective_cast := by simp [FiniteFieldFamily.filtration_data_of_injective_cast, eva_108]
    obtain ⟨c, hc⟩ := ind_103 β hβ
    have g1 := ((h_loc_9241 _).2 ⟨β.1, rfl⟩ c).2
    have g2 := ((h_loc_9241 _).2 ⟨(S.adj_100 β).1, rfl⟩ c).2
    exact hc (g1.trans g2.symm)
  have hconn : S.LocalSiegelChart := k.connect L Ω F b.1 (k.alg_closed_extension_of_trivial_reduction h b) X S M hM
  have hsub : Subsingleton S.ι := ⟨fun i j => by
    have hi := hconn {i} ⟨i, rfl⟩ fun β hβ => by rw [hno β]; exact hβ
    have hj : j ∈ ({i} : Set S.ι) := by rw [hi]; trivial
    exact (Set.mem_singleton_iff.1 hj).symm⟩
  refine ⟨S, M, hM, fun u hu β => ?_, hsub, h_loc_9241⟩
  exact h_loc_22875 L Ω F t h X b S M hM.pre u (fun w hw => (h_loc_9241 w).1 (hgu u hu w hw)) β

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
