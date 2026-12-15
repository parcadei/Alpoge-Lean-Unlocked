module
public import P.NumberFieldSpecializationCondition_M13085
public import P.EffectiveFormBoundMono_M40612
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_tangent_specialization_condition
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype

namespace number_field_specialization_condition_9

section CommonModulusApproximation_1
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 i

private theorem mv_polynomial_mul_bounded_add (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_rename_of_le (f : σ → τ) (hP : Bounded_1 g P) : Bounded_1 g (rename f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem bounded_sum_of_card_le_pow_two (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded_1 g (f i)) :
    Bounded_1 (g + s.card) (∑ i ∈ s, f i) :=
  ((bombieri_lang_height_conjecture_holds_1 σ τ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

private theorem bounded_det_2 [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded_1 g (M i j)) : Bounded_1 (card τ * (g + card τ)) M.det :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end CommonModulusApproximation_1

variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialSystem 𝒞 g) {τ : Type}

private def coordinate_relation_polynomial (a₀ : 𝒞.θ) (c : 𝓗.E) (q : τ × 𝓗.E) :
    MvPolynomial ((𝒞.θ ⊕ 𝒞.η) ⊕ τ × (𝒞.θ ⊕ 𝒞.η)) ℤ :=
  ∑ c', rename Sum.inl (𝓗.R a₀ c q.2 c') * X (Sum.inr (q.1, Sum.inl c'))

private def minor_polynomial (a₀ : 𝒞.θ) {k : ℕ} (col : Fin k → τ × 𝓗.E) (row : Fin k → 𝓗.E) :
    MvPolynomial ((𝒞.θ ⊕ 𝒞.η) ⊕ τ × (𝒞.θ ⊕ 𝒞.η)) ℤ :=
  (Matrix.of fun i j => coordinate_relation_polynomial 𝓗 a₀ (row i) (col j)).det

private theorem aeval_minor_polynomial {S : Type} [CommRing S] (a₀ : 𝒞.θ) (x : 𝒞.θ ⊕ 𝒞.η → S)
    (v : τ → 𝒞.θ ⊕ 𝒞.η → S) {k : ℕ} (col : Fin k → τ × 𝓗.E) (row : Fin k → 𝓗.E) :
    aeval (Sum.elim x fun q : τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) (minor_polynomial 𝓗 a₀ col row) =
      factorial_smul_alternating_expansion (fun c q => 𝓗.conjugate_dual_list_criterion x a₀ (v q.1) c q.2) col row := by
  rw [minor_polynomial, AlgHom.map_det]
  unfold factorial_smul_alternating_expansion
  congr 1
  ext i j
  simp [coordinate_relation_polynomial, ConePolynomialSystem.conjugate_dual_list_criterion, aeval_rename]

private theorem minor_polynomial_bounded {s : ℕ} (hS : 𝓗.Sized_1 s) (a₀ : 𝒞.θ) {k : ℕ} (col : Fin k → τ × 𝓗.E)
    (row : Fin k → 𝓗.E) : Bounded_1 (k * (s + 1 + card 𝒞.θ + k)) (minor_polynomial 𝓗 a₀ col row) := by
  have hp : ∀ c (q : τ × 𝓗.E), Bounded_1 (s + 1 + card 𝒞.θ) (coordinate_relation_polynomial 𝓗 a₀ c q) := fun c q =>
    bounded_sum_of_card_le_pow_two Finset.univ _ fun c' _ =>
      mv_polynomial_mul_bounded_add (bounded_rename_of_le Sum.inl (hS.filtered_piece_le_homogeneous_image.2.2.1 a₀ c q.2 c')) (degree_coeff_bound_variable _)
  have h := bounded_det_2 (Matrix.of fun i j => coordinate_relation_polynomial 𝓗 a₀ (row i) (col j)) fun i j => hp (row i) (col j)
  rw [Fintype.card_fin] at h
  exact h

private theorem alternating_expansion_zero_of_card_lt {ε κ S : Type} [Fintype ε] [CommRing S] (N : ε → κ → S) {k : ℕ}
    (hk : card ε < k) (col : Fin k → κ) : factorial_smul_alternating_expansion N col = 0 := by
  funext row
  have height_bihomogeneous_le : ¬ Function.Injective row := fun h => by
    have := Fintype.card_le_of_injective row h
    simp at this
    omega
  obtain ⟨i, j, hij, eva_108⟩ := Function.not_injective_iff.mp height_bihomogeneous_le
  show (Matrix.of fun i j => N (row i) (col j)).det = 0
  exact Matrix.det_zero_of_row_eq eva_108 (by funext l; simp [hij])

private theorem empty_alternating_expansion_ne_zero {ε κ S : Type} [CommRing S] [Nontrivial S] (N : ε → κ → S)
    (col : Fin 0 → κ) : factorial_smul_alternating_expansion N col ≠ 0 := fun h => by
  have := congrFun h Fin.elim0
  simp [factorial_smul_alternating_expansion, Matrix.det_isEmpty] at this

end number_field_specialization_condition_9

open number_field_specialization_condition_9 in
public theorem number_field_specialization_3 : number_field_specialization_condition_9 := by
  intro G hG hT s e g 𝒞 𝓗 E _ F _ _ w a₀ T aev_100 x v hS lie_weight_generator hgen
  classical
  obtain ⟨⟨hL, -⟩, -⟩ := hT
  have h_mem_1466 : Pol_100.integral_subfield_condition_1 G := hL.1
  have h_loc_1631 : Pol_100.integral_extension_condition_1 G := hL.2.2.2.2.2.2.2.1
  have h_loc_23042 : Pol_100.rational_matrix_height_condition G := hL.2.2.2.2.2.2.2.2.1
  set iterated_twisted_derivation := fun c (q : E.τ × 𝓗.E) => 𝓗.conjugate_dual_list_criterion w a₀ (fun l => aev_100 q.1 (w l)) c q.2
  set IsBoundedIndependentPresentation := fun c (q : E.τ × 𝓗.E) => 𝓗.conjugate_dual_list_criterion x a₀ (v q.1) c q.2
  let CoordinateComplexityBounds : ℕ → Prop := fun k => ∃ col : Fin k → E.τ × 𝓗.E, factorial_smul_alternating_expansion iterated_twisted_derivation col ≠ 0
  set k := Nat.findGreatest CoordinateComplexityBounds (card 𝓗.E)
  have h_le_274 : k ≤ card 𝓗.E := Nat.findGreatest_le _
  obtain ⟨col, hcol⟩ : CoordinateComplexityBounds k := Nat.findGreatest_spec (Nat.zero_le _) ⟨Fin.elim0, empty_alternating_expansion_ne_zero iterated_twisted_derivation _⟩
  have hw1 : ∀ col' : Fin (k + 1) → E.τ × 𝓗.E, factorial_smul_alternating_expansion iterated_twisted_derivation col' = 0 := by
    intro col'
    by_cases h : k + 1 ≤ card 𝓗.E
    · by_contra eva_108
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) h ⟨col', eva_108⟩
    · exact alternating_expansion_zero_of_card_lt iterated_twisted_derivation (by omega) col'
  have hx1 : ∀ col' : Fin (k + 1) → E.τ × 𝓗.E, factorial_smul_alternating_expansion IsBoundedIndependentPresentation col' = 0 := by
    intro col'
    funext row
    exact (aeval_minor_polynomial 𝓗 a₀ x v col' row).symm.trans (hgen.derivation_minor_specialises _
      ((aeval_minor_polynomial 𝓗 a₀ w (fun t l => aev_100 t (w l)) col' row).trans (congrFun (hw1 col') row)))
  obtain ⟨h_arg_103, h_arg_5663⟩ := Function.ne_iff.mp hcol
  by_cases hx0 : factorial_smul_alternating_expansion IsBoundedIndependentPresentation col h_arg_103 = 0
  · left
    have hnum := hS.deg_101
    have he1 : e ≤ G e := (hG.weight_lt_of_boundary_bound e).le
    have intertwine_transformed_operator : e ≤ G^[2] e := hG.le_iterate_of_growth 2 e
    have h_le_6851 : G e ≤ G^[2] e := hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl
    have hz : ∀ l, Alg_102 (G^[2] e) E.y
        ((Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => aev_100 q.1 (w q.2)) l) := by
      rintro (l | ⟨t, l⟩)
      · exact exceptional_mono_1 intertwine_transformed_operator (hgen.pro_100.2.2 l)
      · have hc := (h_mem_1466 E e (w (.inl a₀)) (w (.inl a₀)) (hgen.pro_100.2.2 _) (hgen.pro_100.2.2 _)).2.2.2.2.2
        have extended_function_family : E.Inv_100 (G e) fun i => aev_100 t (E.y i) := by
          refine ⟨hgen.pro_100.1.trans he1, hgen.pro_100.1.trans he1, fun i => ?_⟩
          show Alg_102 (G e) E.y (aev_100 t (E.y i))
          rw [hgen.dual t i]
          split_ifs
          · simpa using hc 1 (by simp [Nat.one_le_two_pow])
          · simpa using hc 0 (by simp)
        exact h_loc_1631 E (G e) (aev_100 t) (w l) extended_function_family (exceptional_mono_1 he1 (hgen.pro_100.2.2 l))
    have hcard : card 𝒞.θ ≤ s := by
      have : card 𝒞.θ ≤ card (𝒞.θ ⊕ 𝒞.η) := by simp [Fintype.card_sum]
      omega
    have h_loc_15676 : 3 * e + 1 ≤ G e := by
      have h1 := hG.2 e
      have h2 : (e + 2) ^ 2 ≤ (e + 2) ^ (e + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have hsize : k * (s + 1 + card 𝒞.θ + k) ≤ G^[2] e :=
      hG.mat_101 (i := 1) (x := k) (y := s + 1 + card 𝒞.θ + k) (by show k ≤ G e; omega)
        (by show s + 1 + card 𝒞.θ + k ≤ G e; omega)
    have hb := effective_form_bound_mono hsize (minor_polynomial_bounded 𝓗 hS a₀ col h_arg_103)
    have eva_108 : aeval (Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => aev_100 q.1 (w q.2)) (minor_polynomial 𝓗 a₀ col h_arg_103) ≠ 0 := by
      exact (aeval_minor_polynomial 𝓗 a₀ w (fun t l => aev_100 t (w l)) col h_arg_103).trans_ne h_arg_5663
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := h_loc_23042 E (G^[2] e) _ (Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => aev_100 q.1 (w q.2))
      (Sum.inl ∘ Sum.inl ∘ T) _
      (funext fun t => congrFun hgen.free t) hz hb eva_108
    have lift_compatibility_1 : G (G^[2] e) ≤ G^[9] e := by
      rw [← Function.iterate_succ_apply' G 2 e]
      exact hG.iterate_le_size_add_mul (by norm_num) le_rfl
    refine ⟨H, h_ne_zero_173, effective_form_bound_mono lift_compatibility_1 h_loc_24104, ?_⟩
    have house_zero_2 : aeval (Sum.elim x fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) (minor_polynomial 𝓗 a₀ col h_arg_103) = 0 :=
      (aeval_minor_polynomial 𝓗 a₀ x v col h_arg_103).trans hx0
    have hH := h_loc_9833 F (Sum.elim x fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) hgen.derivation_minor_specialises house_zero_2
    simpa only [Function.comp_def, Sum.elim_inl] using hH
  · exact Or.inr ⟨k, col, ⟨hcol, hw1⟩, ⟨fun h => hx0 (congrFun h h_arg_103), hx1⟩⟩

end w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_tangent_specialization_condition
