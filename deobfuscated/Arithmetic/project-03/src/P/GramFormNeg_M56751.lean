module
public import P.ValuationExtensionCondition_M88353

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.Lift
open Module
open scoped NNReal

private theorem det_update_row_one_1 {F : Type} [Field F] {g : ℕ} (i : Fin g) (r : Fin g → F) :
    ((1 : Matrix (Fin g) (Fin g) F).updateRow i r).det = r i := by
  have h := Matrix.det_updateRow_sum (1 : Matrix (Fin g) (Fin g) F) i r
  rw [Matrix.det_one, smul_eq_mul, mul_one] at h
  rw [← h]
  congr 2
  ext j
  simp [Matrix.one_apply, Finset.sum_apply]

private theorem gram_form_neg {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    gram_form_eq_quadratic_of_sum L (-φ) x = -gram_form_eq_quadratic_of_sum L φ x := by
  simp [gram_form_eq_quadratic_of_sum, neg_smul]

private theorem differential_basis_exchange (hB : intermediate_valuation_restriction) {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    (T T' : Fin g → F) (i : Fin g) (r : Fin g → F) (ψ : F) (hk : ∀ k, k ≠ i → T k = T' k)
    (hi : KaehlerDifferential.D L F (T i) = ∑ j, r j • KaehlerDifferential.D L F (T' j)) :
    gram_form_eq_quadratic_of_sum L ψ T = gram_form_eq_quadratic_of_sum L (ψ * r i) T' := by
  have h := (hB L F g T').1 ψ T ((1 : Matrix (Fin g) (Fin g) F).updateRow i r) ?_
  · rwa [det_update_row_one_1] at h
  intro k
  by_cases h : k = i
  · subst h
    simpa [Matrix.updateRow_self] using hi
  · rw [Matrix.updateRow_ne h, hk k h]
    simp [Matrix.one_apply, ite_smul]

public theorem finite_valuation_matrix_condition : valuation_extension_with_displacement_bound := by
  intro hB hM hC hV h_le_3895 hP hW E F _ _ _ _ _ _ s g v T x φ ψ f u σ z ζ c hp hT complex_function_pairing hζ hc hc1 hu hres hf hfu hz hσ
  classical
  have hp0 : s.p ≠ 0 := s.prime.ne_zero
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos (by rw [hp]; exact s.prime.pos)
  obtain ⟨w, hw⟩ := hV E F v
  have hcomap : w.comap (algebraMap E F) = v := by
    ext y
    rw [Valuation.comap_apply, hw]
  obtain ⟨i, hi⟩ := hP E s v g T u hT hu hres
  set T' := Function.update T i u with h_arg_6400
  have hwc : ∀ a : base_field, w (algebraMap base_field F a) = s.v a := by
    intro a
    rw [IsScalarTower.algebraMap_apply base_field E F, hw]
    exact hT.place.const a
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hwz : w z = 1 := by
    have h1 : w z ^ s.p = 1 := by rw [← map_pow, hz, hw, hf]
    exact (pow_eq_one_iff_of_nonneg zero_le hp0).1 h1
  set ChainMatrixConditions := algebraMap base_field F c
  have h_lt_49 : z ^ s.p = 1 + ChainMatrixConditions ^ s.p * algebraMap E F (T' i) := by
    rw [h_arg_6400, Function.update_self, hz, hfu]
    simp [ChainMatrixConditions, IsScalarTower.algebraMap_apply base_field E F]
  obtain ⟨mat_106, hfr, h_loc_9138⟩ := hW E F s w g T' i z ζ c σ hp (by rw [hcomap]; exact hT.place)
    (by rw [hcomap]; exact hi) (fun t => by rw [hw]; simpa [T'] using hres t) hζ hc hc1 hwz h_lt_49 hσ
  obtain ⟨a, ha, h_loc_21159⟩ := hi.span (T i) (hT.frame.mem i)
  have hE : gram_form_eq_quadratic_of_sum base_field ψ T = gram_form_eq_quadratic_of_sum base_field (ψ * a i) T' :=
    differential_basis_exchange hB T T' i a ψ (fun k hk => (Function.update_of_ne hk u T).symm) h_loc_21159
  have hnorm : top_form_bound s v (gram_form_eq_quadratic_of_sum base_field ψ T) (v ψ) := ⟨hT.place, T, ψ, hT.frame, rfl, rfl⟩
  have hle : v ψ ≤ v (ψ * a i) := ((h_le_3895 E s v g).2 _ _ hnorm).2 T' (ψ * a i) hi.mem hE
  have hva : v (ψ * a i) = v ψ :=
    le_antisymm (by rw [map_mul]; exact mul_le_of_le_one_right zero_le (ha i)) hle
  have hF : gram_form_eq_quadratic_of_sum base_field (algebraMap E F φ) (algebraMap E F ∘ x) =
      gram_form_eq_quadratic_of_sum base_field (algebraMap E F (ψ * a i)) (algebraMap E F ∘ T') := by
    have h0 : ∑ j : Fin 2, gram_form_eq_quadratic_of_sum base_field (![φ, -(ψ * a i)] j) (![x, T'] j) = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [gram_form_neg, complex_function_pairing, hE, add_neg_cancel]
    have h1 := (hM base_field E base_field F (RingHom.id base_field) (algebraMap E F) g 2 _ _
      (by rw [RingHom.comp_id, ← IsScalarTower.algebraMap_eq])).1 h0
    rw [Fin.sum_univ_two] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
    rw [gram_form_neg] at h1
    exact add_neg_eq_zero.1 h1
  set y := (z - 1) / ChainMatrixConditions with h_arg_2900
  have h_ne_zero_1129 : ChainMatrixConditions ≠ 0 := by simp [ChainMatrixConditions, hc0]
  have hzy : ChainMatrixConditions * y = z - 1 := by
    rw [h_arg_2900]
    field_simp
  set D := KaehlerDifferential.D base_field F
  have h_loc_14123 : D ChainMatrixConditions = 0 := Derivation.map_algebraMap _ _
  have hDz : D z = ChainMatrixConditions • D y := by
    have : z = 1 + ChainMatrixConditions * y := by rw [hzy]; ring
    conv_lhs => rw [this]
    rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz, h_loc_14123, smul_zero, add_zero]
  have hu' : ChainMatrixConditions ^ s.p * algebraMap E F u = z ^ s.p - 1 := by
    rw [hz, hfu]
    simp [ChainMatrixConditions, IsScalarTower.algebraMap_apply base_field E F]
  set m : F := (ChainMatrixConditions ^ s.p)⁻¹ * ((s.p : F) * z ^ (s.p - 1) * ChainMatrixConditions) with h_arg_5314
  have h_loc_14607 : D (algebraMap E F u) = m • D y := by
    have h1 := congrArg D hu'
    rw [Derivation.leibniz, Derivation.leibniz_pow, h_loc_14123] at h1
    simp only [smul_zero, add_zero] at h1
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow, hDz, ← Nat.cast_smul_eq_nsmul F,
      smul_smul, smul_smul] at h1
    rw [h_arg_5314, ← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h_ne_zero_1129), one_smul]
  set T'' := Function.update (algebraMap E F ∘ T') i y with h_arg_8015
  have dimension_eq_1 : gram_form_eq_quadratic_of_sum base_field (algebraMap E F (ψ * a i)) (algebraMap E F ∘ T') =
      gram_form_eq_quadratic_of_sum base_field (algebraMap E F (ψ * a i) * (Pi.single i m : Fin g → F) i) T'' := by
    refine differential_basis_exchange hB (algebraMap E F ∘ T') T'' i (Pi.single i m : Fin g → F) _
      (fun k hk => (Function.update_of_ne hk _ _).symm) ?_
    simp only [Function.comp_apply, T', T'', Function.update_self, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact h_loc_14607
  have hwp : w (s.p : F) = s.v (s.p : base_field) := by rw [← map_natCast (algebraMap base_field F), hwc]
  have h_lt_729 : w m = (s.v (ζ - 1) / s.v c) ^ (s.p - 1) := by
    have h_le_1258 : s.v c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
    rw [h_arg_5314, map_mul, map_inv₀, map_pow, map_mul, map_mul, map_pow, hwz, one_pow, mul_one, hwp, hwc,
      ← ((hC s).2.2.2 s.p ζ s.prime hζ).1]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp0
    rw [hk, Nat.succ_sub_one, div_pow, pow_succ]
    field_simp
  refine ⟨w, ⟨mat_106, T'', _, hfr, hF.trans dimension_eq_1, ?_⟩, h_loc_9138⟩
  rw [Pi.single_eq_same, map_mul, hw, hva, h_lt_729]

end w_arith.AbelianHeights_1.Dual.Lift
