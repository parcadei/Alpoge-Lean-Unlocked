import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace arithmetic_polynomial_integral_matrix_witness_1

open w_arith.V.SchemeSetting_1

section WeightlessPointMass

variable {F : Type} [Field F]

theorem det_first_column_combination {q : ℕ} (M N : Matrix (Fin (q + 1)) (Fin (q + 1)) F) (s : F)
    (t : Fin q → F) (h0 : ∀ r, N r 0 = s * M r 0 + ∑ k : Fin q, t k * M r k.succ)
    (hs : ∀ r (k : Fin q), N r k.succ = M r k.succ) : N.det = s * M.det := by
  let B : Matrix (Fin (q + 1)) (Fin (q + 1)) F := Matrix.of fun j l =>
    Fin.cases ((Fin.cons s t : Fin (q + 1) → F) j) (fun k : Fin q => if j = k.succ then 1 else 0) l
  have hN : N = M * B := by
    ext r l
    refine Fin.cases ?_ (fun k => ?_) l
    · rw [h0, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [B, mul_comm]
    · rw [hs, Matrix.mul_apply]
      simp [B]
  have hB : B.det = s := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have h1 : B.submatrix Fin.succ Fin.succ = 1 := by
      ext j k
      simp [B, Matrix.one_apply]
    have h2 : ∀ x : Fin q, B 0 x.succ = 0 := fun x => by
      simp [B, Ne.symm (Fin.succ_ne_zero x)]
    have h3 : B 0 0 = s := by simp [B]
    have e : (Fin.succAbove 0 : Fin q → Fin (q + 1)) = Fin.succ := funext Fin.zero_succAbove
    simp only [e, h1, h2, h3, Matrix.det_one, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, pow_zero, one_mul, mul_one, Fin.val_zero]
  rw [hN, Matrix.det_mul, hB, mul_comm]

variable {L : Type} [Field L] [Algebra L F]

theorem derivation_prod_ite (δ : Derivation L F F) {q : ℕ} (v : Fin q → F) (wed_100 : ∀ k, v k ≠ 0) :
    δ (∏ k, v k) = (∏ k, v k) * ∑ k, δ (v k) / v k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Derivation.leibniz, ih _ (fun k => wed_100 _)]
    simp only [smul_eq_mul]
    field_simp [wed_100 0]
    ring

theorem derivation_det_div_prod {q : ℕ} (D : Fin (q + 1) → Derivation L F F) (g : F) (v : Fin q → F)
    (wed_100 : ∀ k, v k ≠ 0) :
    row_100 D (Fin.cons (g / ∏ k, v k) v) = row_100 D (Fin.cons g v) / ∏ k, v k := by
  have hP : ∏ k, v k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => wed_100 k
  unfold row_100
  refine Eq.trans (det_first_column_combination _ _ (∏ k, v k)⁻¹ (fun k => -(g / ∏ k, v k) / v k) ?_ ?_)
    (inv_mul_eq_div _ _)
  · intro r
    simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
    rw [Derivation.leibniz_div, derivation_prod_ite _ v wed_100]
    have hs : ∑ k, -(g / ∏ k, v k) / v k * D r (v k) =
        -(g / ∏ k, v k) * ∑ k, D r (v k) / v k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hs]
    simp only [smul_eq_mul]
    field_simp
    ring
  · intro r k
    simp

theorem derivation_det_cons_uniformizer {q : ℕ} (E : Fin (q + 1) → Derivation L F F) (π : F) (u : Fin q → F)
    (h0 : E 0 π = 1) (hs : ∀ r : Fin q, E r.succ π = 0) :
    row_100 E (Fin.cons π u) = row_100 (fun r : Fin q => E r.succ) u := by
  unfold row_100
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, Fin.cons_zero, h0, hs, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, pow_zero, one_mul, Fin.val_zero]
  have e : (Fin.succAbove 0 : Fin q → Fin (q + 1)) = Fin.succ := funext Fin.zero_succAbove
  rw [e]
  rfl

theorem derivation_det_expand_second_column {q : ℕ} (E : Fin (q + 2) → Derivation L F F) (g π : F)
    (u : Fin q → F) (i : Fin (q + 2)) (hπ : ∀ a, E a π = if a = i then 1 else 0) :
    row_100 E (Fin.cons g (Fin.cons π u)) =
      (-1) ^ ((i : ℕ) + 1) * row_100 (fun a : Fin (q + 1) => E (i.succAbove a)) (Fin.cons g u) := by
  unfold row_100
  rw [Matrix.det_succ_column _ (0 : Fin (q + 1)).succ]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, hπ, ite_true, mul_one,
      Fin.val_succ, Fin.val_zero, zero_add]
    congr 1
    congr 1
    ext a k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · simp
  · intro b _ hb
    simp [hπ, hb]
  · simp

end WeightlessPointMass


section IntegralMatrixHypotheses

variable {K κ : Type} [Field K] [Field κ] (O : ValuationSubring K) (φ : O →+* κ)

open Classical in
def ev (x : K) : κ := if h : x ∈ O then φ ⟨x, h⟩ else 0

theorem eval_eq_residue_of_close (x : K) (h : x ∈ O) : ev O φ x = φ ⟨x, h⟩ := by
  simp [ev, h]

theorem coe_evaluation_eq_evaluation_coe (w : O) : ev O φ w = φ w := eval_eq_residue_of_close O φ _ w.2

theorem valuation_degree_bound_aux : ev O φ 1 = 1 := by
  rw [eval_eq_residue_of_close O φ 1 O.one_mem]
  exact map_one φ

theorem ev_add {x y : K} (hx : x ∈ O) (hy : y ∈ O) : ev O φ (x + y) = ev O φ x + ev O φ y := by
  rw [eval_eq_residue_of_close O φ _ hx, eval_eq_residue_of_close O φ _ hy, eval_eq_residue_of_close O φ _ (add_mem hx hy), ← map_add]
  rfl

theorem ev_mul_congr {x y : K} (hx : x ∈ O) (hy : y ∈ O) : ev O φ (x * y) = ev O φ x * ev O φ y := by
  rw [eval_eq_residue_of_close O φ _ hx, eval_eq_residue_of_close O φ _ hy, eval_eq_residue_of_close O φ _ (mul_mem hx hy), ← map_mul]
  rfl

theorem ev_neg {x : K} (hx : x ∈ O) : ev O φ (-x) = -ev O φ x := by
  rw [eval_eq_residue_of_close O φ _ hx, eval_eq_residue_of_close O φ _ (neg_mem hx), ← map_neg]
  rfl

theorem polynomial_eval_congr_mod_maximal {ι : Type} [Fintype ι] (f : ι → K) (h : ∀ a, f a ∈ O) :
    ∑ a, f a ∈ O ∧ ev O φ (∑ a, f a) = ∑ a, ev O φ (f a) := by
  have e : (∑ a, f a) = Subtype.val (∑ a, (⟨f a, h a⟩ : O)) := by simp
  refine ⟨by rw [e]; exact (∑ a, (⟨f a, h a⟩ : O)).2, ?_⟩
  rw [e, coe_evaluation_eq_evaluation_coe, map_sum]
  exact Finset.sum_congr rfl fun a _ => (eval_eq_residue_of_close O φ _ (h a)).symm

theorem coeff_prod_linear_apply {ι : Type} [Fintype ι] (f : ι → K) (h : ∀ a, f a ∈ O) :
    ∏ a, f a ∈ O ∧ ev O φ (∏ a, f a) = ∏ a, ev O φ (f a) := by
  have e : (∏ a, f a) = Subtype.val (∏ a, (⟨f a, h a⟩ : O)) := by simp
  refine ⟨by rw [e]; exact (∏ a, (⟨f a, h a⟩ : O)).2, ?_⟩
  rw [e, coe_evaluation_eq_evaluation_coe, map_prod]
  exact Finset.prod_congr rfl fun a _ => (eval_eq_residue_of_close O φ _ (h a)).symm

theorem det_mem_and_eval {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (h : ∀ r j, M r j ∈ O) :
    M.det ∈ O ∧ ev O φ M.det = (Matrix.of fun r j => ev O φ (M r j)).det := by
  let valuation_index_type : Matrix (Fin n) (Fin n) O := Matrix.of fun r j => ⟨M r j, h r j⟩
  have e : M.det = Subtype.val valuation_index_type.det := by
    rw [show Subtype.val valuation_index_type.det = O.toSubring.subtype valuation_index_type.det from rfl, RingHom.map_det]
    rfl
  refine ⟨by rw [e]; exact valuation_index_type.det.2, ?_⟩
  rw [e, coe_evaluation_eq_evaluation_coe, RingHom.map_det]
  congr 1
  ext r j
  simp [valuation_index_type, eval_eq_residue_of_close O φ _ (h r j)]

variable {O φ}

theorem eval_quotient_congr (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) {x u : K} (hx : x ∈ O)
    (hu : O.valuation u = 1) :
    u ∈ O ∧ ev O φ u ≠ 0 ∧ x / u ∈ O ∧ ev O φ (x / u) = ev O φ x / ev O φ u := by
  have h_mem_540 : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
  have eva_108 : ev O φ u ≠ 0 := by
    rw [eval_eq_residue_of_close O φ _ h_mem_540]
    intro h0
    have := (hφ _).1 h0
    simp [hu] at this
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hxu : x / u ∈ O := (O.valuation_le_one_iff _).1 (by
    rw [map_div₀, hu, div_one]
    exact (O.valuation_le_one_iff x).2 hx)
  refine ⟨h_mem_540, eva_108, hxu, eq_div_of_mul_eq eva_108 ?_⟩
  rw [← ev_mul_congr O φ hxu h_mem_540, div_mul_cancel₀ x hu0]

theorem ev_eq_zero_iff_valuation_lt_one (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) {x : K} (hx : x ∈ O) :
    ev O φ x = 0 ↔ O.valuation x < 1 := by
  rw [eval_eq_residue_of_close O φ _ hx]
  exact hφ _

variable (O φ)

def comp (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) (V : ValuationSubring κ) :
    ValuationSubring K where
  carrier := {x | x ∈ O ∧ ev O φ x ∈ V}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨mul_mem ha hb, by rw [ev_mul_congr O φ ha hb]; exact mul_mem ha' hb'⟩
  one_mem' := ⟨O.one_mem, by rw [valuation_degree_bound_aux]; exact V.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, by rw [ev_add O φ ha hb]; exact add_mem ha' hb'⟩
  zero_mem' := ⟨O.zero_mem, by rw [eval_eq_residue_of_close O φ 0 O.zero_mem]; exact (map_zero φ) ▸ V.zero_mem⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨neg_mem ha, by rw [ev_neg O φ ha]; exact neg_mem ha'⟩
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x ∈ O
    · by_cases h0 : ev O φ x = 0
      · left
        exact ⟨hx, h0 ▸ V.zero_mem⟩
      · have wed_100 : O.valuation x = 1 := by
          have h1 := (O.valuation_le_one_iff x).2 hx
          have h2 : ¬ O.valuation x < 1 := fun h => h0 ((ev_eq_zero_iff_valuation_lt_one hφ hx).2 h)
          exact le_antisymm h1 (not_lt.1 h2)
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp at wed_100
        have hinv : O.valuation x⁻¹ = 1 := by rw [map_inv₀, wed_100, inv_one]
        have h_mem_2192 : x⁻¹ ∈ O := (O.valuation_le_one_iff _).1 hinv.le
        have he : ev O φ x⁻¹ = (ev O φ x)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← ev_mul_congr O φ h_mem_2192 hx, inv_mul_cancel₀ hx0, valuation_degree_bound_aux]
        rcases V.mem_or_inv_mem (ev O φ x) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨h_mem_2192, he ▸ h⟩
    · right
      have h_mem_2192 : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
      refine ⟨h_mem_2192, ?_⟩
      have hlt : O.valuation x⁻¹ < 1 := by
        by_contra hc
        have h1 := (O.valuation_le_one_iff _).2 h_mem_2192
        have h2 : O.valuation x⁻¹ = 1 := le_antisymm h1 (not_lt.1 hc)
        apply hx
        rw [← O.valuation_le_one_iff, ← inv_inv x, map_inv₀, h2, inv_one]
      rw [(ev_eq_zero_iff_valuation_lt_one hφ h_mem_2192).2 hlt]
      exact V.zero_mem

theorem mem_composite_valuation_iff (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) (V : ValuationSubring κ)
    (x : K) : x ∈ comp O φ hφ V ↔ x ∈ O ∧ ev O φ x ∈ V := Iff.rfl

end IntegralMatrixHypotheses

section Append

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem pairing_append {p s s' : ℕ} (c : Fin s → K) (y : Fin s → Fin p → K) (c' : Fin s' → K)
    (y' : Fin s' → Fin p → K) :
    gram_form_eq_quadratic_of_sum L (Fin.append c c') (Fin.append y y') = gram_form_eq_quadratic_of_sum L c y + gram_form_eq_quadratic_of_sum L c' y' := by
  simp [gram_form_eq_quadratic_of_sum, Fin.sum_univ_add]

theorem value_product_dual_derivations {p s s' : ℕ} (Δ : Fin p → Derivation L K K) (c : Fin s → K)
    (y : Fin s → Fin p → K) (c' : Fin s' → K) (y' : Fin s' → Fin p → K) :
    ∑ a, Fin.append c c' a * row_100 Δ (Fin.append y y' a) =
      ∑ a, c a * row_100 Δ (y a) + ∑ a, c' a * row_100 Δ (y' a) := by
  simp [Fin.sum_univ_add]

theorem common_source_indices_append {p s s' : ℕ} (D : Fin (p + 1) → Derivation L K K) (c : Fin s → K)
    (y : Fin s → Fin p → K) (c' : Fin s' → K) (y' : Fin s' → Fin p → K) :
    exists_common_source_indices D (Fin.append c c') (Fin.append y y') = exists_common_source_indices D c y + exists_common_source_indices D c' y' := by
  simp [exists_common_source_indices, Fin.sum_univ_add]

end Append

section FiniteMatrixPresentation

variable {K κ : Type} [Field K] [Field κ] {p : ℕ}

theorem valuation_algebraic_unit_bound {O : ValuationSubring K} {u : K} (h : O.valuation u = 1) : u ∈ O :=
  (O.valuation_le_one_iff u).1 h.le

theorem theta_eval_ne_zero {O : ValuationSubring K} {u : K} (h : O.valuation u = 1) : u ≠ 0 := by
  rintro rfl
  simp at h

theorem valuation_prod_eq_one {O : ValuationSubring K} {s : ℕ} (u : Fin s → K)
    (h : ∀ k, O.valuation (u k) = 1) : O.valuation (∏ k, u k) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun k _ => h k

theorem fin_cons_mem {O : ValuationSubring K} {q : ℕ} {g : K} {u : Fin q → K} (hg : g ∈ O)
    (hu : ∀ k, u k ∈ O) : ∀ k, (Fin.cons g u : Fin (q + 1) → K) k ∈ O := fun k => by
  refine Fin.cases ?_ (fun k => ?_) k <;> simp [hg, hu]

variable [Algebra ℂ K] [Algebra ℂ κ]

structure ResidueDerivationData (O : ValuationSubring K) (φ : O →+* κ) (D : Fin (p + 2) → Derivation ℂ K K)
    (D' : Fin (p + 1) → Derivation ℂ κ κ) (π : K) (i : Fin (p + 2)) : Prop where
  hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1
  hπ : ∀ a, D a π = if a = i then 1 else 0
  uniformizer_ne_zero_1 : π ≠ 0
  uniformizer_mem_1 : π ∈ O
  uniformizer_valuation_lt_one : O.valuation π < 1
  derivation_mem_2 : ∀ a, ∀ w ∈ O, D a w ∈ O
  hD' : ∀ a w, w ∈ O → D' a (ev O φ w) = ev O φ (D (i.succAbove a) w)

variable {O : ValuationSubring K} {φ : O →+* κ} {D : Fin (p + 2) → Derivation ℂ K K}
  {D' : Fin (p + 1) → Derivation ℂ κ κ} {π : K} {i : Fin (p + 2)}

theorem derivation_det_mem_valuation_ring {q : ℕ} (E : Fin q → Derivation ℂ K K) (hE : ∀ a, ∀ w ∈ O, E a w ∈ O)
    (u : Fin q → K) (hu : ∀ k, u k ∈ O) : row_100 E u ∈ O := by
  let valuation_index_type : Matrix (Fin q) (Fin q) O := Matrix.of fun r k => ⟨E r (u k), hE _ _ (hu k)⟩
  have e : row_100 E u = Subtype.val valuation_index_type.det := by
    unfold row_100
    rw [show Subtype.val valuation_index_type.det = O.toSubring.subtype valuation_index_type.det from rfl, RingHom.map_det]
    rfl
  rw [e]
  exact valuation_index_type.det.2

theorem eval_derivation_coefficient_det (S : ResidueDerivationData O φ D D' π i) {q : ℕ} (E : Fin q → Fin (p + 1)) (u : Fin q → K)
    (hu : ∀ k, u k ∈ O) :
    ev O φ (row_100 (fun r => D (i.succAbove (E r))) u) =
      row_100 (fun r => D' (E r)) (fun k => ev O φ (u k)) := by
  have h2 := (det_mem_and_eval O φ (Matrix.of fun r k => D (i.succAbove (E r)) (u k))
    fun r k => S.derivation_mem_2 _ _ (hu k)).2
  unfold row_100
  rw [h2]
  congr 1
  ext r k
  simp [S.hD' _ _ (hu k)]

theorem residue_derivation_matrix_identity (S : ResidueDerivationData O φ D D' π i) (h_loc_15349 : explicit_finite_place_condition) {t s s' : ℕ} (c : Fin t → K)
    (y : Fin t → Fin (p + 1) → K) (g : Fin s → K) (u : Fin s → Fin p → K) (g' : Fin s' → K)
    (u' : Fin s' → Fin (p + 1) → K) (hg : ∀ a, g a ∈ O ∧ ∀ k, O.valuation (u a k) = 1)
    (hg' : ∀ a, g' a ∈ O ∧ ∀ k, O.valuation (u' a k) = 1)
    (hω : gram_form_eq_quadratic_of_sum ℂ c y = gram_form_eq_quadratic_of_sum ℂ (fun a => g a / (π * ∏ k, u a k)) (fun a => Fin.cons π (u a)) +
      gram_form_eq_quadratic_of_sum ℂ (fun a => g' a / ∏ k, u' a k) u') (J : Fin p → Fin (p + 1)) :
    ev O φ (π * ∑ a, c a * row_100 (fun r => D ((Fin.cons i (fun r => i.succAbove (J r)) :
        Fin (p + 1) → Fin (p + 2)) r)) (y a)) =
      ∑ a, ev O φ (g a) / (∏ k, ev O φ (u a k)) * row_100 (fun r => D' (J r))
        (fun k => ev O φ (u a k)) := by
  set Δ : Fin (p + 1) → Derivation ℂ K K := fun r => D ((Fin.cons i (fun r => i.succAbove (J r)) :
        Fin (p + 1) → Fin (p + 2)) r) with hΔ
  have happ := hω.trans (pairing_append _ _ _ _).symm
  have com_102 := ((h_loc_15349 ℂ K (p + 1)).2 _ _ c y _ _).1 happ Δ
  rw [com_102, value_product_dual_derivations, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hα : ∀ a, π * (g a / (π * ∏ k, u a k) * row_100 Δ (Fin.cons π (u a))) =
      g a / (∏ k, u a k) * row_100 (fun r => D (i.succAbove (J r))) (u a) := by
    intro a
    rw [derivation_det_cons_uniformizer Δ π (u a) (by simp [hΔ, S.hπ])
      (fun r => by simp [hΔ, S.hπ, Fin.succAbove_ne])]
    rw [← mul_assoc, mul_div_assoc', mul_div_mul_left _ _ S.uniformizer_ne_zero_1]
    rfl
  simp only [hα]
  have h_mem_540 : ∀ a k, u a k ∈ O := fun a k => valuation_algebraic_unit_bound ((hg a).2 k)
  have h_mem_2209 : ∀ a k, u' a k ∈ O := fun a k => valuation_algebraic_unit_bound ((hg' a).2 k)
  have hA : ∀ a, g a / (∏ k, u a k) ∈ O ∧ ev O φ (g a / (∏ k, u a k)) =
      ev O φ (g a) / ∏ k, ev O φ (u a k) := by
    intro a
    obtain ⟨-, -, h1, h2⟩ := eval_quotient_congr S.hφ (hg a).1 (valuation_prod_eq_one _ (hg a).2)
    exact ⟨h1, by rw [h2, (coeff_prod_linear_apply O φ _ (h_mem_540 a)).2]⟩
  have h_loc_3861 : ∀ a, row_100 (fun r => D (i.succAbove (J r))) (u a) ∈ O := fun a =>
    derivation_det_mem_valuation_ring _ (fun r => S.derivation_mem_2 _) _ (h_mem_540 a)
  have hB : ∀ b, g' b / ∏ k, u' b k ∈ O := fun b =>
    (eval_quotient_congr S.hφ (hg' b).1 (valuation_prod_eq_one _ (hg' b).2)).2.2.1
  have h_le_2305 : ∀ b, row_100 Δ (u' b) ∈ O := fun b => derivation_det_mem_valuation_ring _ (fun r => S.derivation_mem_2 _) _ (h_mem_2209 b)
  have hβ : ∀ b, π * ((g' b / ∏ k, u' b k) * row_100 Δ (u' b)) ∈ O ∧
      ev O φ (π * ((g' b / ∏ k, u' b k) * row_100 Δ (u' b))) = 0 := by
    intro b
    have h1 := mul_mem (hB b) (h_le_2305 b)
    refine ⟨mul_mem S.uniformizer_mem_1 h1, ?_⟩
    rw [ev_mul_congr O φ S.uniformizer_mem_1 h1, (ev_eq_zero_iff_valuation_lt_one S.hφ S.uniformizer_mem_1).2 S.uniformizer_valuation_lt_one, zero_mul]
  have h_loc_17278 : ∀ a, g a / (∏ k, u a k) * row_100 (fun r => D (i.succAbove (J r))) (u a) ∈ O :=
    fun a => mul_mem (hA a).1 (h_loc_3861 a)
  rw [ev_add O φ (polynomial_eval_congr_mod_maximal O φ _ h_loc_17278).1 (polynomial_eval_congr_mod_maximal O φ _ fun b => (hβ b).1).1, (polynomial_eval_congr_mod_maximal O φ _ h_loc_17278).2,
    (polynomial_eval_congr_mod_maximal O φ _ fun b => (hβ b).1).2]
  simp only [fun b => (hβ b).2, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ev_mul_congr O φ (hA a).1 (h_loc_3861 a), (hA a).2, eval_derivation_coefficient_det S J (u a) (h_mem_540 a)]

end FiniteMatrixPresentation

end arithmetic_polynomial_integral_matrix_witness_1

theorem arithmetic_polynomial_integral_matrix_witness_1 : modular_independence_condition_2 := by
  intro h_le_7493 h_loc_15349 h_arg_3099 h_arg_13308 h_loc_667 h_loc_21359 K _ _ X p t O D z c y i h_arg_4890 trace_bound_of_entry_bounds h_loc_22298 hD h_mem_1253 derivation_mem_2
    hu exh_100
  obtain ⟨torsion_points, h_loc_21154, uniformizer_ne_zero_1⟩ := h_le_7493 ℂ K X O h_loc_22298
  have uniformizer_valuation_lt_one : O.valuation (z i) < 1 := (hu.2 (z i)).2 le_rfl
  have hdisc : uniformizer_condition O (z i) := by
    refine ⟨hu, fun a ha => ?_⟩
    obtain ⟨j, hj⟩ := uniformizer_ne_zero_1.2 a ha
    have h1 : O.valuation h_loc_21154 < 1 := (uniformizer_ne_zero_1.1.2 h_loc_21154).2 le_rfl
    have e : O.valuation h_loc_21154 = O.valuation (z i) :=
      le_antisymm ((hu.2 h_loc_21154).1 h1) ((uniformizer_ne_zero_1.1.2 (z i)).1 uniformizer_valuation_lt_one)
    exact ⟨j, by rw [hj, e]⟩
  obtain ⟨κ, _, _, φ, D', -, hφ, h_loc_18825, h_arg_12706, h_arg_3305, h_arg_4978, hD'⟩ :=
    h_loc_21359 ℂ K X (p + 1) O D (fun l => ⟨z l, h_mem_1253 l⟩) i derivation_mem_2 trace_bound_of_entry_bounds h_loc_22298 hD hu
  have S : arithmetic_polynomial_integral_matrix_witness_1.ResidueDerivationData O φ D D' (z i) i :=
    { hφ := hφ
      hπ := fun a => hD.1 a i
      uniformizer_ne_zero_1 := hu.1
      uniformizer_mem_1 := h_mem_1253 i
      uniformizer_valuation_lt_one := uniformizer_valuation_lt_one
      derivation_mem_2 := derivation_mem_2
      hD' := fun a w hw => by
        rw [arithmetic_polynomial_integral_matrix_witness_1.eval_eq_residue_of_close O φ _ hw, arithmetic_polynomial_integral_matrix_witness_1.eval_eq_residue_of_close O φ _ (derivation_mem_2 _ _ hw)]
        exact hD' a ⟨w, hw⟩ }
  obtain ⟨s1, s1', g1, u1, backward_orbit_level_compatibility, h_mem_471, hg1, h_loc_6483, h_loc_17721⟩ :=
    h_loc_667 ℂ K p O O (z i) (gram_form_eq_quadratic_of_sum ℂ c y) hdisc (exh_100 O torsion_points)
  have h_mem_540 : ∀ a k, u1 a k ∈ O := fun a k => arithmetic_polynomial_integral_matrix_witness_1.valuation_algebraic_unit_bound ((hg1 a).2 k)
  have h_le_6589 : valuation_subring_derivation_condition (gram_form_eq_quadratic_of_sum ℂ (fun a => arithmetic_polynomial_integral_matrix_witness_1.ev O φ (g1 a) /
      ∏ k, arithmetic_polynomial_integral_matrix_witness_1.ev O φ (u1 a k)) (fun a k => arithmetic_polynomial_integral_matrix_witness_1.ev O φ (u1 a k))) := by
    intro V hV
    have projective_scalar_extension : ∀ a : ℂ, algebraMap ℂ K a ∈ arithmetic_polynomial_integral_matrix_witness_1.comp O φ hφ V := fun a =>
      ⟨torsion_points a, by rw [arithmetic_polynomial_integral_matrix_witness_1.eval_eq_residue_of_close O φ _ (torsion_points a), h_loc_18825]; exact hV a⟩
    obtain ⟨s2, s2', g2, mem_subfield_of_algebraic_sequence, h_loc_24544, h_le_3050, hg2, h_le_7865, h_loc_7827⟩ :=
      h_loc_667 ℂ K p O (arithmetic_polynomial_integral_matrix_witness_1.comp O φ hφ V) (z i) (gram_form_eq_quadratic_of_sum ℂ c y) hdisc
        (exh_100 _ projective_scalar_extension)
    have h_mem_487 : ∀ a, g2 a ∈ O ∧ ∀ k, O.valuation (mem_subfield_of_algebraic_sequence a k) = 1 := fun a =>
      ⟨((arithmetic_polynomial_integral_matrix_witness_1.mem_composite_valuation_iff O φ hφ V _).1 (hg2 a).1).1, (hg2 a).2⟩
    have h_mem_2542 : ∀ a, h_loc_24544 a ∈ O ∧ ∀ k, O.valuation (h_le_3050 a k) = 1 := fun a =>
      ⟨((arithmetic_polynomial_integral_matrix_witness_1.mem_composite_valuation_iff O φ hφ V _).1 (h_le_7865 a).1).1, (h_le_7865 a).2⟩
    have heq : gram_form_eq_quadratic_of_sum ℂ (fun a => arithmetic_polynomial_integral_matrix_witness_1.ev O φ (g1 a) /
        ∏ k, arithmetic_polynomial_integral_matrix_witness_1.ev O φ (u1 a k)) (fun a k => arithmetic_polynomial_integral_matrix_witness_1.ev O φ (u1 a k)) =
        gram_form_eq_quadratic_of_sum ℂ (fun a => arithmetic_polynomial_integral_matrix_witness_1.ev O φ (g2 a) / ∏ k, arithmetic_polynomial_integral_matrix_witness_1.ev O φ (mem_subfield_of_algebraic_sequence a k))
          (fun a k => arithmetic_polynomial_integral_matrix_witness_1.ev O φ (mem_subfield_of_algebraic_sequence a k)) := by
      refine ((h_loc_15349 ℂ κ p).2 s1 s2 _ _ _ _).2 (p + 1) D'
        (fun a => φ ⟨z (i.succAbove a), h_mem_1253 _⟩) h_arg_4978 (fun J _ => ?_)
      exact (arithmetic_polynomial_integral_matrix_witness_1.residue_derivation_matrix_identity S h_loc_15349 c y g1 u1 backward_orbit_level_compatibility h_mem_471 hg1 h_loc_6483 h_loc_17721 J).symm.trans
        (arithmetic_polynomial_integral_matrix_witness_1.residue_derivation_matrix_identity S h_loc_15349 c y g2 mem_subfield_of_algebraic_sequence h_loc_24544 h_le_3050 h_mem_487 h_mem_2542 h_loc_7827 J)
    rw [heq]
    exact ⟨s2, fun a => arithmetic_polynomial_integral_matrix_witness_1.ev O φ (g2 a), fun a k => arithmetic_polynomial_integral_matrix_witness_1.ev O φ (mem_subfield_of_algebraic_sequence a k),
      fun a => ((arithmetic_polynomial_integral_matrix_witness_1.mem_composite_valuation_iff O φ hφ V _).1 (hg2 a).1).2, rfl⟩
  have h_loc_13525 := h_arg_4890 κ s1 _ _ D' (fun a => φ ⟨z (i.succAbove a), h_mem_1253 _⟩) h_arg_12706 h_arg_3305 h_le_6589
    h_arg_4978
  have happ := h_loc_17721.trans (arithmetic_polynomial_integral_matrix_witness_1.pairing_append _ _ _ _).symm
  have hsrc : exists_common_source_indices D c y = exists_common_source_indices D (Fin.append (fun a => g1 a / (z i * ∏ k, u1 a k))
      (fun a => backward_orbit_level_compatibility a / ∏ k, h_mem_471 a k)) (Fin.append (fun a => Fin.cons (z i) (u1 a)) h_mem_471) := by
    rw [← h_arg_13308 ℂ K (p + 1) t D z c y hD, ← h_arg_13308 ℂ K (p + 1) _ D z _ _ hD]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(h_arg_3099 ℂ K (p + 1) t D c y (z l)).1 _ _ _ happ]
  rw [hsrc, arithmetic_polynomial_integral_matrix_witness_1.common_source_indices_append]
  refine add_mem ?_ ?_
  · show ∑ a, row_100 D (Fin.cons (g1 a / (z i * ∏ k, u1 a k)) (Fin.cons (z i) (u1 a))) ∈ O
    have h_loc_5629 : ∀ a, row_100 D (Fin.cons (g1 a / (z i * ∏ k, u1 a k)) (Fin.cons (z i) (u1 a))) =
        (-1) ^ ((i : ℕ) + 1) * (row_100 (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
          (∏ k, u1 a k) / z i) := by
      intro a
      have wed_100 : ∀ k, (Fin.cons (z i) (u1 a) : Fin (p + 1) → K) k ≠ 0 := fun k => by
        refine Fin.cases ?_ (fun k => ?_) k
        · simpa using hu.1
        · simpa using arithmetic_polynomial_integral_matrix_witness_1.theta_eval_ne_zero ((hg1 a).2 k)
      have h := arithmetic_polynomial_integral_matrix_witness_1.derivation_det_div_prod D (g1 a) _ wed_100
      rw [Fin.prod_cons] at h
      rw [h, arithmetic_polynomial_integral_matrix_witness_1.derivation_det_expand_second_column D (g1 a) (z i) (u1 a) i (fun b => hD.1 b i)]
      ring
    simp only [h_loc_5629]
    rw [← Finset.mul_sum, ← Finset.sum_div]
    refine mul_mem (pow_mem (neg_mem O.one_mem) _) ?_
    have hcons : ∀ a k, (Fin.cons (g1 a) (u1 a) : Fin (p + 1) → K) k ∈ O :=
      fun a => arithmetic_polynomial_integral_matrix_witness_1.fin_cons_mem (hg1 a).1 (h_mem_540 a)
    have h_le_1884 : ∀ a, row_100 (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
        (∏ k, u1 a k) ∈ O ∧
        arithmetic_polynomial_integral_matrix_witness_1.ev O φ (row_100 (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
          (∏ k, u1 a k)) =
        row_100 D' (Fin.cons (arithmetic_polynomial_integral_matrix_witness_1.ev O φ (g1 a)) fun k => arithmetic_polynomial_integral_matrix_witness_1.ev O φ (u1 a k)) /
          ∏ k, arithmetic_polynomial_integral_matrix_witness_1.ev O φ (u1 a k) := by
      intro a
      obtain ⟨-, -, h1, h2⟩ := arithmetic_polynomial_integral_matrix_witness_1.eval_quotient_congr hφ
        (arithmetic_polynomial_integral_matrix_witness_1.derivation_det_mem_valuation_ring _ (fun r => derivation_mem_2 _) _ (hcons a))
        (arithmetic_polynomial_integral_matrix_witness_1.valuation_prod_eq_one _ (hg1 a).2)
      refine ⟨h1, ?_⟩
      have h3 := arithmetic_polynomial_integral_matrix_witness_1.eval_derivation_coefficient_det S (fun r => r) _ (hcons a)
      beta_reduce at h3
      rw [h2, h3, (arithmetic_polynomial_integral_matrix_witness_1.coeff_prod_linear_apply O φ _ (h_mem_540 a)).2]
      congr 2
      funext k
      refine Fin.cases ?_ (fun k => ?_) k <;> simp
    have hsum := arithmetic_polynomial_integral_matrix_witness_1.polynomial_eval_congr_mod_maximal O φ _ fun a => (h_le_1884 a).1
    have house_zero_2 : arithmetic_polynomial_integral_matrix_witness_1.ev O φ (∑ a, row_100 (fun r => D (i.succAbove r))
        (Fin.cons (g1 a) (u1 a)) / (∏ k, u1 a k)) = 0 := by
      rw [hsum.2, ← h_loc_13525]
      unfold exists_common_source_indices
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [(h_le_1884 a).2]
      have eva_108 : ∀ k, arithmetic_polynomial_integral_matrix_witness_1.ev O φ (u1 a k) ≠ 0 := fun k =>
        (arithmetic_polynomial_integral_matrix_witness_1.eval_quotient_congr hφ O.one_mem ((hg1 a).2 k)).2.1
      exact (arithmetic_polynomial_integral_matrix_witness_1.derivation_det_div_prod D' _ _ eva_108).symm
    have hlt := (arithmetic_polynomial_integral_matrix_witness_1.ev_eq_zero_iff_valuation_lt_one hφ hsum.1).1 house_zero_2
    have hle := (hu.2 _).1 hlt
    rw [← O.valuation_le_one_iff, map_div₀]
    exact (div_le_one₀ ((Valuation.pos_iff _).2 hu.1)).2 hle
  · show ∑ b, row_100 D (Fin.cons (backward_orbit_level_compatibility b / ∏ k, h_mem_471 b k) (h_mem_471 b)) ∈ O
    refine sum_mem fun b _ => ?_
    have wed_100 : ∀ k, h_mem_471 b k ≠ 0 := fun k => arithmetic_polynomial_integral_matrix_witness_1.theta_eval_ne_zero ((h_loc_6483 b).2 k)
    rw [arithmetic_polynomial_integral_matrix_witness_1.derivation_det_div_prod D (backward_orbit_level_compatibility b) (h_mem_471 b) wed_100]
    exact (arithmetic_polynomial_integral_matrix_witness_1.eval_quotient_congr hφ (arithmetic_polynomial_integral_matrix_witness_1.derivation_det_mem_valuation_ring D derivation_mem_2 _
      (arithmetic_polynomial_integral_matrix_witness_1.fin_cons_mem (h_loc_6483 b).1 fun k => arithmetic_polynomial_integral_matrix_witness_1.valuation_algebraic_unit_bound ((h_loc_6483 b).2 k)))
      (arithmetic_polynomial_integral_matrix_witness_1.valuation_prod_eq_one _ (h_loc_6483 b).2)).2.2.1


end w_arith.uniform_bombieri_lang
