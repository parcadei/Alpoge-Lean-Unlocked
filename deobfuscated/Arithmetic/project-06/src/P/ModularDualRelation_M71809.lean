module
public import P.ValuationTransferProduct_M71635
public import P.SummableMatrixResidueTerms_M84691

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {h_mem_248 h_loc_8077 : ℕ → ℝ} {q : ℚ}

lemma transfer_matrix_ne_zero (t : ZMod p) : valuation_transfer_product t ≠ 0 := by
  intro h
  have := congrFun (congrFun h 1) 1
  simp [valuation_transfer_product] at this

private lemma det_transfer_matrix_1 (t : ZMod p) : (valuation_transfer_product t).det = t := by
  simp [valuation_transfer_product, Matrix.det_fin_two]

private lemma pairing_smul_transfer_matrix (k t : ZMod p) : zmod_two_by_two_matrix_pairing (k • valuation_transfer_product t) (valuation_transfer_product t) = 2 * k * t := by
  rw [zmod_two_by_two_matrix_pairing, Matrix.trace_fin_two]
  simp [valuation_transfer_product, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma matrix_pairing_ne_zero (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0)
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (hX : X ≠ 0) (hk : ∃ k : ZMod p, X = k • valuation_transfer_product t) :
    zmod_two_by_two_matrix_pairing X (valuation_transfer_product t) ≠ 0 := by
  obtain ⟨k, rfl⟩ := hk
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rintro rfl
    exact hX (zero_smul _ _)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  rw [pairing_smul_transfer_matrix]
  exact mul_ne_zero (mul_ne_zero h2 matrix_comparison_of_local_data) ht

private lemma eq_zero_of_det_smul_transfer {t k : ZMod p} (ht : t ≠ 0)
    (h : (k • valuation_transfer_product t).det = 0) : k = 0 := by
  rw [Matrix.det_smul, det_transfer_matrix_1, Fintype.card_fin] at h
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h).resolve_right ht)

private lemma residue_index_eq_succ {i n : ℕ} (h : i / 3 = n) : residue_index_3 i = n + 1 := by
  unfold residue_index_3
  omega

private lemma residue_mod_three_unique (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) {i j : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (hi : matrix_residue_condition (valuation_transfer_product t) i X)
    (hj : matrix_residue_condition (valuation_transfer_product t) j X) : i % 3 = j % 3 := by
  obtain ⟨-, hi⟩ := hi
  obtain ⟨-, hj⟩ := hj
  rcases hi with ⟨h_loc_21953, hX, h_loc_23015⟩ | ⟨h_loc_21953, hX, hk⟩ | ⟨h_loc_21953, hX⟩ <;>
  rcases hj with ⟨h_loc_7593, hY, h_loc_9511⟩ | ⟨h_loc_7593, hY, hk'⟩ | ⟨h_loc_7593, hY⟩ <;>
  first
  | omega
  | exact absurd h_loc_23015 (matrix_pairing_ne_zero hp ht hX hk')
  | exact absurd h_loc_9511 (matrix_pairing_ne_zero hp ht hY hk)
  | exact absurd hY hX
  | exact absurd hX hY

private lemma residue_pair_weight_eq_sequence (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) {i : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : matrix_residue_condition (valuation_transfer_product t) i X) :
    residue_matrix_pair_weight h_mem_248 h_loc_8077 (valuation_transfer_product t) X (residue_index_3 i) = combined_sequence_term h_mem_248 h_loc_8077 i := by
  obtain ⟨-, h⟩ := h
  unfold residue_matrix_pair_weight combined_sequence_term
  rcases h with ⟨hi, hX, h_loc_23015⟩ | ⟨hi, hX, hk⟩ | ⟨hi, rfl⟩
  · have hk : ¬ ∃ k : ZMod p, X = k • valuation_transfer_product t := fun hk => matrix_pairing_ne_zero hp ht hX hk h_loc_23015
    rw [ite_eq_left h_loc_23015, ite_eq_right hk, ite_eq_right (by omega), ite_eq_left hi]
  · rw [ite_eq_right (matrix_pairing_ne_zero hp ht hX hk), ite_eq_left hk, ite_eq_left hi, ite_eq_right (by omega)]
  · have hk : ∃ k : ZMod p, (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = k • valuation_transfer_product t :=
      ⟨0, (zero_smul _ _).symm⟩
    have h_loc_23015 : zmod_two_by_two_matrix_pairing (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) (valuation_transfer_product t) = 0 := by simp [zmod_two_by_two_matrix_pairing]
    rw [ite_eq_left h_loc_23015, ite_eq_left hk, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma lam_single_eq_zero_of_det_ne {lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ}
    (homogeneous_pred : ∀ P ∈ matrix_relation_space p ⊔ modular_relation_submodule p, lam P = 0) {m : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : (m : ZMod p) ≠ X.det) :
    lam (Finsupp.single (m, X) 1) = 0 :=
  homogeneous_pred _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, h, rfl⟩)))

theorem modular_dual_relation (hp : p ≠ 2)
    (h_loc_16134 : ∀ lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ, (∀ P ∈ matrix_relation_space p ⊔ modular_relation_submodule p, lam P = 0) →
      ∃ G, modular_expansion_condition G (complex_matrix_coefficient lam))
    {t : ZMod p} (ht : t ≠ 0) (hw : matrix_local_bound (valuation_transfer_product t) h_mem_248 h_loc_8077) (hO : h_mem_248 0 = 1) (hq : h_loc_8077 0 = q)
    (f : Module.Dual ℚ (bivariate_coefficient_ring p)) :
    HasSum (fun i => combined_sequence_term h_mem_248 h_loc_8077 i *
        (f (Submodule.Quotient.mk (modular_matrix_relation (valuation_transfer_product t) i)) : ℝ))
      (-(f (Submodule.Quotient.mk (residue_matrix_coefficients q (valuation_transfer_product t))) : ℝ)) := by
  classical
  obtain ⟨lam, h_loc_20150⟩ : ∃ lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ,
      ∀ P, lam P = f (Submodule.Quotient.mk P) :=
    ⟨f ∘ₗ (matrix_relation_space p ⊔ modular_relation_submodule p).mkQ, fun _ => rfl⟩
  have homogeneous_pred : ∀ P ∈ matrix_relation_space p ⊔ modular_relation_submodule p, lam P = 0 := fun P hP => by
    rw [h_loc_20150, (Submodule.Quotient.mk_eq_zero (matrix_relation_space p ⊔ modular_relation_submodule p)).mpr hP, map_zero]
  obtain ⟨G, hG⟩ := h_loc_16134 lam homogeneous_pred
  have hrel := hw G _ hG
  let a : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) → ℝ := fun mem_span_variables_of_constant_coeff_zero =>
    residue_matrix_pair_weight h_mem_248 h_loc_8077 (valuation_transfer_product t) mem_span_variables_of_constant_coeff_zero.2 mem_span_variables_of_constant_coeff_zero.1 * (lam (Finsupp.single mem_span_variables_of_constant_coeff_zero 1) : ℝ)
  have ha : HasSum a 0 := by
    rw [← Complex.hasSum_ofReal]
    convert hrel using 1
    · funext mem_span_variables_of_constant_coeff_zero
      simp [a, complex_matrix_coefficient]
  have hb : HasSum (fun mem_span_variables_of_constant_coeff_zero : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if mem_span_variables_of_constant_coeff_zero.1 = 0 then a mem_span_variables_of_constant_coeff_zero else 0)
      (∑ X, a (0, X)) := by
    have hfin : HasSum (fun mem_span_variables_of_constant_coeff_zero : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if mem_span_variables_of_constant_coeff_zero.1 = 0 then a mem_span_variables_of_constant_coeff_zero else 0)
        (∑ mem_span_variables_of_constant_coeff_zero ∈ {0} ×ˢ (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
          if mem_span_variables_of_constant_coeff_zero.1 = 0 then a mem_span_variables_of_constant_coeff_zero else 0) := by
      refine hasSum_sum_of_ne_finset_zero fun mem_span_variables_of_constant_coeff_zero h_loc_7353 => ?_
      obtain ⟨m, X⟩ := mem_span_variables_of_constant_coeff_zero
      have hm : m ≠ 0 := by
        rintro rfl
        simp at h_loc_7353
      simp [hm]
    convert hfin using 1
    rw [Finset.sum_product, Finset.sum_singleton]
    simp
  have ha' : HasSum (fun mem_span_variables_of_constant_coeff_zero : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if mem_span_variables_of_constant_coeff_zero.1 = 0 then 0 else a mem_span_variables_of_constant_coeff_zero)
      (0 - ∑ X, a (0, X)) := by
    convert ha.sub hb using 1
    funext mem_span_variables_of_constant_coeff_zero
    split_ifs <;> simp
  let S : Set (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p)) := {q | matrix_residue_condition (valuation_transfer_product t) q.1 q.2}
  let e : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) :=
    fun q => (residue_index_3 q.1, q.2)
  have hinj : Function.Injective (e ∘ ((↑) : S → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p))) := by
    rintro ⟨⟨i, X⟩, hi⟩ ⟨⟨j, Y⟩, hj⟩ h
    simp only [Function.comp_apply, e, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have h3 := residue_mod_three_unique hp ht hi hj
    unfold residue_index_3 at h1
    have hij : i = j := by omega
    subst hij
    rfl
  have hrange : ∀ x ∉ Set.range (e ∘ ((↑) : S → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p))),
      (fun mem_span_variables_of_constant_coeff_zero : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if mem_span_variables_of_constant_coeff_zero.1 = 0 then 0 else a mem_span_variables_of_constant_coeff_zero) x = 0 := by
    rintro ⟨m, X⟩ hx
    dsimp only
    split_ifs with hm
    · rfl
    by_contra eva_108
    apply hx
    have dif_105 : X.det = (m : ZMod p) := by
      by_contra hd
      apply eva_108
      simp [a, lam_single_eq_zero_of_det_ne homogeneous_pred (Ne.symm hd)]
    have hw : zmod_two_by_two_matrix_pairing X (valuation_transfer_product t) = 0 ∨ ∃ k : ZMod p, X = k • valuation_transfer_product t := by
      by_contra hw
      rw [not_or] at hw
      apply eva_108
      simp only [a, residue_matrix_pair_weight, ite_eq_right hw.1, ite_eq_right hw.2]
      simp
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hsub : ∀ s < 3, residue_index_3 (3 * n + s) = n + 1 := fun s hs =>
      residue_index_eq_succ (by omega)
    by_cases h_loc_24386 : X = 0
    · refine ⟨⟨(3 * n + 2, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 2 (by norm_num), dif_105], Or.inr (Or.inr ⟨by omega, h_loc_24386⟩)⟩
      · simp only [Function.comp_apply, e, hsub 2 (by norm_num)]
    rcases hw with h_loc_23015 | hk
    · refine ⟨⟨(3 * n + 0, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 0 (by norm_num), dif_105], Or.inl ⟨by omega, h_loc_24386, h_loc_23015⟩⟩
      · simp only [Function.comp_apply, e, hsub 0 (by norm_num)]
    · refine ⟨⟨(3 * n + 1, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 1 (by norm_num), dif_105], Or.inr (Or.inl ⟨by omega, h_loc_24386, hk⟩)⟩
      · simp only [Function.comp_apply, e, hsub 1 (by norm_num)]
  have hc : HasSum (S.indicator ((fun mem_span_variables_of_constant_coeff_zero : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) =>
      if mem_span_variables_of_constant_coeff_zero.1 = 0 then 0 else a mem_span_variables_of_constant_coeff_zero) ∘ e)) (0 - ∑ X, a (0, X)) := by
    rw [← hasSum_subtype_iff_indicator]
    exact (hinj.hasSum_iff hrange).mpr ha'
  have hlo_133 := hc.prod_fiberwise fun i => hasSum_fintype _
  convert hlo_133 using 1
  · funext i
    rw [← h_loc_20150]
    simp only [modular_matrix_relation, map_sum, Rat.cast_sum, Finset.mul_sum, Finset.sum_filter, apply_ite lam,
      map_zero, apply_ite ((↑) : ℚ → ℝ), Rat.cast_zero, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [Set.indicator_apply, Function.comp_apply, S, e, Set.mem_ofPred_eq]
    split_ifs with hX hm
    · simp [residue_index_3] at hm
    · simp only [a]
      rw [residue_pair_weight_eq_sequence hp ht hX]
    · rfl
  · rw [← h_loc_20150, zero_sub, neg_inj]
    simp only [residue_matrix_coefficients, map_add, map_sum, Rat.cast_add, Rat.cast_sum, Finset.sum_filter,
      apply_ite lam, map_zero, apply_ite ((↑) : ℚ → ℝ), Rat.cast_zero, map_smul, smul_eq_mul,
      Rat.cast_mul]
    have h0 : (q : ℝ) * ((lam (Finsupp.single (0, 0) 1) : ℚ) : ℝ) =
        ∑ X : Matrix (Fin 2) (Fin 2) (ZMod p),
          if X = 0 then (q : ℝ) * ((lam (Finsupp.single (0, X) 1) : ℚ) : ℝ) else 0 := by
      simp
    rw [h0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [a]
    by_cases hd : X.det = 0
    · have hmul : (∃ k : ZMod p, X = k • valuation_transfer_product t) ↔ X = 0 := by
        constructor
        · rintro ⟨k, rfl⟩
          rw [eq_zero_of_det_smul_transfer ht hd, zero_smul]
        · intro h
          exact ⟨0, by rw [h, zero_smul]⟩
      simp only [residue_matrix_pair_weight, hmul, hd, true_and, hO, hq]
      split_ifs <;> ring
    · have hl : lam (Finsupp.single (0, X) 1) = 0 :=
        lam_single_eq_zero_of_det_ne homogeneous_pred (by rw [Nat.cast_zero]; exact Ne.symm hd)
      have hX : X ≠ 0 := by
        rintro rfl
        simp at hd
      simp [hl, hd, hX]

end Corollaries_1
