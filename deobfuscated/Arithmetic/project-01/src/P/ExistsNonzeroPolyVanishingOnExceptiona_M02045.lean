import P.BombieriLangHeightConjectureHolds_M88644
import P.ExistsNormalizedGenericPoint_M27318
import P.ExistsAevalCompatibleSpecialization_M60175

set_option autoImplicit false

noncomputable section
namespace ArithmeticPolynomial_2
open NumberFieldPolynomials_1 NumberFieldPolynomials_1.SchemeSetting_1 NumberField Height MvPolynomial Module w_arith.V w_arith.FieldPointFunctor
open w_arith.V.EffectiveForm_1 (Bounded_1 Exceptional_1 coordinate_minor bombieri_lang_height_conjecture_holds_1)

theorem card_bounded_integer_polynomials_le (m e : ℕ) : (finite_bounded_int_mv_polynomials (Fin m) e).toFinset.card ≤ (2 ^ (e + 2)) ^ (e + 1) ^ m := by
  classical
  let mon : (Fin m → Fin (e + 1)) → Fin m →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have h_monic_17 : ∀ H : MvPolynomial (Fin m) ℤ, Bounded_1 e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩, Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial (Fin m) ℤ, Bounded_1 e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e := fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin m → Fin (e + 1) =>
    Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H v => H.coeff (mon v)) (fun H hH => ?_) (fun H hH H' h_le_7456 h => ?_)).trans ?_
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun v => Finset.mem_Icc.2 ?_)
    have := hcoeff H (by simpa using hH) (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := h_monic_17 H (by simpa using hH) a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := h_monic_17 H' (by simpa using h_le_7456) a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']
  · rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    refine Nat.pow_le_pow_left (Int.toNat_le.2 ?_) _
    have : (0 : ℤ) < 2 ^ e := by positivity
    push_cast
    rw [pow_add]
    linarith

theorem exists_nonzero_poly_vanishing_on_exceptional (m e : ℕ) : ∃ H : MvPolynomial (Fin m) ℤ, H ≠ 0 ∧
    H.totalDegree ≤ (2 ^ (e + 2)) ^ (e + 1) ^ m * e ∧
    ∀ (F : Type) [Field F] (x : Fin m → F), Exceptional_1 e x → aeval x H = 0 := by
  classical
  refine ⟨∏ H ∈ (finite_bounded_int_mv_polynomials (Fin m) e).toFinset.erase 0, H,
    Finset.prod_ne_zero_iff.2 fun H hH => Finset.ne_of_mem_erase hH, ?_, ?_⟩
  · refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ e fun H hH =>
      ((Set.Finite.mem_toFinset _).1 (Finset.mem_of_mem_erase hH)).1).trans ?_)
    exact Nat.mul_le_mul_right _ (Finset.card_erase_le.trans (card_bounded_integer_polynomials_le m e))
  · rintro F _ x ⟨H, h0, hb, hx⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h0, (Set.Finite.mem_toFinset _).2 hb⟩) hx

theorem normalized_generic_point_bounded (m : ℕ) (j : Fin (m + 3)) : Bounded_1 1 (exi_109 m j) := by
  obtain ⟨-, h0, hX, hC, -⟩ := bombieri_lang_height_conjecture_holds_1 (Fin m ⊕ Empty) Empty 1 1 0 0
  induction j using fin_cases_endpoints with
  | h0 => exact h0
  | h1 => exact h0
  | h2 => exact hC 1 (by norm_num)
  | h k => exact hX _

theorem number_field_bound_of_card {E : ℕ → ℕ} (hQ : polynomial_log_height_bound E) {m g : ℕ} (hm : 1 ≤ m) (hg₀ : g = m * (m + 4)) :
    bounded_arithmetic_system m ((2 ^ (E g + 2)) ^ (E g + 1) ^ m * E g) (E g) := by
  have hcard : Fintype.card (Fin m ⊕ Empty) + Fintype.card (Fin m × Fin (m + 3)) ≤ g := by
    rw [hg₀, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_empty]
    exact le_of_eq (by ring)
  have hg : 2 * m ≤ g := by nlinarith
  have hb : ∀ q : Fin m × Fin (m + 3), Bounded_1 g (exi_109 m (exists_embedding_transcendental_image q.1) - exi_109 m q.2) := fun q => by
    rw [sub_eq_add_neg]
    exact (bombieri_lang_height_conjecture_holds_1 _ Empty 2 g _ 0).1 (by omega) ((bombieri_lang_height_conjecture_holds_1 _ Empty 1 1 _ _).2.2.2.2.2.1 (normalized_generic_point_bounded m _)
      ((bombieri_lang_height_conjecture_holds_1 _ Empty 1 1 _ 0).2.2.2.2.1 (normalized_generic_point_bounded m _)))
  have hb1 : Bounded_1 g (1 : MvPolynomial (Fin m ⊕ Empty) ℤ) :=
    (bombieri_lang_height_conjecture_holds_1 _ Empty 1 g _ 0).1 (by omega) (normalized_generic_point_bounded m 2)
  obtain ⟨H, h_ne_zero_173, hd, hH⟩ := exists_nonzero_poly_vanishing_on_exceptional m (E g)
  refine ⟨H, h_ne_zero_173, hd, fun F _ _ z z0 map_zeta_ratio_inv_action determinant_product_equations_of_fintype hz a b ha hb' => ?_⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ j, aeval (Sum.elim (fun k => z (exists_embedding_transcendental_image k)) fun e : Empty => e.elim) (exi_109 m j) = z j := fun j => by
    induction j using fin_cases_endpoints with
    | h0 => rw [z0, weight_zero_of_lifted_basis, map_zero]
    | h1 => rw [map_zeta_ratio_inv_action, generic_point_one_eq_zero, map_zero]
    | h2 => rw [determinant_product_equations_of_fintype, generic_point_two_eq_one, map_one]
    | h k => rw [generic_point_embedding_eq_variable, aeval_X, Sum.elim_inl]
  have hQ' := hQ g (Fin m) Empty (Fin m × Fin (m + 3)) (fun e => e.elim)
    (fun q => exi_109 m (exists_embedding_transcendental_image q.1) - exi_109 m q.2) (fun _ => 1) hcard (fun e => e.elim) (fun q => ⟨hb q, hb1⟩)
    F (Sum.elim (fun k => z (exists_embedding_transcendental_image k)) fun e => e.elim)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim) (fun q => z (exists_embedding_transcendental_image q.1) - z q.2) (NumberFieldPolynomials_1.SchemeSetting_1.finsum_over_fiber_eq_base_add_ite F)
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun q => by simp [exists_ad_nilpotent_eigenvector_of_row_pairings])
    (fun s q => by simp [NumberFieldPolynomials_1.SchemeSetting_1.finsum_over_fiber_eq_base_add_ite, Fintype.sum_sum_type, normalized_point_eq_indicator, apply_ite (aeval _)])
  have h_loc_2793 := fun v => coordinate_minor_eq_inverse_product (fun q => z (exists_embedding_transcendental_image q.1) - z q.2) (a v) fun k => (ha v k).1
  have h_loc_13515 := fun w => coordinate_minor_eq_inverse_product (fun q => z (exists_embedding_transcendental_image q.1) - z q.2) (b w) fun k => (hb' w k).1
  have h := hQ'.resolve_left (fun h => hz (hH F _ h)) (fun v k => (k, a v k)) (fun w k => (k, b w k))
    (fun v => by rw [h_loc_2793]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (ha v k).2))
    (fun w => by rw [h_loc_13515]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (hb' w k).2))
  simp only [adelic_height, h_loc_2793, h_loc_13515, Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero] at h
  have hε : 1 / ((g : ℝ) + 1) ≤ 1 / (2 * m + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hg)
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add
    (mul_le_mul_of_nonneg_right hε (Finset.sum_nonneg fun k _ => zero_le_logHeight₁ _)) le_rfl))
  rw [local_place_height]
  congr!

end ArithmeticPolynomial_2
