import P.ModelLiftingPrinciples_M15797
import P.TorusApproximationOfLinearMaps_M81413
import P.LaurentConditionOfNotMem_M61021
import P.LaurentConditionOfNormalizedGapBasis_M90030
import P.MajorantIterateMono_M86184
import P.NormalizedInverseMono_M69464

noncomputable section

open MvPolynomial w_arith.V.EffectiveForm_1
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition

open PolynomialRestriction_3 MonotoneIteration number_field_absolute_value_comparison_3

variable {g : ℕ}

private theorem map_aeval_int {A B σ : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (x : σ → A)
    (Q : MvPolynomial σ ℤ) : ρ (aeval x Q) = aeval (ρ ∘ x) Q :=
  MvPolynomial.comp_aeval_apply x ρ.toIntAlgHom Q

private theorem map_tensor_retraction {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (C : FixedPairDecomposition A g) {N : ℕ}
    (co : Fin N → ℕ × ℤ) : (C.map ρ).exists_embedding_tensor_retraction co = ρ ∘ C.exists_embedding_tensor_retraction co := rfl

private theorem seminorm_nat_cast_le_2 {A : Type} [CommRing A] (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (m : ℕ) :
    ν (m : A) ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    exact (map_add_le_add ν _ _).trans (by linarith)

private theorem effective_form_bound_mono {σ : Type} {k k' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 k P) (hk : k ≤ k') :
    Bounded_1 k' P :=
  ⟨h.1.trans hk, h.2.trans (Nat.pow_le_pow_right (by norm_num) hk)⟩

private theorem bounded_zero_1 {σ : Type} (k : ℕ) : Bounded_1 k (0 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp

private theorem witt_lift_map_id {A : Type} [CommRing A] (C : FixedPairDecomposition A g) : C.map (RingHom.id A) = C := by
  cases C
  simp only [FixedPairDecomposition.map, FixedPairDecomposition.mk.injEq, true_and]
  funext j
  ext n
  rfl

private theorem two_mul_dvd_small (hg : 0 < g) : 2 * g ∣ small g :=
  Nat.dvd_factorial (by omega) (by nlinarith [Nat.le_self_pow (show 4 ≠ 0 by norm_num) (4 * g + 2)])

private theorem quartic_genus_bound (hg : 0 < g) : (4 * g + 2) ^ 4 + 1 ≤ 10000 * g ^ 4 := by
  have : 4 * g + 2 ≤ 6 * g := by omega
  have h := Nat.pow_le_pow_left this 4
  rw [mul_pow] at h
  norm_num at h
  have := Nat.one_le_pow 4 g hg
  omega

private theorem logarithmic_index_bound (hg : 0 < g) : 20 * (g + (12 * (4 * g ^ 2 - 1) + 1) + 1) + 42 ≤ 10000 * g ^ 4 := by
  have h1 : g ≤ g ^ 2 := Nat.le_self_pow (by norm_num) g
  have h2 : g ^ 2 ≤ g ^ 4 := Nat.pow_le_pow_right hg (by norm_num)
  have h3 := Nat.one_le_pow 4 g hg
  omega

private theorem two_le_mul_genus_pow (hg : 0 < g) : 2 ≤ 10000 * g ^ 4 := by
  have := Nat.one_le_pow 4 g hg
  omega

private theorem power_product_le_geometric_bound (hg : 0 < g) :
    ((4 * g + 2) ^ 4 + 1) ^ (4 * g + 2) * ((4 * g + 2) ^ 4 + 1) ^ (4 * g + 3) ≤ geometric_bound_le_ack g := by
  have h3 := quartic_le_triple_iterate hg
  have hK : (4 * g + 2) ^ 4 + 1 ≤ ex^[3] g := by
    refine le_trans ?_ h3
    exact quartic_genus_bound hg
  have hE : 8 * g + 5 ≤ ex^[3] g := le_trans (by nlinarith [Nat.one_le_pow 4 g hg, Nat.le_self_pow (show 4 ≠ 0 by norm_num) g]) h3
  rw [← pow_add, show 4 * g + 2 + (4 * g + 3) = 8 * g + 5 by ring]
  refine (pow_le_iterate_succ_2 hK hE).trans (iterate_le_geometric_bound hg ?_)
  nlinarith [Nat.one_le_pow 4 g hg]

theorem polynomial_growth_property : uniformity_hypothesis_2 := by
  intro h_arg_13655 polynomial_compatibility_9 log_exp_condition compatibility_condition_11 auxiliary_condition_33 auxiliary_condition_4 g N S co hg hS h_arg_950 hrange
  obtain ⟨R, _, t, C, ht, h_loc_14091, hCS, hsurj, huniv, noe_100⟩ := auxiliary_condition_33 g N S co hg hS hrange
  set K := (4 * g + 2) ^ 4 with h_loc_10744
  set M := 12 * (4 * g ^ 2 - 1) + 1 with h_arg_5284
  set n₀ := 20 * (g + M + 1) with hn₀
  have hu : IsUnit (small g : R) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  set t₂ : R := ((small g / (2 * g) : ℕ) : R) * t with h_arg_10398
  have ht₂ : ((2 * g : ℕ) : R) * t₂ = 1 := by
    rw [h_arg_10398, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (two_mul_dvd_small hg), ht]
  let ι := (Fin (4 * g + 2) → Fin (K + 1)) × (Fin (4 * g + 3) → Fin (K + 1))
  let map_polynomial_family_comp : ι → Fin (4 * g + 2) → ℕ := fun i h => (i.1 h : ℕ)
  let mixed_anticommutator : ι → Fin (4 * g + 3) → ℕ := fun i h => (i.2 h : ℕ)
  have hd : ∀ i, ∃ d, C.integral_decomposition_condition t₂ (map_polynomial_family_comp i) (mixed_anticommutator i) d := fun i => exists_polynomial_system_parameter compatibility_condition_11 h_loc_14091 hg hu ht₂ _ _
  choose d h_lt_315 using hd
  obtain ⟨ν, h_loc_14326, h_arg_8108, hrep⟩ := polynomial_compatibility_9.1 R (Option (Fin N)) (fun o => o.elim t (C.exists_embedding_tensor_retraction co)) hsurj
  have exists_mvpolynomial_of_bivariate := quartic_le_triple_iterate hg
  have h_le_3953 : 3 ≤ n₀ := by omega
  have hn : 10000 * g ^ 4 ≤ ex^[n₀] g := exists_mvpolynomial_of_bivariate.trans (maj_100 h_le_3953 g)
  have hf : ∀ j ≤ M, has_normalized_inverse_data ν (ex^[n₀] g) (C.f j) := by
    intro j hj
    have h := noe_100 R (RingHom.id R) ν h_loc_14326 (h_arg_8108 none) (fun p => h_arg_8108 (some p)) j
    rw [witt_lift_map_id] at h
    exact ((log_exp_condition R ν h_loc_14326).2.1 _ _ h).1 _ (maj_100 (by omega) g)
  have h_loc_18716 : small g ≤ ex^[5] g := le_first_iterate_of_le_four g
  have h2 : 2 ≤ ex^[5] g := (two_le_mul_genus_pow hg).trans (exists_mvpolynomial_of_bivariate.trans (maj_100 (by norm_num) g))
  have h_le_616 : ν t₂ ≤ 2 ^ ex^[n₀] g := by
    have h1 : ν t₂ ≤ (small g / (2 * g) : ℕ) * 2 :=
      (map_mul_le_mul ν _ _).trans (mul_le_mul (seminorm_nat_cast_le_2 ν h_loc_14326 _) (h_arg_8108 none) (apply_nonneg _ _)
        (Nat.cast_nonneg _))
    have h3 : (small g / (2 * g)) * 2 ≤ ex^[n₀] g :=
      ((Nat.mul_le_mul_right 2 (Nat.div_le_self _ _)).trans
        (by rw [mul_comm]; exact mul_le_next_iterate_1 h2 h_loc_18716)).trans (maj_100 (by omega) g)
    refine h1.trans ?_
    exact_mod_cast (h3.trans (Nat.lt_two_pow_self).le)
  have hK : K ≤ ex^[n₀] g := (Nat.le_succ _).trans ((quartic_genus_bound hg).trans hn)
  have h_mem_1821 : ∀ i, ν (d i) ≤ 2 ^ ex^[n₀ + 40] g := fun i =>
    polynomial_system_of_laurent_conditions compatibility_condition_11 log_exp_condition hg (h_lt_315 i) (FinsuppSpan_2.laurent_condition_of_not_mem h_loc_14091 le_rfl)
      (FinsuppSpan_2.laurent_condition_of_not_mem h_loc_14091 (by omega)) (laurent_condition_of_normalized_gap_basis_1 h_loc_14091 (by omega) _) (laurent_condition_of_normalized_gap_basis_1 h_loc_14091 (by omega) _)
      (fun F₁ hF₁ => laurent_condition_of_first_relation compatibility_condition_11 h_loc_14091 hg ht₂ F₁ hF₁)
      (fun F₂ hF₂ y hy => second_relation_consequence compatibility_condition_11 h_loc_14091 hg hu _ _ F₂ hF₂ hy)
      ν h_loc_14326 n₀ hn hf h_le_616 (fun h => (Nat.le_of_lt_succ (i.1 h).2).trans hK)
      (fun h => (Nat.le_of_lt_succ (i.2 h).2).trans hK)
  set s := ex^[n₀ + 40] g with hs
  have hP : ∀ i, ∃ P, Bounded_1 (s + 1) P ∧ aeval (fun o : Option (Fin N) => o.elim t (C.exists_embedding_tensor_retraction co)) P = d i :=
    fun i => hrep (d i) s (h_mem_1821 i)
  choose P hPb h_loc_13041 using hP
  have hP₀ : ∀ i, ∃ P₀ : MvPolynomial (Fin N) ℤ, Bounded_1 ((s + 1) * (small g + 1)) P₀ ∧
      ∀ (A : Type) [CommRing A] (x : Fin N → A) (u : A), (small g : ℕ) * u = 1 →
        aeval x P₀ = (small g : A) ^ (s + 1) * aeval (fun o : Option (Fin N) => o.elim u x) (P i) :=
    fun i => polynomial_compatibility_9.2 (Fin N) (small g) (s + 1) (P i) (hPb i)
  choose P₀ h_arg_228 h_loc_6242 using hP₀
  have hsize : (s + 1) * (small g + 1) ≤ geometric_bound_le_ack g := by
    have det_eq_weight_two_minor : 2 ≤ s := h2.trans (maj_100 (by omega) g)
    have hss : small g ≤ s := h_loc_18716.trans (maj_100 (by omega) g)
    have hA : 2 * s ≤ ex^[n₀ + 41] g := mul_le_next_iterate_1 det_eq_weight_two_minor le_rfl
    have hB : (2 * s) * (2 * s) ≤ ex^[n₀ + 42] g := mul_le_next_iterate_1 hA hA
    have hC : (s + 1) * (small g + 1) ≤ (2 * s) * (2 * s) := Nat.mul_le_mul (by omega) (by omega)
    exact hC.trans (hB.trans (iterate_le_geometric_bound hg (logarithmic_index_bound hg)))
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hcard : Fintype.card ι ≤ geometric_bound_le_ack g := by
    simp only [ι, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact power_product_le_geometric_bound hg
  refine ⟨fun l => if h : (l : ℕ) < Fintype.card ι then P₀ (e.symm ⟨l, h⟩) else 0, fun l => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact effective_form_bound_mono (h_arg_228 _) hsize
    · exact bounded_zero_1 _
  intro R' _ D hu' h_loc_17076 h_exists_127 h_mem_2232 L _ _ ρ
  set D' := D.map ρ with hD'
  have h_loc_15962 : D'.theta_value_entry_nonvanishing := BaseChange.normalized_gap_basis_map ρ h_loc_17076
  have h_loc_12341 : D'.RelatedMatrixImages := BaseChange.related_matrix_images_map ρ h_exists_127
  have h_loc_3776 : (small g : L) ≠ 0 := by
    have := hu'.map ρ
    rw [map_natCast] at this
    exact this.ne_zero
  obtain ⟨ρ', h_loc_17569⟩ := huniv L D' h_loc_3776 h_loc_15962 h_loc_12341 (by rw [hD', ← h_mem_2232]; rfl)
  have h_loc_2571 : (small g : L) * ρ' t = 1 := by rw [← map_natCast ρ', ← map_mul, ht, map_one]
  have com_102 : ∀ i, ρ (aeval (D.exists_embedding_tensor_retraction co) (P₀ i)) = (small g : L) ^ (s + 1) * ρ' (d i) := by
    intro i
    rw [map_aeval_int, ← map_tensor_retraction, ← hD', ← h_loc_17569, map_tensor_retraction, ← map_aeval_int, h_loc_6242 i R (C.exists_embedding_tensor_retraction co) t ht,
      map_mul, map_pow, map_natCast, h_loc_13041]
  have hiff : ∀ i, ρ (aeval (D.exists_embedding_tensor_retraction co) (P₀ i)) ≠ 0 ↔ ρ' (d i) ≠ 0 := by
    intro i
    rw [com_102]
    exact ⟨fun h h' => h (by rw [h', mul_zero]), fun h => mul_ne_zero (pow_ne_zero _ h_loc_3776) h⟩
  have h_loc_16571 : ((2 * g : ℕ) : L) * ρ' t₂ = 1 := by rw [← map_natCast ρ', ← map_mul, ht₂, map_one]
  rw [auxiliary_condition_4 L g D' (ρ' t₂) hg h_loc_3776 h_loc_16571 h_loc_15962]
  have h_loc_12310 : IsUnit (small g : L) := isUnit_iff_ne_zero.2 h_loc_3776
  constructor
  · rintro ⟨l, hl⟩
    dsimp only at hl
    split_ifs at hl with h
    · set i := e.symm ⟨l, h⟩
      refine ⟨map_polynomial_family_comp i, mixed_anticommutator i, ρ' (d i), fun h' => (Nat.le_of_lt_succ (i.1 h').2),
        fun h' => (Nat.le_of_lt_succ (i.2 h').2), ?_, (hiff i).1 hl⟩
      rw [← h_loc_17569]
      exact normalized_gap_basis_relation compatibility_condition_11 h_loc_14091 hg hu ht₂ (h_lt_315 i) ρ'
    · exact absurd (by simp) hl
  · rintro ⟨b, b', d', hb, hb', hd', h_le_4058⟩
    let i : ι := (fun h => ⟨b h, Nat.lt_succ_of_le (hb h)⟩, fun h => ⟨b' h, Nat.lt_succ_of_le (hb' h)⟩)
    have pri_105 : map_polynomial_family_comp i = b := rfl
    have h_loc_8312 : mixed_anticommutator i = b' := rfl
    have is_unit_of_matrix_base_change : D'.integral_decomposition_condition (ρ' t₂) b b' (ρ' (d i)) := by
      rw [← h_loc_17569, ← pri_105, ← h_loc_8312]
      exact normalized_gap_basis_relation compatibility_condition_11 h_loc_14091 hg hu ht₂ (h_lt_315 i) ρ'
    have heq := polynomial_system_parameter_unique compatibility_condition_11 h_loc_15962 hg h_loc_12310 h_loc_16571 hd' is_unit_of_matrix_base_change
    refine ⟨⟨e i, (e i).2.trans_le hcard⟩, ?_⟩
    dsimp only
    simp only [(e i).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    rw [hiff i, ← heq]
    exact h_le_4058

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition
