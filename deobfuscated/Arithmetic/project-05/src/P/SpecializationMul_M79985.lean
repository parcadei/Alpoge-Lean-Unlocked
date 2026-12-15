module
public import P.HeightTransferOfSizedFamily_M28449

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_condition_4
open AbcStatement_1 NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.weighted_order_bound

section Helpers
variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

private theorem val_apply_zero : z.val 0 = 0 := by
  simp only [FieldValuedPoint.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ

private theorem specialization_mul {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  simp only [FieldValuedPoint.val, z.A.mul_mem ha hc, ha, hc, dite_true]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem specialize_pow {a : K} (ha : a ∈ z.A) (e : ℕ) : z.val (a ^ e) = z.val a ^ e := by
  simp only [FieldValuedPoint.val, z.A.pow_mem ha e, ha, dite_true]
  exact map_pow z.φ ⟨a, ha⟩ e

end Helpers
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem height_transfer_of_prime_power_window (hG : Num_100 G) (h_mem_1980 : HeightTransfer_1.arithmetic_period_condition G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : analytic_frame_condition P m k u f) (log_height_le_of_size_bound : Sized_1 P T g₁ m k u f) {F : Type} [Field F] [NumberField F]
    (z : FieldValuedPoint P.K F) (hz : point_complexity_bound (G g₁) (P.x ∘ T) z) (w : FinitePlace F)
    (hN : ∀ N' : ℕ, 0 < N' → N' ≤ G g₁ → w (N' : F) = 1)
    (hD : ¬ AffineRatioCover.finite_place_point_condition_1 P (fun b => z.val (P.x b)) w) :
    ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t), P.der_117 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧ (∀ l, w (z.val (u (I l))) = 1) ∧
      ∀ i, w (z.val (f i)) ≤ w (z.val (P.x b)) ^ k * w (z.val (P.der_117 (u ∘ I))) ^ m := by
  classical
  have hA : ∀ c, Alg_102 g₁ (P.x ∘ T) c → c ∈ z.A := fun c hc => mem_of_algebraic_size z hG hz hc
  obtain ⟨b, -, hb'⟩ :=
    Finset.exists_max_image Finset.univ (fun b => w (z.val (P.x b))) Finset.univ_nonempty
  have hb : ∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b)) := fun b' => hb' b' (Finset.mem_univ _)
  obtain ⟨j, hj0, hj1⟩ := point_height_bound_of_sized hG log_height_le_of_size_bound z hz w hD b hb
  let U : Set (Fin t) := {l | w (z.val (u l)) = 1}
  obtain ⟨I₀, h_arg_12755, h_arg_1099⟩ := height_transfer_of_sized_family hG h_mem_1980 hind hF log_height_le_of_size_bound z hz w hN hD
  obtain ⟨I, hIS, h_loc_16466⟩ := Finset.exists_max_image
    (Finset.univ.filter fun I : Fin P.n → Fin t => (∀ l, I l ∈ U) ∧ P.der_117 (u ∘ I) ≠ 0)
    (fun I => w (z.val (P.der_117 (u ∘ I)))) ⟨I₀, by simpa [U, h_arg_12755] using h_arg_1099⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hIS h_loc_16466
  obtain ⟨h_loc_13483, hI0⟩ := hIS
  refine ⟨b, I, hI0, hb, h_loc_13483, fun i => ?_⟩
  by_cases hfi : f i = 0
  · rw [hfi, val_apply_zero, map_zero]
    positivity
  obtain ⟨h_arg_1591, h_ne_zero_1150⟩ := val_inv_and_ne_zero z hG hz (log_height_le_of_size_bound.coord b).1 (log_height_le_of_size_bound.coord b).2 (P.x_ne b)
  obtain ⟨hJi, h_loc_16021⟩ := val_inv_and_ne_zero z hG hz (log_height_le_of_size_bound.jac I I).1 (log_height_le_of_size_bound.jac I I).2.1 hI0
  have h_lt_540 : 0 < w (z.val (P.x b)) :=
    lt_of_le_of_ne (apply_nonneg w _) ((map_ne_zero w).2 h_ne_zero_1150).symm
  have h_le_8654 : 0 < w (z.val (P.der_117 (u ∘ I))) :=
    lt_of_le_of_ne (apply_nonneg w _) ((map_ne_zero w).2 h_loc_16021).symm
  let α := Fin (P.M + 1) ⊕ Unit ⊕ {I' : Fin P.n → Fin t // ∀ l, I' l ∈ U}
  let a : α → P.K := Sum.elim (fun i' => P.x i' / P.x b) (Sum.elim
    (fun _ => (aeval (fun i' => P.x i' / P.x b) (P.g j))⁻¹)
    fun I' => P.der_117 (u ∘ I'.1) / P.der_117 (u ∘ I))
  let c : Option {l : Fin t // l ∉ U} → P.K := fun o => o.elim
    (P.x b ^ k * P.der_117 (u ∘ I) ^ m / f i)
    fun l => if w (z.val (u l.1)) < 1 then u l.1 else (u l.1)⁻¹
  have hcard := log_height_le_of_size_bound.card
  have hτ : Fintype.card (indexed_field_of_independent_coordinates P T hind).τ ≤ g₁ := by
    change Fintype.card (Fin P.n) ≤ g₁
    rw [Fintype.card_fin]
    omega
  have hα : Fintype.card α ≤ g₁ := by
    have h2 : Fintype.card {I' : Fin P.n → Fin t // ∀ l, I' l ∈ U} ≤ t ^ P.n :=
      (Fintype.card_subtype_le _).trans (by simp)
    simp only [α, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  have hβ : Fintype.card (Option {l : Fin t // l ∉ U}) ≤ g₁ := by
    have h1 : Fintype.card {l : Fin t // l ∉ U} ≤ t :=
      (Fintype.card_subtype_le _).trans (Fintype.card_fin t).le
    rw [Fintype.card_option]
    omega
  have hsa : ∀ l, Alg_102 g₁ (P.x ∘ T) (a l) := by
    rintro (i' | _ | I')
    · exact log_height_le_of_size_bound.ratio i' b
    · exact (log_height_le_of_size_bound.form j b).2
    · exact (log_height_le_of_size_bound.jac I I'.1).2.2
  have aev_102 : ∀ o, Alg_102 g₁ (P.x ∘ T) (c o) := by
    rintro (_ | l)
    · exact log_height_le_of_size_bound.quot I b i
    · simp only [c, Option.elim]
      split_ifs
      · exact (log_height_le_of_size_bound.unit l.1).1
      · exact (log_height_le_of_size_bound.unit l.1).2
  have harnack_imaginary_part : ∀ l, w (z.val (a l)) ≤ 1 := by
    rintro (i' | _ | I')
    · change w (z.val (P.x i' / P.x b)) ≤ 1
      rw [div_eq_mul_inv, specialization_mul z (hA _ (log_height_le_of_size_bound.coord i').1) (hA _ (log_height_le_of_size_bound.coord b).2), h_arg_1591,
        map_mul, map_inv₀]
      exact mul_inv_le_one_of_le₀ (hb i') h_lt_540.le
    · exact hj1
    · change w (z.val (P.der_117 (u ∘ I'.1) / P.der_117 (u ∘ I))) ≤ 1
      by_cases h0 : P.der_117 (u ∘ I'.1) = 0
      · rw [h0, zero_div, val_apply_zero, map_zero]
        exact zero_le_one
      rw [div_eq_mul_inv, specialization_mul z (hA _ (log_height_le_of_size_bound.jac I'.1 I).1) (hA _ (log_height_le_of_size_bound.jac I I).2.1), hJi,
        map_mul, map_inv₀]
      exact mul_inv_le_one_of_le₀ (h_loc_16466 I'.1 ⟨I'.2, h0⟩) h_le_8654.le
  have com_102 : ∀ O : ValuationSubring (AlgebraicClosure P.K),
      (∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O) → (∀ l, algebraMap P.K _ (a l) ∈ O) →
      ∃ o, 1 ≤ O.valuation (algebraMap P.K _ (c o)) := by
    intro O hQ ha
    let h_loc_21430 := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have hm : ∀ y, y ∈ h_loc_21430 ↔ algebraMap P.K _ y ∈ O := fun y => ValuationSubring.mem_comap
    have h_monic_37 : ∀ q : ℚ, (q : P.K) ∈ h_loc_21430 := fun q => (hm _).2 (by rw [map_ratCast]; exact hQ q)
    have hb₀ : ∀ i', P.x i' / P.x b ∈ h_loc_21430 := fun i' => (hm _).2 (ha (Sum.inl i'))
    have degree_budget := (hm _).2 (ha (Sum.inr (Sum.inl ())))
    have hI₀ : ∀ I' : Fin P.n → Fin t, (∀ l, I' l ∈ U) → P.der_117 (u ∘ I') ≠ 0 →
        P.der_117 (u ∘ I') / P.der_117 (u ∘ I) ∈ h_loc_21430 := fun I' h _ =>
      (hm _).2 (ha (Sum.inr (Sum.inr ⟨I', h⟩)))
    rcases frame_valuation_bound hF h_loc_21430 h_monic_37 b hb₀ j hj0 degree_budget U I hI0 hI₀ i with
      h | ⟨l, h_le_8002, hlo_200, level_ne_one, exc_100⟩
    · refine ⟨none, one_le_valuation_of_inv_mem O ((map_ne_zero _).2 (div_ne_zero
        (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ hI0)) hfi)) ?_⟩
      change (algebraMap P.K _ (P.x b ^ k * P.der_117 (u ∘ I) ^ m / f i))⁻¹ ∈ O
      rw [← map_inv₀, inv_div]
      exact (hm _).1 h
    · refine ⟨some ⟨l, h_le_8002⟩, ?_⟩
      change 1 ≤ O.valuation (algebraMap P.K _ (if w (z.val (u l)) < 1 then u l else (u l)⁻¹))
      split_ifs
      · refine (valuation_eq_one_of_unit_1 O ((map_ne_zero _).2 hlo_200) ((hm _).1 level_ne_one) ?_).ge
        rw [← map_inv₀]
        exact (hm _).1 exc_100
      · refine (valuation_eq_one_of_unit_1 O ((map_ne_zero _).2 (inv_ne_zero hlo_200))
          ((hm _).1 exc_100) ?_).ge
        rw [← map_inv₀, inv_inv]
        exact (hm _).1 level_ne_one
  obtain ⟨N', h_arg_1497, h_loc_17238, o, ho⟩ :=
    h_mem_1980 (indexed_field_of_independent_coordinates P T hind) g₁ _ _ a c ⟨hτ, hα, hsa⟩ ⟨hτ, hβ, aev_102⟩ com_102 F z w.1 hz harnack_imaginary_part
  rw [finite_place_factor_eq_one, one_mul] at ho
  have h1 : 1 ≤ w (z.val (c o)) := (hN N' h_loc_17238 h_arg_1497).symm.le.trans ho
  rcases o with _ | l
  ·
    have hc : f i * (P.x b ^ k * P.der_117 (u ∘ I) ^ m / f i) =
        P.x b ^ k * P.der_117 (u ∘ I) ^ m := by
      field_simp
    have hxA := hA _ (log_height_le_of_size_bound.coord b).1
    have hme_112 := hA _ (log_height_le_of_size_bound.jac I I).1
    have wed_100 := congrArg (fun y => w (z.val y)) hc
    rw [specialization_mul z (hA _ (log_height_le_of_size_bound.sec i).1) (hA _ (log_height_le_of_size_bound.quot I b i)),
      specialization_mul z (z.A.pow_mem hxA k) (z.A.pow_mem hme_112 m), specialize_pow z hxA, specialize_pow z hme_112,
      map_mul, map_mul, map_pow, map_pow] at wed_100
    rw [← wed_100]
    exact le_mul_of_one_le_right (by positivity) h1
  · exfalso
    have hl : w (z.val (u l.1)) ≠ 1 := l.2
    change 1 ≤ w (z.val (if w (z.val (u l.1)) < 1 then u l.1 else (u l.1)⁻¹)) at h1
    split_ifs at h1 with hlt
    · linarith
    · have hgt : 1 < w (z.val (u l.1)) := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hl)
      have hlo_200 : u l.1 ≠ 0 := by
        intro h0
        rw [h0, val_apply_zero, map_zero] at hgt
        linarith
      rw [(val_inv_and_ne_zero z hG hz (log_height_le_of_size_bound.unit l.1).1 (log_height_le_of_size_bound.unit l.1).2 hlo_200).1, map_inv₀] at h1
      linarith [inv_lt_one_of_one_lt₀ hgt]

end w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_condition_4
