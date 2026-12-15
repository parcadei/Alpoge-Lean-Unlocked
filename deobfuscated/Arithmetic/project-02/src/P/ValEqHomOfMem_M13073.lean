module
public import P.ValuationEqOneOfUnit_M19932
public import P.PointValZero_M11430

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_condition_4
open AbcStatement_1 NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.weighted_order_bound

section Values
variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

private theorem val_eq_hom_of_mem {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [FieldValuedPoint.val, h]

private theorem point_val_mul {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  rw [val_eq_hom_of_mem z (z.A.mul_mem ha hc), val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hc, ← map_mul]
  rfl

private theorem point_val_pow_1 {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  rw [val_eq_hom_of_mem z (z.A.pow_mem ha n), val_eq_hom_of_mem z ha, ← map_pow]
  rfl

private theorem point_val_zero_1 : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z z.A.zero_mem]
  exact map_zero z.φ

end Values

private theorem absolute_value_bound_nonneg {F : Type} [Field F] (w : AbsoluteValue F ℝ) (S : ℕ) :
    0 ≤ etale_solution_of_coarsening w S := by
  unfold etale_solution_of_coarsening
  split_ifs <;> positivity

variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem height_transfer_of_analytic_frame (hG : Num_100 G) (h_mem_1980 : HeightTransfer_1.arithmetic_period_condition G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : analytic_frame_condition P m k u f) (log_height_le_of_size_bound : Sized_1 P T g₁ m k u f)
    {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint P.K F) (hz : point_complexity_bound (G g₁) (P.x ∘ T) z)
    (w : AbsoluteValue F ℝ) :
    ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t), P.der_117 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      ∀ i, ∃ N' : ℕ, 0 < N' ∧ N' ≤ G g₁ ∧
        w (N' : F) * w (z.val (f i)) ≤
          etale_solution_of_coarsening w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.der_117 (u ∘ I))) ^ m) := by
  classical
  have hgen : ∀ {c : P.K}, Alg_102 g₁ (P.x ∘ T) c → c ∈ z.A := fun hc =>
    mem_of_algebraic_size z hG hz hc
  obtain ⟨b, hb⟩ := Finite.exists_max (fun b' : Fin (P.M + 1) => w (z.val (P.x b')))
  have hxb := val_inv_and_ne_zero z hG hz (log_height_le_of_size_bound.coord b).1 (log_height_le_of_size_bound.coord b).2 (P.x_ne b)
  have h_lt_354 : 0 < w (z.val (P.x b)) := w.pos hxb.2
  let S := {I : Fin P.n → Fin t // P.der_117 (u ∘ I) ≠ 0}
  have : Nonempty S := by
    obtain ⟨I, hI⟩ := exists_nonzero_frame_jacobian hF
    exact ⟨⟨I, hI⟩⟩
  obtain ⟨⟨I, hI0⟩, hI⟩ := Finite.exists_max (fun I' : S => w (z.val (P.der_117 (u ∘ I'.1))))
  have blo_104 := val_inv_and_ne_zero z hG hz (log_height_le_of_size_bound.jac I I).1 (log_height_le_of_size_bound.jac I I).2.1 hI0
  have h_loc_7132 : 0 < w (z.val (P.der_117 (u ∘ I))) := w.pos blo_104.2
  refine ⟨b, I, hI0, hb, fun i => ?_⟩
  by_cases hfi : f i = 0
  · refine ⟨1, one_pos, le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 g₁), ?_⟩
    rw [hfi, point_val_zero_1, map_zero, mul_zero]
    exact mul_nonneg (absolute_value_bound_nonneg w _) (by positivity)
  have hf := val_inv_and_ne_zero z hG hz (log_height_le_of_size_bound.sec i).1 (log_height_le_of_size_bound.sec i).2 hfi
  have h_loc_15643 : 0 < w (z.val (f i)) := w.pos hf.2
  let E : FinitelyIndexedField := indexed_field_of_independent_coordinates P T hind
  let a : Fin (P.M + 1) ⊕ S → E.K :=
    Sum.elim (fun i' => P.x i' / P.x b) (fun I' => P.der_117 (u ∘ I'.1) / P.der_117 (u ∘ I))
  let c : Unit → E.K := fun _ => P.x b ^ k * P.der_117 (u ∘ I) ^ m / f i
  let : Fintype S := Fintype.ofFinite S
  have h_loc_14249 : Fintype.card S ≤ t ^ P.n := by
    refine (Fintype.card_le_of_injective (Subtype.val : S → (Fin P.n → Fin t))
      Subtype.val_injective).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hcard := log_height_le_of_size_bound.card
  have hτ : Fintype.card E.τ ≤ g₁ := by
    change Fintype.card (Fin P.n) ≤ g₁
    rw [Fintype.card_fin]
    omega
  have period_pairing_add_left_1 : E.Inv_100 g₁ a := by
    refine ⟨hτ, ?_, ?_⟩
    · rw [Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (i' | I')
      exacts [log_height_le_of_size_bound.ratio i' b, (log_height_le_of_size_bound.jac I I'.1).2.2]
  have hfc : E.Inv_100 g₁ c := by
    refine ⟨hτ, ?_, fun _ => log_height_le_of_size_bound.quot I b i⟩
    rw [Fintype.card_unit]
    omega
  have com_102 : ∀ O : ValuationSubring (AlgebraicClosure E.K),
      (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) → (∀ l, algebraMap E.K _ (a l) ∈ O) →
      ∃ l, 1 ≤ O.valuation (algebraMap E.K _ (c l)) := by
    intro O hQ ha
    let h_loc_21430 : ValuationSubring P.K := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have h_monic_37 : ∀ q : ℚ, (q : P.K) ∈ h_loc_21430 := fun q =>
      ValuationSubring.mem_comap.2 (by convert hQ q using 1; exact map_ratCast _ q)
    have hb₀ : ∀ i', P.x i' / P.x b ∈ h_loc_21430 := fun i' => ValuationSubring.mem_comap.2 (ha (Sum.inl i'))
    have hI₀ : ∀ I' : Fin P.n → Fin t, P.der_117 (u ∘ I') ≠ 0 →
        P.der_117 (u ∘ I') / P.der_117 (u ∘ I) ∈ h_loc_21430 := fun I' h =>
      ValuationSubring.mem_comap.2 (ha (Sum.inr ⟨I', h⟩))
    have hmem := ValuationSubring.mem_comap.1 (maximal_jacobian_comparison hF h_loc_21430 h_monic_37 b hb₀ I hI0 hI₀ i)
    refine ⟨(), one_le_valuation_of_inv_mem O ?_ ?_⟩
    · refine (map_ne_zero_iff _ (algebraMap P.K (AlgebraicClosure P.K)).injective).2 ?_
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ hI0)) hfi
    · change (algebraMap P.K (AlgebraicClosure P.K)
        (P.x b ^ k * P.der_117 (u ∘ I) ^ m / f i))⁻¹ ∈ O
      rw [← map_inv₀, inv_div]
      exact hmem
  have h_loc_5752 : ∀ l, w (z.val (a l)) ≤ 1 := by
    rintro (i' | ⟨I', hI'⟩)
    · change w (z.val (P.x i' / P.x b)) ≤ 1
      rw [div_eq_mul_inv, point_val_mul z (hgen (log_height_le_of_size_bound.coord i').1) (hgen (log_height_le_of_size_bound.coord b).2), hxb.1,
        map_mul, map_inv₀, ← div_eq_mul_inv]
      exact (div_le_one h_lt_354).2 (hb i')
    · change w (z.val (P.der_117 (u ∘ I') / P.der_117 (u ∘ I))) ≤ 1
      rw [div_eq_mul_inv, point_val_mul z (hgen (log_height_le_of_size_bound.jac I' I').1) (hgen (log_height_le_of_size_bound.jac I I).2.1), blo_104.1,
        map_mul, map_inv₀, ← div_eq_mul_inv]
      exact (div_le_one h_loc_7132).2 (hI ⟨I', hI'⟩)
  obtain ⟨N', hN'le, h_loc_17057, l, hN'⟩ := h_mem_1980 E g₁ _ Unit a c period_pairing_add_left_1 hfc com_102 F z w hz h_loc_5752
  refine ⟨N', h_loc_17057, hN'le, ?_⟩
  have hxA := hgen (log_height_le_of_size_bound.coord b).1
  have hme_112 := hgen (log_height_le_of_size_bound.jac I I).1
  have hN2 :
      w (N' : F) ≤ etale_solution_of_coarsening w (G g₁) * w (z.val (P.x b ^ k * P.der_117 (u ∘ I) ^ m / f i)) := hN'
  have hc : z.val (P.x b ^ k * P.der_117 (u ∘ I) ^ m / f i) =
      z.val (P.x b) ^ k * z.val (P.der_117 (u ∘ I)) ^ m * (z.val (f i))⁻¹ := by
    rw [div_eq_mul_inv, point_val_mul z (z.A.mul_mem (z.A.pow_mem hxA k) (z.A.pow_mem hme_112 m))
      (hgen (log_height_le_of_size_bound.sec i).2), point_val_mul z (z.A.pow_mem hxA k) (z.A.pow_mem hme_112 m),
      point_val_pow_1 z hxA, point_val_pow_1 z hme_112, hf.1]
  rw [hc, map_mul, map_mul, map_pow, map_pow, map_inv₀] at hN2
  calc w (N' : F) * w (z.val (f i))
      ≤ etale_solution_of_coarsening w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.der_117 (u ∘ I))) ^ m *
          (w (z.val (f i)))⁻¹) * w (z.val (f i)) := mul_le_mul_of_nonneg_right hN2 h_loc_15643.le
    _ = etale_solution_of_coarsening w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.der_117 (u ∘ I))) ^ m) := by
      field_simp

end w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_condition_4
