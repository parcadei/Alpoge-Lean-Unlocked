module
public import P.ValuationEqOneOfUnit_M19932
public import P.PointValZero_M11430

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_condition_4
open AbcStatement_1 NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.weighted_order_bound
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem point_val_zero_2 {K F' : Type} [Field K] [Field F'] (z : FieldValuedPoint K F') :
    z.val 0 = 0 := by
  simp only [FieldValuedPoint.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

theorem height_transfer_of_sized_family (hG : Num_100 G) (h_mem_1980 : HeightTransfer_1.arithmetic_period_condition G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : analytic_frame_condition P m k u f) (log_height_le_of_size_bound : Sized_1 P T g₁ m k u f) {F : Type} [Field F] [NumberField F]
    (z : FieldValuedPoint P.K F) (hz : point_complexity_bound (G g₁) (P.x ∘ T) z) (w : FinitePlace F)
    (hN : ∀ N' : ℕ, 0 < N' → N' ≤ G g₁ → w (N' : F) = 1)
    (hD : ¬ AffineRatioCover.finite_place_point_condition_1 P (fun b => z.val (P.x b)) w) :
    ∃ I : Fin P.n → Fin t, P.der_117 (u ∘ I) ≠ 0 ∧ ∀ l, w (z.val (u (I l))) = 1 := by
  classical
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => w (z.val (P.x b))
  obtain ⟨j, hj0, hj1⟩ := point_height_bound_of_sized hG log_height_le_of_size_bound z hz w hD b hb
  by_contra hcon
  set U : Set (Fin t) := {l | w (z.val (u l)) = 1} with h_arg_1752
  have hU : ∀ I : Fin P.n → Fin t, (∀ l, I l ∈ U) → P.der_117 (u ∘ I) = 0 := by
    intro I hI
    by_contra blo_104
    exact hcon ⟨I, blo_104, hI⟩
  have hUc : Fintype.card U ≤ t := by
    exact (Fintype.card_le_of_injective (Subtype.val : U → Fin t) Subtype.val_injective).trans
      (Fintype.card_fin t).le
  have hcard := log_height_le_of_size_bound.card
  let a : Fin (P.M + 1) ⊕ Unit ⊕ U ⊕ U → P.K :=
    Sum.elim (fun i => P.x i / P.x b)
      (Sum.elim (fun _ => (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹)
        (Sum.elim (fun l => u l) fun l => (u l)⁻¹))
  let c : ↥Uᶜ → P.K := fun l => if w (z.val (u l)) < 1 then u l else (u l)⁻¹
  have hFa : (indexed_field_of_independent_coordinates P T hind).Inv_100 g₁ a := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ g₁
      simp only [Fintype.card_fin]
      omega
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      omega
    · rintro (i | _ | l | l)
      · exact log_height_le_of_size_bound.ratio i b
      · exact (log_height_le_of_size_bound.form j b).2
      · exact (log_height_le_of_size_bound.unit l).1
      · exact (log_height_le_of_size_bound.unit l).2
  have hFc : (indexed_field_of_independent_coordinates P T hind).Inv_100 g₁ c := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ g₁
      simp only [Fintype.card_fin]
      omega
    · have : Fintype.card ↥Uᶜ ≤ t := by
        exact (Fintype.card_le_of_injective (Subtype.val : ↥Uᶜ → Fin t) Subtype.val_injective).trans
          (Fintype.card_fin t).le
      omega
    · intro l
      change Alg_102 g₁ (P.x ∘ T) (if w (z.val (u l)) < 1 then u l else (u l)⁻¹)
      split_ifs
      · exact (log_height_le_of_size_bound.unit l).1
      · exact (log_height_le_of_size_bound.unit l).2
  have com_102 : ∀ O : ValuationSubring (AlgebraicClosure P.K),
      (∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O) → (∀ i, algebraMap P.K _ (a i) ∈ O) →
      ∃ k, 1 ≤ O.valuation (algebraMap P.K _ (c k)) := by
    intro O hQ ha
    let h_loc_21430 : ValuationSubring P.K := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have hmem : ∀ d : P.K, d ∈ h_loc_21430 ↔ algebraMap P.K _ d ∈ O := fun d => ValuationSubring.mem_comap
    have h_monic_37 : ∀ q : ℚ, (q : P.K) ∈ h_loc_21430 := fun q => by
      rw [hmem, map_ratCast]
      exact hQ q
    have hb₀ : ∀ i, P.x i / P.x b ∈ h_loc_21430 := fun i => (hmem _).2 (ha (Sum.inl i))
    have degree_budget : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ h_loc_21430 :=
      (hmem _).2 (ha (Sum.inr (Sum.inl ())))
    obtain ⟨l, h_le_8002, hlo_200, level_ne_one, exc_100⟩ := frame_valuation_estimate hF h_loc_21430 h_monic_37 b hb₀ j hj0 degree_budget U hU
    have key : ∀ d : P.K, d ≠ 0 → d ∈ h_loc_21430 → d⁻¹ ∈ h_loc_21430 → 1 ≤ O.valuation (algebraMap P.K _ d) := by
      intro d hd h1 h2
      rw [valuation_eq_one_of_unit_1 O ((map_ne_zero _).2 hd) ((hmem _).1 h1)
        (by rw [← map_inv₀ (algebraMap P.K _)]; exact (hmem _).1 h2)]
    refine ⟨⟨l, h_le_8002⟩, ?_⟩
    change 1 ≤ O.valuation (algebraMap P.K _ (if w (z.val (u l)) < 1 then u l else (u l)⁻¹))
    split_ifs
    · exact key _ hlo_200 level_ne_one exc_100
    · exact key _ (inv_ne_zero hlo_200) exc_100 (by rwa [inv_inv])
  have ha : ∀ i, w.1 (z.val (a i)) ≤ 1 := by
    rintro (i | _ | l | l)
    · change w (z.val (P.x i / P.x b)) ≤ 1
      by_cases hxb : P.x b = 0
      · simp [hxb, point_val_zero_2]
      · obtain ⟨hinv, -⟩ := val_inv_and_ne_zero z hG hz (log_height_le_of_size_bound.coord b).1 (log_height_le_of_size_bound.coord b).2 hxb
        rw [div_eq_mul_inv, specialization_mul_of_bounded_size z hG hz (log_height_le_of_size_bound.coord i).1 (log_height_le_of_size_bound.coord b).2, hinv,
          map_mul, map_inv₀, ← div_eq_mul_inv]
        exact div_le_one_of_le₀ (hb i) (apply_nonneg w _)
    · exact hj1
    · exact (show w (z.val (u l)) = 1 from l.2).le
    · have hlo_200 : u l ≠ 0 := by
        intro h
        have h1 : w (z.val (u l)) = 1 := l.2
        rw [h, point_val_zero_2, map_zero] at h1
        exact zero_ne_one h1
      change w (z.val (u l)⁻¹) ≤ 1
      rw [(val_inv_and_ne_zero z hG hz (log_height_le_of_size_bound.unit l).1 (log_height_le_of_size_bound.unit l).2 hlo_200).1, map_inv₀,
        show w (z.val (u l)) = 1 from l.2, inv_one]
  obtain ⟨N₀, hN₀, h_ne_zero_753, k, hk⟩ := h_mem_1980 (indexed_field_of_independent_coordinates P T hind) g₁ _ _ a c hFa hFc com_102 F z w.1 hz ha
  rw [finite_place_factor_eq_one, one_mul] at hk
  have h1 : 1 ≤ w (z.val (if w (z.val (u k)) < 1 then u k else (u k)⁻¹)) := by
    have hN1 : w.1 (N₀ : F) = 1 := hN N₀ h_ne_zero_753 hN₀
    rw [hN1] at hk
    exact hk
  have val_151 : w (z.val (u k)) ≠ 1 := k.2
  split_ifs at h1 with hlt
  · linarith
  · have hgt : 1 < w (z.val (u k)) := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm val_151)
    have matrix_comparison_of_local_data : u k ≠ 0 := by
      intro h
      rw [h, point_val_zero_2, map_zero] at hgt
      linarith
    rw [(val_inv_and_ne_zero z hG hz (log_height_le_of_size_bound.unit k).1 (log_height_le_of_size_bound.unit k).2 matrix_comparison_of_local_data).1, map_inv₀] at h1
    exact absurd h1 (not_le.2 (inv_lt_one_of_one_lt₀ hgt))

end w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_condition_4
