module
public import P.PrimeHeightGeTwoOfDimensionGap_M97562

@[expose] public section

namespace w_arith.AbelianHeights_1.dedekind_fiber

private lemma not_le_of_succ_gap {a b : WithBot ℕ∞} {d : ℕ} (ha : a + 1 = d)
    (hb : b + 2 ≤ d) : ¬ a ≤ b := by
  intro hab
  have h : (d : WithBot ℕ∞) ≤ b + 1 := by
    rw [← ha]
    gcongr
  induction b using WithBot.recBotCoe with
  | bot => simp at h
  | coe b =>
    induction b using ENat.recTopCoe with
    | top => norm_cast at hb
    | coe n =>
      rw [← WithBot.coe_ofNat, ← WithBot.coe_add] at hb
      have hb' : ((n + 2 : ℕ) : WithBot ℕ∞) ≤ d := by exact_mod_cast hb
      norm_cast at h hb'
      omega

theorem integral_polynomial_submodule_condition : two_le_height_of_integral_dimension_drop := by
  intro hA hK k S R _ _ _ _ _ _ _ _ I hinj hI hdim Q hQ hle
  obtain ⟨d, hdR, h_le_7797⟩ := hA k R
  have h_mem_842 : ringKrullDim S = d := (hK S R hinj inferInstance).symm.trans hdR
  by_contra hlt
  have h_ne_86 : Q ≠ ⊥ := by
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    intro h_ne_zero_368
    apply hx0
    apply hinj
    rw [map_zero, ← Ideal.mem_bot, ← h_ne_zero_368]
    exact hle (Ideal.mem_map_of_mem _ hxI)
  have h_loc_3705 : Q.height = 1 := by
    have h0 : Q.height ≠ 0 := fun h => h_ne_86 (Ideal.height_eq_zero_iff_eq_bot.mp h)
    have h2 : Q.height < 2 := not_le.mp hlt
    generalize Q.height = h at h0 h2 ⊢
    induction h using ENat.recTopCoe with
    | top => simp at h2
    | coe n =>
      norm_cast at h0 h2 ⊢
      omega
  have matrix_submodule_condition_23 := h_le_7797 Q hQ h_loc_3705
  set q := Q.comap (algebraMap S R)
  have hIq : I ≤ q := Ideal.map_le_iff_le_comap.mp hle
  have h_loc_16225 : ringKrullDim (S ⧸ q) = ringKrullDim (R ⧸ Q) :=
    (hK (S ⧸ q) (R ⧸ Q) Ideal.algebraMap_quotient_injective inferInstance).symm
  have h_le_4875 : ringKrullDim (S ⧸ q) ≤ ringKrullDim (S ⧸ I) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIq) (Ideal.Quotient.factor_surjective hIq)
  exact not_le_of_succ_gap matrix_submodule_condition_23 (h_mem_842 ▸ hdim) (h_loc_16225 ▸ h_le_4875)

end w_arith.AbelianHeights_1.dedekind_fiber
