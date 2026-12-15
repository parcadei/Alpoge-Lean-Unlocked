module
public import P.NumberFieldIntegralityCondition_M06731

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

def derivation_valuation_condition_1 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (D : Derivation L' K' K') (F : IntermediateField L' K') (t : K') :
    Prop :=
  ∀ y ∈ F, y ≠ 0 → t * (y⁻¹ * D y) ∈ O

def valuation_extension_condition_230 : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (δ l : ℕ), l.Prime →
    ∀ (F : IntermediateField L' K') (O : ValuationSubring K'),
    IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    HenselianLocalRing (O.comap (algebraMap F K')) → FiniteDimensional F K' →
    Module.finrank F K' ≤ δ → (l : K') ∈ O → (l : K')⁻¹ ∉ O →
    ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) → (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∀ x : K', x ≠ 0 →
      (l : K') ^ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) * (x⁻¹ * D x) ∈ O

def intermediate_field_valuation_bound_9 : Prop :=
  valuation_extension_condition_230 → scaled_log_deriv_mem_valuation_subring

def henselian_dvr_of_valuation_comap : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (δ l : ℕ), l.Prime →
    ∀ (F : IntermediateField L' K') (O : ValuationSubring K'),
    IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    HenselianLocalRing (O.comap (algebraMap F K')) → FiniteDimensional F K' →
    Module.finrank F K' ≤ δ → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    ∃ (N : Type) (_ : Field N) (_ : Algebra L' N) (_ : Algebra K' N)
      (_ : IsScalarTower L' K' N) (h_arg_13499 : ValuationSubring N) (local_ideal_condition : Derivation L' N N)
      (T : IntermediateField L' N) (k : ℕ) (M : ℕ → IntermediateField L' N),
      h_arg_13499.comap (algebraMap K' N) = O ∧
      (∀ z : K', local_ideal_condition (algebraMap K' N z) = algebraMap K' N (D z)) ∧
      F.map (IsScalarTower.toAlgHom L' K' N) ≤ T ∧
      ¬ l ∣ IntermediateField.relfinrank (F.map (IsScalarTower.toAlgHom L' K' N)) T ∧
      M 0 = T ∧
      (∀ i < k, M i ≤ M (i + 1) ∧ IntermediateField.relfinrank (M i) (M (i + 1)) = l) ∧
      M k = ⊤ ∧ k ≤ padicValNat l δ.factorial ∧
      (∀ E : IntermediateField L' N, F.map (IsScalarTower.toAlgHom L' K' N) ≤ E →
        ∀ y ∈ E, local_ideal_condition y ∈ E) ∧
      ∀ E : IntermediateField L' N, F.map (IsScalarTower.toAlgHom L' K' N) ≤ E →
        IsDiscreteValuationRing (h_arg_13499.comap (algebraMap E N)) ∧
          HenselianLocalRing (h_arg_13499.comap (algebraMap E N))

def intermediate_valuation_hypothesis_2 : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    derivation_valuation_condition_1 O D F ((l : K) ^ c) → derivation_valuation_condition_1 O D M ((l : K) ^ c)

def valued_field_compatibility_1 : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → IntermediateField.relfinrank F M = l →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    derivation_valuation_condition_1 O D F ((l : K) ^ c) → derivation_valuation_condition_1 O D M ((l : K) ^ (c + 1))

def intermediate_valuation_condition_44 : Prop :=
  intermediate_field_valuation_bound_9 → henselian_dvr_of_valuation_comap →
    intermediate_valuation_hypothesis_2 → valued_field_compatibility_1 → scaled_log_deriv_mem_valuation_subring

private theorem intermediate_valuation_of_compatibility
    (hT : henselian_dvr_of_valuation_comap) (hm : intermediate_valuation_hypothesis_2)
    (hw : valued_field_compatibility_1) : valuation_extension_condition_230 := by
  intro L' K' _ _ _ _ δ l hl F O h_loc_6526 h_arg_7099 hfin hδ h_loc_23345 h_arg_10835 D hDF exh_100 x hx
  obtain ⟨N, _, _, _, _, h_arg_13499, local_ideal_condition, T, k, M, h_loc_1051, hDN, h_le_5388, h_arg_8478, first_period_eq, h_arg_7044, hMk, hk, hDE, hE⟩ :=
    hT L' K' δ l hl F O h_loc_6526 h_arg_7099 hfin hδ D hDF
  have hmem : ∀ z : K', algebraMap K' N z ∈ h_arg_13499 ↔ z ∈ O := by
    intro z; rw [← h_loc_1051]; exact Iff.rfl
  have hcast : algebraMap K' N (l : K') = (l : N) := map_natCast _ _
  have h_ne_zero_180 : (l : N) ∈ h_arg_13499 := hcast ▸ (hmem _).2 h_loc_23345
  have h_loc_22456 : (l : N)⁻¹ ∉ h_arg_13499 := by
    rw [← hcast, ← map_inv₀, hmem]; exact h_arg_10835
  have hbase : derivation_valuation_condition_1 h_arg_13499 local_ideal_condition (F.map (IsScalarTower.toAlgHom L' K' N)) ((l : N) ^ 0) := by
    intro y hy hy0
    obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
    rw [IsScalarTower.toAlgHom_apply] at hy0 ⊢
    have h_loc_8439 : z ≠ 0 := by rintro rfl; exact hy0 (map_zero _)
    rw [pow_zero, one_mul, hDN, ← map_inv₀, ← map_mul, hmem]
    exact exh_100 z hz h_loc_8439
  have hF := hE _ le_rfl
  have h_loc_3113 := hm L' N l 0 hl _ T h_arg_13499 h_le_5388 hF.1 hF.2 h_arg_8478 h_ne_zero_180 h_loc_22456 local_ideal_condition (hDE _ le_rfl) (hDE T h_le_5388)
    hbase
  have hchain : ∀ i, i ≤ k → F.map (IsScalarTower.toAlgHom L' K' N) ≤ M i ∧
      derivation_valuation_condition_1 h_arg_13499 local_ideal_condition (M i) ((l : N) ^ i) := by
    intro i
    induction i with
    | zero => intro _; rw [first_period_eq]; exact ⟨h_le_5388, h_loc_3113⟩
    | succ i ih =>
      intro hi
      obtain ⟨hle, noe_100⟩ := ih (by omega)
      obtain ⟨h_loc_10984, hrank⟩ := h_arg_7044 i (by omega)
      have h_loc_12217 := hE _ hle
      exact ⟨hle.trans h_loc_10984, hw L' N l i hl (M i) (M (i + 1)) h_arg_13499 h_loc_10984 h_loc_12217.1 h_loc_12217.2 hrank h_ne_zero_180 h_loc_22456
        local_ideal_condition (hDE _ hle) (hDE _ (hle.trans h_loc_10984)) noe_100⟩
  have hx' : algebraMap K' N x ≠ 0 := (map_ne_zero _).2 hx
  have htop := (hchain k le_rfl).2 (algebraMap K' N x) (by rw [hMk]; trivial) hx'
  rw [hDN, ← map_inv₀, ← map_mul, ← hcast, ← map_pow, ← map_mul, hmem] at htop
  have h_le_274 : k ≤ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) := by
    split_ifs with h
    · have h0 : padicValNat l δ.factorial = 0 :=
        padicValNat.eq_zero_of_not_dvd fun hd => by
          have := (Nat.Prime.dvd_factorial hl).1 hd; omega
      omega
    · omega
  rw [← Nat.sub_add_cancel h_le_274, pow_add, mul_assoc]
  exact O.mul_mem _ _ (O.pow_mem h_loc_23345 _) htop

theorem intermediate_valuation_condition_holds_5 : intermediate_valuation_condition_44 :=
  fun h_loc_10644 hT hm hw => h_loc_10644 (intermediate_valuation_of_compatibility hT hm hw)

def valuation_restriction_condition_39 : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (h_arg_13499 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (h_arg_13499.comap (algebraMap F N)) →
    HenselianLocalRing (h_arg_13499.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E →
      IsDiscreteValuationRing (h_arg_13499.comap (algebraMap E N)) ∧
        HenselianLocalRing (h_arg_13499.comap (algebraMap E N))

def valuation_transfer_condition : Prop :=
  valuation_restriction_condition_39 → henselian_dvr_of_valuation_comap

def valued_field_extension_criterion : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (F : IntermediateField L' K')
    (O : ValuationSubring K'), IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    FiniteDimensional F K' → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra L' K₁) (_ : Algebra K' K₁)
      (_ : IsScalarTower L' K' K₁) (O₁ : ValuationSubring K₁) (D₁ : Derivation L' K₁ K₁)
      (F₁ : IntermediateField L' K₁),
      O₁.comap (algebraMap K' K₁) = O ∧
      (∀ z : K', D₁ (algebraMap K' K₁ z) = algebraMap K' K₁ (D z)) ∧
      IsDiscreteValuationRing (O₁.comap (algebraMap F₁ K₁)) ∧
      HenselianLocalRing (O₁.comap (algebraMap F₁ K₁)) ∧ FiniteDimensional F₁ K₁ ∧
      Module.finrank F₁ K₁ ≤ Module.finrank F K' ∧ (∀ y ∈ F₁, D₁ y ∈ F₁) ∧
      ∀ y ∈ F₁, y ≠ 0 → y⁻¹ * D₁ y ∈ O₁

def valuation_extension_condition_79 : Prop :=
  valued_field_extension_criterion → intermediate_field_valuation_bound_9

def valuation_integrality_condition_5 : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (h_arg_13499 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (h_arg_13499.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E → IsDiscreteValuationRing (h_arg_13499.comap (algebraMap E N))

def valuation_adjoin_condition_1 : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (h_arg_13499 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (h_arg_13499.comap (algebraMap F N)) →
    HenselianLocalRing (h_arg_13499.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E → HenselianLocalRing (h_arg_13499.comap (algebraMap E N))

theorem valuation_condition_of_extension (hD : valuation_integrality_condition_5)
    (hH : valuation_adjoin_condition_1) : valuation_restriction_condition_39 :=
  fun L' N _ _ _ _ F h_arg_13499 hfin h_loc_6526 h_arg_7099 E hE =>
    ⟨hD L' N F h_arg_13499 hfin h_loc_6526 E hE, hH L' N F h_arg_13499 hfin h_loc_6526 h_arg_7099 E hE⟩

def valuation_unique_of_henselian_comap : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω], Algebra.IsAlgebraic F Ω →
    ∀ W₁ W₂ : ValuationSubring Ω, HenselianLocalRing (W₁.comap (algebraMap F Ω)) →
      W₁.comap (algebraMap F Ω) = W₂.comap (algebraMap F Ω) → W₁ = W₂

def valuation_restriction_condition_9 : Prop :=
  valuation_unique_of_henselian_comap → valuation_adjoin_condition_1

def henselian_dvr_with_integral_log_deriv : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (F : IntermediateField L' K')
    (O : ValuationSubring K'), IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    FiniteDimensional F K' → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∃ (M : Type) (_ : Field M) (_ : Algebra L' M) (_ : Algebra K' M)
      (_ : IsScalarTower L' K' M) (uniform_realization_condition : ValuationSubring M) (E : IntermediateField L' M)
      (h_le_8336 : Derivation L' E E),
      uniform_realization_condition.comap (algebraMap K' M) = O ∧ F.map (IsScalarTower.toAlgHom L' K' M) ≤ E ∧
      (∀ (y : F) (hy : algebraMap K' M y ∈ E), ((h_le_8336 ⟨_, hy⟩ : E) : M) = algebraMap K' M (D y)) ∧
      IsDiscreteValuationRing (uniform_realization_condition.comap (algebraMap E M)) ∧
      HenselianLocalRing (uniform_realization_condition.comap (algebraMap E M)) ∧
      ∀ y : E, y ≠ 0 → ((y⁻¹ * h_le_8336 y : E) : M) ∈ uniform_realization_condition

def valuation_extension_condition_48 : Prop := henselian_dvr_with_integral_log_deriv → valued_field_extension_criterion

def incompatible_small_root_and_shift : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] (W₁ W₂ : ValuationSubring Ω),
    HenselianLocalRing (W₁.comap (algebraMap F Ω)) →
    W₁.comap (algebraMap F Ω) = W₂.comap (algebraMap F Ω) →
    ∀ (p : Polynomial F) (y : Ω), p.Monic → (∀ i, p.coeff i ∈ W₁.comap (algebraMap F Ω)) →
      Polynomial.aeval y p = 0 → W₁.valuation y < 1 → W₂.valuation (1 + y) < 1 → False

def intermediate_field_valuation_condition_59 : Prop :=
  incompatible_small_root_and_shift → valuation_unique_of_henselian_comap

end w_arith.AbelianHeights_1
