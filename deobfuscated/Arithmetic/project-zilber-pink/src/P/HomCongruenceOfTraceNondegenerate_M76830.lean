module
public import P.FiniteEvaluationBound_M75134
public import P.PermutationFamilyExists_M67856

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open dedekind_bound_1

@[reducible] def Val.signed_function_value (lo k : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Fin k, fun j => lo + j, fun _ => φ⟩
@[reducible] def Val.pol_100 (V V' : Val) : Val := ⟨V.a + V'.a, V.WeightedColumnData ⊕ V'.WeightedColumnData, Sum.elim V.var V'.var,
  Sum.elim (fun t v => V.φ t fun k => v (k.castAdd _)) fun t v => V'.φ t fun k => v (k.natAdd _)⟩
section
variable {V V' V'' : Val} {D D' lo lo' hi hi' k j a : ℕ} {φ : (Fin a → F) → SignType × ℤ}
lemma Val.signed_function_base_change_on_range (h1 : lo ≤ j) (h2 : j < lo + k) : (Val.signed_function_value lo k φ).BaseChangeCompatibility j φ := by
  exact ⟨⟨j - lo, by omega⟩, Function.Embedding.refl _, show lo + (j - lo) = j by omega, fun v => rfl⟩
lemma Val.signed_function_satisfies_affine_relations (h : ∀ v, |(φ v).2| ≤ D) (h1 : lo' ≤ lo) (h2 : lo + k ≤ hi) : (Val.signed_function_value lo k φ).AffineRelationSystem D lo' hi := by
  intro (t : Fin k)
  exact ⟨show lo' ≤ lo + (t : ℕ) by omega, show lo + (t : ℕ) < hi by omega, h⟩
lemma Val.le_filtration_sum_left : V.Le (V.pol_100 V') := by
  intro t
  exact ⟨.inl t, Fin.castAddEmb _, rfl, fun v => rfl⟩
lemma Val.right_le_filtration_sum : V'.Le (V.pol_100 V') := by
  intro t
  exact ⟨.inr t, Fin.natAddEmb _, rfl, fun v => rfl⟩
lemma Val.BaseChangeCompatibility.mono {κ : Type} {ψ : (κ → F) → SignType × ℤ} (h : V.BaseChangeCompatibility j ψ) (h' : V.Le V') : V'.BaseChangeCompatibility j ψ := by
  obtain ⟨t, e, h1, h2⟩ := h
  obtain ⟨t', e', h_loc_21736, h2'⟩ := h' t
  exact ⟨t', e.trans e', h_loc_21736 ▸ h1, fun v => by rw [h2', h2]; rfl⟩
lemma Val.AffineRelationSystem.pol_100 (h : V.AffineRelationSystem D lo hi) (h' : V'.AffineRelationSystem D lo hi) : (V.pol_100 V').AffineRelationSystem D lo hi := by
  rintro (t | t)
  · obtain ⟨a, b, c⟩ := h t
    exact ⟨a, b, fun v => c _⟩
  · obtain ⟨a, b, c⟩ := h' t
    exact ⟨a, b, fun v => c _⟩
lemma Val.AffineRelationSystem.mono (h : V.AffineRelationSystem D lo hi) (h0 : D ≤ D') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : V.AffineRelationSystem D' lo' hi' := by
  intro t
  obtain ⟨a, b, c⟩ := h t
  exact ⟨by omega, by omega, fun v => (c v).trans (by exact_mod_cast h0)⟩
lemma card_padic_presentation : card (@padic_presentation_condition V) = 6561 + card V.WeightedColumnData * (4 * 4 ^ V.a) := by
  simp [Fintype.card_sum, Fintype.card_prod]
  rfl
end

def finite_support_parameters (K C C' l : ℕ) : MonomialParameters := ⟨C * 2 ^ l / K, K * C * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * eta_100 (2 ^ l)⟩

def IterateUpperBound (a e K n₀ : ℕ) : Prop := ∀ (integral_family_condition_2 : Val) (D₁ i₀ l I C C' n M γ analytic_growth_bound_of_local_estimates : ℕ), integral_family_condition_2.AffineRelationSystem D₁ 0 i₀ → 1 ≤ I →
  integral_family_condition_2.a + 3 ≤ 2 ^ I → 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l →
  K * (C + C') * n ≤ D₁ → 1 ≤ γ → γ ≤ 2 ^ I → a * I + 1 ≤ M → card (@padic_presentation_condition integral_family_condition_2) + a * I < 2 ^ analytic_growth_bound_of_local_estimates →
  ∃ (V : Val) (E : (MinimalPole (a * I + 1) M γ analytic_growth_bound_of_local_estimates l (integral_family_condition_2.a + a + 1) ⊕ residue_family_1 (a * I + 1) M × modular_matrix_space l → F) → DifferentialHeightData),
    V.AffineRelationSystem D₁ 0 (i₀ + e * I) ∧ V.a = integral_family_condition_2.a + K * n ∧ card V.WeightedColumnData ≤ card integral_family_condition_2.WeightedColumnData + 2 * (e * I) ∧ E 0 = 1 ∧
    (∀ x, isi_100 D₁ (E x) ≤ 2 ^ ((a * I + 2) * 2 ^ M * γ * ((integral_family_condition_2.a + a + 1) * 2 ^ l + 2 * (K * 2 ^ l * eta_100 (2 ^ l)))) ∧
      LieSupportProjector 0 (i₀ + e * I) (E x)) ∧
    (∀ q, 2 ^ (a * I + 1) * γ ≤ 2 ^ l → card (@padic_presentation_condition integral_family_condition_2) + a * I + analytic_growth_bound_of_local_estimates ≤ q → integral_family_condition_2.a + a + 1000 ≤ q → l ≤ q →
      @joint_weight_filtration V _ ((a * I + 2) * 2 ^ M * γ * (K * 2 ^ l * eta_100 (2 ^ l) * q ^ 50)) E) ∧
    ∀ (T' T y n₁ σ₁ : ℕ) (ε : modular_matrix_space T' × modular_matrix_space l ≃+ modular_matrix_space T) (Pl : Type) [Fintype Pl] (P : IndexedFrame) (linear_independence_field_intersection : Bool → ℕ),
      1 ≤ y → card Pl ≤ y → n₁ = (integral_family_condition_2.a + 3) ^ 2 * y * 2 ^ T' → (integral_family_condition_2.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
      2 ^ (a * I) * σ₁ ≤ n₁ → D₁ ≤ P.DifferentialGeneratingSystem.D → P.i₀ = i₀ → P.DifferentialGeneratingSystem.Flat i₀ (i₀ + e * I) P.h →
      P.c + P.Q * (2 ^ (a * I) * n₁) * (4 * (K * 2 ^ l * eta_100 (2 ^ l)) + 3) + P.DifferentialGeneratingSystem.s ≤ P.h →
      (finite_support_parameters K C C' l).AuxiliarySizeBounds P.h (P.Q * (2 ^ (a * I) * n₁)) P.σ →
      2 * (a * (I + 2) * n₁ + γ * (card Pl * 2 ^ T')) ≤ linear_independence_field_intersection false * (2 ^ M * γ) →
      16 * a * 2 ^ (a * I) * n₁ ≤ linear_independence_field_intersection true * 2 ^ M →
      ∀ f : (modular_matrix_space T → Pl → F) → DifferentialHeightData, @has_prescribed_valuation_exponents integral_family_condition_2 _ _ y f →
        finite_lattice_configuration P (e * I) σ₁ (2 ^ (a * I) * n₁) (a * n₁) (2 ^ I)
          (10 ^ 5 + 4 * 2 ^ (a * I + 1) * γ + analytic_growth_bound_of_local_estimates + (integral_family_condition_2.a + a + 1) * (l + (a * I + 1))) (2 ^ M) linear_independence_field_intersection E
          fun x : Pl × modular_matrix_space T' → BoundedLatticePairs l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma one_le_ratio_multiplier (w : ℕ) : 1 ≤ eta_100 w := by
  unfold eta_100; exact Nat.one_le_pow _ _ (Nat.succ_pos _)

private def FiniteIndexData_1 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld K n₀ : ℕ) : Prop :=
  ∀ D l C C' n : ℕ, 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l → K * (C + C') * n ≤ D →
    ∃ (a₁ a₂ : ℕ) (φ₁ : (Fin a₁ → F) → SignType × ℤ) (φ₂ : (Fin a₂ → F) → SignType × ℤ), a₁ + a₂ ≤ K * n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.BaseChangeCompatibility j φ₁ → V.BaseChangeCompatibility j φ₂ →
        @valuation_support_condition V D j (finite_support_parameters K C C' l) l (K * 2 ^ l * eta_100 (2 ^ l)) ∧
          @permutation_bound_condition V D j (finite_support_parameters K C C' l) l (K * 2 ^ l * eta_100 (2 ^ l)) _ _ _ _ _ fl β ld

private lemma absorb_additive_degree_error {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  have : C + C' + b ≤ K * (C + C') := by nlinarith
  exact (Nat.mul_le_mul_right n this).trans hD

private lemma absorb_additive_constant {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C := by
  have h1 : C + b ≤ (1 + b) * C := by nlinarith
  calc c * (C + b) ≤ c * ((1 + b) * C) := Nat.mul_le_mul_left _ h1
    _ = c * (1 + b) * C := by ring
    _ ≤ K * C := Nat.mul_le_mul_right _ hK

private lemma paired_coordinate_scale_bound {paired_coordinate_map_1 β K C C' n l D j : ℕ} {φ} (h : sign_labeling_condition 4 paired_coordinate_map_1 C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (paired_coordinate_map_1 + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.BaseChangeCompatibility j φ) :
    @valuation_support_condition V D j (finite_support_parameters K C C' l) l (K * 2 ^ l * eta_100 (2 ^ l)) := by
  have h_loc_3717 : 48 ≤ K := by omega
  have hq := h.2 V D j (2 ^ l) 4 hV (absorb_additive_degree_error hC (by omega) hD) hl (by nlinarith) le_rfl
  have hlg := one_le_ratio_multiplier (2 ^ l)
  refine valuation_support_condition.mono (valuation_support_of_admissible_index hq) ?_ ?_ ?_ ?_ ?_
  · have : 1000 * (paired_coordinate_map_1 * 2 ^ l * eta_100 (2 ^ l) + 2 ^ l) ≤ 1000 * (paired_coordinate_map_1 + 1) * 2 ^ l * eta_100 (2 ^ l) := by
      have : 2 ^ l ≤ 2 ^ l * eta_100 (2 ^ l) := Nat.le_mul_of_pos_right _ hlg
      nlinarith
    exact this.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))
  · exact Nat.div_le_div_left (by omega) (by norm_num)
  · show (C + β) * 4 * 2 ^ l ≤ K * C * 2 ^ l
    exact Nat.mul_le_mul_right _ (by have := absorb_additive_constant (c := 4) (K := K) (b := β) hC (by omega); linarith)
  · exact Nat.div_le_div_left (by omega) (by norm_num)
  · show paired_coordinate_map_1 * 2 ^ l * eta_100 (2 ^ l) ≤ K * 2 ^ l * eta_100 (2 ^ l)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private lemma modular_family_scale_bound {k d β ld bounded_linear_family b K C C' n l D j : ℕ} {g : Fin d → modular_matrix_space k} {φ}
    (h : bounded_sign_weight_condition g β ld bounded_linear_family C C' b n φ) (hC : 1 ≤ C) (h0 : 0 < bounded_linear_family) (h1 : bounded_linear_family ≤ K) (h2 : 1 + b ≤ K) (hl : n ∣ 2 ^ l)
    (hn : K * n ≤ 2 ^ l) (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.BaseChangeCompatibility j φ) :
    @permutation_bound_condition V D j (finite_support_parameters K C C' l) l (K * 2 ^ l * eta_100 (2 ^ l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have hr := h.2 V D j l hV (absorb_additive_degree_error hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)
  refine permutation_bound_condition.mono hr ?_ ?_ ?_ ?_ ?_
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  · exact Nat.div_le_div_left h1 h0
  · show (C + b) * 2 ^ l ≤ K * C * 2 ^ l
    exact Nat.mul_le_mul_right _ (by simpa using absorb_additive_constant (c := 1) hC (by simpa using h2))
  · exact Nat.div_le_div_left h1 h0
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)

private lemma exists_factorization_of_labels (h₁ : modular_submodule_condition) {k d β ld galois_valuation_estimate b bounded_linear_family : ℕ} {g : Fin d → modular_matrix_space k} (h0 : 0 < bounded_linear_family)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → bounded_linear_family * (C + b) ≤ C' → galois_valuation_estimate * (C + C') ^ 3 ≤ n → ∃ φ, bounded_sign_weight_condition g β ld bounded_linear_family C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ FiniteIndexData_1 (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨quadratic_forms_eq_sum_embeddings, h_arg_2247, paired_coordinate_map_1, h_le_7507, hq⟩ := exists_sign_labeling h₁ 4
  obtain ⟨K, hK1, hK2, h_loc_1336, polynomial_extension⟩ : ∃ K, 160 * (1 + h_arg_2247) ≤ K ∧ 1000 * (paired_coordinate_map_1 + 1) ≤ K ∧ bounded_linear_family * (1 + b) ≤ K ∧ 16 + bounded_linear_family ≤ K :=
    ⟨160 * (1 + h_arg_2247) + 1000 * (paired_coordinate_map_1 + 1) + bounded_linear_family * (1 + b) + (16 + bounded_linear_family), by omega, by omega, by omega, by omega⟩
  have hb : 1 + b ≤ K := le_trans (Nat.le_mul_of_pos_left _ h0) h_loc_1336
  refine ⟨K, quadratic_forms_eq_sum_embeddings + galois_valuation_estimate, by omega, ?_⟩
  intro D l C C' n hC h_loc_12429 hn hl h_ne_zero_472 hD
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  obtain ⟨φ₁, hφ₁⟩ := hq C C' n hC
    (by have := absorb_additive_constant (c := 160) (K := K) (b := h_arg_2247) hC hK1; omega)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
  obtain ⟨φ₂, hφ₂⟩ := hr C C' n hC (absorb_additive_constant hC h_loc_1336 |>.trans h_loc_12429)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
  refine ⟨8 * n + 8, bounded_linear_family * n, φ₁, φ₂, ?_, fun v => (hφ₁.1 v).trans (Nat.cast_le.mpr (absorb_additive_degree_error hC (by omega) hD)),
    fun v => (hφ₂.1 v).trans (Nat.cast_le.mpr (absorb_additive_degree_error hC hb hD)), fun V j h1 h2 =>
      ⟨paired_coordinate_scale_bound hφ₁ hC hK1 hK2 hl h_ne_zero_472 hD V h1, modular_family_scale_bound hφ₂ hC h0 (by omega) hb hl h_ne_zero_472 hD V h2⟩⟩
  have := Nat.mul_le_mul_right n polynomial_extension
  nlinarith

private lemma exists_combined_signed_exponents {integral_family_condition_2 : Val} {D i₀ a₁ a₂ A : ℕ} (m : ℕ) (hV : integral_family_condition_2.AffineRelationSystem D 0 i₀)
    {φ₁ : (Fin a₁ → F) → SignType × ℤ} {φ₂ : (Fin a₂ → F) → SignType × ℤ} (hA : a₁ + a₂ ≤ A)
    (h₁ : ∀ v, |(φ₁ v).2| ≤ D) (h₂ : ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V : Val, V.AffineRelationSystem D 0 (i₀ + m) ∧ V.a = integral_family_condition_2.a + A ∧ card V.WeightedColumnData ≤ card integral_family_condition_2.WeightedColumnData + 2 * m ∧ integral_family_condition_2.Le V ∧
      ∀ j, i₀ ≤ j → j < i₀ + m → V.BaseChangeCompatibility j φ₁ ∧ V.BaseChangeCompatibility j φ₂ := by
  let pad : Val := ⟨A - (a₁ + a₂), Empty, nofun, nofun⟩
  let T := (Val.signed_function_value i₀ m φ₁).pol_100 (Val.signed_function_value i₀ m φ₂)
  refine ⟨integral_family_condition_2.pol_100 (T.pol_100 pad), ?_, ?_, ?_, Val.le_filtration_sum_left, fun j h1 h2 => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (by omega)).pol_100
      (((Val.signed_function_satisfies_affine_relations h₁ (Nat.zero_le _) le_rfl).pol_100 (Val.signed_function_satisfies_affine_relations h₂ (Nat.zero_le _) le_rfl)).pol_100 fun t => t.elim)
  · show integral_family_condition_2.a + (a₁ + a₂ + (A - (a₁ + a₂))) = integral_family_condition_2.a + A
    omega
  · show card (integral_family_condition_2.WeightedColumnData ⊕ ((Fin m ⊕ Fin m) ⊕ Empty)) ≤ _
    simp
    omega
  · exact (((Val.signed_function_base_change_on_range (k := m) h1 h2).mono (V' := T) Val.le_filtration_sum_left).mono (V' := T.pol_100 pad)
      Val.le_filtration_sum_left).mono Val.right_le_filtration_sum
  · exact (((Val.signed_function_base_change_on_range (k := m) h1 h2).mono (V' := T) Val.right_le_filtration_sum).mono (V' := T.pol_100 pad)
      Val.le_filtration_sum_left).mono Val.right_le_filtration_sum

private lemma exists_algebraic_search_certificates {A : Type} [Fintype A] {analytic_growth_bound_of_local_estimates : ℕ} (h : card A < 2 ^ analytic_growth_bound_of_local_estimates) :
    ∃ cd : A → Fin analytic_growth_bound_of_local_estimates → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨e, he⟩ := exists_option_function_embedding (K := Fin analytic_growth_bound_of_local_estimates) (by simpa using h)
  refine ⟨fun a => e (some a), fun a b hab => Option.some_injective _ (e.injective hab), fun k hk => ?_⟩
  exact Option.some_ne_none k (e.injective (hk.trans he.symm))

private lemma iterate_upper_bound_of_core {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl : G → Equiv.Perm H}
    {β ld a e K n₀ : ℕ} (hK : 1 ≤ K) (hT : FiniteIndexData_1 fl β ld K n₀) (hc : Core a e fl β ld) : IterateUpperBound a e K n₀ := by
  intro integral_family_condition_2 D₁ i₀ l I C C' n M γ analytic_growth_bound_of_local_estimates h_ne_5 hI hα hC h_loc_12429 hn hl h_ne_zero_472 hD hγ h_loc_22488 hM residue_matrix_finset_property
  obtain ⟨a₁, a₂, φ₁, φ₂, ha, hb₁, hb₂, hXR⟩ := hT D₁ l C C' n hC h_loc_12429 hn hl h_ne_zero_472 hD
  obtain ⟨V, h_arg_4888, polynomial_degree_condition_holds_11, h_loc_15206, h_loc_16413, h_mem_195⟩ := exists_combined_signed_exponents (e * I) h_ne_5 ha hb₁ hb₂
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  have hlg := one_le_ratio_multiplier (2 ^ l)
  have hs : 2 ^ l ≤ K * 2 ^ l * eta_100 (2 ^ l) := by
    calc 2 ^ l = 1 * 2 ^ l * 1 := by ring
      _ ≤ K * 2 ^ l * eta_100 (2 ^ l) := by gcongr
  have hD0 : 0 < D₁ := lt_of_lt_of_le (by positivity) hD
  obtain ⟨𝓜, h_loc_6184, h_le_3989, hbase, h_arg_10092⟩ := hc integral_family_condition_2 V D₁ i₀ l (K * 2 ^ l * eta_100 (2 ^ l)) I (finite_support_parameters K C C' l) hD0 h_loc_16413 h_ne_5 hs hI hα
    fun j h1 h2 => hXR V j (h_mem_195 j h1 h2).1 (h_mem_195 j h1 h2).2
  obtain ⟨cd, h_inj_175, hc0⟩ := exists_algebraic_search_certificates (A := 𝓜.PrimitiveIdempotentData) (lt_of_le_of_lt h_loc_6184 residue_matrix_finset_property)
  let emb : ∀ k, 𝓜.ConjugateIntegralOrder k ↪ Fin (integral_family_condition_2.a + a + 1) := fun k =>
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by have := h_le_3989 k; omega))
  have hM' : a * I + 1 ≤ M := by omega
  refine ⟨V, uniform_transport_condition emb cd (a * I + 1) M γ, h_arg_4888, polynomial_degree_condition_holds_11, h_loc_15206, uniform_transport_zero emb cd hc0, fun x => ?_, fun q h1 h2 h3 h4 => ?_,
    fun T' T y n₁ σ₁ ε Pl _ P linear_independence_field_intersection hy hPl hn₁ hT' hσ h_loc_19178 hi₀ h_finite_128 hc' h_loc_5702 h_arg_9527 h_arg_11282 f hf => ?_⟩
  · exact uniform_transport_power_bound emb cd h_inj_175 (fun k x => ⟨(hbase k).exists_uniform_weight_power_bound h_arg_4888 (fun r => x r.1 r.2),
      (hbase k).f670928 h_arg_4888 (fun r => x r.1 r.2)⟩) hM' x
  · have h5 : a * I + 1 ≤ l := by
      have : 2 ^ (a * I + 1) ≤ 2 ^ l := le_trans (Nat.le_mul_of_pos_right _ hγ) h1
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
    exact joint_weight_filtration_transport emb cd hbase hM' hγ h1 (by omega) (by omega) h4 h5 hs
  · have hP := h_arg_10092 T' T y n₁ σ₁ ε Pl P hy hPl hn₁ hT' hσ h_loc_19178 hi₀ h_finite_128 (le_trans (by
      show _ + _ * (2 ^ l + 2 * (K * 2 ^ l * eta_100 (2 ^ l)) + K * 2 ^ l * eta_100 (2 ^ l) + 3) + _ ≤ _
      gcongr
      omega) hc') h_loc_5702 f hf
    exact finite_evaluation_bound emb h_inj_175 hc0 hP rfl hγ h_loc_22488 hM' linear_independence_field_intersection (by simpa [Fintype.card_prod] using h_arg_9527) h_arg_11282

theorem hom_congruence_of_trace_nondegenerate (h₁ : modular_submodule_condition) (h₂ : residue_submodule_condition) : ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ IterateUpperBound a e K n₀ := by
  obtain ⟨K₀, hK₀⟩ := exists_comparison_parameters h₂
  obtain ⟨ν, k₀, h_loc_9143⟩ := exists_quartic_duplication_matrix (valuation_bound_near_unity permutation_family_exists) K₀
  obtain ⟨k, hk, d, g, β, ld, hd, h_loc_17394, hβ, h_diff_61, galois_valuation_estimate, b, bounded_linear_family, hKr, hr⟩ := hK₀ ν k₀
  obtain ⟨a, e, ha, he, hC⟩ := h_loc_9143 k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa) (by simpa) hβ
    (by simpa using h_diff_61)
  obtain ⟨K, n₀, hK, hT⟩ := exists_factorization_of_labels h₁ hKr hr
  exact ⟨a, e, K, n₀, ha, he, hK, iterate_upper_bound_of_core hK hT hC⟩

end
end Ari_102.PolynomialEliminationData
