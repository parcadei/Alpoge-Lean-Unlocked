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
lemma Val.signed_function_base_change_on_range (h1 : lo ≤ j) (h2 : j < lo + k) : (Val.signed_function_value lo k φ).BaseChangeCompatibility j φ :=
  ⟨⟨j - lo, by omega⟩, .refl _, Nat.add_sub_cancel' h1, fun _ => rfl⟩
lemma Val.signed_function_satisfies_affine_relations (h : ∀ v, |(φ v).2| ≤ D) (h1 : lo' ≤ lo) (h2 : lo + k ≤ hi) : (Val.signed_function_value lo k φ).AffineRelationSystem D lo' hi :=
  fun t => ⟨h1.trans (Nat.le_add_right ..), (Nat.add_lt_add_left t.2 lo).trans_le h2, h⟩
lemma Val.le_filtration_sum_left : V.Le (V.pol_100 V') := fun t => ⟨.inl t, Fin.castAddEmb _, rfl, fun _ => rfl⟩
lemma Val.right_le_filtration_sum : V'.Le (V.pol_100 V') := fun t => ⟨.inr t, Fin.natAddEmb _, rfl, fun _ => rfl⟩
lemma Val.BaseChangeCompatibility.mono {κ : Type} {ψ : (κ → F) → SignType × ℤ} (h : V.BaseChangeCompatibility j ψ) (h' : V.Le V') : V'.BaseChangeCompatibility j ψ := by
  obtain ⟨t, e, ht, hφ⟩ := h
  obtain ⟨t', e', ht', hφ'⟩ := h' t
  exact ⟨t', e.trans e', ht'.trans ht, fun v => (hφ' v).trans (hφ _)⟩
lemma Val.AffineRelationSystem.pol_100 (h : V.AffineRelationSystem D lo hi) (h' : V'.AffineRelationSystem D lo hi) : (V.pol_100 V').AffineRelationSystem D lo hi := by
  rintro (t | t)
  · exact ⟨(h t).1, (h t).2.1, fun v => (h t).2.2 _⟩
  · exact ⟨(h' t).1, (h' t).2.1, fun v => (h' t).2.2 _⟩
lemma Val.AffineRelationSystem.mono (h : V.AffineRelationSystem D lo hi) (h0 : D ≤ D') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : V.AffineRelationSystem D' lo' hi' :=
  fun t => ⟨h1.trans (h t).1, (h t).2.1.trans_le h2, fun v => ((h t).2.2 v).trans (Int.ofNat_le.2 h0)⟩
lemma card_padic_presentation : card (@padic_presentation_condition V) = 6561 + card V.WeightedColumnData * (4 * 4 ^ V.a) := by
  have exists_compatible_eighth_power_lifts : card SignType = 3 := rfl
  simp [exists_compatible_eighth_power_lifts]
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

private lemma one_le_ratio_multiplier (w : ℕ) : 1 ≤ eta_100 w := Nat.one_le_pow _ _ (Nat.succ_pos _)

private def FiniteIndexData_1 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld K n₀ : ℕ) : Prop :=
  ∀ D l C C' n : ℕ, 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l → K * (C + C') * n ≤ D →
    ∃ (a₁ a₂ : ℕ) (φ₁ : (Fin a₁ → F) → SignType × ℤ) (φ₂ : (Fin a₂ → F) → SignType × ℤ), a₁ + a₂ ≤ K * n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.BaseChangeCompatibility j φ₁ → V.BaseChangeCompatibility j φ₂ →
        @valuation_support_condition V D j (finite_support_parameters K C C' l) l (K * 2 ^ l * eta_100 (2 ^ l)) ∧
          @permutation_bound_condition V D j (finite_support_parameters K C C' l) l (K * 2 ^ l * eta_100 (2 ^ l)) _ _ _ _ _ fl β ld

private lemma absorb_additive_degree_error {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  refine (Nat.mul_le_mul_right n ?_).trans hD
  calc C + C' + b ≤ (1 + b) * (C + C') := by nlinarith [Nat.zero_le (b * C')]
    _ ≤ K * (C + C') := Nat.mul_le_mul_right _ hK

private lemma absorb_additive_constant {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C :=
  calc c * (C + b) ≤ c * ((1 + b) * C) := Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ K * C := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hK

private lemma paired_coordinate_scale_bound {paired_coordinate_map_1 β K C C' n l D j : ℕ} {φ} (h : sign_labeling_condition 4 paired_coordinate_map_1 C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (paired_coordinate_map_1 + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.BaseChangeCompatibility j φ) :
    @valuation_support_condition V D j (finite_support_parameters K C C' l) l (K * 2 ^ l * eta_100 (2 ^ l)) := by
  have exists_hermitian_quadratic_potential := h.2 V D j (2 ^ l) 4 hV (absorb_additive_degree_error hC (by omega) hD) hl
    ((Nat.mul_le_mul_right n (by omega)).trans hn) le_rfl
  have short : 2 ^ l ≤ 2 ^ l * eta_100 (2 ^ l) := Nat.le_mul_of_pos_right _ (one_le_ratio_multiplier _)
  refine (valuation_support_of_admissible_index exists_hermitian_quadratic_potential).mono ?_ (Nat.div_le_div_left (by omega) (by omega)) ?_
    (Nat.div_le_div_left (by omega) (by omega)) ?_
  · calc 1000 * (paired_coordinate_map_1 * 2 ^ l * eta_100 (2 ^ l) + 2 ^ l) ≤ 1000 * (paired_coordinate_map_1 * 2 ^ l * eta_100 (2 ^ l) + 2 ^ l * eta_100 (2 ^ l)) := by omega
      _ = 1000 * (paired_coordinate_map_1 + 1) * 2 ^ l * eta_100 (2 ^ l) := by ring
      _ ≤ K * 2 ^ l * eta_100 (2 ^ l) := by gcongr
  · exact Nat.mul_le_mul_right _ ((mul_comm ..).trans_le (absorb_additive_constant hC (by omega)))
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private lemma modular_family_scale_bound {k d β ld bounded_linear_family b K C C' n l D j : ℕ} {g : Fin d → modular_matrix_space k} {φ}
    (h : bounded_sign_weight_condition g β ld bounded_linear_family C C' b n φ) (hC : 1 ≤ C) (h0 : 0 < bounded_linear_family) (h1 : bounded_linear_family ≤ K) (h2 : 1 + b ≤ K) (hl : n ∣ 2 ^ l)
    (hn : K * n ≤ 2 ^ l) (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.BaseChangeCompatibility j φ) :
    @permutation_bound_condition V D j (finite_support_parameters K C C' l) l (K * 2 ^ l * eta_100 (2 ^ l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have size : bounded_linear_family * 2 ^ l * eta_100 (2 ^ l) ≤ K * 2 ^ l * eta_100 (2 ^ l) := by gcongr
  refine (h.2 V D j l hV (absorb_additive_degree_error hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)).mono size
    (Nat.div_le_div_left h1 h0) (Nat.mul_le_mul_right _ ?_) (Nat.div_le_div_left h1 h0) size
  simpa using absorb_additive_constant (c := 1) hC (by omega : 1 * (1 + b) ≤ K)

private lemma exists_factorization_of_labels (h₁ : modular_submodule_condition) {k d β ld galois_valuation_estimate b bounded_linear_family : ℕ} {g : Fin d → modular_matrix_space k} (h0 : 0 < bounded_linear_family)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → bounded_linear_family * (C + b) ≤ C' → galois_valuation_estimate * (C + C') ^ 3 ≤ n → ∃ φ, bounded_sign_weight_condition g β ld bounded_linear_family C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ FiniteIndexData_1 (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨quadratic_forms_eq_sum_embeddings, h_arg_2247, paired_coordinate_map_1, -, hq⟩ := exists_sign_labeling h₁ 4
  have hb : 1 + b ≤ bounded_linear_family * (1 + b) := Nat.le_mul_of_pos_left _ h0
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ : ∃ K, 160 * (1 + h_arg_2247) ≤ K ∧ 1000 * (paired_coordinate_map_1 + 1) ≤ K ∧ bounded_linear_family * (1 + b) ≤ K ∧ 16 + bounded_linear_family ≤ K :=
    ⟨160 * (1 + h_arg_2247) + 1000 * (paired_coordinate_map_1 + 1) + bounded_linear_family * (1 + b) + (16 + bounded_linear_family), by omega, by omega, by omega, by omega⟩
  refine ⟨K, quadratic_forms_eq_sum_embeddings + galois_valuation_estimate, by omega, fun D l C C' n hC hC' hn hl hK hD => ?_⟩
  rw [add_mul] at hn
  obtain ⟨φ₁, q⟩ := hq C C' n hC ((absorb_additive_constant hC shifted_commutator_sandwich_eq_zero).trans hC') (by omega)
  obtain ⟨φ₂, r⟩ := hr C C' n hC ((absorb_additive_constant hC ad_mul_vec_eq_inclusion_mul_ad_mul_projection).trans hC') (by omega)
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  refine ⟨_, _, φ₁, φ₂, ?_, fun v => (q.1 v).trans (Int.ofNat_le.2 (absorb_additive_degree_error hC (by omega) hD)),
    fun v => (r.1 v).trans (Int.ofNat_le.2 (absorb_additive_degree_error hC (by omega) hD)), fun V j v₁ v₂ =>
    ⟨paired_coordinate_scale_bound q hC shifted_commutator_sandwich_eq_zero mul_106 hl hK hD V v₁, modular_family_scale_bound r hC h0 (by omega) (by omega) hl hK hD V v₂⟩⟩
  calc 8 * n + 8 + bounded_linear_family * n ≤ (16 + bounded_linear_family) * n := by rw [add_mul]; omega
    _ ≤ K * n := Nat.mul_le_mul_right _ scaled_product_le_scaled_sq

private lemma exists_combined_signed_exponents {integral_family_condition_2 : Val} {D i₀ a₁ a₂ A : ℕ} (m : ℕ) (hV : integral_family_condition_2.AffineRelationSystem D 0 i₀)
    {φ₁ : (Fin a₁ → F) → SignType × ℤ} {φ₂ : (Fin a₂ → F) → SignType × ℤ} (hA : a₁ + a₂ ≤ A)
    (h₁ : ∀ v, |(φ₁ v).2| ≤ D) (h₂ : ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V : Val, V.AffineRelationSystem D 0 (i₀ + m) ∧ V.a = integral_family_condition_2.a + A ∧ card V.WeightedColumnData ≤ card integral_family_condition_2.WeightedColumnData + 2 * m ∧ integral_family_condition_2.Le V ∧
      ∀ j, i₀ ≤ j → j < i₀ + m → V.BaseChangeCompatibility j φ₁ ∧ V.BaseChangeCompatibility j φ₂ := by
  let pad : Val := ⟨A - (a₁ + a₂), Empty, nofun, nofun⟩
  let new : Val := ((Val.signed_function_value i₀ m φ₁).pol_100 (Val.signed_function_value i₀ m φ₂)).pol_100 pad
  refine ⟨integral_family_condition_2.pol_100 new, ?_, ?_, ?_, Val.le_filtration_sum_left, fun j l r => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (Nat.le_add_right ..)).pol_100
      (((Val.signed_function_satisfies_affine_relations h₁ zero_le le_rfl).pol_100 (Val.signed_function_satisfies_affine_relations h₂ zero_le le_rfl)).pol_100 fun t => t.elim)
  · show integral_family_condition_2.a + (a₁ + a₂ + (A - (a₁ + a₂))) = integral_family_condition_2.a + A
    omega
  · show card (integral_family_condition_2.WeightedColumnData ⊕ (Fin m ⊕ Fin m) ⊕ Empty) ≤ _
    simp [two_mul]
  · exact (((Val.signed_function_base_change_on_range l r).mono Val.le_filtration_sum_left).mono Val.le_filtration_sum_left).mono Val.right_le_filtration_sum
  · exact (((Val.signed_function_base_change_on_range l r).mono Val.right_le_filtration_sum).mono Val.le_filtration_sum_left).mono Val.right_le_filtration_sum

private lemma exists_algebraic_search_certificates {A : Type} [Fintype A] {analytic_growth_bound_of_local_estimates : ℕ} (h : card A < 2 ^ analytic_growth_bound_of_local_estimates) :
    ∃ cd : A → Fin analytic_growth_bound_of_local_estimates → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_option_function_embedding (A := A) (K := Fin analytic_growth_bound_of_local_estimates) (by simpa using h)
  exact ⟨fun k => c (some k), c.injective.comp (Option.some_injective _),
    fun k e => Option.some_ne_none k (c.injective (e.trans hc.symm))⟩

private lemma iterate_upper_bound_of_core {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl : G → Equiv.Perm H}
    {β ld a e K n₀ : ℕ} (hK : 1 ≤ K) (hT : FiniteIndexData_1 fl β ld K n₀) (hc : Core a e fl β ld) : IterateUpperBound a e K n₀ := by
  intro integral_family_condition_2 D i₀ l I C C' n M γ analytic_growth_bound_of_local_estimates hV hI hα hC hC' hn hl h_ne_zero_472 hD hγ hγ' hM residue_matrix_finset_property
  obtain ⟨a₁, a₂, φ₁, φ₂, hA, b₁, b₂, h_arg_6203⟩ := hT D l C C' n hC hC' hn hl h_ne_zero_472 hD
  obtain ⟨V, ok, arity, finite_permutation_filtration_bound, le, is_unit_of_invertible_change⟩ := exists_combined_signed_exponents (e * I) hV hA b₁ b₂
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  have padic_field_derivation : 0 < D := (Nat.mul_pos (Nat.mul_pos hK (by omega)) n1).trans_le hD
  have hs : 2 ^ l ≤ K * 2 ^ l * eta_100 (2 ^ l) :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (one_le_ratio_multiplier _))
  obtain ⟨𝓜, kinds, args, h_arg_4302, compact_product_measure_estimate⟩ := hc integral_family_condition_2 V D i₀ l _ I (finite_support_parameters K C C' l) padic_field_derivation le hV hs hI hα
    fun j l r => h_arg_6203 V j (is_unit_of_invertible_change j l r).1 (is_unit_of_invertible_change j l r).2
  obtain ⟨cd, inj, nz⟩ := exists_algebraic_search_certificates (kinds.trans_lt residue_matrix_finset_property)
  have em : ∀ k, 𝓜.ConjugateIntegralOrder k ↪ Fin (integral_family_condition_2.a + a + 1) := fun k =>
    (Function.Embedding.nonempty_of_card_le (by simpa using (args k).trans (Nat.le_succ _))).some
  refine ⟨V, uniform_transport_condition em cd (a * I + 1) M γ, ok, arity, finite_permutation_filtration_bound, uniform_transport_zero em cd nz, uniform_transport_power_bound em cd inj (fun k x => ?_) hM,
    fun q h1 h2 h3 h4 => joint_weight_filtration_transport em cd h_arg_4302 hM hγ h1 (by omega) h3 h4 ?_ hs, ?_⟩
  · exact ⟨joint_weight_filtration.exists_uniform_weight_power_bound (h_arg_4302 k) ok fun p => x p.1 p.2, joint_weight_filtration.f670928 (h_arg_4302 k) ok fun p => x p.1 p.2⟩
  · exact (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_right _ hγ).trans h1)
  intro T' T y n₁ σ₁ ε Pl _ P linear_independence_field_intersection mixed_anticommutator_eq_scaled_delta hPl hn₁ hT' hσ h_loc_19178 hi flat log_terms_le_fractional_powers val_111 h_arg_11874 power_series_independence f hf
  refine finite_evaluation_bound em inj nz (compact_product_measure_estimate T' T y n₁ σ₁ ε Pl P mixed_anticommutator_eq_scaled_delta hPl hn₁ hT' hσ h_loc_19178 hi flat (le_trans ?_ log_terms_le_fractional_powers) val_111 f hf)
    rfl hγ hγ' hM linear_independence_field_intersection (by simpa using h_arg_11874) power_series_independence
  have : 2 ^ l + 2 * (K * 2 ^ l * eta_100 (2 ^ l)) + (finite_support_parameters K C C' l).m + 3 ≤ 4 * (K * 2 ^ l * eta_100 (2 ^ l)) + 3 := by
    simp only [finite_support_parameters]; omega
  gcongr

theorem hom_congruence_of_trace_nondegenerate (h₁ : modular_submodule_condition) (h₂ : residue_submodule_condition) : ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ IterateUpperBound a e K n₀ := by
  obtain ⟨K₀, exists_siegel_chart_product_family⟩ := exists_comparison_parameters h₂
  obtain ⟨ν, k₀, h_arg_9207⟩ := exists_quartic_duplication_matrix (valuation_bound_near_unity permutation_family_exists) K₀
  obtain ⟨k, hk, d, g, β, ld, d0, hd, h_ne_zero_720, h_diff_61, galois_valuation_estimate, b, bounded_linear_family, h_arg_9498, hr⟩ := exists_siegel_chart_product_family ν k₀
  obtain ⟨a, e, a1, e1, hc⟩ := h_arg_9207 k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa using d0)
    (by simpa using hd) h_ne_zero_720 (by simpa using h_diff_61)
  obtain ⟨K, n₀, K1, hT⟩ := exists_factorization_of_labels h₁ h_arg_9498 hr
  exact ⟨a, e, K, n₀, a1, e1, K1, iterate_upper_bound_of_core K1 hT hc⟩

end
end Ari_102.PolynomialEliminationData
