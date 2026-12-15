module
public import P.QuotientEvalMkX_M20649
public import P.ExistsCommonPairingCone_M07011
public import P.ValuationLeIffInvMulMemComap_M19231
import P.LeJumpOfLeIterate_M54223

@[expose] public section

noncomputable section

open Ari_102 NumberField Module AbcStatement_1 w_arith.V.EffectiveForm_1
open w_arith.translated_modular_norm (number_field_log_bound)

namespace w_arith.scalar_extension_condition_1

variable {Γ : ℕ → ℕ} {F φ : Type} [Field F] [NumberField F] [Finite φ] {J : ℝ}

theorem bounded_coordinate_family_estimate_2 (hΓ : polynomial_system_local_height_estimate Γ) {ι : Type} [Finite ι] {x : ι → F} {i b : ℕ}
    (hd : finrank ℚ F ≤ Γ^[i] b) (blo_104 : 1 ≤ J) (hι : Nat.card ι ≤ Γ^[i] b) (hφ : Nat.card φ ≤ Γ^[i] b)
    (h₀ : 0 ∈ Set.range x) {Z : φ → Set (MvPolynomial ι ℤ)} {β : φ → MvPolynomial ι ℤ}
    (int_109 : ∀ f, ∀ r ∈ Z f, (integer_polynomial_filtration ι).size r ≤ Γ^[i] b ∧ MvPolynomial.aeval x r ∈ Set.range x ∧
      (field_weight_filtration F J).size (MvPolynomial.aeval x r) ≤ Γ^[i] b)
    (hβ : ∀ f, (integer_polynomial_filtration ι).size (β f) ≤ Γ^[i] b ∧ MvPolynomial.aeval x (β f) ∈ Set.range x ∧
      (field_weight_filtration F J).size (MvPolynomial.aeval x (β f)) ≤ Γ^[i] b ∧ MvPolynomial.aeval x (β f) ≠ 0)
    (h_loc_17562 : indexed_set_condition (Γ^[i] b)
      (fun f => Ideal.Quotient.mk (Ideal.span (integral_polynomial_family x (Γ^[i + 2] b))) '' Z f)
      fun f => Ideal.Quotient.mk (Ideal.span (integral_polynomial_family x (Γ^[i + 2] b))) (β f))
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : number_field_log_bound F ≤ J / (Γ^[i + 3] b : ℕ))
    (hw : ∀ l, ∀ r ∈ Z (w l), l (MvPolynomial.aeval x r) ≤ 1)
    (hu : ∀ v, ∀ r ∈ Z (u v), v (MvPolynomial.aeval x r) ≤ Real.exp (J / (Γ^[i + 3] b : ℕ))) :
    place_selection_height (fun f => MvPolynomial.aeval x (β f)) u w < J / (Γ^[i + 2] b : ℕ) := by
  classical
  have hG := hΓ.1
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype φ := Fintype.ofFinite φ
  set I := Ideal.span (integral_polynomial_family x (Γ^[i + 2] b))
  have hX : ∀ l r, (integer_polynomial_filtration ι).size r ≤ Γ^[i] b → MvPolynomial.aeval x r = x l →
      Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r :=
    fun l r hr h_loc_14562 => (relation_span_le_ker_aeval x (Γ^[i + 2] b)).eq hG (i := i + 1) ((variable_size_le_one l).trans hG.one_le_log_norm_discr_sum)
      (hG.up hr (by omega)) (by simp [h_loc_14562])
  have hlo_120 : ∀ l r, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r →
      x l = MvPolynomial.aeval x r := fun l r h => by
    have h' := aeval_eq_zero_of_mem_relation_span_1 x (Γ^[i + 2] b) _ (Ideal.Quotient.eq.1 h)
    rwa [map_sub, MvPolynomial.aeval_X, sub_eq_zero] at h'
  choose β' hβ' using fun f => (hβ f).2.1
  obtain ⟨o, ho⟩ := h₀
  let z : φ → ι → ι := fun f l =>
    if ∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r then l else o
  have h_le_1280 : ∀ f l, (∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r) → z f l = l :=
    fun f l h => by simp only [z, h, ↓reduceIte]
  have hz : ∀ f l, x (z f l) = 0 ∨ ∃ r ∈ Z f, x (z f l) = MvPolynomial.aeval x r := fun f l => by
    by_cases h : ∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r
    · obtain ⟨r, hr, hlr⟩ := h
      exact Or.inr ⟨r, hr, by rw [h_le_1280 f l ⟨r, hr, hlr⟩]; exact hlo_120 l r hlr⟩
    · exact Or.inl (by simp only [z, h, ↓reduceIte, ho])
  have h_loc_16021 : (0 : ℝ) ≤ J := by linarith
  have h_loc_19600 : ∀ y : F, (field_weight_filtration F J).size y ≤ Γ^[i] b → ht y ≤ ((Γ^[i + 2] b : ℕ) : ℝ) * J := fun y hy => by
    rw [field_size_le_iff, max_eq_right blo_104] at hy
    exact hy.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hG.iterate_le_size_add_mul (by omega) le_rfl)) h_loc_16021)
  have hs : Γ (Γ^[i + 2] b) = Γ^[i + 3] b := (Function.iterate_succ_apply' Γ (i + 2) b).symm
  have hpf : polynomial_ideal_relation I z β' (Γ^[i + 2] b) := by
    refine indexed_set_condition.quotient_polynomial_family_relation (Z := fun f => Ideal.Quotient.mk I '' Z f) ?_ ?_
    · intro p _ hp x₀
      obtain ⟨Φ, h_loc_3015, hΦ⟩ := h_loc_17562.mono (hG.iterate_le_size_add_mul (by omega) le_rfl) p hp x₀
      exact ⟨Φ, h_loc_3015, fun f => by dsimp only; rw [hX (β' f) (β f) (hβ f).1 (hβ' f).symm]; exact hΦ f⟩
    · rintro f _ ⟨r, hr, rfl⟩
      obtain ⟨l, hl⟩ := (int_109 f r hr).2.1
      have hlr := hX l r (int_109 f r hr).1 hl.symm
      exact ⟨l, by dsimp only; rw [h_le_1280 f l ⟨r, hr, hlr⟩]; exact hlr⟩
  have key := hΓ.2 ι ι φ (integral_polynomial_family x (Γ^[i + 2] b)) z β' (Γ^[i + 2] b)
    (lt_of_lt_of_le Nat.one_pos hG.one_le_log_norm_discr_sum) (by rw [← Nat.card_eq_fintype_card]; exact hG.up hι (by omega))
    (by rw [← Nat.card_eq_fintype_card]; exact hG.up hι (by omega))
    (by rw [← Nat.card_eq_fintype_card]; exact hG.up hφ (by omega)) (fun q hq => hq.1) hpf F
    (hG.up hd (by omega)) J x u w (by rw [hs]; exact hD) (aeval_eq_zero_of_mem_relation_span_1 x _)
    (fun f l => (hz f l).elim (fun h => h_loc_19600 _ (by rw [h]; simp))
      fun ⟨r, hr, h⟩ => h_loc_19600 _ (by rw [h]; exact (int_109 f r hr).2.2))
    (fun f => h_loc_19600 _ (by rw [hβ' f]; exact (hβ f).2.2.1)) (fun f => by rw [hβ' f]; exact (hβ f).2.2.2)
    (fun l k => (hz (w l) k).elim (fun h => by rw [h]; simp) fun ⟨r, hr, h⟩ => by rw [h]; exact hw l r hr)
    (fun v k => (hz (u v) k).elim (fun h => by rw [h]; simpa using (Real.exp_pos _).le)
      fun ⟨r, hr, h⟩ => by rw [h, hs]; exact hu v r hr)
  have e : (fun f => MvPolynomial.aeval x (β f)) = fun f => x (β' f) := funext fun f => (hβ' f).symm
  rw [e]
  exact key

theorem finite_family_height_estimate (hΓ : polynomial_system_local_height_estimate Γ) {i b : ℕ} (hb : 0 < b) (hd : finrank ℚ F ≤ Γ^[i] b)
    (blo_104 : 1 ≤ J) (hφ : Nat.card φ ≤ Γ^[i] b) {Z : φ → Set F} {β : φ → F} {W : Set F}
    (hW : W.encard ≤ (Γ^[i] b : ℕ)) (hcard : ∀ f, (Z f).encard ≤ (Γ^[i] b : ℕ))
    (int_109 : ∀ f, ∀ z ∈ Z f, (field_weight_filtration F J).size z ≤ Γ^[i] b) (hβ : ∀ f, (field_weight_filtration F J).size (β f) ≤ Γ^[i] b)
    (hβ₀ : ∀ f, β f ≠ 0)
    (hlift : ∀ (R : Type) [CommRing R] (ν : WeightedRingFiltration R) (ρ : R →+* F), ν.weighted_valuation_condition ρ W →
      ∃ (Z₀ : φ → Set R) (β₀ : φ → R), (∀ f, ρ '' Z₀ f = Z f) ∧ (∀ f, ρ (β₀ f) = β f) ∧
        (∀ f, ∀ r ∈ Z₀ f, ν.size r ≤ Γ^[i] b) ∧ (∀ f, ν.size (β₀ f) ≤ Γ^[i] b) ∧
        ∀ (A : Type) [CommRing A] (π : R →+* A), indexed_coordinate_family_condition ν (Γ^[i] b) π ρ →
          indexed_set_condition (Γ^[i] b) (fun f => π '' Z₀ f) fun f => π (β₀ f))
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : number_field_log_bound F ≤ J / jump_1 Γ b) (hi : i ≤ 1000)
    (hw : ∀ l, ∀ z ∈ Z (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ Z (u v), v z ≤ Real.exp (J / jump_1 Γ b)) :
    place_selection_height β u w < J / b := by
  classical
  have hG := hΓ.1
  let L : Set F := insert 0 (W ∪ (⋃ f, Z f) ∪ Set.range β)
  have hL : L.encard ≤ (Γ^[i + 4] b : ℕ) :=
    hG.encard_insert_le_iterate 0 (hG.encard_union_le_iterate_succ (hG.encard_union_le_iterate_succ (hG.encard_le_iterate_of_le hW (by omega))
      (hG.encard_union_le_iterate hφ hcard)) (hG.encard_le_iterate_of_le (hG.encard_range_le_iterate hφ β) (by omega)))
  have : Finite L := (Set.finite_of_encard_le_coe hL).to_subtype
  have h_mem_1581 : Nat.card L ≤ Γ^[i + 4] b := by
    rw [Nat.card_coe_set_eq]
    exact (Set.encard_le_coe_iff_finite_ncard_le.1 hL).2
  have h_mem_374 : ∀ z ∈ W, z ∈ L := fun z hz => by simp [L, hz]
  have h_mem_1363 : ∀ f, ∀ z ∈ Z f, z ∈ L := fun f z hz => by
    simp only [L, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion]
    exact Or.inr (Or.inl (Or.inr ⟨f, hz⟩))
  have h_loc_21710 : ∀ f, β f ∈ L := fun f => by simp [L]
  have hreach : (integer_polynomial_filtration L).weighted_valuation_condition
      (MvPolynomial.aeval (Subtype.val : L → F) : MvPolynomial L ℤ →ₐ[ℤ] F).toRingHom W :=
    fun z hz => ⟨MvPolynomial.X ⟨z, h_mem_374 z hz⟩, variable_size_le_one _, by simp⟩
  obtain ⟨Z₀, β₀, h_loc_6403, h_arg_12355, h_le_7113, h_loc_19268, h_loc_17562⟩ := hlift (MvPolynomial L ℤ) (integer_polynomial_filtration L) _ hreach
  have hmem : ∀ f, ∀ r ∈ Z₀ f, MvPolynomial.aeval (Subtype.val : L → F) r ∈ Z f := fun f r hr => by
    rw [← h_loc_6403 f]
    exact Set.mem_image_of_mem _ hr
  have h_loc_16021 : (0 : ℝ) ≤ J := by linarith
  have h_loc_18270 : Γ^[i + 7] b ≤ jump_1 Γ b := hG.le_jump_of_le_iterate (le_trans (by omega : i + 7 ≤ 1007) (by norm_num)) le_rfl
  have hpos : (0 : ℝ) < (Γ^[i + 7] b : ℕ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.one_pos hG.one_le_log_norm_discr_sum)
  have height_ratio_le : J / (jump_1 Γ b : ℕ) ≤ J / (Γ^[i + 7] b : ℕ) :=
    div_le_div_of_nonneg_left h_loc_16021 hpos (Nat.cast_le.2 h_loc_18270)
  have key := bounded_coordinate_family_estimate_2 (i := i + 4) hΓ (x := (Subtype.val : L → F)) (Z := Z₀) (β := β₀)
    (hG.up hd (by omega)) blo_104 h_mem_1581 (hG.up hφ (by omega)) ⟨⟨0, Set.mem_insert _ _⟩, rfl⟩
    (fun f r hr => ⟨hG.up (h_le_7113 f r hr) (by omega), ⟨⟨_, h_mem_1363 f _ (hmem f r hr)⟩, rfl⟩,
      hG.up (int_109 f _ (hmem f r hr)) (by omega)⟩)
    (fun f => by
      have e : MvPolynomial.aeval (Subtype.val : L → F) (β₀ f) = β f := h_arg_12355 f
      rw [e]
      exact ⟨hG.up (h_loc_19268 f) (by omega), ⟨⟨β f, h_loc_21710 f⟩, rfl⟩, hG.up (hβ f) (by omega), hβ₀ f⟩)
    ((h_loc_17562 _ (Ideal.Quotient.mk _) ((relation_span_le_ker_aeval _ _).mono (hG.iterate_le_size_add_mul (by omega) le_rfl))).mono
      (hG.iterate_le_size_add_mul (by omega) le_rfl))
    u w (hD.trans height_ratio_le) (fun l r hr => hw l _ (hmem _ r hr))
    fun v r hr => (hu v _ (hmem _ r hr)).trans (Real.exp_le_exp.2 height_ratio_le)
  have e : (fun f => MvPolynomial.aeval (Subtype.val : L → F) (β₀ f)) = β := funext h_arg_12355
  rw [e] at key
  exact key.trans_le (div_le_div_of_nonneg_left h_loc_16021 (Nat.cast_pos.2 hb) (Nat.cast_le.2 (hG.le_iterate_of_growth _ b)))

end w_arith.scalar_extension_condition_1
