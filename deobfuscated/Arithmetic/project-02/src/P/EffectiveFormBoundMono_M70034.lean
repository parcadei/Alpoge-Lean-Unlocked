import P.ModelLiftingPrinciples_M30599
import P.BombieriLangHeightConjectureHolds_M88644

noncomputable section

open MvPolynomial w_arith.V.EffectiveForm_1

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
open Genus_1

private theorem genus_bound_monotone : Monotone ex := fun a b h =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem lee_100 (a : ℕ) : a ≤ ex a :=
  (Nat.le_add_right a 2).trans (Nat.le_self_pow (by omega) _)

private theorem iterate_dominates_quadratic (k a : ℕ) : a ≤ ex^[k] a := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (lee_100 _)

private theorem genus_growth_iterate_monotone {k k' a a' : ℕ} (hk : k ≤ k') (ha : a ≤ a') : ex^[k] a ≤ ex^[k'] a' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Function.iterate_add_apply]
  exact (genus_bound_monotone.iterate k ha).trans (genus_bound_monotone.iterate k (iterate_dominates_quadratic d a'))

private theorem height_bound_dominates (g n : ℕ) :
    geometric_bound_le_ack g * (4 * g + 1) ^ (n * n) ≤ number_field_height_bound_1 g n ∧ geometric_bound_le_ack g + n * n * 2 ≤ number_field_height_bound_1 g n := by
  set m := geometric_bound_le_ack (g + n) with hm
  have hg : geometric_bound_le_ack g ≤ m := genus_growth_iterate_monotone (genus_bound_monotone.iterate 9 (Nat.le_add_right g n)) (Nat.le_add_right g n)
  have hn : g + n ≤ m := iterate_dominates_quadratic _ _
  set Z := ex m with int_109
  have hsq : (m + 2) ^ 2 ≤ Z := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 4 * m + 1 ≤ Z := by nlinarith
  have hmm : m * m ≤ Z := by nlinarith
  have h_loc_17113 : m ≤ Z := by nlinarith
  have map_zeta_ratio : 1 ≤ Z := by omega
  have h_le_4152 : (Z + 2) ^ 2 ≤ ex Z := Nat.pow_le_pow_right (by omega) (by omega)
  have h_loc_15180 : number_field_height_bound_1 g n = ex (ex Z) := rfl
  have h_le_7910 : ex Z ≤ ex (ex Z) := lee_100 _
  refine ⟨?_, ?_⟩
  · rw [h_loc_15180]
    refine le_trans ?_ h_le_7910
    calc geometric_bound_le_ack g * (4 * g + 1) ^ (n * n) ≤ Z * Z ^ Z := by
          apply Nat.mul_le_mul (hg.trans h_loc_17113)
          calc (4 * g + 1) ^ (n * n) ≤ Z ^ (n * n) := Nat.pow_le_pow_left (by omega) _
            _ ≤ Z ^ Z := Nat.pow_le_pow_right map_zeta_ratio (by nlinarith)
      _ = Z ^ (Z + 1) := by ring
      _ ≤ (Z + 2) ^ (Z + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [h_loc_15180]
    refine le_trans ?_ h_le_7910
    have : n * n ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    nlinarith


section Bounds
variable {σ : Type}

private theorem effective_form_bound_mono {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : Bounded_1 a P) : Bounded_1 b P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ a b P P).1 h hP

private theorem bounded_zero_1 (a : ℕ) : Bounded_1 a (0 : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ a a 0 0).2.1

private theorem bounded_var_sub_var (i i' : σ) : Bounded_1 2 (X i - X i' : MvPolynomial σ ℤ) := by
  have h := bombieri_lang_height_conjecture_holds_1 σ σ 1 1 (X i) (-X i')
  rw [sub_eq_add_neg]
  exact h.2.2.2.2.2.1 (h.2.2.1 i) ((bombieri_lang_height_conjecture_holds_1 σ σ 1 1 (X i') 0).2.2.2.2.1 (h.2.2.1 i'))

private theorem bounded_rename_of_le {τ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 a P) (f : σ → τ) :
    Bounded_1 a (rename f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ a a P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem mv_polynomial_mul_bounded_add {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 a P) (hQ : Bounded_1 b Q) :
    Bounded_1 (a + b) (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_finset_prod {ι : Type} {a : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Bounded_1 a (f i)) : Bounded_1 (s.card * a) (∏ i ∈ s, f i) :=
  ((bombieri_lang_height_conjecture_holds_1 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2

end Bounds

private theorem prod_sub_ne_zero_iff {L : Type} [Field L] {n k : ℕ} (x : Fin n → ℕ → L) :
    (∃ c : Fin n → Fin n → Fin (k + 1), ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
      (x q.1 ((c q.1 q.2).1 + 1) - x q.2 ((c q.1 q.2).1 + 1)) ≠ 0) ↔
      ∀ i i', i < i' → ∃ j : Fin (k + 1), x i (j.1 + 1) ≠ x i' (j.1 + 1) := by
  classical
  constructor
  · rintro ⟨c, hc⟩ i i' h
    exact ⟨c i i', sub_ne_zero.1 (Finset.prod_ne_zero_iff.1 hc (i, i') (by simp [h]))⟩
  · intro h
    refine ⟨fun i i' => if hi : i < i' then (h i i' hi).choose else 0, Finset.prod_ne_zero_iff.2 fun q hq => ?_⟩
    have hq' : q.1 < q.2 := (Finset.mem_filter.1 hq).2
    simp only [hq', ↓reduceDIte]
    exact sub_ne_zero.2 (h _ _ hq').choose_spec

private theorem map_injective_iff_coordinate_separation (finite_condition_of_radial_contraction : ArithmeticProductHypotheses) (finite_valuation_data : ResidueMetricCompatibility) {R L : Type} [CommRing R] [Field L]
    {g n : ℕ} (D : CyclicInvariantDivisor R g n) (hD : D.theta_value_entry_nonvanishing) (ρ : R →+* L) :
    Function.Injective (D.map ρ).val ↔
      ∀ i i', i < i' → ∃ j : Fin (4 * g + 1), ρ (D.val i (j.1 + 1)) ≠ ρ (D.val i' (j.1 + 1)) := by
  constructor
  · intro hinj i i' hii'
    by_contra szp_100
    push Not at szp_100
    have hC : (D.toFixedPairDecomposition.map ρ).theta_value_entry_nonvanishing :=
      ((finite_condition_of_radial_contraction.cells.specializes_to_endomorphism_polynomial.core_identity_2 R g D.toFixedPairDecomposition hD.1).2.2.2.2.2.1 L ρ).1
    have hp : ∀ i, DifferentialGenericPoint (D.toFixedPairDecomposition.map ρ) (ρ ∘ D.val i) := fun i =>
      (((finite_valuation_data R g D.toFixedPairDecomposition hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 L ρ).1
    have heq := ((finite_valuation_data L g _ hC).2 _ (hp i)).2.2.1 (ρ ∘ D.val i') (hp i') fun j hj => by
      obtain ⟨h1, h2⟩ := Set.mem_Icc.1 hj
      have := szp_100 ⟨j - 1, by omega⟩
      rw [show j - 1 + 1 = j by omega] at this
      exact this.symm
    exact hii'.ne (hinj heq.symm)
  · intro h i i' heq
    by_contra eva_108
    rcases lt_or_gt_of_ne eva_108 with hlt | hlt
    · obtain ⟨j, hj⟩ := h i i' hlt
      exact hj (congrFun heq (j.1 + 1))
    · obtain ⟨j, hj⟩ := h i' i hlt
      exact hj (congrFun heq (j.1 + 1)).symm

private theorem exists_extend_iff {α β γ : Type} [Zero γ] (e : α ↪ β) (f : α → γ) (φ : γ → Prop) (h0 : ¬ φ 0) :
    (∃ b, φ (Function.extend e f 0 b)) ↔ ∃ a, φ (f a) := by
  classical
  constructor
  · rintro ⟨b, hb⟩
    by_cases h : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := h
      exact ⟨a, by rwa [e.injective.extend_apply] at hb⟩
    · rw [Function.extend_apply' _ _ _ h] at hb
      exact absurd hb h0
  · rintro ⟨a, ha⟩
    exact ⟨e a, by rwa [e.injective.extend_apply]⟩


theorem integral_polynomial_criterion_1 : abstract_assertion := by
  intro finite_condition_of_radial_contraction finite_valuation_data g n N S co hg hS co_mul_vec_eq_map_of_real_mul_vec hrange
  classical
  set B := Genus_1.bounded_standard_monomials g
  let h_loc_19889 : Fin B.card → ℕ × ℤ := fun k => (B.equivFin.symm k : ℕ × ℤ)
  have h_loc_24341 : Function.Injective h_loc_19889 := Subtype.val_injective.comp B.equivFin.symm.injective
  have h_loc_23385 : Set.range h_loc_19889 = B := by
    ext p
    exact ⟨fun ⟨k, hk⟩ => hk ▸ (B.equivFin.symm k).2, fun hp => ⟨B.equivFin ⟨p, hp⟩, by simp [h_loc_19889]⟩⟩
  obtain ⟨δ₀, hδ₀, h_arg_2638⟩ := finite_condition_of_radial_contraction.discr g B.card S h_loc_19889 hg hS h_loc_24341 h_loc_23385
  have hmem : ∀ p ∈ bounded_standard_monomials g n, ∃ k, co k = p := fun p hp => by
    rw [← Finset.mem_coe, ← hrange] at hp
    exact hp
  have h_loc_22915 : ∀ k, (Sum.inl (h_loc_19889 k) : sta_100 n) ∈ bounded_standard_monomials g n := fun k =>
    Finset.inl_mem_disjSum.2 (B.equivFin.symm k).2
  let h_loc_18736 : Fin B.card → Fin N := fun k => (hmem _ (h_loc_22915 k)).choose
  have h_loc_13872 : ∀ k, co (h_loc_18736 k) = Sum.inl (h_loc_19889 k) := fun k => (hmem _ (h_loc_22915 k)).choose_spec
  have height_bound_scaled_monomial : ∀ (i : Fin n) (j : Fin (4 * g + 1)), (Sum.inr (i, j.1 + 1) : sta_100 n) ∈ bounded_standard_monomials g n := fun i j => by
    simp only [bounded_standard_monomials, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
    omega
  let idx₁ : Fin n → Fin (4 * g + 1) → Fin N := fun i j => (hmem _ (height_bound_scaled_monomial i j)).choose
  have h_loc_20680 : ∀ i j, co (idx₁ i j) = Sum.inr (i, j.1 + 1) := fun i j => (hmem _ (height_bound_scaled_monomial i j)).choose_spec
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun q => q.1 < q.2
  let polynomial_bound_transform : Fin (geometric_bound_le_ack g) × (Fin n → Fin n → Fin (4 * g + 1)) → MvPolynomial (Fin N) ℤ := fun t =>
    rename h_loc_18736 (δ₀ t.1) * ∏ q ∈ P, (X (idx₁ q.1 (t.2 q.1 q.2)) - X (idx₁ q.2 (t.2 q.1 q.2)))
  obtain ⟨h_loc_18314, hsize⟩ := height_bound_dominates g n
  have hcard : Fintype.card (Fin (geometric_bound_le_ack g) × (Fin n → Fin n → Fin (4 * g + 1))) ≤ number_field_height_bound_1 g n := by
    simpa [Fintype.card_prod, Fintype.card_fun, ← pow_mul] using h_loc_18314
  let e := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
  refine ⟨Function.extend e polynomial_bound_transform 0, fun l => ?_, ?_⟩
  · by_cases h : ∃ t, e t = l
    · obtain ⟨t, rfl⟩ := h
      rw [e.injective.extend_apply]
      have hP : P.card ≤ n * n := (Finset.card_filter_le _ _).trans (by simp)
      exact effective_form_bound_mono (by omega) (mv_polynomial_mul_bounded_add (bounded_rename_of_le (hδ₀ t.1) h_loc_18736)
        (bounded_finset_prod P _ fun q _ => bounded_var_sub_var _ _))
    · rw [Function.extend_apply' _ _ _ h]
      exact bounded_zero_1 _
  · intro R _ D hunit hvalid hnormal h_loc_11985 L _ _ ρ
    have h_loc_11649 : (∃ l, ρ (aeval (D.exists_embedding_tensor_retraction h_loc_19889) (δ₀ l)) ≠ 0) ↔ IsIntegrallyClosed (D.toFixedPairDecomposition.map ρ).ring :=
      h_arg_2638 R D.toFixedPairDecomposition hunit hvalid.1 hnormal h_loc_11985 L ρ
    have heval : ∀ t, ρ (aeval (D.eval2_pderiv_sum_smul_map ∘ co) (polynomial_bound_transform t)) = ρ (aeval (D.exists_embedding_tensor_retraction h_loc_19889) (δ₀ t.1)) *
        ∏ q ∈ P, (ρ (D.val q.1 ((t.2 q.1 q.2).1 + 1)) - ρ (D.val q.2 ((t.2 q.1 q.2).1 + 1))) := fun t => by
      have h₀ : (D.eval2_pderiv_sum_smul_map ∘ co) ∘ h_loc_18736 = D.exists_embedding_tensor_retraction h_loc_19889 := funext fun k => by
        simp [h_loc_13872, CyclicInvariantDivisor.eval2_pderiv_sum_smul_map, FixedPairDecomposition.exists_embedding_tensor_retraction]
      simp only [polynomial_bound_transform, map_mul, map_prod, map_sub, aeval_rename, aeval_X, h₀, Function.comp_apply, h_loc_20680]
      rfl
    show (∃ l, ρ (aeval (D.eval2_pderiv_sum_smul_map ∘ co) (Function.extend e polynomial_bound_transform 0 l)) ≠ 0) ↔
      IsIntegrallyClosed (D.toFixedPairDecomposition.map ρ).ring ∧ Function.Injective (D.map ρ).val
    refine (exists_extend_iff e polynomial_bound_transform (fun P => ρ (aeval (D.eval2_pderiv_sum_smul_map ∘ co) P) ≠ 0) (by simp)).trans ?_
    rw [map_injective_iff_coordinate_separation finite_condition_of_radial_contraction finite_valuation_data D hvalid ρ]
    refine Iff.trans ?_ (and_congr h_loc_11649 (prod_sub_ne_zero_iff (k := 4 * g) fun i j => ρ (D.val i j)))
    simp only [heval, Prod.exists, mul_ne_zero_iff]
    exact ⟨fun ⟨l, c, h₁, h₂⟩ => ⟨⟨l, h₁⟩, c, h₂⟩, fun ⟨⟨l, h₁⟩, c, h₂⟩ => ⟨l, c, h₁, h₂⟩⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
