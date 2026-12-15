module
public import P.ResidueEvaluationCondition_M28601
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1
open Fintype (card)

section Eval
variable {γ σ : Type} {s : ℕ}

private def extend_variable_embedding (e : Fin s ↪ σ) : γ ⊕ Fin s → σ ⊕ γ ⊕ Bool :=
  Sum.elim (fun k => .inr (.inl k)) fun j => .inl (e j)

private def embedded_polynomial_substitution (e : Fin s ↪ σ) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ :=
  q.eval₂ (rename (extend_variable_embedding e)).toRingHom (X (.inr (.inr true)))

private theorem eval_nested_polynomial_reindex {S : Type} [CommRing S] (e : Fin s ↪ σ) (x : σ → S) (c : γ → S) (ϑ y : S)
    (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (embedded_polynomial_substitution e q) = eval_polynomial_mv_polynomial c (x ∘ e) ϑ q := by
  unfold embedded_polynomial_substitution eval_polynomial_mv_polynomial
  refine (Polynomial.hom_eval₂ q (rename (extend_variable_embedding e)).toRingHom
    (aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y))).toRingHom (X (.inr (.inr true)))).trans ?_
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro n
      simp [eval_nested_mv_polynomial]
    · intro i
      cases i <;> simp [eval_nested_mv_polynomial, extend_variable_embedding]
  · simp

private theorem bounded_of_height_bound (e : Fin s ↪ σ) {b : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hq : height_polynomial_bound b q) : Bounded_1 (3 * b + 1) (embedded_polynomial_substitution e q) := by
  unfold embedded_polynomial_substitution
  rw [Polynomial.eval₂_eq_sum_range]
  have h := bounded_sum_of_card_le_pow_two (g := 2 * b) (Finset.range (q.natDegree + 1))
    (fun i => (rename (extend_variable_embedding e)).toRingHom (q.coeff i) * X (.inr (.inr true)) ^ i) fun i hi => by
      have hi' : i ≤ b := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq.1
      exact effective_form_bound_mono (by omega) (mv_polynomial_mul_bounded_add (bounded_rename_of_le (hq.2 i) (extend_variable_embedding e))
        (bounded_pow_1 (degree_coeff_bound_variable (σ := σ ⊕ γ ⊕ Bool) (.inr (.inr true))) i))
  rw [Finset.card_range] at h
  exact effective_form_bound_mono (by have := hq.1; omega) h

end Eval

private theorem height_polynomial_bound_mono {τ : Type} {b b' : ℕ} {q : Polynomial (MvPolynomial τ ℤ)} (h : b ≤ b')
    (hq : height_polynomial_bound b q) : height_polynomial_bound b' q :=
  ⟨hq.1.trans h, fun k => effective_form_bound_mono h (hq.2 k)⟩

private theorem height_polynomial_bound_derivative {τ : Type} {b : ℕ} {q : Polynomial (MvPolynomial τ ℤ)}
    (hq : height_polynomial_bound b q) : height_polynomial_bound (2 * b) (Polynomial.derivative q) := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ b
  · have hn : ((k : ℤ) + 1).natAbs ≤ 2 ^ b := by
      have : ((k : ℤ) + 1).natAbs = k + 1 := by omega
      rw [this]
      exact hk.trans Nat.lt_two_pow_self.le
    have hC : ((k : MvPolynomial τ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
    rw [hC, two_mul]
    exact mv_polynomial_mul_bounded_add (hq.2 (k + 1)) (bounded_int_const hn)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hq.1; omega), zero_mul]
    exact bounded_zero_1 _

private theorem le_majorant_of_le_pow_1 {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold power_growth_bound
  exact (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)

private theorem le_majorant_of_le_quadratic {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b n : ℕ) (hn : n ≤ 8 * (a + b + 2) ^ 2) :
    n ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold power_growth_bound
  have h_loc_9582 : 8 ≤ (a + b + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  calc n ≤ 8 * (a + b + 2) ^ 2 := hn
    _ ≤ (a + b + 2) ^ 3 * (a + b + 2) ^ 2 := Nat.mul_le_mul_right _ h_loc_9582
    _ = (a + b + 2) ^ 5 := by ring
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by omega : 5 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _))

private theorem majorant_twice_le_nine_iterates {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : G (G b) ≤ G^[9] b := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun x => le_majorant_of_le_pow_1 hG x
  have h7 : b ≤ G^[7] b := Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 7 b
  have h := (hG.1.iterate 2) h7
  rw [← Function.iterate_add_apply] at h
  simpa using h

section MonicPolynomialSystem
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r : ℕ}
  (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))

omit [Fintype γ] [DecidableEq σ] in
private theorem map_quadratic_form (c : γ → S) (t : Fin s → S) (ϑ : S) :
    𝒮.Regular_1 c t ϑ ↔ eval_polynomial_mv_polynomial c t ϑ 𝒮.W = 0 ∧ eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative 𝒮.W) *
      ∏ l, (eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) * eval_polynomial_mv_polynomial c t ϑ 𝒮.B) ≠ 0 := by
  simp only [MonicPolynomialSystem.Regular_1, MonicPolynomialSystem.exists_geometric_bound_of_generators, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    true_implies, div_ne_zero_iff]

private def embed_auxiliary_variables : γ ⊕ Empty → σ ⊕ γ ⊕ Bool := Sum.elim (fun k => .inr (.inl k)) Empty.elim

private def renamed_polynomial_family (e : Fin s ↪ σ) {J : Type} {κ : J → Type} (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) :
    (Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ → MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ
  | .inl ⟨j, i⟩ => rename embed_auxiliary_variables (Y j i)
  | .inr (.inl _) => embedded_polynomial_substitution e 𝒮.W
  | .inr (.inr (.inl _)) => X (.inr (.inr false)) *
      (embedded_polynomial_substitution e (Polynomial.derivative 𝒮.W) * ∏ l, (embedded_polynomial_substitution e (𝒮.A l) * embedded_polynomial_substitution e 𝒮.B)) - 1
  | .inr (.inr (.inr l)) => embedded_polynomial_substitution e 𝒮.B * X (.inl l) - embedded_polynomial_substitution e (𝒮.A (.inl l))

omit [Fintype γ] [DecidableEq σ] in
private theorem auxiliary_equations_iff (e : Fin s ↪ σ) {J : Type} {κ : J → Type}
    (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) (x : σ → S) (c : γ → S) (ϑ y : S) :
    (∀ i, aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (renamed_polynomial_family 𝒮 e Y i) = 0) ↔
      (∀ j i, aeval (Sum.elim c (Empty.elim : Empty → S)) (Y j i) = 0) ∧ eval_polynomial_mv_polynomial c (x ∘ e) ϑ 𝒮.W = 0 ∧
        y * (eval_polynomial_mv_polynomial c (x ∘ e) ϑ (Polynomial.derivative 𝒮.W) *
          ∏ l, (eval_polynomial_mv_polynomial c (x ∘ e) ϑ (𝒮.A l) * eval_polynomial_mv_polynomial c (x ∘ e) ϑ 𝒮.B)) = 1 ∧
        ∀ l, eval_polynomial_mv_polynomial c (x ∘ e) ϑ 𝒮.B * x l = eval_polynomial_mv_polynomial c (x ∘ e) ϑ (𝒮.A (.inl l)) := by
  have to_homogeneous_elimination_data : Sum.elim x (Sum.elim c fun b => cond b ϑ y) ∘ embed_auxiliary_variables = Sum.elim c (Empty.elim : Empty → S) := by
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim
  simp only [Sum.forall, Sigma.forall, renamed_polynomial_family, aeval_rename, to_homogeneous_elimination_data, eval_nested_polynomial_reindex, map_sub, map_mul, map_prod,
    aeval_X, map_one, sub_eq_zero, Sum.elim_inl, Sum.elim_inr, Bool.cond_false, forall_const]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
private theorem regular_specialization_criterion (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ) {J : Type}
    {D P : J → Polynomial (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)}
    (hN : ∀ (S : Type) [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S),
      ((𝒮.Regular_1 c t ϑ → (∀ i, aeval (𝒮.exists_geometric_bound_of_generators c t ϑ) (ρ i) = 0) ∧ ∀ j, 𝒮.exists_geometric_bound_of_generators c t ϑ (.inl (e j)) = t j) ↔
        ∀ j, eval_polynomial_mv_polynomial c t ϑ 𝒮.W = 0 → eval_polynomial_mv_polynomial (Sum.elim c Empty.elim) t ϑ (D j) ≠ 0 →
          eval_polynomial_mv_polynomial (Sum.elim c Empty.elim) t ϑ (P j) = 0))
    {κ : J → Type} (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ)
    (hY : ∀ j (S : Type) [Field S] (c : γ → S) (u : Empty → S),
      ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        eval_polynomial_mv_polynomial (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → eval_polynomial_mv_polynomial (algebraMap S S' ∘ Sum.elim c u) t ϑ (D j) ≠ 0 →
          eval_polynomial_mv_polynomial (algebraMap S S' ∘ Sum.elim c u) t ϑ (P j) = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y j i) = 0))
    (c : γ → S) :
    𝒮.theta_value_entry_nonvanishing ρ c e ↔ ∀ j i, aeval (Sum.elim c (Empty.elim : Empty → S)) (Y j i) = 0 := by
  have hc : ∀ (S' : Type) [Field S'] [Algebra S S'],
      algebraMap S S' ∘ Sum.elim c (Empty.elim : Empty → S) = Sum.elim (algebraMap S S' ∘ c) Empty.elim := by
    intro S' _ _
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim
  constructor
  · intro hV j
    refine (hY j S c Empty.elim).mp fun S' _ _ t ϑ hW hD => ?_
    rw [hc] at hD ⊢
    exact (hN S' _ t ϑ).mp (hV S' t ϑ) j hW hD
  · intro h S' _ _ t ϑ
    refine (hN S' _ t ϑ).mpr fun j hW hD => ?_
    have := (hY j S c Empty.elim).mpr (h j) S' t ϑ hW
    rw [hc] at this
    exact this hD

private theorem bounded_sub_one {τ : Type} {n : ℕ} {F : MvPolynomial τ ℤ} (h : Bounded_1 n F) :
    Bounded_1 (n + 1) (F - 1) := by
  rw [sub_eq_add_neg, ← map_one C]
  exact bounded_add_2 h (bounded_neg (bounded_int_const (by simp [Nat.one_le_two_pow])))

omit [DecidableEq σ] in
private theorem polynomial_family_size_majorant (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {a g : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G)
    (hσ : card σ + r ≤ a) (hsize : 𝒮.Pol_100 ρ g) (e : Fin s ↪ σ) {J : Type} {κ : J → Type}
    (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) (hY : ∀ j i, Bounded_1 ((G g + 2) ^ 4) (Y j i))
    (i : (Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ) : Bounded_1 (G (G g)) (renamed_polynomial_family 𝒮 e Y i) := by
  have hW := bounded_of_height_bound e hsize.2.1
  have hB := bounded_of_height_bound e hsize.2.2.1
  have hA := fun l => bounded_of_height_bound e (hsize.2.2.2.1 l)
  have h_le_5658 := le_majorant_of_le_pow_1 hG (G g)
  have hm : (card σ + r) * (6 * g + 2) ≤ a * (6 * g + 2) := Nat.mul_le_mul_right _ hσ
  rcases i with ⟨j, i⟩ | _ | _ | l
  · refine effective_form_bound_mono ?_ (bounded_rename_of_le (hY j i) embed_auxiliary_variables)
    refine le_trans ?_ (hG.2 (G g))
    unfold power_growth_bound
    exact (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega)
      ((by omega : 4 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _)))
  · exact effective_form_bound_mono ((le_majorant_of_le_quadratic hG g _ (by nlinarith)).trans h_le_5658) hW
  · have height_bound_prod := bounded_finset_prod Finset.univ _ fun l _ => mv_polynomial_mul_bounded_add (hA l) hB
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at height_bound_prod
    have h := bounded_sub_one (mv_polynomial_mul_bounded_add (degree_coeff_bound_variable (.inr (.inr false)))
      (mv_polynomial_mul_bounded_add (bounded_of_height_bound e (height_polynomial_bound_derivative hsize.2.1)) height_bound_prod))
    exact effective_form_bound_mono ((le_majorant_of_le_quadratic hG g _ (by nlinarith)).trans h_le_5658) h
  · have h := mv_polynomial_mul_bounded_add hB (degree_coeff_bound_variable (σ := σ ⊕ γ ⊕ Bool) (.inl l))
    rw [renamed_polynomial_family, sub_eq_add_neg]
    have h' := bounded_add_2 h (bounded_neg (effective_form_bound_mono (Nat.le_succ _) (hA (.inl l))))
    exact effective_form_bound_mono ((le_majorant_of_le_quadratic hG g _ (by nlinarith)).trans h_le_5658) h'

end MonicPolynomialSystem

theorem polynomial_validity_condition : integral_extension_of_siegel_generator_step := by
  intro hRoot h_loc_20711 a G G' h_loc_22189 γ σ _ _ _ s r g 𝒮 ρ e hσ hsize
  obtain ⟨hG, hG'⟩ := h_loc_22189
  obtain ⟨J, _, D, P, h_loc_19178, hN⟩ := h_loc_20711 a G hG γ σ s r g 𝒮 ρ e hσ hsize
  have hR : ∀ j, ∃ (κ : Type) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ Empty) ℤ),
      (∀ i, Bounded_1 ((G g + 2) ^ 4) (Y i)) ∧ ∀ (S : Type) [Field S] (c : γ → S) (u : Empty → S),
        ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
          eval_polynomial_mv_polynomial (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → eval_polynomial_mv_polynomial (algebraMap S S' ∘ Sum.elim c u) t ϑ (D j) ≠ 0 →
            eval_polynomial_mv_polynomial (algebraMap S S' ∘ Sum.elim c u) t ϑ (P j) = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y i) = 0) :=
    fun j => hRoot γ Empty s (G g) 𝒮.W (D j) (P j) 𝒮.monic
      (height_polynomial_bound_mono (le_majorant_of_le_pow_1 hG g) hsize.2.1) (h_loc_19178 j).1 (h_loc_19178 j).2
  choose κ hκ Y h_le_854 hY using hR
  refine ⟨(Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ, inferInstance, renamed_polynomial_family 𝒮 e Y,
    fun i => effective_form_bound_mono ((majorant_twice_le_nine_iterates hG g).trans (hG' g)) (polynomial_family_size_majorant 𝒮 ρ hG hσ hsize e Y h_le_854 i),
    fun S _ _ x c ϑ => ?_⟩
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨h1, h2, h3, h4⟩ := (auxiliary_equations_iff 𝒮 e Y x c ϑ y).mp h
    have hreg : 𝒮.Regular_1 c (x ∘ e) ϑ := (map_quadratic_form 𝒮 c (x ∘ e) ϑ).mpr ⟨h2, right_ne_zero_of_mul_eq_one h3⟩
    refine ⟨(regular_specialization_criterion 𝒮 ρ e hN Y hY c).mpr h1, hreg, funext fun l => ?_⟩
    have hB : eval_polynomial_mv_polynomial c (x ∘ e) ϑ 𝒮.B ≠ 0 := (div_ne_zero_iff.mp (hreg.2.2 (.inl l))).2
    simp only [Function.comp_apply, MonicPolynomialSystem.exists_geometric_bound_of_generators]
    rw [div_eq_iff hB, ← h4 l, mul_comm]
  · rintro ⟨hV, hreg, hx⟩
    obtain ⟨h2, hD⟩ := (map_quadratic_form 𝒮 c (x ∘ e) ϑ).mp hreg
    refine ⟨_, (auxiliary_equations_iff 𝒮 e Y x c ϑ _).mpr
      ⟨(regular_specialization_criterion 𝒮 ρ e hN Y hY c).mp hV, h2, inv_mul_cancel₀ hD, fun l => ?_⟩⟩
    have hB : eval_polynomial_mv_polynomial c (x ∘ e) ϑ 𝒮.B ≠ 0 := (div_ne_zero_iff.mp (hreg.2.2 (.inl l))).2
    rw [← congrFun hx l]
    simp only [Function.comp_apply, MonicPolynomialSystem.exists_geometric_bound_of_generators]
    field_simp

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
