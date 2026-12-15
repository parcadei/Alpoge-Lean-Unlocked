module
public import P.CutOutInWeight_M70309
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.polynomial_relation_condition_1
open AbcStatement_1 NumberField MvPolynomial Module

private theorem effective_form_bound_mono {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded_1 e P) :
    Bounded_1 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

private theorem coset_condition_change_genus {g g' : ℕ} {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} (h : g ≤ g') (hV : coset_condition_genus g x v) : coset_condition_genus g' x v := by
  obtain ⟨a, b, ha, hb, hlt⟩ := hV
  refine ⟨a, b, ha, hb, lt_of_le_of_lt ?_ hlt⟩
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun l _ => Height.zero_le_logHeight₁ (x l))
  gcongr

private def extend_shadow_approximation (σ : Type) [Fintype σ] : RationalShadowApproximation σ where
  γ := Empty
  U := ∅
  H := fun _ => 0
  T := Finset.univ
  R := fun _ => 0

private theorem size_bounds_extend_shadow (σ : Type) [Fintype σ] (g : ℕ) : (extend_shadow_approximation σ).Pol_100 g :=
  ⟨by show Fintype.card Empty ≤ g; rw [Fintype.card_eq_zero]; exact Nat.zero_le g, fun j => j.elim, fun _ => ⟨by simp [extend_shadow_approximation], by simp [extend_shadow_approximation]⟩⟩

private theorem etale_solution_shadow_extension {σ F : Type} [Fintype σ] [Field F] (t : σ → F) :
    (extend_shadow_approximation σ).EtaleSolution (fun j => j.elim) t :=
  ⟨⟨fun i => i.elim, fun _ _ _ => funext fun i => i.elim⟩,
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ wed_100 _ => funext fun l => wed_100 l (Finset.mem_univ l)⟩⟩

private theorem iterate_add_le_jump {G : ℕ → ℕ} (hG : Num_100 G) {g d k : ℕ} (hk : k ≤ g) :
    G^[k + 1] (G^[g] g + d) ≤ jump_1 G (g + d) := by
  have h1 : G^[g] g + d ≤ G^[g + 1] (g + d) :=
    hG.lev_100 (hG.iterate_le_size_add_mul le_rfl (Nat.le_add_right g d)) ((Nat.le_add_left d g).trans (hG.le_iterate_of_growth g _))
  refine (hG.iterate_le_iterate_add_1 (k + 1) h1).trans (hG.iterate_le_jump_2 ?_)
  have h2 : (g + d + 1) + (g + d + 1) ≤ G^[2] (g + d) :=
    hG.lev_100 (by rw [Function.iterate_one]; exact hG.weight_lt_of_boundary_bound (g + d))
      (by rw [Function.iterate_one]; exact hG.weight_lt_of_boundary_bound (g + d))
  have h3 : G^[2] (g + d) ≤ G^[99] (g + d) := hG.iterate_le_size_add_mul (by norm_num) le_rfl
  omega

private theorem iterate_window_le_jump {G : ℕ → ℕ} (hG : Num_100 G) {g i : ℕ} (hi : i ≤ g) :
    G^[i + 1] g ≤ jump_1 G g :=
  hG.iterate_le_jump_2 (by have := hG.add_le_iterate_succ_of_le_iterate_2 99 g; omega)

theorem effective_coset_bound_of_vojta_and_iterate : intermediate_field_degree_condition_8 := by
  intro G G' blo_104 level g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hT hV hH
  have hG := blo_104.1
  have h_le_5336 : ∀ b, jump_1 G b ≤ G' b := fun b => by simpa using blo_104.2 b
  have hD : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have := Real.log_nonneg h1
    linarith
  have hσ : Fintype.card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  obtain ⟨E, hE⟩ : ∃ E, E = G^[g] g + finrank ℚ F := ⟨_, rfl⟩
  have hm : ∀ k ≤ g, (G (G^[k] E) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) := fun k hk => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hD) hH
    have : G (G^[k] E) ≤ G' (g + finrank ℚ F) := by
      rw [← Function.iterate_succ_apply' G k E, hE]; exact (iterate_add_le_jump hG hk).trans (h_le_5336 _)
    exact_mod_cast this
  have hpos : ∀ k, (0 : ℝ) < G^[k] E := fun k => by
    have := hG.le_iterate_of_growth k E
    exact_mod_cast (show 0 < G^[k] E by omega)
  have step : ∀ (k i : ℕ) (S : RationalShadowApproximation σ) (c : S.γ → F), k ≤ g → i + S.T.card ≤ g → S.Pol_100 (G^[i] g) →
      S.EtaleSolution c (x ∘ .inl) → (∀ j, G (G^[k] E) * ht (c j) ≤ ∑ l, ht (x l)) →
      Exceptional_1 (G^[i + 1] g) (x ∘ .inl) ∨ ∃ (S' : RationalShadowApproximation σ) (c' : S'.γ → F), S'.Pol_100 (G^[i + 1] g) ∧
        S'.EtaleSolution c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ 1 / (G^[k] E : ℝ) * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card := by
    intro k i S c hk hi hS hc hcj
    have hgi : g ≤ G^[i] g := hG.le_iterate_of_growth i g
    have hd' : G^[i] g + finrank ℚ F ≤ G^[k] E :=
      hE ▸ (Nat.add_le_add_right (hG.iterate_le_size_add_mul (by omega) le_rfl) _).trans (hG.le_iterate_of_growth k _)
    have hr : (1 : ℝ) ≤ (G^[k] E : ℕ) * (1 / (G^[k] E : ℝ)) := by rw [mul_one_div_cancel (hpos k).ne']
    rw [Function.iterate_succ_apply']
    exact level (G^[i] g) σ ν ρ S (hcard.trans hgi) (fun l => effective_form_bound_mono hgi (hρ l)) hS F (G^[k] E) _ hd' hr
      x v c hT hc (coset_condition_change_genus hgi hV) (hm k hk) hcj
  have key : ∀ (k i : ℕ) (S : RationalShadowApproximation σ) (c : S.γ → F), k ≤ g → S.T.card ≤ k → i + S.T.card ≤ g →
      S.Pol_100 (G^[i] g) → S.EtaleSolution c (x ∘ .inl) → (∀ j, G (G^[k] E) * ht (c j) ≤ ∑ l, ht (x l)) →
      Exceptional_1 (G^[g + 1] g) (x ∘ .inl) := by
    intro k
    induction k with
    | zero =>
      intro i S c hk adj_101 hi hS hc hcj
      rcases step 0 i S c hk hi hS hc hcj with h | ⟨S', c', -, -, -, hlt⟩
      · exact exceptional_mono_1 (hG.iterate_le_size_add_mul (by omega) le_rfl) h
      · omega
    | succ k ih =>
      intro i S c hk h_mem_1604 hi hS hc hcj
      rcases step (k + 1) i S c hk hi hS hc hcj with h | ⟨S', c', hS', hc', h_lt_1152, hlt⟩
      · exact exceptional_mono_1 (hG.iterate_le_size_add_mul (by omega) le_rfl) h
      refine ih (i + 1) S' c' (by omega) (by omega) (by omega) hS' hc' fun j => ?_
      have eva_108 := (hpos (k + 1)).ne'
      rw [← Function.iterate_succ_apply' G k E]
      calc (G^[k + 1] E : ℝ) * ht (c' j) ≤ (G^[k + 1] E : ℝ) * (1 / (G^[k + 1] E : ℝ) * ∑ l, ht (x l)) :=
            mul_le_mul_of_nonneg_left (h_lt_1152 j) (hpos _).le
        _ = ∑ l, ht (x l) := by field_simp
  have h0 := key (Fintype.card σ) 0 (extend_shadow_approximation σ) (fun j => j.elim) hσ (by simp [extend_shadow_approximation])
    (by simpa [extend_shadow_approximation] using hσ) (size_bounds_extend_shadow σ _) (etale_solution_shadow_extension _) (fun j => j.elim)
  exact exceptional_mono_1 ((iterate_window_le_jump hG le_rfl).trans (h_le_5336 g)) h0

end w_arith.V.EffectiveForm_1.polynomial_relation_condition_1
