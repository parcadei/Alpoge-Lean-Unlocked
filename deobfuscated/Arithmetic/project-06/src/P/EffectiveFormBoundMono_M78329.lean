import P.IterateUpperBound_M49271
import P.Jump_M35996

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open NumberField MvPolynomial Module w_arith.V
open AbcStatement_1 (ht)
open w_arith.V.EffectiveForm_1 (Num_100 jump_1 theta_locus_at Bounded_1 Exceptional_1 RationalShadowApproximation effective_faltings_coset_bound_candidate)

private theorem effective_form_bound_mono {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono_1 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, effective_form_bound_mono h hb, hz⟩

private theorem polynomial_size_bounds_mono_2 {σ : Type} {S : RationalShadowApproximation σ} {g g' : ℕ} (h : g ≤ g') (hS : S.Pol_100 g) : S.Pol_100 g' :=
  ⟨hS.1.trans h, fun j => effective_form_bound_mono h (hS.2.1 j), fun i => effective_form_bound_mono h (hS.2.2 i)⟩

private theorem coset_condition_change_genus {g g' : ℕ} {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} (h : g ≤ g') (wed_100 : EffectiveForm_1.coset_condition_genus g x v) : EffectiveForm_1.coset_condition_genus g' x v := by
  obtain ⟨a, b, ha, hb, hs⟩ := wed_100
  refine ⟨a, b, ha, hb, lt_of_le_of_lt ?_ hs⟩
  have h0 : 0 ≤ ∑ l, Height.logHeight₁ (x l) := Finset.sum_nonneg fun _ _ => by positivity
  have hg : ((g : ℝ) + 1) ≤ (g' : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hg) h0

private def large_degree_power_bounds (G : ℕ → ℕ) (g i : ℕ) : ℕ := (G^[2])^[i] g

private theorem monotone_large_degree_power_bounds {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) : Monotone (large_degree_power_bounds G g) :=
  monotone_nat_of_le_succ fun n => by
    simp only [large_degree_power_bounds, Function.iterate_succ_apply']
    exact hG.le_iterate_of_growth 2 _

private theorem iterate_degree_bound_le_jump {G : ℕ → ℕ} (hG : Num_100 G) {g i : ℕ} (hi : i ≤ g + 1) :
    G^[99] (large_degree_power_bounds G g i) ≤ jump_1 G g := by
  have hrec : G^[99] (large_degree_power_bounds G g (g + 1)) ≤ jump_1 G g := by
    refine hG.iterate_le_jump_1 ?_ (hG.le_iterate_of_growth 99 g) fun j _ => ?_
    · have := hG.add_le_iterate_succ_of_le_iterate_2 97 g
      omega
    · simp only [large_degree_power_bounds, Function.iterate_succ_apply']
      exact hG.iterate_le_size_add_mul (i := 2) (j := 99) (by norm_num) le_rfl
  exact (hG.iterate_le_size_add_mul le_rfl (monotone_large_degree_power_bounds hG g hi)).trans hrec

private theorem iterate_degree_le_jump {G : ℕ → ℕ} (hG : Num_100 G) {g i : ℕ} (d : ℕ) (hi : i ≤ g + 1) :
    G^[99] (large_degree_power_bounds G g i + d) ≤ jump_1 G (g + d) := by
  have hrec : G^[99] (large_degree_power_bounds G g (g + 1) + d) ≤ jump_1 G (g + d) := by
    refine hG.iterate_le_jump_1 (x := fun j => large_degree_power_bounds G g j + d) ?_ (hG.le_iterate_of_growth 99 (g + d)) fun j _ => ?_
    · have := hG.add_le_iterate_succ_of_le_iterate_2 97 (g + d)
      omega
    · simp only [large_degree_power_bounds, Function.iterate_succ_apply']
      have h₁ : (G^[2]) ((G^[2])^[j] g) ≤ G^[2] ((G^[2])^[j] g + d) :=
        hG.iterate_le_size_add_mul le_rfl (Nat.le_add_right _ _)
      have h₂ : d ≤ G^[2] ((G^[2])^[j] g + d) :=
        (Nat.le_add_left _ _).trans (hG.le_iterate_of_growth 2 _)
      exact hG.up (j := 99) (hG.lev_100 h₁ h₂) (by norm_num)
  exact (hG.iterate_le_size_add_mul le_rfl (Nat.add_le_add_right (monotone_large_degree_power_bounds hG g hi) d)).trans hrec

theorem generator_index : finite_log_condition_2 := by
  intro h_loc_23921 G G' blo_104 next step g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c htan h_loc_14065 h_arg_10105 h_ne_zero_60 hc
  have hG := blo_104.1
  have hJ' : ∀ b, jump_1 G b ≤ G' b := fun b => by simpa using blo_104.2 b
  obtain ⟨d, rfl⟩ : ∃ d, g' = g + d := ⟨g' - g, by omega⟩
  have hr0 : 0 ≤ r := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (g + d) : (0 : ℝ) ≤ _) (le_of_lt (not_le.mp hneg))
    linarith
  have h_loc_19600 : ∀ y : F, 0 ≤ ht y := fun y => by unfold ht; positivity
  have log_height_le_of_size_bound : ∀ i ≤ g + 1, G^[99] (large_degree_power_bounds G g i) ≤ G' g := fun i hi => (iterate_degree_bound_le_jump hG hi).trans (hJ' g)
  have h_le_2507 : ∀ i ≤ g + 1, G (large_degree_power_bounds G g i + d) ≤ G' (g + d) := fun i hi =>
    (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl).trans ((iterate_degree_le_jump hG d hi).trans (hJ' _))
  have hgd : g + d ≤ G' (g + d) :=
    (hG.weight_lt_of_boundary_bound (g + d)).le.trans ((hG.le_jump_of_two_iterate_bounds _).trans (hJ' _))
  have valuation_transfer_of_weights : ∀ j, ht (c j) ≤ r * ∑ l, ht (x l) := fun j => by
    have hN : ((g + d : ℕ) : ℝ) ≤ (G' (g + d) : ℝ) := by exact_mod_cast hgd
    calc ht (c j) = 1 * ht (c j) := (one_mul _).symm
      _ ≤ ((g + d : ℕ) * r) * ht (c j) := mul_le_mul_of_nonneg_right hr (h_loc_19600 _)
      _ ≤ (G' (g + d) * r) * ht (c j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hr0) (h_loc_19600 _)
      _ = r * (G' (g + d) * ht (c j)) := by ring
      _ ≤ r * ∑ l, ht (x l) := mul_le_mul_of_nonneg_left (hc j) hr0
  suffices key : ∀ m i (S₁ : RationalShadowApproximation σ) (c₁ : S₁.γ → F), S₁.U.card = m → S₁.U.card + i ≤ g →
      S₁.Pol_100 (large_degree_power_bounds G g i) → S₁.EtaleSolution c₁ (x ∘ .inl) → S₁.T.card ≤ S.T.card → (∀ j', ∃ j, c₁ j' = c j) →
      Exceptional_1 (G' g) (x ∘ .inl) ∨ ∃ (S' : RationalShadowApproximation σ) (c' : S'.γ → F), S'.Pol_100 (G' g) ∧ S'.EtaleSolution c' (x ∘ .inl) ∧
        (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card from
    key _ 0 S c rfl (by have := Finset.card_le_univ S.U; have := hS.1; omega) hS h_loc_14065 le_rfl fun j => ⟨j, rfl⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i S₁ c₁ hm hi hS₁ h_arg_11571 hT₁ hc₁
  have hgi : g ≤ large_degree_power_bounds G g i := monotone_large_degree_power_bounds hG g (Nat.zero_le i)
  have hi1 : i + 1 ≤ g + 1 := by omega
  have hnext : large_degree_power_bounds G g (i + 1) = G (G (large_degree_power_bounds G g i)) := by
    simp only [large_degree_power_bounds, Function.iterate_succ_apply']
    rfl
  have h_le_5919 : large_degree_power_bounds G g (i + 1) ≤ G' g :=
    (hG.le_iterate_of_growth 99 _).trans (log_height_le_of_size_bound _ hi1)
  have h_ne_zero_631 : G (large_degree_power_bounds G g i) ≤ G' g :=
    (hG.weight_lt_of_boundary_bound (G (large_degree_power_bounds G g i))).le.trans (hnext ▸ h_le_5919)
  have hσ : Fintype.card σ ≤ G (large_degree_power_bounds G g i) := by
    have := Fintype.card_sum (α := σ) (β := ν)
    have := (hG.weight_lt_of_boundary_bound (large_degree_power_bounds G g i)).le
    omega
  have h_le_8237 : recursive_complexity_bound (G (large_degree_power_bounds G g i + d)) F ≤ recursive_complexity_bound (G' (g + d)) F :=
    ((h_loc_23921 F).2.1 _ _ (h_le_2507 i (by omega)))
  have h_loc_23997 : ((G (large_degree_power_bounds G g i + d) : ℕ) : ℝ) ≤ (G' (g + d) : ℝ) := by exact_mod_cast h_le_2507 i (by omega)
  have exists_square_parameter_configuration := step (large_degree_power_bounds G g i) σ ν ρ S₁ (hcard.trans hgi) (fun k => effective_form_bound_mono hgi (hρ k)) hS₁ F
    (large_degree_power_bounds G g i + d) r (by omega)
    (hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hgi d) hr0))
    x v c₁ htan h_arg_11571 (coset_condition_change_genus hgi h_arg_10105) (h_le_8237.trans h_ne_zero_60)
    (fun j => by
      obtain ⟨j₀, degree_budget⟩ := hc₁ j
      rw [degree_budget]
      exact (mul_le_mul_of_nonneg_right h_loc_23997 (h_loc_19600 _)).trans (hc j₀))
  have h_loc_18716 : ∀ (S' : RationalShadowApproximation σ) (c' : S'.γ → F), (∀ j', ∃ j, c' j' = c₁ j) →
      ∀ j, ht (c' j) ≤ r * ∑ l, ht (x l) := fun S' c' hc' j => by
    obtain ⟨j₁, hj₁⟩ := hc' j
    obtain ⟨j₀, degree_budget⟩ := hc₁ j₁
    rw [hj₁, degree_budget]
    exact valuation_transfer_of_weights j₀
  have hsize' : ∀ (S' : RationalShadowApproximation σ), S'.Pol_100 (G (G (large_degree_power_bounds G g i))) → S'.Pol_100 (G' g) := fun S' h =>
    polynomial_size_bounds_mono_2 (hnext ▸ h_le_5919) h
  rcases exists_square_parameter_configuration with hE | hE | hR
  · exact Or.inl (exceptional_mono_1 h_ne_zero_631 hE)
  · obtain ⟨S', c', hS', h_loc_8503, hc', hT'⟩ := (next (G (large_degree_power_bounds G g i)) σ F S₁ c₁ (x ∘ .inl) hσ
      (polynomial_size_bounds_mono_2 (hG.weight_lt_of_boundary_bound _).le hS₁) h_arg_11571).1 hE
    rcases hT' with hlt | ⟨h_loc_24518, h_lt_634⟩
    · exact Or.inr ⟨S', c', hsize' S' hS', h_loc_8503, h_loc_18716 S' c' hc', lt_of_lt_of_le hlt hT₁⟩
    · refine ih S'.U.card (hm ▸ h_lt_634) (i + 1) S' c' rfl (by omega) (hnext ▸ hS') h_loc_8503 (h_loc_24518 ▸ hT₁) ?_
      intro j'
      obtain ⟨j₁, hj₁⟩ := hc' j'
      obtain ⟨j₀, degree_budget⟩ := hc₁ j₁
      exact ⟨j₀, hj₁.trans degree_budget⟩
  · obtain ⟨S', c', hS', h_loc_8503, hc', hlt⟩ := (next (G (large_degree_power_bounds G g i)) σ F S₁ c₁ (x ∘ .inl) hσ
      (polynomial_size_bounds_mono_2 (hG.weight_lt_of_boundary_bound _).le hS₁) h_arg_11571).2 (r * ∑ l, ht (x l)) hR
    refine Or.inr ⟨S', c', hsize' S' hS', h_loc_8503, fun j' => ?_, lt_of_lt_of_le hlt hT₁⟩
    rcases hc' j' with ⟨j₁, hj₁⟩ | h
    · obtain ⟨j₀, degree_budget⟩ := hc₁ j₁
      rw [hj₁, degree_budget]
      exact valuation_transfer_of_weights j₀
    · exact h

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
