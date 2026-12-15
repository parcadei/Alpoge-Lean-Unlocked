module
public import P.CutOutInWeight_M70309

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.polynomial_relation_condition_1
open AbcStatement_1 NumberField Height MvPolynomial Module

variable {G : ℕ → ℕ}

private lemma three_mul_add_three_le_window (hG : Num_100 G) (b : ℕ) : 3 * b + 3 ≤ G b :=
  calc 3 * b + 3 ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private lemma maj_100 (hG : Num_100 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le
    (fun b ↦ show b ≤ G b by have := three_mul_add_three_le_window hG b; omega) h b

private lemma add_le_iterate_succ_of_le_iterate (hG : Num_100 G) {x y n b : ℕ} (hx : x ≤ G^[n] b)
    (hy : y ≤ G^[n] b) : x + y ≤ G^[n + 1] b := by
  rw [Function.iterate_succ_apply']
  have := three_mul_add_three_le_window hG (G^[n] b)
  omega

private def iterate_growth_bound (G : ℕ → ℕ) (E d : ℕ) : ℕ → ℕ
  | 0 => 1
  | s + 1 => G (E + d + iterate_growth_bound G E d s)

private lemma depth_bound_pos (hG : Num_100 G) (E d s : ℕ) : 0 < iterate_growth_bound G E d s := by
  cases s with
  | zero => exact Nat.one_pos
  | succ s =>
    change 0 < G (E + d + iterate_growth_bound G E d s)
    have := three_mul_add_three_le_window hG (E + d + iterate_growth_bound G E d s)
    omega

private lemma depth_bound_monotone (hG : Num_100 G) (E d : ℕ) : Monotone (iterate_growth_bound G E d) :=
  monotone_nat_of_le_succ fun s ↦ show iterate_growth_bound G E d s ≤ G (E + d + iterate_growth_bound G E d s) by
    have := three_mul_add_three_le_window hG (E + d + iterate_growth_bound G E d s)
    omega

private lemma depth_bound_le_iterate (hG : Num_100 G) {E d B N : ℕ} (hE : E + d + 1 ≤ G^[N] B) (s : ℕ) :
    E + d + iterate_growth_bound G E d s ≤ G^[N + 2 * s] B := by
  induction s with
  | zero => simpa [iterate_growth_bound] using hE
  | succ s ih =>
    have h₁ : G (E + d + iterate_growth_bound G E d s) ≤ G^[N + 2 * s + 1] B := by
      rw [Function.iterate_succ_apply']
      exact hG.1 ih
    have h₂ : E + d ≤ G^[N + 2 * s + 1] B :=
      (Nat.le_add_right _ _).trans (ih.trans (maj_100 hG (by omega) B))
    rw [show N + 2 * (s + 1) = N + 2 * s + 1 + 1 by ring]
    exact add_le_iterate_succ_of_le_iterate hG h₂ h₁

private lemma depth_bound_le_majorant {G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') {K g d : ℕ} (hK : K ≤ g) :
    iterate_growth_bound G (G^[K + 1] g) d (K + 1) ≤ G' (g + d) := by
  have hG := blo_104.1
  have h₀ := three_mul_add_three_le_window hG (g + d)
  have h₁ : G^[K + 1] g ≤ G^[K + 1] (g + d) := hG.1.iterate _ (Nat.le_add_right g d)
  have h₂ : G (g + d) ≤ G^[K + 1] (g + d) := maj_100 hG (by omega : 1 ≤ K + 1) _
  have hE : G^[K + 1] g + d + 1 ≤ G^[K + 1 + 1] (g + d) := by
    rw [add_assoc]
    exact add_le_iterate_succ_of_le_iterate hG h₁ (by omega)
  have h₃ : G (g + d) ≤ G^[99] (g + d) := maj_100 hG (by norm_num : 1 ≤ 99) _
  calc iterate_growth_bound G (G^[K + 1] g) d (K + 1)
      = G (G^[K + 1] g + d + iterate_growth_bound G (G^[K + 1] g) d K) := rfl
    _ ≤ G (G^[K + 1 + 1 + 2 * K] (g + d)) := hG.1 (depth_bound_le_iterate hG hE K)
    _ = G^[K + 1 + 1 + 2 * K + 1] (g + d) := (Function.iterate_succ_apply' G _ _).symm
    _ ≤ G^[G^[99] (g + d)] (g + d) := maj_100 hG (by omega) _
    _ ≤ G' (g + d) := blo_104.2 _

private lemma effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P)
    (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F}
    (h : Exceptional_1 e t) (he : e ≤ e') : Exceptional_1 e' t := by
  obtain ⟨H, h₀, hb, hz⟩ := h
  exact ⟨H, h₀, effective_form_bound_mono hb he, hz⟩

private lemma coset_condition_change_genus {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} {g a : ℕ} (h : coset_condition_genus g x v) (hga : g ≤ a) :
    coset_condition_genus a x v := by
  obtain ⟨α, β, hα, hβ, hlt⟩ := h
  refine ⟨α, β, hα, hβ, lt_of_le_of_lt ?_ hlt⟩
  have hsum : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ ↦ zero_le_logHeight₁ (x l)
  gcongr

private def canonical_rational_shadow (σ : Type) [Fintype σ] : RationalShadowApproximation σ where
  γ := Empty
  U := ∅
  H := Empty.elim
  T := Finset.univ
  R := fun _ ↦ 0

private lemma trivial_system_size_bounds (σ : Type) [Fintype σ] (g : ℕ) : (canonical_rational_shadow σ).Pol_100 g :=
  ⟨(Fintype.card_eq_zero_iff.mpr ⟨nofun⟩).trans_le (Nat.zero_le g), nofun,
    fun _ ↦ by simp [canonical_rational_shadow, Bounded_1]⟩

private lemma trivial_system_etale_solution {σ F : Type} [Fintype σ] [Field F] (t : σ → F) :
    (canonical_rational_shadow σ).EtaleSolution Empty.elim t :=
  ⟨⟨nofun, fun _ _ _ ↦ funext nofun⟩,
    ⟨fun i hi ↦ absurd (Finset.mem_univ i) hi,
      fun _ wed_100 _ ↦ funext fun l ↦ wed_100 l (Finset.mem_univ l)⟩⟩

theorem effective_coset_bound_of_vojta_and_iterate : intermediate_field_degree_condition_8 := by
  intro G G' blo_104 level g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hx h_arg_10105 h_loc_15676
  have hG := blo_104.1
  obtain ⟨K, hK⟩ : ∃ K, Fintype.card σ = K := ⟨_, rfl⟩
  have h_le_2524 : K ≤ g := by
    have : Fintype.card (σ ⊕ ν) = Fintype.card σ + Fintype.card ν := Fintype.card_sum
    omega
  obtain ⟨E, hE⟩ : ∃ E, G^[K + 1] g = E := ⟨_, rfl⟩
  have h_lt_1275 : E ≤ G' g := by
    have h₁ := three_mul_add_three_le_window hG g
    have h₂ : G g ≤ G^[99] g := maj_100 hG (by norm_num : 1 ≤ 99) g
    rw [← hE]
    exact (maj_100 hG (by omega : K + 1 ≤ G^[99] g) g).trans (blo_104.2 g)
  have exh_100 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hsucc : ∀ s, iterate_growth_bound G E (finrank ℚ F) (s + 1) =
      G (E + finrank ℚ F + iterate_growth_bound G E (finrank ℚ F) s) := fun _ ↦ rfl
  have hpos := depth_bound_pos hG E (finrank ℚ F)
  have hmono := depth_bound_monotone hG E (finrank ℚ F)
  have htop : iterate_growth_bound G E (finrank ℚ F) (K + 1) ≤ G' (g + finrank ℚ F) := by
    rw [← hE]
    exact depth_bound_le_majorant blo_104 h_le_2524
  generalize iterate_growth_bound G E (finrank ℚ F) = m at hsucc hpos hmono htop
  have step : ∀ s a (S : RationalShadowApproximation σ) (c : S.γ → F), s ≤ K → g ≤ a → G^[s + 1] a ≤ E → S.Pol_100 a →
      S.EtaleSolution c (x ∘ .inl) → (∀ j, (m (s + 1) : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      Exceptional_1 (G' g) (x ∘ .inl) ∨ ∃ (S' : RationalShadowApproximation σ) (c' : S'.γ → F), S'.Pol_100 (G a) ∧
        S'.EtaleSolution c' (x ∘ .inl) ∧ (∀ j, (m s : ℝ) * ht (c' j) ≤ ∑ l, ht (x l)) ∧
        S'.T.card < S.T.card := by
    intro s a S c hs hga h_mem_2379 hS hc h_loc_16179
    rw [hsucc] at h_loc_16179
    have hm : (0 : ℝ) < m s := by exact_mod_cast hpos s
    have h_le_2828 : a ≤ E := (maj_100 hG (Nat.zero_le _) a).trans h_mem_2379
    have hr : (1 : ℝ) ≤ ((E + finrank ℚ F + m s : ℕ) : ℝ) * (1 / m s) := by
      rw [mul_one_div, one_le_div hm]
      exact_mod_cast Nat.le_add_left _ _
    have hdisc : (G (E + finrank ℚ F + m s) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
        ∑ l, ht (x l) := by
      refine (mul_le_mul_of_nonneg_right ?_ exh_100).trans h_loc_15676
      rw [← hsucc]
      exact_mod_cast (hmono (by omega : s + 1 ≤ K + 1)).trans htop
    rcases level a σ ν ρ S (by omega) (fun i ↦ effective_form_bound_mono (hρ i) hga) hS F
        (E + finrank ℚ F + m s) (1 / m s) (by omega) hr x v c hx hc (coset_condition_change_genus h_arg_10105 hga)
        hdisc h_loc_16179 with h | ⟨S', c', hS', hc', h_loc_19600, hT⟩
    · exact .inl (exceptional_mono_1 h
        ((maj_100 hG (by omega : 1 ≤ s + 1) a).trans (h_mem_2379.trans h_lt_1275)))
    · refine .inr ⟨S', c', hS', hc', fun j ↦ ?_, hT⟩
      calc (m s : ℝ) * ht (c' j) ≤ m s * (1 / m s * ∑ l, ht (x l)) := by gcongr; exact h_loc_19600 j
        _ = ∑ l, ht (x l) := by field_simp
  have key : ∀ s a (S : RationalShadowApproximation σ) (c : S.γ → F), S.T.card ≤ s → s ≤ K → g ≤ a →
      G^[s + 1] a ≤ E → S.Pol_100 a → S.EtaleSolution c (x ∘ .inl) →
      (∀ j, (m (s + 1) : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) → Exceptional_1 (G' g) (x ∘ .inl) := by
    intro s
    induction s with
    | zero =>
      intro a S c hT hs hga h_mem_2379 hS hc h_loc_16179
      obtain h | ⟨S', c', -, -, -, hT'⟩ := step 0 a S c hs hga h_mem_2379 hS hc h_loc_16179
      · exact h
      · omega
    | succ s ih =>
      intro a S c hT hs hga h_mem_2379 hS hc h_loc_16179
      obtain h | ⟨S', c', hS', hc', h_loc_19600, hT'⟩ := step (s + 1) a S c hs hga h_mem_2379 hS hc h_loc_16179
      · exact h
      rw [Function.iterate_succ_apply] at h_mem_2379
      have := three_mul_add_three_le_window hG a
      exact ih (G a) S' c' (by omega) (by omega) (by omega) h_mem_2379 hS' hc' h_loc_19600
  exact key K g (canonical_rational_shadow σ) Empty.elim (by rw [← hK]; exact Finset.card_le_univ _) le_rfl
    le_rfl hE.le (trivial_system_size_bounds σ g) (trivial_system_etale_solution _) nofun

end w_arith.V.EffectiveForm_1.polynomial_relation_condition_1
