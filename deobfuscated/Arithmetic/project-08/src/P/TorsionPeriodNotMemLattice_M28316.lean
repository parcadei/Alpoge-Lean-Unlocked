module
public import P.LaurentMultipleXTaylorRealization_M73945
public import P.WeierstrassPHomothety_M11029
public import P.SharpSzpiroConjectureHolds_M47446

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Filter Topology Complex
open scoped Classical

theorem scaled_period_mem_iff_dvd (L : PeriodPair) {p : ℕ} (hp : 0 < p) (m n : ℤ) :
    ((m : ℂ) * L.ω₁ + n * L.ω₂) / p ∈ L.lattice ↔ (p : ℤ) ∣ m ∧ (p : ℤ) ∣ n := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  constructor
  · intro h
    obtain ⟨M, N, hMN⟩ := PeriodPair.mem_lattice.1 h
    have h0 : ((M * p - m : ℤ) : ℝ) • L.ω₁ + ((N * p - n : ℤ) : ℝ) • L.ω₂ = 0 := by
      simp only [Complex.real_smul]
      push_cast
      rw [eq_div_iff hp'] at hMN
      linear_combination hMN
    have := LinearIndependent.pair_iff.1 L.indep _ _ h0
    have h1 : M * p - m = 0 := by exact_mod_cast this.1
    have h2 : N * p - n = 0 := by exact_mod_cast this.2
    exact ⟨⟨M, by linarith⟩, ⟨N, by linarith⟩⟩
  · rintro ⟨⟨m', rfl⟩, ⟨n', rfl⟩⟩
    refine PeriodPair.mem_lattice.2 ⟨m', n', ?_⟩
    push_cast
    field_simp

private lemma dvd_val_sub_iff_eq {p : ℕ} [NeZero p] (x y : ZMod p) :
    (p : ℤ) ∣ ((x.val : ℤ) - y.val) ↔ x = y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [ZMod.natCast_zmod_val, sub_eq_zero]

private lemma dvd_val_add_iff_eq_neg {p : ℕ} [NeZero p] (x y : ZMod p) :
    (p : ℤ) ∣ ((x.val : ℤ) + y.val) ↔ x = -y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [ZMod.natCast_zmod_val, add_eq_zero_iff_eq_neg]

theorem torsion_period_not_mem_lattice {p : ℕ} [Fact p.Prime] (L : PeriodPair) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : torsion_period_value L p a ∉ L.lattice := by
  intro h
  have hp := (Fact.out : p.Prime).pos
  have h' : (((a 0).val : ℤ) * L.ω₁ + ((a 1).val : ℤ) * L.ω₂) / p ∈ L.lattice := by
    simpa [torsion_period_value] using h
  obtain ⟨h0, h1⟩ := (scaled_period_mem_iff_dvd L hp _ _).1 h'
  apply ha
  funext i
  fin_cases i
  · simpa using (dvd_val_sub_iff_eq (a 0) 0).1 (by simpa using h0)
  · simpa using (dvd_val_sub_iff_eq (a 1) 0).1 (by simpa using h1)

theorem torsion_eq_or_neg_of_wp_eq {p : ℕ} [Fact p.Prime] (L : PeriodPair)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : L.weierstrassP (torsion_period_value L p a) = L.weierstrassP (torsion_period_value L p b)) :
    a = b ∨ a = -b := by
  have hp := (Fact.out : p.Prime).pos
  rcases (sharp_szpiro_conjecture_holds_1 L).2 _ (torsion_period_not_mem_lattice L ha) _ (torsion_period_not_mem_lattice L hb) h
    with h' | h'
  · have e : torsion_period_value L p a - torsion_period_value L p b =
        ((((a 0).val : ℤ) - (b 0).val : ℤ) * L.ω₁ + (((a 1).val : ℤ) - (b 1).val : ℤ) * L.ω₂) /
          p := by
      simp only [torsion_period_value]; push_cast; ring
    rw [e, scaled_period_mem_iff_dvd L hp] at h'
    left
    funext i
    fin_cases i
    · exact (dvd_val_sub_iff_eq _ _).1 h'.1
    · exact (dvd_val_sub_iff_eq _ _).1 h'.2
  · have e : torsion_period_value L p a + torsion_period_value L p b =
        ((((a 0).val : ℤ) + (b 0).val : ℤ) * L.ω₁ + (((a 1).val : ℤ) + (b 1).val : ℤ) * L.ω₂) /
          p := by
      simp only [torsion_period_value]; push_cast; ring
    rw [e, scaled_period_mem_iff_dvd L hp] at h'
    right
    funext i
    fin_cases i
    · exact (dvd_val_add_iff_eq_neg _ _).1 h'.1
    · exact (dvd_val_add_iff_eq_neg _ _).1 h'.2

private lemma exists_period_pair_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ L : PeriodPair, L.ω₁ = τ ∧ L.ω₂ = 1 := by
  refine ⟨⟨τ, 1, LinearIndependent.pair_iff.2 fun s t hst ↦ ?_⟩, rfl, rfl⟩
  simp only [Complex.real_smul, mul_one] at hst
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im hst
  have twisted_real_part_cosine_bound := congrArg Complex.re hst
  simp at has_fderiv_at_im_of_has_deriv_at twisted_real_part_cosine_bound
  rcases has_fderiv_at_im_of_has_deriv_at with hs | hs
  · subst hs; simp at twisted_real_part_cosine_bound; exact ⟨rfl, twisted_real_part_cosine_bound⟩
  · linarith

private lemma torsion_period_continuity (h_loc_3782 : continuous_at_weierstrass_p_division_point) {p : ℕ} [Fact p.Prime]
    {τ μ : ℂ → ℂ} (AffineLieMorphism : ℂ → PeriodPair) (hτ : ContinuousAt τ 0) (hμ : ContinuousAt μ 0)
    (has_fderiv_at_im_of_has_deriv_at : 0 < (τ 0).im) (hμ0 : μ 0 ≠ 0)
    (hL : ∀ᶠ t in 𝓝 (0 : ℂ), (AffineLieMorphism t).ω₁ = 2 * Real.pi / μ t * τ t ∧ (AffineLieMorphism t).ω₂ = 2 * Real.pi / μ t)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ContinuousAt (fun t ↦ (AffineLieMorphism t).weierstrassP (torsion_period_value (AffineLieMorphism t) p a)) 0 := by
  have hp := (Fact.out : p.Prime).pos
  have hN : ∀ w : ℂ, ∃ N : PeriodPair, 0 < w.im → N.ω₁ = w ∧ N.ω₂ = 1 := by
    intro w
    by_cases hw : 0 < w.im
    · obtain ⟨N, h1, h2⟩ := exists_period_pair_of_im_pos hw
      exact ⟨N, fun _ ↦ ⟨h1, h2⟩⟩
    · obtain ⟨N, -, -⟩ := exists_period_pair_of_im_pos (τ := Complex.I) (by simp)
      exact ⟨N, fun h ↦ absurd h hw⟩
  choose N hN using hN
  set b₀ : ℤ := ((a 0).val : ℤ)
  set b₁ : ℤ := ((a 1).val : ℤ)
  have lie_103 : ∀ᶠ w in 𝓝 (τ 0), (N w).ω₁ = w ∧ (N w).ω₂ = 1 :=
    (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds has_fderiv_at_im_of_has_deriv_at)).mono fun w hw ↦ hN w hw
  have hnot : ((b₀ : ℂ) * τ 0 + b₁) / p ∉ (N (τ 0)).lattice := by
    have := torsion_period_not_mem_lattice (N (τ 0)) ha
    rw [torsion_period_value, (hN _ has_fderiv_at_im_of_has_deriv_at).1, (hN _ has_fderiv_at_im_of_has_deriv_at).2, mul_one] at this
    simpa [b₀, b₁] using this
  have hc := h_loc_3782 b₀ b₁ p (τ 0) N has_fderiv_at_im_of_has_deriv_at hp lie_103 hnot
  have hcomp : ContinuousAt (fun t ↦ (N (τ t)).weierstrassP ((b₀ * τ t + b₁) / p)) 0 :=
    ContinuousAt.comp (g := fun w ↦ (N w).weierstrassP ((b₀ * w + b₁) / p)) hc hτ
  have hfac : ContinuousAt (fun t ↦ (μ t / (2 * Real.pi)) ^ 2) 0 :=
    (hμ.div_const _).pow 2
  refine (hfac.mul hcomp).congr ?_
  have h_loc_15941 : ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im :=
    (Complex.continuous_im.continuousAt.comp hτ).eventually (lt_mem_nhds has_fderiv_at_im_of_has_deriv_at)
  filter_upwards [hL, h_loc_15941, hμ.eventually_ne hμ0] with t hl ht hμt
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_pos.ne'
    exact mul_ne_zero two_ne_zero (by exact_mod_cast this)
  have h_loc_1941 : (2 * Real.pi / μ t : ℂ) ≠ 0 := div_ne_zero hpi hμt
  have hrel : ∀ w, w ∈ (AffineLieMorphism t).lattice ↔ ∃ v ∈ (N (τ t)).lattice, w = 2 * Real.pi / μ t * v := by
    intro w
    simp only [PeriodPair.mem_lattice, hl.1, hl.2, (hN _ ht).1, (hN _ ht).2]
    constructor
    · rintro ⟨m, n, rfl⟩
      exact ⟨m * τ t + n * 1, ⟨m, n, rfl⟩, by ring⟩
    · rintro ⟨v, ⟨m, n, rfl⟩, rfl⟩
      exact ⟨m, n, by ring⟩
  have hd : torsion_period_value (AffineLieMorphism t) p a = 2 * Real.pi / μ t * ((b₀ * τ t + b₁) / p) := by
    simp only [torsion_period_value, hl.1, hl.2, b₀, b₁]
    push_cast
    ring
  show (μ t / (2 * Real.pi)) ^ 2 * _ = _
  rw [hd, weierstrass_p_homothety_1 (N (τ t)) (AffineLieMorphism t) _ h_loc_1941 hrel]
  congr 1
  field_simp

theorem varying_period_function_continuity (h_loc_3782 : continuous_at_weierstrass_p_division_point) {p : ℕ} [Fact p.Prime]
    {τ μ g : ℂ → ℂ} (AffineLieMorphism : ℂ → PeriodPair) (hτ : ContinuousAt τ 0) (hμ : ContinuousAt μ 0)
    (has_fderiv_at_im_of_has_deriv_at : 0 < (τ 0).im) (hμ0 : μ 0 ≠ 0)
    (hL : ∀ᶠ t in 𝓝 (0 : ℂ), (AffineLieMorphism t).ω₁ = 2 * Real.pi / μ t * τ t ∧ (AffineLieMorphism t).ω₂ = 2 * Real.pi / μ t)
    (hg : ContinuousAt g 0) {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (h0 : g 0 = (AffineLieMorphism 0).weierstrassP (torsion_period_value (AffineLieMorphism 0) p a₀)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ a : Fin 2 → ZMod p, a ≠ 0 →
      g t = (AffineLieMorphism t).weierstrassP (torsion_period_value (AffineLieMorphism t) p a) → a = a₀ ∨ a = -a₀ := by
  have exi_115 : ∀ a : Fin 2 → ZMod p, ∀ᶠ t in 𝓝 (0 : ℂ), a ≠ 0 →
      g t = (AffineLieMorphism t).weierstrassP (torsion_period_value (AffineLieMorphism t) p a) → a = a₀ ∨ a = -a₀ := by
    intro a
    by_cases hlo_168 : a = 0 ∨ a = a₀ ∨ a = -a₀
    · refine Eventually.of_forall fun t ha _ ↦ ?_
      rcases hlo_168 with h | h | h
      · exact absurd h ha
      · exact Or.inl h
      · exact Or.inr h
    · push_neg at hlo_168
      obtain ⟨ha, harnack_imaginary_part, polynomial_differentiation⟩ := hlo_168
      have hc : ContinuousAt (fun t ↦ g t - (AffineLieMorphism t).weierstrassP (torsion_period_value (AffineLieMorphism t) p a)) 0 :=
        hg.sub (torsion_period_continuity h_loc_3782 AffineLieMorphism hτ hμ has_fderiv_at_im_of_has_deriv_at hμ0 hL ha)
      have eva_108 : g 0 - (AffineLieMorphism 0).weierstrassP (torsion_period_value (AffineLieMorphism 0) p a) ≠ 0 := by
        rw [h0, sub_ne_zero]
        intro h
        rcases torsion_eq_or_neg_of_wp_eq (AffineLieMorphism 0) ha ha₀ h.symm with h' | h'
        · exact harnack_imaginary_part h'
        · exact polynomial_differentiation h'
      filter_upwards [hc.eventually_ne eva_108] with t ht _ hgt
      exact absurd (sub_eq_zero.2 hgt) ht
  filter_upwards [Filter.eventually_all.2 exi_115] with t ht a ha hga
  exact ht a ha hga

end Corollaries_1
