import P.SquareCornerBounds_M28939
import P.ExistsChartForParameterFiber_M45964

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.A
open SiegelGeometry MvPolynomial PolynomialMatrix_4 PolynomialMatrix_4.U.arithmetic_family_polynomial_lifting

section
variable {K : Type} [Field K] [Algebra K ℂ] {σ : Type} [Fintype σ]
theorem eval_weighted_homogeneous_scale {P : MvPolynomial σ K} {k : ℕ} (h : P.IsHomogeneous k) (t : ℂ) (x : σ → ℂ) :
    aeval (t • x) P = t ^ k * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = k := by
    rw [← h (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]; ring
theorem aeval_mem_submodule_pow {S : Set ℂ} {x : σ → ℂ} (hx : ∀ i, x i ∈ S) {P : MvPolynomial σ K} {e : ℕ} (h : P.totalDegree ≤ e) :
    aeval x P ∈ Submodule.span K (insert 1 S) ^ e := by
  have h1 : (1 : ℂ) ∈ Submodule.span K (insert 1 S) := Submodule.subset_span (.inl rfl)
  rw [aeval_def, eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h2 : ∑ i, d i ≤ e := by
    have := (le_totalDegree hd).trans h
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h2
  clear h h2
  rw [pow_add, ← mul_one (∏ i, _), ← Finset.prod_pow_eq_pow_sum]
  refine Submodule.mul_mem_mul ?_ (by simpa using Submodule.pow_mem_pow _ h1 n)
  classical
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => simpa using Submodule.one_le.1 le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.subset_span (.inr (hx a))) _) ih
theorem aeval_cons_eq_eval_fin_succ_2 {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) (y : ℂ) (x : Fin n → ℂ) :
    aeval (Fin.cons y x : Fin (n + 1) → ℂ) P = (finSuccEquiv K n P).eval₂ (aeval x : MvPolynomial (Fin n) K →ₐ[K] ℂ) y := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]
theorem total_degree_fin_succ_coeff_le_1 {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) (k : ℕ) :
    ((finSuccEquiv K n P).coeff k).totalDegree ≤ P.totalDegree := by
  by_cases h : (finSuccEquiv K n P).coeff k = 0
  · simp [h]
  · exact (Nat.le_add_right _ k).trans (totalDegree_coeff_finSuccEquiv_add_le P k h)
end

theorem lift {σ : Type} (K : Subfield ℂ) {P : MvPolynomial σ ℂ} {k : ℕ} (h : ∀ m, P.coeff m ∈ K) (hk : P.IsHomogeneous k) :
    ∃ P' : MvPolynomial σ K, P'.IsHomogeneous k ∧ (P' = 0 → P = 0) ∧ ∀ x : σ → ℂ, aeval x P' = eval x P := by
  classical
  have e : map (algebraMap K ℂ) (∑ m ∈ P.support, monomial m (⟨P.coeff m, h m⟩ : K)) = P := by
    rw [map_sum]; conv_rhs => rw [P.as_sum]
    exact Finset.sum_congr rfl fun m _ => map_monomial _ _ _
  refine ⟨_, IsHomogeneous.of_map (algebraMap K ℂ).injective (e.symm ▸ hk), fun h0 => by rw [← e, h0, map_zero], fun x => ?_⟩
  rw [aeval_def, ← eval_map, e]


variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}
def transfer_of_algebraic_independent_images (n : ℕ) : ℕ := 2 ^ ((n + 5) * (n + 1)) * (n + 1) ^ 2
theorem quadratic_le_transfer_bound (n : ℕ) : 32 * (n + 1) ^ 2 ≤ transfer_of_algebraic_independent_images n :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (show 5 ≤ _ by nlinarith))
omit [Fintype κ] in
theorem theta_family_bound.mono {w ω ω' : ℕ} {W : Set A} (h : theta_family_bound θ w ω W) (l : ω ≤ ω') : theta_family_bound θ w ω' W := fun c =>
  let ⟨P, a, ⟨⟨k, b, d⟩, e⟩, f⟩ := h c; ⟨P, a, ⟨⟨k, b.trans l, d⟩, e⟩, f⟩
omit [Fintype κ] in
theorem local_mean_square_mono {ω ω' : ℕ} {W : Set A} (h : is_relative_polynomial_zero_locus Y θ Set.univ ω W) (l : ω ≤ ω') : is_relative_polynomial_zero_locus Y θ Set.univ ω' W :=
  let ⟨𝒢, a, b⟩ := h; ⟨𝒢, fun P hP => let ⟨⟨k, c, d⟩, e⟩ := a P hP; ⟨⟨k, c.trans l, d⟩, e⟩, b⟩
omit [Fintype κ] in
theorem bounded_family_inter {ω : ℕ} {W W' : Set A} (h : is_relative_polynomial_zero_locus Y θ Set.univ ω W) (h' : is_relative_polynomial_zero_locus Y θ Set.univ ω W') :
    is_relative_polynomial_zero_locus Y θ Set.univ ω (W ∩ W') := by
  obtain ⟨𝒢, a, rfl⟩ := h
  obtain ⟨𝒢', b, rfl⟩ := h'
  exact ⟨𝒢 ∪ 𝒢', fun P hP => hP.elim (a P) (b P), Set.ext fun τ =>
    ⟨fun h => ⟨h.1.1, fun P hP => hP.elim (h.1.2 P) (h.2.2 P)⟩,
      fun h => ⟨⟨h.1, fun P hP => h.2 P (.inl hP)⟩, h.1, fun P hP => h.2 P (.inr hP)⟩⟩⟩

theorem theta_family_nonvanishing (fx : ThetaLevelHypotheses) (local_congruence_of_intertwining : F.ProjectiveImageCriterion Y θ 𝒯) {W : Set A} (hW : F.matrix_domain_condition Y (F.exists_valuation_comparison_family θ) W) {ω : ℕ}
    (hω : Fintype.card κ + 2 ≤ ω) (hd : theta_family_bound θ (F.dim Y (F.exists_valuation_comparison_family θ) W) ω W) {y : κ → ℂ} (frame_residual : y ≠ 0)
    (h : ∀ P, CommonFormallyEtaleHypersurfaceChart Set.univ (ω ^ transfer_of_algebraic_independent_images (Fintype.card κ)) P → (∀ τ ∈ W, eval (θ τ) P = 0) → aeval y P = 0)
    {f : MvPolynomial κ ℂ} {d : ℕ} (hf : f.IsHomogeneous d) (f1 : ∀ τ ∈ W, eval (θ τ) f = 0) : aeval y f = 0 := by
  classical
  obtain ⟨τ₀, h₀⟩ := hW.2.1
  have sub : W ⊆ Y := by obtain ⟨T, -, e⟩ := hW.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (local_congruence_of_intertwining.ne τ₀ (sub h₀))
  obtain ⟨pr, hz, -⟩ := ((fx.siegel_field _ _ _ _ _ local_congruence_of_intertwining).2 c₀).1 W hW ⟨τ₀, h₀, hc⟩
  have h_loc_9589 : F.dim Y (F.exists_valuation_comparison_family θ) W = _ := (fx.siegel_finiteness _ _ _ _ _ local_congruence_of_intertwining).2 W c₀ hW ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, a2, -⟩ := fx.complex_norm_data _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 h_loc_9589.le
  rw [← h_loc_9589] at a2
  have mem : ∀ P, (∀ τ ∈ W, θ τ c₀ ≠ 0 → aeval (F.exists_intermediate_field_with_indep_generators θ c₀ τ) P = 0) → P ∈ F.vanishing_of_homogeneous_saturation θ c₀ W :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  have pair_eq_code_of_equality := mem_vanishing_ideal_of_homogeneous hf c₀ f1
  generalize F.vanishing_of_homogeneous_saturation θ c₀ W = 𝔭 at pr hz hj mem pair_eq_code_of_equality
  generalize F.dim Y (F.exists_valuation_comparison_family θ) W = w at j hj a2 hd
  have ev : ∀ P, aeval (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) P = 0 ↔ P ∈ 𝔭 := fun P => by
    rw [← comp_aeval_apply, aeval_X_left_apply]; exact Ideal.Quotient.eq_zero_iff_mem
  refine by_contra fun exists_map_of_commuting_action => ?_
  let e : Fin (w + 2) ≃ Option (Option (Fin w)) := (_root_.finSuccEquiv _).trans (_root_.finSuccEquiv w).optionCongr
  obtain ⟨n, n1, f', evr_100, blm_100, def_100⟩ := PolynomialMatrix_4.X.algebraic_dependence_of_integral_relation (k := ℂ) (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) (fun o => o.elim c₀ j)
    (Ideal.Quotient.eq.2 (mem _ fun τ _ a => by simp [F.exists_intermediate_field_with_indep_generators, a]))
    (fun P a => hj P ((ev _).1 (by rw [aeval_rename]; exact a))) (b := ω) (by omega)
    (fun a => by
      obtain ⟨P, p2, ⟨⟨m, m1, dot_product_singleton_words⟩, -⟩, transpose_mul_form_eq_form_mul⟩ := hd fun i => (e i).elim a fun o => o.elim c₀ j
      refine ⟨m, m1, rename e P,
        (map_ne_zero_iff _ (rename_injective _ e.injective)).2 p2, dot_product_singleton_words.rename_isHomogeneous, ?_⟩
      have := (ev _).2 (mem (rename (fun i => (e i).elim a fun o => o.elim c₀ j) P) fun τ a1 _ => by
        have := PolynomialMatrix_4.X.eval_homogeneous_mul_2 dot_product_singleton_words (θ τ c₀)⁻¹ (θ τ ∘ fun i => (e i).elim a fun o => o.elim c₀ j)
        rw [show aeval (θ τ ∘ _) P = 0 from transpose_mul_form_eq_form_mul τ a1, mul_zero] at this
        rw [aeval_rename, ← this]; congr 2; ext i; exact div_eq_inv_mul _ _)
      rw [aeval_rename] at this ⊢
      exact this) frame_residual hf ((ev f).2 pair_eq_code_of_equality) exists_map_of_commuting_action

  refine def_100 (h f' ⟨⟨n, n1.trans ?_, evr_100⟩, fun _ => trivial⟩ fun τ hτ => (hz.ge hτ).2 f' ((ev f').1 blm_100) n evr_100)
  have k := quadratic_le_transfer_bound (Fintype.card κ)
  generalize Fintype.card κ = N at *
  have h5 : (w + 1 + 1) * ((w + 1 + 1) * 1) * (N * ω) + 1 ≤ ω ^ 5 :=
    calc _ ≤ ω * (ω * 1) * (ω * ω) + 1 := by gcongr <;> omega
      _ ≤ ω ^ 4 * 2 := by have := Nat.pow_pos (n := 4) (show 0 < ω by omega); nlinarith
      _ ≤ ω ^ 4 * ω := by gcongr; omega
  calc _ ≤ ω * (ω ^ N * (ω ^ 5) ^ (N + 1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left h5 _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (by omega))))
    _ = ω ^ (6 * (N + 1)) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem global_bound_of_projective_image (fx : ThetaLevelHypotheses) (local_congruence_of_intertwining : F.ProjectiveImageCriterion Y θ 𝒯) {W : Set A} (hW : F.matrix_domain_condition Y (F.exists_valuation_comparison_family θ) W) {ω : ℕ}
    (hω : Fintype.card κ + 2 ≤ ω) (hd : theta_family_bound θ (F.dim Y (F.exists_valuation_comparison_family θ) W) ω W) : is_relative_polynomial_zero_locus Y θ Set.univ (ω ^ transfer_of_algebraic_independent_images (Fintype.card κ)) W := by
  obtain ⟨T, t1, t2⟩ := hW.1
  refine ⟨{P | CommonFormallyEtaleHypersurfaceChart Set.univ (ω ^ transfer_of_algebraic_independent_images (Fintype.card κ)) P ∧ ∀ τ ∈ W, eval (θ τ) P = 0}, fun P h => h.1,
    Set.Subset.antisymm (fun τ h => ⟨(t2.le h).1, fun P p => p.2 τ h⟩) fun τ h => t2.ge ⟨h.1, fun f hf => ?_⟩⟩
  obtain ⟨k, P, a, -, rfl⟩ := t1 hf
  exact theta_family_nonvanishing fx local_congruence_of_intertwining hW hω hd (local_congruence_of_intertwining.ne τ h.1) (fun Q b c => h.2 Q ⟨b, c⟩) a fun σ s => (t2.le s).2 _ hf

theorem block_normal_form_of_power_bound (fx : ThetaLevelHypotheses) (local_congruence_of_intertwining : F.ProjectiveImageCriterion Y θ 𝒯) (hW : F.matrix_domain_condition Y (F.exists_valuation_comparison_family θ) Y) {ω : ℕ} (hω : Fintype.card κ + 2 ≤ ω)
    (hd : theta_family_bound θ (F.dim Y (F.exists_valuation_comparison_family θ) Y) ω Y) : BlockNormalFormConditions Y θ 𝒯 (ω ^ transfer_of_algebraic_independent_images (Fintype.card κ)) := fun c₀ => by
  refine ⟨insert (X c₀ - 1) {P | CommonFormallyEtaleHypersurfaceChart Set.univ (ω ^ transfer_of_algebraic_independent_images (Fintype.card κ)) P ∧ ∀ τ ∈ Y, eval (θ τ) P = 0}, ?_,
    fun T hT x a b => ?_⟩
  · rintro f (rfl | ⟨⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, -⟩, h⟩)
    · refine ⟨(totalDegree_sub _ _).trans (by simpa using Nat.one_le_pow (transfer_of_algebraic_independent_images (Fintype.card κ)) ω (by omega)), ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩
      simp [F.exists_intermediate_field_with_indep_generators, hτ.2]
    · exact ⟨mul_106.totalDegree_le.trans shifted_commutator_sandwich_eq_zero, mem_vanishing_ideal_of_homogeneous mul_106 c₀ h⟩
  · have x1 : x c₀ = 1 := by simpa [sub_eq_zero] using a _ (.inl rfl)
    have x0 : x ≠ 0 := fun h => by simp [h] at x1
    obtain ⟨τ, hτ, s, -, rfl⟩ := local_congruence_of_intertwining.image x x0 ⟨T, hT, b⟩ fun k P p1 p2 =>
      theta_family_nonvanishing fx local_congruence_of_intertwining hW hω hd x0 (fun Q b c => a Q (.inr ⟨b, c⟩)) p1 p2
    have h0 : θ τ c₀ ≠ 0 := fun h => by simp [h] at x1
    refine ⟨τ, hτ, h0, _root_.funext fun c => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul] at x1 ⊢
    rw [F.exists_intermediate_field_with_indep_generators, div_eq_iff h0]; linear_combination (-θ τ c) * x1

abbrev val_166 (Y : Set A) (θ : A → κ → ℂ) (V W : Set A) : Prop := Maximal (fun W => F.matrix_domain_condition Y (F.exists_valuation_comparison_family θ) W ∧ W ⊆ V) W

theorem component_count_le (fx : ThetaLevelHypotheses) (hM : F.ProjectiveImageCriterion Y θ 𝒯) {b δ : ℕ} (hE : BlockNormalFormConditions Y θ 𝒯 b) (hb : b + 1 ≤ δ) (hn : Fintype.card κ + 2 ≤ δ)
    {V : Set A} (hV : is_relative_polynomial_zero_locus Y θ Set.univ δ V) : {W | val_166 Y θ V W}.ncard ≤ δ ^ transfer_of_algebraic_independent_images (Fintype.card κ) ∧
      ∀ W, val_166 Y θ V W → theta_family_bound θ (F.dim Y (F.exists_valuation_comparison_family θ) W) (δ ^ transfer_of_algebraic_independent_images (Fintype.card κ)) W := by
  obtain ⟨𝒢, g1, hV⟩ := hV
  have e := Fintype.equivFin κ
  generalize Fintype.card κ = n at e hn ⊢
  have sY : ∀ W, val_166 Y θ V W → W ⊆ Y := fun W h τ t => (hV.le (h.1.2 t)).1
  choose! q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun W (h : val_166 Y θ V W) => con_100 fx hM e h.1.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ d → 1 ≤ d → (∀ W, val_166 Y θ V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ d ∧ (∀ F ∈ Fs, AnalyticFieldExtensions_2.power_series_evaluation_condition ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) d
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | val_166 Y θ V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 le_one_sub_inv_mul =>
    ⟨{G}, (Finset.card_singleton G).trans_le a3, fun F hF => by
      rw [Finset.mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, Finset.subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, Finset.mem_singleton_self G, le_one_sub_inv_mul W h l⟩⟩
  obtain ⟨-, t2, matrix_submodule_bound_combined⟩ := AnalyticFieldExtensions_2.extension_property_of_polynomial_property (AnalyticFieldExtensions_2.polynomial_condition_of_valuation_bounds AnalyticFieldExtensions_2.number_field_valuation_condition_holds_1 AnalyticFieldExtensions_2.number_field_valuation_condition_proved_1) n δ ⊤ (fun x => x)
    (q '' {W | val_166 Y θ V W}) (by omega) (by omega) monotone_id (fun _ => le_rfl) (Set.forall_mem_image.2 bracket_quadratic_form_le)
    fun d p hd hp hR => by
      by_cases ex : ∃ W, val_166 Y θ V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (Finset.notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W, h, l⟩ := ex
      obtain ⟨τ, hτ⟩ := h.1.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, -⟩ := prime_ideal_extension_step fx hM hE (show b + 1 ≤ d by omega) e hp hR hτ (sY _ h hτ) l.le (eva_104 _ h)
      · exact one G a1 a2 (by omega) fun W h l => a3 _ W (sY W h) (definable_formula_exists_arrays W h) (eva_104 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · have c1 : W ⊆ V' := exists_finite_submodule_presentation v1.1 h.1.1.1 fun Q k a b => (eva_104 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        have c2 : V' ⊆ W := h.2 ⟨v1, fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => by
          obtain ⟨⟨k, -, mul_106⟩, -⟩ := g1 P a
          exact (v2 P k mul_106).1 (c P a) σ s⟩⟩ c1
        exact absurd (valuation_subring_le_of_center_le (definable_formula_exists_arrays W h) (eva_104 W h) (c1.antisymm c2 ▸ v2)) l.not_ge
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (mul_106.totalDegree_le.trans (by omega)))
          (by omega) fun W h _ => (eva_104 W h P k mul_106).2 fun σ s => (hV.le (h.1.2 s)).2 P a
  have eq : ∀ {W W' r}, F.matrix_domain_condition Y (F.exists_valuation_comparison_family θ) W → F.matrix_domain_condition Y (F.exists_valuation_comparison_family θ) W' → BaseChangeCompatibility θ e r W → BaseChangeCompatibility θ e r W' → W = W' :=
    fun a b c d => (exists_finite_submodule_presentation b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (exists_finite_submodule_presentation a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | val_166 Y θ V W} := fun W h W' h' z => eq h.1.1 h'.1.1 (eva_104 W h) (z ▸ eva_104 W' h')
  have u : ((fun e => e ^ 2 ^ (n + 5))^[n + 1] δ) ^ (n + 1) ^ 2 = δ ^ transfer_of_algebraic_independent_images n := by
    rw [pow_iterate, ← pow_mul, ← pow_mul, transfer_of_algebraic_independent_images]
  have mem_subfield_of_algebraic_sequence : δ ≤ δ ^ transfer_of_algebraic_independent_images n := Nat.le_self_pow (by unfold transfer_of_algebraic_independent_images; positivity) _
  refine ⟨(inj.ncard_image.ge.trans t2).trans u.le, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := prime_ideal_extension_step fx hM hE (hb.trans mem_subfield_of_algebraic_sequence) e (bracket_quadratic_form_le W h) (AnalyticFieldExtensions_2.R.ideal_degree_condition_mono
    ((Nat.le_self_pow (by positivity) _).trans u.le) (matrix_submodule_bound_combined _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (eva_104 W h)
  · exact absurd (a3 _ W (sY W h) (definable_formula_exists_arrays W h) (eva_104 W h) le_rfl) a1
  · obtain rfl := eq h.1.1 v1 (eva_104 W h) v2
    intro c
    obtain ⟨e', P, p1, p2, ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, projection_eq_of_bracket_eq_zero⟩, transpose_mul_form_eq_form_mul⟩ := v3 c
    exact ⟨P, p2, ⟨⟨k, shifted_commutator_sandwich_eq_zero.trans (Nat.cast_le.1 p1), mul_106⟩, projection_eq_of_bracket_eq_zero⟩, transpose_mul_form_eq_form_mul⟩

end differentiable_function_integral_estimate.A
