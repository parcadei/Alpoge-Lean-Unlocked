import Mathlib
import P.ExistsQuarticDuplicationMatrix_M23302
import P.ValueDirectSumGeLogCard_M30706
import P.DerivEqSubBaseValue_M40863

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2.G

open EllipticFunctionArithmetic AnalyticFieldExtensions_1 MvPolynomial Filter Topology

theorem exists_adic_ultraproduct_field (k : Type) [Field k] [Algebra k ℂ] {Y : Type} (𝒰 : Ultrafilter Y) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (ψ : (Y → ℂ) →ₐ[k] F), ∀ h, ψ h = 0 ↔ ∀ᶠ z in (𝒰 : Filter Y), h z = 0 := by
  let φ : (Y → ℂ) →+* (𝒰 : Filter Y).Germ ℂ := Germ.coeRingHom _
  let a : Algebra k ((𝒰 : Filter Y).Germ ℂ) := (φ.comp (algebraMap k (Y → ℂ))).toAlgebra
  exact ⟨(𝒰 : Filter Y).Germ ℂ, inferInstance, a, { φ with commutes' := fun _ => rfl }, fun h => Germ.coe_eq⟩

theorem map_coefficients_of_algebra_compatibility {F : Type} [Field F] {n : ℕ} (S : Set (Fin n → F))
    (h : ∀ M : Fin n → Fin n → F, (∀ j, M j ∈ S) → (Matrix.of M).det = 0) :
    ∃ l : Fin n → F, (∃ i, l i ≠ 0) ∧ ∀ r ∈ S, ∑ i, r i * l i = 0 := by
  have hlt : Submodule.span F S < ⊤ := lt_top_iff_ne_top.2 fun e => by
    obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq F S
    have hn : n = Module.finrank F (Submodule.span F S) := by rw [e, finrank_top, Module.finrank_fin_fun]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of (f ∘ Fin.cast hn))).1 (f2.comp _ (Fin.cast_injective hn)))).ne_zero (h _ fun j => f1 _)
  obtain ⟨f, pair_eq_code_of_equality, hf⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have e : ∀ r, f r = ∑ i, r i * f fun j => if i = j then 1 else 0 := fun r => f.pi_apply_eq_sum_univ r
  refine ⟨_, by_contra fun hc => pair_eq_code_of_equality (LinearMap.ext fun r => ?_), fun r hr => (e r).symm.trans (hf (Submodule.subset_span hr))⟩
  exact (e r).trans (Finset.sum_eq_zero fun i _ => by rw [not_not.1 (not_exists.1 hc i), mul_zero])

section
variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] {n : ℕ}

noncomputable def row (y : Fin n × Fin 4 → A) (G : MvPolynomial (Fin n × Fin 4) k) (i : Fin n) : A :=
  ∑ e, aeval y (pderiv (i, e) G) * is_analytic_over_of_involution_preserving (fun e => y (i, e)) e

theorem map_linear_forms (ψ : A →ₐ[k] B) (y : Fin 4 → A) (e : Fin 4) : ψ (is_analytic_over_of_involution_preserving y e) = is_analytic_over_of_involution_preserving (fun e => ψ (y e)) e := by
  fin_cases e <;> simp [is_analytic_over_of_involution_preserving, map_ofNat]

theorem map_det_rows (ψ : A →ₐ[k] B) (y : Fin n × Fin 4 → A) (Fs : Fin n → MvPolynomial (Fin n × Fin 4) k) :
    ψ (Matrix.of fun j => row y (Fs j)).det = (Matrix.of fun j => row (fun q => ψ (y q)) (Fs j)).det := by
  rw [AlgHom.map_det]
  congr 1
  ext j i
  show ψ (row y (Fs j) i) = row (fun q => ψ (y q)) (Fs j) i
  simp only [row, map_sum, map_mul, comp_aeval_apply, map_linear_forms]
end

theorem gen (emb : valuation_extension_assumption) (k : IntermediateField ℚ ℂ) (lie_102 : Countable k) {Y κ : Type} [Fintype κ] {n : ℕ}
    (𝒰 : Ultrafilter Y) (f : (Fin n × Fin 4) ⊕ κ → Y → ℂ)
    (hfin : ∀ Fs : Fin n → MvPolynomial (Fin n × Fin 4) k, ∀ᶠ z in (𝒰 : Filter Y),
      (∀ j, aeval (fun q => f (.inl q) z) (Fs j) = 0) → (Matrix.of fun j => row (fun q => f (.inl q) z) (Fs j)).det = 0) :
    ∃ (D : Derivation k ℂ ℂ) (w : (Fin n × Fin 4) ⊕ κ → ℂ), (∃ i, D (w (.inl (i, 0))) ≠ 0) ∧
      (∀ i e, D (w (.inl (i, e))) = D (w (.inl (i, 0))) * is_analytic_over_of_involution_preserving (fun e => w (.inl (i, e))) e) ∧
      ∀ G : MvPolynomial _ k, aeval w G = 0 ↔ ∀ᶠ z in (𝒰 : Filter Y), aeval (fun q => f q z) G = 0 := by
  obtain ⟨F, _, _, ψ, hψ⟩ := exists_adic_ultraproduct_field k 𝒰
  have tr : ∀ (σ : Type) (u : σ → Y → ℂ) (G : MvPolynomial σ k), aeval (fun j => ψ (u j)) G = 0 ↔
      ∀ᶠ z in (𝒰 : Filter Y), aeval (fun j => u j z) G = 0 := fun σ u G => by
    rw [← comp_aeval_apply, hψ]
    refine eventually_congr (Eventually.of_forall fun z => ?_)
    exact Eq.congr_left (comp_aeval_apply u (Pi.evalAlgHom k (fun _ => ℂ) z) G)
  obtain ⟨l, ⟨i0, mul_vec_mem_kernel⟩, hl⟩ := map_coefficients_of_algebra_compatibility {r | ∃ G : MvPolynomial _ k, aeval (fun q => ψ (f (.inl q))) G = 0 ∧
      r = row (fun q => ψ (f (.inl q))) G} fun M hM => by
    choose Fs h1 h2 using hM
    rw [show M = _ from funext h2, ← map_det_rows ψ fun q => f (.inl q), hψ]
    filter_upwards [hfin Fs, eventually_all.2 fun j => (tr _ _ _).1 (h1 j)] with z a b
    exact (map_det_rows (Pi.evalAlgHom k (fun _ => ℂ) z) _ Fs).trans (a b)
  obtain ⟨E, φ, D, y', l', w', h1, h2⟩ := emb k F _ _ (fun q => ψ (f (.inl q)))
    (fun q => is_analytic_over_of_involution_preserving (fun e => ψ (f (.inl (q.1, e)))) q.2 * l q.1) (fun q => ψ (f q)) lie_102 fun G hG => by
      rw [← hl _ ⟨G, hG, rfl⟩, Fintype.sum_prod_type]
      simp only [row, Finset.sum_mul, mul_assoc]
  have e1 : ∀ q, D (φ (w' (.inl q))) = φ (l' q) := fun q => by
    rw [show w' (.inl q) = y' q from Subtype.ext ((h2 _).trans (h1 q).1.symm), (h1 q).2.2]
  have e2 : ∀ i, (l' (i, 0) : F) = l i := fun i => (h1 _).2.1.trans (one_mul _)
  refine ⟨D, fun q => φ (w' q), ⟨i0, ?_⟩, fun i e => ?_, fun G => ?_⟩
  · rw [e1, map_ne_zero φ]
    exact fun h => mul_vec_mem_kernel (by rw [← e2, h]; rfl)
  · rw [e1, e1, ← map_linear_forms φ, ← map_mul]
    refine congrArg φ (Subtype.ext ?_)
    show _ = E.val (_ * _)
    rw [map_mul, map_linear_forms E.val, (h1 _).2.1, mul_comm]
    simp only [IntermediateField.coe_val, e2, h2]
  · rw [← comp_aeval_apply, map_eq_zero φ, ← map_eq_zero E.val, comp_aeval_apply, ← tr]
    simp only [IntermediateField.coe_val, h2]

theorem exists_mvpolynomial_of_bivariate {W : Type} {k : IntermediateField ℚ ℂ} (τ γ : W) (H : Polynomial (Polynomial ℂ))
    (hc : ∀ d e, (H.coeff d).coeff e ∈ k) :
    (∀ d, ∃ G : MvPolynomial W k, ∀ u : W → ℂ, aeval u G = (H.coeff d).eval (u τ)) ∧
      ∃ G : MvPolynomial W k, ∀ u : W → ℂ, aeval u G = H.evalEval (u τ) (u γ) := by
  have h1 : ∀ d, ∃ G : MvPolynomial W k, ∀ u : W → ℂ, aeval u G = (H.coeff d).eval (u τ) := fun d =>
    ⟨∑ e ∈ Finset.range ((H.coeff d).natDegree + 1), C ⟨_, hc d e⟩ * X τ ^ e, fun u => by
      rw [Polynomial.eval_eq_sum_range, map_sum]
      exact Finset.sum_congr rfl fun e _ => by rw [map_mul, map_pow, aeval_X, aeval_C]; rfl⟩
  refine ⟨h1, ?_⟩
  choose G hG using h1
  refine ⟨∑ d ∈ Finset.range (H.natDegree + 1), G d * X γ ^ d, fun u => ?_⟩
  rw [← Polynomial.map_evalRingHom_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [map_mul, map_pow, aeval_X, hG]; rfl

end AnalyticFieldExtensions_2.G

namespace AnalyticFieldExtensions_2

open EllipticFunctionArithmetic AnalyticFieldExtensions_1 MvPolynomial Filter Topology G

theorem polynomial_relation_of_theta_compatibility : valuation_extension_assumption → theta_valuation_condition → even_theta_relations_compatibility → complex_family_condition → aeval_zero_transfer_to_complex_coordinates := by
  intro emb rat _ fin n K IndependentResidueFamily T FilteredCoefficientConditions a p submodule_size_bound hp a1 a2 ⟨H, hfr⟩
  classical
  have := frequently_iff_neBot.1 hfr
  obtain ⟨𝒰, hU⟩ := @Ultrafilter.exists_le _ _ this
  have dedekind_valuation : (𝒰 : Filter _) ≤ 𝓝[≠] p := hU.trans inf_le_left
  have h_loc_10578 : (𝒰 : Filter _) ≤ 𝓝 p := dedekind_valuation.trans nhdsWithin_le_nhds
  obtain ⟨hz, hg⟩ := eventually_and.1 (le_principal_iff.1 (hU.trans inf_le_right))
  obtain ⟨g, hg⟩ := hg.choice
  obtain ⟨t, hg⟩ := hg.choice
  have has_fderiv_at_im_of_has_deriv_at : ∀ᶠ z : Fin n → ℂ in (𝒰 : Filter _), ∀ i, 0 < (z i).im := (eventually_all.2 fun i =>
    (Complex.continuous_im.comp (continuous_apply i)).continuousAt.eventually (lt_mem_nhds (hp i))).filter_mono h_loc_10578
  obtain ⟨c, c0, hc⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∀ z, c * integer_constraint_entry z 0 = z := ⟨12 / (2 * Real.pi * Complex.I),
    div_ne_zero (by norm_num) Complex.two_pi_I_ne_zero, fun z => by
      have := Complex.two_pi_I_ne_zero
      show _ * (2 * Real.pi * Complex.I * z / 12) = z
      generalize 2 * Real.pi * Complex.I = v at *
      field_simp⟩
  obtain ⟨k, lie_102, coordinate_bilinear_form, quadratic_form_eq_neg_trace, arithmetic_analytic_parametrization_base_change, WeightedPullbackData⟩ : ∃ k : IntermediateField ℚ ℂ, Countable k ∧ K ≤ k ∧ algebraicClosure ℚ ℂ ≤ k ∧ c ∈ k ∧
      ∀ i r s d e, ((H i r s).coeff d).coeff e ∈ k :=
    ⟨IntermediateField.adjoin ℚ (((K : Set ℂ) ∪ algebraicClosure ℚ ℂ) ∪ insert c (Set.range
      fun q : Fin n × Fin 2 × Fin 2 × ℕ × ℕ => ((H q.1 q.2.1 q.2.2.1).coeff q.2.2.2.1).coeff q.2.2.2.2)),
      R.implicit_function_of_invertible_derivative (((Set.countable_coe_iff.1 submodule_size_bound).union ((Algebraic.countable ℚ ℂ).mono
        fun z hz => mem_algebraicClosure_iff.1 hz)).union ((Set.countable_range _).insert c)),
      fun u h => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl h)),
      fun u h => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr h)),
      IntermediateField.subset_adjoin _ _ (Or.inr (Or.inl rfl)),
      fun i r s d e => IntermediateField.subset_adjoin _ _ (Or.inr (Or.inr ⟨(i, r, s, d, e), rfl⟩))⟩
  let f : (Fin n × Fin 4) ⊕ Option (Fin n ⊕ Fin n × Fin 2 × Fin 2) → (Fin n → ℂ) → ℂ :=
    Sum.elim (fun q z => integer_constraint_entry (z q.1) q.2) fun o z => o.elim (t z) (Sum.elim (AnalyticFieldExtensions_1.complex_coordinate_transform_1 z) fun q => g z q.1 q.2.1 q.2.2)
  obtain ⟨D, w, eva_108, hD, tr⟩ := gen emb k lie_102 𝒰 f fun Fs =>
    ((fin n (fun j => map (algebraMap k ℂ) (Fs j)) p hp).filter_mono dedekind_valuation).mono fun z h => by
      simp only [pderiv_map, eval_map, ← aeval_def] at h
      exact h
  have Z : ∀ h : (_ → ℂ) → ℂ, (∃ G : MvPolynomial _ k, ∀ u, aeval u G = h u) →
      (h w = 0 ↔ ∀ᶠ z in (𝒰 : Filter _), h (fun q => f q z) = 0) := fun h ⟨G, hG⟩ => by simp only [← hG, tr]
  have vanishes_on_lifts : ∀ h : (_ → ℂ) → ℂ, (∃ G : MvPolynomial _ k, ∀ u, aeval u G = h u) →
      (∀ᶠ z in (𝒰 : Filter _), h (fun q => f q z) ≠ 0) → h w ≠ 0 := fun h hG he h0 =>
    (((Z h hG).1 h0).and he).exists.elim fun _ hz => hz.2 hz.1
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin n → Fin 2 → Fin 2 → _, ∀ i r s z, f (γ i r s) z = g z i r s :=
    ⟨fun i r s => .inr (some (.inr (i, r, s))), fun _ _ _ _ => rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin n → _, ∀ i z, f (ξ i) z = AnalyticFieldExtensions_1.complex_coordinate_transform_1 z i := ⟨fun i => .inr (some (.inl i)), fun _ _ => rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, ∀ z, f τ z = t z := ⟨.inr none, fun _ => rfl⟩
  have hy : ∀ i e z, f (.inl (i, e)) z = integer_constraint_entry (z i) e := fun _ _ _ => rfl
  clear_value f
  have hΔ : ∀ i, w (.inl (i, 2)) ^ 3 - w (.inl (i, 3)) ^ 2 ≠ 0 := fun i =>
    vanishes_on_lifts (fun u => u (.inl (i, 2)) ^ 3 - u (.inl (i, 3)) ^ 2) ⟨X (.inl (i, 2)) ^ 3 - X (.inl (i, 3)) ^ 2, fun u => by simp⟩
      (has_fderiv_at_im_of_has_deriv_at.mono fun z h => by beta_reduce; rw [hy, hy]; exact (A.invariant_eq_constraint_ratio (h i)).1)
  have hx : (coordinate_combination (fun i => w (.inl (i, 2))) fun i => w (.inl (i, 3))) = fun i => w (ξ i) := funext fun i =>
    (div_eq_iff (hΔ i)).2 (sub_eq_zero.1 ((Z (fun u => 1728 * u (.inl (i, 2)) ^ 3 -
      u (ξ i) * (u (.inl (i, 2)) ^ 3 - u (.inl (i, 3)) ^ 2)) ⟨1728 * X (.inl (i, 2)) ^ 3 -
        X (ξ i) * (X (.inl (i, 2)) ^ 3 - X (.inl (i, 3)) ^ 2), fun u => by simp [map_ofNat]⟩).2 (has_fderiv_at_im_of_has_deriv_at.mono fun z h => by
          beta_reduce
          rw [hy, hy, hξ, AnalyticFieldExtensions_1.complex_coordinate_transform_1, (A.invariant_eq_constraint_ratio (h i)).2, div_mul_cancel₀ _ (A.invariant_eq_constraint_ratio (h i)).1, sub_self])))
  have scalar_linear_map : ∀ G : MvPolynomial (Fin n) K, aeval (fun i => w (ξ i)) G = 0 ↔
      ∀ᶠ z in (𝒰 : Filter _), aeval (AnalyticFieldExtensions_1.complex_coordinate_transform_1 z) G = 0 := fun G => by
    have := Z (fun u => aeval (fun i => u (ξ i)) G) ⟨rename ξ (map (IntermediateField.inclusion coordinate_bilinear_form).toRingHom G),
      fun u => by rw [aeval_rename, aeval_def, eval₂_map]; rfl⟩
    simpa only [hξ] using this
  obtain ⟨k', J, T1, I, hk, pos, hcard⟩ := exists_quartic_duplication_matrix rat k lie_102 quadratic_form_eq_neg_trace D (fun i => w (.inl (i, 0))) (fun i => w (.inl (i, 1)))
    (fun i => w (.inl (i, 2))) (fun i => w (.inl (i, 3))) (fun i r s => w (γ i r s)) (w τ) c T FilteredCoefficientConditions a H a1 a2 eva_108
    (fun i => ⟨sub_ne_zero.1 (hΔ i), hD i 1, hD i 2, hD i 3⟩) arithmetic_analytic_parametrization_base_change c0 WeightedPullbackData
    (fun i r s => ⟨fun h0 => by
      have h1 : ∀ d ∈ (H i r s).support, ∀ᶠ z in (𝒰 : Filter _), ((H i r s).coeff d).eval (f τ z) = 0 := fun d _ =>
        (Z (fun u => ((H i r s).coeff d).eval (u τ)) ((exists_mvpolynomial_of_bivariate τ τ _ (WeightedPullbackData i r s)).1 d)).1 (by
          simpa using congrArg (Polynomial.coeff · d) h0)
      obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (((Finset.eventually_all _).2 h1).and hg).exists
      refine ((determinant_product_equations_of_fintype i).2.2.2 r s).1 (Polynomial.ext fun d => ?_)
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_zero]
      by_cases hd : d ∈ (H i r s).support
      · rw [← hτ, map_zeta_ratio_inv_action d hd]
      · rw [Polynomial.notMem_support_iff.1 hd, Polynomial.eval_zero],
      (Z (fun u => (H i r s).evalEval (u τ) (u (γ i r s))) (exists_mvpolynomial_of_bivariate _ _ _ (WeightedPullbackData i r s)).2).2 (hg.mono fun z h => by
        beta_reduce; rw [hτ, hγ]; exact ((h i).2.2.2 r s).2)⟩)
    (fun i => vanishes_on_lifts (fun u => u (γ i 0 0) * u (γ i 1 1) - u (γ i 0 1) * u (γ i 1 0))
      ⟨X (γ i 0 0) * X (γ i 1 1) - X (γ i 0 1) * X (γ i 1 0), fun u => by simp⟩ (hg.mono fun z h => by
        simp only [hγ]; rw [← Matrix.det_fin_two]; exact (h i).1))
    (fun i hi => vanishes_on_lifts (fun u => u (γ i 1 0)) ⟨X _, fun u => aeval_X _ _⟩ (hg.mono fun z h => by
      beta_reduce; rw [hγ]; exact (h i).2.2.1 hi))
    (fun i => (Z (fun u => u (γ i 0 0) * (c * u (.inl (a i, 0))) + u (γ i 0 1) -
      c * u (.inl (i, 0)) * (u (γ i 1 0) * (c * u (.inl (a i, 0))) + u (γ i 1 1)))
      ⟨X (γ i 0 0) * (C ⟨c, arithmetic_analytic_parametrization_base_change⟩ * X (.inl (a i, 0))) + X (γ i 0 1) -
        C ⟨c, arithmetic_analytic_parametrization_base_change⟩ * X (.inl (i, 0)) * (X (γ i 1 0) * (C ⟨c, arithmetic_analytic_parametrization_base_change⟩ * X (.inl (a i, 0))) + X (γ i 1 1)),
        fun u => by simp⟩).2 (hg.mono fun z h => by
          simp only [hγ, hy, hc]; exact sub_eq_zero.2 (h i).2.1))
  rw [hx] at pos
  have ev : ∀ (y : Fin n → ℂ) (G : MvPolynomial (Fin n) K), aeval y G = eval y (map (algebraMap K ℂ) G) := fun y G => by
    rw [eval_map, aeval_def]
  refine ⟨k', _, J, T1, I, coordinate_bilinear_form.trans hk, pos, hcard, fun G hG => (scalar_linear_map G).2 (hz.mono fun z h => (ev _ G).trans
    (h _ (by unfold AnalyticFieldExtensions_1.Z.complexify_polynomials; convert Finset.mem_image_of_mem _ hG))), fun G hG => ?_⟩
  have hj : ContinuousAt AnalyticFieldExtensions_1.complex_coordinate_transform_1 p := continuousAt_pi.2 fun i => ContinuousAt.comp (f := fun z : Fin n → ℂ => z i)
    (AnalyticFieldExtensions_1.Z.AnalyticSubfields.analytic_at_differential_factor_1 EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate (hp i)).continuousAt (continuousAt_apply i p)
  rw [ev]
  exact tendsto_nhds_unique (((continuous_eval (map (algebraMap K ℂ) G)).continuousAt.comp hj).mono_left h_loc_10578)
    (tendsto_const_nhds.congr' (((scalar_linear_map G).1 hG).mono fun z h => h.symm.trans (ev _ G)))

end AnalyticFieldExtensions_2
