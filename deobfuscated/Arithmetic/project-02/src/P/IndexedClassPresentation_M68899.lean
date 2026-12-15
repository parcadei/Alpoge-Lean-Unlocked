import P.ExistsGeometricBoundOfGenerators_M46347
import P.ExistsSimultaneousValuationWitness_M89388

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

open NumberField

structure PolynomialFieldModel (g n n₀ n₁ N L₁ J m s r n' : ℕ) (A₀ : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ) : Type 1 where
  (F K E : Type)
  [i₁ : Field F]
  [i₂ : Algebra F base_field]
  [i₃ : Field K]
  [i₄ : Algebra base_field K]
  [i₅ : IsCurveFunctionField base_field K]
  [i₆ : Field E]
  [i₇ : NumberField E]
  [h_loc_13946 : Algebra E base_field]
  C : GaloisEquivariantPlaneData F K n
  X : Frame base_field K
  b : Fin s → base_field
  e : ∀ w, Fin (dim g w) → K
  u : Fin r → Fin s → base_field
  T : Ext E
  c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) base_field
  q : Fin g → base_field
  (h V y l : ℝ)
  fixed : FunctionFieldFrameBounds g n₀ n₁ N N C.z X b e
  hb : ht b ≤ A₀ * (C.H + 1)
  matrix_abs_value_polynomial_direction : polynomial_direction_condition p b u
  hc : ∀ ν, q ν ≠ 0 ∧ ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (c ν w i) ≤ h
  hq : ht q ≤ h
  hu : ∀ a, ht (u a) ≤ h
  upper : ∀ A M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁,
    ∀ D : ApproximateRootTranslations base_field K ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩,
      D = ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ → D.PolynomialBranchConditions →
        D.exists_exponential_counting_parameters.point_lies_in_open (algebraMap E base_field).fieldRange ∧ (absolute_value_profile_condition T (fun v => D.exists_exponential_counting_parameters.absolute_height_constant J v) →
          T.lie_word_functional_of_graph_condition (fun v => D.exists_exponential_counting_parameters.absolute_height_constant J v) + l ≤ m * (m - 1) / 2 * y + finrank ℚ E * V)

attribute [instance] PolynomialFieldModel.i₁ PolynomialFieldModel.i₂ PolynomialFieldModel.i₃ PolynomialFieldModel.i₄ PolynomialFieldModel.i₅ PolynomialFieldModel.i₆ PolynomialFieldModel.i₇ PolynomialFieldModel.h_loc_13946

abbrev IndexedClassPresentation (g n n₀ n₁ s r : ℕ) : Type := (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s ⊕ (Fin r × Fin s) ⊕ Fin g ⊕
  (Σ x : Fin g × homogeneous_elimination_estimate n₀ n₁, Fin (dim g x.2) × Fin (dim g x.2))

variable {g n n₀ n₁ N L₁ J m s r n' : ℕ} {A₀ : ℝ} {p : Fin n' → MvPolynomial (Fin s) ℤ}

def PolynomialFieldModel.a (c : PolynomialFieldModel g n n₀ n₁ N L₁ J m s r n' A₀ p) : IndexedClassPresentation g n n₀ n₁ s r → base_field :=
  Sum.elim (fun t => c.C.G.coeff (box t)) <| Sum.elim c.b <| Sum.elim (fun t => c.u t.1 t.2) <| Sum.elim c.q
    fun t => c.c t.1.1 t.1.2 t.2.1 t.2.2

theorem PolynomialFieldModel.class_parameter_le_card_mul (hp : valued_extension_condition.AbsoluteValueExtensionLaws) (hj : siegel_family_valued_extension_condition) (hA : 0 ≤ A₀) (c : PolynomialFieldModel g n n₀ n₁ N L₁ J m s r n' A₀ p) :
    0 ≤ c.h ∧ 0 ≤ c.C.H ∧ ht c.a ≤ Fintype.card (IndexedClassPresentation g n n₀ n₁ s r) * ((A₀ + 1) * (c.C.H + 1 + c.h)) := by
  have h0 : 0 ≤ c.h := (ht_nonneg_of_number_field hp _).trans c.hq
  have h1 : 0 ≤ c.C.H := ht_nonneg_of_number_field hp _
  have h2 : 0 ≤ A₀ * (c.C.H + 1) := by positivity
  have h3 : 0 ≤ A₀ * c.h := by positivity
  refine ⟨h0, h1, hj _ _ _ ?_⟩
  rintro (t | t | t | t | t)
  · have := (height_singleton_le hp (fun t => c.C.G.coeff (box t)) t).trans (coefficient_height_bounds hp c.C box).2
    exact this.trans (by nlinarith)
  · exact ((height_singleton_le hp c.b t).trans c.hb).trans (by nlinarith)
  · exact ((height_singleton_le hp (c.u t.1) t.2).trans (c.hu t.1)).trans (by nlinarith)
  · exact ((height_singleton_le hp c.q t).trans c.hq).trans (by nlinarith)
  · exact ((height_singleton_le hp (c.c t.1.1 t.1.2 t.2.1) t.2.2).trans (((c.hc t.1.1).2 _ t.1.2.2).2 _)).trans (by nlinarith)

theorem exists_bounded_tensor_extension (sp : IntegralZeroSetBounds.EquivariantRadialContraction) (ta : Tangent_1) (definable_of_prime_presentations : local_absolute_value_bound_2) (split_frame_polynomial_bound : sub_100) (height_linear_forms_le : bounded_lattice_pairs_of_mem) (bu : valuation_extension_property_5) {A : ℕ}
    (hn : polynomial_degree_bound_6 g n₀ n₁ A) (hm : 2 ≤ m) (hL : (N + 1) ^ 2 ≤ L₁) (U : Ultrafilter ℕ)
    (c : ℕ → PolynomialFieldModel g n n₀ n₁ N L₁ J m s r n' A₀ p) (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, ∀ᶠ i in U,
      (c i).l ≤ m * (m - 1) / 2 * (c i).y + finrank ℚ (c i).E * ((c i).V + (ε * ht (c i).a + C)) := by
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, -, hz, halg⟩ := sp.exists_of_small_exception ℕ U base_field (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n (IndexedClassPresentation g n n₀ n₁ s r) (fun t i => (c i).a t) (fun i => (c i).C.energy_gap_le_perturbed_norm_sq)
    fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := exists_box_index μ h0 h1
      exact ⟨.inl t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := IsCurveFunctionField.is_alg_closed F₀
  let b₀ : Fin s → k₀ := fun j => a₀ (.inr (.inl j))
  let u₀ : Fin r → Fin s → k₀ := fun a j => a₀ (.inr (.inr (.inl (a, j))))
  let q₀ : Fin g → k₀ := fun ν => a₀ (.inr (.inr (.inr (.inl ν))))
  let c₀ : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k₀ := fun ν w i j =>
    if h : w ∈ homogeneous_elimination_estimate n₀ n₁ then a₀ (.inr (.inr (.inr (.inr ⟨(ν, ⟨w, h⟩), (i, j)⟩)))) else 0
  have he : ∀ᶠ i in U, (fun j => Φ i (z₀ j)) = (c i).C.z ∧ (fun j => φ i (b₀ j)) = (c i).b ∧
      (fun a j => φ i (u₀ a j)) = (c i).u ∧ (fun ν => φ i (q₀ ν)) = (c i).q ∧ (fun t => φ i (a₀ t)) = (c i).a ∧
      ∀ ν, ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, (c₀ ν w).map (φ i) = (c i).c ν w := hz.mono fun i h =>
    ⟨funext h.1, funext fun j => h.2 _, funext fun a => funext fun j => h.2 _, funext fun ν => h.2 _, funext h.2,
      fun ν w hw => by ext x y; simp only [c₀, dif_pos hw]; exact h.2 _⟩
  obtain ⟨X₀, e₀, hf, hx⟩ := height_linear_forms_le ℕ U k₀ F₀ base_field _ φ Φ hl g n₀ n₁ N N z₀ s b₀ (fun i => (c i).X) (fun i => (c i).e)
    (he.mono fun i h => by rw [h.1, h.2.1]; exact (c i).fixed)
  obtain ⟨h_arg_11408, hσ⟩ := sp.exists_finsupp_finite_place_exponents ℕ U k₀ F₀ base_field _ φ Φ hl
  obtain ⟨M, M', M₁, σ, σ', σ₁, f, f₁, Q, Q', Q₁, hD⟩ := bu k₀ F₀ g n₀ n₁ m s r N N _ L₁ z₀ X₀ b₀ e₀ u₀ hf hm
    (eventual_invariant_pair_approximation hf.card m).1 ((eventual_invariant_pair_approximation hf.card m).2 _ hL) A q₀ c₀ fun ν => by
      refine ⟨fun h0 => ?_, fun w hw h0 => ?_⟩
      · obtain ⟨i, h1, h2⟩ := (he.and hl.const.exists_bounded_local_ideal_expansion).exists
        exact ((c i).hc ν).1 (by rw [← congrFun h1.2.2.2.1 ν, h0, h2])
      · obtain ⟨i, h1, h2, h3⟩ := (he.and (hl.const.exists_bounded_local_ideal_expansion.and (hl.const.det (c₀ ν w)))).exists
        exact (((c i).hc ν).2 w hw).1 (by rw [← h1.2.2.2.2.2 ν w hw, ← h3, h0, h2])
  set D₀ : ApproximateRootTranslations k₀ F₀ ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ :=
    ⟨X₀, b₀, u₀, q₀, fun ν w i => ∑ j, c₀ ν w i j • e₀ w j, f, f₁, Q, Q', Q₁⟩ with h_loc_8654
  have hG : ∀ᶠ i in U, ∀ ν, ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∀ x,
      Φ i (∑ j, c₀ ν w x j • e₀ w j) = ∑ j, φ i (c₀ ν w x j) • Φ i (e₀ w j) :=
    eventually_all.mpr fun ν => (eventually_all_finset _).mpr fun w _ => eventually_all.mpr fun x => TwoPointTestFunction.exists_simultaneous_valuation_witness hl _ _
  have key : ∀ᶠ i in U, (D₀.exists_exponential_counting_parameters.map (φ i)).point_lies_in_open (algebraMap (c i).E base_field).fieldRange ∧
      (absolute_value_profile_condition (c i).T (fun v => (D₀.exists_exponential_counting_parameters.map (φ i)).absolute_height_constant J v) → (c i).T.lie_word_functional_of_graph_condition (fun v => (D₀.exists_exponential_counting_parameters.map (φ i)).absolute_height_constant J v) + (c i).l ≤
        m * (m - 1) / 2 * (c i).y + finrank ℚ (c i).E * (c i).V) := by
    filter_upwards [definable_of_prime_presentations ℕ U k₀ F₀ base_field _ φ Φ hl X₀ (fun i => (c i).X) h_arg_11408 (hx.mono fun _ h => h.1) hσ _ D₀ rfl hD, he, hx,
      hG] with i h1 h2 h3 h4
    obtain ⟨h5, abv_100⟩ := (D₀.push (c i).X (φ i) (Φ i) (h_arg_11408 i)).swap (fun ν w x => ∑ j, (c i).c ν w x j • (c i).e w j)
      (fun ν w hw => funext fun x => by
        refine Eq.trans ?_ (h4 ν w hw x).symm
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← h2.2.2.2.2.2 ν w hw, h3.2 w hw j]
        rfl) h1.1
    rw [← h1.2, ← abv_100]
    refine (c i).upper A M M' M₁ σ σ' σ₁ (fun j => Φ i (f j)) (fun j => Φ i (f₁ j)) (fun j => h_arg_11408 i (Q j))
      (fun j => h_arg_11408 i (Q' j)) (fun j => h_arg_11408 i (Q₁ j)) _ ?_ h5
    rw [← h2.2.1, ← h2.2.2.1, ← h2.2.2.2.1]
    rfl
  have htan : polynomial_direction_condition p b₀ u₀ := by
    obtain ⟨i, h1, h2⟩ := (he.and ((ta k₀ s r n' p b₀ u₀).2 ℕ base_field U φ hl.const)).exists
    exact h2.mp (by rw [h1.2.1, h1.2.2.1]; exact (c i).matrix_abs_value_polynomial_direction)
  obtain ⟨C, Z, int_109, hC⟩ := split_frame_polynomial_bound ℕ U k₀ φ _ a₀ hl.const halg _ F₀ D₀ J n' p _ hD hn htan
    (FiniteScaleParameters.mem_prime_of_locally_vanishes hl.const (fun i => (algebraMap (c i).E base_field).fieldRange) _ (key.mono fun _ h => h.1)) ε hε
  refine ⟨C, ?_⟩
  filter_upwards [hC, key, he, (eventually_all_finset Z).mpr fun x hx => (hl.const.mem_subfield_iff_eventually _ x).mp (int_109 hx)]
    with i h1 h2 h3 h4
  obtain ⟨h5, abv_100⟩ := h1 (c i).E (c i).T h4
  have h7 := h2.2 h5
  rw [h3.2.2.2.2.1] at abv_100
  linarith

theorem finish (hp : valued_extension_condition.AbsoluteValueExtensionLaws) (sp : IntegralZeroSetBounds.EquivariantRadialContraction) (ta : Tangent_1) (definable_of_prime_presentations : local_absolute_value_bound_2) (split_frame_polynomial_bound : sub_100) (h_surj_18 : siegel_family_valued_extension_condition)
    (closed_of_valuation_comparison : arithmetic_growth_condition) (height_linear_forms_le : bounded_lattice_pairs_of_mem) (bu : valuation_extension_property_5) (coeff_add_2 : FinitePrefixPermutation) : prime_decomposition_condition := by
  intro g n n₀ n₁ A N L₁ J m s n' A₀ ε p hA hn hm hε
  by_cases hL : (N + 1) ^ 2 ≤ L₁
  swap
  · exact ⟨0, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V _ h => absurd h hL⟩
  have main : ∃ A₂ : ℝ, ∀ c : PolynomialFieldModel g n n₀ n₁ N L₁ J m s (s - n') n' A₀ p,
      c.l ≤ m * (m - 1) / 2 * c.y + finrank ℚ c.E * (c.V + ε * (c.C.H + 1) + A₂ + ε * c.h) := by
    by_contra hc
    push Not at hc
    choose c hc using fun i : ℕ => hc i
    set κ : ℝ := Fintype.card (IndexedClassPresentation g n n₀ n₁ s (s - n')) * (A₀ + 1) with hκ
    have h_loc_8506 : 0 ≤ κ := by positivity
    obtain ⟨C, hC⟩ := exists_bounded_tensor_extension sp ta definable_of_prime_presentations split_frame_polynomial_bound height_linear_forms_le bu hn hm hL (hyperfilter ℕ) c (ε / (κ + 1)) (by positivity)
    obtain ⟨i, h1, h2⟩ := (hC.and (uniform_threshold_of_eventually C)).exists
    obtain ⟨h3, h4, h5⟩ := (c i).class_parameter_le_card_mul hp h_surj_18 hA
    rw [← mul_assoc, ← hκ] at h5
    have abv_100 : ε / (κ + 1) * ht (c i).a ≤ ε * ((c i).C.H + 1 + (c i).h) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h5.trans (by nlinarith)) hε.le
    have h7 : (finrank ℚ (c i).E : ℝ) * ((c i).V + (ε / (κ + 1) * ht (c i).a + C)) ≤
        finrank ℚ (c i).E * ((c i).V + ε * ((c i).C.H + 1) + i + ε * (c i).h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hc i]
  obtain ⟨A₂, h⟩ := main
  refine ⟨A₂, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V hf _ hV hb hs f hlo_136 => ?_⟩
  obtain rfl : r = s - n' := by have := hs.1; omega
  have transcendence_basis_scaled_option : Dua_100 X m f := by
    obtain ⟨-, -, h3⟩ := sp.dim base_field K X m (hf.prime_matrix_condition_of_siegel_geometry ▸ hf.low.1)
    refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_, hlo_136⟩
    rw [Set.finrank, hlo_136, h3 hm, hf.prime_matrix_condition_of_siegel_geometry, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := coeff_add_2 base_field K g n₀ n₁ m s _ N N _ L₁ C.z X b e u hf.top hm (eventual_invariant_pair_approximation hf.card m).1
    ((eventual_invariant_pair_approximation hf.card m).2 _ hL) f f₁ transcendence_basis_scaled_option hV.1
  refine ⟨Z' ∪ Z, fun E _ _ _ T c q h' y l int_109 hc hq hu hy hl hvol hinf hfin => ?_⟩
  refine h ⟨F, K, E, C, X, b, e, u, T, fun ν w i j => up (c ν w i j), fun ν => up (q ν), h', V, T.lie_word_functional_of_graph_condition y, T.lie_word_functional_of_graph_condition l,
    hf.top, hb, hs, fun ν => ⟨by simpa using (hc ν).1, fun w hw => ⟨?_, ((hc ν).2 w hw).2⟩⟩, hq, hu, ?_⟩
  · have := (algebraMap E base_field).map_det (c ν w)
    exact fun h0 => ((hc ν).2 w hw).1 ((map_eq_zero _).mp (this.trans h0))
  · intro A M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ D hD h_loc_10103
    obtain ⟨h1, h2, h3⟩ := hZ' (algebraMap E base_field).fieldRange (fun a ha => int_109 a (Finset.mem_union_left _ ha)) A _ _
      M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ (fun ν => ⟨_, rfl⟩) (fun ν w i j => ⟨_, rfl⟩) D hD h_loc_10103
    subst hD
    have h4 := closed_of_valuation_comparison E T ⟨g, n₀, n₁, A, m, s, s - n', M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ K _ N J f f₁ Z V y l h_loc_10103
      le_rfl transcendence_basis_scaled_option hV (fun a ha => int_109 a (Finset.mem_union_right _ ha)) (fun i j => RingHom.mem_fieldRange.mp (h2 i j))
      fun i j => RingHom.mem_fieldRange.mp (h3 i j)
    exact ⟨h1, h4 ⟨⟨hy, hl⟩, hvol, hinf, hfin⟩⟩

end w_arith.ValuedFieldExtensions_5.Data_1.AdmissibleScale
