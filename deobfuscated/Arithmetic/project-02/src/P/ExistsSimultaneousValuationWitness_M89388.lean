import P.TranslatedThresholdFamily_M97857

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem elimination_indices_mem (n₀ n₁ : ℕ) : 2 ∈ homogeneous_elimination_estimate n₀ n₁ ∧ n₀ ∈ homogeneous_elimination_estimate n₀ n₁ ∧ n₁ ∈ homogeneous_elimination_estimate n₀ n₁ ∧
    2 * n₀ + n₁ - 1 ∈ homogeneous_elimination_estimate n₀ n₁ ∧ 2 * n₀ + n₁ + 1 ∈ homogeneous_elimination_estimate n₀ n₁ := by simp [homogeneous_elimination_estimate]

theorem ApproximateRootTranslations.swap {S : ValuativeRankOneBounds} (D : ApproximateRootTranslations k K S) (G : Fin S.g → ∀ w, Fin (dim S.g w) → K)
    (h : ∀ ν, ∀ w ∈ homogeneous_elimination_estimate S.n₀ S.n₁, G ν w = D.G ν w) (hD : D.PolynomialBranchConditions) :
    ApproximateRootTranslations.PolynomialBranchConditions { D with G := G } ∧ ApproximateRootTranslations.exists_exponential_counting_parameters { D with G := G } = D.exists_exponential_counting_parameters := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := elimination_indices_mem S.n₀ S.n₁
  have hc : ApproximateRootTranslations.one_le_valuation_of_integral_ratios { D with G := G } = D.one_le_valuation_of_integral_ratios := by
    funext ν
    simp only [ApproximateRootTranslations.one_le_valuation_of_integral_ratios, h ν _ h1, h ν _ h2, h ν _ h3, h ν _ h4, h ν _ h5]
  refine ⟨⟨hD.low, hD.prime_matrix_condition_of_siegel_geometry, hD.branch, hD.eq_zero_of_grid_vanishing, hD.exists_integral_tuple_of_valuation_bound, fun ν => ⟨(hD.cell ν).1, ?_, fun w hw => ?_⟩, hD.basis,
    hD.unit⟩, ?_⟩
  · rw [hc]; exact (hD.cell ν).2.1
  · show Dua_100 D.X w (G ν w)
    rw [h ν w hw]; exact (hD.cell ν).2.2 w hw
  · simp only [ApproximateRootTranslations.exists_exponential_counting_parameters, hc]

theorem FiniteScaleParameters.mem_prime_of_locally_vanishes {I k' : Type} [Field k'] {U : Filter I} {φ : I → k → k'} (h : EventuallyFieldHom U (B := fun _ => k') φ)
    (E : I → Subfield k') {S : ValuativeRankOneBounds} (z : FiniteScaleParameters k S) (hz : ∀ᶠ i in U, (z.map (φ i)).point_lies_in_open (E i)) :
    z.point_lies_in_open (h.subfield_preimage_family E) :=
  ⟨fun j => hz.mono fun _ x => x.1 j, fun a j => hz.mono fun _ x => x.2.1 a j, fun j => hz.mono fun _ x => x.2.2.1 j,
    fun j => hz.mono fun _ x => x.2.2.2.1 j, fun j => hz.mono fun _ x => x.2.2.2.2.1 j,
    fun a j => hz.mono fun _ x => x.2.2.2.2.2.1 a j, fun a j => hz.mono fun _ x => x.2.2.2.2.2.2.1 a j, fun ν =>
    have hν := hz.mono fun _ x => x.2.2.2.2.2.2.2 ν
    ⟨hν.mono fun _ x => x.1, fun a j => hν.mono fun _ x => x.2.1 a j,
      fun a j => ⟨hν.mono fun _ x => (x.2.2.1 a j).1, hν.mono fun _ x => (x.2.2.1 a j).2⟩,
      fun a j => hν.mono fun _ x => x.2.2.2.1 a j, fun a j => hν.mono fun _ x => x.2.2.2.2.1 a j,
      fun a j => hν.mono fun _ x => x.2.2.2.2.2.1 a j, fun a j => hν.mono fun _ x => x.2.2.2.2.2.2 a j⟩⟩

variable {g n₀ n₁ N L s : ℕ} {z : Fin 2 → K} {X : Frame k K} {b : Fin s → k} {e : ∀ w, Fin (dim g w) → K}

theorem FunctionFieldFrameBounds.top (h : FunctionFieldFrameBounds g n₀ n₁ N L z X b e) : FunctionFieldFrameBounds g n₀ n₁ N N z X b e :=
  ⟨h.low, h.prime_matrix_condition_of_siegel_geometry, h.x, h.branch, h.ne, ⟨h.exists_integral_tuple_of_valuation_bound.1.trans h.exists_integral_tuple_of_valuation_bound.2, le_rfl⟩, h.basis⟩

theorem FunctionFieldFrameBounds.mono (h : FunctionFieldFrameBounds g n₀ n₁ N L z X b e) {N' : ℕ} (hN : N ≤ N') : FunctionFieldFrameBounds g n₀ n₁ N' L z X b e := by
  obtain ⟨j, l, l', h1, h2, h3⟩ := h.x
  refine ⟨h.low, h.prime_matrix_condition_of_siegel_geometry, ⟨j, l, l', h1.trans hN, h2.trans hN, h3⟩, h.branch, h.ne, ⟨h.exists_integral_tuple_of_valuation_bound.1, h.exists_integral_tuple_of_valuation_bound.2.trans hN⟩,
    fun w hw => ⟨(h.basis w hw).1, ?_⟩⟩
  obtain ⟨J, h4, h5⟩ := (h.basis w hw).2
  exact ⟨J, fun j => ⟨(h4 j).1.trans ⟨hN, hN, hN⟩, (h4 j).2⟩, h5⟩

theorem FunctionFieldFrameBounds.card (h : FunctionFieldFrameBounds g n₀ n₁ N L z X b e) : finrank_adjoin_le_card_of_galois_labels X + s ≤ N := by
  have := h.exists_integral_tuple_of_valuation_bound.1.trans h.exists_integral_tuple_of_valuation_bound.2
  omega

theorem eventual_invariant_pair_approximation (h : finrank_adjoin_le_card_of_galois_labels X + s ≤ N) (m : ℕ) : InvariantPairApproximation X s m (N * m * N + N) ∧ ∀ L ≥ (N + 1) ^ 2, InvariantPairApproximation X s 1 L := by
  have h1 : s * m * finrank_adjoin_le_card_of_galois_labels X ≤ N * m * N := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have h2 : s * finrank_adjoin_le_card_of_galois_labels X ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨by unfold InvariantPairApproximation; omega, fun L hL => ?_⟩
  unfold InvariantPairApproximation
  nlinarith

def box {n : ℕ} (t : Fin (n + 1) × Fin (n + 1)) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![t.1, t.2]

theorem exists_box_index {n : ℕ} (m : Fin 2 →₀ ℕ) (h0 : m 0 ≤ n) (h1 : m 1 ≤ n) : ∃ t : Fin (n + 1) × Fin (n + 1), box t = m :=
  ⟨(⟨m 0, by omega⟩, ⟨m 1, by omega⟩), by ext j; fin_cases j <;> simp [box]⟩

theorem coefficient_height_bounds (hp : valued_extension_condition.AbsoluteValueExtensionLaws) {F K : Type} [Field F] [Algebra F base_field] [Field K] [Algebra base_field K] {n : ℕ}
    (C : GaloisEquivariantPlaneData F K n) {κ : Type} [Finite κ] (μ : κ → Fin 2 →₀ ℕ) :
    0 ≤ ht (fun t => C.G.coeff (μ t)) ∧ ht (fun t => C.G.coeff (μ t)) ≤ C.H :=
  hp.part.1 _ _ _ _ fun t => by
    by_cases h : C.G.coeff (μ t) = 0
    · exact .inl h
    · exact .inr (.inr ⟨⟨μ t, MvPolynomial.mem_support_iff.mpr h⟩, rfl⟩)

theorem height_singleton_le (hp : valued_extension_condition.AbsoluteValueExtensionLaws) {κ : Type} [Finite κ] (a : κ → base_field) (t : κ) : ht ![a t] ≤ ht a :=
  (hp.part.1 _ _ a _ fun j => .inr (.inr ⟨t, by fin_cases j; rfl⟩)).2

theorem ht_nonneg_of_number_field (hp : valued_extension_condition.AbsoluteValueExtensionLaws) {κ : Type} [Finite κ] (a : κ → base_field) : 0 ≤ ht a :=
  (hp.part.1 _ _ a a fun j => .inr (.inr ⟨j, rfl⟩)).1

theorem uniform_threshold_of_eventually (C : ℝ) : ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), C ≤ i :=
  (Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop C) :)

theorem TwoPointTestFunction.exists_simultaneous_valuation_witness {I : Type} {U : Ultrafilter I} {k' : Type} {F : I → Type} [Field k'] [∀ i, Field (F i)]
    [∀ i, Algebra k' (F i)] {φ : I → k → k'} {Φ : ∀ i, K → F i} (h : TwoPointTestFunction U φ Φ) {r : ℕ} (c : Fin r → k)
    (f : Fin r → K) : ∀ᶠ i in U, Φ i (∑ j, c j • f j) = ∑ j, φ i (c j) • Φ i (f j) := by
  filter_upwards [h.hom.weighted_laurent_linear_combination Finset.univ (fun j => algebraMap k K (c j)) f,
    eventually_all.mpr fun j => h.comm (c j)] with i h1 h2
  simp only [Algebra.smul_def, h1, h2]

end w_arith.ValuedFieldExtensions_5.Data_1
