import Mathlib
import P.ExistsFixedTripotentOfIdempotent_M34023

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2

namespace ContinuousMvPolynomial_1

open MvPolynomial LinearApproximation Filter Topology

noncomputable section

variable {ι : Type}

structure GradedFractionGenerators (V : ℕ → Submodule ℝ (Mie_100 ι)) : Prop where
  one : ∀ d, (1 : Mie_100 ι) ∈ V d
  mono : ∀ {d e : ℕ}, d ≤ e → V d ≤ V e
  mul : ∀ {d e : ℕ} {f g : Mie_100 ι}, f ∈ V d → g ∈ V e → f * g ∈ V (d + e)

variable {V : ℕ → Submodule ℝ (Mie_100 ι)}

theorem GradedFractionGenerators.const (hV : GradedFractionGenerators V) (d : ℕ) (c : ℝ) : (fun _ : ι → ℝ => c) ∈ V d := by
  convert (V d).smul_mem c (hV.one d) using 1
  funext x; simp

def lie_filtration_condition (V : ℕ → Submodule ℝ (Mie_100 ι)) (d : ℕ) (F : (ι → ℝ) → ℂ) : Prop :=
  (fun x => (F x).re) ∈ V d ∧ (fun x => (F x).im) ∈ V d

theorem lie_filtration_condition.const (hV : GradedFractionGenerators V) (d : ℕ) (c : ℂ) : lie_filtration_condition V d (fun _ => c) := ⟨hV.const d c.re, hV.const d c.im⟩

theorem lie_filtration_condition.mono (hV : GradedFractionGenerators V) {d e : ℕ} (h : d ≤ e) {F : (ι → ℝ) → ℂ} (hF : lie_filtration_condition V d F) : lie_filtration_condition V e F :=
  ⟨hV.mono h hF.1, hV.mono h hF.2⟩

theorem lie_filtration_condition.lie_filtration_of_mem (hV : GradedFractionGenerators V) {d : ℕ} {f : Mie_100 ι} (hf : f ∈ V d) : lie_filtration_condition V d (fun x => (f x : ℂ)) := by
  refine ⟨?_, ?_⟩
  · exact hf
  · exact hV.const d 0

theorem lie_filtration_condition.add {d : ℕ} {F G : (ι → ℝ) → ℂ} (hF : lie_filtration_condition V d F) (hG : lie_filtration_condition V d G) :
    lie_filtration_condition V d (fun x => F x + G x) :=
  ⟨by convert (V d).add_mem hF.1 hG.1 using 1 <;> funext x <;> simp,
   by convert (V d).add_mem hF.2 hG.2 using 1 <;> funext x <;> simp⟩

theorem lie_filtration_condition.fg_adjoin_and_is_transcendence_basis {d : ℕ} {F G : (ι → ℝ) → ℂ} (hF : lie_filtration_condition V d F) (hG : lie_filtration_condition V d G) :
    lie_filtration_condition V d (fun x => F x - G x) :=
  ⟨by convert (V d).sub_mem hF.1 hG.1 using 1 <;> funext x <;> simp,
   by convert (V d).sub_mem hF.2 hG.2 using 1 <;> funext x <;> simp⟩

theorem lie_filtration_condition.mul (hV : GradedFractionGenerators V) {d e : ℕ} {F G : (ι → ℝ) → ℂ} (hF : lie_filtration_condition V d F) (hG : lie_filtration_condition V e G) :
    lie_filtration_condition V (d + e) (fun x => F x * G x) :=
  ⟨by convert (V (d + e)).sub_mem (hV.mul hF.1 hG.1) (hV.mul hF.2 hG.2) using 1 <;> funext x <;> simp,
   by convert (V (d + e)).add_mem (hV.mul hF.1 hG.2) (hV.mul hF.2 hG.1) using 1 <;> funext x <;> simp⟩

theorem lie_filtration_condition.pol_100 {α : Type} (s : Finset α) {d : ℕ} (F : α → (ι → ℝ) → ℂ) (h : ∀ a ∈ s, lie_filtration_condition V d (F a)) :
    lie_filtration_condition V d (fun x => ∑ a ∈ s, F a x) :=
  ⟨by convert (V d).sum_mem (fun a ha => (h a ha).1) using 1 <;> funext x <;> simp [Finset.sum_apply, Complex.re_sum],
   by convert (V d).sum_mem (fun a ha => (h a ha).2) using 1 <;> funext x <;> simp [Finset.sum_apply, Complex.im_sum]⟩

theorem lie_filtration_condition.witt_filtration_finset_prod (hV : GradedFractionGenerators V) {α : Type} [DecidableEq α] (s : Finset α) (dg : α → ℕ) (F : α → (ι → ℝ) → ℂ)
    (h : ∀ a ∈ s, lie_filtration_condition V (dg a) (F a)) : lie_filtration_condition V (∑ a ∈ s, dg a) (fun x => ∏ a ∈ s, F a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using lie_filtration_condition.const hV 0 1
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp only [Finset.prod_insert ha]
    exact lie_filtration_condition.mul hV (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem lie_filtration_condition.pow (hV : GradedFractionGenerators V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : lie_filtration_condition V d F) (m : ℕ) :
    lie_filtration_condition V (d * m) (fun x => F x ^ m) := by
  induction m with
  | zero => simpa using lie_filtration_condition.const hV 0 1
  | succ m ih =>
    simp only [pow_succ]
    rw [Nat.mul_succ]
    exact lie_filtration_condition.mul hV ih hF

theorem lie_filtration_condition.exists_bounded_radical_certificate (hV : GradedFractionGenerators V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : lie_filtration_condition V d F) :
    (fun x => Complex.normSq (F x)) ∈ V (2 * d) := by
  rw [two_mul]
  convert (V (d + d)).add_mem (hV.mul hF.1 hF.1) (hV.mul hF.2 hF.2) using 1
  funext x; simp [Complex.normSq_apply]

theorem lie_filtration_condition.eval (hV : GradedFractionGenerators V) {n : ℕ} (J : (ι → ℝ) → Fin n → ℂ) (blo_104 : ∀ k, lie_filtration_condition V 4 (fun x => J x k))
    (G : MvPolynomial (Fin n) ℂ) {δ : ℕ} (hG : G.totalDegree ≤ δ) :
    lie_filtration_condition V (4 * δ) (fun x => MvPolynomial.eval (J x) G) := by
  have e : (fun x => MvPolynomial.eval (J x) G) = fun x => ∑ m ∈ G.support, G.coeff m * ∏ i, J x i ^ m i := by
    funext x; exact MvPolynomial.eval_eq' (J x) G
  rw [e]
  refine lie_filtration_condition.pol_100 _ _ fun m hm => ?_
  have h1 : lie_filtration_condition V (0 + ∑ i, 4 * m i) (fun x => G.coeff m * ∏ i, J x i ^ m i) :=
    lie_filtration_condition.mul hV (lie_filtration_condition.const hV 0 _) (lie_filtration_condition.witt_filtration_finset_prod hV Finset.univ (fun i => 4 * m i) (fun i x => J x i ^ m i)
      (fun i _ => lie_filtration_condition.pow hV (blo_104 i) (m i)))
  refine lie_filtration_condition.mono hV ?_ h1
  rw [zero_add, ← Finset.mul_sum]
  refine Nat.mul_le_mul_left 4 (le_trans ?_ hG)
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

def transformed_complex_coordinate {n : ℕ} (a : Fin n → Fin n) (z : Fin n → ℂ) (e : Fin n → Fin 2 → Fin 2 → ℝ) (i : Fin n) : ℂ :=
  (e i 0 0 : ℂ) * z (a i) + (e i 0 1 : ℂ) - z i * ((e i 1 0 : ℂ) * z (a i) + (e i 1 1 : ℂ))

def polynomial_coordinate_error {n : ℕ} (IndependentResidueFamily : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (j z : Fin n → ℂ)
    (e : Fin n → Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ G ∈ IndependentResidueFamily, Complex.normSq (MvPolynomial.eval j G) + ∑ i, Complex.normSq (transformed_complex_coordinate a z e i)

theorem continuous_block_family (hV : GradedFractionGenerators V) {n δ : ℕ} (IndependentResidueFamily : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n)
    (hG : ∀ G ∈ IndependentResidueFamily, G.totalDegree ≤ δ) (J Z : (ι → ℝ) → Fin n → ℂ) (E : (ι → ℝ) → Fin n → Fin 2 → Fin 2 → ℝ)
    (blo_104 : ∀ k, lie_filtration_condition V 4 (fun x => J x k)) (int_109 : ∀ k, lie_filtration_condition V 1 (fun x => Z x k))
    (hE : ∀ i r s, (fun x => E x i r s) ∈ V 1) :
    (fun x => polynomial_coordinate_error IndependentResidueFamily a (J x) (Z x) (E x)) ∈ V (8 * δ + 6) := by
  have h1 : ∀ G ∈ IndependentResidueFamily, (fun x => Complex.normSq (MvPolynomial.eval (J x) G)) ∈ V (8 * δ + 6) := fun G hG' =>
    hV.mono (by omega) (lie_filtration_condition.exists_bounded_radical_certificate hV (lie_filtration_condition.eval hV J blo_104 G (hG G hG')))
  have h2 : ∀ i, (fun x => Complex.normSq (transformed_complex_coordinate a (Z x) (E x) i)) ∈ V (8 * δ + 6) := fun i => by
    have c : ∀ r s, lie_filtration_condition V 1 (fun x => (E x i r s : ℂ)) := fun r s => lie_filtration_condition.lie_filtration_of_mem hV (hE i r s)
    have t1 : lie_filtration_condition V 3 (fun x => (E x i 0 0 : ℂ) * Z x (a i) + (E x i 0 1 : ℂ)) :=
      lie_filtration_condition.mono hV (by norm_num) (lie_filtration_condition.add (lie_filtration_condition.mul hV (c 0 0) (int_109 (a i))) (lie_filtration_condition.mono hV (by norm_num) (c 0 1)))
    have t2 : lie_filtration_condition V 3 (fun x => Z x i * ((E x i 1 0 : ℂ) * Z x (a i) + (E x i 1 1 : ℂ))) :=
      lie_filtration_condition.mul hV (int_109 i) (lie_filtration_condition.add (lie_filtration_condition.mul hV (c 1 0) (int_109 (a i))) (lie_filtration_condition.mono hV (by norm_num) (c 1 1)))
    exact hV.mono (by omega) (lie_filtration_condition.exists_bounded_radical_certificate hV (lie_filtration_condition.fg_adjoin_and_is_transcendence_basis t1 t2))
  have h3 := (V (8 * δ + 6)).add_mem ((V (8 * δ + 6)).sum_mem h1) ((V (8 * δ + 6)).sum_mem (t := Finset.univ) fun i _ => h2 i)
  convert h3 using 1
  funext x; simp [polynomial_coordinate_error, Finset.sum_apply]


def indexed_substitution_condition (ι : Type) (d : ℕ) : Submodule ℝ (Mie_100 ι) where
  carrier := {f | ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ d ∧ ∀ x, MvPolynomial.eval x F = f x}
  add_mem' := by
    rintro f g ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F + G, (totalDegree_add F G).trans (max_le hF hG), fun x => by simp [hF', hG']⟩
  zero_mem' := ⟨0, by simp, fun x => by simp⟩
  smul_mem' := by
    rintro c f ⟨F, hF, hF'⟩
    refine ⟨C c * F, (totalDegree_mul _ _).trans (by simpa using hF), fun x => ?_⟩
    simp [hF']

theorem indexed_substitution_condition.transfer_invariant_valuation_predicate : GradedFractionGenerators (indexed_substitution_condition ι) where
  one d := ⟨1, by simp, fun x => by simp⟩
  mono {d e} h := by
    rintro f ⟨F, hF, hF'⟩
    exact ⟨F, hF.trans h, hF'⟩
  mul {d e f g} := by
    rintro ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F * G, (totalDegree_mul F G).trans (add_le_add hF hG), fun x => by simp [hF', hG']⟩

theorem coeff_mem_of_mem_span [Fintype ι] [DecidableEq ι] (L : List (Mie_100 ι)) (i : ι) : (fun x : ι → ℝ => x i) ∈ W L :=
  Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

theorem W.transfer_invariant_valuation_predicate [Fintype ι] [DecidableEq ι] (al : alg_of_size_of_invariant_siegel_quot) (L : List (Mie_100 ι)) : GradedFractionGenerators (fun d => W L ^ d) where
  one d := by
    have h1 : (1 : Mie_100 ι) ∈ W L := Submodule.subset_span (Or.inl (Or.inl rfl))
    simpa using Submodule.pow_mem_pow (W L) h1 d
  mono {d e} h := (al.1 ι L 0 d).1 e h
  mul {d e f g} hf hg := by
    show f * g ∈ W L ^ (d + e)
    rw [pow_add]
    exact Submodule.mul_mem_mul hf hg

theorem multilinear_map_list_sum : ∀ k x : ℕ, ContinuousDifferentiability_1.exists_ring_maps_with_nilpotent_images k x = LinearApproximation.exists_ring_maps_with_nilpotent_images k x
  | 0, x => rfl
  | k + 1, x => by simp only [ContinuousDifferentiability_1.exists_ring_maps_with_nilpotent_images, LinearApproximation.exists_ring_maps_with_nilpotent_images, multilinear_map_list_sum k x]

abbrev FiniteRelationWitnesses (n : ℕ) : Type := (Fin n × Fin 2 × Fin 2) ⊕ (Fin n × Fin 2)

def c₁ {n : ℕ} (i : Fin n) : FiniteRelationWitnesses n := Sum.inr (i, 0)
def c₂ {n : ℕ} (i : Fin n) : FiniteRelationWitnesses n := Sum.inr (i, 1)

def CompatibleLieEmbedding (n : ℕ) : Finset (FiniteRelationWitnesses n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

def adjoint_conjugate_bracket_coordinates {n : ℕ} (x : FiniteRelationWitnesses n → ℝ) : Fin n → ℂ := fun i => ContinuousDifferentiability_1.K.shifted_cyclic_ratio c₁ c₂ x i

def block_sum_equiv {n : ℕ} (x : FiniteRelationWitnesses n → ℝ) : Fin n → Fin 2 → Fin 2 → ℝ := fun i r s => x (Sum.inl (i, r, s))

def pol_113 {n : ℕ} (IndependentResidueFamily : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) : Mie_100 (FiniteRelationWitnesses n) :=
  fun x => polynomial_coordinate_error IndependentResidueFamily a (AnalyticFieldExtensions_1.complex_coordinate_transform_1 (adjoint_conjugate_bracket_coordinates x)) (adjoint_conjugate_bracket_coordinates x) (block_sum_equiv x)

def field_range_le_of_ratios_generate {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → ℝ × ℝ) : FiniteRelationWitnesses n → ℝ :=
  Sum.elim (fun e => G e.1 e.2.1 e.2.2) (fun e => if e.2 = 0 then (w e.1).1 else (w e.1).2)

theorem sum_coordinates_injective (n : ℕ) : Function.Injective (Sum.elim (c₁ (n := n)) c₂) := by
  rintro (i | i) (j | j) h <;> simp [c₁, c₂, Fin.ext_iff] at h ⊢ <;> exact h

theorem inl_mem_lie_embedding {n : ℕ} (e : Fin n × Fin 2 × Fin 2) : (Sum.inl e : FiniteRelationWitnesses n) ∈ CompatibleLieEmbedding n := by simp [CompatibleLieEmbedding]

theorem right_index_not_compatible {n : ℕ} (e : Fin n × Fin 2) : (Sum.inr e : FiniteRelationWitnesses n) ∉ CompatibleLieEmbedding n := by simp [CompatibleLieEmbedding]

theorem compatible_embedding_card_bound (n : ℕ) : (CompatibleLieEmbedding n).card = 4 * n := by
  rw [CompatibleLieEmbedding, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  ring

theorem card_relation_witnesses_1 (n : ℕ) : Fintype.card (FiniteRelationWitnesses n) = 6 * n := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

theorem bracket_coordinates_congr {n : ℕ} {x y : FiniteRelationWitnesses n → ℝ} (h : ∀ i, i ∉ CompatibleLieEmbedding n → x i = y i) : adjoint_conjugate_bracket_coordinates x = adjoint_conjugate_bracket_coordinates y := by
  funext k
  simp only [adjoint_conjugate_bracket_coordinates, ContinuousDifferentiability_1.K.shifted_cyclic_ratio]
  rw [h (c₁ k) (right_index_not_compatible (k, 0)), h (c₂ k) (right_index_not_compatible (k, 1))]

theorem adjoint_piecewise {n : ℕ} (x p : FiniteRelationWitnesses n → ℝ) : adjoint_conjugate_bracket_coordinates ((CompatibleLieEmbedding n).piecewise x p) = adjoint_conjugate_bracket_coordinates p :=
  bracket_coordinates_congr fun i hi => Finset.piecewise_eq_of_notMem _ _ _ hi

theorem block_sum_piecewise {n : ℕ} (x p : FiniteRelationWitnesses n → ℝ) : block_sum_equiv ((CompatibleLieEmbedding n).piecewise x p) = block_sum_equiv x := by
  funext i r s
  exact Finset.piecewise_eq_of_mem _ _ _ (inl_mem_lie_embedding _)

theorem phase_coordinates_eq {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → ℝ × ℝ) :
    adjoint_conjugate_bracket_coordinates (field_range_le_of_ratios_generate G w) = fun i => ContinuousDifferentiability_1.K.complex_phase_1 (w i).1 (w i).2 := by
  funext i
  simp [adjoint_conjugate_bracket_coordinates, ContinuousDifferentiability_1.K.shifted_cyclic_ratio, field_range_le_of_ratios_generate, c₁, c₂]

theorem complex_phase_bounds (h_loc_22924 : ContinuousDifferentiability_1.K.polynomial_matrix_identity_and_normalization) (t u : ℝ) : |(ContinuousDifferentiability_1.K.complex_phase_1 t u).re| < 1 ∧ 3 / 4 < (ContinuousDifferentiability_1.K.complex_phase_1 t u).im := by
  have h : ContinuousDifferentiability_1.K.complex_phase_1 t u ∈ Set.range (fun p : ℝ × ℝ => ContinuousDifferentiability_1.K.complex_phase_1 p.1 p.2) := ⟨(t, u), rfl⟩
  rw [h_loc_22924.2.2.2] at h
  exact h

theorem complex_factor_eq_eisenstein_quotient {w : ℂ} (hw : 0 < w.im) : AnalyticFieldExtensions_1.complex_differential_factor w = EllipticFunctionArithmetic.complex_differential_factor w := by
  rw [AnalyticFieldExtensions_1.complex_differential_factor, dif_pos hw, EllipticFunctionArithmetic.complex_differential_factor, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem fundamental_domain_strict_bounds {z : ℂ} (h1 : |z.re| ≤ 1 / 2) (h2 : 1 ≤ ‖z‖) (h3 : 0 < z.im) : |z.re| < 1 ∧ 3 / 4 < z.im := by
  refine ⟨by linarith, ?_⟩
  have e : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h4 : 1 ≤ ‖z‖ ^ 2 := by nlinarith
  have h5 : z.re * z.re ≤ 1 / 4 := by
    have := abs_le.mp h1
    nlinarith [this.1, this.2]
  nlinarith

theorem coordinates_ne_of_apply_ne (h_loc_22924 : ContinuousDifferentiability_1.K.polynomial_matrix_identity_and_normalization) {n : ℕ} {x y : FiniteRelationWitnesses n → ℝ} {i : FiniteRelationWitnesses n} (hi : i ∉ CompatibleLieEmbedding n) (h : x i ≠ y i) :
    adjoint_conjugate_bracket_coordinates x ≠ adjoint_conjugate_bracket_coordinates y := by
  intro he
  rcases i with e | ⟨k, b⟩
  · exact hi (inl_mem_lie_embedding e)
  · have hk := congrFun he k
    simp only [adjoint_conjugate_bracket_coordinates, ContinuousDifferentiability_1.K.shifted_cyclic_ratio] at hk
    have := @h_loc_22924.2.2.1 (x (c₁ k), x (c₂ k)) (y (c₁ k), y (c₂ k)) hk
    simp only [Prod.mk.injEq] at this
    fin_cases b
    · exact h this.1
    · exact h this.2

theorem exists_vanishing_relation_with_coordinates {n : ℕ} (IndependentResidueFamily : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (j z : Fin n → ℂ)
    (e : Fin n → Fin 2 → Fin 2 → ℝ) :
    polynomial_coordinate_error IndependentResidueFamily a j z e = 0 ↔ (∀ G ∈ IndependentResidueFamily, MvPolynomial.eval j G = 0) ∧ ∀ i, transformed_complex_coordinate a z e i = 0 := by
  have hA : 0 ≤ ∑ G ∈ IndependentResidueFamily, Complex.normSq (MvPolynomial.eval j G) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hB : 0 ≤ ∑ i, Complex.normSq (transformed_complex_coordinate a z e i) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [polynomial_coordinate_error, add_eq_zero_iff_of_nonneg hA hB, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
  simp

theorem eval_eval_map_of_real (bounded_field_representation : Polynomial (Polynomial ℝ)) (t y : ℝ) :
    (bounded_field_representation.map (Polynomial.mapRingHom Complex.ofRealHom)).evalEval (t : ℂ) (y : ℂ) = ((bounded_field_representation.evalEval t y : ℝ) : ℂ) := by
  simp only [Polynomial.evalEval]
  have h1 : (Polynomial.C (y : ℂ)) = Polynomial.mapRingHom Complex.ofRealHom (Polynomial.C y) := by simp
  rw [h1, Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem map_eval_of_real (bounded_field_representation : Polynomial (Polynomial ℝ)) (t : ℝ) :
    (bounded_field_representation.map (Polynomial.mapRingHom Complex.ofRealHom)).map (Polynomial.evalRingHom (t : ℂ)) =
      (bounded_field_representation.map (Polynomial.evalRingHom t)).map Complex.ofRealHom := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem polynomial_conditions_of_pos_det {n : ℕ} (h_loc_22924 : ContinuousDifferentiability_1.K.polynomial_matrix_identity_and_normalization) (IndependentResidueFamily : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n)
    (FilteredCoefficientConditions : Finset (Fin n)) (q : FiniteRelationWitnesses n → ℝ)
    (dif_105 : ∀ i, 0 < block_sum_equiv q i 0 0 * block_sum_equiv q i 1 1 - block_sum_equiv q i 0 1 * block_sum_equiv q i 1 0)
    (mem_of_coeff_mem : ∀ i ∈ FilteredCoefficientConditions, block_sum_equiv q i 1 0 ≠ 0) (hw : ¬ lie_word_weight_condition (pol_113 IndependentResidueFamily a) (CompatibleLieEmbedding n) q) : complex_coordinate_matching IndependentResidueFamily a FilteredCoefficientConditions (adjoint_conjugate_bracket_coordinates q) := by
  simp only [lie_word_weight_condition, not_forall, Filter.not_eventually] at hw
  obtain ⟨H, hH⟩ := hw
  have exi_115 : ∀ᶠ x in 𝓝 q, ∀ i, 0 < block_sum_equiv x i 0 0 * block_sum_equiv x i 1 1 - block_sum_equiv x i 0 1 * block_sum_equiv x i 1 0 ∧
      (i ∈ FilteredCoefficientConditions → block_sum_equiv x i 1 0 ≠ 0) := by
    rw [Filter.eventually_all]
    intro i
    have hc1 : Continuous fun x : FiniteRelationWitnesses n → ℝ => block_sum_equiv x i 0 0 * block_sum_equiv x i 1 1 - block_sum_equiv x i 0 1 * block_sum_equiv x i 1 0 := by
      simp only [block_sum_equiv]; fun_prop
    have nor_101 : Continuous fun x : FiniteRelationWitnesses n → ℝ => block_sum_equiv x i 1 0 := by
      simp only [block_sum_equiv]; fun_prop
    refine (continuousAt_const.eventually_lt hc1.continuousAt (dif_105 i)).and ?_
    by_cases hi : i ∈ FilteredCoefficientConditions
    · exact (nor_101.continuousAt.eventually_ne (mem_of_coeff_mem i hi)).mono fun x hx _ => hx
    · exact Filter.Eventually.of_forall fun x h => absurd h hi
  have hcont : Continuous (adjoint_conjugate_bracket_coordinates : (FiniteRelationWitnesses n → ℝ) → Fin n → ℂ) := by
    refine continuous_pi fun k => ?_
    have h1 := h_loc_22924.2.1
    have h2 : Continuous fun x : FiniteRelationWitnesses n → ℝ => (x (c₁ k), x (c₂ k)) := by fun_prop
    exact h1.comp h2
  have ht : Tendsto adjoint_conjugate_bracket_coordinates (𝓝[{x | adjoint_conjugate_bracket_coordinates x ≠ adjoint_conjugate_bracket_coordinates q}] q) (𝓝[≠] adjoint_conjugate_bracket_coordinates q) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hcont.tendsto q).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun x hx => hx)
  refine ⟨fun i r s => (H (Sum.inl (i, r, s))).map (Polynomial.mapRingHom Complex.ofRealHom),
    ht.frequently (frequently_nhdsWithin_iff.mpr ((hH.and_eventually exi_115).mono ?_))⟩
  rintro x ⟨⟨hg0, ⟨t, ht'⟩, i, hi, hxi⟩, hx⟩
  obtain ⟨hne_106, hlo_118⟩ := (exists_vanishing_relation_with_coordinates IndependentResidueFamily a _ _ _).mp hg0
  refine ⟨⟨fun G hG => hne_106 G hG, fun i => Matrix.of fun r s => ((block_sum_equiv x i r s : ℝ) : ℂ), (t : ℂ), fun k => ?_⟩,
    coordinates_ne_of_apply_ne h_loc_22924 hi hxi⟩
  refine ⟨?_, ?_, ?_, fun r s => ?_⟩
  · have hd : (Matrix.of fun r s => ((block_sum_equiv x k r s : ℝ) : ℂ)).det =
        ((block_sum_equiv x k 0 0 * block_sum_equiv x k 1 1 - block_sum_equiv x k 0 1 * block_sum_equiv x k 1 0 : ℝ) : ℂ) := by
      simp [Matrix.det_fin_two]
    rw [hd]
    exact_mod_cast (hx k).1.ne'
  · have := hlo_118 k
    simp only [transformed_complex_coordinate, sub_eq_zero] at this
    simpa [Matrix.of_apply] using this
  · intro hk
    simp only [Matrix.of_apply]
    exact_mod_cast (hx k).2 hk
  · obtain ⟨h1, h2⟩ := ht' (Sum.inl (k, r, s)) (inl_mem_lie_embedding _)
    refine ⟨?_, ?_⟩
    · rw [map_eval_of_real]
      exact (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr h1
    · simp only [Matrix.of_apply, block_sum_equiv]
      rw [eval_eval_map_of_real, h2, Complex.ofReal_zero]

theorem auxiliary_polynomial_of_weight_bound (al : LinearApproximation.alg_of_size_of_invariant_siegel_quot) (h_loc_22924 : ContinuousDifferentiability_1.K.polynomial_matrix_identity_and_normalization) (bounded_weighted_family_estimate : tripotent_extension_condition) : auxiliary_coefficient_polynomial := by
  intro n₀ h hh n hn δ IndependentResidueFamily a FilteredCoefficientConditions T Adj_101 h_le_3485 hT h_mem_2392 hcard
  by_contra hno
  push_neg at hno
  obtain ⟨K, hK⟩ := h_loc_22924.1
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = 8 * δ + h + 6 * n + 16 := ⟨_, rfl⟩
  have h_le_1693 : 16 ≤ S := by omega
  have h_le_4519 : Fintype.card (FiniteRelationWitnesses n) ≤ S := by rw [card_relation_witnesses_1]; omega
  obtain ⟨L, h_loc_2816, hL⟩ := hK (FiniteRelationWitnesses n) (Fin n) c₁ c₂ S (sum_coordinates_injective n) h_le_1693 h_le_4519
  have hg : ∀ z : Fin n → ℂ, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ, z ∈ Adj_101 →
      ((∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧ AnalyticFieldExtensions_1.mobius_family_condition IndependentResidueFamily a FilteredCoefficientConditions g z) := by
    intro z
    by_cases hz : z ∈ Adj_101
    · obtain ⟨g, hg⟩ := h_mem_2392 z hz
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' hz⟩
  choose exists_congruent_lift_of_small_coordinates hgm using hg
  have hc : ∀ w : ℂ, ∃ local_condition_of_not_dvd : ℝ × ℝ, |w.re| < 1 → 3 / 4 < w.im → ContinuousDifferentiability_1.K.complex_phase_1 local_condition_of_not_dvd.1 local_condition_of_not_dvd.2 = w := by
    intro w
    by_cases hw : |w.re| < 1 ∧ 3 / 4 < w.im
    · have hr : w ∈ Set.range (fun p : ℝ × ℝ => ContinuousDifferentiability_1.K.complex_phase_1 p.1 p.2) := by rw [h_loc_22924.2.2.2]; exact hw
      obtain ⟨local_condition_of_not_dvd, htu⟩ := hr
      exact ⟨local_condition_of_not_dvd, fun _ _ => htu⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose prime_dvd_of_deriv_eq_zero_of_residue_eq_zero hcz using hc
  have h_loc_20426 : ∀ z ∈ Adj_101, adjoint_conjugate_bracket_coordinates (field_range_le_of_ratios_generate (exists_congruent_lift_of_small_coordinates z) fun i => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (z i)) = z := by
    intro z hz
    rw [phase_coordinates_eq]
    funext i
    have hb := (hgm z hz).2.2 i
    have uniform_arithmetic_bounds := fundamental_domain_strict_bounds hb.1 hb.2.1 hb.2.2.1
    exact hcz (z i) uniform_arithmetic_bounds.1 uniform_arithmetic_bounds.2
  set P : Finset (FiniteRelationWitnesses n → ℝ) := Adj_101.image fun z => field_range_le_of_ratios_generate (exists_congruent_lift_of_small_coordinates z) fun i => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (z i) with h_loc_20177
  have hinj : Set.InjOn (fun z => field_range_le_of_ratios_generate (exists_congruent_lift_of_small_coordinates z) fun i => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (z i)) Adj_101 := by
    intro z hz z' hz' he
    have := congrArg adjoint_conjugate_bracket_coordinates he
    simp only at this
    rw [h_loc_20426 z hz, h_loc_20426 z' hz'] at this
    exact this
  have hP : P.card = Adj_101.card := Finset.card_image_of_injOn hinj
  have h_mem_530 : pol_113 IndependentResidueFamily a ∈ W L ^ S := by
    have hV := W.transfer_invariant_valuation_predicate al L
    have blo_104 : ∀ k, lie_filtration_condition (fun d => W L ^ d) 4 (fun x => AnalyticFieldExtensions_1.complex_coordinate_transform_1 (adjoint_conjugate_bracket_coordinates x) k) := fun k => by
      have e : (fun x => AnalyticFieldExtensions_1.complex_coordinate_transform_1 (adjoint_conjugate_bracket_coordinates x) k) = fun x => EllipticFunctionArithmetic.complex_differential_factor (ContinuousDifferentiability_1.K.shifted_cyclic_ratio c₁ c₂ x k) :=
        funext fun x => complex_factor_eq_eisenstein_quotient (w := adjoint_conjugate_bracket_coordinates x k) (lt_trans (by norm_num : (0 : ℝ) < 3 / 4) (complex_phase_bounds h_loc_22924 (x (c₁ k)) (x (c₂ k))).2)
      rw [e]
      exact ⟨(hL k).2.2.1, (hL k).2.2.2⟩
    have int_109 : ∀ k, lie_filtration_condition (fun d => W L ^ d) 1 (fun x => adjoint_conjugate_bracket_coordinates x k) := fun k =>
      ⟨by show (fun x => (adjoint_conjugate_bracket_coordinates x k).re) ∈ W L ^ 1; rw [pow_one]; exact (hL k).1,
       by show (fun x => (adjoint_conjugate_bracket_coordinates x k).im) ∈ W L ^ 1; rw [pow_one]; exact (hL k).2.1⟩
    have hE : ∀ i r s, (fun x => block_sum_equiv x i r s) ∈ (fun d => W L ^ d) 1 := fun i r s => by
      show (fun x => block_sum_equiv x i r s) ∈ W L ^ 1
      rw [pow_one]
      exact coeff_mem_of_mem_span L (Sum.inl (i, r, s))
    exact hV.mono (by omega) (continuous_block_family hV IndependentResidueFamily a h_le_3485 (fun x => AnalyticFieldExtensions_1.complex_coordinate_transform_1 (adjoint_conjugate_bracket_coordinates x)) adjoint_conjugate_bracket_coordinates block_sum_equiv blo_104 int_109 hE)
  have exists_mvpolynomial_of_bivariate : ∀ p : FiniteRelationWitnesses n → ℝ, ∃ F : MvPolynomial (FiniteRelationWitnesses n) ℝ, F.totalDegree ≤ S ∧
      ∀ x, MvPolynomial.eval x F = pol_113 IndependentResidueFamily a ((CompatibleLieEmbedding n).piecewise x p) := by
    intro p
    have hV := indexed_substitution_condition.transfer_invariant_valuation_predicate (ι := FiniteRelationWitnesses n)
    have blo_104 : ∀ k, lie_filtration_condition (indexed_substitution_condition (FiniteRelationWitnesses n)) 4 (fun x => AnalyticFieldExtensions_1.complex_coordinate_transform_1 (adjoint_conjugate_bracket_coordinates ((CompatibleLieEmbedding n).piecewise x p)) k) := fun k => by
      simp only [adjoint_piecewise]
      exact lie_filtration_condition.const hV 4 _
    have int_109 : ∀ k, lie_filtration_condition (indexed_substitution_condition (FiniteRelationWitnesses n)) 1 (fun x => adjoint_conjugate_bracket_coordinates ((CompatibleLieEmbedding n).piecewise x p) k) := fun k => by
      simp only [adjoint_piecewise]
      exact lie_filtration_condition.const hV 1 _
    have hE : ∀ i r s, (fun x => block_sum_equiv ((CompatibleLieEmbedding n).piecewise x p) i r s) ∈ indexed_substitution_condition (FiniteRelationWitnesses n) 1 := fun i r s => by
      simp only [block_sum_piecewise]
      exact ⟨X (Sum.inl (i, r, s)), by simp, fun x => by simp [block_sum_equiv]⟩
    obtain ⟨F, hF, hF'⟩ := continuous_block_family hV IndependentResidueFamily a h_le_3485 _ _ _ blo_104 int_109 hE
    exact ⟨F, hF.trans (by omega), hF'⟩
  have h_mem_428 : ModularDivisibilityData K S L (pol_113 IndependentResidueFamily a) (CompatibleLieEmbedding n) T P := by
    refine ⟨h_loc_2816, h_mem_530, hT, exists_mvpolynomial_of_bivariate, ?_⟩
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    have coordinate_height_bound_one := h_loc_20426 z hz
    refine ⟨?_, ?_, ?_⟩
    · show polynomial_coordinate_error IndependentResidueFamily a _ _ _ = 0
      rw [exists_vanishing_relation_with_coordinates, coordinate_height_bound_one]
      refine ⟨(hgm z hz).2.1, fun i => ?_⟩
      have hr := (hgm z hz).2.2 i
      simp only [transformed_complex_coordinate, block_sum_equiv, field_range_le_of_ratios_generate, Sum.elim_inl, sub_eq_zero]
      exact hr.2.2.2.2.1
    · intro l hl
      rcases Finset.mem_map.mp hl with ⟨⟨i, r, s⟩, -, rfl⟩
      obtain ⟨⟨m, hm⟩, hle⟩ := (hgm z hz).1 i r s
      exact ⟨hle, m, hm⟩
    · intro p' hp'
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hp'
      refine ⟨fun _ => ?_, fun hoff => ?_⟩
      · by_contra hw
        refine hno z hz ?_
        have hd : ∀ i, 0 < block_sum_equiv ((CompatibleLieEmbedding n).piecewise (field_range_le_of_ratios_generate (exists_congruent_lift_of_small_coordinates z') fun i => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (z' i)) (field_range_le_of_ratios_generate (exists_congruent_lift_of_small_coordinates z) fun i => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (z i))) i 0 0 *
            block_sum_equiv ((CompatibleLieEmbedding n).piecewise (field_range_le_of_ratios_generate (exists_congruent_lift_of_small_coordinates z') fun i => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (z' i)) (field_range_le_of_ratios_generate (exists_congruent_lift_of_small_coordinates z) fun i => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (z i))) i 1 1 -
            block_sum_equiv ((CompatibleLieEmbedding n).piecewise (field_range_le_of_ratios_generate (exists_congruent_lift_of_small_coordinates z') fun i => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (z' i)) (field_range_le_of_ratios_generate (exists_congruent_lift_of_small_coordinates z) fun i => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (z i))) i 0 1 *
            block_sum_equiv ((CompatibleLieEmbedding n).piecewise (field_range_le_of_ratios_generate (exists_congruent_lift_of_small_coordinates z') fun i => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (z' i)) (field_range_le_of_ratios_generate (exists_congruent_lift_of_small_coordinates z) fun i => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (z i))) i 1 0 := by
          intro i
          rw [block_sum_piecewise]
          have hr := (hgm z' hz').2.2 i
          have := hr.2.2.2.1
          rw [Matrix.det_fin_two] at this
          exact this
        have hc : ∀ i ∈ FilteredCoefficientConditions, block_sum_equiv ((CompatibleLieEmbedding n).piecewise (field_range_le_of_ratios_generate (exists_congruent_lift_of_small_coordinates z') fun i => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (z' i)) (field_range_le_of_ratios_generate (exists_congruent_lift_of_small_coordinates z) fun i => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (z i))) i 1 0 ≠ 0 := by
          intro i hi
          rw [block_sum_piecewise]
          exact ((hgm z' hz').2.2 i).2.2.2.2.2 hi |>.2
        have := polynomial_conditions_of_pos_det h_loc_22924 IndependentResidueFamily a FilteredCoefficientConditions _ hd hc hw
        rwa [adjoint_piecewise, coordinate_height_bound_one] at this
      · have e : z = z' := coordinate_height_bound_one.symm.trans ((bracket_coordinates_congr hoff).trans (h_loc_20426 z' hz'))
        subst e
        rfl
  have h_loc_20465 := bounded_weighted_family_estimate 8 K (FiniteRelationWitnesses n) S L (pol_113 IndependentResidueFamily a) (CompatibleLieEmbedding n) T P h_mem_428
  rw [hP, compatible_embedding_card_bound] at h_loc_20465
  have h_le_1402 : LinearApproximation.exists_ring_maps_with_nilpotent_images (4 * n + 8 + 11) S ≤ exists_fixed_tripotent_of_idempotent n₀ h δ := by
    have e : exists_fixed_tripotent_of_idempotent n₀ h δ = LinearApproximation.exists_ring_maps_with_nilpotent_images (4 * n₀ + 19) (8 * δ + h + 6 * n₀ + 16) := by rw [exists_fixed_tripotent_of_idempotent, multilinear_map_list_sum]
    rw [e]
    exact (al.2.2 (4 * n + 8 + 11) (4 * n₀ + 19) S (8 * δ + h + 6 * n₀ + 16)).2.1 (by omega) (by omega)
  have hlo_166 : ((LinearApproximation.exists_ring_maps_with_nilpotent_images (4 * n + 8 + 11) S : ℕ) : ℝ) ≤ ((exists_fixed_tripotent_of_idempotent n₀ h δ : ℕ) : ℝ) := Nat.cast_le.mpr h_le_1402
  have h_mem_894 : T ^ (1 / (S : ℝ)) ≤ T ^ ((1 : ℝ) / h) := by
    apply Real.rpow_le_rpow_of_exponent_le hT
    apply one_div_le_one_div_of_le (by exact_mod_cast hh)
    exact Nat.cast_le.mpr (by omega)
  have h0 : (0 : ℝ) ≤ T ^ (1 / (S : ℝ)) := Real.rpow_nonneg (by linarith) _
  have h_loc_23187 : (0 : ℝ) ≤ ((exists_fixed_tripotent_of_idempotent n₀ h δ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul hlo_166 h_mem_894 h0 h_loc_23187
  exact absurd (lt_of_le_of_lt (le_trans h_loc_20465 hm) hcard) (lt_irrefl _)
end

end ContinuousMvPolynomial_1

theorem auxiliary_polynomial_of_weight_bound (al : LinearApproximation.alg_of_size_of_invariant_siegel_quot) (h_loc_22924 : ContinuousDifferentiability_1.K.polynomial_matrix_identity_and_normalization) (bounded_weighted_family_estimate : tripotent_extension_condition) : auxiliary_coefficient_polynomial := ContinuousMvPolynomial_1.auxiliary_polynomial_of_weight_bound al h_loc_22924 bounded_weighted_family_estimate

end AnalyticFieldExtensions_2
