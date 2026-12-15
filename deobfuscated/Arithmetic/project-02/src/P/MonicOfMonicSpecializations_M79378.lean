module
public import P.MonicOfMonicSpecializations_M24046
public import P.DerivativePowerExpansion_M61261
public import P.FinCastInjective_M09900

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, Mie_100 (k o) (K o)] {σ : ValuativeRankOneBounds}

namespace ValuativeRankOneBounds

section Defs

variable (σ) (ev : ∀ o, B →+* k o) (ξ υ : ∀ o, K o) (G : σ.Γ → B[X][Y])

def filtered_section_condition (N : σ.FilteredRationalSection → B[X][Y]) : Prop :=
  ∀ o, σ.PolynomialReconstructionConditions (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) fun s => (N s).map (mapRingHom (ev o))

abbrev local_binary_evaluation (o : Ω) (w : ℕ) (u : B[X][Y]) : K o :=
  σ.bivariate_polynomial_value (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) w (u.map (mapRingHom (ev o)))

def bivariate_weight_condition (w : ℕ) (u : B[X][Y]) : Prop :=
  bivariate_total_degree_le_1 (w * σ.eight_times_genus_sub_one ^ 2) u ∧ ∀ o, σ.local_binary_evaluation ev ξ υ G o w u ∈ power_span_1 (k o) (ξ o) w

end Defs

variable [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.FilteredRationalSection → B[X][Y]}

private def filtered_section_polynomial_1 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.FilteredRationalSection → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    R[X][Y] :=
  (N (σ.s c 0) ^ (σ.eight_times_genus_sub_one + 2) * σ.bivariate_polynomial_1 G N c ^ σ.eight_times_genus_sub_one) ^ w

private def filtered_section_polynomial {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.FilteredRationalSection → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    R[X][Y] :=
  (σ.bivariate_relation_1 G N c * derivative (G σ.subfield_degree_condition_holds_1) ^ (σ.eight_times_genus_sub_one - 1)) ^ w

private theorem map_coordinate_numerator {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.FilteredRationalSection → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    (filtered_section_polynomial_1 G N c w).map (mapRingHom f) =
      filtered_section_polynomial_1 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w := by
  simp only [filtered_section_polynomial_1, Polynomial.map_pow, Polynomial.map_mul, bivariate_polynomial_map]

private theorem map_coordinate_denominator {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.FilteredRationalSection → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    (filtered_section_polynomial G N c w).map (mapRingHom f) =
      filtered_section_polynomial (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w := by
  simp only [filtered_section_polynomial, Polynomial.map_pow, Polynomial.map_mul, polynomial_family_map, Polynomial.derivative_map]

private theorem coordinate_cross_difference {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.FilteredRationalSection → R[X][Y])
    (c : σ.Γ) (w : ℕ) (u u' : R[X][Y]) : σ.AffineChartSections G N c w u u' ↔
      G σ.subfield_degree_condition_holds_1 ∣ u * filtered_section_polynomial_1 G N c w - σ.polynomial_coordinate_value N c (w * σ.eight_times_genus_sub_one ^ 2) u' * filtered_section_polynomial G N c w :=
  Iff.rfl

private def section_polynomial_linear_map {R : Type} [CommRing R] (N : σ.FilteredRationalSection → R[X][Y]) (c : σ.Γ) (d : ℕ) (r : R[X][Y]) :
    R[X][Y] →ₗ[R] R[X][Y] where
  toFun q := σ.polynomial_coordinate_value N c d q * r
  map_add' q q' := by
    have := polynomial_map_sum_smul (S := R[X][Y]) Finset.univ d (fun _ : Fin 2 => (1 : R)) ![q, q']
      (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))
    simp only [Fin.sum_univ_two, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp only [polynomial_coordinate_value, this, add_mul]
  map_smul' b q := by
    have := polynomial_map_sum_smul (S := R[X][Y]) {()} d (fun _ => b) (fun _ => q)
      (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))
    simp only [Finset.sum_singleton] at this
    simp only [polynomial_coordinate_value, this, RingHom.id_apply, smul_mul_assoc]

private theorem matrix_polynomial_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (N : σ.FilteredRationalSection → R[X][Y])
    (c : σ.Γ) (d : ℕ) (r q : R[X][Y]) :
    (section_polynomial_linear_map N c d r q).map (mapRingHom f) =
      section_polynomial_linear_map (fun s => (N s).map (mapRingHom f)) c d (r.map (mapRingHom f)) (q.map (mapRingHom f)) := by
  change (σ.polynomial_coordinate_value N c d q * r).map (mapRingHom f) =
    σ.polynomial_coordinate_value (fun s => (N s).map (mapRingHom f)) c d (q.map (mapRingHom f)) * r.map (mapRingHom f)
  rw [Polynomial.map_mul, polynomial_coordinate_value_map]

private theorem polynomial_coordinate_mul {R : Type} [CommRing R] (N : σ.FilteredRationalSection → R[X][Y]) (c : σ.Γ) (d : ℕ)
    (r q : R[X][Y]) : section_polynomial_linear_map N c d r q = σ.polynomial_coordinate_value N c d q * r :=
  rfl

private theorem affine_chart_sections_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {G : σ.Γ → R[X][Y]}
    {N : σ.FilteredRationalSection → R[X][Y]} {c : σ.Γ} {w : ℕ} {u u' : R[X][Y]} (hT : σ.AffineChartSections G N c w u u') :
    σ.AffineChartSections (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w
      (u.map (mapRingHom f)) (u'.map (mapRingHom f)) := by
  rw [coordinate_cross_difference] at hT ⊢
  have := Polynomial.map_dvd (mapRingHom f) hT
  rwa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_coordinate_numerator, map_coordinate_denominator, ← polynomial_coordinate_value_map] at this

private abbrev weighted_index {J : Type} (w : J → ℕ) (n : ℕ) : Type := Σ j, Bool × degree_polynomial_data (w j * n ^ 2)

private def relation_polynomial_2 {R : Type} [CommRing R] {J : Type} {w : J → ℕ} {n : ℕ} (t : weighted_index w n → R) (j : J)
    (b : Bool) : R[X][Y] :=
  coordinate_reindex_condition fun q => t ⟨j, b, q⟩

private def relation_matrix_entry {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.FilteredRationalSection → R[X][Y]) {J : Type} [DecidableEq J]
    (w : J → ℕ) (m : J → R[X][Y]) : Option J → weighted_index w σ.eight_times_genus_sub_one → R[X][Y]
  | none, ⟨j, false, q⟩ => m j * monomial q.1.2.val (monomial q.1.1.val 1)
  | none, ⟨_, true, _⟩ => 0
  | some j, ⟨j', false, q⟩ =>
    if j' = j then monomial q.1.2.val (monomial q.1.1.val 1) * filtered_section_polynomial_1 G N (σ.base 1) (w j') else 0
  | some j, ⟨j', true, q⟩ => if j' = j then
      -section_polynomial_linear_map N (σ.base 1) (w j' * σ.eight_times_genus_sub_one ^ 2) (filtered_section_polynomial G N (σ.base 1) (w j'))
        (monomial q.1.2.val (monomial q.1.1.val 1)) else 0

private theorem relation_index_evaluation {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.FilteredRationalSection → R[X][Y]) {J : Type} [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (e : Option J)
    (l : weighted_index w σ.eight_times_genus_sub_one) :
    (relation_matrix_entry G N w m e l).map (mapRingHom f) = relation_matrix_entry (fun c => (G c).map (mapRingHom f))
      (fun s => (N s).map (mapRingHom f)) w (fun j => (m j).map (mapRingHom f)) e l := by
  obtain ⟨j', b, q⟩ := l
  cases e <;> cases b <;> simp only [relation_matrix_entry] <;> (try split_ifs) <;>
    simp [map_coordinate_numerator, map_coordinate_denominator, matrix_polynomial_map, Polynomial.map_mul, Polynomial.map_neg]

private theorem sum_smul_relation_eq_sum {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.FilteredRationalSection → R[X][Y]) {J : Type}
    [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : weighted_index w σ.eight_times_genus_sub_one → R) :
    ∑ l, t l • relation_matrix_entry G N w m none l = ∑ j, m j * relation_polynomial_2 t j false := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, relation_polynomial_2, coordinate_polynomial_eq_sum, Finset.mul_sum]
  simp [relation_matrix_entry]

private theorem coordinate_weighted_sum {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.FilteredRationalSection → R[X][Y]) {J : Type}
    [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : weighted_index w σ.eight_times_genus_sub_one → R) (j : J) :
    ∑ l, t l • relation_matrix_entry G N w m (some j) l = relation_polynomial_2 t j false * filtered_section_polynomial_1 G N (σ.base 1) (w j) -
      section_polynomial_linear_map N (σ.base 1) (w j * σ.eight_times_genus_sub_one ^ 2) (filtered_section_polynomial G N (σ.base 1) (w j)) (relation_polynomial_2 t j true) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool, relation_polynomial_2, relation_polynomial_2, coordinate_polynomial_eq_sum, coordinate_polynomial_eq_sum,
      map_sum, Finset.sum_mul]
    simp [relation_matrix_entry, Finset.sum_neg_distrib]
    abel
  · intro j' _ hj
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [relation_matrix_entry, hj]
  · simp

private theorem chart_section_relation {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.FilteredRationalSection → R[X][Y])
    {J : Type} [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : weighted_index w σ.eight_times_genus_sub_one → R)
    (j : J) :
    σ.AffineChartSections G N (σ.base 1) (w j) (relation_polynomial_2 t j false) (relation_polynomial_2 t j true) ↔
      G σ.subfield_degree_condition_holds_1 ∣ ∑ l, t l • relation_matrix_entry G N w m (some j) l := by
  rw [coordinate_weighted_sum, coordinate_cross_difference, polynomial_coordinate_mul]

section Field

variable {k₀ K₀ : Type} [Field k₀] [Field K₀] [Algebra k₀ K₀] {x y : K₀} {G₀ : σ.Γ → k₀[X][Y]}
  {N₀ : σ.FilteredRationalSection → k₀[X][Y]}

private def bounded_adjoint_spans (Q : PadicComplexValuation k₀ K₀) (a : ℤ) : Submodule k₀ K₀ where
  carrier := {f | Q.1 f ≤ WithZero.exp a}
  add_mem' {f g} ha hb := show Q.1 (f + g) ≤ WithZero.exp a from Q.1.map_add_le ha hb
  zero_mem' := by simp
  smul_mem' c f hf := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simpa [Algebra.smul_def, Q.2.2 c hc] using hf

private theorem mem_bounded_adjoint_iff {Q : PadicComplexValuation k₀ K₀} {a : ℤ} {f : K₀} : f ∈ bounded_adjoint_spans Q a ↔ Q.1 f ≤ WithZero.exp a :=
  Iff.rfl

private def coordinate_eval_linear {J : Type} {w : J → ℕ} {n : ℕ} (e : ∀ j, degree_polynomial_data (w j * n ^ 2) → K₀) (j₀ : J) :
    (weighted_index w n → k₀) →ₗ[k₀] K₀ :=
  ∑ q, (LinearMap.proj (R := k₀) (φ := fun _ : weighted_index w n => k₀) ⟨j₀, false, q⟩).smulRight (e j₀ q)

private theorem relation_polynomial_value_eq {J : Type} {w : J → ℕ} (j₀ : J) (t : weighted_index w σ.eight_times_genus_sub_one → k₀) :
    coordinate_eval_linear (fun j q => σ.bivariate_polynomial_value x y G₀ (w j) (monomial q.1.2.val (monomial q.1.1.val 1))) j₀ t =
      σ.bivariate_polynomial_value x y G₀ (w j₀) (relation_polynomial_2 t j₀ false) := by
  rw [relation_polynomial_2, coordinate_polynomial_eq_sum, bivariate_polynomial_value, bivariate_eval_sum_smul]
  simp [coordinate_eval_linear]

private theorem eq_exp_of_le_not_le_pred {v : ℤᵐ⁰} {a : ℤ} (h1 : v ≤ WithZero.exp a) (h2 : ¬v ≤ WithZero.exp (a - 1)) :
    v = WithZero.exp a := by
  have wed_100 : v ≠ 0 := by
    rintro rfl
    exact h2 zero_le
  rw [← WithZero.exp_log wed_100] at h1 h2 ⊢
  rw [WithZero.exp_le_exp] at h1 h2
  congr 1
  omega

variable [IsAlgClosed k₀] [CharZero k₀] [Mie_100 k₀ K₀]

private theorem PolynomialReconstructionConditions.exists_relation_values (h : σ.PolynomialReconstructionConditions x y G₀ N₀) {J : Type} [Fintype J] [DecidableEq J] {w : J → ℕ}
    (hw : ∀ j, 0 < w j) (m : J → k₀[X][Y]) {s : J → K₀} (hs : ∀ j, s j ∈ power_span_1 k₀ x (w j)) :
    ∃ t : weighted_index w σ.eight_times_genus_sub_one → k₀, (∀ j, σ.bivariate_polynomial_value x y G₀ (w j) (relation_polynomial_2 t j false) = s j) ∧
      ∀ j, G₀ σ.subfield_degree_condition_holds_1 ∣ ∑ l, t l • relation_matrix_entry G₀ N₀ w m (some j) l := by
  have hp := h.polynomial_data_of_core
  have hk := polynomial_ring_condition_char_zero k₀ σ.eight_times_genus_sub_one
  choose q₀ hq₀ e₀ using fun j => hp.exists_bounded_polynomial_representation_1 hk σ.subfield_degree_condition_holds_1 (hw j) (hs j)
  choose q₁ hq₁ e₁ using fun j => hp.exists_bounded_polynomial_representation_1 hk (σ.base 1) (hw j) (hs j)
  let t : weighted_index w σ.eight_times_genus_sub_one → k₀ := fun l =>
    bivariate_coeff_1 (w l.1 * σ.eight_times_genus_sub_one ^ 2) (cond l.2.1 (q₁ l.1) (q₀ l.1)) l.2.2
  have t₀ : ∀ j, relation_polynomial_2 t j false = q₀ j := fun j => by
    change coordinate_reindex_condition (bivariate_coeff_1 (w j * σ.eight_times_genus_sub_one ^ 2) (q₀ j)) = q₀ j
    exact reconstruct_bivariate_coefficients_1 (hq₀ j)
  have t₁ : ∀ j, relation_polynomial_2 t j true = q₁ j := fun j => by
    change coordinate_reindex_condition (bivariate_coeff_1 (w j * σ.eight_times_genus_sub_one ^ 2) (q₁ j)) = q₁ j
    exact reconstruct_bivariate_coefficients_1 (hq₁ j)
  refine ⟨t, fun j => ?_, fun j => ?_⟩
  · rw [t₀, e₀ j, hp.chart_eval_eq_bivariate_value]
  · rw [← chart_section_relation, t₀, t₁, hp.affine_chart_sections_iff_eval_eq (σ.base 1) _ (hq₁ j), ← hp.chart_eval_eq_bivariate_value, ← e₀ j,
      e₁ j]

omit [IsAlgClosed k₀] [Mie_100 k₀ K₀] [CharZero k₀] in
private theorem PolynomialReconstructionConditions.bivariate_value_of_relation_values (h : σ.PolynomialReconstructionConditions x y G₀ N₀) {J : Type} [Fintype J] [DecidableEq J] {w : J → ℕ}
    (m : J → k₀[X][Y]) {s : J → K₀} (t : weighted_index w σ.eight_times_genus_sub_one → k₀)
    (polynomial_criterion_of_level_bounds : ∀ j, σ.bivariate_polynomial_value x y G₀ (w j) (relation_polynomial_2 t j false) = s j) (c : k₀[X][Y])
    (hc : aevalAeval x y c = ∑ j, aevalAeval x y (m j) *
      (s j * aevalAeval x y (derivative (G₀ σ.subfield_degree_condition_holds_1)) ^ (w j * σ.eight_times_genus_sub_one))) :
    G₀ σ.subfield_degree_condition_holds_1 ∣ c - ∑ l, t l • relation_matrix_entry G₀ N₀ w m none l := by
  obtain ⟨hp, -, hy⟩ := h.polynomial_data_of_core.presentation_derivative_ne_zero
  rw [← hp.laurent_aeval_eq_zero_iff, sum_smul_relation_eq_sum, map_sub, hc, map_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← polynomial_criterion_of_level_bounds j, bivariate_polynomial_value, bivariate_eval_term, div_mul_cancel₀ _ (pow_ne_zero _ hy), map_mul]

end Field

omit [∀ o, CharZero (k o)] in
private theorem filtered_section_condition.relation_polynomial_specialization (h : σ.filtered_section_condition ev ξ υ G N) {J : Type} {w : J → ℕ}
    (t : weighted_index w σ.eight_times_genus_sub_one → B) (j : J)
    (hT : σ.AffineChartSections G N (σ.base 1) (w j) (relation_polynomial_2 t j false) (relation_polynomial_2 t j true)) :
    σ.bivariate_weight_condition ev ξ υ G (w j) (relation_polynomial_2 t j false) := by
  refine ⟨reindex_preserves_degree_bound _, fun o => ?_⟩
  have hp := (h o).polynomial_data_of_core
  have hT' := affine_chart_sections_map (ev o) hT
  simp only [relation_polynomial_2, ← reconstruct_coefficients_map] at hT'
  have := hp.bivariate_value_change_of_coordinates (h o).cover ((hp.affine_chart_sections_iff_eval_eq (σ.base 1) _ (reindex_preserves_degree_bound _)).1 hT')
  rwa [reconstruct_coefficients_map] at this

omit [∀ o, IsAlgClosed (k o)] [∀ o, Mie_100 (k o) (K o)] [∀ o, CharZero (k o)] in
theorem filtered_section_condition.monic_of_monic_specializations (h : σ.filtered_section_condition ev ξ υ G N) (hB : FiberwiseLinearLifting ev) (c : σ.Γ) :
    (G c).Monic ∧ (G c).coeff σ.eight_times_genus_sub_one = 1 ∧ bivariate_total_degree_le_1 σ.eight_times_genus_sub_one (G c) ∧ bivariate_total_degree_le_1 (G c).natDegree (G c) := by
  obtain ⟨hm, hc, hn⟩ := hB.monic_of_monic_specializations (fun o => (h o).polynomial_data_of_core.monic c) fun o => (h o).natDegree_eq c
  refine ⟨hm, hc, hB.of_forall_coeff_eval fun o => (h o).polynomial_data_of_core.degree_condition_2 c, ?_⟩
  rcases subsingleton_or_nontrivial B with hs | hs
  · intro i j hij
    exact absurd (Subsingleton.elim _ _) hij
  · have : σ.eight_times_genus_sub_one ≤ (G c).natDegree := le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)
    have e := le_antisymm hn this
    rw [e]
    exact hB.of_forall_coeff_eval fun o => (h o).polynomial_data_of_core.degree_condition_2 c

theorem filtered_section_condition.exists_affine_chart_sections (h : σ.filtered_section_condition ev ξ υ G N) (hB : FiberwiseLinearLifting ev) (c : σ.Γ) {w : ℕ}
    (hw : 0 < w) {u : B[X][Y]} (hu : σ.bivariate_weight_condition ev ξ υ G w u) :
    ∃ A : degree_polynomial_data (w * σ.eight_times_genus_sub_one ^ 2) → B, σ.AffineChartSections G N c w u (coordinate_reindex_condition A) := by
  let T' o := section_polynomial_linear_map (fun s => (N s).map (mapRingHom (ev o))) c (w * σ.eight_times_genus_sub_one ^ 2)
    (filtered_section_polynomial (fun c => (G c).map (mapRingHom (ev o))) (fun s => (N s).map (mapRingHom (ev o))) c w)
  have key : ∀ o, ∃ q : (k o)[X][Y], bivariate_total_degree_le_1 (w * σ.eight_times_genus_sub_one ^ 2) q ∧
      (G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)) ∣ (u * filtered_section_polynomial_1 G N c w).map (mapRingHom (ev o)) - T' o q := by
    intro o
    have hp := (h o).polynomial_data_of_core
    obtain ⟨q, hq, e⟩ := hp.exists_bounded_polynomial_representation_1 (polynomial_ring_condition_char_zero _ _) c hw (hu.2 o)
    refine ⟨q, hq, ?_⟩
    have := (coordinate_cross_difference _ _ c w _ q).1 ((hp.affine_chart_sections_iff_eval_eq c _ hq).2 e)
    rwa [Polynomial.map_mul, map_coordinate_numerator]
  exact hB.polynomial_solution_of_specializations (h.monic_of_monic_specializations hB σ.subfield_degree_condition_holds_1).1 (section_polynomial_linear_map N c (w * σ.eight_times_genus_sub_one ^ 2) (filtered_section_polynomial G N c w))
    T' (fun o q => by rw [matrix_polynomial_map, map_coordinate_denominator]) key

theorem filtered_section_condition.regular_polynomial_representation (h : σ.filtered_section_condition ev ξ υ G N) (hB : FiberwiseLinearLifting ev) {J : Type} [Fintype J]
    {w : J → ℕ} (hw : ∀ j, 0 < w j) (c : B[X][Y]) (m : J → B[X][Y])
    (hme_100 : ∀ o, ∃ s : J → K o, (∀ j, s j ∈ power_span_1 (k o) (ξ o) (w j)) ∧
      aevalAeval (ξ o) (υ o) (c.map (mapRingHom (ev o))) =
        ∑ j, aevalAeval (ξ o) (υ o) ((m j).map (mapRingHom (ev o))) * (s j *
          aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ (w j * σ.eight_times_genus_sub_one))) :
    ∃ u : J → B[X][Y], (∀ j, σ.bivariate_weight_condition ev ξ υ G (w j) (u j)) ∧ G σ.subfield_degree_condition_holds_1 ∣ c - ∑ j, m j * u j := by
  classical
  have key : ∀ o, ∃ t : weighted_index w σ.eight_times_genus_sub_one → k o, ∀ e : Option J,
      (G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)) ∣ (e.elim c fun _ => 0).map (mapRingHom (ev o)) -
        ∑ l, t l • (relation_matrix_entry G N w m e l).map (mapRingHom (ev o)) := by
    intro o
    obtain ⟨s, hs, hc⟩ := hme_100 o
    obtain ⟨t, polynomial_criterion_of_level_bounds, trace_bound_of_entry_bounds⟩ := (h o).exists_relation_values hw (fun j => (m j).map (mapRingHom (ev o))) hs
    refine ⟨t, fun e => ?_⟩
    simp only [relation_index_evaluation]
    cases e with
    | none => exact (h o).bivariate_value_of_relation_values _ t polynomial_criterion_of_level_bounds _ hc
    | some j => simpa only [Option.elim, Polynomial.map_zero, zero_sub, dvd_neg] using trace_bound_of_entry_bounds j
  obtain ⟨t, ht⟩ := hB.span_finrank_bound (fun _ => (h.monic_of_monic_specializations hB σ.subfield_degree_condition_holds_1).1) (relation_matrix_entry G N w m) key
  have hT : ∀ j, σ.AffineChartSections G N (σ.base 1) (w j) (relation_polynomial_2 t j false) (relation_polynomial_2 t j true) := fun j =>
    (chart_section_relation G N w m t j).2 (by simpa only [Option.elim, zero_sub, dvd_neg] using ht (some j))
  refine ⟨fun j => relation_polynomial_2 t j false, fun j => h.relation_polynomial_specialization t j (hT j), ?_⟩
  simpa only [Option.elim, sum_smul_relation_eq_sum] using ht none

theorem filtered_section_condition.uniform_finite_place_family_bound (h : σ.filtered_section_condition ev ξ υ G N) (hB : FiberwiseLinearLifting ev) {J : Type} [Fintype J]
    {w : J → ℕ} (hw : ∀ j, 0 < w j) (m : J → B[X][Y]) (j₀ : J) (c : ℕ) (Z : ∀ o, Set (PadicComplexValuation (k o) (K o)))
    (int_109 : ∀ o, Finite (Z o) ∧ Nat.card (Z o) ≤ c)
    (hme_100 : ∀ o, ∀ Q ∈ Z o, ∃ s : J → K o, (∀ j, s j ∈ power_span_1 (k o) (ξ o) (w j)) ∧
      ∑ j, aevalAeval (ξ o) (υ o) ((m j).map (mapRingHom (ev o))) * (s j *
          aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ (w j * σ.eight_times_genus_sub_one)) = 0 ∧
      derivation_regular_at ((w j₀ : ℤ) • relative_derivation_at (k o) (ξ o)) (s j₀) Q) :
    ∃ u : J → B[X][Y], (∀ j, σ.bivariate_weight_condition ev ξ υ G (w j) (u j)) ∧ G σ.subfield_degree_condition_holds_1 ∣ ∑ j, m j * u j ∧
      ∀ o, ∀ Q ∈ Z o, derivation_regular_at ((w j₀ : ℤ) • relative_derivation_at (k o) (ξ o)) (σ.local_binary_evaluation ev ξ υ G o (w j₀) (u j₀)) Q := by
  classical
  have : ∀ o, Finite (Z o) := fun o => (int_109 o).1
  let e o : ∀ j, degree_polynomial_data (w j * σ.eight_times_genus_sub_one ^ 2) → K o := fun j q =>
    σ.bivariate_polynomial_value (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) (w j)
      (monomial q.1.2.val (monomial q.1.1.val 1))
  let U : ∀ o, Z o → Submodule (k o) (weighted_index w σ.eight_times_genus_sub_one → k o) := fun o Q =>
    (bounded_adjoint_spans Q.1 (((w j₀ : ℤ) • relative_derivation_at (k o) (ξ o)) Q.1 - 1)).comap (coordinate_eval_linear (e o) j₀)
  have key : ∀ o (Q : Z o), ∃ t : weighted_index w σ.eight_times_genus_sub_one → k o, t ∉ U o Q ∧ ∀ e : Option J,
      (G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)) ∣ ∑ l, t l • (relation_matrix_entry G N w m e l).map (mapRingHom (ev o)) := by
    intro o Q
    obtain ⟨s, hs, hc, hex⟩ := hme_100 o Q.1 Q.2
    obtain ⟨t, polynomial_criterion_of_level_bounds, trace_bound_of_entry_bounds⟩ := (h o).exists_relation_values hw (fun j => (m j).map (mapRingHom (ev o))) hs
    refine ⟨t, ?_, fun e => ?_⟩
    · rw [Submodule.mem_comap, mem_bounded_adjoint_iff, relation_polynomial_value_eq, polynomial_criterion_of_level_bounds, hex, WithZero.exp_le_exp]
      omega
    · simp only [relation_index_evaluation]
      cases e with
      | none =>
        have := (h o).bivariate_value_of_relation_values _ t polynomial_criterion_of_level_bounds 0 (by rw [map_zero, hc])
        simpa only [zero_sub, dvd_neg] using this
      | some j => exact trace_bound_of_entry_bounds j
  obtain ⟨t, ht, hU⟩ := hB.simultaneous_modular_submodule_bound (fun _ => (h.monic_of_monic_specializations hB σ.subfield_degree_condition_holds_1).1) (relation_matrix_entry G N w m) c
    (fun o => Z o) (fun o => (int_109 o).2) U key
  have hT : ∀ j, σ.AffineChartSections G N (σ.base 1) (w j) (relation_polynomial_2 t j false) (relation_polynomial_2 t j true) := fun j =>
    (chart_section_relation G N w m t j).2 (ht (some j))
  have hreg : ∀ j, σ.bivariate_weight_condition ev ξ υ G (w j) (relation_polynomial_2 t j false) := fun j =>
    h.relation_polynomial_specialization t j (hT j)
  refine ⟨fun j => relation_polynomial_2 t j false, hreg, by simpa only [sum_smul_relation_eq_sum] using ht none, fun o Q hQ => ?_⟩
  have hn := hU o ⟨Q, hQ⟩
  rw [Submodule.mem_comap, mem_bounded_adjoint_iff, relation_polynomial_value_eq] at hn
  simp only [relation_polynomial_2, reconstruct_coefficients_map] at hn
  exact eq_exp_of_le_not_le_pred ((mem_divisor_space_iff.1 ((hreg j₀).2 o)) Q) hn

end ValuativeRankOneBounds

end w_arith.scalar_extension_condition_1
