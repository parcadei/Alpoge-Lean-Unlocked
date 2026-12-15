module
public import P.IntegralityDegreeBound_M14201
public import P.BombieriLangHeightConjectureHolds_M62781

@[expose] public section

noncomputable section
namespace IntegralPolynomials.IntegralPolynomialCoordinates
open MvPolynomial IntegralPolynomials.EffectiveForm_1
open Fintype (card)

namespace specialization_invariance

section Linear
variable {K m n : Type} [Field K] [Fintype m] [Fintype n]

theorem exists_linear_independent_subfamily {V : Type} [AddCommGroup V] [Module K V] (v : n → V) {k : ℕ}
    (hk : k ≤ Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ s : Fin k → n, LinearIndependent K (v ∘ s) := by
  obtain ⟨κ', a, ha, commuting_matrix_polynomial_relation, hli⟩ := exists_linearIndependent' K v
  have : Finite κ' := Finite.of_injective a ha
  have : Fintype κ' := Fintype.ofFinite κ'
  rw [← commuting_matrix_polynomial_relation, finrank_span_eq_card hli] at hk
  let e : Fin k ↪ κ' := (Fin.castLEEmb hk).trans (Fintype.equivFin κ').symm.toEmbedding
  exact ⟨a ∘ e, hli.comp e e.injective⟩

omit [Fintype m] in
theorem minor_size_le_rank (A : Matrix m n K) {k : ℕ} (r : Fin k → m) (s : Fin k → n)
    (h : (A.submatrix r s).det ≠ 0) : k ≤ A.rank := by
  have := A.rank_submatrix_le r s
  rwa [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at this

theorem exists_nonzero_minor_of_le_rank (A : Matrix m n K) {k : ℕ} (hk : k ≤ A.rank) :
    ∃ (r : Fin k → m) (s : Fin k → n), (A.submatrix r s).det ≠ 0 := by
  rw [A.rank_eq_finrank_span_cols] at hk
  obtain ⟨s, hs⟩ := exists_linear_independent_subfamily A.col hk
  have hB : (A.submatrix id s).rank = k := by
    rw [← Matrix.rank_transpose]
    have : LinearIndependent K (Matrix.transpose (A.submatrix id s)).row := hs
    rw [this.rank_matrix, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_row] at hB
  obtain ⟨r, hr⟩ := exists_linear_independent_subfamily (A.submatrix id s).row hB.ge
  refine ⟨r, s, ?_⟩
  have : LinearIndependent K (A.submatrix r s).row := hr
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp this)).ne_zero

def augment_column {R : Type} {p q : Type} (A : Matrix p q R) (e : p → R) : Matrix p (Option q) R :=
  Matrix.of fun i o => o.elim (e i) (A i)

omit [Fintype m] [Fintype n] in
theorem span_augment_column (A : Matrix m n K) (e : m → K) :
    Submodule.span K (Set.range (augment_column A e).col) = Submodule.span K (insert e (Set.range A.col)) := by
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_insert_iff, Option.exists]
  exact or_congr eq_comm Iff.rfl

theorem mem_col_span_iff_augment_rank_le (A : Matrix m n K) (e : m → K) :
    e ∈ Submodule.span K (Set.range A.col) ↔ (augment_column A e).rank ≤ A.rank := by
  rw [Matrix.rank_eq_finrank_span_cols A, Matrix.rank_eq_finrank_span_cols (augment_column A e), span_augment_column]
  constructor
  · intro h
    rw [Submodule.span_insert_eq_span h]
  · intro h
    by_contra he
    have hlt : Submodule.span K (Set.range A.col) < Submodule.span K (insert e (Set.range A.col)) := by
      refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) fun heq => he ?_
      rw [heq]
      exact Submodule.subset_span (Set.mem_insert _ _)
    exact absurd h (not_le.mpr (Submodule.finrank_lt_finrank_of_lt hlt))

end Linear

section embedded_coordinate_family
variable {γ : Type}

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

theorem submatrix_det_bounded {g : ℕ} {p q : Type} (A : Matrix p q (MvPolynomial γ ℤ)) (hA : ∀ i j, Bounded_1 g (A i j))
    {k : ℕ} (r : Fin k → p) (s : Fin k → q) : Bounded_1 (k * (g + k)) (A.submatrix r s).det := by
  have := (bombieri_lang_height_conjecture_holds_1 γ (Fin k) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (A.submatrix r s) fun i j => hA _ _
  simpa using this

theorem aeval_submatrix_det {L : Type} [Field L] (c : γ → L) {p q : Type} (A : Matrix p q (MvPolynomial γ ℤ))
    {k : ℕ} (r : Fin k → p) (s : Fin k → q) :
    aeval c (A.submatrix r s).det = ((A.map (aeval c)).submatrix r s).det := by
  rw [Matrix.submatrix_map]
  exact AlgHom.map_det (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] L) _

theorem map_augment_column {R S p q : Type} (f : R → S) (A : Matrix p q R) (e : p → R) :
    (augment_column A e).map f = augment_column (A.map f) fun i => f (e i) := by
  ext i o
  cases o <;> rfl

theorem exists_bounded_linear_certificate {m n : Type} [Fintype m] [Fintype n] (g : ℕ) {Ω : Type} [Field Ω]
    (A : Matrix m n (MvPolynomial γ ℤ)) (e : m → MvPolynomial γ ℤ) (hA : ∀ i j, Bounded_1 g (A i j))
    (he : ∀ i, Bounded_1 g (e i)) (c : γ → Ω) :
    ∃ (μ : MvPolynomial γ ℤ) (R : Finset (MvPolynomial γ ℤ)), (∃ k ≤ card m + 1, Bounded_1 (k * (g + k)) μ) ∧
      aeval c μ ≠ 0 ∧ (∀ r ∈ R, (∃ k ≤ card m + 1, Bounded_1 (k * (g + k)) r) ∧ aeval c r = 0) ∧
      ∀ (L : Type) [Field L] (c' : γ → L), aeval c' μ ≠ 0 → (∀ r ∈ R, aeval c' r = 0) →
        ((fun i => aeval c' (e i)) ∈ Submodule.span L (Set.range (A.map (aeval c')).col) ↔
          (fun i => aeval c (e i)) ∈ Submodule.span Ω (Set.range (A.map (aeval c)).col)) := by
  classical
  have h_loc_4851 : ∀ i o, Bounded_1 g (augment_column A e i o) := fun i o => by cases o <;> simp [augment_column, he, hA]
  obtain ⟨j, hj⟩ : ∃ j, (A.map (aeval c)).rank = j := ⟨_, rfl⟩
  have hjm : j ≤ card m := hj ▸ Matrix.rank_le_card_height _
  by_cases combine_arithmetic_bounds : (fun i => aeval c (e i)) ∈ Submodule.span Ω (Set.range (A.map (aeval c)).col)
  · have h_loc_14466 := (mem_col_span_iff_augment_rank_le _ _).mp combine_arithmetic_bounds
    rw [hj] at h_loc_14466
    obtain ⟨r, s, hrs⟩ := exists_nonzero_minor_of_le_rank (A.map (aeval c)) hj.ge
    refine ⟨(A.submatrix r s).det, Finset.univ.image fun derivation_residue_set : (Fin (j + 1) → m) × (Fin (j + 1) → Option n) =>
      ((augment_column A e).submatrix derivation_residue_set.1 derivation_residue_set.2).det, ⟨j, by omega, submatrix_det_bounded A hA r s⟩,
      by rwa [aeval_submatrix_det], ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Prod.exists]
      rintro _ r' s' rfl
      refine ⟨⟨j + 1, by omega, submatrix_det_bounded _ h_loc_4851 r' s'⟩, ?_⟩
      rw [aeval_submatrix_det, map_augment_column]
      by_contra h
      have := minor_size_le_rank _ r' s' h
      omega
    · intro L _ c' hμ hR
      simp only [combine_arithmetic_bounds, iff_true]
      rw [mem_col_span_iff_augment_rank_le]
      rw [aeval_submatrix_det] at hμ
      have h1 := minor_size_le_rank _ r s hμ
      have h2 : (augment_column (A.map (aeval c')) fun i => aeval c' (e i)).rank < j + 1 := by
        by_contra h
        obtain ⟨r', s', h'⟩ := exists_nonzero_minor_of_le_rank _ (not_lt.mp h)
        apply h'
        rw [← map_augment_column, ← aeval_submatrix_det]
        exact hR _ (Finset.mem_image.mpr ⟨(r', s'), Finset.mem_univ _, rfl⟩)
      omega
  · have h_loc_14466 : j + 1 ≤ (augment_column (A.map (aeval c)) fun i => aeval c (e i)).rank := by
      rw [mem_col_span_iff_augment_rank_le, hj] at combine_arithmetic_bounds
      omega
    obtain ⟨r, s, hrs⟩ := exists_nonzero_minor_of_le_rank _ h_loc_14466
    refine ⟨((augment_column A e).submatrix r s).det, Finset.univ.image fun derivation_residue_set : (Fin (j + 1) → m) × (Fin (j + 1) → n) =>
      (A.submatrix derivation_residue_set.1 derivation_residue_set.2).det, ⟨j + 1, by omega, submatrix_det_bounded _ h_loc_4851 r s⟩,
      by rwa [aeval_submatrix_det, map_augment_column], ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Prod.exists]
      rintro _ r' s' rfl
      refine ⟨⟨j + 1, by omega, submatrix_det_bounded _ hA r' s'⟩, ?_⟩
      rw [aeval_submatrix_det]
      by_contra h
      have := minor_size_le_rank _ r' s' h
      omega
    · intro L _ c' hμ hR
      simp only [combine_arithmetic_bounds, iff_false]
      rw [mem_col_span_iff_augment_rank_le]
      rw [aeval_submatrix_det, map_augment_column] at hμ
      have h1 := minor_size_le_rank _ r s hμ
      have h2 : (A.map (aeval c')).rank < j + 1 := by
        by_contra h
        obtain ⟨r', s', h'⟩ := exists_nonzero_minor_of_le_rank _ (not_lt.mp h)
        apply h'
        rw [← aeval_submatrix_det]
        exact hR _ (Finset.mem_image.mpr ⟨(r', s'), Finset.mem_univ _, rfl⟩)
      omega

end embedded_coordinate_family

section h_arg_2566
variable {ι κ : Type} [Fintype ι]

def prod_units_zpow {b : ℕ} (a : ι → Fin b) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun l => (a l : ℕ)

@[simp] theorem bounded_multiindex_apply {b : ℕ} (a : ι → Fin b) (l : ι) : prod_units_zpow a l = a l := by
  simp [prod_units_zpow]

theorem prod_units_zpow_injective {b : ℕ} : Function.Injective (prod_units_zpow : (ι → Fin b) → ι →₀ ℕ) := by
  intro a a' h
  funext l
  exact Fin.ext (by simpa using DFunLike.congr_fun h l)

theorem exists_bounded_multiindex {b : ℕ} (s : ι →₀ ℕ) (hs : ∀ l, s l < b) : ∃ a : ι → Fin b, prod_units_zpow a = s :=
  ⟨fun l => ⟨s l, hs l⟩, by ext l; simp⟩

def polynomial_relation_matrix {S : Type} [CommSemiring S] (N D : ℕ) (P : κ → MvPolynomial ι S) :
    Matrix (ι → Fin (D + 1)) (κ × (ι → Fin (N + 1))) S :=
  Matrix.of fun β ia => (monomial (prod_units_zpow ia.2) 1 * P ia.1).coeff (prod_units_zpow β)

def grid_coefficient (S : Type) [CommSemiring S] (D : ℕ) : (ι → Fin (D + 1)) → S :=
  fun β => (1 : MvPolynomial ι S).coeff (prod_units_zpow β)

theorem map_polynomial_relation_matrix {S T : Type} [CommSemiring S] [CommSemiring T] (f : S →+* T) (N D : ℕ)
    (P : κ → MvPolynomial ι S) : (polynomial_relation_matrix N D P).map f = polynomial_relation_matrix N D fun i => map f (P i) := by
  ext β ia
  rw [Matrix.map_apply, polynomial_relation_matrix, polynomial_relation_matrix, Matrix.of_apply, Matrix.of_apply, ← coeff_map, map_mul,
    map_monomial, map_one]

theorem map_grid_coefficient {S T : Type} [CommSemiring S] [CommSemiring T] (f : S →+* T) (D : ℕ) (β : ι → Fin (D + 1)) :
    f (grid_coefficient S D β) = grid_coefficient T D β := by
  rw [grid_coefficient, grid_coefficient, ← coeff_map, map_one]

def polynomial_of_coefficient_table [DecidableEq ι] {K : Type} [CommSemiring K] {N : ℕ} (x : κ × (ι → Fin (N + 1)) → K) (i : κ) : MvPolynomial ι K :=
  ∑ α, monomial (prod_units_zpow α) (x (i, α))

theorem mul_vec_eq_coeff_sum [DecidableEq ι] [Fintype κ] {K : Type} [CommRing K] {N D : ℕ} (P : κ → MvPolynomial ι K)
    (x : κ × (ι → Fin (N + 1)) → K) (β : ι → Fin (D + 1)) :
    (polynomial_relation_matrix N D P).mulVec x β = (∑ i, polynomial_of_coefficient_table x i * P i).coeff (prod_units_zpow β) := by
  simp only [Matrix.mulVec, dotProduct, polynomial_relation_matrix, Matrix.of_apply, polynomial_of_coefficient_table, Fintype.sum_prod_type,
    Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_monomial_mul', coeff_monomial_mul']
  split_ifs <;> ring

theorem coeff_monomial_mul_eq_zero {K : Type} [CommSemiring K] {N g : ℕ} {P : MvPolynomial ι K}
    (hP : P.totalDegree ≤ g) (α : ι → Fin (N + 1)) (r : K) {s : ι →₀ ℕ} {l : ι} (hl : N + g < s l) :
    (monomial (prod_units_zpow α) r * P).coeff s = 0 := by
  rw [coeff_monomial_mul']
  split_ifs with h
  · have : P.coeff (s - prod_units_zpow α) = 0 := by
      by_contra eva_108
      have hd := (Finsupp.le_degree l (s - prod_units_zpow α)).trans
        ((le_totalDegree (mem_support_iff.mpr eva_108)).trans hP)
      have := (α l).isLt
      rw [Finsupp.tsub_apply, bounded_multiindex_apply] at hd
      omega
    rw [this, mul_zero]
  · rfl

theorem relation_of_mul_vec_eq_grid [DecidableEq ι] [Fintype κ] {K : Type} [CommRing K] {N g : ℕ} (P : κ → MvPolynomial ι K)
    (hP : ∀ i, (P i).totalDegree ≤ g) (x : κ × (ι → Fin (N + 1)) → K)
    (hx : (polynomial_relation_matrix N (N + g) P).mulVec x = grid_coefficient K (N + g)) : ∑ i, polynomial_of_coefficient_table x i * P i = 1 := by
  ext s
  by_cases hs : ∀ l, s l < N + g + 1
  · obtain ⟨β, rfl⟩ := exists_bounded_multiindex s hs
    rw [← mul_vec_eq_coeff_sum, hx]
    rfl
  · push Not at hs
    obtain ⟨l, hl⟩ := hs
    have hs0 : (0 : ι →₀ ℕ) ≠ s := by
      rintro rfl
      simp at hl
    rw [coeff_one, ite_eq_right hs0]
    simp only [polynomial_of_coefficient_table, Finset.sum_mul, coeff_sum]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => coeff_monomial_mul_eq_zero (N := N) (hP i) α _ (l := l) (by omega)

theorem reconstruct_of_total_degree_le [DecidableEq ι] {K : Type} [CommSemiring K] {N : ℕ} (H : κ → MvPolynomial ι K)
    (hH : ∀ i, (H i).totalDegree ≤ N) (i : κ) :
    polynomial_of_coefficient_table (N := N) (fun ia => (H ia.1).coeff (prod_units_zpow ia.2)) i = H i := by
  ext s
  simp only [polynomial_of_coefficient_table, coeff_sum, coeff_monomial]
  by_cases hs : ∀ l, s l < N + 1
  · obtain ⟨α, rfl⟩ := exists_bounded_multiindex s hs
    rw [Finset.sum_eq_single α (fun α' _ h => ite_eq_right fun h' => h (prod_units_zpow_injective h'))
      (fun h => absurd (Finset.mem_univ α) h), ite_eq_left rfl]
  · push Not at hs
    obtain ⟨l, hl⟩ := hs
    rw [Finset.sum_eq_zero fun α _ => ite_eq_right ?_]
    · by_contra eva_108
      have hd := (Finsupp.le_degree l s).trans ((le_totalDegree (mem_support_iff.mpr (Ne.symm eva_108))).trans (hH i))
      omega
    · rintro rfl
      have := (α l).isLt
      rw [bounded_multiindex_apply] at hl
      omega

end h_arg_2566

section System
variable {γ ι : Type}

def exponent_substitution (Q : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial γ ℤ) :=
  sumAlgEquiv ℤ ι γ (rename Sum.swap Q)

def specialize_left_variables_3 {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial ι L :=
  aeval (Sum.elim (fun v => C (c v)) X) Q

theorem map_exponent_substitution {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    map (aeval c).toRingHom (exponent_substitution Q) = specialize_left_variables_3 c Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [exponent_substitution, specialize_left_variables_3]
  | add p q hp hq => simp only [exponent_substitution, specialize_left_variables_3, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [exponent_substitution, specialize_left_variables_3, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem eval_specialization_eq_aeval {L : Type} [CommRing L] (c : γ → L) (y : ι → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    eval y (specialize_left_variables_3 c Q) = aeval (Sum.elim c y) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [specialize_left_variables_3]
  | add p q hp hq => simp only [specialize_left_variables_3, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize_left_variables_3, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem total_degree_partial_eval_le {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    (specialize_left_variables_3 c Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [specialize_left_variables_3, Q.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  calc (s.prod fun v e => Sum.elim (fun v => C (c v)) X v ^ e).totalDegree
      ≤ ∑ v ∈ s.support, (Sum.elim (fun v => C (c v)) (X : ι → MvPolynomial ι L) v ^ s v).totalDegree :=
        totalDegree_finsetProd _ _
    _ ≤ ∑ v ∈ s.support, s v := Finset.sum_le_sum fun v _ => by
        refine (totalDegree_pow _ _).trans ?_
        rcases v with v | v
        · simp
        · rcases subsingleton_or_nontrivial L with hL | hL
          · rw [Subsingleton.elim (Sum.elim (fun v => C (c v)) X (Sum.inr v) : MvPolynomial ι L) 0]
            simp
          · simp
    _ ≤ Q.totalDegree := le_totalDegree hs

end System

section mv_polynomial_family_specialization
variable {γ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype ι] [DecidableEq ι] in
theorem bounded_coeff_exponent_substitution {g : ℕ} {Q : MvPolynomial (γ ⊕ ι) ℤ} (hQ : Bounded_1 g Q) (a : ι →₀ ℕ) :
    Bounded_1 g ((exponent_substitution Q).coeff a) :=
  (bombieri_lang_height_conjecture_holds_1 ι γ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
    ((bombieri_lang_height_conjecture_holds_1 (γ ⊕ ι) (ι ⊕ γ) g g Q 0).2.2.2.2.2.2.2.2.2.1 hQ Sum.swap) a

theorem integrality_degree_bound_mono {M M' : ℕ} (h : M ≤ M') (g : ℕ) : integrality_degree_bound M g ≤ integrality_degree_bound M' g :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

theorem specialization_iff_grid_coeff (h_le_7064 : homogeneous_mem_span_of_common_zeros) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {M g : ℕ}
    (hM : card ι ≤ M) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (hY : ∀ i, (Y i).totalDegree ≤ g) (c : γ → Ω) :
    mv_polynomial_family_specialization Y c ↔ (fun β => aeval c (grid_coefficient (ι := ι) (MvPolynomial γ ℤ) (integrality_degree_bound M g + g) β)) ∉
      Submodule.span Ω (Set.range ((polynomial_relation_matrix (integrality_degree_bound M g) (integrality_degree_bound M g + g)
        fun i => exponent_substitution (Y i)).map (aeval c)).col) := by
  set N := integrality_degree_bound M g
  set P : κ → MvPolynomial ι Ω := fun i => specialize_left_variables_3 c (Y i) with h_loc_20177
  have hP : ∀ i, (P i).totalDegree ≤ g := fun i => (total_degree_partial_eval_le c (Y i)).trans (hY i)
  have h_loc_21243 : (polynomial_relation_matrix N (N + g) fun i => exponent_substitution (Y i)).map (aeval c) = polynomial_relation_matrix N (N + g) P := by
    rw [show (⇑(aeval c) : MvPolynomial γ ℤ → Ω) = ⇑(aeval c).toRingHom from rfl, map_polynomial_relation_matrix]
    simp only [map_exponent_substitution, h_loc_20177]
  have weierstrass_root_parameters : (fun β => aeval c (grid_coefficient (ι := ι) (MvPolynomial γ ℤ) (N + g) β)) = grid_coefficient Ω (N + g) :=
    funext fun β => map_grid_coefficient (aeval c).toRingHom _ β
  rw [h_loc_21243, weierstrass_root_parameters, ← Matrix.range_mulVecLin, LinearMap.mem_range]
  simp only [Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨y, hy⟩ ⟨x, hx⟩
    have h1 := congrArg (eval y) (relation_of_mul_vec_eq_grid P hP x hx)
    simp [h_loc_20177, eval_specialization_eq_aeval, hy] at h1
  · intro hx
    by_contra hme_100
    apply hx
    obtain ⟨H, hH, hsum⟩ := h_le_7064 Ω ι κ g P hP (by
      intro y
      by_contra szp_100
      push Not at szp_100
      apply hme_100
      obtain ⟨frame_residual, hy0⟩ : ∃ frame_residual : ι → Ω, algebraMap Ω (AlgebraicClosure Ω) ∘ frame_residual = y := by
        choose frame_residual hy0 using fun l => IsSepClosed.algebraMap_surjective Ω (AlgebraicClosure Ω) (y l)
        exact ⟨frame_residual, funext hy0⟩
      have key : ∀ p : MvPolynomial ι Ω, aeval (algebraMap Ω (AlgebraicClosure Ω) ∘ frame_residual) p =
          algebraMap Ω (AlgebraicClosure Ω) (eval frame_residual p) := fun p => by
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p v hp => simp [hp]
      refine ⟨frame_residual, fun i => ?_⟩
      have h := szp_100 i
      rw [← hy0, key, map_eq_zero_iff _ (algebraMap Ω (AlgebraicClosure Ω)).injective, h_loc_20177,
        eval_specialization_eq_aeval] at h
      exact h)
    refine ⟨fun ia => (H ia.1).coeff (prod_units_zpow ia.2), funext fun β => ?_⟩
    rw [mul_vec_eq_coeff_sum]
    have hc : ∀ i, polynomial_of_coefficient_table (N := N) (fun ia => (H ia.1).coeff (prod_units_zpow ia.2)) i = H i :=
      reconstruct_of_total_degree_le H fun i => (hH i).trans (integrality_degree_bound_mono hM g)
    simp only [hc, hsum]
    rfl

theorem mul_add_le_integrality_degree_sub_one {M g k : ℕ} (hk : k ≤ (integrality_degree_bound M g + g + 1) ^ M + 1) :
    k * (g + k) ≤ integrality_degree_bound_2 M g - 1 := by
  unfold integrality_degree_bound_2
  obtain ⟨B, hB⟩ : ∃ B, B = g + M + 3 := ⟨_, rfl⟩
  rw [← hB]
  have ten_101 : ∀ e, 1 ≤ B ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have h1 : integrality_degree_bound M g + g + 1 ≤ B ^ (M + 4) := by
    have ha : integrality_degree_bound M g ≤ B ^ (M + 3) := by
      rw [integrality_degree_bound, pow_succ' B (M + 2)]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have hb : g + 1 ≤ B ^ (M + 3) := (show g + 1 ≤ B by omega).trans (Nat.le_self_pow (by omega) _)
    calc integrality_degree_bound M g + g + 1 ≤ 2 * B ^ (M + 3) := by omega
      _ ≤ B * B ^ (M + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ (M + 4) := (pow_succ' B (M + 3)).symm
  have hS : (integrality_degree_bound M g + g + 1) ^ M ≤ B ^ ((M + 4) * M) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h1 M
  have hk' : k ≤ B ^ ((M + 4) * M + 1) := by
    rw [pow_succ]
    have := ten_101 ((M + 4) * M)
    nlinarith
  have hgk : g + k ≤ B ^ ((M + 4) * M + 2) := by
    rw [pow_succ]
    have := ten_101 ((M + 4) * M + 1)
    nlinarith
  have height_bound_prod : k * (g + k) ≤ B ^ (2 * ((M + 4) * M) + 3) := by
    calc k * (g + k) ≤ B ^ ((M + 4) * M + 1) * B ^ ((M + 4) * M + 2) := Nat.mul_le_mul hk' hgk
      _ = B ^ (2 * ((M + 4) * M) + 3) := by rw [← pow_add]; ring_nf
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 2 * ((M + 4) * M) + 3 < 4 * (M + 2) ^ 3 := by nlinarith [Nat.zero_le (M ^ 3), Nat.zero_le (M ^ 2)]
  have hlt : B ^ (2 * ((M + 4) * M) + 3) < B ^ (4 * (M + 2) ^ 3) := Nat.pow_lt_pow_right (by omega) parabolic_lie_automorphism_exp_of_nilpotent_ad
  omega

end mv_polynomial_family_specialization

end specialization_invariance

open specialization_invariance in
theorem arithmetic_integrality_condition_2 : integral_number_field_condition := by
  intro h_le_7064 γ ι κ Ω _ _ _ _ _ M g Y c hM hY
  classical
  set N := integrality_degree_bound M g
  have hA : ∀ β ia, Bounded_1 g ((polynomial_relation_matrix N (N + g) fun i => exponent_substitution (Y i)) β ia) := by
    intro β ia
    simp only [polynomial_relation_matrix, Matrix.of_apply, coeff_monomial_mul', one_mul]
    split_ifs
    · exact bounded_coeff_exponent_substitution (hY ia.1) _
    · exact (bombieri_lang_height_conjecture_holds_1 γ γ g g 0 0).2.1
  have he : ∀ β, Bounded_1 g (grid_coefficient (ι := ι) (MvPolynomial γ ℤ) (N + g) β) := by
    intro β
    simp only [grid_coefficient, coeff_one]
    split_ifs
    · rw [← C_1]
      exact (bombieri_lang_height_conjecture_holds_1 γ γ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
    · exact (bombieri_lang_height_conjecture_holds_1 γ γ g g 0 0).2.1
  obtain ⟨μ, R, ⟨k, hk, hμB⟩, h_loc_2581, hR, h_loc_19963⟩ := exists_bounded_linear_certificate g _ _ hA he c
  have hcard : card (ι → Fin (N + g + 1)) + 1 ≤ (N + g + 1) ^ M + 1 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hM) 1
  have h_le_8416 : ∀ i, (Y i).totalDegree ≤ g := fun i => (hY i).1
  refine ⟨μ, R, effective_form_bound_mono (mul_add_le_integrality_degree_sub_one (hk.trans hcard)) hμB, h_loc_2581, fun r hr => ?_,
    fun Ω' _ _ _ c' h1 h2 => ?_⟩
  · obtain ⟨⟨k', hk', hB⟩, hrc⟩ := hR r hr
    exact ⟨effective_form_bound_mono ((mul_add_le_integrality_degree_sub_one (hk'.trans hcard)).trans (Nat.sub_le _ _)) hB, hrc⟩
  · rw [specialization_iff_grid_coeff h_le_7064 hM Y h_le_8416 c', specialization_iff_grid_coeff h_le_7064 hM Y h_le_8416 c]
    exact not_congr (h_loc_19963 Ω' c' h1 h2)

end IntegralPolynomials.IntegralPolynomialCoordinates
