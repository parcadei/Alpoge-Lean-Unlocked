module
public import P.AffineRatioCover_M61271
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33.mv_polynomial_integrality_condition
open MvPolynomial w_arith.V.EffectiveForm_1 Matrix

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def bounded_multiindices (σ : Type) [Fintype σ] [DecidableEq σ] (k : ℕ) : Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ : σ => Finset.range (k + 1)).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem mem_bounded_multiindices_iff {k : ℕ} {s : σ →₀ ℕ} : s ∈ bounded_multiindices σ k ↔ ∀ i, s i ≤ k := by
  rw [bounded_multiindices, Finset.mem_map_equiv]
  simp [Fintype.mem_piFinset]

theorem card_bounded_multiindices (k : ℕ) : (bounded_multiindices σ k).card = (k + 1) ^ Fintype.card σ := by
  simp [bounded_multiindices]

theorem support_mem_bounded_multiindices {R : Type} [CommSemiring R] {p : MvPolynomial σ R} {k : ℕ}
    (hp : p.totalDegree ≤ k) {s : σ →₀ ℕ} (hs : s ∈ p.support) : s ∈ bounded_multiindices σ k :=
  mem_bounded_multiindices_iff.mpr fun i => ((monomial_le_degreeOf i hs).trans (degreeOf_le_totalDegree p
      i)).trans hp

def truncated_coefficient_matrix {μ ι : Type} (A : Matrix μ ι (MvPolynomial σ ℤ)) (k k' : ℕ) :
    Matrix (μ × bounded_multiindices σ k') (ι × bounded_multiindices σ k) ℤ :=
  fun p q => (A p.1 q.1 * monomial (q.2 : σ →₀ ℕ) 1).coeff p.2

def exists_homogeneous_dot_product {Λ ι : Type} [CommRing Λ] (k : ℕ) (c : ι × bounded_multiindices σ k → Λ) : ι → MvPolynomial σ Λ :=
  fun i => ∑ s : bounded_multiindices σ k, monomial (s : σ →₀ ℕ) (c (i, s))

def indexed_coefficients {Λ ι : Type} [CommRing Λ] (k : ℕ) (x : ι → MvPolynomial σ Λ) : ι × bounded_multiindices σ k → Λ
    :=
  fun p => (x p.1).coeff p.2

theorem reconstruct_from_indexed_coefficients {Λ ι : Type} [CommRing Λ] {k : ℕ} {x : ι → MvPolynomial σ Λ}
    (hx : ∀ i, (x i).totalDegree ≤ k) : exists_homogeneous_dot_product k (indexed_coefficients k x) = x := by
  funext i
  calc exists_homogeneous_dot_product k (indexed_coefficients k x) i = ∑ s ∈ bounded_multiindices σ k, monomial s ((x i).coeff s) :=
        Finset.sum_coe_sort (bounded_multiindices σ k) fun s => monomial s ((x i).coeff s)
    _ = ∑ s ∈ (x i).support, monomial s ((x i).coeff s) :=
        (Finset.sum_subset (fun s hs => support_mem_bounded_multiindices (hx i) hs)
          fun s _ hs => by rw [notMem_support_iff.mp hs, monomial_zero]).symm
    _ = x i := (as_sum (x i)).symm

theorem homogeneous_dot_product_sum_smul {Λ ι κ : Type} [CommRing Λ] [Fintype κ] (k : ℕ) (a : κ → Λ)
    (w : κ → ι × bounded_multiindices σ k → Λ) :
    exists_homogeneous_dot_product k (∑ j, a j • w j) = ∑ j, (C (a j) : MvPolynomial σ Λ) • exists_homogeneous_dot_product k (w j) := by
  funext i
  simp only [exists_homogeneous_dot_product, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum,
      C_mul_monomial]
  exact Finset.sum_comm

theorem map_homogeneous_dot_product {Λ ι : Type} [CommRing Λ] (k : ℕ) (c : ι × bounded_multiindices σ k → ℤ) (i : ι) :
    map_int_coefficients Λ (exists_homogeneous_dot_product k c i) = exists_homogeneous_dot_product k (fun q => (c q : Λ)) i := by
  simp [exists_homogeneous_dot_product, map_int_coefficients, map_monomial]

theorem coeff_homogeneous_dot_product {Λ μ ι : Type} [CommRing Λ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ
    ℤ))
    (k : ℕ) (c : ι × bounded_multiindices σ k → Λ) (m : μ) (t : σ →₀ ℕ) :
    ((A.map (map_int_coefficients Λ) *ᵥ exists_homogeneous_dot_product k c) m).coeff t =
      ∑ q : ι × bounded_multiindices σ k, ((A m q.1 * monomial (q.2 : σ →₀ ℕ) 1).coeff t : Λ) * c q := by
  simp only [mulVec, dotProduct, Matrix.map_apply, exists_homogeneous_dot_product, Finset.mul_sum, coeff_sum,
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_mul_monomial', coeff_mul_monomial']
  split_ifs <;> simp [map_int_coefficients, coeff_map]

theorem coefficient_matrix_mul_vec_3 {Λ μ ι : Type} [CommRing Λ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ
    ℤ))
    (k k' : ℕ) (c : ι × bounded_multiindices σ k → Λ) (m : μ) (t : bounded_multiindices σ k') :
    ((truncated_coefficient_matrix A k k').map (Int.cast : ℤ → Λ) *ᵥ c) (m, t) = ((A.map (map_int_coefficients Λ) *ᵥ exists_homogeneous_dot_product k c)
        m).coeff t := by
  rw [coeff_homogeneous_dot_product]
  rfl

theorem coeff_mul_monomial_eq_zero {p : MvPolynomial σ ℤ} {g k : ℕ} (hp : p.totalDegree ≤ g) {s : σ →₀
    ℕ}
    (hs : s ∈ bounded_multiindices σ k) {t : σ →₀ ℕ} (ht : t ∉ bounded_multiindices σ (k + g)) : (p * monomial s
        1).coeff t = 0 := by
  rw [coeff_mul_monomial']
  split_ifs with hst
  · rw [mul_one]
    by_contra h
    apply ht
    rw [mem_bounded_multiindices_iff]
    intro i
    have h1 := mem_bounded_multiindices_iff.mp (support_mem_bounded_multiindices hp (mem_support_iff.mpr h)) i
    have h2 := mem_bounded_multiindices_iff.mp hs i
    have h3 := Finsupp.le_def.1 hst i
    rw [Finsupp.tsub_apply] at h1
    omega
  · rfl

theorem mul_vec_eq_zero_of_truncation {Λ μ ι : Type} [CommRing Λ] [Fintype ι] {A : Matrix μ ι (MvPolynomial
    σ ℤ)}
    {g k : ℕ} (hA : ∀ m i, (A m i).totalDegree ≤ g) {c : ι × bounded_multiindices σ k → Λ}
    (hc : (truncated_coefficient_matrix A k (k + g)).map (Int.cast : ℤ → Λ) *ᵥ c = 0) : A.map (map_int_coefficients Λ) *ᵥ exists_homogeneous_dot_product k
        c = 0 := by
  funext m
  refine MvPolynomial.ext _ _ fun t => ?_
  rw [Pi.zero_apply]
  by_cases ht : t ∈ bounded_multiindices σ (k + g)
  · have := congrFun hc (m, ⟨t, ht⟩)
    rw [coefficient_matrix_mul_vec_3] at this
    simpa using this
  · rw [coeff_homogeneous_dot_product, Finset.sum_eq_zero fun q _ => by
      rw [coeff_mul_monomial_eq_zero (hA m q.1) q.2.2 ht, Int.cast_zero, zero_mul]]
    simp

omit [Fintype σ] [DecidableEq σ] in
theorem map_int_coefficients_self (p : MvPolynomial σ ℤ) : map_int_coefficients ℤ p = p := by
  simp [map_int_coefficients, MvPolynomial.map_id]

theorem mul_vec_eq_zero_of_truncated {μ ι : Type} [Fintype ι] {A : Matrix μ ι (MvPolynomial σ ℤ)} {g k
    : ℕ}
    (hA : ∀ m i, (A m i).totalDegree ≤ g) {c : ι × bounded_multiindices σ k → ℤ} (hc : truncated_coefficient_matrix A k (k +
        g) *ᵥ c = 0) :
    A *ᵥ exists_homogeneous_dot_product k c = 0 := by
  have hT : (truncated_coefficient_matrix A k (k + g)).map (Int.cast : ℤ → ℤ) = truncated_coefficient_matrix A k (k + g) :=
    Matrix.ext fun _ _ => Int.cast_id
  have h := mul_vec_eq_zero_of_truncation (Λ := ℤ) hA (c := c) (by rw [hT]; exact hc)
  have hA' : A.map (map_int_coefficients ℤ) = A := Matrix.ext fun m i => map_int_coefficients_self (A m i)
  rwa [hA'] at h

theorem truncated_kernel_of_coefficient_kernel {Λ μ ι : Type} [CommRing Λ] [Fintype ι] {A : Matrix μ ι
    (MvPolynomial σ ℤ)}
    {k : ℕ} {x : ι → MvPolynomial σ Λ} (hx : ∀ i, (x i).totalDegree ≤ k) (hAx : A.map (map_int_coefficients Λ) *ᵥ
        x = 0)
    (k' : ℕ) : (truncated_coefficient_matrix A k k').map (Int.cast : ℤ → Λ) *ᵥ indexed_coefficients k x = 0 := by
  funext p
  obtain ⟨m, t⟩ := p
  rw [coefficient_matrix_mul_vec_3, reconstruct_from_indexed_coefficients hx, hAx]
  simp

omit [Fintype σ] [DecidableEq σ] in
theorem nat_abs_coeff_le_of_unit_torus_bound {g : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded_1 g p) (u : σ →₀ ℕ) :
    (p.coeff u).natAbs ≤ 2 ^ g := by
  by_cases hu : u ∈ p.support
  · exact (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun a _ => Nat.zero_le _)
      hu).trans hp.2
  · rw [notMem_support_iff.mp hu]; simp

theorem abs_truncated_entry_le {μ ι : Type} {A : Matrix μ ι (MvPolynomial σ ℤ)} {g k k' : ℕ}
    (hA : ∀ m i, Bounded_1 g (A m i)) (p : μ × bounded_multiindices σ k') (q : ι × bounded_multiindices σ k) :
    |truncated_coefficient_matrix A k k' p q| ≤ 2 ^ g := by
  simp only [truncated_coefficient_matrix, coeff_mul_monomial']
  split_ifs
  · rw [mul_one, Int.abs_eq_natAbs]
    exact_mod_cast nat_abs_coeff_le_of_unit_torus_bound (hA _ _) _
  · simp

theorem bounded_homogeneous_dot_product {ι : Type} {k K : ℕ} (c : ι × bounded_multiindices σ k → ℤ) (hc : ∀ q, (c q).natAbs ≤
    2 ^ K) (i : ι) :
    Bounded_1 (K + Fintype.card σ * k + (k + 1) ^ Fintype.card σ) (exists_homogeneous_dot_product k c i) := by
  have h_monic_17 : ∀ s : bounded_multiindices σ k, Bounded_1 (K + Fintype.card σ * k) (monomial (s : σ →₀ ℕ) (c (i,
      s))) := by
    intro s
    rw [monomial_eq, Finsupp.prod]
    have hC : Bounded_1 K (C (c (i, s)) : MvPolynomial σ ℤ) := (bombieri_lang_height_conjecture_holds_1 σ σ K K 0 0).2.2.2.1 _
        (hc _)
    have hX : ∀ j ∈ (s : σ →₀ ℕ).support, Bounded_1 k ((X j : MvPolynomial σ ℤ) ^ (s : σ →₀ ℕ) j) :=
        by
      intro j _
      have h1 := (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 (X j) 0).2.2.2.2.2.2.2.1 ((bombieri_lang_height_conjecture_holds_1 σ σ 1 1 0 0).2.2.1 j)
        ((s : σ →₀ ℕ) j)
      rw [mul_one] at h1
      exact (bombieri_lang_height_conjecture_holds_1 σ σ _ _ _ 0).1 (mem_bounded_multiindices_iff.mp s.2 j) h1
    have hP := ((bombieri_lang_height_conjecture_holds_1 σ σ k k 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (s : σ →₀ ℕ).support
      (fun j => (X j : MvPolynomial σ ℤ) ^ (s : σ →₀ ℕ) j) hX).2
    have hP' : Bounded_1 (Fintype.card σ * k) (∏ j ∈ (s : σ →₀ ℕ).support, (X j : MvPolynomial σ ℤ) ^
        (s : σ →₀ ℕ) j) :=
      (bombieri_lang_height_conjecture_holds_1 σ σ _ _ _ 0).1 (Nat.mul_le_mul_right k (Finset.card_le_univ _)) hP
    exact (bombieri_lang_height_conjecture_holds_1 σ σ K _ _ _).2.2.2.2.2.2.1 hC hP'
  have hsum := ((bombieri_lang_height_conjecture_holds_1 σ (bounded_multiindices σ k) (K + Fintype.card σ * k) 0 0
      0).2.2.2.2.2.2.2.2.2.2.2.2.1
    Finset.univ (fun s : bounded_multiindices σ k => monomial (s : σ →₀ ℕ) (c (i, s))) fun s _ => h_monic_17 s).1
  rw [Finset.card_univ, Fintype.card_coe, card_bounded_multiindices] at hsum
  exact hsum

end w_arith.number_field_absolute_value_condition_33.mv_polynomial_integrality_condition
