module
public import P.ResidueEvaluationCondition_M28601
public import P.PolynomialSizeSumLe_M40799
public import P.ExistsHomogeneousSubstitution_M58809
public import P.ExistsSeparatingVectorOverBase_M97410
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
namespace PolynomialEmbedding_1
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.PolynomialSpecialization_14 w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.finsupp_integer_weight_compatibility
open Fintype (card)

section CommonModulusApproximation_1
variable {τ : Type} {w : ℕ}

def iterated_polynomial_bound (w e : ℕ) (F : Polynomial (MvPolynomial τ ℤ)) : Prop := Sized_1 (w ^ e) (w ^ e) F

private theorem four_mul_pow_le_double_exp (hw : 4 ≤ w) (e : ℕ) : 4 * w ^ e ≤ w ^ (e + 1) := by
  rw [pow_succ, mul_comm 4]
  exact Nat.mul_le_mul_left _ hw

private theorem one_le_pow_of_four_le (hw : 4 ≤ w) (e : ℕ) : 1 ≤ w ^ e := Nat.one_le_pow _ _ (by omega)

theorem iterated_polynomial_bound_mono (hw : 4 ≤ w) {e e' : ℕ} (h : e ≤ e') {F : Polynomial (MvPolynomial τ ℤ)}
    (hF : iterated_polynomial_bound w e F) : iterated_polynomial_bound w e' F :=
  sized_mono hF (Nat.pow_le_pow_right (by omega) h) (Nat.pow_le_pow_right (by omega) h)

theorem iterated_bound_of_sized {e d b : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (hF : Sized_1 d b F)
    (hd : d ≤ w ^ e) (hb : b ≤ w ^ e) : iterated_polynomial_bound w e F :=
  sized_mono hF hd hb

theorem iterated_polynomial_bound_add (hw : 4 ≤ w) {e : ℕ} {F G : Polynomial (MvPolynomial τ ℤ)} (hF : iterated_polynomial_bound w e F)
    (hG : iterated_polynomial_bound w e G) : iterated_polynomial_bound w (e + 1) (F + G) := by
  have h4 := four_mul_pow_le_double_exp hw e
  have h1 := one_le_pow_of_four_le hw e
  exact sized_mono (sized_add hF hG) (by omega) (by omega)

theorem iterated_bound_mul (hw : 4 ≤ w) {e : ℕ} {F G : Polynomial (MvPolynomial τ ℤ)} (hF : iterated_polynomial_bound w e F)
    (hG : iterated_polynomial_bound w e G) : iterated_polynomial_bound w (e + 1) (F * G) := by
  have h4 := four_mul_pow_le_double_exp hw e
  have h1 := one_le_pow_of_four_le hw e
  exact sized_mono (sized_mul hF hG) (by omega) (by omega)

theorem iterated_bound_of_polynomial_condition (hw : 4 ≤ w) {e k : ℕ} {F : Polynomial (MvPolynomial τ ℤ)}
    (hF : residue_polynomial_condition (w ^ e) (w ^ e) k F) (hk : k ≤ w) : iterated_polynomial_bound w (e + 3) F := by
  have h1 := one_le_pow_of_four_le hw e
  have spe_100 : w ^ (e + 3) = w * (w * (w * w ^ e)) := by ring
  have h_loc_24641 := Nat.mul_le_mul_right (w ^ e) hk
  have h_lt_62 := Nat.mul_le_mul_right (w * w ^ e) hw
  have hA : w ^ e ≤ w * w ^ e := Nat.le_mul_of_pos_left _ (by omega)
  have hB : w * w ^ e ≤ w * (w * w ^ e) := Nat.le_mul_of_pos_left _ (by omega)
  refine sized_mono hF ?_ ?_
  · rw [spe_100]
    exact h_loc_24641.trans (hB.trans (Nat.le_mul_of_pos_left _ (by omega)))
  · rw [spe_100]
    refine Nat.mul_le_mul hk ?_
    nlinarith

theorem iterated_bound_pow (hw : 4 ≤ w) {e k : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (hF : iterated_polynomial_bound w e F)
    (hk : k ≤ w) : iterated_polynomial_bound w (e + 3) (F ^ k) := by
  have h := residue_condition_mul_pow (residue_polynomial_one (τ := τ) (w ^ e) (w ^ e)) hF k
  rw [zero_add, one_mul] at h
  exact iterated_bound_of_polynomial_condition hw h hk

theorem iterated_polynomial_bound_sum {ι : Type} (hw : 4 ≤ w) {e : ℕ} (he : 2 ≤ e) (u : Finset ι)
    (f : ι → Polynomial (MvPolynomial τ ℤ)) (hu : u.card ≤ 2 ^ (w ^ 2)) (hf : ∀ i ∈ u, iterated_polynomial_bound w e (f i)) :
    iterated_polynomial_bound w (e + 1) (∑ i ∈ u, f i) := by
  have h := sized_sum_smul u (fun _ => (1 : ℤ)) (e := w ^ 2) (by simpa using hu) f hf
  simp only [one_smul] at h
  have h2 : w ^ 2 ≤ w ^ e := Nat.pow_le_pow_right (by omega) he
  have h4 := four_mul_pow_le_double_exp hw e
  exact sized_mono h (by omega) (by omega)

private theorem factorial_le_two_pow_sq_1 (hw : 4 ≤ w) {k : ℕ} (hk : k ≤ w) : k.factorial ≤ 2 ^ (w ^ 2) :=
  calc k.factorial ≤ k ^ k := Nat.factorial_le_pow k
    _ ≤ w ^ w := (Nat.pow_le_pow_left hk k).trans (Nat.pow_le_pow_right (by omega) hk)
    _ ≤ (2 ^ w) ^ w := Nat.pow_le_pow_left Nat.lt_two_pow_self.le w
    _ = 2 ^ (w ^ 2) := by rw [← pow_mul, sq]

theorem iterated_polynomial_bound_det {κ : Type} [Fintype κ] [DecidableEq κ] (hw : 4 ≤ w) {e : ℕ} (he : 2 ≤ e) (hκ : card κ ≤ w)
    (M : Matrix κ κ (Polynomial (MvPolynomial τ ℤ))) (hM : ∀ i j, iterated_polynomial_bound w e (M i j)) :
    iterated_polynomial_bound w (e + 4) M.det := by
  rw [Matrix.det_apply]
  have h_loc_5629 : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm κ)), Sized_1 (w ^ (e + 3)) (w ^ (e + 3)) (∏ i, M (p i) i) := by
    intro p _
    have h := residue_condition_prod_pow (fun i => M (p i) i) (fun i => hM (p i) i) (fun _ => 1) Finset.univ
    simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact iterated_bound_of_polynomial_condition hw h hκ
  have hc : ∑ p ∈ (Finset.univ : Finset (Equiv.Perm κ)), ((Equiv.Perm.sign p : ℤˣ) : ℤ).natAbs ≤ 2 ^ (w ^ 2) := by
    simp only [Int.isUnit_iff_natAbs_eq.mp (Units.isUnit _), Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_perm]
    exact factorial_le_two_pow_sq_1 hw hκ
  have h := sized_sum_smul Finset.univ (fun p => ((Equiv.Perm.sign p : ℤˣ) : ℤ)) hc _ h_loc_5629
  simp only [Units.smul_def]
  have h2 : w ^ 2 ≤ w ^ (e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := four_mul_pow_le_double_exp hw (e + 3)
  rw [show e + 3 + 1 = e + 4 by ring] at h3
  exact sized_mono h (Nat.pow_le_pow_right (by omega) (by omega)) (by omega)

end CommonModulusApproximation_1

section masked_coefficient_condition
variable {γ σ ι : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))

def polynomial_list_entry (l : σ ⊕ Fin r) : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  ∏ l' ∈ Finset.univ.erase l, rational_shadow_condition.lift Sum.inl (𝒮.A l')

def exists_common_polynomial_denominator : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  rational_shadow_condition.lift Sum.inl (Polynomial.derivative 𝒮.W) * rational_shadow_condition.lift Sum.inl 𝒮.B * ∏ l, rational_shadow_condition.lift Sum.inl (𝒮.A l)

def polynomial_substitution_family (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  rational_shadow_condition.substitution_coordinate_polynomial 𝒮 Sum.inl Z l * polynomial_list_entry 𝒮 l

def fin_coordinate_polynomial_substitution (j : Fin s) : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ := Sum.elim 0 (Pi.single j 1)

def polynomial_minor_matrix (I : Fin s → σ ⊕ Fin r) : Matrix (Fin s) (Fin s) (Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) :=
  Matrix.of fun j i => polynomial_substitution_family 𝒮 (fin_coordinate_polynomial_substitution j) (I i)

def indexed_substitution_polynomial (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  (DeterminantExpansion.bordered_matrix_1 (polynomial_minor_matrix 𝒮 I) (fun i => polynomial_substitution_family 𝒮 Z (I i)) (fun j => polynomial_substitution_family 𝒮 (fin_coordinate_polynomial_substitution j) l)
    (polynomial_substitution_family 𝒮 Z l)).det

variable {K : Type} [Field K] (p : γ ⊕ ι → K) (t : Fin s → K) (θ : K)

omit [Fintype γ] in
private theorem eval_nested_eq_eval_ring_hom (F : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) :
    eval_polynomial_mv_polynomial p t θ F = Polynomial.eval₂RingHom (eval_nested_mv_polynomial p t) θ F := rfl

omit [Fintype γ] [DecidableEq σ] in
theorem eval_common_denominator : eval_polynomial_mv_polynomial p t θ (exists_common_polynomial_denominator (ι := ι) 𝒮) = eval_polynomial_mv_polynomial (p ∘ Sum.inl) t θ (Polynomial.derivative 𝒮.W) *
    eval_polynomial_mv_polynomial (p ∘ Sum.inl) t θ 𝒮.B * ∏ l, eval_polynomial_mv_polynomial (p ∘ Sum.inl) t θ (𝒮.A l) := by
  simp only [exists_common_polynomial_denominator, eval_nested_eq_eval_ring_hom, map_mul, map_prod]
  simp only [← eval_nested_eq_eval_ring_hom, rational_shadow_condition.eval_rename_matrix]

theorem nested_evaluation_of_common_denominator (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (l : σ ⊕ Fin r)
    (h : eval_polynomial_mv_polynomial p t θ (exists_common_polynomial_denominator (ι := ι) 𝒮) ≠ 0) :
    eval_polynomial_mv_polynomial p t θ (polynomial_substitution_family 𝒮 Z l) =
      𝒮.extended_substitution (p ∘ Sum.inl) t θ (fun k => eval_nested_mv_polynomial p t (Z k)) l * eval_polynomial_mv_polynomial p t θ (exists_common_polynomial_denominator (ι := ι) 𝒮) := by
  rw [eval_common_denominator] at h ⊢
  have hW := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hB := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hA : ∀ l, eval_polynomial_mv_polynomial (p ∘ Sum.inl) t θ (𝒮.A l) ≠ 0 := fun l =>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) l (Finset.mem_univ l)
  have hc : eval_polynomial_mv_polynomial p t θ (polynomial_list_entry (ι := ι) 𝒮 l) =
      ∏ l' ∈ Finset.univ.erase l, eval_polynomial_mv_polynomial (p ∘ Sum.inl) t θ (𝒮.A l') := by
    simp only [polynomial_list_entry, eval_nested_eq_eval_ring_hom, map_prod]
    simp only [← eval_nested_eq_eval_ring_hom, rational_shadow_condition.eval_rename_matrix]
  rw [polynomial_substitution_family, eval_nested_eq_eval_ring_hom, map_mul, ← eval_nested_eq_eval_ring_hom, ← eval_nested_eq_eval_ring_hom, hc,
    rational_shadow_condition.eval_nested_substitution_1 𝒮 Sum.inl p t θ Z l hW (hA l) hB,
    ← Finset.mul_prod_erase Finset.univ (fun l => eval_polynomial_mv_polynomial (p ∘ Sum.inl) t θ (𝒮.A l)) (Finset.mem_univ l)]
  ring

omit [Fintype γ] in
theorem nested_eval_fin_coordinate (j : Fin s) : (fun k => eval_nested_mv_polynomial p t (fin_coordinate_polynomial_substitution (ι := ι) j k)) = Sum.elim (0 : γ → K) (Pi.single j 1) := by
  funext k
  rcases k with k | k
  · simp [fin_coordinate_polynomial_substitution]
  · by_cases h : k = j
    · subst h; simp [fin_coordinate_polynomial_substitution]
    · simp [fin_coordinate_polynomial_substitution, h]

theorem bordered_matrix_smul {R : Type} [CommRing R] {m : ℕ} (x : R) (M : Matrix (Fin m) (Fin m) R) (a c : Fin m → R) (α : R) :
    DeterminantExpansion.bordered_matrix_1 (x • M) (x • a) (x • c) (x * α) = x • DeterminantExpansion.bordered_matrix_1 M a c α := by
  ext (i | i) (j | j) <;> simp [DeterminantExpansion.bordered_matrix_1]

theorem nested_eval_common_denominator (I : Fin s → σ ⊕ Fin r) (h : eval_polynomial_mv_polynomial p t θ (exists_common_polynomial_denominator (ι := ι) 𝒮) ≠ 0) :
    eval_polynomial_mv_polynomial p t θ (polynomial_minor_matrix (ι := ι) 𝒮 I).det = eval_polynomial_mv_polynomial p t θ (exists_common_polynomial_denominator (ι := ι) 𝒮) ^ s * 𝒮.row_100 (p ∘ Sum.inl) t θ I := by
  rw [eval_nested_eq_eval_ring_hom, RingHom.map_det]
  have hM : (Polynomial.eval₂RingHom (eval_nested_mv_polynomial p t) θ).mapMatrix (polynomial_minor_matrix (ι := ι) 𝒮 I) =
      eval_polynomial_mv_polynomial p t θ (exists_common_polynomial_denominator (ι := ι) 𝒮) •
        Matrix.of fun j i => 𝒮.extended_substitution (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i) := by
    ext j i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, polynomial_minor_matrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      ← eval_nested_eq_eval_ring_hom, nested_evaluation_of_common_denominator 𝒮 p t θ _ _ h, nested_eval_fin_coordinate]
    ring
  rw [hM, Matrix.det_smul, Fintype.card_fin]
  rfl

theorem nested_eval_of_denominator_condition (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (I : Fin s → σ ⊕ Fin r)
    (l : σ ⊕ Fin r) (h : eval_polynomial_mv_polynomial p t θ (exists_common_polynomial_denominator (ι := ι) 𝒮) ≠ 0) :
    eval_polynomial_mv_polynomial p t θ (indexed_substitution_polynomial 𝒮 Z I l) = eval_polynomial_mv_polynomial p t θ (exists_common_polynomial_denominator (ι := ι) 𝒮) ^ (s + 1) *
      (DeterminantExpansion.bordered_matrix_1 (Matrix.of fun j i => 𝒮.extended_substitution (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i))
        (fun i => 𝒮.extended_substitution (p ∘ Sum.inl) t θ (fun k => eval_nested_mv_polynomial p t (Z k)) (I i))
        (fun j => 𝒮.extended_substitution (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) l)
        (𝒮.extended_substitution (p ∘ Sum.inl) t θ (fun k => eval_nested_mv_polynomial p t (Z k)) l)).det := by
  rw [indexed_substitution_polynomial, eval_nested_eq_eval_ring_hom, DeterminantExpansion.map_det_bordered_matrix]
  set x := eval_polynomial_mv_polynomial p t θ (exists_common_polynomial_denominator (ι := ι) 𝒮)
  have e : DeterminantExpansion.bordered_matrix_1 ((polynomial_minor_matrix (ι := ι) 𝒮 I).map (Polynomial.eval₂RingHom (eval_nested_mv_polynomial p t) θ))
      ((Polynomial.eval₂RingHom (eval_nested_mv_polynomial p t) θ) ∘ fun i => polynomial_substitution_family 𝒮 Z (I i))
      ((Polynomial.eval₂RingHom (eval_nested_mv_polynomial p t) θ) ∘ fun j => polynomial_substitution_family 𝒮 (fin_coordinate_polynomial_substitution j) l)
      ((Polynomial.eval₂RingHom (eval_nested_mv_polynomial p t) θ) (polynomial_substitution_family 𝒮 Z l)) =
      DeterminantExpansion.bordered_matrix_1 (x • Matrix.of fun j i => 𝒮.extended_substitution (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i))
        (x • fun i => 𝒮.extended_substitution (p ∘ Sum.inl) t θ (fun k => eval_nested_mv_polynomial p t (Z k)) (I i))
        (x • fun j => 𝒮.extended_substitution (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) l)
        (x * 𝒮.extended_substitution (p ∘ Sum.inl) t θ (fun k => eval_nested_mv_polynomial p t (Z k)) l) := by
    congr 1
    · ext j i
      simp only [Matrix.map_apply, polynomial_minor_matrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← eval_nested_eq_eval_ring_hom,
        nested_evaluation_of_common_denominator 𝒮 p t θ _ _ h, nested_eval_fin_coordinate, x]
      ring
    · funext i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← eval_nested_eq_eval_ring_hom,
        nested_evaluation_of_common_denominator 𝒮 p t θ _ _ h, x]
      ring
    · funext j
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← eval_nested_eq_eval_ring_hom,
        nested_evaluation_of_common_denominator 𝒮 p t θ _ _ h, nested_eval_fin_coordinate, x]
      ring
    · rw [← eval_nested_eq_eval_ring_hom, nested_evaluation_of_common_denominator 𝒮 p t θ _ _ h]
      ring
  rw [e, bordered_matrix_smul, Matrix.det_smul]
  simp

omit [Fintype γ] [DecidableEq σ] in
theorem map_quadratic_form (c : γ → K) (l : σ ⊕ Fin r) (hW : eval_polynomial_mv_polynomial c t θ 𝒮.W = 0) :
    𝒮.Regular_1 c t θ ↔ eval_polynomial_mv_polynomial c t θ (Polynomial.derivative 𝒮.W) * eval_polynomial_mv_polynomial c t θ 𝒮.B *
      ∏ l, eval_polynomial_mv_polynomial c t θ (𝒮.A l) ≠ 0 := by
  simp only [MonicPolynomialSystem.Regular_1, MonicPolynomialSystem.exists_geometric_bound_of_generators, hW, true_and, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero,
    Finset.prod_eq_zero_iff, Finset.mem_univ, not_exists]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, (h2 l).2⟩, fun l => (h2 l).1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun l => ⟨h3 l, h2⟩⟩

end masked_coefficient_condition

section Values
variable {S S' V : Type} [Field S] [Field S'] [Algebra S S'] [Fintype V] [DecidableEq V]

theorem monomial_sum_expansion {n : ℕ} (Y : (V → Fin (n + 1)) → S) (x : V → S') (m : S') (hm : m ≠ 0) :
    m ^ n * aeval (fun v => x v / m) (∑ μ ∈ Finset.univ.filter (fun μ : V → Fin (n + 1) => ∑ i, (μ i : ℕ) ≤ n),
      monomial (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)) (Y μ)) =
    ∑ μ ∈ Finset.univ.filter (fun μ : V → Fin (n + 1) => ∑ i, (μ i : ℕ) ≤ n),
      algebraMap S S' (Y μ) * ((∏ v, x v ^ (μ v : ℕ)) * m ^ (n - ∑ v, (μ v : ℕ))) := by
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hμ' : ∑ v, (μ v : ℕ) ≤ n := (Finset.mem_filter.mp hμ).2
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ hm hμ']
  field_simp

end Values

theorem clear_denominators_monic_sum {K : Type} [Field K] {n : ℕ} (N d m : K) (hd : d ≠ 0) (q : Fin n → K) :
    N ^ n * m ^ n + ∑ k : Fin n, m ^ n * q k * N ^ (k : ℕ) * d ^ (n - k) =
      d ^ n * m ^ n * ((N / d) ^ n + ∑ k : Fin n, q k * (N / d) ^ (k : ℕ)) := by
  rw [mul_add, Finset.mul_sum]
  congr 1
  · rw [div_pow]
    field_simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    have e : d ^ n = d ^ (k : ℕ) * d ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' k.2.le]
    rw [e, div_pow]
    field_simp

section Main
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))

def family_substitution (n : ℕ) (b : Fin (card σ)) : γ ⊕ Fin s → MvPolynomial ((γ ⊕ polynomial_family_index γ σ s r n) ⊕ Fin s) ℤ :=
  Sum.elim (fun k => X (Sum.inl (Sum.inr (Sum.inl (b, k))))) 0

def auxiliary_family_polynomial {n : ℕ} (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n) :
    Polynomial (MvPolynomial ((γ ⊕ polynomial_family_index γ σ s r n) ⊕ Fin s) ℤ) :=
  ∑ m ∈ Finset.univ.filter (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    Polynomial.C (X (Sum.inl (Sum.inr (Sum.inr (Sum.inl (b, I, l, k, m)))))) *
      ((∏ I', (polynomial_minor_matrix 𝒮 I').det ^ (m I' : ℕ)) * (polynomial_minor_matrix 𝒮 I).det ^ (n - ∑ I', (m I' : ℕ)))

def universal_family_polynomial (n : ℕ) (I : Fin s → σ ⊕ Fin r) : Polynomial (MvPolynomial ((γ ⊕ polynomial_family_index γ σ s r n) ⊕ Fin s) ℤ) :=
  exists_common_polynomial_denominator 𝒮 * (polynomial_minor_matrix 𝒮 I).det

def auxiliary_univariate_polynomial (n : ℕ) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ polynomial_family_index γ σ s r n) ⊕ Fin s) ℤ) :=
  indexed_substitution_polynomial 𝒮 (family_substitution n b) I l ^ n * (polynomial_minor_matrix 𝒮 I).det ^ n +
    ∑ k : Fin n, auxiliary_family_polynomial 𝒮 b I l k * indexed_substitution_polynomial 𝒮 (family_substitution n b) I l ^ (k : ℕ) * universal_family_polynomial 𝒮 n I ^ (n - k)

variable {n : ℕ} {S S' : Type} [Field S] [Field S'] [Algebra S S'] (c : γ → S) (u : polynomial_family_index γ σ s r n → S)
  (t : Fin s → S') (ϑ : S')

theorem eval_common_denominator_map (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r)
    (hΔ : eval_polynomial_mv_polynomial (algebraMap S S' ∘ Sum.elim c u) t ϑ (exists_common_polynomial_denominator (ι := polynomial_family_index γ σ s r n) 𝒮) ≠ 0)
    (stable_subspace_of_commuting_span : 𝒮.row_100 (algebraMap S S' ∘ c) t ϑ I ≠ 0) (y : Fin s → S')
    (hy : ∀ j, 𝒮.extended_substitution (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ indexed_coordinate_family u b) y) (I j) = 0) :
    eval_polynomial_mv_polynomial (algebraMap S S' ∘ Sum.elim c u) t ϑ (auxiliary_univariate_polynomial 𝒮 n b I l) =
      eval_polynomial_mv_polynomial (algebraMap S S' ∘ Sum.elim c u) t ϑ (universal_family_polynomial 𝒮 n I) ^ n *
        eval_polynomial_mv_polynomial (algebraMap S S' ∘ Sum.elim c u) t ϑ (polynomial_minor_matrix (ι := polynomial_family_index γ σ s r n) 𝒮 I).det ^ n *
      (𝒮.extended_substitution (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ indexed_coordinate_family u b) y) l ^ n +
        ∑ k, aeval (fun I' => 𝒮.row_100 (algebraMap S S' ∘ c) t ϑ I' / 𝒮.row_100 (algebraMap S S' ∘ c) t ϑ I)
          (indexed_coordinate_mv_polynomial u b I l k) * 𝒮.extended_substitution (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ indexed_coordinate_family u b) y) l ^ (k : ℕ)) := by
  set p := algebraMap S S' ∘ Sum.elim c u with hp
  have hpc : p ∘ Sum.inl = algebraMap S S' ∘ c := rfl
  set Δ := eval_polynomial_mv_polynomial p t ϑ (exists_common_polynomial_denominator (ι := polynomial_family_index γ σ s r n) 𝒮) with h_loc_24320
  have hmm : ∀ I', eval_polynomial_mv_polynomial p t ϑ (polynomial_minor_matrix (ι := polynomial_family_index γ σ s r n) 𝒮 I').det =
      Δ ^ s * 𝒮.row_100 (algebraMap S S' ∘ c) t ϑ I' := fun I' => nested_eval_common_denominator 𝒮 p t ϑ I' hΔ
  set mem_prime_ideal_iff_dvd := eval_polynomial_mv_polynomial p t ϑ (polynomial_minor_matrix (ι := polynomial_family_index γ σ s r n) 𝒮 I).det with h_arg_14489
  have h_ne_zero_553 : mem_prime_ideal_iff_dvd ≠ 0 := by rw [h_arg_14489, hmm]; exact mul_ne_zero (pow_ne_zero _ hΔ) stable_subspace_of_commuting_span
  have hdir : (fun k => eval_nested_mv_polynomial p t (family_substitution (s := s) (r := r) n b k)) = Sum.elim (algebraMap S S' ∘ indexed_coordinate_family u b) 0 := by
    funext k
    rcases k with k | k <;> simp [family_substitution, eval_nested_mv_polynomial, p, indexed_coordinate_family]
  have hN := nested_eval_of_denominator_condition 𝒮 p t ϑ (family_substitution n b) I l hΔ
  rw [hdir, hpc] at hN
  have hy' : ∀ j, 𝒮.extended_substitution (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ indexed_coordinate_family u b) 0) (I j) +
      ∑ j', y j' * 𝒮.extended_substitution (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j' 1)) (I j) = 0 := fun j => by
    rw [← rational_shadow_condition.extended_substitution_expand]
    exact hy j
  have noe_100 := DeterminantExpansion.det_bordered_matrix_of_row_relation (Matrix.of fun j i =>
    𝒮.extended_substitution (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) stable_subspace_of_commuting_span
    (fun i => 𝒮.extended_substitution (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ indexed_coordinate_family u b) 0) (I i))
    (fun j => 𝒮.extended_substitution (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) l)
    (𝒮.extended_substitution (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ indexed_coordinate_family u b) 0) l) y hy'
  have hx : eval_polynomial_mv_polynomial p t ϑ (indexed_substitution_polynomial 𝒮 (family_substitution n b) I l) / (Δ * mem_prime_ideal_iff_dvd) =
      𝒮.extended_substitution (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ indexed_coordinate_family u b) y) l := by
    rw [hN, ← noe_100, h_arg_14489, hmm, rational_shadow_condition.extended_substitution_expand 𝒮 (algebraMap S S' ∘ c) t ϑ (algebraMap S S' ∘ indexed_coordinate_family u b) y l]
    have hm' : (Matrix.of fun j i =>
        𝒮.extended_substitution (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det ≠ 0 := stable_subspace_of_commuting_span
    field_simp
    simp only [MonicPolynomialSystem.row_100, ← h_loc_24320]
    ring
  have hD : eval_polynomial_mv_polynomial p t ϑ (universal_family_polynomial 𝒮 n I) = Δ * mem_prime_ideal_iff_dvd := Polynomial.eval₂_mul _ _
  have hH : ∀ k : Fin n, eval_polynomial_mv_polynomial p t ϑ (auxiliary_family_polynomial 𝒮 b I l k) =
      mem_prime_ideal_iff_dvd ^ n * aeval (fun I' => 𝒮.row_100 (algebraMap S S' ∘ c) t ϑ I' / 𝒮.row_100 (algebraMap S S' ∘ c) t ϑ I)
        (indexed_coordinate_mv_polynomial u b I l k) := by
    intro k
    have h_loc_12721 : (fun I' => 𝒮.row_100 (algebraMap S S' ∘ c) t ϑ I' / 𝒮.row_100 (algebraMap S S' ∘ c) t ϑ I) =
        fun I' => eval_polynomial_mv_polynomial p t ϑ (polynomial_minor_matrix (ι := polynomial_family_index γ σ s r n) 𝒮 I').det / mem_prime_ideal_iff_dvd := by
      funext I'
      rw [h_arg_14489, hmm, hmm, mul_div_mul_left _ _ (pow_ne_zero _ hΔ)]
    rw [h_loc_12721, show indexed_coordinate_mv_polynomial u b I l k = ∑ m ∈ Finset.univ.filter
      (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
        monomial (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) (u (.inr (.inl (b, I, l, k, m)))) from rfl,
      monomial_sum_expansion (fun m => u (.inr (.inl (b, I, l, k, m))))
        (fun I' => eval_polynomial_mv_polynomial p t ϑ (polynomial_minor_matrix (ι := polynomial_family_index γ σ s r n) 𝒮 I').det) mem_prime_ideal_iff_dvd h_ne_zero_553]
    simp only [auxiliary_family_polynomial, eval_nested_eq_eval_ring_hom, map_sum, map_mul, map_prod, map_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    simp [eval_nested_mv_polynomial, p]
  rw [eval_nested_eq_eval_ring_hom, auxiliary_univariate_polynomial]
  simp only [map_add, map_mul, map_pow, map_sum, ← eval_nested_eq_eval_ring_hom, hH, hD]
  rw [clear_denominators_monic_sum _ _ _ (mul_ne_zero hΔ h_ne_zero_553), hx]

end Main

section Bounds
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) {w g : ℕ}

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem iterated_bound_lift {ι : Type} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : Sized_1 g (g + g) h)
    (hg : g + g ≤ w ^ 2) : iterated_polynomial_bound w 2 (rational_shadow_condition.lift (π := γ ⊕ ι) (s := s) Sum.inl h) :=
  iterated_bound_of_sized (rational_shadow_condition.sized_lift Sum.inl_injective hh) (by omega) hg

omit [Fintype γ] in
theorem iterated_bound_indexed_polynomial {ι : Type} (hw : 4 ≤ w) (hA : ∀ l, Sized_1 g g (𝒮.A l)) (hg : g + g ≤ w ^ 2)
    (hι : card (σ ⊕ Fin r) ≤ w) (l : σ ⊕ Fin r) : iterated_polynomial_bound w 5 (polynomial_list_entry (ι := ι) 𝒮 l) := by
  have h := residue_condition_prod_pow (fun l' => rational_shadow_condition.lift (π := γ ⊕ ι) (s := s) Sum.inl (𝒮.A l'))
    (fun l' => iterated_bound_lift (sized_mono (hA l') le_rfl (by omega)) hg) (fun _ => 1) (Finset.univ.erase l)
  simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one] at h
  exact iterated_bound_of_polynomial_condition hw h ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hι))

omit [Fintype γ] [DecidableEq σ] in
theorem iterated_bound_common_denominator {ι : Type} (hw : 4 ≤ w) (hW : Sized_1 g g 𝒮.W) (hB : Sized_1 g g 𝒮.B)
    (hA : ∀ l, Sized_1 g g (𝒮.A l)) (hg : g + g ≤ w ^ 2) (hι : card (σ ⊕ Fin r) ≤ w) :
    iterated_polynomial_bound w 6 (exists_common_polynomial_denominator (ι := ι) 𝒮) := by
  have hW' := iterated_bound_lift (ι := ι) (sized_derivative hW) hg
  have hB' := iterated_bound_lift (ι := ι) (sized_mono hB le_rfl (by omega)) hg
  have h := residue_condition_prod_pow (fun l => rational_shadow_condition.lift (π := γ ⊕ ι) (s := s) Sum.inl (𝒮.A l))
    (fun l => iterated_bound_lift (sized_mono (hA l) le_rfl (by omega)) hg) (fun _ => 1) Finset.univ
  simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
  exact iterated_bound_mul hw (iterated_polynomial_bound_mono hw (by norm_num) (iterated_bound_mul hw hW' hB')) (iterated_bound_of_polynomial_condition hw h hι)

theorem substitution_size_bound {ι : Type} (hw : 4 ≤ w) (hW : Sized_1 g g 𝒮.W) (hB : Sized_1 g g 𝒮.B)
    (hA : ∀ l, Sized_1 g g (𝒮.A l)) (hg : 9 * (g + 1) + 5 + (card γ + s) ≤ w ^ 2) (hι : card (σ ⊕ Fin r) ≤ w)
    (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (int_109 : ∀ k, Bounded_1 (g + 1) (Z k)) (l : σ ⊕ Fin r) :
    iterated_polynomial_bound w 6 (polynomial_substitution_family 𝒮 Z l) := by
  have h := rational_shadow_condition.sized_of_injective_embedding 𝒮 Sum.inl_injective int_109 (sized_mono hW (by omega) (by omega))
    (sized_mono hB (by omega) (by omega)) l (sized_mono (hA l) (by omega) (by omega))
  have h2 : iterated_polynomial_bound w 2 (rational_shadow_condition.substitution_coordinate_polynomial 𝒮 Sum.inl Z l) := iterated_bound_of_sized h (by omega) hg
  exact iterated_bound_mul hw (iterated_polynomial_bound_mono hw (by norm_num) h2) (iterated_bound_indexed_polynomial 𝒮 hw hA (by omega) hι l)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem iterated_bound_of_matrix_entries {τ : Type} {m e : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial (MvPolynomial τ ℤ)))
    (a c : Fin m → Polynomial (MvPolynomial τ ℤ)) (α : Polynomial (MvPolynomial τ ℤ))
    (hM : ∀ i j, iterated_polynomial_bound w e (M i j)) (ha : ∀ i, iterated_polynomial_bound w e (a i)) (hc : ∀ j, iterated_polynomial_bound w e (c j))
    (hα : iterated_polynomial_bound w e α) : ∀ i j, iterated_polynomial_bound w e (DeterminantExpansion.bordered_matrix_1 M a c α i j) := by
  rintro (i | i) (j | j)
  · exact hM i j
  · exact hc i
  · exact ha j
  · exact hα

omit [Fintype γ] in
theorem bounded_auxiliary_coordinate {ι : Type} (j : Fin s) (k : γ ⊕ Fin s) :
    Bounded_1 (g + 1) (fin_coordinate_polynomial_substitution (γ := γ) (ι := ι) j k) := by
  rcases k with k | k
  · exact effective_form_bounded_mono_1 (bombieri_lang_height_conjecture_1.bounded_zero_1 0) (Nat.zero_le _)
  · by_cases h : k = j
    · subst h
      simpa [fin_coordinate_polynomial_substitution] using effective_form_bounded_mono_1 (w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1.Sized_1.prime_measure_reduction.bounded_of_variable_or_constant) (Nat.zero_le (g + 1))
    · simpa [fin_coordinate_polynomial_substitution, h] using bombieri_lang_height_conjecture_1.bounded_zero_1 (σ := (γ ⊕ ι) ⊕ Fin s) (g + 1)

omit [Fintype γ] [DecidableEq σ] in
theorem bounded_indexed_coordinate {n : ℕ} (b : Fin (card σ)) (k : γ ⊕ Fin s) :
    Bounded_1 (g + 1) (family_substitution (s := s) (r := r) n b k) := by
  rcases k with k | k
  · exact effective_form_bounded_mono_1 (bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _) (by omega)
  · exact bombieri_lang_height_conjecture_1.bounded_zero_1 _

theorem polynomial_bound_of_minor_bounds {n : ℕ} (hw : 4 ≤ w)
    (dif_105 : ∀ I', iterated_polynomial_bound w 10 (polynomial_minor_matrix (ι := polynomial_family_index γ σ s r n) 𝒮 I').det) (hn : n ≤ w)
    (hcard : card ((Fin s → σ ⊕ Fin r) → Fin (n + 1)) ≤ 2 ^ (w ^ 2)) (b : Fin (card σ))
    (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n) : iterated_polynomial_bound w 15 (auxiliary_family_polynomial 𝒮 b I l k) := by
  refine iterated_polynomial_bound_sum hw (by norm_num) _ _
    ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]; exact hcard)) fun m hm => ?_
  have hm' := (Finset.mem_filter.mp hm).2
  have h := residue_condition_mul_pow (residue_condition_prod_pow (fun I' => (polynomial_minor_matrix (ι := polynomial_family_index γ σ s r n) 𝒮 I').det) dif_105
    (fun I' => (m I' : ℕ)) Finset.univ) (dif_105 I) (n - ∑ I', (m I' : ℕ))
  rw [Nat.add_sub_cancel' hm'] at h
  have hC : iterated_polynomial_bound w 13 (Polynomial.C (X (Sum.inl (Sum.inr (Sum.inr (Sum.inl (b, I, l, k, m))))) :
      MvPolynomial ((γ ⊕ polynomial_family_index γ σ s r n) ⊕ Fin s) ℤ)) :=
    iterated_bound_of_sized (sized_const (bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _)) (Nat.zero_le _) (one_le_pow_of_four_le hw 13)
  exact iterated_bound_mul hw hC (iterated_bound_of_polynomial_condition hw h hn)

theorem polynomial_bound_of_numerator_bound {n : ℕ} (hw : 4 ≤ w) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r)
    (hN : iterated_polynomial_bound w 10 (indexed_substitution_polynomial 𝒮 (family_substitution (s := s) (r := r) n b) I l))
    (hm : iterated_polynomial_bound w 10 (polynomial_minor_matrix (ι := polynomial_family_index γ σ s r n) 𝒮 I).det)
    (hH : ∀ k : Fin n, iterated_polynomial_bound w 15 (auxiliary_family_polynomial 𝒮 b I l k)) (hD : iterated_polynomial_bound w 11 (universal_family_polynomial 𝒮 n I)) (hn : n ≤ w) :
    iterated_polynomial_bound w 19 (auxiliary_univariate_polynomial 𝒮 n b I l) := by
  unfold auxiliary_univariate_polynomial
  have h1 := iterated_bound_mul hw (iterated_bound_pow hw hN hn) (iterated_bound_pow hw hm hn)
  have h2 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      iterated_polynomial_bound w 17 (auxiliary_family_polynomial 𝒮 b I l k * indexed_substitution_polynomial 𝒮 (family_substitution n b) I l ^ (k : ℕ) * universal_family_polynomial 𝒮 n I ^ (n - k)) := by
    intro k _
    exact iterated_bound_mul hw (iterated_bound_mul hw (hH k)
      (iterated_polynomial_bound_mono hw (by norm_num) (iterated_bound_pow hw hN (k.2.le.trans hn))))
      (iterated_polynomial_bound_mono hw (by norm_num) (iterated_bound_pow hw hD ((Nat.sub_le _ _).trans hn)))
  have hcard : (Finset.univ : Finset (Fin n)).card ≤ 2 ^ (w ^ 2) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hn.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) w)))
  exact iterated_polynomial_bound_add hw (iterated_polynomial_bound_mono hw (by norm_num) h1) (iterated_polynomial_bound_sum hw (by norm_num) _ _ hcard h2)

end Bounds

end PolynomialEmbedding_1

open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.PolynomialSpecialization_14 PolynomialEmbedding_1
open Fintype (card)

theorem multivariate_polynomial_property : residue_polynomial_coefficient_condition := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS b I l
  set w := a + g + 4 with h_arg_5646
  have hw : 4 ≤ w := by omega
  have hσ : 0 < card σ := Fin.pos b
  have hN : card σ + r + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have hι : card (σ ⊕ Fin r) ≤ w := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hlo_119 : s ≤ w := by omega
  have h_loc_16518 : n ≤ w := by omega
  have hγ : card γ ≤ g := hS.1
  have hg2 : 9 * (g + 1) + 5 + (card γ + s) ≤ w ^ 2 := by nlinarith
  have hV : card (Fin s → σ ⊕ Fin r) ≤ w := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    calc (card σ + r) ^ s ≤ (card σ + r + 1) ^ (card σ + 1) :=
          (Nat.pow_le_pow_left (Nat.le_succ _) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ w := by omega
  have hcard : card ((Fin s → σ ⊕ Fin r) → Fin (n + 1)) ≤ 2 ^ (w ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ (2 ^ w) ^ w :=
          (Nat.pow_le_pow_left ((by omega : n + 1 ≤ w).trans Nat.lt_two_pow_self.le) _).trans
            (Nat.pow_le_pow_right (Nat.one_le_two_pow) hV)
      _ = 2 ^ (w ^ 2) := by rw [← pow_mul, sq]
  have hfin : w ^ 19 ≤ G g := by
    have hf := hG.2 g
    unfold power_growth_bound at hf
    calc w ^ 19 ≤ ((a + g + 2) ^ 2) ^ 19 := Nat.pow_le_pow_left (by nlinarith) 19
      _ = (a + g + 2) ^ 38 := by rw [← pow_mul]
      _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ ≤ G g := hf
  have hW : Sized_1 g g 𝒮.W := hS.2.1
  have hB : Sized_1 g g 𝒮.B := hS.2.2.1
  have hA : ∀ l, Sized_1 g g (𝒮.A l) := hS.2.2.2.1
  have h_le_6942 := iterated_bound_common_denominator (ι := polynomial_family_index γ σ s r n) 𝒮 hw hW hB hA (by omega) hι
  have hT : ∀ j l', iterated_polynomial_bound w 6 (polynomial_substitution_family 𝒮 (fin_coordinate_polynomial_substitution (ι := polynomial_family_index γ σ s r n) j) l') := fun j l' =>
    substitution_size_bound 𝒮 hw hW hB hA hg2 hι _ (fun k => bounded_auxiliary_coordinate j k) l'
  have hL : ∀ l', iterated_polynomial_bound w 6 (polynomial_substitution_family 𝒮 (family_substitution (s := s) (r := r) n b) l') := fun l' =>
    substitution_size_bound 𝒮 hw hW hB hA hg2 hι _ (fun k => bounded_indexed_coordinate (r := r) b k) l'
  have dif_105 : ∀ I', iterated_polynomial_bound w 10 (polynomial_minor_matrix (ι := polynomial_family_index γ σ s r n) 𝒮 I').det := fun I' =>
    iterated_polynomial_bound_det hw (by norm_num) (by rw [Fintype.card_fin]; exact hlo_119) _ fun j i => hT j (I' i)
  have h_le_2509 : iterated_polynomial_bound w 10 (indexed_substitution_polynomial 𝒮 (family_substitution (s := s) (r := r) n b) I l) :=
    iterated_polynomial_bound_det hw (by norm_num) (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]; omega) _
      (iterated_bound_of_matrix_entries _ _ _ _ (fun j i => hT j (I i)) (fun i => hL (I i)) (fun j => hT j l) (hL l))
  have hDs : iterated_polynomial_bound w 11 (universal_family_polynomial 𝒮 n I) :=
    iterated_bound_mul hw (iterated_polynomial_bound_mono hw (by norm_num) h_le_6942) (dif_105 I)
  have hPs := polynomial_bound_of_numerator_bound 𝒮 hw b I l h_le_2509 (dif_105 I) (polynomial_bound_of_minor_bounds 𝒮 hw dif_105 h_loc_16518 hcard b I l) hDs h_loc_16518
  refine ⟨universal_family_polynomial 𝒮 n I, auxiliary_univariate_polynomial 𝒮 n b I l, ?_, ?_, ?_⟩
  · have h_loc_5274 : w ^ 11 ≤ w ^ 19 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact sized_mono hDs (h_loc_5274.trans hfin) (h_loc_5274.trans hfin)
  · exact sized_mono hPs hfin hfin
  intro S _ S' _ _ c u t ϑ
  dsimp only
  have hpc : (algebraMap S S' ∘ Sum.elim c u) ∘ Sum.inl = algebraMap S S' ∘ c := rfl
  have h_loc_4382 : eval_polynomial_mv_polynomial (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → (𝒮.Regular_1 (algebraMap S S' ∘ c) t ϑ ↔
      eval_polynomial_mv_polynomial (algebraMap S S' ∘ Sum.elim c u) t ϑ (exists_common_polynomial_denominator (ι := polynomial_family_index γ σ s r n) 𝒮) ≠ 0) := fun h_ne_zero_699 => by
    rw [eval_common_denominator, hpc]
    exact map_quadratic_form 𝒮 t ϑ _ l h_ne_zero_699
  have h_loc_17076 : eval_polynomial_mv_polynomial (algebraMap S S' ∘ Sum.elim c u) t ϑ (universal_family_polynomial 𝒮 n I) =
      eval_polynomial_mv_polynomial (algebraMap S S' ∘ Sum.elim c u) t ϑ (exists_common_polynomial_denominator (ι := polynomial_family_index γ σ s r n) 𝒮) *
        eval_polynomial_mv_polynomial (algebraMap S S' ∘ Sum.elim c u) t ϑ (polynomial_minor_matrix (ι := polynomial_family_index γ σ s r n) 𝒮 I).det :=
    Polynomial.eval₂_mul _ _
  constructor
  · intro h_arg_12664 h_ne_zero_699 hD
    rw [h_loc_17076] at hD
    have hΔ := left_ne_zero_of_mul hD
    have h_ne_zero_553 := right_ne_zero_of_mul hD
    rw [nested_eval_common_denominator 𝒮 _ t ϑ I hΔ] at h_ne_zero_553
    have stable_subspace_of_commuting_span : 𝒮.row_100 (algebraMap S S' ∘ c) t ϑ I ≠ 0 := right_ne_zero_of_mul h_ne_zero_553
    have hreg := (h_loc_4382 h_ne_zero_699).mpr hΔ
    obtain ⟨y, hy⟩ := DeterminantExpansion.exists_separating_vector_over_base (Matrix.of fun j i =>
      𝒮.extended_substitution (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) stable_subspace_of_commuting_span
      (fun i => 𝒮.extended_substitution (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ indexed_coordinate_family u b) 0) (I i))
    have wed_100 : ∀ j, 𝒮.extended_substitution (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ indexed_coordinate_family u b) y) (I j) = 0 :=
      fun j => by rw [rational_shadow_condition.extended_substitution_expand]; exact hy j
    rw [eval_common_denominator_map 𝒮 c u t ϑ b I l hΔ stable_subspace_of_commuting_span y wed_100, h_arg_12664 hreg y stable_subspace_of_commuting_span wed_100, mul_zero]
  · intro h_arg_7820 hreg y stable_subspace_of_commuting_span wed_100
    have hΔ := (h_loc_4382 hreg.1).mp hreg
    have hm0 : eval_polynomial_mv_polynomial (algebraMap S S' ∘ Sum.elim c u) t ϑ (polynomial_minor_matrix (ι := polynomial_family_index γ σ s r n) 𝒮 I).det ≠ 0 := by
      rw [nested_eval_common_denominator 𝒮 _ t ϑ I hΔ]
      exact mul_ne_zero (pow_ne_zero _ hΔ) stable_subspace_of_commuting_span
    have hP := h_arg_7820 hreg.1 (by rw [h_loc_17076]; exact mul_ne_zero hΔ hm0)
    rw [eval_common_denominator_map 𝒮 c u t ϑ b I l hΔ stable_subspace_of_commuting_span y wed_100] at hP
    refine (mul_eq_zero.mp hP).resolve_left ?_
    rw [h_loc_17076]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hΔ hm0)) (pow_ne_zero _ hm0)

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
