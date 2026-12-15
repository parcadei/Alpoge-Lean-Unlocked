import Mathlib
set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.C.SubringMatrices
open Matrix Finset
section
variable {M : Type} [CommRing M] {S : Subring M} {u a b : M} {e e' : ℕ}
def TupleClosureAxioms (S : Subring M) (u : M) (e : ℕ) (a : M) : Prop := u ^ e * a ∈ S
theorem TupleClosureAxioms.reindex_bounded_family (h : a ∈ S) : TupleClosureAxioms S u 0 a := by rwa [TupleClosureAxioms, pow_zero, one_mul]
theorem TupleClosureAxioms.differential_elimination_bound (h : TupleClosureAxioms S 1 e a) : a ∈ S := by rwa [TupleClosureAxioms, one_pow, one_mul] at h
theorem TupleClosureAxioms.mul (h : TupleClosureAxioms S u e a) (h' : TupleClosureAxioms S u e' b) : TupleClosureAxioms S u (e + e') (a * b) := by
  rw [TupleClosureAxioms, pow_add, mul_mul_mul_comm]; exact mul_mem h h'
theorem TupleClosureAxioms.mono (hu : u ∈ S) (h : TupleClosureAxioms S u e a) (l : e ≤ e') : TupleClosureAxioms S u e' a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' l
  rw [TupleClosureAxioms, pow_add, mul_assoc]; exact mul_mem (pow_mem hu d) h
theorem TupleClosureAxioms.pol_100 {ι : Type} {s : Finset ι} {f : ι → M} (h : ∀ i ∈ s, TupleClosureAxioms S u e (f i)) : TupleClosureAxioms S u e (∑ i ∈ s, f i) := by
  rw [TupleClosureAxioms, mul_sum]; exact sum_mem h
theorem TupleClosureAxioms.witt_filtration_finset_prod {ι : Type} {s : Finset ι} {f : ι → M} {d : ι → ℕ} (h : ∀ i ∈ s, TupleClosureAxioms S u (d i) (f i)) :
    TupleClosureAxioms S u (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  rw [TupleClosureAxioms, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]; exact prod_mem h
theorem TupleClosureAxioms.pow (h : TupleClosureAxioms S u e a) (n : ℕ) : TupleClosureAxioms S u (e * n) (a ^ n) := by
  rw [TupleClosureAxioms, pow_mul, ← mul_pow]; exact pow_mem h n
theorem TupleClosureAxioms.det {n : ℕ} {A : Matrix (Fin n) (Fin n) M} (h : ∀ i j, TupleClosureAxioms S u e (A i j)) : TupleClosureAxioms S u (n * e) A.det := by
  rw [det_apply']
  refine TupleClosureAxioms.pol_100 fun σ _ => ?_
  simpa using (TupleClosureAxioms.reindex_bounded_family (u := u) (intCast_mem S (Equiv.Perm.sign σ))).mul (TupleClosureAxioms.witt_filtration_finset_prod (s := univ) fun i _ => h (σ i) i)
theorem TupleClosureAxioms.exists_spanning_families_of_power_bound (hu : u ∈ S) {n : ℕ} {A : Matrix (Fin n) (Fin n) M} (h : ∀ i j, TupleClosureAxioms S u e (A i j)) (i j : Fin n) :
    TupleClosureAxioms S u (n * e) (A.adjugate i j) := by
  rw [adjugate_apply]
  refine TupleClosureAxioms.det fun p q => ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    exacts [(TupleClosureAxioms.reindex_bounded_family (one_mem S)).mono hu e.zero_le, (TupleClosureAxioms.reindex_bounded_family (zero_mem S)).mono hu e.zero_le]
  · exact h p q
theorem TupleClosureAxioms.aev_100 {R : Type} [CommRing R] [Algebra R M] (δ : Derivation R M M) (hu : u ∈ S) (hδ : ∀ a ∈ S, δ a ∈ S) (h : TupleClosureAxioms S u e a) :
    TupleClosureAxioms S u (e + 1) (δ a) := by
  have : u ^ (e + 1) * δ a = u * δ (u ^ e * a) - e * δ u * (u ^ e * a) := by
    rcases e with _ | e
    · simp
    · simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]; ring
  rw [TupleClosureAxioms, this]
  exact sub_mem (mul_mem hu (hδ _ h)) (mul_mem (mul_mem (natCast_mem S e) (hδ u hu)) h)
theorem TupleClosureAxioms.local_number_field_estimate {ι κ κ' : Type} [Fintype κ] {A : Matrix ι κ M} {B : Matrix κ κ' M} (h : ∀ i j, TupleClosureAxioms S u e (A i j))
    (h' : ∀ i j, TupleClosureAxioms S u e' (B i j)) (i : ι) (j : κ') : TupleClosureAxioms S u (e + e') ((A * B) i j) := TupleClosureAxioms.pol_100 fun k _ => (h i k).mul (h' k j)
theorem TupleClosureAxioms.gram_form_eq_quadratic_of_sum {ι : Type} [Fintype ι] {x y : ι → M} {A : Matrix ι ι M} (h : ∀ i, TupleClosureAxioms S u e (x i)) (hA : ∀ i j, A i j ∈ S)
    (h' : ∀ i, TupleClosureAxioms S u e' (y i)) : TupleClosureAxioms S u (e + e') (x ⬝ᵥ A *ᵥ y) :=
  TupleClosureAxioms.pol_100 fun i _ => (h i).mul (TupleClosureAxioms.pol_100 fun j _ => by simpa using (TupleClosureAxioms.reindex_bounded_family (hA i j)).mul (h' j))
theorem TupleClosureAxioms.ev {A : Type} [CommRing A] {N d : ℕ} (hu : u ∈ S) (φ : A →+* M) (hφ : ∀ a, φ a ∈ S) {y : Fin N → M}
    (h : ∀ i, TupleClosureAxioms S u e (y i)) (Q : MvPolynomial (Fin N) A) (l : Q.totalDegree ≤ d) : TupleClosureAxioms S u (e * d) (Q.eval₂ φ y) := by
  rw [MvPolynomial.eval₂_eq']
  refine TupleClosureAxioms.pol_100 fun m hm => ((TupleClosureAxioms.reindex_bounded_family (hφ _)).mul (TupleClosureAxioms.witt_filtration_finset_prod (s := univ) fun i _ => (h i).pow (m i))).mono hu ?_
  rw [zero_add, ← mul_sum]
  refine Nat.mul_le_mul_left _ (le_trans ?_ ((MvPolynomial.le_totalDegree hm).trans l))
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
open MvPolynomial in
theorem TupleClosureAxioms.exists_subst_hom_preserving_constant {A : Type} [CommRing A] {N N' d : ℕ} (hu : u ∈ S) (φ : A →+* M) (hφ : ∀ a, φ a ∈ S) {g : Matrix (Fin N) (Fin N') M}
    (h : ∀ i j, TupleClosureAxioms S u e (g i j)) (Q : MvPolynomial (Fin N) A) (l : Q.totalDegree ≤ d) (m : Fin N' →₀ ℕ) :
    TupleClosureAxioms S u (e * d) ((eval₂ (C.comp φ) (g.map C *ᵥ X) Q : MvPolynomial (Fin N') M).coeff m) := by
  have c : ∀ a ∈ S, (C a : MvPolynomial (Fin N') M) ∈ (map S.subtype).range := fun a k => ⟨C ⟨a, k⟩, map_C _ _⟩
  obtain ⟨p, hp⟩ := TupleClosureAxioms.ev (e := e) (c u hu) (C.comp φ) (fun a => c _ (hφ a)) (y := g.map C *ᵥ X) (fun i => TupleClosureAxioms.pol_100 fun j _ => by
    show C u ^ e * (C (g i j) * X j) ∈ _
    rw [← mul_assoc, ← map_pow, ← map_mul]
    exact mul_mem (c _ (h i j)) ⟨X j, map_X _ _⟩) Q l
  rw [TupleClosureAxioms, ← coeff_C_mul, map_pow, ← hp, coeff_map]
  exact (p.coeff m).2
theorem mul_vec_apply_mem_subring {ι κ : Type} [Fintype κ] {A : Matrix ι κ M} {x : κ → M} (h : ∀ i j, A i j ∈ S) (h' : ∀ j, x j ∈ S) (i : ι) :
    (A *ᵥ x) i ∈ S := S.sum_mem fun j _ => S.mul_mem (h i j) (h' j)
theorem quadratic_matrix_entry_mem {n : ℕ} {Z : Matrix (Fin n) (Fin n) M} (h : ∀ i j, Z i j ∈ S) (ha : a ∈ S) (i j : Fin n) : 
    (1 - Z + a • Z ^ 2 : Matrix (Fin n) (Fin n) M) i j ∈ S := by
  rw [sq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply]
  refine S.add_mem (S.sub_mem ?_ (h i j)) (S.mul_mem ha (S.sum_mem fun l _ => S.mul_mem (h i l) (h l j)))
  split_ifs
  exacts [one_mem _, zero_mem _]
theorem lie_submodule_of_normalizer_reduction {n : ℕ} (c : Fin n → Matrix (Fin n) (Fin n) ℤ) {x : Fin n → M} (h : ∀ j, x j ∈ S) (i j : Fin n) :
    (∑ k, x k • (c k).map (Int.cast : ℤ → M)) i j ∈ S := by
  rw [Matrix.sum_apply]
  exact S.sum_mem fun k _ => S.mul_mem (h k) (intCast_mem S (c k i j))
end
theorem inv_mem' {M : Type} [Field M] (S : Subfield M) {n : ℕ} {A : Matrix (Fin n) (Fin n) M} (h : ∀ i j, A i j ∈ S) (i j : Fin n) :
    A⁻¹ i j ∈ S := by
  have p : ∀ i j, TupleClosureAxioms S.toSubring 1 0 (A i j) := fun i j => .reindex_bounded_family (h i j)
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv']
  exact mul_mem (inv_mem (show A.det ∈ S from (TupleClosureAxioms.det p).differential_elimination_bound)) (TupleClosureAxioms.exists_spanning_families_of_power_bound (one_mem _) p i j).differential_elimination_bound

theorem differential_matrix_relation {M R : Type} [CommRing M] [CommRing R] [Algebra R M] {n : ℕ} (δ : Fin n → Derivation R M M) (Z : Fin (n + 1) → M)
    (τ : Fin n → M) (h : ∀ b, Z b.succ = τ b * Z 0) :
    (of fun i => Fin.cons (Z i) fun p => δ p (Z i) : Matrix (Fin (n + 1)) (Fin (n + 1)) M).det =
      Z 0 ^ (n + 1) * (of fun p b => δ p (τ b)).det := by
  rw [det_eq_of_forall_row_eq_smul_add_const (B := of (Fin.cons (Fin.cons (Z 0) fun p => δ p (Z 0))
    fun b => Fin.cons 0 fun p => Z 0 * δ p (τ b))) (Fin.cons 0 τ) 0 rfl fun i j => by
      refine Fin.cases ?_ (fun b => ?_) i
      · simp
      · refine Fin.cases ?_ (fun p => ?_) j <;> simp [h, add_comm],
    det_succ_column_zero, Fin.sum_univ_succ, sum_eq_zero fun p _ => by simp, ← det_transpose (of fun p b => δ p (τ b))]
  have := det_smul (of fun p b => δ p (τ b))ᵀ (Z 0)
  rw [Fintype.card_fin] at this
  rw [pow_succ', mul_assoc (Z 0), ← this]
  simp only [of_apply, Fin.cons_zero, Fin.val_zero, pow_zero, one_mul, add_zero, Fin.succAbove_zero]
  rfl

theorem bounded_generated_family_transfer {K C R X ι : Type} [Field K] [Field C] [Algebra K C] [CommRing R] [Algebra K R] [Fintype ι] (ev : X → R →ₐ[K] C)
    (ind : ∀ s : Set R, LinearIndepOn K id s → LinearIndepOn C (fun f x => ev x f) s) (H : R) (g : ι → R) (c : ι → C)
    (h : ∀ x, ev x H = ∑ i, c i * ev x (g i)) : ∃ q : ι → K, ∑ i, q i • g i = H := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  obtain ⟨s, -, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_linearIndependent K (Set.range g)
  rw [← s2]
  by_contra n
  have exists_bezout_on_zero_locus : H ∉ s := fun k => n (Submodule.subset_span k)
  refine ((linearIndepOn_insert exists_bezout_on_zero_locus).1 (ind _ ((linearIndepOn_id_insert exists_bezout_on_zero_locus).2 ⟨mul_vec_eq_zero_of_det_ne_zero, n⟩))).2 ?_
  have k : ∀ f ∈ Submodule.span K s, (fun x => ev x f) ∈ Submodule.span C ((fun f x => ev x f) '' s) := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem f k => exact Submodule.subset_span ⟨f, k, rfl⟩
    | zero => simp only [map_zero]; exact zero_mem _
    | add a b _ _ p q => simp only [map_add]; exact add_mem p q
    | smul r a _ p => simp only [map_smul, Algebra.smul_def r (ev _ a)]; exact Submodule.smul_mem _ (algebraMap K C r) p
  rw [show (fun x => ev x H) = ∑ i, c i • fun x => ev x (g i) from funext fun x => by simp [h]]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (k _ (s2 ▸ Submodule.subset_span ⟨i, rfl⟩))

theorem exists_uniform_lattice_bound_1 {R n : ℕ} (b : 65536 ≤ R) (l : n ≤ R) : (6 * n + 8) * R ≤ (ack 6)^[9] R ∧ 6 * n + 8 + (6 * n + 8) ≤ (ack 6)^[9] R := by
  have s : ∀ x, x ^ 2 ≤ ack 6 x := fun x =>
    (Nat.pow_le_pow_left ((lt_ack_right 3 x).le.trans (Nat.le_succ _)) 2).trans (ack_add_one_sq_lt_ack_add_three 3 x)
  have t : (R ^ 2) ^ 2 ≤ (ack 6)^[9] R := (((Nat.pow_le_pow_left (s R) 2).trans (s _)).trans_eq
    (show _ = (ack 6)^[2] R from rfl)).trans (Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) (by norm_num) R)
  have q : (6 * n + 8) * R ≤ (R ^ 2) ^ 2 := by
    rw [sq (R ^ 2)]; exact Nat.mul_le_mul (by nlinarith) (by nlinarith)
  exact ⟨q.trans t, le_trans (by nlinarith) (q.trans t)⟩
end PolynomialMethods.C.SubringMatrices
