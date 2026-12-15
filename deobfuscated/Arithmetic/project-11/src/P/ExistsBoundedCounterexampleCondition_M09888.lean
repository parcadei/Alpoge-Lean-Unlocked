import P.Value_M39105

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

section Degrees
variable {F : Type} [Field F]

private def complex_polynomial_ideal_degree_condition (x : OrthogonalTripotentDecomposition F) (d : ℤ) : Prop := ∀ m ∈ x.support, ((m.sum fun _ e => e : ℕ) : ℤ) ≤ d

private lemma ideal_degree_zero (d : ℤ) : complex_polynomial_ideal_degree_condition (0 : OrthogonalTripotentDecomposition F) d := by simp [complex_polynomial_ideal_degree_condition]

private lemma complex_polynomial_ideal_degree_condition.mono {x : OrthogonalTripotentDecomposition F} {d e : ℤ} (h : complex_polynomial_ideal_degree_condition x d) (hde : d ≤ e) : complex_polynomial_ideal_degree_condition x e :=
  fun m hm => (h m hm).trans hde

private lemma complex_polynomial_ideal_degree_condition.add {x y : OrthogonalTripotentDecomposition F} {d : ℤ} (hx : complex_polynomial_ideal_degree_condition x d) (hy : complex_polynomial_ideal_degree_condition y d) : complex_polynomial_ideal_degree_condition (x + y) d :=
  fun m hm => (Finset.mem_union.1 (MvPolynomial.support_add hm)).elim (hx m) (hy m)

private lemma complex_polynomial_ideal_degree_condition.exi_106 {x : OrthogonalTripotentDecomposition F} {d : ℤ} (hx : complex_polynomial_ideal_degree_condition x d) : complex_polynomial_ideal_degree_condition (-x) d := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hx m hm

private lemma ideal_degree_condition_sum {ι : Type*} (s : Finset ι) (f : ι → OrthogonalTripotentDecomposition F) {d : ℤ}
    (h : ∀ k ∈ s, complex_polynomial_ideal_degree_condition (f k) d) :
    complex_polynomial_ideal_degree_condition (∑ k ∈ s, f k) d :=
  Finset.sum_induction f (fun x => complex_polynomial_ideal_degree_condition x d) (fun _ _ hx hy => hx.add hy) (ideal_degree_zero d) h

private lemma complex_polynomial_ideal_degree_condition.mul {x y : OrthogonalTripotentDecomposition F} {d e : ℤ} (hx : complex_polynomial_ideal_degree_condition x d) (hy : complex_polynomial_ideal_degree_condition y e) :
    complex_polynomial_ideal_degree_condition (x * y) (d + e) := by
  classical
  intro m hm
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul x y hm)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [Nat.cast_add]
  exact add_le_add (hx p hp) (hy q hq)

private lemma ideal_degree_condition_one : complex_polynomial_ideal_degree_condition (1 : OrthogonalTripotentDecomposition F) 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

private lemma ideal_degree_prod {ι : Type*} (s : Finset ι) (f : ι → OrthogonalTripotentDecomposition F) (d : ι → ℤ)
    (h : ∀ k ∈ s, complex_polynomial_ideal_degree_condition (f k) (d k)) : complex_polynomial_ideal_degree_condition (∏ k ∈ s, f k) (∑ k ∈ s, d k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ideal_degree_condition_one
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma degree_condition_of_homogeneous_1 {x : OrthogonalTripotentDecomposition F} {n : ℕ} (h : x.IsHomogeneous n) : complex_polynomial_ideal_degree_condition x n := by
  intro m hm
  have := h (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.weight_apply] at this
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
  exact_mod_cast this.le

private lemma total_degree_le_of_ideal_degree {x : OrthogonalTripotentDecomposition F} {n : ℕ} (h : complex_polynomial_ideal_degree_condition x n) : x.totalDegree ≤ n :=
  Finset.sup_le fun m hm => by exact_mod_cast h m hm

end Degrees

section h_arg_6051
variable {F : Type} [Field F] {n : ℕ}

private lemma ideal_degree_const (c : F) : complex_polynomial_ideal_degree_condition (MvPolynomial.C c : OrthogonalTripotentDecomposition F) 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

private def matrix_weight_condition_3 (a : ℕ) (w : ℤ) (E : Matrix (Fin n) (Fin n) (OrthogonalTripotentDecomposition F)) : Prop :=
  ∀ i j : Fin n, complex_polynomial_ideal_degree_condition (E i j) (w + a * (j : ℕ) - a * (i : ℕ))

private lemma matrix_weight_one (a : ℕ) : matrix_weight_condition_3 a 0 (1 : Matrix (Fin n) (Fin n) (OrthogonalTripotentDecomposition F)) := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs with h
  · subst h; exact ideal_degree_condition_one.mono (le_of_eq (by ring))
  · exact ideal_degree_zero _

private lemma matrix_weight_condition_3.mul {a : ℕ} {w v : ℤ} {E E' : Matrix (Fin n) (Fin n) (OrthogonalTripotentDecomposition F)} (hE : matrix_weight_condition_3 a w E)
    (hle_121 : matrix_weight_condition_3 a v E') : matrix_weight_condition_3 a (w + v) (E * E') := by
  intro i j
  rw [Matrix.mul_apply]
  exact ideal_degree_condition_sum _ _ fun k _ => ((hE i k).mul (hle_121 k j)).mono (le_of_eq (by ring))

private lemma matrix_weight_condition_3.pow {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (OrthogonalTripotentDecomposition F)} (hE : matrix_weight_condition_3 a w E)
    (k : ℕ) :
    matrix_weight_condition_3 a (k * w) (E ^ k) := by
  induction k with
  | zero => simpa using matrix_weight_one (F := F) (n := n) a
  | succ k ih =>
    rw [pow_succ]
    have := ih.mul hE
    convert this using 2
    push_cast; ring

private lemma matrix_weight_condition_3.smul {a : ℕ} {w v : ℤ} {c : OrthogonalTripotentDecomposition F} {E : Matrix (Fin n) (Fin n) (OrthogonalTripotentDecomposition F)}
    (hc : complex_polynomial_ideal_degree_condition c v)
    (hE : matrix_weight_condition_3 a w E) : matrix_weight_condition_3 a (v + w) (c • E) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact (hc.mul (hE i j)).mono (le_of_eq (by ring))

private lemma matrix_weight_sum_1 {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) (OrthogonalTripotentDecomposition F))
    {a : ℕ} {w : ℤ}
    (h : ∀ k ∈ s, matrix_weight_condition_3 a w (f k)) : matrix_weight_condition_3 a w (∑ k ∈ s, f k) := by
  intro i j
  rw [Matrix.sum_apply]
  exact ideal_degree_condition_sum _ _ fun k hk => h k hk i j

private lemma matrix_weight_aeval {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (OrthogonalTripotentDecomposition F)} (hE : matrix_weight_condition_3 a a E)
    (H : (OrthogonalTripotentDecomposition F)[X])
    (hH : ∀ k, complex_polynomial_ideal_degree_condition (H.coeff k) (w - a * k)) : matrix_weight_condition_3 a w (aeval E H) := by
  rw [aeval_eq_sum_range]
  refine matrix_weight_sum_1 _ _ fun k _ => ?_
  have := matrix_weight_condition_3.smul (hH k) (hE.pow k)
  convert this using 1
  ring

private lemma ideal_degree_det {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (OrthogonalTripotentDecomposition F)} (hE : matrix_weight_condition_3 a w E) :
    complex_polynomial_ideal_degree_condition E.det (n * w) := by
  rw [Matrix.det_apply]
  refine ideal_degree_condition_sum _ _ fun σ _ => ?_
  have height_bound_prod : complex_polynomial_ideal_degree_condition (∏ i, E (σ i) i) (n * w) := by
    have := ideal_degree_prod Finset.univ (fun i => E (σ i) i)
      (fun i => w + a * ((i : Fin n) : ℕ) - a * ((σ i : Fin n) : ℕ)) fun i _ => hE (σ i) i
    convert this using 1
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i : Fin n => (a : ℤ) * ((i : Fin n) : ℕ))]
    simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact height_bound_prod.exi_106

private def polynomial_degree_matrix {R : Type*} [CommRing R] (G : R[X]) :
    Matrix (Fin G.natDegree) (Fin G.natDegree) R :=
  Matrix.of fun i j => (X ^ ((j : ℕ) + 1) %ₘ G).coeff i

private lemma left_mul_matrix_root_eq_companion {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.root G) =
        polynomial_degree_matrix G := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
      ← pow_succ',
    ← AdjoinRoot.mk_X, ← map_pow]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans
      (by rw [AdjoinRoot.modByMonicHom_mk]; rfl)

private lemma norm_adjoin_root_eq_det_aeval {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic) (H : R[X]) :
    Algebra.norm R (AdjoinRoot.mk G H) = (aeval (polynomial_degree_matrix G) H).det := by
  rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG).basis, ← AdjoinRoot.aeval_eq,
      ← aeval_algHom_apply,
    left_mul_matrix_root_eq_companion hG]
  rfl

end h_arg_6051

section Resultant
variable {F : Type} [Field F]

private lemma pow_nat_degree_mod_by_monic {R : Type*} [CommRing R] [Nontrivial R] {G : R[X]}
    (hG : G.Monic) :
    X ^ G.natDegree %ₘ G = X ^ G.natDegree - G := by
  have hX : (X ^ G.natDegree : R[X]).degree = G.degree := by
    rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]
  have hlt := degree_sub_lt_left hX (monic_X_pow _).ne_zero
      (by rw [leadingCoeff_X_pow, hG.leadingCoeff])
  rw [hX] at hlt
  calc X ^ G.natDegree %ₘ G = (X ^ G.natDegree - G) %ₘ G := by
        rw [sub_modByMonic, modByMonic_self hG, sub_zero]
    _ = X ^ G.natDegree - G := (modByMonic_eq_self_iff hG).2 hlt

private lemma companion_matrix_weight_condition {G : (OrthogonalTripotentDecomposition F)[X]} {a : ℕ} (hG : G.Monic)
    (hom : ∀ k ≤ G.natDegree, (G.coeff k).IsHomogeneous (a * (G.natDegree - k))) :
        matrix_weight_condition_3 a a (polynomial_degree_matrix G) := by
  intro i j
  simp only [polynomial_degree_matrix, Matrix.of_apply]
  have hi := i.isLt
  have hj := j.isLt
  rcases Nat.lt_or_ge ((j : ℕ) + 1) G.natDegree with h | h
  · rw [(modByMonic_eq_self_iff hG).2
        (by rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]; exact_mod_cast h),
      coeff_X_pow]
    split_ifs with hij
    · have e : (((i : ℕ) : ℤ)) = ((j : ℕ) : ℤ) + 1 := by exact_mod_cast hij
      exact ideal_degree_condition_one.mono (le_of_eq (by rw [e]; ring))
    · exact ideal_degree_zero _
  · have h_le_4657 : (j : ℕ) + 1 = G.natDegree := by omega
    rw [h_le_4657, pow_nat_degree_mod_by_monic hG, coeff_sub,             coeff_X_pow, ite_eq_right (Nat.ne_of_lt hi),
        zero_sub]
    refine (degree_condition_of_homogeneous_1 (hom i hi.le)).exi_106.mono     (le_of_eq ?_)
    have e1 : (((G.natDegree - (i : ℕ) : ℕ)) : ℤ)   = (G.natDegree : ℤ) - (i : ℕ) := by omega
    have e2 : (G.natDegree : ℤ) = ((j : ℕ) : ℤ)     + 1 := by exact_mod_cast h_le_4657.symm
    rw [Nat.cast_mul, e1, e2]
    ring

private lemma resultant_derivative_degree_le {G : (OrthogonalTripotentDecomposition F)[X]} {a : ℕ} (hG : G.Monic)
    (hom : ∀ k ≤ G.natDegree, (G.coeff k).IsHomogeneous (a * (G.natDegree - k))) :
    (exists_residue_specialization G (derivative G)).totalDegree ≤ G.natDegree * (a * (G.natDegree - 1)) := by
  have hD : ∀ k : ℕ, complex_polynomial_ideal_degree_condition ((derivative G).coeff k)
      (((a * (G.natDegree - 1) : ℕ) : ℤ) - a * k) := by
    intro k
    rw [coeff_derivative]
    rcases Nat.lt_or_ge k G.natDegree with hk | hk
    · have hc : ((k : OrthogonalTripotentDecomposition F) + 1) = MvPolynomial.C ((k : F) + 1) := by simp
      rw [hc]
      refine ((degree_condition_of_homogeneous_1 (hom (k + 1) hk)).mul (ideal_degree_const _)).mono              (le_of_eq ?_)
      have e1 : (((G.natDegree - (k + 1) : ℕ)) : ℤ) = (G.natDegree : ℤ)     - k - 1 := by omega
      have e2 : (((G.natDegree - 1 : ℕ)) : ℤ) = (G.natDegree : ℤ) - 1 :=    by omega
      rw [Nat.cast_mul, Nat.cast_mul, e1, e2]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < k + 1), zero_mul]
      exact ideal_degree_zero _
  have := ideal_degree_det (matrix_weight_aeval (companion_matrix_weight_condition hG hom) _ hD)
  rw [exists_residue_specialization, norm_adjoin_root_eq_det_aeval hG]
  exact total_degree_le_of_ideal_degree (by rw [Nat.cast_mul]; exact this)

private lemma map_norm_adjoin_root {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S)
    {G : R[X]}
    (hG : G.Monic) (H : R[X]) :
    φ (Algebra.norm R (AdjoinRoot.mk G H)) = Algebra.norm S
        (AdjoinRoot.mk (G.map φ) (H.map φ)) := by
  rw [norm_adjoin_root_eq_det_aeval hG, norm_adjoin_root_eq_det_aeval (hG.map φ), RingHom.map_det]
  have exists_weighted_homogeneous_monic_relation : (G.map φ).natDegree = G.natDegree := hG.natDegree_map φ
  let e : Fin (G.map φ).natDegree ≃ Fin G.natDegree := finCongr exists_weighted_homogeneous_monic_relation
  have commute_adjoin_of_commute_pow : φ.mapMatrix (polynomial_degree_matrix G) = Matrix.reindex e e (polynomial_degree_matrix (G.map φ)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, polynomial_degree_matrix,
      Matrix.of_apply]
    rw [← coeff_map, map_modByMonic φ hG, Polynomial.map_pow, map_X]
    rfl
  have is_unit_of_matrix_base_change : ∀ M : Matrix (Fin G.natDegree) (Fin G.natDegree) R,
      φ.mapMatrix (aeval M H) = aeval (φ.mapMatrix M) (H.map φ) := by
    intro M
    rw [aeval_eq_sum_range, aeval_eq_sum_range' (n := H.natDegree + 1)
      (Nat.lt_succ_of_le (natDegree_map_le))]
    simp only [map_sum, coeff_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow]
    ext i j
    simp [Matrix.smul_apply]
  rw [is_unit_of_matrix_base_change, commute_adjoin_of_commute_pow, ← Matrix.coe_reindexAlgEquiv S S e, aeval_algHom_apply, Matrix.coe_reindexAlgEquiv,
    Matrix.det_reindex_self]

end Resultant

section FixedPairDecomposition
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra Alg_100 Ω]

private lemma deriv_eval_eq_eval_pderiv (C : FixedPairDecomposition Ω) (i : K →+* Alg_100) (P : OrthogonalTripotentDecomposition K) :
    C.d (MvPolynomial.eval₂Hom ((algebraMap Alg_100 Ω).comp i) ![1, C.t] P) =
      MvPolynomial.eval₂Hom ((algebraMap Alg_100 Ω).comp i) ![1, C.t] (MvPolynomial.pderiv 1 P) := by
  set ψ := MvPolynomial.eval₂Hom ((algebraMap Alg_100 Ω).comp i) ![1, C.t]
  induction P using MvPolynomial.induction_on with
  | C a => simp [ψ]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have hX : C.d (ψ (MvPolynomial.X n)) = ψ (MvPolynomial.pderiv 1 (MvPolynomial.X n)) := by
      fin_cases n <;> simp [ψ, MvPolynomial.pderiv_X, C.degree_eq_one]
    rw [map_mul, Derivation.leibniz, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul,
      map_add, map_mul, map_mul, hX]

private lemma fixed_pair_eval (C : FixedPairDecomposition Ω) (i : K →+* Alg_100) (s : Ω) (P : (OrthogonalTripotentDecomposition K)[X]) :
    C.d (P.eval₂ (MvPolynomial.eval₂Hom ((algebraMap Alg_100 Ω).comp i) ![1, C.t]) s) =
      (exists_monic_division_degree_bound 1 P).eval₂ (MvPolynomial.eval₂Hom ((algebraMap Alg_100 Ω).comp i) ![1, C.t]) s +
        (derivative P).eval₂ (MvPolynomial.eval₂Hom ((algebraMap Alg_100 Ω).comp i) ![1, C.t])
            s * C.d s := by
  set ψ := MvPolynomial.eval₂Hom ((algebraMap Alg_100 Ω).comp i) ![1, C.t]
  have e1 : P.eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * s ^ j := eval₂_eq_sum
  have e2 : (exists_monic_division_degree_bound 1 P).eval₂ ψ s = ∑ j ∈ P.support,
      ψ (MvPolynomial.pderiv 1 (P.coeff j)) * s ^ j := by
    simp only [exists_monic_division_degree_bound, eval₂_finsetSum, eval₂_monomial]
  have spe_100 : (derivative P).eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * j * s ^ (j - 1) := by
    rw [derivative_apply, Polynomial.sum_def, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_natCast, eval₂_natCast]
  rw [e1, e2, spe_100, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, deriv_eval_eq_eval_pderiv]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

private lemma nat_degree_specialization_le_total_degree (i : K →+* Alg_100) (P : OrthogonalTripotentDecomposition K) :
    (MvPolynomial.eval₂Hom (Polynomial.C.comp i) ![1, X] P).natDegree ≤ P.totalDegree := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, RingHom.coe_comp,
      Function.comp_apply]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans ?_)
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  omega

end FixedPairDecomposition

theorem prime_ideal_approximation : power_monomial_condition := by
  intro K _ _ i Ω _ _ C s a l G ha h2 hF polynomial_criterion_of_level_bounds hs hR
  have : FiniteDimensional Alg_100⟮C.t⟯ Ω := C.finite
  let h_loc_9112 : OrthogonalTripotentDecomposition K →+* Alg_100⟮C.t⟯ :=
    MvPolynomial.eval₂Hom ((algebraMap Alg_100 Alg_100⟮C.t⟯).comp i) ![1, AdjoinSimple.gen Alg_100 C.t]
  set ψ : OrthogonalTripotentDecomposition K →+* Ω := MvPolynomial.eval₂Hom ((algebraMap Alg_100 Ω).comp i) ![1, C.t] with h_loc_18013
  have hψ : (algebraMap Alg_100⟮C.t⟯ Ω).comp h_loc_9112 = ψ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
    · simp [h_loc_9112, ψ]
    · fin_cases n <;> simp [h_loc_9112, ψ]
  have exi_115 : ∀ P : (OrthogonalTripotentDecomposition K)[X], aeval s (P.map h_loc_9112) = P.eval₂ ψ s := fun P => by
    rw [aeval_def, eval₂_map, hψ]
  have htop : Alg_100⟮C.t⟯⟮s⟯ = ⊤ :=
    restrictScalars_eq_top_iff.1 (by rw [adjoin_adjoin_left, Set.singleton_union]; exact polynomial_criterion_of_level_bounds)
  have hsi : IsIntegral Alg_100⟮C.t⟯ s := .of_finite _ s
  have stable_subspace_of_commuting_span : G.map h_loc_9112 = minpoly Alg_100⟮C.t⟯ s := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsi) (hF.monic.map h_loc_9112)
      (minpoly.dvd _ s (by rw [exi_115]; exact hs)) ?_
    have := IntermediateField.adjoin.finrank hsi
    rw [htop, IntermediateField.finrank_top'] at this
    rw [hF.monic.natDegree_map, hF.deg, ← this]
    rfl
  have hnorm : ∀ p : Alg_100⟮C.t⟯[X], Algebra.norm Alg_100⟮C.t⟯ (AdjoinRoot.mk (minpoly Alg_100⟮C.t⟯ s) p) =
      Algebra.norm Alg_100⟮C.t⟯ (aeval s p) := by
    intro p
    let e : AdjoinRoot (minpoly Alg_100⟮C.t⟯ s) ≃ₐ[Alg_100⟮C.t⟯] Ω :=
      (adjoinRootEquivAdjoin _ hsi).trans ((equivOfEq htop).trans topEquiv)
    have he : e (AdjoinRoot.mk _ p) = aeval s p := by
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
      congr 1
      simp [e, adjoinRootEquivAdjoin_apply_root]
    rw [← he, Algebra.norm_eq_of_algEquiv]
  have hres : ∀ H : (OrthogonalTripotentDecomposition K)[X], h_loc_9112 (exists_residue_specialization G H) = Algebra.norm Alg_100⟮C.t⟯ (H.eval₂ ψ s) := by
    intro H
    rw [exists_residue_specialization, map_norm_adjoin_root h_loc_9112 hF.monic, stable_subspace_of_commuting_span, hnorm, exi_115]
  have hd := fixed_pair_eval C i s G
  rw [← h_loc_18013, hs, map_zero] at hd
  have hf : (specialize_bivariate_coeffs_2 G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))).eval₂ ψ s =
      (derivative G).eval₂ ψ s * ((l : Ω) + C.d s) := by
    simp only [specialize_bivariate_coeffs_2, eval₂_add, eval₂_mul, eval₂_C, map_mul, map_pow, map_zero, map_neg, map_one,
        zero_mul,
      zero_add]
    have h1 : ψ (MvPolynomial.X 0) = 1 := by simp [h_loc_18013]
    have hl : ψ (MvPolynomial.C (l : K)) = l := by simp [h_loc_18013]
    rw [eval₂_neg, eval₂_one, eval₂_pow, eval₂_C, h1, one_pow, hl]
    linear_combination hd
  have hG' : (derivative G).eval₂ ψ s ≠ 0 := by
    rw [← exi_115, ← derivative_map, stable_subspace_of_commuting_span]
    exact (Algebra.IsSeparable.isSeparable _ s).aeval_derivative_ne_zero (minpoly.aeval _ s)
  set ν := Algebra.norm Alg_100⟮C.t⟯ ((l : Ω) + C.d s) with hν
  have hΔ : h_loc_9112 (exists_residue_specialization G (derivative G)) ≠ 0 := by
    rw [hres]
    exact Algebra.norm_ne_zero_iff.2 hG'
  have hΦ : h_loc_9112 (exists_residue_specialization G (specialize_bivariate_coeffs_2 G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1)))) =
      h_loc_9112 (exists_residue_specialization G (derivative G)) * ν := by
    rw [hres, hres, hf, map_mul]
  let ρ : OrthogonalTripotentDecomposition K →+* Alg_100[X] := MvPolynomial.eval₂Hom (Polynomial.C.comp i) ![1, X]
  have hρ : ∀ P, ((h_loc_9112 P : Alg_100⟮C.t⟯) : Ω) = aeval C.t (ρ P) := by
    have : (algebraMap Alg_100⟮C.t⟯ Ω).comp h_loc_9112 = (aeval C.t).toRingHom.comp ρ := by
      rw [hψ]
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
      · simp [ψ, ρ]
      · fin_cases n <;> simp [ψ, ρ]
    exact fun P => congrArg (fun f => f P) this
  refine ⟨ha, h2, hF, ?_, ?_, ?_⟩
  · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (l : K)).mul
        (MvPolynomial.isHomogeneous_X_pow 0 (a - 1))
  · let _ : Algebra K Alg_100 := i.toAlgebra
    let j : AlgebraicClosure K →ₐ[K] Alg_100 := IsAlgClosed.lift
    let h_loc_24724 : OrthogonalTripotentDecomposition (AlgebraicClosure K) →+* Alg_100⟮C.t⟯ :=
      MvPolynomial.eval₂Hom ((algebraMap Alg_100 Alg_100⟮C.t⟯).comp j.toRingHom) ![1, AdjoinSimple.gen Alg_100 C.t]
    have hcomp : h_loc_24724.comp (MvPolynomial.map (algebraMap K (AlgebraicClosure K))) = h_loc_9112 := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
      · simp only [h_loc_24724, h_loc_9112, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
        rfl
      · simp [h_loc_24724, h_loc_9112]
    have h_loc_1919 : (G.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))).Monic :=
        hF.monic.map _
    have hirr : Irreducible (G.map h_loc_9112) := stable_subspace_of_commuting_span ▸ minpoly.irreducible hsi
    have key : ∀ P : (OrthogonalTripotentDecomposition (AlgebraicClosure K))[X], IsUnit P.leadingCoeff → IsUnit (P.map h_loc_24724) →
        IsUnit P := by
      intro P hu h_loc_24055
      have h0 : h_loc_24724 P.leadingCoeff ≠ 0 := (hu.map h_loc_24724).ne_zero
      have hP := natDegree_eq_zero_of_isUnit h_loc_24055
      rw [natDegree_map_of_leadingCoeff_ne_zero _ h0] at hP
      have hc : P.coeff 0 = P.leadingCoeff := by rw [leadingCoeff, hP]
      rw [eq_C_of_natDegree_eq_zero hP, hc]
      exact isUnit_C.2 hu
    refine irreducible_iff.2 ⟨fun hu => ?_, fun P Q hPQ => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hu
      rw [hF.monic.natDegree_map, hF.deg] at this
      omega
    · have hlc : P.leadingCoeff * Q.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hPQ, h_loc_1919.leadingCoeff]
      have is_unit_of_matrix_base_change : G.map h_loc_9112 = P.map h_loc_24724 * Q.map h_loc_24724 := by
        rw [← Polynomial.map_mul, ← hPQ, Polynomial.map_map, hcomp]
      rcases hirr.isUnit_or_isUnit is_unit_of_matrix_base_change with h | h
      · exact Or.inl (key P (isUnit_iff_exists_inv.2 ⟨_, hlc⟩) h)
      · exact Or.inr (key Q (isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans hlc⟩) h)
  · intro h h_loc_16728 h_arg_12889
    obtain ⟨k, hk⟩ := h_loc_16728
    obtain ⟨m, hm⟩ := h_arg_12889
    have h_loc_21985 := hΔ
    rw [hk, map_mul] at h_loc_21985
    have log_height_linear_family : h_loc_9112 h ≠ 0 := left_ne_zero_of_mul h_loc_21985
    have matrix_comparison_of_local_data : h_loc_9112 k ≠ 0 := right_ne_zero_of_mul h_loc_21985
    have uniform_intermediate_valuation_condition_1 : h_loc_9112 m = h_loc_9112 k * ν := by
      have := hΦ
      rw [hk, hm, map_mul, map_mul, mul_assoc] at this
      exact mul_left_cancel₀ log_height_linear_family this
    have hB : ρ k ≠ 0 := by
      intro h0
      apply matrix_comparison_of_local_data
      have := hρ k
      rw [h0, map_zero] at this
      exact_mod_cast this
    have h_loc_7281 := hR (ρ m) (ρ k) hB (by rw [← hρ, ← hρ, uniform_intermediate_valuation_condition_1]; push_cast; ring)
    have exists_weighted_homogeneous_monic_relation : (ρ k).natDegree ≤ k.totalDegree := nat_degree_specialization_le_total_degree i k
    have hom : ∀ j ≤ G.natDegree, (G.coeff j).IsHomogeneous (a * (G.natDegree - j)) := by
      intro j hj
      rw [hF.deg] at hj ⊢
      exact hF.hom j hj
    have h_le_3987 := resultant_derivative_degree_le hF.monic hom
    rw [hk, MvPolynomial.totalDegree_mul_of_isDomain (fun h0 => log_height_linear_family (by rw [h0, map_zero]))
      (fun h0 => matrix_comparison_of_local_data (by rw [h0, map_zero])), hF.deg] at h_le_3987
    have e : C.residue_degree_eq_finrank_of_surjective * (a * (C.residue_degree_eq_finrank_of_surjective - 1)) = a * C.residue_degree_eq_finrank_of_surjective * (C.residue_degree_eq_finrank_of_surjective - 1) := by ring
    omega

end ExplicitBounds_1.NumberFieldPlaces_1
