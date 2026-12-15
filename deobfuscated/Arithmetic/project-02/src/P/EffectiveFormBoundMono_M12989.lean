module
public import P.InvariantSiegelFamily_M34407

public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

section Bounded
variable {σ : Type}

private def iterated_polynomial_size (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem polynomial_size_eq_sum_of_support_subset {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) :
    iterated_polynomial_size P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.1 ha, Int.natAbs_zero]

private theorem nested_polynomial_size_add_le (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset (support_add (p := P) (q := Q)),
    polynomial_size_eq_sum_of_support_subset (Finset.subset_union_left (s₂ := Q.support)),
    polynomial_size_eq_sum_of_support_subset (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem polynomial_size_monomial_le (m : σ →₀ ℕ) (c : ℤ) : iterated_polynomial_size (monomial m c) = c.natAbs := by
  classical
  unfold iterated_polynomial_size
  rw [support_monomial]
  split_ifs with h <;> simp [h, coeff_monomial]

private theorem polynomial_size_sum_le_1 {β : Type} (s : Finset β) (f : β → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∑ j ∈ s, f j) ≤ ∑ j ∈ s, iterated_polynomial_size (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterated_polynomial_size]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nested_polynomial_size_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem nested_polynomial_size_mul_le (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P * Q) ≤ iterated_polynomial_size P * iterated_polynomial_size Q := by
  calc iterated_polynomial_size (P * Q)
      = iterated_polynomial_size (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (polynomial_size_sum_le_1 _ _).trans <| Finset.sum_le_sum fun a _ => (polynomial_size_sum_le_1 _ _).trans
          (Finset.sum_le_sum fun b _ => (polynomial_size_monomial_le _ _).le)
    _ = iterated_polynomial_size P * iterated_polynomial_size Q := by
        simp only [iterated_polynomial_size, Finset.sum_mul_sum, Int.natAbs_mul]

private theorem bounded_of_variable_or_constant (a : ℕ) : Bounded_1 a (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, C_apply]
  exact (polynomial_size_monomial_le 0 1).trans_le Nat.one_le_two_pow

private theorem effective_form_bound_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem mv_polynomial_mul_bounded_add {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 a P)
    (hQ : Bounded_1 b Q) :
    Bounded_1 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (nested_polynomial_size_mul_le P Q).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add 2 a b).symm)⟩

private theorem bounded_finset_prod {β : Type} {a : ℕ} (s : Finset β) (f : β → MvPolynomial σ ℤ)
    (h : ∀ j ∈ s, Bounded_1 a (f j)) : Bounded_1 (s.card * a) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_of_variable_or_constant (σ := σ) 0
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, Nat.succ_mul, add_comm]
    exact mv_polynomial_mul_bounded_add (h b (Finset.mem_insert_self b s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem bounded_sum_of_card_le_pow_two {β : Type} {a : ℕ} (s : Finset β) (f : β → MvPolynomial σ ℤ)
    (h : ∀ j ∈ s, Bounded_1 a (f j)) : Bounded_1 (a + s.card) (∑ j ∈ s, f j) := by
  refine ⟨(totalDegree_finsetSum s f).trans (Finset.sup_le fun j hj => (h j hj).1.trans
    (Nat.le_add_right a _)), (polynomial_size_sum_le_1 s f).trans ?_⟩
  calc ∑ j ∈ s, iterated_polynomial_size (f j) ≤ s.card * 2 ^ a :=
        Finset.sum_le_card_nsmul _ _ _ fun j hj => (h j hj).2
    _ ≤ 2 ^ s.card * 2 ^ a := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
    _ = 2 ^ (a + s.card) := by rw [pow_add, mul_comm]

private theorem bounded_rename_of_le {τ : Type} {a : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (hP : Bounded_1 a P) : Bounded_1 a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private theorem bounded_var_pow {a : ℕ} (i : σ) {k : ℕ} (hk : k ≤ a) :
    Bounded_1 a (X i ^ k : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow]; exact hk, ?_⟩
  rw [X_pow_eq_monomial]
  exact (polynomial_size_monomial_le _ _).trans_le (Nat.one_le_two_pow)


end Bounded

section indexed_field_extension_principle

private theorem exists_finite_transcendence_basis_6 {K ι : Type} [Field K] [CharZero K] [Finite ι] (w : ι → K) :
    ∃ s : Finset ι, AlgebraicIndependent ℚ (fun i : s => w i) ∧
      ∀ l, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : s => w i)) (w l) := by
  classical
  have := Fintype.ofFinite ι
  let T : Finset (Finset ι) := Finset.univ.filter fun s : Finset ι => AlgebraicIndepOn ℚ w ↑s
  have hT : ∀ s : Finset ι, s ∈ T ↔ AlgebraicIndepOn ℚ w ↑s := by simp [T]
  have h0 : (∅ : Finset ι) ∈ T := by
    rw [hT]
    simpa [AlgebraicIndepOn] using (algebraicIndependent_empty_iff ℚ K).2 (algebraMap ℚ K).injective
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image T Finset.card ⟨∅, h0⟩
  have hs' : AlgebraicIndepOn ℚ w (s : Set ι) := (hT s).1 hs
  refine ⟨s, hs', fun l => ?_⟩
  by_contra h
  by_cases hl : l ∈ s
  · exact h (isAlgebraic_algebraMap (⟨w l, Algebra.subset_adjoin ⟨⟨l, hl⟩, rfl⟩⟩ :
      Algebra.adjoin ℚ (Set.range fun i : s => w i)))
  · have hi : AlgebraicIndepOn ℚ w (insert l (s : Set ι)) :=
      hs'.insert (by rwa [Set.image_eq_range])
    have := hmax (insert l s) ((hT _).2 (by simpa using hi))
    rw [Finset.card_insert_of_notMem hl] at this
    omega

private theorem integral_and_minpoly_bound_of_relation {K σ : Type} [Field K] [CharZero K] {v : σ → K}
    (wed_100 : AlgebraicIndependent ℚ v) {a : K} {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0)
    (ha : aeval (fun o : Option σ => o.elim a v) H = 0) :
    IsIntegral (gen v) a ∧ (minpoly (gen v) a).natDegree ≤ H.totalDegree := by
  let φ : MvPolynomial σ ℤ →+* gen v :=
    (aeval (R := ℤ) fun i =>
      (⟨v i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩ : gen v)).toRingHom
  have com_102 : ∀ p, ((φ p : gen v) : K) = aeval v p := by
    intro p
    induction p using MvPolynomial.induction_on <;> simp_all [φ]
  have hφ : Function.Injective φ := by
    intro p q hpq
    have int_109 : AlgebraicIndependent ℤ v := wed_100.restrictScalars (algebraMap ℤ ℚ).injective_int
    apply int_109
    simpa [com_102] using congrArg Subtype.val hpq
  set p := (optionEquivLeft ℤ σ H).map φ
  have hp0 : p ≠ 0 :=
    (Polynomial.map_ne_zero_iff hφ).2 ((optionEquivLeft ℤ σ).injective.ne (by simpa using hH))
  have hpa : Polynomial.aeval a p = 0 := by
    rw [← ha]
    clear ha hp0 hH
    induction H using MvPolynomial.induction_on with
    | C r => simp [p]
    | add P Q hP hQ => simp_all [p]
    | mul_X P o hP => cases o <;> simp_all [p, optionEquivLeft_X_none, optionEquivLeft_X_some]
  refine ⟨IsAlgebraic.isIntegral (show IsAlgebraic (gen v) a from ⟨p, hp0, hpa⟩), ?_⟩
  calc (minpoly (gen v) a).natDegree ≤ p.natDegree :=
        Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hp0 hpa)
    _ ≤ (optionEquivLeft ℤ σ H).natDegree := Polynomial.natDegree_map_le
    _ ≤ H.totalDegree := by rw [natDegree_optionEquivLeft]; exact degreeOf_le_totalDegree H none

private theorem mem_span_of_mem_adjoin_bounded_degree {F K ι : Type} [Field F] [Field K] [Algebra F K] [Fintype ι]
    (w : ι → K) {D : ℕ} (hD : 0 < D)
    (hw : ∀ l, IsIntegral F (w l) ∧ (minpoly F (w l)).natDegree ≤ D) {a : K}
    (ha : a ∈ Algebra.adjoin F (Set.range w)) :
    a ∈ Submodule.span F (Set.range fun α : ι → Fin D => ∏ l, w l ^ (α l : ℕ)) := by
  classical
  set S := Submodule.span F (Set.range fun α : ι → Fin D => ∏ l, w l ^ (α l : ℕ))
  have ten_101 : ∀ l n (α : ι → Fin D), w l ^ n * ∏ k ∈ Finset.univ.erase l, w k ^ (α k : ℕ) ∈ S := by
    intro l n α
    set q := minpoly F (w l)
    have hlt : (Polynomial.X ^ n %ₘ q).natDegree < D :=
      (Polynomial.natDegree_modByMonic_lt _ (minpoly.monic (hw l).1) (minpoly.ne_one _ _)).trans_le
        (hw l).2
    have hn : w l ^ n = Polynomial.aeval (w l) (Polynomial.X ^ n %ₘ q) := by
      rw [Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval F (w l))]; simp
    rw [hn, Polynomial.aeval_eq_sum_range' hlt, Finset.sum_mul, Finset.sum_range]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Function.update α l i, ?_⟩)
    dsimp only
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hmul : ∀ l, ∀ b ∈ S, w l * b ∈ S := by
    intro l b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨α, rfl⟩ := hb
      dsimp only
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), ← mul_assoc, ← pow_succ']
      exact ten_101 l _ α
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact S.add_mem hb hc
    | smul r b _ hb => rw [mul_smul_comm]; exact S.smul_mem r hb
  have szp_100 : ∀ b ∈ S, a * b ∈ S := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hmul l
    | algebraMap r => intro b hb; rw [← Algebra.smul_def]; exact S.smul_mem r hb
    | add x y _ _ hx hy => intro b hb; rw [add_mul]; exact S.add_mem (hx b hb) (hy b hb)
    | mul x y _ _ hx hy => intro b hb; rw [mul_assoc]; exact hx _ (hy b hb)
  have h1 : (1 : K) ∈ S := Submodule.subset_span ⟨fun _ => ⟨0, hD⟩, by simp⟩
  simpa using szp_100 1 h1

end indexed_field_extension_principle

section CommonModulusApproximation_1

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : Alg_102 g y x) : Alg_102 g' y x :=
  let ⟨H, hH, hb, h0⟩ := hx
  ⟨H, hH, effective_form_bound_mono h hb, h0⟩

private theorem quot_of_size_mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : Quo_100 g w x) : Quo_100 g' w x :=
  let ⟨a, b, ha, hb, h0, h1⟩ := hx
  ⟨a, b, effective_form_bound_mono h ha, effective_form_bound_mono h hb, h0, h1⟩

private theorem quotient_size_of_injective_reindex {σ τ K : Type} [CommRing K] {w : τ → K} {f : σ → τ}
    (hf : Function.Injective f) {x : K} {g : ℕ} (hx : Quo_100 g (w ∘ f) x) :
    Quo_100 g w x := by
  obtain ⟨a, b, ha, hb, h0, h1⟩ := hx
  exact ⟨rename f a, rename f b, bounded_rename_of_le hf ha, bounded_rename_of_le hf hb,
    by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩

private theorem quotient_size_weighted_sum {ι μ K : Type} [Field K] [Fintype μ] {w : ι → K} {e d : ℕ}
    (c : μ → K) (m : μ → MvPolynomial ι ℤ) (hc : ∀ j, Quo_100 e w (c j))
    (hm : ∀ j, Bounded_1 d (m j)) :
    Quo_100 (e + e * Fintype.card μ + d + Fintype.card μ) w (∑ j, c j * aeval w (m j)) := by
  classical
  choose a b ha hb h0 h1 using hc
  have height_bound_prod : ∀ s : Finset μ, Bounded_1 (e * Fintype.card μ) (∏ k ∈ s, b k) := fun s =>
    effective_form_bound_mono ((Nat.mul_le_mul_right e (Finset.card_le_univ s)).trans_eq (mul_comm _ _))
      (bounded_finset_prod _ _ fun k _ => hb k)
  refine ⟨∑ j, a j * (∏ k ∈ Finset.univ.erase j, b k) * m j, ∏ j, b j, ?_, ?_, ?_, ?_⟩
  · exact effective_form_bound_mono (by rw [Finset.card_univ])
      (bounded_sum_of_card_le_pow_two _ _ fun j _ => mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (ha j) (height_bound_prod _)) (hm j))
  · exact effective_form_bound_mono (by omega) (height_bound_prod Finset.univ)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => h0 j
  · rw [map_prod, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [map_mul, map_prod]
    linear_combination (∏ k ∈ Finset.univ.erase j, aeval w (b k)) * aeval w (m j) * h1 j

private theorem lt_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b < G b :=
  ((by omega : b < b + 2).trans_le (Nat.le_self_pow (by omega) _)).trans_le (hG.2 b)

private theorem iterate_mono_of_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g :=
  hG.1.monotone_iterate_of_le_map (lt_prime_power_window hG g).le h

private theorem iterate_bounds_add_mul_pow_1 {G : ℕ → ℕ} (hG : Num_100 G) {i g x y : ℕ} (hx : x ≤ G^[i] g)
    (hy : y ≤ G^[i] g) : x + y ≤ G^[i + 1] g ∧ x * y ≤ G^[i + 1] g ∧ x ^ y ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] g
  have ten_101 : x ^ y ≤ G m :=
    ((Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
      (hG.2 m)
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m)
  exact ⟨by nlinarith, by nlinarith, ten_101⟩

private theorem map_and_succ_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {i g x : ℕ} (hx : x ≤ G^[i] g) :
    G x ≤ G^[i + 1] g ∧ x + 1 ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  exact ⟨hG.1 hx, hx.trans_lt (lt_prime_power_window hG _)⟩

end CommonModulusApproximation_1

theorem intermediate_field_integrality_condition_holds : quot_of_lift_and_integrality := by
  intro G G' hGG' h_loc_22492 hlo_138 h_exists_155 h_arg_14177 E g ι _ w x hw hx hxw
  classical
  have hG := hGG'.1
  obtain ⟨s, hs, halg⟩ := exists_finite_transcendence_basis_6 w
  let v : s → E.K := fun i => w i
  let E' : FinitelyIndexedField := { K := E.K, τ := s, y := v, indep := hs }
  have hcs : Fintype.card s ≤ g :=
    (Fintype.card_coe s).trans_le ((Finset.card_le_univ s).trans hw.2.1)
  have hsize : ∀ {h : ℕ} {a : E.K}, g ≤ h → Alg_102 h E.y a →
      IsAlgebraic (Algebra.adjoin ℚ (Set.range v)) a → Alg_102 (G (h + 1)) v a := by
    intro h a hgh ha h_arg_6867
    refine hlo_138 E (h + 1) (Option s) (fun o => o.elim a v) ⟨by linarith [hw.1], ?_, ?_⟩ ?_
    · rw [Fintype.card_option]; omega
    · rintro (_ | i)
      · exact alg_111 (Nat.le_succ h) ha
      · exact alg_111 (by omega) (hw.2.2 i)
    · rw [hs.option_iff_transcendental]
      exact fun h => h h_arg_6867
  set D := G (g + 1) with h_arg_1973
  have exists_weighted_homogeneous_monic_relation : ∀ l, IsIntegral (gen v) (w l) ∧ (minpoly (gen v) (w l)).natDegree ≤ D := by
    intro l
    obtain ⟨H, hH, h_loc_24104, h_ne_zero_173⟩ := hsize le_rfl (hw.2.2 l) (halg l)
    exact (integral_and_minpoly_bound_of_relation hs hH h_ne_zero_173).imp_right fun h => h.trans h_loc_24104.1
  have hD : 0 < D := (Nat.zero_le _).trans_lt (lt_prime_power_window hG _)
  have hint : ∀ a ∈ Algebra.adjoin (gen v) (Set.range w),
      IsAlgebraic (Algebra.adjoin ℚ (Set.range v)) a := by
    intro a ha
    have : IsIntegral (gen v) a := Algebra.adjoin_le (S := integralClosure (gen v) E.K)
      (by rintro _ ⟨l, rfl⟩; exact (exists_weighted_homogeneous_monic_relation l).1) ha
    exact IntermediateField.isAlgebraic_adjoin_iff.1 this.isAlgebraic
  have h_mem_2102 : x ∈ Algebra.adjoin (gen v) (Set.range w) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (by rintro _ ⟨l, rfl⟩; exact (exists_weighted_homogeneous_monic_relation l).1.isAlgebraic)]
    have hle : gen w ≤ (IntermediateField.adjoin (gen v) (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin (gen v) (Set.range w))
    exact hle hxw
  let mon : (ι → Fin D) → MvPolynomial ι ℤ := fun α => ∏ l, X l ^ (α l : ℕ)
  let z : (ι → Fin D) → E.K := fun α => ∏ l, w l ^ (α l : ℕ)
  have h_monic_17 : ∀ α, aeval w (mon α) = z α := fun α => by simp [mon, z]
  have h_loc_13945 : ∀ α, Bounded_1 (g * D) (mon α) := fun α =>
    effective_form_bound_mono (Nat.mul_le_mul_right D (by rw [Finset.card_univ]; exact hw.2.1))
      (bounded_finset_prod _ _ fun l _ => bounded_var_pow l (α l).2.le)
  set h2 := g * D + g with h_loc_110
  have h_le_4033 : g ≤ h2 := Nat.le_add_left g _
  have h_loc_12698 := lt_prime_power_window hG h2
  have hz : ∀ α, Alg_102 (G (G h2 + 1)) v (z α) := by
    intro α
    refine hsize (h_le_4033.trans h_loc_12698.le) ?_ (hint _ ?_)
    · exact (h_loc_22492 E h2 ι).1 w (z α) (fun l => alg_111 h_le_4033 (hw.2.2 l))
        ⟨mon α, 1, effective_form_bound_mono (Nat.le_add_right _ _) (h_loc_13945 α), bounded_of_variable_or_constant _, by simp,
          by rw [map_one, one_mul, h_monic_17]⟩
    · exact Subalgebra.prod_mem _ fun l _ => Subalgebra.pow_mem _
        (Algebra.subset_adjoin (Set.mem_range_self l)) _
  set h3 := G (G h2 + 1) with h_loc_8368
  set h4 := h3 + D ^ g with h_loc_8458
  have h_loc_8445 := lt_prime_power_window hG (G h2 + 1)
  have h_le_6361 : g ≤ h4 := by omega
  have hxv : Alg_102 h4 v x :=
    alg_111 ((hG.1 (by omega : g + 1 ≤ G h2 + 1)).trans (Nat.le_add_right _ _))
      (hsize le_rfl hx (hint x h_mem_2102))
  have h_le_3500 : Fintype.card (ι → Fin D) ≤ D ^ g := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right hD hw.2.1
  obtain ⟨c, hc, hxc⟩ := h_arg_14177 E' h4 (gen v) (ι → Fin D) z x
    (fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    ⟨hcs.trans h_le_6361, h_le_3500.trans (Nat.le_add_left _ _),
      fun α => alg_111 (Nat.le_add_right _ _) (hz α)⟩ hxv (mem_span_of_mem_adjoin_bounded_degree w hD exists_weighted_homogeneous_monic_relation h_mem_2102)
  have h_loc_24058 := lt_prime_power_window hG h4
  have hq : ∀ α, Quo_100 (G (G h4)) w (c α) := fun α =>
    quotient_size_of_injective_reindex Subtype.val_injective
      (h_exists_155 E' (G h4) (c α) ((hcs.trans h_le_6361).trans h_loc_24058.le) (hc α).1 (hc α).2)
  have hfin := quotient_size_weighted_sum c mon hq h_loc_13945
  rw [show ∑ α, c α * aeval w (mon α) = x by simp only [h_monic_17]; exact hxc.symm] at hfin
  refine quot_of_size_mono ?_ hfin
  have up : ∀ {y i j : ℕ}, y ≤ G^[i] g → i ≤ j → y ≤ G^[j] g := fun hy hij =>
    hy.trans (iterate_mono_of_prime_power_window hG g hij)
  have a1 : g + 1 ≤ G^[1] g := (map_and_succ_le_iterate hG (i := 0) le_rfl).2
  have a2 : D ≤ G^[2] g := (map_and_succ_le_iterate hG a1).1
  have a3 : g * D ≤ G^[3] g := (iterate_bounds_add_mul_pow_1 hG (up (i := 0) le_rfl (by omega)) a2).2.1
  have h_le_5401 : D ^ g ≤ G^[3] g := (iterate_bounds_add_mul_pow_1 hG a2 (up (i := 0) le_rfl (by omega))).2.2
  have le_one_sub_inv_mul : h2 ≤ G^[4] g := (iterate_bounds_add_mul_pow_1 hG a3 (up (i := 0) le_rfl (by omega))).1
  have iterate_ack_le_higher_ack : G h2 + 1 ≤ G^[6] g := (map_and_succ_le_iterate hG (map_and_succ_le_iterate hG le_one_sub_inv_mul).1).2
  have iterate_ack_six_le_ack_eight : h4 ≤ G^[8] g := (iterate_bounds_add_mul_pow_1 hG (map_and_succ_le_iterate hG iterate_ack_le_higher_ack).1 (up h_le_5401 (by omega))).1
  have h_le_4510 : G (G h4) ≤ G^[10] g := (map_and_succ_le_iterate hG (map_and_succ_le_iterate hG iterate_ack_six_le_ack_eight).1).1
  have theta_conjugation_inverse_matrix : Fintype.card (ι → Fin D) ≤ G^[10] g := up (h_le_3500.trans h_le_5401) (by omega)
  have h_le_229 : G (G h4) + G (G h4) * Fintype.card (ι → Fin D) ≤ G^[12] g :=
    (iterate_bounds_add_mul_pow_1 hG (up h_le_4510 (by omega)) (iterate_bounds_add_mul_pow_1 hG h_le_4510 theta_conjugation_inverse_matrix).2.1).1
  have h_loc_2812 := (iterate_bounds_add_mul_pow_1 hG h_le_229 (up a3 (by omega))).1
  exact ((iterate_bounds_add_mul_pow_1 hG h_loc_2812 (up theta_conjugation_inverse_matrix (by omega))).1.trans (iterate_mono_of_prime_power_window hG g (by omega))).trans
    (hGG'.2 g)

end w_arith.V.EffectiveForm_1.Pol_100
