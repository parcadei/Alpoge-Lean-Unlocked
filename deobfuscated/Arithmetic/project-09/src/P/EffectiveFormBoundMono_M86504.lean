module

public import P.InvariantSiegelFamily_M34407

@[expose] public section

namespace w_arith.V.EffectiveForm_1.Pol_100

open MvPolynomial

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, he⟩

private theorem invariant_siegel_family_mono_2 (E : FinitelyIndexedField) {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ}
    (h : g ≤ g') (hw : E.Inv_100 g w) : E.Inv_100 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => alg_111 h (hw.2.2 l)⟩

private theorem bounded_prod_var_pow {σ : Type} (g : ℕ) (e : σ →₀ ℕ) (s : ℤ) (hs : s.natAbs ≤ 1)
    (he : (e.sum fun _ k => k) ≤ g) : Bounded_1 g (monomial e s) := by
  classical
  refine ⟨(totalDegree_monomial_le e s).trans he, ?_⟩
  calc ∑ a ∈ (monomial e s).support, ((monomial e s).coeff a).natAbs
      ≤ ∑ a ∈ {e}, ((monomial e s).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_monomial_subset
    _ ≤ 2 ^ g := by simpa using hs.trans Nat.one_le_two_pow

private theorem alg_of_size_one_of_nat_abs_le {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g)
    (m : ℤ) (hm : m.natAbs ≤ 1) : Alg_102 g y (m : K) := by
  classical
  have h0 : (0 : Option τ →₀ ℕ) ≠ Finsupp.single none 1 :=
    (Finsupp.single_ne_zero.2 one_ne_zero).symm
  refine ⟨X none - C m, fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have := congrArg (fun p => p.coeff (Finsupp.single none 1)) h
    simp only [coeff_sub, coeff_X, coeff_C] at this
    simp [h0] at this
  · exact (totalDegree_sub _ _).trans (by rw [totalDegree_X, totalDegree_C]; simpa using hg)
  · have hsub : (X none - C m : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single none 1, 0} := by
      intro a ha
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_C] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra eva_108
      push Not at eva_108
      simp [Ne.symm eva_108.1, Ne.symm eva_108.2] at ha
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    rw [Finset.sum_pair (Finsupp.single_ne_zero.2 one_ne_zero)]
    have : 2 ≤ 2 ^ g := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hg
    simp only [coeff_sub, coeff_X, coeff_C]
    simp [h0]
    omega

private theorem lt_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  refine (monotone_nat_of_le_succ (f := fun n => G^[n] b) fun n => ?_) h
  rw [Function.iterate_succ_apply']
  exact (lt_prime_power_window hG _).le

private theorem iterated_power_bound {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) :
    G (G ((G (G g + 1) + 1) ^ (g + 1))) ≤ G^[6] g := by
  have h1 : G g + 1 ≤ G (G g) := lt_prime_power_window hG (G g)
  have h2 : G (G g + 1) ≤ G (G (G g)) := hG.1 h1
  have h3 : g ≤ G (G (G g)) := maj_100 hG (i := 0) (j := 3) (by norm_num) g
  have h4 : (G (G g + 1) + 1) ^ (g + 1) ≤ G (G (G (G g))) :=
    calc (G (G g + 1) + 1) ^ (g + 1) ≤ (G (G (G g)) + 2) ^ (G (G (G g)) + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G (G (G g))) := hG.2 _
  exact hG.1 (hG.1 h4)

private theorem linear_degree_le_power (g D : ℕ) : (g + 1) * D ≤ (D + 1) ^ (g + 1) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  calc (g + 1) * D ≤ 2 ^ g * (D + 1) := Nat.mul_le_mul Nat.lt_two_pow_self (by omega)
    _ ≤ (D + 1) ^ g * (D + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (D + 1) ^ (g + 1) := (pow_succ _ _).symm

private theorem finsupp_entry_le_sum {ι : Type} (d : ι →₀ ℕ) (i : ι) : d i ≤ d.sum fun _ e => e := by
  classical
  by_cases hi : i ∈ d.support
  · exact Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.1 hi]

private theorem total_degree_aeval_le_of_weighted_homogeneous {R S σ τ : Type} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial σ R) : (aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have height_bound_prod : (d.prod fun i k => f i ^ k).totalDegree ≤ ∑ i ∈ d.support, d i :=
    (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hf i)))
  have := le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact height_bound_prod.trans this

private theorem integral_over_adjoin_trans {κ K ι μ : Type} [Field κ] [Field K] [Algebra κ K]
    {z : ι → K} {u : μ → K} {x : K} (hz : ∀ i, IsIntegral (Algebra.adjoin κ (Set.range u)) (z i))
    (hx : IsIntegral (Algebra.adjoin κ (Set.range z)) x) :
    IsIntegral (Algebra.adjoin κ (Set.range u)) x := by
  let B := Algebra.adjoin (Algebra.adjoin κ (Set.range u)) (Set.range z)
  have : Algebra.IsIntegral (Algebra.adjoin κ (Set.range u)) B :=
    Algebra.IsIntegral.adjoin (by rintro _ ⟨i, rfl⟩; exact hz i)
  refine isIntegral_trans (A := B) x ?_
  have hle : Algebra.adjoin κ (Set.range z) ≤ B.restrictScalars κ :=
    Algebra.adjoin_le fun _ h => (Subalgebra.mem_restrictScalars _).2 (Algebra.subset_adjoin h)
  obtain ⟨p, hm, hp⟩ := hx
  let f : Algebra.adjoin κ (Set.range z) →+* B :=
    (Algebra.adjoin κ (Set.range z)).val.toRingHom.codRestrict B fun b => hle b.2
  exact ⟨p.map f, hm.map f, by rw [Polynomial.eval₂_map]; exact hp⟩

private theorem pderiv_aeval_sum_inr_1 {γ ι κ : Type} [CommRing κ] (c : γ → κ) (i : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv i (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial ι κ) =
      aeval (Sum.elim (fun j => C (c j)) X) (pderiv (Sum.inr i) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp =>
    rcases s with j | k
    · simp [hp, Derivation.leibniz]
    · simp [hp, Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs <;> simp

private theorem aeval_partial_specialization_1 {γ ι κ K : Type} [Field κ] [CommRing K] [Algebra κ K]
    (c : γ → κ) (w : ι → K) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval w (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial ι κ) =
      aeval (Sum.elim (fun j => algebraMap κ K (c j)) w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp => rcases s with j | k <;> simp [hp]

theorem integral_extension_law : integral_extension_condition_60 := by
  intro G G' hGG' stable_subspace_of_commuting_span log_height_rat_cast_le_1 h_linIndep_45 hlo_136 hnorm E g γ ι _ _ c z x hc hz hx hint
  classical
  have hG := hGG'.1
  obtain ⟨r, ℓ, hu, hind, hzint⟩ := hnorm E g γ ι c z hc hz
  set u : Fin r → E.K := fun k => ∑ i, (ℓ k i : E.K) * z i with h_arg_6372
  have hxA : IsIntegral (Algebra.adjoin (gen c) (Set.range u)) x :=
    integral_over_adjoin_trans hzint hint
  have h_le_7478 : g ≤ G g := (lt_prime_power_window hG g).le
  have extended_function_family : E.Inv_100 (G g + 1) (fun o : Option (Fin r) => o.elim x u) := by
    refine ⟨by have := hc.1; omega, ?_, fun o => ?_⟩
    · have := hu.2.1
      simp only [Fintype.card_option, Fintype.card_fin] at this ⊢
      omega
    · cases o with
      | none => exact alg_111 (by omega) hx
      | some k => exact alg_111 (by omega) (hu.2.2 k)
  have h_loc_14885 : ¬ AlgebraicIndependent (gen c) (fun o : Option (Fin r) => o.elim x u) := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, trace_bound_of_entry_bounds⟩
    exact trace_bound_of_entry_bounds hxA.isAlgebraic
  obtain ⟨P, hPb, hP0, i, hPi⟩ :=
    h_linIndep_45 E (G g + 1) γ (Option (Fin r)) c _ (invariant_siegel_family_mono_2 E (by omega) hc) extended_function_family h_loc_14885
  let c' : γ → gen c := fun j => ⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
  let P' : MvPolynomial (Option (Fin r)) (gen c) := aeval (Sum.elim (fun j => C (c' j)) X) P
  have heval : ∀ Q : MvPolynomial (γ ⊕ Option (Fin r)) ℤ,
      aeval (fun o : Option (Fin r) => o.elim x u)
        (aeval (Sum.elim (fun j => C (c' j)) X) Q : MvPolynomial (Option (Fin r)) (gen c)) =
      aeval (Sum.elim c fun o : Option (Fin r) => o.elim x u) Q :=
    fun Q => aeval_partial_specialization_1 c' _ Q
  have h_ne_zero_1206 : P' ≠ 0 := by
    intro h
    apply hPi
    rw [← heval, ← pderiv_aeval_sum_inr_1]
    simp [P'] at h
    simp [h]
  have h_le_1891 : P'.totalDegree ≤ G (G g + 1) :=
    (total_degree_aeval_le_of_weighted_homogeneous _ (by rintro (j | o) <;> simp [totalDegree_X]) P).trans hPb.1
  obtain ⟨W, h_loc_23711, h_le_1, h_cont_42, hWx⟩ :=
    stable_subspace_of_commuting_span (gen c) E.K (Fin r) u x (G (G g + 1)) P' hind hxA h_ne_zero_1206 h_le_1891 ((heval P).trans hP0)
  obtain ⟨D, hD⟩ : ∃ D, G (G g + 1) = D := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, W.natDegree = n := ⟨_, rfl⟩
  rw [hD] at h_le_1 h_cont_42
  let L : Fin r → MvPolynomial ι (gen c) := fun k => ∑ i, C (ℓ k i : gen c) * X i
  have hL : ∀ q : MvPolynomial (Fin r) (gen c), aeval z (aeval L q) = aeval u q := by
    have : (aeval z).comp (aeval L) = aeval u := by
      rw [comp_aeval]
      congr 1
      funext k
      simp [L, u]
    exact fun q => AlgHom.congr_fun this q
  have h_loc_20457 : ∀ k, (L k).totalDegree ≤ 1 := fun k =>
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ =>
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]))
  let finite_type_countable_fibre_relations : Fin n × (ι → Fin (D + 1)) → E.K := fun j => x ^ (j.1 : ℕ) * ∏ i, z i ^ (j.2 i : ℕ)
  have hmem : -x ^ n ∈ Submodule.span (gen c) (Set.range finite_type_countable_fibre_relations) := by
    have h0 := hWx
    rw [h_loc_23711.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_finsetSum, hn] at h0
    rw [neg_eq_of_add_eq_zero_right h0]
    refine Submodule.sum_mem _ fun k hk => ?_
    have hk' : k < n := Finset.mem_range.1 hk
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, ← hL, aeval_def, eval₂_eq', Finset.sum_mul]
    refine Submodule.sum_mem _ fun d hd => ?_
    have h_loc_20489 : ∀ l, d l < D + 1 := fun l => Nat.lt_succ_of_le <|
      (finsupp_entry_le_sum d l).trans <| (le_totalDegree hd).trans <|
        (total_degree_aeval_le_of_weighted_homogeneous L h_loc_20457 _).trans (h_cont_42 k)
    have : algebraMap (gen c) E.K ((aeval L (W.coeff k)).coeff d) * (∏ l, z l ^ d l) * x ^ k =
        ((aeval L (W.coeff k)).coeff d) • finite_type_countable_fibre_relations (⟨k, hk'⟩, fun l => ⟨d l, h_loc_20489 l⟩) := by
      rw [Algebra.smul_def]
      simp only [finite_type_countable_fibre_relations]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, (D + 1) ^ (g + 1) = g₂ := ⟨_, rfl⟩
  have h_mem_12 : g < D := by have := lt_prime_power_window hG (G g + 1); omega
  have h_le_3980 : n ≤ D := hn ▸ h_le_1
  have hmul : (g + 1) * D ≤ g₂ := hg₂ ▸ linear_degree_le_power g D
  have h_le_1692 : D ≤ g₂ := (Nat.le_mul_of_pos_left D (by omega)).trans hmul
  have h_le_2818 : n + Fintype.card ι * D ≤ g₂ :=
    (Nat.add_le_add h_le_3980 (Nat.mul_le_mul_right D hz.2.1)).trans
      (by rw [add_mul, one_mul, add_comm] at hmul; exact hmul)
  have h_le_2946 : n * (D + 1) ^ Fintype.card ι ≤ g₂ :=
    hg₂ ▸ (Nat.mul_le_mul (show n ≤ D + 1 by omega)
      (Nat.pow_le_pow_right (show 0 < D + 1 by omega) hz.2.1)).trans
      (by rw [pow_succ, mul_comm])
  have hw : ∀ o, Alg_102 g₂ E.y ((fun o : Option ι => o.elim x z) o) := by
    rintro (_ | i)
    exacts [alg_111 (by omega) hx, alg_111 (by omega) (hz.2.2 i)]
  have h_monic_17 : ∀ (e : Option ι →₀ ℕ) (s : ℤ), s.natAbs ≤ 1 → (e.sum fun _ k => k) ≤ g₂ →
      Alg_102 (G g₂) E.y (aeval (fun o : Option ι => o.elim x z) (monomial e s)) :=
    fun e s hs he => (log_height_rat_cast_le_1 E g₂ (Option ι)).1 _ _ hw ⟨monomial e s, monomial 0 1,
      bounded_prod_var_pow g₂ e s hs he, bounded_prod_var_pow g₂ 0 1 (by norm_num) (by simp), by simp,
      by simp⟩
  have h_le_1494 : ∀ j, Alg_102 (G g₂) E.y (finite_type_countable_fibre_relations j) := by
    intro j
    have := h_monic_17 (Finsupp.equivFunOnFinite.symm fun o => o.elim (j.1 : ℕ) fun i => (j.2 i : ℕ)) 1
      (by norm_num) ?_
    · convert this using 1
      rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
      simp [finite_type_countable_fibre_relations, Fintype.prod_option]
    · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      have : ∑ i, (j.2 i : ℕ) ≤ Fintype.card ι * D := by
        simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Nat.lt_succ_iff.1 (j.2 i).2
      have := j.1.2
      simp only [Finsupp.coe_equivFunOnFinite_symm, Fintype.sum_option, Option.elim]
      omega
  have hx' : Alg_102 (G g₂) E.y (-x ^ n) := by
    have := h_monic_17 (Finsupp.single none n) (-1) (by norm_num) (by simp; omega)
    convert this using 1
    rw [aeval_monomial, Finsupp.prod_single_index (by simp)]
    simp
  have h_lt_1127 : g₂ < G g₂ := lt_prime_power_window hG g₂
  obtain ⟨a, ha, hsum⟩ := hlo_136 E (G g₂) γ (Fin n × (ι → Fin (D + 1))) c finite_type_countable_fibre_relations (-x ^ n)
    (invariant_siegel_family_mono_2 E (by omega) hc)
    ⟨by have := hz.1; omega, by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]; omega, h_le_1494⟩
    hx' hmem
  have hfin : G (G g₂) ≤ G' g := by
    have := iterated_power_bound hG g
    rw [hD, hg₂] at this
    exact this.trans ((maj_100 hG (by norm_num : 6 ≤ 99) g).trans (hGG'.2 g))
  have h_le_5658 : G g₂ < G (G g₂) := lt_prime_power_window hG _
  let a' : Fin n × (ι → Fin (D + 1)) → gen c := fun j => ⟨a j, (ha j).1⟩
  let e : (ι → Fin (D + 1)) → ι →₀ ℕ := fun b => Finsupp.equivFunOnFinite.symm fun i => (b i : ℕ)
  have he : Function.Injective e := by
    intro b b' h
    funext i
    apply Fin.ext
    simpa [e] using DFunLike.congr_fun h i
  let q : Fin n → MvPolynomial ι (gen c) := fun k => ∑ b, monomial (e b) (a' (k, b))
  let V : Polynomial (MvPolynomial ι (gen c)) :=
    Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (q k) * Polynomial.X ^ (k : ℕ)
  have h_loc_12696 : ∀ m,
      V.coeff m = (if m = n then 1 else 0) + if h : m < n then q ⟨m, h⟩ else 0 := by
    intro m
    simp only [V, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    congr 1
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨m, h⟩ (fun k _ hk => ite_eq_right_iff.2 fun hm =>
        absurd (Fin.ext hm.symm) hk) (by simp)]
      simp
    · exact Finset.sum_eq_zero fun k _ => ite_eq_right_iff.2 fun hm => absurd (hm ▸ k.2) h
  have hq : ∀ k d, (q k).coeff d = 0 ∨ ∃ j, (q k).coeff d = a' j := by
    intro k d
    simp only [q, coeff_sum, coeff_monomial]
    by_cases hex : ∃ b, e b = d
    · obtain ⟨b, rfl⟩ := hex
      refine Or.inr ⟨(k, b), ?_⟩
      rw [Finset.sum_eq_single b (fun b' _ hb' => ite_eq_right_iff.2 fun h => absurd (he h) hb')
        (by simp)]
      simp
    · exact Or.inl (Finset.sum_eq_zero fun b _ => ite_eq_right_iff.2 fun h => absurd ⟨b, h⟩ hex)
  have h_loc_14663 : ∀ k, (q k).totalDegree ≤ Fintype.card ι * D := fun k =>
    (totalDegree_finsetSum _ _).trans <| Finset.sup_le fun b _ =>
      (totalDegree_monomial_le _ _).trans <| by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        simpa [e] using
          Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Nat.lt_succ_iff.1 (b i).2
  have com_102 : ∀ v : gen c, (v = 0 ∨ v = 1 ∨ ∃ j, v = a' j) → Alg_102 (G' g) E.y (v : E.K) := by
    rintro v (rfl | rfl | ⟨j, rfl⟩)
    · simpa using alg_of_size_one_of_nat_abs_le E.y (g := G' g) (by omega) 0 (by norm_num)
    · simpa using alg_of_size_one_of_nat_abs_le E.y (g := G' g) (by omega) 1 (by norm_num)
    · exact alg_111 (by omega) (ha j).2
  have h_loc_5649 : ∀ k : Fin n, aeval z (q k) * x ^ (k : ℕ) = ∑ b, a (k, b) * finite_type_countable_fibre_relations (k, b) := by
    intro k
    simp only [q, map_sum, aeval_monomial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    simp [finite_type_countable_fibre_relations, a', e]
    ring
  refine ⟨V, Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt q), ?_,
    fun k => ⟨?_, fun d => ?_⟩, ?_⟩
  · have : V.natDegree ≤ n := (Polynomial.natDegree_add_le _ _).trans (max_le
      (Polynomial.natDegree_X_pow_le _)
      (Polynomial.natDegree_le_iff_degree_le.2 (Polynomial.degree_sum_fin_lt q).le))
    omega
  · rw [h_loc_12696]
    by_cases h1 : k < n
    · have h2 : k ≠ n := by omega
      simp only [h1, h2, ite_false, dite_true, zero_add]
      have := h_loc_14663 ⟨k, h1⟩
      omega
    · by_cases h2 : k = n <;> simp [h1, h2]
  · apply com_102
    rw [h_loc_12696]
    by_cases h1 : k < n
    · have h2 : k ≠ n := by omega
      simp only [h1, h2, ite_false, dite_true, zero_add]
      rcases hq ⟨k, h1⟩ d with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · by_cases h2 : k = n
      · subst h2
        simp only [lt_irrefl, ite_true, dite_false, add_zero, coeff_one]
        split_ifs <;> simp
      · simp [h1, h2]
  · have height_bound_prod : ∑ j, a j * finite_type_countable_fibre_relations j = ∑ k, ∑ b, a (k, b) * finite_type_countable_fibre_relations (k, b) := Fintype.sum_prod_type _
    simp only [V, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [Finset.sum_congr rfl fun k _ => h_loc_5649 k, ← height_bound_prod, ← hsum, add_neg_cancel]

end w_arith.V.EffectiveForm_1.Pol_100
