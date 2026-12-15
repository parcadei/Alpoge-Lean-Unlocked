module
public import P.WeightedCoeff_M03981

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
private lemma exists_polynomial_of_supported_insert {S : Set ι} {w : ι} (f : MvPolynomial ι ℤ)
    (hf : f ∈ supported ℤ (insert w S)) :
    ∃ p : Polynomial (supported ℤ S), Polynomial.aeval (X w) p = f := by
  rw [supported_eq_adjoin_X] at hf
  have hle : Algebra.adjoin ℤ (X '' insert w S) ≤
      ((Polynomial.aeval (R := supported ℤ S) (X w : MvPolynomial ι ℤ)).range.restrictScalars
        ℤ) := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨v, wed_100, rfl⟩
    rcases wed_100 with rfl | wed_100
    · exact ⟨Polynomial.X, Polynomial.aeval_X _⟩
    · exact ⟨Polynomial.C ⟨X v, (X_mem_supported).2 wed_100⟩, by simp⟩
  exact hle hf

omit [DecidableEq ι] in
private lemma aeval_mem_supported {S : Set ι} {w : ι} (p : Polynomial (supported ℤ S)) :
    Polynomial.aeval (X w : MvPolynomial ι ℤ) p ∈ supported ℤ (insert w S) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  refine Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ((X_mem_supported).2 (Set.mem_insert w S)) _)
  exact supported_mono (Set.subset_insert w S) (p.coeff i).2

omit [DecidableEq ι] in
private lemma pderiv_aeval_of_delta {S : Set ι} {w : ι} (hw : w ∉ S) (p : Polynomial (supported ℤ S)) :
    pderiv w (Polynomial.aeval (X w : MvPolynomial ι ℤ) p) =
      Polynomial.aeval (X w : MvPolynomial ι ℤ) (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    have ha : pderiv w (a : MvPolynomial ι ℤ) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro hmem
      exact hw ((mem_supported.mp a.2) hmem)
    have hC : ∀ (b : supported ℤ S) (m : ℕ), Polynomial.aeval (X w : MvPolynomial ι ℤ)
        (Polynomial.C b * Polynomial.X ^ m) = (b : MvPolynomial ι ℤ) * X w ^ m := by
      intro b m
      rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      rfl
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow, hC, hC,
      Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self, ha, smul_zero, add_zero,
      smul_eq_mul, smul_eq_mul, mul_one]
    push_cast
    ring

omit [DecidableEq ι] in
private lemma leading_coeff_mem_ideal {S : Set ι} {w : ι} (P : Ideal (MvPolynomial ι ℤ)) (N : ℕ)
    (stable_subspace_of_commuting_span : ∀ q : Polynomial (supported ℤ S), Polynomial.aeval (X w : MvPolynomial ι ℤ) q ∈ P →
      q.natDegree < N → (q.leadingCoeff : MvPolynomial ι ℤ) ∈ P)
    (p : Polynomial (supported ℤ S)) (hp : Polynomial.aeval (X w : MvPolynomial ι ℤ) p ∈ P)
    (hN : p.natDegree < N) (a : ℕ) : (p.coeff a : MvPolynomial ι ℤ) ∈ P := by
  suffices H : ∀ n, ∀ p : Polynomial (supported ℤ S), p.natDegree = n →
      Polynomial.aeval (X w : MvPolynomial ι ℤ) p ∈ P → p.natDegree < N →
      ∀ a, (p.coeff a : MvPolynomial ι ℤ) ∈ P from H _ p rfl hp hN a
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hpn hp hN a
  have hlc : (p.leadingCoeff : MvPolynomial ι ℤ) ∈ P := stable_subspace_of_commuting_span p hp hN
  have hsplit := Polynomial.eraseLead_add_C_mul_X_pow p
  have h_loc_5629 : Polynomial.aeval (X w : MvPolynomial ι ℤ)
      (Polynomial.C p.leadingCoeff * Polynomial.X ^ p.natDegree) ∈ P := by
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    exact P.mul_mem_right _ hlc
  have h_mem_588 : Polynomial.aeval (X w : MvPolynomial ι ℤ) p.eraseLead ∈ P := by
    have h1 := congrArg (Polynomial.aeval (X w : MvPolynomial ι ℤ)) hsplit
    rw [map_add] at h1
    have h2 : Polynomial.aeval (X w : MvPolynomial ι ℤ) p.eraseLead =
        Polynomial.aeval (X w : MvPolynomial ι ℤ) p - Polynomial.aeval (X w : MvPolynomial ι ℤ)
          (Polynomial.C p.leadingCoeff * Polynomial.X ^ p.natDegree) := by
      rw [← h1]; ring
    rw [h2]
    exact P.sub_mem hp h_loc_5629
  by_cases ha : a = p.natDegree
  · subst ha
    exact hlc
  · have hc : p.coeff a = p.eraseLead.coeff a := (Polynomial.eraseLead_coeff_of_ne a ha).symm
    rw [hc]
    rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero p with hlt | h0
    · exact ih _ (hpn ▸ hlt) _ rfl h_mem_588 (lt_trans hlt hN) a
    · rw [h0, Polynomial.coeff_zero]
      simp

private lemma polynomial_bound_of_tensor_height {A : Type*} [CommRing A] (g p : Polynomial A)
    (hg : 0 < g.natDegree) : ∃ (n : ℕ) (q r : Polynomial A),
      Polynomial.C (g.leadingCoeff ^ n) * p = q * g + r ∧ r.natDegree < g.natDegree := by
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ m ih =>
  by_cases hlt : p.natDegree < g.natDegree
  · exact ⟨0, 0, p, by simp, hlt⟩
  push Not at hlt
  set k := p.natDegree - g.natDegree with hk
  set p' := Polynomial.C g.leadingCoeff * p -
    Polynomial.C p.leadingCoeff * Polynomial.X ^ k * g with hp'
  have hm : 0 < m := h ▸ lt_of_lt_of_le hg hlt
  have hle : p'.natDegree ≤ m := by
    refine (Polynomial.natDegree_sub_le_of_le (m := m) (n := m) ?_ ?_).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans h.le
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have := Polynomial.natDegree_C_mul_X_pow_le p.leadingCoeff k
      omega
  have hcoeff : p'.coeff m = 0 := by
    rw [hp', Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul', ← h]
    have hkp : k ≤ p.natDegree := by omega
    have : p.natDegree - k = g.natDegree := by omega
    simp only [hkp, ↓reduceIte, this, Polynomial.coeff_natDegree]
    ring
  have exists_weighted_homogeneous_monic_relation : p'.natDegree < m := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have h0 : p'.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq, hcoeff]
    rw [Polynomial.leadingCoeff_eq_zero] at h0
    rw [h0, Polynomial.natDegree_zero] at heq
    omega
  obtain ⟨n, q, r, hqr, hr⟩ := ih _ exists_weighted_homogeneous_monic_relation p' rfl
  refine ⟨n + 1, q + Polynomial.C (g.leadingCoeff ^ n * p.leadingCoeff) * Polynomial.X ^ k, r,
    ?_, hr⟩
  rw [hp'] at hqr
  simp only [map_pow, map_mul] at hqr ⊢
  linear_combination hqr

private lemma triangular_of_rank_condition (V : JacobianSystem ι) (r : ι → ℕ)
    (hr : Set.InjOn r (V.dependent : Set ι))
    (h : ∀ i : V.dependent, ∀ v ∈ (V.eqn i).vars, v ∈ V.dependent → r v ≤ r i) :
    V.tuple_scalar_condition := by
  let : LinearOrder V.dependent := LinearOrder.lift' (fun x : V.dependent => r x.1)
    (fun a b hab => Subtype.ext (hr a.2 b.2 hab))
  let o : Fin V.dependent.card ≃o V.dependent :=
    monoEquivOfFin V.dependent (Fintype.card_coe V.dependent)
  refine ⟨o.toEquiv, fun i v wed_100 => ?_⟩
  by_cases h_loc_22464 : v ∈ V.dependent
  · right
    refine ⟨o.symm ⟨v, h_loc_22464⟩, ?_, by simp⟩
    rw [← o.le_iff_le, o.apply_symm_apply]
    exact h _ v wed_100 h_loc_22464
  · exact Or.inl h_loc_22464

private lemma det_jacobian_eq_prod_diagonal (D : Finset ι) (G : ι → MvPolynomial ι ℤ) (r : ι → ℕ)
    (hr : Function.Injective r) (h : ∀ v ∈ D, G v ∈ supported ℤ {u | r u ≤ r v}) :
    (Matrix.of fun i j : D => pderiv (j : ι) (G i)).det = ∏ i : D, pderiv (i : ι) (G i) := by
  let : LinearOrder D := LinearOrder.lift' (fun x : D => r x.1)
    (fun a b hab => Subtype.ext (hr hab))
  refine (Matrix.det_of_isLowerTriangular _ ?_).trans (by simp)
  intro i j hij
  have hij' : r i.1 < r j.1 := OrderDual.toDual_lt_toDual.1 hij
  simp only [Matrix.of_apply]
  apply pderiv_eq_zero_of_notMem_vars
  intro hj
  have := (mem_supported.1 (h i.1 i.2)) hj
  simp only [Set.mem_ofPred_eq] at this
  omega

variable [Fintype ι]

private def initial_index_segment (e : ι ≃ Fin (Fintype.card ι)) (k : ℕ) : Set ι := {v | (e v : ℕ) < k}

omit [DecidableEq ι] [Fintype ι] in
private lemma exists_multiplier_of_coeff_multipliers {S : Set ι} {w : ι} (P : Ideal (MvPolynomial ι ℤ)) [P.IsPrime]
    (J : Ideal (MvPolynomial ι ℤ)) (p : Polynomial (supported ℤ S))
    (hc : ∀ a, ∃ h ∉ P, h * (p.coeff a : MvPolynomial ι ℤ) ∈ J) :
    ∃ h ∉ P, h * Polynomial.aeval (X w : MvPolynomial ι ℤ) p ∈ J := by
  classical
  choose hh h_mem_8 h_le_3261 using hc
  refine ⟨∏ a ∈ p.support, hh a, ?_, ?_⟩
  · intro hmem
    obtain ⟨a, -, ha⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact h_mem_8 a ha
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, Finset.mul_sum]
    refine J.sum_mem fun a ha => ?_
    rw [← Finset.prod_erase_mul _ _ ha]
    have : (algebraMap (supported ℤ S) (MvPolynomial ι ℤ)) (p.coeff a) =
        (p.coeff a : MvPolynomial ι ℤ) := rfl
    rw [this, mul_assoc, ← mul_assoc (hh a)]
    exact J.mul_mem_left _ (J.mul_mem_right _ (h_le_3261 a))

omit [DecidableEq ι] in
private lemma exists_partial_triangular_system (P : Ideal (MvPolynomial ι ℤ)) [P.IsPrime]
    (hP : ∀ c : ℤ, (c : MvPolynomial ι ℤ) ∈ P → c = 0) (e : ι ≃ Fin (Fintype.card ι)) :
    ∀ k ≤ Fintype.card ι, ∃ (D : Finset ι) (G : ι → MvPolynomial ι ℤ),
      (∀ v ∈ D, (e v : ℕ) < k) ∧
      (∀ v ∈ D, G v ∈ P ∧ G v ∈ supported ℤ {u | (e u : ℕ) ≤ e v} ∧ pderiv v (G v) ∉ P) ∧
      ∀ f ∈ P, f ∈ supported ℤ (initial_index_segment e k) → ∃ h ∉ P, h * f ∈ Ideal.span (G '' D) := by
  classical
  have bounded_field_representation_one : (1 : MvPolynomial ι ℤ) ∉ P :=
    (Ideal.ne_top_iff_one P).1 (Ideal.IsPrime.ne_top inferInstance)
  intro k hk
  induction k with
  | zero =>
    refine ⟨∅, fun _ => 0, by simp, by simp, ?_⟩
    intro f hf pairing_sub_left
    have h0 : initial_index_segment e 0 = ∅ := by ext v; simp [initial_index_segment]
    rw [h0, supported_empty] at pairing_sub_left
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 pairing_sub_left
    have hc : c = 0 := hP c (by simpa using hf)
    exact ⟨1, bounded_field_representation_one, by simp [hc]⟩
  | succ k ih =>
    obtain ⟨D, G, hD, hG, h_loc_10644⟩ := ih (by omega)
    set w : ι := e.symm ⟨k, by omega⟩ with hw
    have h_loc_21868 : (e w : ℕ) = k := by simp [hw]
    have h_mem_1598 : initial_index_segment e (k + 1) = insert w (initial_index_segment e k) := by
      ext v
      simp only [initial_index_segment, Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
        · exact Or.inr h
        · left
          apply e.injective
          ext
          simp [hw, h]
      · rintro (rfl | h) <;> omega
    have h_loc_23872 : w ∉ initial_index_segment e k := by simp [initial_index_segment, h_loc_21868]
    have h_mem_1693 : w ∉ D := fun h => by have := hD w h; omega
    have hcoe : ∀ a : supported ℤ (initial_index_segment e k),
        (algebraMap (supported ℤ (initial_index_segment e k)) (MvPolynomial ι ℤ)) a =
          (a : MvPolynomial ι ℤ) := fun a => rfl
    by_cases h_linIndep_45 : ∃ m, ∃ q : Polynomial (supported ℤ (initial_index_segment e k)),
        Polynomial.aeval (X w : MvPolynomial ι ℤ) q ∈ P ∧
          (q.leadingCoeff : MvPolynomial ι ℤ) ∉ P ∧ q.natDegree = m
    · obtain ⟨g, h_loc_5630, h_loc_24276, hgd⟩ := Nat.find_spec h_linIndep_45
      have stable_subspace_of_commuting_span : ∀ q : Polynomial (supported ℤ (initial_index_segment e k)),
          Polynomial.aeval (X w : MvPolynomial ι ℤ) q ∈ P → q.natDegree < g.natDegree →
            (q.leadingCoeff : MvPolynomial ι ℤ) ∈ P := by
        intro q hq h_loc_3709
        by_contra hlc
        exact Nat.find_min h_linIndep_45 (hgd ▸ h_loc_3709) ⟨q, hq, hlc, rfl⟩
      have hd : 0 < g.natDegree := by
        rw [Nat.pos_iff_ne_zero]
        intro h0
        apply h_loc_24276
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C, hcoe] at h_loc_5630
        simpa [Polynomial.leadingCoeff, h0] using h_loc_5630
      refine ⟨insert w D, Function.update G w (Polynomial.aeval (X w : MvPolynomial ι ℤ) g),
        ?_, ?_, ?_⟩
      · intro v wed_100
        rcases Finset.mem_insert.1 wed_100 with rfl | wed_100
        · omega
        · have := hD v wed_100; omega
      · intro v wed_100
        rcases Finset.mem_insert.1 wed_100 with rfl | wed_100
        · simp only [Function.update_self]
          refine ⟨h_loc_5630, ?_, ?_⟩
          · refine supported_mono ?_ (aeval_mem_supported g)
            intro u hu
            simp only [Set.mem_insert_iff, initial_index_segment, Set.mem_ofPred_eq] at hu ⊢
            rcases hu with rfl | hu <;> omega
          · rw [pderiv_aeval_of_delta h_loc_23872]
            intro has_deriv_at_radial_eval
            have hlt : (Polynomial.derivative g).natDegree < g.natDegree :=
              Polynomial.natDegree_derivative_lt hd.ne'
            have co_mul_vec_eq_map_of_real_mul_vec := leading_coeff_mem_ideal P g.natDegree stable_subspace_of_commuting_span _ has_deriv_at_radial_eval hlt (g.natDegree - 1)
            rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hd] at co_mul_vec_eq_map_of_real_mul_vec
            have hcast : (((g.natDegree - 1 : ℕ) : supported ℤ (initial_index_segment e k)) + 1 :
                supported ℤ (initial_index_segment e k)) =
                  ((g.natDegree : ℕ) : supported ℤ (initial_index_segment e k)) := by
              rw [← Nat.cast_add_one, Nat.sub_add_cancel hd]
            rw [hcast, Subalgebra.coe_mul] at co_mul_vec_eq_map_of_real_mul_vec
            rcases (inferInstance : P.IsPrime).mem_or_mem co_mul_vec_eq_map_of_real_mul_vec with h1 | h1
            · exact h_loc_24276 h1
            · have h2 : ((g.natDegree : ℤ) : MvPolynomial ι ℤ) ∈ P := by
                rw [Int.cast_natCast]; exact h1
              have := hP _ h2
              omega
        · have hvw : v ≠ w := fun h => h_mem_1693 (h ▸ wed_100)
          simp only [Function.update_of_ne hvw]
          exact hG v wed_100
      · intro f hf pairing_sub_left
        rw [h_mem_1598] at pairing_sub_left
        obtain ⟨p, rfl⟩ := exists_polynomial_of_supported_insert f pairing_sub_left
        obtain ⟨n, Q, r, height_ratio_le, hr⟩ := polynomial_bound_of_tensor_height g p hd
        have exi_115 := congrArg (Polynomial.aeval (X w : MvPolynomial ι ℤ)) height_ratio_le
        simp only [map_mul, map_add, Polynomial.aeval_C, hcoe, SubmonoidClass.coe_pow] at exi_115
        have h_loc_13194 : Polynomial.aeval (X w : MvPolynomial ι ℤ) r ∈ P := by
          have : Polynomial.aeval (X w : MvPolynomial ι ℤ) r =
              (g.leadingCoeff : MvPolynomial ι ℤ) ^ n * Polynomial.aeval (X w) p -
                Polynomial.aeval (X w) Q * Polynomial.aeval (X w) g := by
            rw [exi_115]; ring
          rw [this]
          exact P.sub_mem (P.mul_mem_left _ hf) (P.mul_mem_left _ h_loc_5630)
        have hrc : ∀ a, ∃ h ∉ P, h * (r.coeff a : MvPolynomial ι ℤ) ∈ Ideal.span (G '' D) :=
          fun a => h_loc_10644 _ (leading_coeff_mem_ideal P g.natDegree stable_subspace_of_commuting_span r h_loc_13194 hr a) (r.coeff a).2
        obtain ⟨h', h_arg_1818, h_arg_4182⟩ := exists_multiplier_of_coeff_multipliers (w := w) P _ r hrc
        have hsub : Ideal.span (G '' D) ≤ Ideal.span (Function.update G w
            (Polynomial.aeval (X w : MvPolynomial ι ℤ) g) '' ↑(insert w D)) := by
          apply Ideal.span_mono
          rintro _ ⟨v, wed_100, rfl⟩
          have hvw : v ≠ w := fun h => h_mem_1693 (h ▸ wed_100)
          exact ⟨v, by simp [wed_100], by simp [Function.update_of_ne hvw]⟩
        refine ⟨h' * (g.leadingCoeff : MvPolynomial ι ℤ) ^ n, ?_, ?_⟩
        · intro hm
          rcases (inferInstance : P.IsPrime).mem_or_mem hm with h1 | h1
          · exact h_arg_1818 h1
          · exact h_loc_24276 ((inferInstance : P.IsPrime).mem_of_pow_mem _ h1)
        · rw [mul_assoc, exi_115, mul_add]
          refine Ideal.add_mem _ ?_ (hsub h_arg_4182)
          refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ?_))
          exact ⟨w, by simp, by simp⟩
    · push Not at h_linIndep_45
      have stable_subspace_of_commuting_span : ∀ q : Polynomial (supported ℤ (initial_index_segment e k)),
          Polynomial.aeval (X w : MvPolynomial ι ℤ) q ∈ P →
            (q.leadingCoeff : MvPolynomial ι ℤ) ∈ P := by
        intro q hq
        by_contra hlc
        exact h_linIndep_45 q.natDegree q hq hlc rfl
      refine ⟨D, G, fun v wed_100 => by have := hD v wed_100; omega, hG, ?_⟩
      intro f hf pairing_sub_left
      rw [h_mem_1598] at pairing_sub_left
      obtain ⟨p, rfl⟩ := exists_polynomial_of_supported_insert f pairing_sub_left
      have hpc : ∀ a, ∃ h ∉ P, h * (p.coeff a : MvPolynomial ι ℤ) ∈ Ideal.span (G '' D) :=
        fun a => h_loc_10644 _ (leading_coeff_mem_ideal P (p.natDegree + 1)
          (fun q hq _ => stable_subspace_of_commuting_span q hq) p hf (Nat.lt_succ_self _) a) (p.coeff a).2
      exact exists_multiplier_of_coeff_multipliers P _ p hpc

omit [Fintype ι] in
private lemma exists_jacobian_system_of_prime [Finite ι] (P : Ideal (MvPolynomial ι ℤ)) [P.IsPrime]
    (hP : ∀ c : ℤ, (c : MvPolynomial ι ℤ) ∈ P → c = 0) :
    ∃ V : JacobianSystem ι, V.tuple_scalar_condition ∧ (∀ i, V.eqn i ∈ P) ∧ V.Δ ∉ P ∧
      ∀ f ∈ P, V.Δ * f ∈ Ideal.span (Set.range V.eqn) := by
  classical
  have := Fintype.ofFinite ι
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨D, G, -, hG, hmul⟩ := exists_partial_triangular_system P hP e (Fintype.card ι) le_rfl
  have hei_109 : initial_index_segment e (Fintype.card ι) = Set.univ := by
    ext v
    simp [initial_index_segment]
  have szp_100 : ∀ f ∈ P, ∃ h ∉ P, h * f ∈ Ideal.span (G '' D) := fun f hf =>
    hmul f hf (by rw [hei_109, supported_univ]; trivial)
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian P : P.FG)
  have key : ∀ t : T, ∃ h ∉ P, h * t ∈ Ideal.span (G '' D) := fun t =>
    szp_100 t (hT ▸ Submodule.subset_span t.2)
  choose H hH h_mem_1459 using key
  have hr : Function.Injective fun v : ι => ((e v : Fin _) : ℕ) :=
    fun a b hab => e.injective (Fin.ext hab)
  let V : JacobianSystem ι :=
    { dependent := D
      eqn := fun i => G i
      Δ := (Matrix.of fun i j : D => pderiv (j : ι) (G i)).det * ∏ t : T, H t
      mul_right_compatibility := dvd_mul_right _ _ }
  have hrange : Set.range V.eqn = G '' D := by
    ext y
    simp [V]
  refine ⟨V, ?_, fun i => (hG i i.2).1, ?_, ?_⟩
  · refine triangular_of_rank_condition V (fun v => ((e v : Fin _) : ℕ)) hr.injOn ?_
    intro i v wed_100 _
    exact (mem_supported.1 (hG i i.2).2.1) wed_100
  · change _ * _ ∉ P
    rw [det_jacobian_eq_prod_diagonal D G _ hr fun v wed_100 => (hG v wed_100).2.1]
    intro hmem
    rcases (Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance).1 hmem with h | h
    · obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 h
      exact (hG i i.2).2.2 hi
    · obtain ⟨t, -, ht⟩ := Ideal.IsPrime.prod_mem_iff.1 h
      exact hH t ht
  · intro f hf
    rw [hrange]
    rw [← hT] at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      have height_bound_prod : ∏ t : T, H t = (∏ t ∈ Finset.univ.erase ⟨x, hx⟩, H t) * H ⟨x, hx⟩ :=
        (Finset.prod_erase_mul _ _ (Finset.mem_univ _)).symm
      change _ * _ * x ∈ _
      rw [height_bound_prod, mul_assoc, mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (h_mem_1459 ⟨x, hx⟩))
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Ideal.add_mem _ hx hy
    | smul a x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx

omit [DecidableEq ι] [Fintype ι] in
private lemma aeval_eq_zero_sup_span {K : Type} [Field K] (x : ι → K)
    (I : Ideal (MvPolynomial ι ℤ)) (a : MvPolynomial ι ℤ) (hI : ∀ f ∈ I, aeval x f = 0)
    (ha : aeval x a = 0) : ∀ f ∈ I ⊔ Ideal.span {a}, aeval x f = 0 := by
  intro f hf
  have h : I ⊔ Ideal.span {a} ≤ RingHom.ker (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] K).toRingHom :=
    sup_le (fun g hg => (RingHom.mem_ker).2 (hI g hg))
      ((Ideal.span_singleton_le_iff_mem _).2 ((RingHom.mem_ker).2 ha))
  exact (RingHom.mem_ker).1 (h hf)

omit [Fintype ι] in
private lemma exists_finite_jacobian_cover [Finite ι] (I : Ideal (MvPolynomial ι ℤ)) :
    ∃ L : List (JacobianSystem ι), (∀ V ∈ L, V.tuple_scalar_condition ∧
      ∀ f ∈ I, V.Δ * f ∈ Ideal.span (Set.range V.eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ f ∈ I, aeval x f = 0) →
        ∃ V ∈ L, (∀ i, aeval x (V.eqn i) = 0) ∧ aeval x V.Δ ≠ 0 := by
  induction I using IsNoetherian.induction
  rename_i I ih
  by_cases htop : I = ⊤
  · refine ⟨[], by simp, fun K _ _ x hx => ?_⟩
    exfalso
    have h1 := hx 1 (htop ▸ Submodule.mem_top)
    simp at h1
  by_cases hprime : Ideal.IsPrime I
  · by_cases hint : ∃ c : ℤ, c ≠ 0 ∧ (c : MvPolynomial ι ℤ) ∈ I
    · obtain ⟨c, hc, h_mem_2316⟩ := hint
      refine ⟨[], by simp, fun K _ _ x hx => ?_⟩
      exfalso
      have h1 := hx _ h_mem_2316
      simp [hc] at h1
    · have hP : ∀ c : ℤ, (c : MvPolynomial ι ℤ) ∈ I → c = 0 := fun c hc => by
        by_contra h
        exact hint ⟨c, h, hc⟩
      have := hprime
      obtain ⟨V, h_ne_131, h_loc_21031, h_ne_zero_400, h_loc_8003⟩ := exists_jacobian_system_of_prime I hP
      have hlt : I < I ⊔ Ideal.span {V.Δ} := lt_of_le_of_ne le_sup_left fun h =>
        h_ne_zero_400 (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      obtain ⟨L, hL, hcov⟩ := ih _ hlt
      refine ⟨V :: L, fun W hW => ?_, fun K _ _ x hx => ?_⟩
      · rcases List.mem_cons.1 hW with rfl | hW
        · exact ⟨h_ne_131, h_loc_8003⟩
        · exact ⟨(hL W hW).1, fun f hf => (hL W hW).2 f (Ideal.mem_sup_left hf)⟩
      · by_cases hΔ : aeval x V.Δ = 0
        · obtain ⟨W, hW, h⟩ := hcov K x (aeval_eq_zero_sup_span x I V.Δ hx hΔ)
          exact ⟨W, List.mem_cons_of_mem _ hW, h⟩
        · exact ⟨V, List.mem_cons_self, fun i => hx _ (h_loc_21031 i), hΔ⟩
  · obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a * b ∈ I ∧ a ∉ I ∧ b ∉ I := by
      rw [Ideal.isPrime_iff] at hprime
      push Not at hprime
      exact hprime htop
    have h_lt_202 : I < I ⊔ Ideal.span {a} := lt_of_le_of_ne le_sup_left fun h =>
      ha (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have h_lt_1080 : I < I ⊔ Ideal.span {b} := lt_of_le_of_ne le_sup_left fun h =>
      hb (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    obtain ⟨NondegenerateAdjointRepresentation, h_le_3234, h_arg_5660⟩ := ih _ h_lt_202
    obtain ⟨ArithmeticCompatibility, h_ne_zero_1086, h_arg_3552⟩ := ih _ h_lt_1080
    refine ⟨NondegenerateAdjointRepresentation ++ ArithmeticCompatibility, fun W hW => ?_, fun K _ _ x hx => ?_⟩
    · rcases List.mem_append.1 hW with hW | hW
      · exact ⟨(h_le_3234 W hW).1, fun f hf => (h_le_3234 W hW).2 f (Ideal.mem_sup_left hf)⟩
      · exact ⟨(h_ne_zero_1086 W hW).1, fun f hf => (h_ne_zero_1086 W hW).2 f (Ideal.mem_sup_left hf)⟩
    · have h0 : aeval x a * aeval x b = 0 := by rw [← map_mul]; exact hx _ hab
      rcases mul_eq_zero.1 h0 with h | h
      · obtain ⟨W, hW, hW'⟩ := h_arg_5660 K x (aeval_eq_zero_sup_span x I a hx h)
        exact ⟨W, List.mem_append_left _ hW, hW'⟩
      · obtain ⟨W, hW, hW'⟩ := h_arg_3552 K x (aeval_eq_zero_sup_span x I b hx h)
        exact ⟨W, List.mem_append_right _ hW, hW'⟩

public theorem jacobian_cover_theorem : power_series_lifting_condition := by
  intro ι κ _ _ _ ρ
  obtain ⟨L, hL, hcov⟩ := exists_finite_jacobian_cover (Ideal.span (Set.range ρ))
  have hmem : ∀ s : Fin L.length, L.get s ∈ L := fun s => List.get_mem L s
  refine ⟨L.length, fun s => L.get s, fun s => (hL _ (hmem s)).1,
    fun s j => (hL _ (hmem s)).2 _ (Ideal.subset_span ⟨j, rfl⟩), fun K _ _ x hx => ?_⟩
  have hI : ∀ f ∈ Ideal.span (Set.range ρ), aeval x f = 0 := by
    intro f hf
    have h : Ideal.span (Set.range ρ) ≤
        RingHom.ker (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] K).toRingHom :=
      Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (RingHom.mem_ker).2 (hx j))
    exact (RingHom.mem_ker).1 (h hf)
  obtain ⟨V, hV, h⟩ := hcov K x hI
  obtain ⟨s, rfl⟩ := List.mem_iff_get.1 hV
  exact ⟨s, h⟩

end w_arith.AbelianHeights_1
