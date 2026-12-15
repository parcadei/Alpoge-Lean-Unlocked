module
public import P.MatrixSubmoduleBound_M43285
public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace EffectiveForm_1
open w_arith.V.EffectiveForm_1

private theorem is_integral_of_mem_subalgebra_2 {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (B : Subalgebra R S) {x : S} (hx : x ∈ B) : IsIntegral B x := by
  simpa using isIntegral_algebraMap (R := B) (A := S) (x := ⟨x, hx⟩)

private theorem bounded_degree_representation {F K : Type} [Field F] [Field K] [Algebra F K]
    (A : Subalgebra F K) {κ : Type} [Finite κ] (a : κ → K) (ha : ∀ k, a k ∈ A) {y : K} (hy : y ∈ A)
    (hy0 : y ≠ 0) {N : ℕ} (C : MvPolynomial (κ ⊕ Unit) F) (hC : C.totalDegree ≤ N) :
    y ^ N * aeval (Sum.elim a fun _ => y⁻¹) C ∈ A := by
  classical
  cases nonempty_fintype κ
  rw [C.as_sum, map_sum, Finset.mul_sum]
  refine A.sum_mem fun m hm => ?_
  have hmN : m (Sum.inr ()) ≤ N :=
    (Finsupp.le_degree (Sum.inr ()) m).trans ((le_totalDegree hm).trans hC)
  have ten_101 : y ^ N * y⁻¹ ^ m (Sum.inr ()) = y ^ (N - m (Sum.inr ())) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmN
    rw [Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hy0, one_pow,
      one_mul]
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [show (∏ u : Unit, y⁻¹ ^ m (Sum.inr u)) = y⁻¹ ^ m (Sum.inr ()) from Fintype.prod_unique _]
  have hmul : y ^ N * (algebraMap F K (C.coeff m) *
        ((∏ k, a k ^ m (Sum.inl k)) * y⁻¹ ^ m (Sum.inr ()))) =
      algebraMap F K (C.coeff m) * (∏ k, a k ^ m (Sum.inl k)) * (y ^ N * y⁻¹ ^ m (Sum.inr ())) := by
    ring
  rw [hmul, ten_101]
  exact A.mul_mem (A.mul_mem (A.algebraMap_mem _) (A.prod_mem fun k _ => A.pow_mem (ha k) _))
    (A.pow_mem hy _)

private theorem polynomial_relation_after_clearing_denominators {F K : Type} [Field F] [Field K] [Algebra F K]
    (A : Subalgebra F K) {κ : Type} [Finite κ] (a : κ → K) (ha : ∀ k, a k ∈ A) {y : K} (hy : y ∈ A)
    (hy0 : y ≠ 0) {x : K} {N : ℕ} (W : Polynomial (MvPolynomial (κ ⊕ Unit) F)) (h_loc_23711 : W.Monic)
    (h_cont_42 : ∀ j, (W.coeff j).totalDegree ≤ N)
    (hW : W.eval₂ (aeval (Sum.elim a fun _ => y⁻¹)).toRingHom x = 0) :
    IsIntegral A (y ^ N * x) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Polynomial K, P = W.map (aeval (Sum.elim a fun _ => y⁻¹)).toRingHom :=
    ⟨_, rfl⟩
  have h_loc_542 : P.Monic := hP ▸ h_loc_23711.map _
  have hPx : P.eval x = 0 := by rw [hP, Polynomial.eval_map]; exact hW
  have h_monic_31 : (P.scaleRoots (y ^ N)).Monic := (Polynomial.monic_scaleRoots_iff _).mpr h_loc_542
  have hQ : (P.scaleRoots (y ^ N)).eval (y ^ N * x) = 0 := by
    rw [Polynomial.scaleRoots_eval_mul, hPx, mul_zero]
  have hlift : P.scaleRoots (y ^ N) ∈ Polynomial.lifts (algebraMap A K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    suffices h : (P.scaleRoots (y ^ N)).coeff j ∈ A from ⟨⟨_, h⟩, rfl⟩
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_or_ge j P.natDegree with hj | hj
    · obtain ⟨e, he⟩ : ∃ e, P.natDegree - j = e + 1 := ⟨P.natDegree - j - 1, by omega⟩
      have h1 : P.coeff j * (y ^ N) ^ (P.natDegree - j) = (y ^ N) ^ e * (y ^ N * P.coeff j) := by
        rw [he]; ring
      have h2 : y ^ N * P.coeff j ∈ A := by
        rw [hP, Polynomial.coeff_map]
        exact bounded_degree_representation A a ha hy hy0 (W.coeff j) (h_cont_42 j)
      rw [h1]
      exact A.mul_mem (A.pow_mem (A.pow_mem hy N) e) h2
    · rw [Nat.sub_eq_zero_of_le hj, pow_zero, mul_one]
      rcases hj.eq_or_lt with hj | hj
      · rw [← hj, h_loc_542.coeff_natDegree]
        exact A.one_mem
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj]
        exact A.zero_mem
  obtain ⟨q, h_loc_3965, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift h_monic_31
  exact ⟨q, hqm, by rw [← Polynomial.eval_map, h_loc_3965, hQ]⟩

theorem siegel_family_basis_bound {G : ℕ → ℕ} (hint : Pol_100.Integral G) (E : FinitelyIndexedField) (g : ℕ)
    {γ κ : Type} [Fintype γ] [Fintype κ] (c : γ → E.K) (a : κ → E.K) (hc : E.Inv_100 g c)
    (ha : E.Inv_100 g a) (hcard : Fintype.card κ + 1 ≤ g) {n g' : ℕ}
    (D : Basis (Fin (n + 1)) E.K (Derivation ℚ E.K E.K))
    (hK : ∀ x : E.K, ∃ p ∈ Algebra.adjoin (gen c) (Set.range a),
      ∃ q ∈ Algebra.adjoin (gen c) (Set.range a), x = p / q)
    (w : Fin g' → Fin (n + 1) → E.K) (s f : E.K)
    (hw : ∀ j, w j ∈ Submodule.span (Algebra.adjoin (gen c) (Set.range a))
      {y | ∃ u ∈ Algebra.adjoin (gen c) (Set.range a), y = fun i => D i u})
    (hs : s ∈ Algebra.adjoin (gen c) (Set.range a)) (hs0 : s ≠ 0) (eq_zero_of_rat_mul_integral : f ≠ 0)
    (dif_105 : ∀ I : Fin (n + 1) → Fin g',
      (Matrix.of fun i => w (I i)).det / f ∈ Algebra.adjoin (gen c) (Set.range a))
    (h_loc_6512 : ∀ J : Fin n → Fin g', (Matrix.of (Fin.cons (fun i => D i s / s) fun i => w (J i) :
      Fin (n + 1) → Fin (n + 1) → E.K)).det / f ∈ Algebra.adjoin (gen c) (Set.range a))
    (log_height_le_of_size_bound : Alg_102 g E.y s⁻¹)
    (hyz : ∀ I : Fin (n + 1) → Fin g', Alg_102 g E.y ((Matrix.of fun i => w (I i)).det / f)⁻¹) :
    ∃ N : ℕ, 0 < N ∧ N ≤ G g ∧ ∀ I : Fin (n + 1) → Fin g',
      IsIntegral (Algebra.adjoin (gen c) (Set.range a))
        (((Matrix.of fun i => w (I i)).det / f) ^ N / s) := by
  classical
  have hG : 0 < G g := by
    have hz : E.Inv_100 g (Sum.elim a fun _ : Unit => s⁻¹) :=
      ⟨hc.1, by rw [Fintype.card_sum, Fintype.card_unit]; exact hcard,
        by rintro (k | _); exacts [ha.2.2 k, log_height_le_of_size_bound]⟩
    obtain ⟨W, h_loc_23711, h_loc_999, -, hW⟩ := hint E g γ (κ ⊕ Unit) c _ s⁻¹ hc hz log_height_le_of_size_bound
      (is_integral_of_mem_subalgebra_2 _ (Algebra.subset_adjoin ⟨Sum.inr (), rfl⟩))
    refine lt_of_lt_of_le (Nat.pos_of_ne_zero fun h0 => ?_) h_loc_999
    rw [Polynomial.eq_one_of_monic_natDegree_zero h_loc_23711 h0, Polynomial.eval₂_one] at hW
    exact one_ne_zero hW
  have hw' : ∀ j, ∃ (m : ℕ) (r u : Fin m → E.K), (∀ i, r i ∈ Algebra.adjoin (gen c) (Set.range a)) ∧
      (∀ i, u i ∈ Algebra.adjoin (gen c) (Set.range a)) ∧ w j = ∑ i, r i • fun l => D l (u i) := by
    intro j
    obtain ⟨m, r, v, wed_100⟩ := Submodule.mem_span_set'.mp (hw j)
    choose u hu huv using fun i => (v i).2
    refine ⟨m, fun i => r i, u, fun i => (r i).2, hu, ?_⟩
    rw [← wed_100]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← huv i]
    rfl
  choose m r u hr hu h_arg_12417 using hw'
  let S : Set E.K := Set.range c ∪ Set.range a ∪ {s} ∪
    Set.range (fun I : Fin (n + 1) → Fin g' => (Matrix.of fun i => w (I i)).det / f) ∪
    Set.range (fun J : Fin n → Fin g' =>
      (Matrix.of (Fin.cons (fun i => D i s / s) fun i => w (J i) :
        Fin (n + 1) → Fin (n + 1) → E.K)).det / f) ∪
    Set.range (fun p : (j : Fin g') × Fin (m j) => r p.1 p.2) ∪
    Set.range (fun p : (j : Fin g') × Fin (m j) => u p.1 p.2)
  have h_finite_95 : S.Finite := by
    simp only [S]
    exact ((((((Set.finite_range _).union (Set.finite_range _)).union
      (Set.finite_singleton _)).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)
  have hSA : ∀ x ∈ S, x ∈ Algebra.adjoin (gen c) (Set.range a) := by
    rintro x ((((((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl) | ⟨I, rfl⟩) | ⟨J, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩)
    · exact Subalgebra.algebraMap_mem _
        (⟨c i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : gen c)
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
    · exact hs
    · exact dif_105 I
    · exact h_loc_6512 J
    · exact hr p.1 p.2
    · exact hu p.1 p.2
  have h_le_2572 : Algebra.adjoin ℚ S ≤ (Algebra.adjoin (gen c) (Set.range a)).restrictScalars ℚ :=
    Algebra.adjoin_le fun x hx => (Subalgebra.mem_restrictScalars _).mpr (hSA x hx)
  have hFG : (Algebra.adjoin ℚ S).FG := Subalgebra.fg_def.mpr ⟨S, h_finite_95, rfl⟩
  have h_le_3188 : Algebra.adjoin ℚ (Set.range c ∪ Set.range a) ≤ Algebra.adjoin ℚ S :=
    Algebra.adjoin_mono fun x hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have h_loc_18930 : ∀ x ∈ Algebra.adjoin (gen c) (Set.range a),
      x ∈ IntermediateField.adjoin ℚ (Set.range c ∪ Set.range a) := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin ℚ _ (Or.inr hx)
    | algebraMap q => exact IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_left q.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have hK' : ∀ x : E.K, ∃ p ∈ Algebra.adjoin ℚ S, ∃ q ∈ Algebra.adjoin ℚ S, x = p / q := by
    intro x
    obtain ⟨p, hp, q, hq, rfl⟩ := hK x
    obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp (h_loc_18930 p hp)
    obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp (h_loc_18930 q hq)
    exact ⟨p₁ * q₂, mul_mem (h_le_3188 hp₁) (h_le_3188 hq₂), p₂ * q₁, mul_mem (h_le_3188 hp₂) (h_le_3188 hq₁),
      div_div_div_eq _ _ _ _⟩
  have h_loc_23872 : ∀ j, w j ∈ Submodule.span (Algebra.adjoin ℚ S)
      {y | ∃ u ∈ Algebra.adjoin ℚ S, y = fun i => D i u} := by
    intro j
    rw [h_arg_12417 j]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hri : r j i ∈ Algebra.adjoin ℚ S := Algebra.subset_adjoin (Or.inl (Or.inr ⟨⟨j, i⟩, rfl⟩))
    have hui : u j i ∈ Algebra.adjoin ℚ S := Algebra.subset_adjoin (Or.inr ⟨⟨j, i⟩, rfl⟩)
    exact Submodule.smul_mem _ (⟨r j i, hri⟩ : Algebra.adjoin ℚ S)
      (Submodule.subset_span ⟨u j i, hui, rfl⟩)
  obtain ⟨N₀, -, hN₀⟩ := matrix_submodule_bound_1 E.K n g' D (Algebra.adjoin ℚ S) hFG hK' w s f h_loc_23872
    (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))) hs0 eq_zero_of_rat_mul_integral
    (fun I => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl (Or.inr ⟨I, rfl⟩)))))
    (fun J => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨J, rfl⟩))))
  refine ⟨G g, hG, le_rfl, fun I => ?_⟩
  by_cases hy0 : (Matrix.of fun i => w (I i)).det / f = 0
  · rw [hy0, zero_pow hG.ne', zero_div]
    exact isIntegral_zero
  have hz : E.Inv_100 g (Sum.elim a fun _ : Unit => ((Matrix.of fun i => w (I i)).det / f)⁻¹) :=
    ⟨hc.1, by rw [Fintype.card_sum, Fintype.card_unit]; exact hcard,
      by rintro (k | _); exacts [ha.2.2 k, hyz I]⟩
  have hAB : ∀ x ∈ Algebra.adjoin (gen c) (Set.range a),
      x ∈ Algebra.adjoin (gen c)
        (Set.range (Sum.elim a fun _ : Unit => ((Matrix.of fun i => w (I i)).det / f)⁻¹)) :=
    fun x hx => Algebra.adjoin_mono (by rintro _ ⟨k, rfl⟩; exact ⟨Sum.inl k, rfl⟩) hx
  have hint' : IsIntegral (Algebra.adjoin (gen c)
      (Set.range (Sum.elim a fun _ : Unit => ((Matrix.of fun i => w (I i)).det / f)⁻¹))) s⁻¹ := by
    let φ : Algebra.adjoin ℚ S →+* Algebra.adjoin (gen c)
        (Set.range (Sum.elim a fun _ : Unit => ((Matrix.of fun i => w (I i)).det / f)⁻¹)) :=
      { toFun := fun x => ⟨x, hAB _ (h_le_2572 x.2)⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have h1 : IsIntegral (Algebra.adjoin (gen c)
        (Set.range (Sum.elim a fun _ : Unit => ((Matrix.of fun i => w (I i)).det / f)⁻¹)))
        (((Matrix.of fun i => w (I i)).det / f) ^ N₀ / s) := by
      obtain ⟨p, projection_intertwines_matrix, hp⟩ := hN₀ I
      refine ⟨p.map φ, projection_intertwines_matrix.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hp
    have h2 : s⁻¹ = ((Matrix.of fun i => w (I i)).det / f)⁻¹ ^ N₀ *
        (((Matrix.of fun i => w (I i)).det / f) ^ N₀ / s) := by
      have key : ∀ t : E.K, t ≠ 0 → s⁻¹ = t⁻¹ ^ N₀ * (t ^ N₀ / s) := fun t ht => by
        rw [div_eq_mul_inv, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht, one_pow, one_mul]
      exact key _ hy0
    rw [h2]
    have h_mem_824 : ((Matrix.of fun i => w (I i)).det / f)⁻¹ ∈ Algebra.adjoin (gen c)
        (Set.range (Sum.elim a fun _ : Unit => ((Matrix.of fun i => w (I i)).det / f)⁻¹)) :=
      Algebra.subset_adjoin ⟨Sum.inr (), rfl⟩
    exact ((is_integral_of_mem_subalgebra_2 _ h_mem_824).pow _).mul h1
  obtain ⟨W, h_loc_23711, -, h_cont_42, hW⟩ := hint E g γ (κ ⊕ Unit) c _ s⁻¹ hc hz log_height_le_of_size_bound hint'
  rw [div_eq_mul_inv]
  exact polynomial_relation_after_clearing_denominators (Algebra.adjoin (gen c) (Set.range a)) a
    (fun k => Algebra.subset_adjoin ⟨k, rfl⟩) (dif_105 I) hy0 W h_loc_23711
    (fun j => (h_cont_42 j).1) hW

end EffectiveForm_1

end Corollaries_1.GeneratedCotangent_1
