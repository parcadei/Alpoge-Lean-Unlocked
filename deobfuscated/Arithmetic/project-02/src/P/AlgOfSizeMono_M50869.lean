module
public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.has_absolute_value
open MvPolynomial w_arith.V.EffectiveForm_1

theorem self_le_of_prime_power_window_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega : b + 2 ≠ 0) (b + 2)).trans (hG.2 b))

theorem le_iterate_of_prime_power_window_3 {G : ℕ → ℕ} (hG : Num_100 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (self_le_of_prime_power_window_1 hG _)

theorem iterate_le_iterate_of_le_2 {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (le_iterate_of_prime_power_window_3 hG k b)

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {h h' : ℕ} (hh : h ≤ h')
    (hx : Alg_102 h y x) : Alg_102 h' y x := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := hx
  exact ⟨H, h_ne_zero_173, ⟨h_loc_24104.1.trans hh, h_loc_24104.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩, h_loc_17913⟩

theorem nat_abs_coeff_le_of_unit_torus_bound {σ : Type} {h : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 h P) (m : σ →₀ ℕ) :
    (P.coeff m).natAbs ≤ 2 ^ h := by
  classical
  by_cases hm : m ∈ P.support
  · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hP.2
  · rw [notMem_support_iff.mp hm]
    simp

theorem exists_bounded_rational_presentation {G : ℕ → ℕ} (hQ : Pol_100.Quot G) (E : FinitelyIndexedField) {h : ℕ} (hy : E.Inv_100 h E.y) (q : ℚ)
    (hq : Alg_102 h E.y (q : E.K)) :
    ∃ n d : ℤ, d ≠ 0 ∧ n.natAbs ≤ 2 ^ G h ∧ d.natAbs ≤ 2 ^ G h ∧ (d : ℚ) * q = n := by
  classical
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := hQ E h E.τ E.y (q : E.K) hy hq
    (IntermediateField.algebraMap_mem (gen E.y) q)
  have hinj := algebraicIndependent_iff_injective_aeval.1 E.indep
  have exists_mvpolynomial_of_bivariate : C q * b.map (Int.castRingHom ℚ) = a.map (Int.castRingHom ℚ) := by
    apply hinj
    simp only [AlgHom.coe_toRingHom, map_mul, aeval_C]
    rw [← algebraMap_int_eq, aeval_map_algebraMap, aeval_map_algebraMap, ← hab, mul_comm]
    simp
  obtain ⟨m, hm⟩ : ∃ m, b.coeff m ≠ 0 := by
    by_contra! h0
    exact analytic_polynomial_condition_of_special_linear (by rw [show b = 0 from MvPolynomial.ext _ _ fun m => by simpa using h0 m]; simp)
  have hc := congrArg (fun p : MvPolynomial E.τ ℚ => p.coeff m) exists_mvpolynomial_of_bivariate
  rw [coeff_C_mul, coeff_map, coeff_map] at hc
  refine ⟨a.coeff m, b.coeff m, hm, nat_abs_coeff_le_of_unit_torus_bound ha m, nat_abs_coeff_le_of_unit_torus_bound hb m, ?_⟩
  simpa [mul_comm] using hc

theorem integral_over_rational_adjoin {K ν : Type} [Field K] [CharZero K] (z : ν → K) (x : K)
    (hx : IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range z)) x) :
    IsIntegral (Algebra.adjoin ℚ (Set.range z)) x := by
  have hsub : ∀ a ∈ Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range z),
      a ∈ Algebra.adjoin ℚ (Set.range z) := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact Algebra.subset_adjoin ha
    | algebraMap q =>
      have hq : (q : K) ∈ (⊥ : IntermediateField ℚ K) := by
        have : gen (Empty.elim : Empty → K) = ⊥ := by simp [gen, Set.range_eq_empty]
        exact this ▸ q.2
      obtain ⟨s, hs⟩ := IntermediateField.mem_bot.mp hq
      rw [show algebraMap (gen (Empty.elim : Empty → K)) K q = (q : K) from rfl, ← hs]
      exact Subalgebra.algebraMap_mem _ s
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  let f : Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range z) →+* Algebra.adjoin ℚ (Set.range z) :=
    { toFun := fun a => ⟨a, hsub a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨p, h_monic_17, hp⟩ := hx
  refine ⟨p.map f, h_monic_17.map f, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hp

theorem algebraic_independent_rat_mul {K ν : Type} [Field K] [CharZero K] {y : ν → K} (hy : AlgebraicIndependent ℚ y)
    (D : ν → ℚ) (hD : ∀ k, D k ≠ 0) : AlgebraicIndependent ℚ (fun k => (D k : K) * y k) := by
  rw [algebraicIndependent_iff_injective_aeval] at hy ⊢
  let s : ν → MvPolynomial ν ℚ := fun k => C (D k) * X k
  let s' : ν → MvPolynomial ν ℚ := fun k => C (D k)⁻¹ * X k
  have hcomp : ∀ f : MvPolynomial ν ℚ, aeval s' (aeval s f) = f := fun f => by
    rw [← AlgHom.comp_apply]
    conv_rhs => rw [← AlgHom.id_apply (R := ℚ) f]
    congr 1
    ext k
    simp [s, s', ← mul_assoc, ← C_mul, hD k]
  have heval : ∀ f : MvPolynomial ν ℚ, aeval (fun k => (D k : K) * y k) f = aeval y (aeval s f) := fun f => by
    rw [← AlgHom.comp_apply]
    congr 1
    ext k
    simp [s, eq_ratCast]
  intro f f' hff'
  rw [heval, heval] at hff'
  rw [← hcomp f, ← hcomp f', hy hff']

theorem exists_bounded_siegel_relations {G : ℕ → ℕ} (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) (hN : Pol_100.siegel_family_integral_extension_condition G)
    (E : FinitelyIndexedField) (g : ℕ) {ι : Type} [Fintype ι] (w : ι → E.K) (hw : E.Inv_100 g w) :
    ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), r ≤ G g ∧ (∀ k i, (ℓ k i).natAbs ≤ 2 ^ (Fintype.card ι * G^[4] g)) ∧
      AlgebraicIndependent ℚ (fun k => ∑ i, (ℓ k i : E.K) * w i) ∧
      ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range fun k => ∑ i, (ℓ k i : E.K) * w i)) (w i) := by
  classical
  obtain ⟨h_mem_1466, -, -, -, hQ, h_arg_14177, -⟩ := hL
  let c : Empty → E.K := Empty.elim
  have hcf : ∀ h, Fintype.card E.τ ≤ h → E.Inv_100 h c := fun h hh => ⟨hh, by simp, fun j => j.elim⟩
  obtain ⟨r, h_ne_zero_959, hyf, hind, hint⟩ := hN E g Empty ι c w (hcf g hw.1) hw
  set y : Fin r → E.K := fun k => ∑ i, (h_ne_zero_959 k i : E.K) * w i with h_arg_14383
  have h1 : g ≤ G g := self_le_of_prime_power_window_1 hG g
  have hmem : ∀ k, y k ∈ Submodule.span (gen c) (Set.range w) := fun k =>
    Submodule.sum_mem _ fun i _ => by
      rw [← zsmul_eq_mul]
      exact zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  have hwG : E.Inv_100 (G g) w := ⟨hw.1.trans h1, hw.2.1.trans h1, fun i => alg_111 h1 (hw.2.2 i)⟩
  choose a ha hya using fun k =>
    h_arg_14177 E (G g) Empty ι c w (y k) (hcf _ (hw.1.trans h1)) hwG (hyf.2.2 k) (hmem k)
  have hbot : gen c = ⊥ := by simp [gen, c, Set.range_eq_empty]
  have hq : ∀ k j, ∃ q : ℚ, (q : E.K) = a k j := fun k j => by
    have hkj := (ha k j).1
    rw [hbot] at hkj
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hkj
    exact ⟨q, by rw [← hq, eq_ratCast]⟩
  choose q hq using hq
  have hnd : ∀ k j, ∃ n d : ℤ, d ≠ 0 ∧ n.natAbs ≤ 2 ^ G^[4] g ∧ d.natAbs ≤ 2 ^ G^[4] g ∧
      (d : ℚ) * q k j = n := by
    intro k j
    have hs : Alg_102 (G^[2] g) E.y ((q k j : ℚ) : E.K) := by rw [hq]; exact (ha k j).2
    have h3 : g ≤ G^[3] g := le_iterate_of_prime_power_window_3 hG 3 g
    have extended_function_family : E.Inv_100 (G^[3] g) E.y := ⟨hw.1.trans h3, hw.1.trans h3, fun i => (h_mem_1466 E _ _ _ hs hs).2.2.2.2.1 i⟩
    exact exists_bounded_rational_presentation hQ E extended_function_family _ (alg_111 (iterate_le_iterate_of_le_2 hG (by norm_num) g) hs)
  choose n d hd hn hdb hnd using hnd
  let ℓ : Fin r → ι → ℤ := fun k i => n k i * ∏ j ∈ Finset.univ.erase i, d k j
  let D : Fin r → ℚ := fun k => ∏ j, (d k j : ℚ)
  have hD : ∀ k, D k ≠ 0 := fun k => Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast hd k j
  have hℓ : ∀ k i, (ℓ k i : ℚ) = D k * q k i := fun k i => by
    simp only [ℓ, D, Int.cast_mul, Int.cast_prod]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← hnd k i]
    ring
  have hy' : ∀ k, ∑ i, (ℓ k i : E.K) * w i = (D k : E.K) * y k := fun k => by
    rw [hya k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hq k i, show ((ℓ k i : ℤ) : E.K) = ((ℓ k i : ℚ) : E.K) by push_cast; rfl, hℓ]
    push_cast
    ring
  have hadj : Algebra.adjoin ℚ (Set.range fun k => ∑ i, (ℓ k i : E.K) * w i) = Algebra.adjoin ℚ (Set.range y) := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_) <;> rintro _ ⟨k, rfl⟩
    · beta_reduce
      rw [hy' k]
      have hD' := (Algebra.adjoin ℚ (Set.range y)).algebraMap_mem (D k)
      rw [eq_ratCast] at hD'
      exact mul_mem hD' (Algebra.subset_adjoin ⟨k, rfl⟩)
    · have : y k = (((D k)⁻¹ : ℚ) : E.K) * ∑ i, (ℓ k i : E.K) * w i := by
        rw [hy' k, ← mul_assoc, ← Rat.cast_mul, inv_mul_cancel₀ (hD k), Rat.cast_one, one_mul]
      rw [this]
      have hD' := (Algebra.adjoin ℚ (Set.range fun k => ∑ i, (ℓ k i : E.K) * w i)).algebraMap_mem (D k)⁻¹
      rw [eq_ratCast] at hD'
      exact mul_mem hD' (Algebra.subset_adjoin ⟨k, rfl⟩)
  refine ⟨r, ℓ, by simpa using hyf.2.1, fun k i => ?_, ?_, fun i => ?_⟩
  · have hc : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    have hp : (∏ j ∈ Finset.univ.erase i, d k j).natAbs ≤ (2 ^ G^[4] g) ^ (Fintype.card ι - 1) := by
      have h_loc_12101 : ∀ (u : Finset ι) (f : ι → ℤ), (∏ j ∈ u, f j).natAbs = ∏ j ∈ u, (f j).natAbs := by
        intro u f
        induction u using Finset.cons_induction with
        | empty => simp
        | cons a u ha ih => rw [Finset.prod_cons, Finset.prod_cons, Int.natAbs_mul, ih]
      rw [h_loc_12101]
      refine (Finset.prod_le_pow_card _ _ _ fun j _ => hdb k j).trans_eq ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    calc (ℓ k i).natAbs = (n k i).natAbs * (∏ j ∈ Finset.univ.erase i, d k j).natAbs := Int.natAbs_mul _ _
      _ ≤ 2 ^ G^[4] g * (2 ^ G^[4] g) ^ (Fintype.card ι - 1) := Nat.mul_le_mul (hn k i) hp
      _ = 2 ^ (Fintype.card ι * G^[4] g) := by
        rw [← pow_succ', ← pow_mul, Nat.sub_add_cancel hc, mul_comm]
  · rw [show (fun k => ∑ i, (ℓ k i : E.K) * w i) = fun k => (D k : E.K) * y k from funext hy']
    exact algebraic_independent_rat_mul (hind.restrictScalars (algebraMap ℚ (gen c)).injective) D hD
  · rw [hadj]
    exact integral_over_rational_adjoin y (w i) (hint i)

end Corollaries_1.LogCotangent_1.has_absolute_value
